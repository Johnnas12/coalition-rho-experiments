From Stdlib Require Import Lists.List Lia.
From Coalition Require Import Quorum ContextCollector Temporal.

Import ListNotations.

Section CollectorTemporal.

Variable authenticated : RawEvidence -> Prop.
Variable verify : RawEvidence -> bool.
Hypothesis verifier_sound : forall evidence, verify evidence = true -> authenticated evidence.
Variable expected : ConsensusContext.
Variable value : Block.

Definition trace_state := ContextCollectorState authenticated expected value.
Definition trace_witness := ContextWitness authenticated expected value.
Definition trace_receive := @context_receive authenticated verify verifier_sound expected value.

Variable schedule : nat -> option RawEvidence.
Variable initial : trace_state.

Fixpoint state_at (stage : nat) : trace_state :=
  match stage with
  | O => initial
  | S previous =>
      match schedule previous with
      | Some raw => fst (trace_receive (state_at previous) raw)
      | None => state_at previous
      end
  end.

Definition emission_at (stage : nat) : option trace_witness :=
  match stage with
  | O => None
  | S previous =>
      match schedule previous with
      | Some raw => snd (trace_receive (state_at previous) raw)
      | None => None
      end
  end.

Definition emits_at (stage : nat) : Prop := exists witness, emission_at stage = Some witness.

Theorem no_input_means_no_next_emission : forall stage,
  schedule stage = None -> ~ emits_at (S stage).
Proof. intros stage H [witness Hemit]. simpl in Hemit. rewrite H in Hemit. discriminate. Qed.

End CollectorTemporal.

Definition toy_schedule (stage : nat) : option RawEvidence :=
  let context := toy_context 1 1 1 in
  match stage with
  | 0 => Some (toy_evidence A context)
  | 1 => Some (toy_evidence B context)
  | 2 => Some (toy_evidence D context)
  | _ => None
  end.

Definition toy_initial := ContextCollecting toy_authentication (toy_context 1 1 1) X [].

Example scheduled_accepted_quorum_emits :
  eventually (@emits_at toy_authentication toy_verify toy_verifier_sound
    (toy_context 1 1 1) X toy_schedule toy_initial) 0.
Proof.
  exists 3. split; [lia |].
  unfold emits_at, emission_at, state_at, trace_receive, toy_schedule, toy_initial.
  eexists. vm_compute. reflexivity.
Qed.

Example two_scheduled_inputs_do_not_emit_at_stage_two :
  ~ @emits_at toy_authentication toy_verify toy_verifier_sound
    (toy_context 1 1 1) X toy_schedule toy_initial 2.
Proof. unfold emits_at, emission_at, state_at, trace_receive, toy_schedule, toy_initial.
  vm_compute. intros [witness H]. discriminate. Qed.

Example no_scheduled_input_means_no_emission :
  ~ @emits_at toy_authentication toy_verify toy_verifier_sound
    (toy_context 1 1 1) X (fun _ => None) toy_initial 1.
Proof. apply no_input_means_no_next_emission. reflexivity. Qed.

Theorem scheduled_toy_quorum_eventually_emits :
  forall schedule stage,
    @state_at toy_authentication toy_verify toy_verifier_sound
      (toy_context 1 1 1) X schedule toy_initial stage = toy_initial ->
    schedule stage = Some (toy_evidence A (toy_context 1 1 1)) ->
    schedule (S stage) = Some (toy_evidence B (toy_context 1 1 1)) ->
    schedule (S (S stage)) = Some (toy_evidence D (toy_context 1 1 1)) ->
    eventually (@emits_at toy_authentication toy_verify toy_verifier_sound
      (toy_context 1 1 1) X schedule toy_initial) stage.
Proof.
  intros schedule stage Hstate HA HB HD.
  exists (S (S (S stage))). split; [lia |].
  unfold emits_at, emission_at. simpl state_at.
  rewrite HD, HB, HA, Hstate.
  unfold trace_receive, toy_initial.
  eexists. vm_compute. reflexivity.
Qed.

Theorem any_three_distinct_scheduled_toy_validators_emit :
  forall schedule stage first second third,
    first <> second -> first <> third -> second <> third ->
    @state_at toy_authentication toy_verify toy_verifier_sound
      (toy_context 1 1 1) X schedule toy_initial stage = toy_initial ->
    schedule stage = Some (toy_evidence first (toy_context 1 1 1)) ->
    schedule (S stage) = Some (toy_evidence second (toy_context 1 1 1)) ->
    schedule (S (S stage)) = Some (toy_evidence third (toy_context 1 1 1)) ->
    eventually (@emits_at toy_authentication toy_verify toy_verifier_sound
      (toy_context 1 1 1) X schedule toy_initial) stage.
Proof.
  intros schedule stage first second third Hfirstsecond Hfirstthird Hsecondthird
    Hstate Hfirst Hsecond Hthird.
  exists (S (S (S stage))). split; [lia |].
  unfold emits_at, emission_at. simpl state_at.
  rewrite Hthird, Hsecond, Hfirst, Hstate.
  unfold trace_receive, toy_initial.
  destruct first, second, third;
    try solve [exfalso; apply Hfirstsecond; reflexivity];
    try solve [exfalso; apply Hfirstthird; reflexivity];
    try solve [exfalso; apply Hsecondthird; reflexivity];
    eexists; vm_compute; reflexivity.
Qed.

Theorem idle_stages_preserve_collector_state :
  forall authenticated verify verifier_sound expected value schedule initial start count,
    (forall offset, offset < count -> schedule (start + offset) = None) ->
    @state_at authenticated verify verifier_sound expected value schedule initial (start + count) =
    @state_at authenticated verify verifier_sound expected value schedule initial start.
Proof.
  intros authenticated verify verifier_sound expected value schedule initial start count.
  induction count as [| count IH]; intro Hidle.
  - replace (start + 0) with start by lia. reflexivity.
  - replace (start + S count) with (S (start + count)) by lia.
    simpl state_at. rewrite Hidle by lia.
    apply IH. intros offset Hoffset. apply Hidle. lia.
Qed.

Definition delayed_toy_schedule (stage : nat) : option RawEvidence :=
  let context := toy_context 1 1 1 in
  match stage with
  | 0 => Some (toy_evidence D context)
  | 2 => Some (toy_evidence A context)
  | 5 => Some (toy_evidence B context)
  | _ => None
  end.

Example delayed_quorum_eventually_emits :
  eventually (@emits_at toy_authentication toy_verify toy_verifier_sound
    (toy_context 1 1 1) X delayed_toy_schedule toy_initial) 0.
Proof.
  exists 6. split; [lia |].
  unfold emits_at, emission_at, state_at, trace_receive, delayed_toy_schedule, toy_initial.
  eexists. vm_compute. reflexivity.
Qed.

Example no_emission_during_idle_stage :
  ~ @emits_at toy_authentication toy_verify toy_verifier_sound
    (toy_context 1 1 1) X delayed_toy_schedule toy_initial 5.
Proof. apply no_input_means_no_next_emission. reflexivity. Qed.

Lemma state_at_next :
  forall authenticated verify verifier_sound expected value schedule initial stage,
    @state_at authenticated verify verifier_sound expected value schedule initial (S stage) =
    match schedule stage with
    | Some raw => fst (@context_receive authenticated verify verifier_sound expected value
        (@state_at authenticated verify verifier_sound expected value schedule initial stage) raw)
    | None => @state_at authenticated verify verifier_sound expected value schedule initial stage
    end.
Proof. reflexivity. Qed.

Theorem distinct_toy_validators_emit_with_idle_gaps :
  forall schedule stage gap1 gap2 first second third,
    first <> second -> first <> third -> second <> third ->
    @state_at toy_authentication toy_verify toy_verifier_sound
      (toy_context 1 1 1) X schedule toy_initial stage = toy_initial ->
    schedule stage = Some (toy_evidence first (toy_context 1 1 1)) ->
    (forall offset, offset < gap1 -> schedule (S stage + offset) = None) ->
    schedule (S stage + gap1) = Some (toy_evidence second (toy_context 1 1 1)) ->
    (forall offset, offset < gap2 -> schedule (S (S stage + gap1) + offset) = None) ->
    schedule (S (S stage + gap1) + gap2) = Some (toy_evidence third (toy_context 1 1 1)) ->
    eventually (@emits_at toy_authentication toy_verify toy_verifier_sound
      (toy_context 1 1 1) X schedule toy_initial) stage.
Proof.
  intros schedule stage gap1 gap2 first second third H12 H13 H23
    Hstate Hfirst Hidle1 Hsecond Hidle2 Hthird.
  exists (S (S (S stage + gap1) + gap2)). split; [lia |].
  unfold emits_at, emission_at. rewrite Hthird.
  pose proof (@idle_stages_preserve_collector_state toy_authentication toy_verify
    toy_verifier_sound (toy_context 1 1 1) X schedule toy_initial
    (S (S stage + gap1)) gap2 Hidle2) as Hgap2.
  pose proof (@idle_stages_preserve_collector_state toy_authentication toy_verify
    toy_verifier_sound (toy_context 1 1 1) X schedule toy_initial
    (S stage) gap1 Hidle1) as Hgap1.
  rewrite Hgap2.
  rewrite (@state_at_next toy_authentication toy_verify toy_verifier_sound
    (toy_context 1 1 1) X schedule toy_initial (S stage + gap1)).
  rewrite Hsecond, Hgap1.
  rewrite (@state_at_next toy_authentication toy_verify toy_verifier_sound
    (toy_context 1 1 1) X schedule toy_initial stage).
  rewrite Hfirst, Hstate.
  unfold trace_receive, toy_initial.
  destruct first, second, third;
    try solve [exfalso; apply H12; reflexivity];
    try solve [exfalso; apply H13; reflexivity];
    try solve [exfalso; apply H23; reflexivity];
    eexists; vm_compute; reflexivity.
Qed.
