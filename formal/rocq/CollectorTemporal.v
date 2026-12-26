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
