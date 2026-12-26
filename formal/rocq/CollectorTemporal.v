From Stdlib Require Import Lists.List Lia.
From Coalition Require Import Quorum DynamicCollector JoinWitness ContextCollector Temporal.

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

Definition ignored_input (expected : ConsensusContext) (input : option RawEvidence) : Prop :=
  match input with
  | None => True
  | Some raw => evidence_context raw <> expected
  end.

Theorem ignored_stages_preserve_collector_state :
  forall authenticated verify verifier_sound expected value schedule initial start count,
    (forall offset, offset < count -> ignored_input expected (schedule (start + offset))) ->
    @state_at authenticated verify verifier_sound expected value schedule initial (start + count) =
    @state_at authenticated verify verifier_sound expected value schedule initial start.
Proof.
  intros authenticated verify verifier_sound expected value schedule initial start count.
  induction count as [| count IH]; intro Hignored.
  - replace (start + 0) with start by lia. reflexivity.
  - replace (start + S count) with (S (start + count)) by lia.
    rewrite (@state_at_next authenticated verify verifier_sound expected value schedule initial (start + count)).
    specialize (Hignored count ltac:(lia)) as Hlast.
    destruct (schedule (start + count)) as [raw |] eqn:Hinput.
    + simpl in Hlast. rewrite (@collector_rejects_wrong_context authenticated verify verifier_sound
        expected value _ raw Hlast). simpl. apply IH.
      intros offset Hoffset. apply Hignored. lia.
    + apply IH. intros offset Hoffset. apply Hignored. lia.
Qed.


Theorem distinct_toy_validators_emit_with_ignored_inputs :
  forall schedule stage gap1 gap2 first second third,
    first <> second -> first <> third -> second <> third ->
    @state_at toy_authentication toy_verify toy_verifier_sound
      (toy_context 1 1 1) X schedule toy_initial stage = toy_initial ->
    schedule stage = Some (toy_evidence first (toy_context 1 1 1)) ->
    (forall offset, offset < gap1 -> ignored_input (toy_context 1 1 1) (schedule (S stage + offset))) ->
    schedule (S stage + gap1) = Some (toy_evidence second (toy_context 1 1 1)) ->
    (forall offset, offset < gap2 -> ignored_input (toy_context 1 1 1) (schedule (S (S stage + gap1) + offset))) ->
    schedule (S (S stage + gap1) + gap2) = Some (toy_evidence third (toy_context 1 1 1)) ->
    eventually (@emits_at toy_authentication toy_verify toy_verifier_sound
      (toy_context 1 1 1) X schedule toy_initial) stage.
Proof.
  intros schedule stage gap1 gap2 first second third H12 H13 H23
    Hstate Hfirst Hidle1 Hsecond Hidle2 Hthird.
  exists (S (S (S stage + gap1) + gap2)). split; [lia |].
  unfold emits_at, emission_at. rewrite Hthird.
  pose proof (@ignored_stages_preserve_collector_state toy_authentication toy_verify
    toy_verifier_sound (toy_context 1 1 1) X schedule toy_initial
    (S (S stage + gap1)) gap2 Hidle2) as Hgap2.
  pose proof (@ignored_stages_preserve_collector_state toy_authentication toy_verify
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

Theorem ignored_input_cannot_emit :
  forall authenticated verify verifier_sound expected value schedule initial stage,
    ignored_input expected (schedule stage) ->
    ~ @emits_at authenticated verify verifier_sound expected value schedule initial (S stage).
Proof.
  intros authenticated verify verifier_sound expected value schedule initial stage Hignored.
  unfold emits_at, emission_at. destruct (schedule stage) as [raw |] eqn:Hinput.
  - simpl in Hignored. rewrite (@collector_rejects_wrong_context authenticated verify verifier_sound
      expected value _ raw Hignored). simpl. intros [witness H]. discriminate.
  - intros [witness H]. discriminate.
Qed.

Definition mixed_context_schedule (stage : nat) : option RawEvidence :=
  let context := toy_context 1 1 1 in
  let wrong := toy_context 2 1 1 in
  match stage with
  | 0 => Some (toy_evidence D context)
  | 1 => Some (toy_evidence C wrong)
  | 2 => Some (toy_evidence A context)
  | 3 => Some (toy_evidence B wrong)
  | 4 => Some (toy_evidence B context)
  | _ => None
  end.

Example wrong_context_inputs_do_not_prevent_toy_emission :
  eventually (@emits_at toy_authentication toy_verify toy_verifier_sound
    (toy_context 1 1 1) X mixed_context_schedule toy_initial) 0.
Proof.
  exists 5. split; [lia |].
  unfold emits_at, emission_at, state_at, trace_receive, mixed_context_schedule, toy_initial.
  eexists. vm_compute. reflexivity.
Qed.

Example wrong_context_input_does_not_emit :
  ~ @emits_at toy_authentication toy_verify toy_verifier_sound
    (toy_context 1 1 1) X mixed_context_schedule toy_initial 2.
Proof. apply ignored_input_cannot_emit. simpl. discriminate. Qed.

Definition duplicate_before_ready
    (authenticated : RawEvidence -> Prop) (verify : RawEvidence -> bool)
    (verifier_sound : forall evidence, verify evidence = true -> authenticated evidence)
    (expected : ConsensusContext) (value : Block)
    (current : ContextCollectorState authenticated expected value) (raw : RawEvidence) : Prop :=
  match current with
  | ContextComplete _ _ _ => False
  | ContextCollecting _ _ _ pool =>
      (exists accepted,
        @admit_evidence authenticated verify verifier_sound expected value raw = Some accepted) /\
      In (evidence_validator raw)
        (map (fun item => evidence_validator
          (@accepted_raw authenticated expected value item)) pool) /\
      @find_eligible value (context_round expected)
        (map (@accepted_vote authenticated expected value) pool) candidate_quorums = None
  end.

Theorem duplicate_before_ready_preserves_state :
  forall authenticated verify verifier_sound expected value current raw,
    duplicate_before_ready authenticated verify verifier_sound expected value current raw ->
    @context_receive authenticated verify verifier_sound expected value current raw = (current, None).
Proof.
  intros authenticated verify verifier_sound expected value current raw Hduplicate.
  destruct current as [pool |]; [| contradiction].
  cbn -[find_eligible candidate_quorums] in Hduplicate. destruct Hduplicate as [[accepted Hadmit] [Hin Hnotready]].
  unfold context_receive. rewrite Hadmit.
  destruct (in_dec validator_eq_dec (evidence_validator raw)
    (map (fun item => evidence_validator (@accepted_raw authenticated expected value item)) pool));
    [rewrite Hnotready; reflexivity | contradiction].
Qed.

Definition harmless_stage authenticated verify verifier_sound expected value schedule initial stage : Prop :=
  match schedule stage with
  | None => True
  | Some raw => evidence_context raw <> expected \/
      duplicate_before_ready authenticated verify verifier_sound expected value
        (@state_at authenticated verify verifier_sound expected value schedule initial stage) raw
  end.

Theorem harmless_stages_preserve_collector_state :
  forall authenticated verify verifier_sound expected value schedule initial start count,
    (forall offset, offset < count ->
      harmless_stage authenticated verify verifier_sound expected value schedule initial (start + offset)) ->
    @state_at authenticated verify verifier_sound expected value schedule initial (start + count) =
    @state_at authenticated verify verifier_sound expected value schedule initial start.
Proof.
  intros authenticated verify verifier_sound expected value schedule initial start count.
  induction count as [| count IH]; intro Hharmless.
  - replace (start + 0) with start by lia. reflexivity.
  - replace (start + S count) with (S (start + count)) by lia.
    rewrite (@state_at_next authenticated verify verifier_sound expected value schedule initial (start + count)).
    pose proof (Hharmless count ltac:(lia)) as Hlast.
    unfold harmless_stage in Hlast.
    destruct (schedule (start + count)) as [raw |] eqn:Hinput.
    + destruct Hlast as [Hwrong | Hduplicate].
      * rewrite (@collector_rejects_wrong_context authenticated verify verifier_sound
          expected value _ raw Hwrong). simpl. apply IH.
        intros offset Hoffset. apply Hharmless. lia.
      * rewrite (@duplicate_before_ready_preserves_state authenticated verify verifier_sound
          expected value _ raw Hduplicate). simpl. apply IH.
        intros offset Hoffset. apply Hharmless. lia.
    + apply IH. intros offset Hoffset. apply Hharmless. lia.
Qed.


Theorem distinct_toy_validators_emit_with_harmless_inputs :
  forall schedule stage gap1 gap2 first second third,
    first <> second -> first <> third -> second <> third ->
    @state_at toy_authentication toy_verify toy_verifier_sound
      (toy_context 1 1 1) X schedule toy_initial stage = toy_initial ->
    schedule stage = Some (toy_evidence first (toy_context 1 1 1)) ->
    (forall offset, offset < gap1 -> harmless_stage toy_authentication toy_verify toy_verifier_sound (toy_context 1 1 1) X schedule toy_initial (S stage + offset)) ->
    schedule (S stage + gap1) = Some (toy_evidence second (toy_context 1 1 1)) ->
    (forall offset, offset < gap2 -> harmless_stage toy_authentication toy_verify toy_verifier_sound (toy_context 1 1 1) X schedule toy_initial (S (S stage + gap1) + offset)) ->
    schedule (S (S stage + gap1) + gap2) = Some (toy_evidence third (toy_context 1 1 1)) ->
    eventually (@emits_at toy_authentication toy_verify toy_verifier_sound
      (toy_context 1 1 1) X schedule toy_initial) stage.
Proof.
  intros schedule stage gap1 gap2 first second third H12 H13 H23
    Hstate Hfirst Hidle1 Hsecond Hidle2 Hthird.
  exists (S (S (S stage + gap1) + gap2)). split; [lia |].
  unfold emits_at, emission_at. rewrite Hthird.
  pose proof (@harmless_stages_preserve_collector_state toy_authentication toy_verify
    toy_verifier_sound (toy_context 1 1 1) X schedule toy_initial
    (S (S stage + gap1)) gap2 Hidle2) as Hgap2.
  pose proof (@harmless_stages_preserve_collector_state toy_authentication toy_verify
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

Definition duplicate_toy_schedule (stage : nat) : option RawEvidence :=
  let context := toy_context 1 1 1 in
  match stage with
  | 0 | 1 => Some (toy_evidence A context)
  | 2 => Some (toy_evidence B context)
  | 3 => Some (toy_evidence D context)
  | _ => None
  end.

Example duplicate_does_not_emit_a_quorum :
  ~ @emits_at toy_authentication toy_verify toy_verifier_sound
    (toy_context 1 1 1) X duplicate_toy_schedule toy_initial 2.
Proof.
  unfold emits_at, emission_at, state_at, trace_receive, duplicate_toy_schedule, toy_initial.
  vm_compute. intros [witness H]. discriminate.
Qed.

Example duplicate_does_not_prevent_later_emission :
  eventually (@emits_at toy_authentication toy_verify toy_verifier_sound
    (toy_context 1 1 1) X duplicate_toy_schedule toy_initial) 0.
Proof.
  exists 4. split; [lia |].
  unfold emits_at, emission_at, state_at, trace_receive, duplicate_toy_schedule, toy_initial.
  eexists. vm_compute. reflexivity.
Qed.

Definition no_ready_collecting_pool authenticated expected value
    (current : ContextCollectorState authenticated expected value) : Prop :=
  match current with
  | ContextComplete _ _ _ => True
  | ContextCollecting _ _ _ pool =>
      @find_eligible value (context_round expected)
        (map (@accepted_vote authenticated expected value) pool) candidate_quorums = None
  end.

Theorem receive_preserves_no_ready_collecting_pool :
  forall authenticated verify verifier_sound expected value current raw next output,
    no_ready_collecting_pool authenticated expected value current ->
    @context_receive authenticated verify verifier_sound expected value current raw = (next, output) ->
    no_ready_collecting_pool authenticated expected value next.
Proof.
  intros authenticated verify verifier_sound expected value current raw next output Hfree Hreceive.
  destruct current as [pool |]; cbn -[find_eligible candidate_quorums] in Hreceive.
  - destruct (@admit_evidence authenticated verify verifier_sound expected value raw)
      as [accepted |] eqn:Hadmit.
    + destruct (in_dec validator_eq_dec (evidence_validator raw)
        (map (fun item => evidence_validator (@accepted_raw authenticated expected value item)) pool))
        as [Hduplicate | Hnew].
      * destruct (find_eligible value (context_round expected)
          (map (@accepted_vote authenticated expected value) pool) candidate_quorums)
          as [[members Heligible] |] eqn:Hfound;
          inversion Hreceive; subst; cbn -[find_eligible candidate_quorums]; auto.
      * destruct (find_eligible value (context_round expected)
          (map (@accepted_vote authenticated expected value) (accepted :: pool)) candidate_quorums)
          as [[members Heligible] |] eqn:Hfound;
          inversion Hreceive; subst; cbn -[find_eligible candidate_quorums]; auto.
    + inversion Hreceive; subst. exact Hfree.
  - inversion Hreceive; subst. exact I.
Qed.

Theorem trace_preserves_no_ready_collecting_pool :
  forall authenticated verify verifier_sound expected value schedule initial stage,
    no_ready_collecting_pool authenticated expected value initial ->
    no_ready_collecting_pool authenticated expected value
      (@state_at authenticated verify verifier_sound expected value schedule initial stage).
Proof.
  intros authenticated verify verifier_sound expected value schedule initial stage Hinitial.
  induction stage as [| stage IH].
  - exact Hinitial.
  - rewrite (@state_at_next authenticated verify verifier_sound expected value schedule initial stage).
    destruct (schedule stage) as [raw |] eqn:Hinput; [| exact IH].
    destruct (@context_receive authenticated verify verifier_sound expected value
      (@state_at authenticated verify verifier_sound expected value schedule initial stage) raw)
      as [next output] eqn:Hreceive. simpl.
    eapply receive_preserves_no_ready_collecting_pool; eassumption.
Qed.

Lemma empty_pool_has_no_ready_quorum :
  forall authenticated expected value,
    no_ready_collecting_pool authenticated expected value
      (ContextCollecting authenticated expected value []).
Proof.
  intros authenticated [shard epoch instance round phase version configuration] value.
  destruct value; destruct round; vm_compute; reflexivity.
Qed.

Corollary empty_trace_has_no_ready_collecting_pool :
  forall authenticated verify verifier_sound expected value schedule stage,
    no_ready_collecting_pool authenticated expected value
      (@state_at authenticated verify verifier_sound expected value schedule
        (ContextCollecting authenticated expected value []) stage).
Proof.
  intros. apply trace_preserves_no_ready_collecting_pool.
  apply empty_pool_has_no_ready_quorum.
Qed.

Theorem reachable_admitted_duplicate_preserves_state :
  forall authenticated verify verifier_sound expected value schedule stage pool raw,
    @state_at authenticated verify verifier_sound expected value schedule
      (ContextCollecting authenticated expected value []) stage =
      ContextCollecting authenticated expected value pool ->
    (exists accepted,
      @admit_evidence authenticated verify verifier_sound expected value raw = Some accepted) ->
    In (evidence_validator raw)
      (map (fun item => evidence_validator (@accepted_raw authenticated expected value item)) pool) ->
    @context_receive authenticated verify verifier_sound expected value
      (ContextCollecting authenticated expected value pool) raw =
      (ContextCollecting authenticated expected value pool, None).
Proof.
  intros authenticated verify verifier_sound expected value schedule stage pool raw Hstate Hadmit Hin.
  apply duplicate_before_ready_preserves_state.
  cbn -[find_eligible candidate_quorums]. repeat split; try assumption.
  pose proof (@empty_trace_has_no_ready_collecting_pool authenticated verify verifier_sound
    expected value schedule stage) as Hfree.
  rewrite Hstate in Hfree. exact Hfree.
Qed.

Definition reachable_harmless_stage authenticated verify verifier_sound expected value schedule stage : Prop :=
  match schedule stage with
  | None => True
  | Some raw => evidence_context raw <> expected \/
      match @state_at authenticated verify verifier_sound expected value schedule
        (ContextCollecting authenticated expected value []) stage with
      | ContextComplete _ _ _ => False
      | ContextCollecting _ _ _ pool =>
          (exists accepted,
            @admit_evidence authenticated verify verifier_sound expected value raw = Some accepted) /\
          In (evidence_validator raw)
            (map (fun item => evidence_validator
              (@accepted_raw authenticated expected value item)) pool)
      end
  end.

Theorem reachable_harmless_stage_is_harmless :
  forall authenticated verify verifier_sound expected value schedule stage,
    reachable_harmless_stage authenticated verify verifier_sound expected value schedule stage ->
    harmless_stage authenticated verify verifier_sound expected value schedule
      (ContextCollecting authenticated expected value []) stage.
Proof.
  intros authenticated verify verifier_sound expected value schedule stage Hharmless.
  unfold reachable_harmless_stage in Hharmless. unfold harmless_stage.
  destruct (schedule stage) as [raw |] eqn:Hinput; [| exact I].
  destruct Hharmless as [Hwrong | Hduplicate]; [left; exact Hwrong | right].
  pose proof (@empty_trace_has_no_ready_collecting_pool authenticated verify verifier_sound
    expected value schedule stage) as Hfree.
  destruct (@state_at authenticated verify verifier_sound expected value schedule
    (ContextCollecting authenticated expected value []) stage) as [pool |] eqn:Hstate;
    [| contradiction].
  cbn -[find_eligible candidate_quorums] in Hduplicate, Hfree |- *.
  destruct Hduplicate as [Hadmit Hin]. repeat split; assumption.
Qed.

Theorem distinct_toy_validators_emit_with_reachable_duplicates :
  forall schedule stage gap1 gap2 first second third,
    first <> second -> first <> third -> second <> third ->
    @state_at toy_authentication toy_verify toy_verifier_sound
      (toy_context 1 1 1) X schedule toy_initial stage = toy_initial ->
    schedule stage = Some (toy_evidence first (toy_context 1 1 1)) ->
    (forall offset, offset < gap1 ->
      reachable_harmless_stage toy_authentication toy_verify toy_verifier_sound
        (toy_context 1 1 1) X schedule (S stage + offset)) ->
    schedule (S stage + gap1) = Some (toy_evidence second (toy_context 1 1 1)) ->
    (forall offset, offset < gap2 ->
      reachable_harmless_stage toy_authentication toy_verify toy_verifier_sound
        (toy_context 1 1 1) X schedule (S (S stage + gap1) + offset)) ->
    schedule (S (S stage + gap1) + gap2) = Some (toy_evidence third (toy_context 1 1 1)) ->
    eventually (@emits_at toy_authentication toy_verify toy_verifier_sound
      (toy_context 1 1 1) X schedule toy_initial) stage.
Proof.
  intros schedule stage gap1 gap2 first second third H12 H13 H23 Hstate Hfirst Hgap1 Hsecond Hgap2 Hthird.
  eapply (distinct_toy_validators_emit_with_harmless_inputs
    schedule stage gap1 gap2 first second third); try eassumption.
  - intros offset Hoffset. apply reachable_harmless_stage_is_harmless. apply Hgap1. exact Hoffset.
  - intros offset Hoffset. apply reachable_harmless_stage_is_harmless. apply Hgap2. exact Hoffset.
Qed.

Theorem unadmitted_input_preserves_state :
  forall authenticated verify verifier_sound expected value current raw,
    @admit_evidence authenticated verify verifier_sound expected value raw = None ->
    @context_receive authenticated verify verifier_sound expected value current raw = (current, None).
Proof.
  intros authenticated verify verifier_sound expected value current raw Hreject.
  destruct current as [pool |]; cbn -[admit_evidence]; [rewrite Hreject |]; reflexivity.
Qed.

Definition rejected_or_duplicate_stage authenticated verify verifier_sound expected value schedule stage : Prop :=
  match schedule stage with
  | None => True
  | Some raw =>
      @admit_evidence authenticated verify verifier_sound expected value raw = None \/
      match @state_at authenticated verify verifier_sound expected value schedule
        (ContextCollecting authenticated expected value []) stage with
      | ContextComplete _ _ _ => False
      | ContextCollecting _ _ _ pool =>
          (exists accepted,
            @admit_evidence authenticated verify verifier_sound expected value raw = Some accepted) /\
          In (evidence_validator raw)
            (map (fun item => evidence_validator
              (@accepted_raw authenticated expected value item)) pool)
      end
  end.

Theorem rejected_or_duplicate_stage_preserves_state :
  forall authenticated verify verifier_sound expected value schedule stage,
    rejected_or_duplicate_stage authenticated verify verifier_sound expected value schedule stage ->
    @state_at authenticated verify verifier_sound expected value schedule
      (ContextCollecting authenticated expected value []) (S stage) =
    @state_at authenticated verify verifier_sound expected value schedule
      (ContextCollecting authenticated expected value []) stage /\
    ~ @emits_at authenticated verify verifier_sound expected value schedule
      (ContextCollecting authenticated expected value []) (S stage).
Proof.
  intros authenticated verify verifier_sound expected value schedule stage Hsafe.
  unfold rejected_or_duplicate_stage in Hsafe.
  rewrite (@state_at_next authenticated verify verifier_sound expected value schedule
    (ContextCollecting authenticated expected value []) stage).
  unfold emits_at, emission_at.
  destruct (schedule stage) as [raw |] eqn:Hinput.
  - assert (Htransition : @context_receive authenticated verify verifier_sound expected value
        (@state_at authenticated verify verifier_sound expected value schedule
          (ContextCollecting authenticated expected value []) stage) raw =
        (@state_at authenticated verify verifier_sound expected value schedule
          (ContextCollecting authenticated expected value []) stage, None)).
    { destruct Hsafe as [Hreject | Hduplicate].
      - apply unadmitted_input_preserves_state. exact Hreject.
      - destruct (@state_at authenticated verify verifier_sound expected value schedule
          (ContextCollecting authenticated expected value []) stage) as [pool |] eqn:Hstate;
          [| contradiction].
        destruct Hduplicate as [Hadmit Hin].
        eapply reachable_admitted_duplicate_preserves_state; eassumption. }
    split.
    + now rewrite Htransition.
    + intros [witness H].
      change (snd (@context_receive authenticated verify verifier_sound expected value
        (@state_at authenticated verify verifier_sound expected value schedule
          (ContextCollecting authenticated expected value []) stage) raw) = Some witness) in H.
      rewrite Htransition in H. discriminate.
  - split; [reflexivity |]. intros [witness H]. discriminate.
Qed.

Theorem rejected_or_duplicate_stages_preserve_state :
  forall authenticated verify verifier_sound expected value schedule start count,
    (forall offset, offset < count ->
      rejected_or_duplicate_stage authenticated verify verifier_sound expected value schedule (start + offset)) ->
    @state_at authenticated verify verifier_sound expected value schedule
      (ContextCollecting authenticated expected value []) (start + count) =
    @state_at authenticated verify verifier_sound expected value schedule
      (ContextCollecting authenticated expected value []) start.
Proof.
  intros authenticated verify verifier_sound expected value schedule start count.
  induction count as [| count IH]; intro Hsafe.
  - replace (start + 0) with start by lia. reflexivity.
  - replace (start + S count) with (S (start + count)) by lia.
    pose proof (@rejected_or_duplicate_stage_preserves_state authenticated verify verifier_sound
      expected value schedule (start + count) (Hsafe count ltac:(lia))) as [Hstep _].
    rewrite Hstep. apply IH. intros offset Hoffset. apply Hsafe. lia.
Qed.


Theorem distinct_toy_validators_emit_with_rejections :
  forall schedule stage gap1 gap2 first second third,
    first <> second -> first <> third -> second <> third ->
    @state_at toy_authentication toy_verify toy_verifier_sound
      (toy_context 1 1 1) X schedule toy_initial stage = toy_initial ->
    schedule stage = Some (toy_evidence first (toy_context 1 1 1)) ->
    (forall offset, offset < gap1 -> rejected_or_duplicate_stage toy_authentication toy_verify toy_verifier_sound (toy_context 1 1 1) X schedule (S stage + offset)) ->
    schedule (S stage + gap1) = Some (toy_evidence second (toy_context 1 1 1)) ->
    (forall offset, offset < gap2 -> rejected_or_duplicate_stage toy_authentication toy_verify toy_verifier_sound (toy_context 1 1 1) X schedule (S (S stage + gap1) + offset)) ->
    schedule (S (S stage + gap1) + gap2) = Some (toy_evidence third (toy_context 1 1 1)) ->
    eventually (@emits_at toy_authentication toy_verify toy_verifier_sound
      (toy_context 1 1 1) X schedule toy_initial) stage.
Proof.
  intros schedule stage gap1 gap2 first second third H12 H13 H23
    Hstate Hfirst Hidle1 Hsecond Hidle2 Hthird.
  exists (S (S (S stage + gap1) + gap2)). split; [lia |].
  unfold emits_at, emission_at. rewrite Hthird.
  pose proof (@rejected_or_duplicate_stages_preserve_state toy_authentication toy_verify
    toy_verifier_sound (toy_context 1 1 1) X schedule
    (S (S stage + gap1)) gap2 Hidle2) as Hgap2.
  pose proof (@rejected_or_duplicate_stages_preserve_state toy_authentication toy_verify
    toy_verifier_sound (toy_context 1 1 1) X schedule
    (S stage) gap1 Hidle1) as Hgap1.
  fold toy_initial in Hgap1, Hgap2.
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

Definition wrong_value_toy_evidence (member : Validator) : RawEvidence :=
  {| evidence_validator := member; evidence_context := toy_context 1 1 1; evidence_value := Y |}.

Definition rejected_value_schedule (stage : nat) : option RawEvidence :=
  let context := toy_context 1 1 1 in
  match stage with
  | 0 => Some (toy_evidence A context)
  | 1 => Some (wrong_value_toy_evidence C)
  | 2 => Some (toy_evidence B context)
  | 3 => Some (toy_evidence D context)
  | _ => None
  end.

Example wrong_value_is_rejected :
  @admit_evidence toy_authentication toy_verify toy_verifier_sound (toy_context 1 1 1) X
    (wrong_value_toy_evidence C) = None.
Proof. vm_compute. reflexivity. Qed.

Example wrong_value_does_not_prevent_emission :
  eventually (@emits_at toy_authentication toy_verify toy_verifier_sound
    (toy_context 1 1 1) X rejected_value_schedule toy_initial) 0.
Proof.
  exists 4. split; [lia |].
  unfold emits_at, emission_at, state_at, trace_receive, rejected_value_schedule,
    wrong_value_toy_evidence, toy_initial.
  eexists. vm_compute. reflexivity.
Qed.

Definition alternate_quorum_schedule (stage : nat) : option RawEvidence :=
  let context := toy_context 1 1 1 in
  match stage with
  | 0 => Some (toy_evidence A context)
  | 1 => Some (toy_evidence C context)
  | 2 => Some (toy_evidence B context)
  | _ => None
  end.

Example alternate_validator_completes_quorum :
  eventually (@emits_at toy_authentication toy_verify toy_verifier_sound
    (toy_context 1 1 1) X alternate_quorum_schedule toy_initial) 0.
Proof.
  exists 3. split; [lia |].
  unfold emits_at, emission_at, state_at, trace_receive, alternate_quorum_schedule, toy_initial.
  eexists. vm_compute. reflexivity.
Qed.
