From Stdlib Require Import Lists.List.
From Coalition Require Import Quorum JoinWitness DynamicCollector ContextCollector CollectorRuns.

Import ListNotations.

Section CollectorProvenance.

Variable authenticated : RawEvidence -> Prop.
Variable verify : RawEvidence -> bool.
Hypothesis verifier_sound : forall evidence, verify evidence = true -> authenticated evidence.
Variable expected : ConsensusContext.
Variable value : Block.

Definition evidence := AcceptedEvidence authenticated expected value.
Definition state := ContextCollectorState authenticated expected value.
Definition witness := ContextWitness authenticated expected value.
Definition raw_of := @accepted_raw authenticated expected value.
Definition receive := @context_receive authenticated verify verifier_sound expected value.
Definition run := @collector_run authenticated verify verifier_sound expected value.

Definition pool_from (allowed : list RawEvidence) (pool : list evidence) : Prop :=
  forall item, In item pool -> In (raw_of item) allowed.

Definition state_from (allowed : list RawEvidence) (current : state) : Prop :=
  match current with
  | ContextCollecting _ _ _ pool => pool_from allowed pool
  | ContextComplete _ _ _ => True
  end.

Definition witness_from (allowed : list RawEvidence) (result : witness) : Prop :=
  pool_from allowed (@context_witness_pool authenticated expected value result).

Lemma admitted_raw_is_input :
  forall raw item,
    @admit_evidence authenticated verify verifier_sound expected value raw = Some item ->
    raw_of item = raw.
Proof.
  intros raw item Hadmit.
  unfold admit_evidence in Hadmit.
  destruct (Bool.bool_dec (verify raw) true); [| discriminate].
  destruct (context_eq_dec (evidence_context raw) expected); [| discriminate].
  destruct (block_eq_dec (evidence_value raw) value); inversion Hadmit; reflexivity.
Qed.

Lemma receive_preserves_origins :
  forall allowed before raw middle output,
    state_from allowed before -> In raw allowed ->
    receive before raw = (middle, output) ->
    state_from allowed middle /\
      match output with Some result => witness_from allowed result | None => True end.
Proof.
  intros allowed before raw middle output Hfrom Hin Hreceive.
  destruct before as [pool |]; cbn -[find_eligible candidate_quorums] in Hreceive.
  - simpl in Hfrom.
    destruct (@admit_evidence authenticated verify verifier_sound expected value raw)
      as [item |] eqn:Hadmit.
    + assert (Hraw : raw_of item = raw) by (eapply admitted_raw_is_input; exact Hadmit).
      assert (Hextended : pool_from allowed (item :: pool)).
      { intros other Hother. simpl in Hother. destruct Hother as [Heq | Hother].
        - subst other. rewrite Hraw. exact Hin.
        - apply Hfrom. exact Hother. }
      destruct (in_dec validator_eq_dec (evidence_validator raw)
        (map (fun item => evidence_validator (@accepted_raw authenticated expected value item)) pool)) as [Hduplicate | Hnew].
      * destruct (find_eligible value (context_round expected)
          (map (@accepted_vote authenticated expected value) pool) candidate_quorums)
          as [[members Heligible] |]; inversion Hreceive; subst middle output; simpl;
          unfold witness_from, pool_from in *; simpl in *; auto.
      * destruct (find_eligible value (context_round expected)
          (map (@accepted_vote authenticated expected value) (item :: pool)) candidate_quorums)
          as [[members Heligible] |]; inversion Hreceive; subst middle output; simpl;
          unfold witness_from, pool_from in *; simpl in *; auto.
    + inversion Hreceive; subst. split; [exact Hfrom | exact I].
  - inversion Hreceive; subst. split; exact I.
Qed.

Theorem collector_run_preserves_origins :
  forall before inputs outputs after,
    run before inputs outputs after ->
    forall allowed,
      state_from allowed before ->
      (forall raw, In raw inputs -> In raw allowed) ->
      state_from allowed after /\ Forall (witness_from allowed) outputs.
Proof.
  intros before inputs outputs after Hrun.
  induction Hrun; intros allowed Hbefore Hinputs.
  - split; [exact Hbefore | constructor].
  - assert (Hraw : In raw allowed) by (apply Hinputs; simpl; auto).
    pose proof (receive_preserves_origins allowed before raw middle None Hbefore Hraw H)
      as [Hmiddle _].
    apply IHHrun; [exact Hmiddle |].
    intros item Hitem. apply Hinputs. simpl. auto.
  - assert (Hraw : In raw allowed) by (apply Hinputs; simpl; auto).
    pose proof (receive_preserves_origins allowed before raw middle (Some result) Hbefore Hraw H)
      as [Hmiddle Hresult].
    destruct (IHHrun allowed Hmiddle) as [Hafter Houtputs].
    + intros item Hitem. apply Hinputs. simpl. auto.
    + split; [exact Hafter | constructor; assumption].
Qed.

Corollary emitted_witness_pool_came_from_inputs :
  forall inputs outputs after result,
    run (ContextCollecting authenticated expected value []) inputs outputs after ->
    In result outputs -> witness_from inputs result.
Proof.
  intros inputs outputs after result Hrun Hin.
  pose proof (collector_run_preserves_origins
    (ContextCollecting authenticated expected value []) inputs outputs after Hrun inputs) as Horigins.
  assert (Hempty : state_from inputs (ContextCollecting authenticated expected value [])).
  { simpl. intros item Hitem. contradiction. }
  destruct (Horigins Hempty (fun _ H => H)) as [_ Hall].
  apply Forall_forall with (x := result) in Hall; assumption.
Qed.


Corollary emitted_member_evidence_came_from_inputs :
  forall inputs outputs after result member,
    run (ContextCollecting authenticated expected value []) inputs outputs after ->
    In result outputs ->
    In member (@context_witness_members authenticated expected value result) ->
    exists item : evidence,
      In item (@context_witness_pool authenticated expected value result) /\
      In (raw_of item) inputs /\
      evidence_validator (raw_of item) = member /\
      authenticated (raw_of item) /\
      evidence_context (raw_of item) = expected /\
      evidence_value (raw_of item) = value.
Proof.
  intros inputs outputs after result member Hrun Hemitted Hmember.
  pose proof (emitted_witness_pool_came_from_inputs inputs outputs after result Hrun Hemitted) as Hpool.
  destruct (@context_witness_members_have_pool_evidence authenticated expected value
    result member Hmember) as [item [Hin [Hidentity [Hauth [Hcontext Hvalue]]]]].
  exists item. repeat split; try assumption.
  apply Hpool. exact Hin.
Qed.

End CollectorProvenance.
