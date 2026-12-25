From Stdlib Require Import Lists.List Lia.
From Coalition Require Import Quorum JoinWitness DynamicCollector ContextCollector.

Import ListNotations.

Section CollectorRuns.

Variable authenticated : RawEvidence -> Prop.
Variable verify : RawEvidence -> bool.
Hypothesis verifier_sound : forall evidence, verify evidence = true -> authenticated evidence.
Variable expected : ConsensusContext.
Variable value : Block.

Definition state := ContextCollectorState authenticated expected value.
Definition witness := ContextWitness authenticated expected value.
Definition receive := @context_receive authenticated verify verifier_sound expected value.
Definition complete := ContextComplete authenticated expected value.

Inductive collector_run : state -> list RawEvidence -> list witness -> state -> Prop :=
| RunEnd : forall current, collector_run current [] [] current
| RunNoEmission : forall before raw inputs middle outputs after,
    receive before raw = (middle, None) ->
    collector_run middle inputs outputs after ->
    collector_run before (raw :: inputs) outputs after
| RunEmission : forall before raw inputs middle result outputs after,
    receive before raw = (middle, Some result) ->
    collector_run middle inputs outputs after ->
    collector_run before (raw :: inputs) (result :: outputs) after.


Theorem collector_run_exists :
  forall before inputs, exists outputs after,
    collector_run before inputs outputs after.
Proof.
  intros before inputs. revert before.
  induction inputs as [| raw rest IH]; intros current.
  - exists [], current. constructor.
  - destruct (receive current raw) as [middle [result |]] eqn:Hreceive.
    + destruct (IH middle) as [outputs [after Hrun]].
      exists (result :: outputs), after. eapply RunEmission; eassumption.
    + destruct (IH middle) as [outputs [after Hrun]].
      exists outputs, after. eapply RunNoEmission; eassumption.
Qed.

Lemma emission_completes_collector :
  forall before raw middle result,
    receive before raw = (middle, Some result) -> middle = complete.
Proof.
  intros before raw middle result Hreceive.
  destruct before as [pool |]; cbn -[find_eligible candidate_quorums] in Hreceive;
    [| discriminate].
  destruct (@admit_evidence authenticated verify verifier_sound expected value raw)
    as [evidence |]; [| discriminate].
  destruct (in_dec validator_eq_dec (evidence_validator raw)
    (map (fun item => evidence_validator
      (@accepted_raw authenticated expected value item)) pool)) as [Hduplicate | Hnew].
  - destruct (find_eligible value (context_round expected)
      (map (@accepted_vote authenticated expected value) pool) candidate_quorums)
      as [[members Heligible] |]; inversion Hreceive; reflexivity.
  - destruct (find_eligible value (context_round expected)
      (map (@accepted_vote authenticated expected value) (evidence :: pool)) candidate_quorums)
      as [[members Heligible] |]; inversion Hreceive; reflexivity.
Qed.

Lemma completed_run_has_no_emissions :
  forall inputs outputs after,
    collector_run complete inputs outputs after -> outputs = [].
Proof.
  intros inputs outputs after Hrun.
  remember complete as before eqn:Hbefore.
  induction Hrun; subst.
  - reflexivity.
  - unfold receive, complete in H. simpl in H. inversion H; subst.
    apply IHHrun. reflexivity.
  - unfold receive, complete in H. simpl in H. discriminate.
Qed.

Theorem collector_run_emits_at_most_once :
  forall before inputs outputs after,
    collector_run before inputs outputs after -> length outputs <= 1.
Proof.
  intros before inputs outputs after Hrun.
  induction Hrun.
  - simpl. lia.
  - exact IHHrun.
  - pose proof (emission_completes_collector before raw middle result H) as Hcomplete.
    subst middle.
    pose proof (completed_run_has_no_emissions inputs outputs after Hrun) as Houtputs.
    subst outputs. simpl. lia.
Qed.


Definition distinct_state (current : state) : Prop :=
  match current with
  | ContextCollecting _ _ _ pool =>
      NoDup (map (fun item => evidence_validator
        (@accepted_raw authenticated expected value item)) pool)
  | ContextComplete _ _ _ => True
  end.

Lemma receive_preserves_distinct_state :
  forall before raw middle output,
    distinct_state before -> receive before raw = (middle, output) ->
    distinct_state middle.
Proof.
  intros before raw middle output Hdistinct Hreceive.
  destruct before as [pool |]; cbn -[find_eligible candidate_quorums] in Hreceive.
  - simpl in Hdistinct.
    destruct (@admit_evidence authenticated verify verifier_sound expected value raw)
      as [evidence |] eqn:Hadmit.
    + destruct (in_dec validator_eq_dec (evidence_validator raw)
        (map (fun item => evidence_validator
          (@accepted_raw authenticated expected value item)) pool)) as [Hduplicate | Hnew].
      * destruct (find_eligible value (context_round expected)
          (map (@accepted_vote authenticated expected value) pool) candidate_quorums)
          as [[members Heligible] |]; inversion Hreceive; subst; simpl; auto.
      * destruct (find_eligible value (context_round expected)
          (map (@accepted_vote authenticated expected value) (evidence :: pool)) candidate_quorums)
          as [[members Heligible] |]; inversion Hreceive; subst; simpl; auto.
        constructor; [| exact Hdistinct].
        assert (Hraw : @accepted_raw authenticated expected value evidence = raw).
        { unfold admit_evidence in Hadmit.
          destruct (Bool.bool_dec (verify raw) true); [| discriminate].
          destruct (context_eq_dec (evidence_context raw) expected); [| discriminate].
          destruct (block_eq_dec (evidence_value raw) value); inversion Hadmit; reflexivity. }
        rewrite Hraw. exact Hnew.
    + inversion Hreceive; subst. exact Hdistinct.
  - inversion Hreceive; subst. exact I.
Qed.

Theorem collector_run_preserves_distinct_state :
  forall before inputs outputs after,
    distinct_state before -> collector_run before inputs outputs after ->
    distinct_state after.
Proof.
  intros before inputs outputs after Hdistinct Hrun.
  induction Hrun.
  - exact Hdistinct.
  - apply IHHrun. eapply receive_preserves_distinct_state; eassumption.
  - apply IHHrun. eapply receive_preserves_distinct_state; eassumption.
Qed.

Corollary collector_run_from_empty_has_distinct_state :
  forall inputs outputs after,
    collector_run (ContextCollecting authenticated expected value []) inputs outputs after ->
    distinct_state after.
Proof.
  intros inputs outputs after Hrun.
  apply (collector_run_preserves_distinct_state
    (ContextCollecting authenticated expected value []) inputs outputs after).
  - simpl. constructor.
  - exact Hrun.
Qed.

End CollectorRuns.
