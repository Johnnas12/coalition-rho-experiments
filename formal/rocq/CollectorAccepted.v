From Stdlib Require Import Lists.List.
From Coalition Require Import Quorum JoinWitness DynamicCollector ContextCollector.

Import ListNotations.

Section AcceptedTransition.

Variable authenticated : RawEvidence -> Prop.
Variable verify : RawEvidence -> bool.
Hypothesis verifier_sound : forall evidence, verify evidence = true -> authenticated evidence.
Variable expected : ConsensusContext.
Variable value : Block.

Definition pool_members (pool : list (AcceptedEvidence authenticated expected value)) : list Validator :=
  map (fun item => evidence_validator (@accepted_raw authenticated expected value item)) pool.

Theorem new_admitted_validator_is_recorded_or_emitted :
  forall pool raw accepted,
    @admit_evidence authenticated verify verifier_sound expected value raw = Some accepted ->
    ~ In (evidence_validator raw) (pool_members pool) ->
    @context_receive authenticated verify verifier_sound expected value
      (ContextCollecting authenticated expected value pool) raw =
      (ContextCollecting authenticated expected value (accepted :: pool), None) \/
    exists witness,
      @context_receive authenticated verify verifier_sound expected value
        (ContextCollecting authenticated expected value pool) raw =
        (ContextComplete authenticated expected value, Some witness).
Proof.
  intros pool raw accepted Hadmit Hnew.
  unfold context_receive. rewrite Hadmit.
  unfold pool_members in Hnew.
  destruct (in_dec validator_eq_dec (evidence_validator raw)
    (map (fun item => evidence_validator (@accepted_raw authenticated expected value item)) pool))
    as [Hin | Hnotin].
  - contradiction.
  - destruct (find_eligible value (context_round expected)
      (map (@accepted_vote authenticated expected value) (accepted :: pool)) candidate_quorums)
      as [[members Heligible] |] eqn:Hfind.
    + right. eexists. reflexivity.
    + left. reflexivity.
Qed.

End AcceptedTransition.
