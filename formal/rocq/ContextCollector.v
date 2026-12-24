From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From Coalition Require Import Quorum CoalitionWitness JoinWitness DynamicCollector.

Import ListNotations.

Record ConsensusContext := {
  context_shard : nat;
  context_epoch : nat;
  context_instance : nat;
  context_round : Round;
  context_phase : nat;
  context_version : nat;
  context_configuration : nat
}.

Definition context_eq_dec : forall x y : ConsensusContext, {x = y} + {x <> y}.
Proof.
  decide equality; try apply Nat.eq_dec; apply round_eq_dec.
Defined.

Record RawEvidence := {
  evidence_validator : Validator;
  evidence_context : ConsensusContext;
  evidence_value : Block
}.

Section VerificationBoundary.

Variable authenticated : RawEvidence -> Prop.
Variable verify : RawEvidence -> bool.
Hypothesis verifier_sound : forall evidence, verify evidence = true -> authenticated evidence.

Record AcceptedEvidence (expected : ConsensusContext) (value : Block) := {
  accepted_raw : RawEvidence;
  accepted_authentication : authenticated accepted_raw;
  accepted_context : evidence_context accepted_raw = expected;
  accepted_value : evidence_value accepted_raw = value
}.

Definition admit_evidence (expected : ConsensusContext) (value : Block)
    (raw : RawEvidence) : option (AcceptedEvidence expected value).
Proof.
  destruct (bool_dec (verify raw) true) as [Hverified | Hverified].
  - destruct (context_eq_dec (evidence_context raw) expected) as [Hcontext | Hcontext].
    + destruct (block_eq_dec (evidence_value raw) value) as [Hvalue | Hvalue].
      * exact (Some {| accepted_raw := raw;
                       accepted_authentication := verifier_sound raw Hverified;
                       accepted_context := Hcontext;
                       accepted_value := Hvalue |}).
      * exact None.
    + exact None.
  - exact None.
Defined.

Definition accepted_vote (expected : ConsensusContext) (value : Block)
    (evidence : AcceptedEvidence expected value) : Vote :=
  expected_vote value (context_round expected) (evidence_validator (accepted_raw expected value evidence)).

Inductive ContextCollectorState (expected : ConsensusContext) (value : Block) :=
| ContextCollecting (pool : list (AcceptedEvidence expected value))
| ContextComplete.

Definition context_receive (expected : ConsensusContext) (value : Block)
    (state : ContextCollectorState expected value) (raw : RawEvidence)
    : ContextCollectorState expected value * option (CoalitionWitness value (context_round expected)) :=
  match state with
  | ContextComplete _ _ => (ContextComplete expected value, None)
  | ContextCollecting _ _ pool =>
      match admit_evidence expected value raw with
      | None => (state, None)
      | Some evidence =>
          let updated :=
            if in_dec validator_eq_dec (evidence_validator raw)
                 (map (fun item => evidence_validator (accepted_raw expected value item)) pool)
            then pool else evidence :: pool in
          match try_collect_witness value (context_round expected)
                  (map (accepted_vote expected value) updated) with
          | Some witness => (ContextComplete expected value, Some witness)
          | None => (ContextCollecting expected value updated, None)
          end
      end
  end.

Theorem admitted_evidence_is_authenticated_and_bound :
  forall expected value raw accepted,
    admit_evidence expected value raw = Some accepted ->
    authenticated raw /\ evidence_context raw = expected /\ evidence_value raw = value.
Proof.
  intros expected value raw accepted Hadmit.
  unfold admit_evidence in Hadmit.
  destruct (bool_dec (verify raw) true) as [Hverified | Hverified]; [| discriminate].
  destruct (context_eq_dec (evidence_context raw) expected) as [Hcontext | Hcontext]; [| discriminate].
  destruct (block_eq_dec (evidence_value raw) value) as [Hvalue | Hvalue]; [| discriminate].
  repeat split; try assumption.
  apply verifier_sound. exact Hverified.
Qed.

Theorem mismatched_context_is_not_admitted :
  forall expected value raw,
    evidence_context raw <> expected -> admit_evidence expected value raw = None.
Proof.
  intros expected value raw Hwrong.
  unfold admit_evidence.
  destruct (bool_dec (verify raw) true) as [Hverified | Hverified]; [| reflexivity].
  destruct (context_eq_dec (evidence_context raw) expected); [contradiction | reflexivity].
Qed.

Theorem unverified_evidence_is_not_admitted :
  forall expected value raw,
    verify raw = false -> admit_evidence expected value raw = None.
Proof.
  intros expected value raw Hverified.
  unfold admit_evidence.
  destruct (bool_dec (verify raw) true) as [Htrue | Hfalse].
  - exfalso. congruence.
  - reflexivity.
Qed.

Theorem accepted_pool_is_bound :
  forall expected value (pool : list (AcceptedEvidence expected value)) evidence,
    In evidence pool ->
    authenticated (accepted_raw expected value evidence) /\
    evidence_context (accepted_raw expected value evidence) = expected /\
    evidence_value (accepted_raw expected value evidence) = value.
Proof.
  intros expected value pool evidence _.
  repeat split.
  - exact (accepted_authentication expected value evidence).
  - exact (accepted_context expected value evidence).
  - exact (accepted_value expected value evidence).
Qed.


Theorem collector_rejects_wrong_context :
  forall expected value state raw,
    evidence_context raw <> expected ->
    context_receive expected value state raw = (state, None).
Proof.
  intros expected value state raw Hwrong.
  destruct state as [pool |]; simpl; [| reflexivity].
  rewrite (mismatched_context_is_not_admitted expected value raw Hwrong).
  reflexivity.
Qed.

Theorem completed_context_collector_emits_nothing :
  forall expected value raw,
    context_receive expected value (ContextComplete expected value) raw =
      (ContextComplete expected value, None).
Proof. reflexivity. Qed.

End VerificationBoundary.

Definition toy_context (epoch instance phase : nat) : ConsensusContext :=
  {| context_shard := 1; context_epoch := epoch; context_instance := instance;
     context_round := R0; context_phase := phase; context_version := 1;
     context_configuration := 1 |}.

Definition toy_evidence (member : Validator) (context : ConsensusContext) : RawEvidence :=
  {| evidence_validator := member; evidence_context := context; evidence_value := X |}.

Definition toy_authentication (_ : RawEvidence) : Prop := True.
Definition toy_verify (_ : RawEvidence) : bool := true.
Definition toy_verifier_sound : forall evidence, toy_verify evidence = true -> toy_authentication evidence :=
  fun _ _ => I.

Definition reject_verify (_ : RawEvidence) : bool := false.
Definition reject_verifier_sound : forall evidence, reject_verify evidence = true -> toy_authentication evidence :=
  fun _ _ => I.

Example different_epoch_is_rejected :
  @admit_evidence toy_authentication toy_verify toy_verifier_sound (toy_context 1 1 1) X
    (toy_evidence A (toy_context 2 1 1)) = None.
Proof. vm_compute. reflexivity. Qed.

Example different_phase_is_rejected :
  @admit_evidence toy_authentication toy_verify toy_verifier_sound (toy_context 1 1 1) X
    (toy_evidence A (toy_context 1 1 2)) = None.
Proof. vm_compute. reflexivity. Qed.

Example different_instance_is_rejected :
  @admit_evidence toy_authentication toy_verify toy_verifier_sound (toy_context 1 1 1) X
    (toy_evidence A (toy_context 1 2 1)) = None.
Proof. vm_compute. reflexivity. Qed.

Example verifier_rejection_does_not_change_state :
  @context_receive toy_authentication reject_verify reject_verifier_sound
    (toy_context 1 1 1) X
    (ContextCollecting toy_authentication (toy_context 1 1 1) X [])
    (toy_evidence A (toy_context 1 1 1)) =
  (ContextCollecting toy_authentication (toy_context 1 1 1) X [], None).
Proof. vm_compute. reflexivity. Qed.

Example matching_context_collects_abd :
  let context := toy_context 1 1 1 in
  let first := fst (@context_receive toy_authentication toy_verify toy_verifier_sound
    context X (ContextCollecting toy_authentication context X []) (toy_evidence A context)) in
  let second := fst (@context_receive toy_authentication toy_verify toy_verifier_sound
    context X first (toy_evidence B context)) in
  match @context_receive toy_authentication toy_verify toy_verifier_sound
      context X second (toy_evidence D context) with
  | (ContextComplete _ _ _, Some witness) => witness_members X R0 witness = [A; B; D]
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.
