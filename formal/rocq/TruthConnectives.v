From Stdlib Require Import Arith.PeanoNat Lia.
From Coalition Require Import Truth.

Definition truth_and (left right : TruthValue) : TruthValue :=
  match left, right with
  | TruthF, _ | _, TruthF => TruthF
  | TruthB, _ | _, TruthB => TruthB
  | TruthT, TruthT => TruthT
  end.

Definition truth_or (left right : TruthValue) : TruthValue :=
  match left, right with
  | TruthT, _ | _, TruthT => TruthT
  | TruthB, _ | _, TruthB => TruthB
  | TruthF, TruthF => TruthF
  end.

Definition truth_not (value : TruthValue) : TruthValue :=
  match value with
  | TruthF => TruthT
  | TruthB => TruthB
  | TruthT => TruthF
  end.

Definition truth_test (value : TruthValue) : TruthValue :=
  match value with
  | TruthT => TruthT
  | TruthF | TruthB => TruthF
  end.

Theorem truth_and_is_minimum :
  forall left right,
    truth_rank (truth_and left right) = Nat.min (truth_rank left) (truth_rank right).
Proof. intros [] []; reflexivity. Qed.

Theorem truth_or_is_maximum :
  forall left right,
    truth_rank (truth_or left right) = Nat.max (truth_rank left) (truth_rank right).
Proof. intros [] []; reflexivity. Qed.

Theorem truth_not_reverses_order :
  forall left right,
    truth_rank left <= truth_rank right ->
    truth_rank (truth_not right) <= truth_rank (truth_not left).
Proof. intros [] [] H; simpl in *; lia. Qed.

Theorem truth_and_threshold :
  forall left right threshold,
    holds_at (truth_and left right) threshold <->
    holds_at left threshold /\ holds_at right threshold.
Proof. intros [] [] []; unfold holds_at; simpl; lia. Qed.

Theorem truth_or_threshold :
  forall left right threshold,
    holds_at (truth_or left right) threshold <->
    holds_at left threshold \/ holds_at right threshold.
Proof. intros [] [] []; unfold holds_at; simpl; lia. Qed.

Theorem truth_not_at_t :
  forall value, holds_at (truth_not value) ThresholdT <-> ~ holds_at value ThresholdB.
Proof. intros []; unfold holds_at; simpl; lia. Qed.

Theorem truth_not_at_b :
  forall value, holds_at (truth_not value) ThresholdB <-> ~ holds_at value ThresholdT.
Proof. intros []; unfold holds_at; simpl; lia. Qed.

Theorem truth_test_threshold :
  forall value threshold,
    holds_at (truth_test value) threshold <-> holds_at value ThresholdT.
Proof. intros [] []; unfold holds_at; simpl; lia. Qed.

Example negation_preserves_b : truth_not TruthB = TruthB.
Proof. reflexivity. Qed.

Example exact_true_rejects_b : truth_test TruthB = TruthF.
Proof. reflexivity. Qed.
