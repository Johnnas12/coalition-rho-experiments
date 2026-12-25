From Stdlib Require Import Arith.PeanoNat Lia.

Inductive TruthValue :=
| TruthF
| TruthB
| TruthT.

Inductive Threshold :=
| ThresholdB
| ThresholdT.

Definition truth_rank (value : TruthValue) : nat :=
  match value with
  | TruthF => 0
  | TruthB => 1
  | TruthT => 2
  end.

Definition threshold_rank (threshold : Threshold) : nat :=
  match threshold with
  | ThresholdB => 1
  | ThresholdT => 2
  end.

Definition holds_at (value : TruthValue) (threshold : Threshold) : Prop :=
  threshold_rank threshold <= truth_rank value.

Definition threshold_bits (value : TruthValue) : bool * bool :=
  match value with
  | TruthF => (false, false)
  | TruthB => (true, false)
  | TruthT => (true, true)
  end.

Theorem definite_implies_designated :
  forall value, holds_at value ThresholdT -> holds_at value ThresholdB.
Proof.
  intros value H. unfold holds_at in *. simpl in *. lia.
Qed.

Theorem designated_does_not_imply_definite :
  ~ (forall value, holds_at value ThresholdB -> holds_at value ThresholdT).
Proof.
  intro H.
  specialize (H TruthB).
  unfold holds_at in H. simpl in H. lia.
Qed.

Theorem threshold_b_bit_correct :
  forall value, fst (threshold_bits value) = true <-> holds_at value ThresholdB.
Proof.
  destruct value; unfold holds_at; simpl; split; intros H; try discriminate; try lia; reflexivity.
Qed.

Theorem threshold_t_bit_correct :
  forall value, snd (threshold_bits value) = true <-> holds_at value ThresholdT.
Proof.
  destruct value; unfold holds_at; simpl; split; intros H; try discriminate; try lia; reflexivity.
Qed.

Theorem threshold_encoding_coherent :
  forall value,
    snd (threshold_bits value) = true -> fst (threshold_bits value) = true.
Proof.
  intros value H.
  apply threshold_t_bit_correct in H.
  apply threshold_b_bit_correct.
  apply definite_implies_designated. exact H.
Qed.

Example truth_b_is_designated_but_not_definite :
  holds_at TruthB ThresholdB /\ ~ holds_at TruthB ThresholdT.
Proof.
  unfold holds_at. simpl. lia.
Qed.
