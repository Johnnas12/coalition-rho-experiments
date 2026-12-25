From Stdlib Require Import Arith.PeanoNat.
From Coalition Require Import Truth TruthConnectives.

Inductive Formula :=
| Atom (name : nat)
| Constant (value : TruthValue)
| And (lhs rhs : Formula)
| Or (lhs rhs : Formula)
| Not (formula : Formula)
| ExactTrue (formula : Formula).

Definition Valuation := nat -> TruthValue.

Fixpoint evaluate (valuation : Valuation) (formula : Formula) : TruthValue :=
  match formula with
  | Atom name => valuation name
  | Constant value => value
  | And lhs rhs => truth_and (evaluate valuation lhs) (evaluate valuation rhs)
  | Or lhs rhs => truth_or (evaluate valuation lhs) (evaluate valuation rhs)
  | Not inner => truth_not (evaluate valuation inner)
  | ExactTrue inner => truth_test (evaluate valuation inner)
  end.

Fixpoint threshold_meaning (valuation : Valuation) (formula : Formula)
    (threshold : Threshold) : Prop :=
  match formula with
  | Atom name => holds_at (valuation name) threshold
  | Constant value => holds_at value threshold
  | And lhs rhs =>
      threshold_meaning valuation lhs threshold /\ threshold_meaning valuation rhs threshold
  | Or lhs rhs =>
      threshold_meaning valuation lhs threshold \/ threshold_meaning valuation rhs threshold
  | Not inner =>
      match threshold with
      | ThresholdB => ~ threshold_meaning valuation inner ThresholdT
      | ThresholdT => ~ threshold_meaning valuation inner ThresholdB
      end
  | ExactTrue inner => threshold_meaning valuation inner ThresholdT
  end.

Theorem threshold_meaning_matches_evaluation :
  forall valuation formula threshold,
    threshold_meaning valuation formula threshold <->
    holds_at (evaluate valuation formula) threshold.
Proof.
  intros valuation formula. induction formula; intros threshold; simpl.
  - reflexivity.
  - reflexivity.
  - rewrite IHformula1, IHformula2. symmetry. apply truth_and_threshold.
  - rewrite IHformula1, IHformula2. symmetry. apply truth_or_threshold.
  - destruct threshold; simpl; rewrite IHformula; symmetry.
    + apply truth_not_at_b.
    + apply truth_not_at_t.
  - rewrite IHformula. symmetry. apply truth_test_threshold.
Qed.

Definition example_valuation (name : nat) : TruthValue :=
  if Nat.eqb name 0 then TruthT else TruthB.

Definition example_formula : Formula := And (Atom 0) (Not (Atom 1)).

Example example_formula_evaluates_to_b :
  evaluate example_valuation example_formula = TruthB.
Proof. reflexivity. Qed.

Example example_formula_designated_not_definite :
  threshold_meaning example_valuation example_formula ThresholdB /\
  ~ threshold_meaning example_valuation example_formula ThresholdT.
Proof.
  rewrite !threshold_meaning_matches_evaluation.
  change (holds_at TruthB ThresholdB /\ ~ holds_at TruthB ThresholdT).
  exact truth_b_is_designated_but_not_definite.
Qed.
