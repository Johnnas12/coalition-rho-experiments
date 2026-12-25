From Stdlib Require Import Lia Arith.PeanoNat.
From Coalition Require Import Truth Frames Spatial.

Definition eventually (holds : nat -> Prop) (stage : nat) : Prop :=
  exists future, stage < future /\ holds future.

Definition always (holds : nat -> Prop) (stage : nat) : Prop :=
  forall future, stage < future -> holds future.

Definition eventual_step (holds candidate : nat -> Prop) (stage : nat) : Prop :=
  holds (S stage) \/ candidate (S stage).

Definition always_step (holds candidate : nat -> Prop) (stage : nat) : Prop :=
  holds (S stage) /\ candidate (S stage).

Theorem eventually_unfold : forall holds stage,
  eventually holds stage <-> eventual_step holds (eventually holds) stage.
Proof.
  intros holds stage. unfold eventually, eventual_step. split.
  - intros [future [Hfuture Hholds]].
    destruct (Nat.eq_dec future (S stage)) as [Heq | Hneq].
    + left. now subst.
    + right. exists future. split; [lia | exact Hholds].
  - intros [Hnext | [future [Hfuture Hholds]]].
    + exists (S stage). split; [lia | exact Hnext].
    + exists future. split; [lia | exact Hholds].
Qed.

Theorem eventually_least : forall holds candidate,
  (forall stage, eventual_step holds candidate stage -> candidate stage) ->
  forall stage, eventually holds stage -> candidate stage.
Proof.
  intros holds candidate Hclosed stage [future [Hfuture Hholds]].
  assert (Hbounded : forall distance start,
    future = start + S distance -> candidate start).
  { intro distance. induction distance as [| distance IH]; intros start Heq.
    - apply Hclosed. left. replace (S start) with future by lia. exact Hholds.
    - apply Hclosed. right. apply IH. lia. }
  eapply Hbounded with (distance := future - S stage). lia.
Qed.

Theorem always_unfold : forall holds stage,
  always holds stage <-> always_step holds (always holds) stage.
Proof.
  intros holds stage. unfold always, always_step. split.
  - intro H. split; [apply H; lia |]. intros future Hfuture. apply H. lia.
  - intros [Hnext Hlater] future Hfuture.
    destruct (Nat.eq_dec future (S stage)) as [Heq | Hneq].
    + subst. exact Hnext.
    + apply Hlater. lia.
Qed.

Theorem always_greatest : forall holds candidate,
  (forall stage, candidate stage -> always_step holds candidate stage) ->
  forall stage, candidate stage -> always holds stage.
Proof.
  intros holds candidate Hclosed stage Hcandidate future Hfuture.
  assert (Hbounded : forall distance start,
    future = start + S distance -> candidate start -> holds future).
  { intro distance. induction distance as [| distance IH]; intros start Heq Hstart.
    - destruct (Hclosed start Hstart) as [Hnext _]. replace future with (S start) by lia. exact Hnext.
    - destruct (Hclosed start Hstart) as [_ Hnext]. eapply (IH (S start)); [lia | exact Hnext]. }
  eapply (Hbounded (future - S stage) stage); [lia | exact Hcandidate].
Qed.

Definition eventually_formula {P : Type} (frame : Frame P) (valuation : LabelValuation P)
    (point : P) (current : ParticipantSet P) (formula : SpatialFormula) (threshold : Threshold) :=
  eventually (fun stage => spatial_holds frame valuation stage point current formula threshold).

Definition always_formula {P : Type} (frame : Frame P) (valuation : LabelValuation P)
    (point : P) (current : ParticipantSet P) (formula : SpatialFormula) (threshold : Threshold) :=
  always (fun stage => spatial_holds frame valuation stage point current formula threshold).

Example eventuality_is_strict : ~ eventually (fun stage => stage = 0) 0.
Proof. intros [future [Hfuture Heq]]. lia. Qed.

Example eventuality_at_later_stage : eventually (fun stage => stage = 2) 0.
Proof. exists 2. split; lia. Qed.

Example always_excludes_current : always (fun stage => stage > 0) 0.
Proof. intros future Hfuture. exact Hfuture. Qed.

Example always_requires_all_future_stages : ~ always (fun stage => stage <> 2) 0.
Proof. intro H. specialize (H 2 ltac:(lia)). apply H. reflexivity. Qed.
