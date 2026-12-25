From Coalition Require Import Truth Propositional Frames.

Inductive SpatialFormula :=
| LocalFormula (formula : Formula)
| SomeMember (formula : SpatialFormula)
| EveryMember (formula : SpatialFormula)
| SomeOpen (formula : SpatialFormula)
| EveryOpen (formula : SpatialFormula)
| Tomorrow (formula : SpatialFormula)
| Yesterday (formula : SpatialFormula).

Fixpoint spatial_holds {P : Type} (frame : Frame P) (valuation : LabelValuation P)
    (stage : nat) (point : P) (current : ParticipantSet P)
    (formula : SpatialFormula) (threshold : Threshold) : Prop :=
  match formula with
  | LocalFormula f =>
      holds_at (evaluate (fun atom => atom_value valuation stage point current atom) f) threshold
  | SomeMember f =>
      exists member, current member /\ spatial_holds frame valuation stage member current f threshold
  | EveryMember f =>
      forall member, current member -> spatial_holds frame valuation stage member current f threshold
  | SomeOpen f =>
      exists chosen, actionable frame chosen /\ spatial_holds frame valuation stage point chosen f threshold
  | EveryOpen f =>
      forall chosen, actionable frame chosen -> spatial_holds frame valuation stage point chosen f threshold
  | Tomorrow f => spatial_holds frame valuation (S stage) point current f threshold
  | Yesterday f =>
      match stage with
      | O => False
      | S previous => spatial_holds frame valuation previous point current f threshold
      end
  end.

Definition spatial_at {P : Type} {frame : Frame P}
    (valuation : LabelValuation P) (label : Label frame)
    (formula : SpatialFormula) (threshold : Threshold) : Prop :=
  spatial_holds frame valuation (label_stage label) (label_point label)
    (label_open label) formula threshold.

Definition coalition (formula : SpatialFormula) := SomeOpen (EveryMember formula).
Definition distributed (formula : SpatialFormula) := EveryOpen (SomeMember formula).

Theorem coalition_threshold_characterization :
  forall P (frame : Frame P) valuation (label : Label frame) formula threshold,
    spatial_at valuation label (coalition formula) threshold <->
    exists chosen, actionable frame chosen /\
      forall member, chosen member ->
        spatial_holds frame valuation (label_stage label) member chosen formula threshold.
Proof. reflexivity. Qed.

Theorem distributed_threshold_characterization :
  forall P (frame : Frame P) valuation (label : Label frame) formula threshold,
    spatial_at valuation label (distributed formula) threshold <->
    forall chosen, actionable frame chosen ->
      exists member, chosen member /\
        spatial_holds frame valuation (label_stage label) member chosen formula threshold.
Proof. reflexivity. Qed.

Theorem spatial_definite_implies_designated :
  forall formula P (frame : Frame P) valuation stage point current,
    spatial_holds frame valuation stage point current formula ThresholdT ->
    spatial_holds frame valuation stage point current formula ThresholdB.
Proof.
  induction formula; intros P frame valuation stage point current H; simpl in *.
  - eapply definite_implies_designated. exact H.
  - destruct H as [member [Hin Hvalue]]. exists member. split; [exact Hin |].
    eapply IHformula. exact Hvalue.
  - intros member Hin. eapply IHformula. apply H. exact Hin.
  - destruct H as [chosen [Hopen Hvalue]]. exists chosen. split; [exact Hopen |].
    eapply IHformula. exact Hvalue.
  - intros chosen Hopen. eapply IHformula. apply H. exact Hopen.
  - eapply IHformula. exact H.
  - destruct stage; [contradiction |]. eapply IHformula. exact H.
Qed.

Theorem coalition_independent_of_observer :
  forall P (frame : Frame P) valuation stage point1 point2 open1 open2 formula threshold,
    spatial_holds frame valuation stage point1 open1 (coalition formula) threshold <->
    spatial_holds frame valuation stage point2 open2 (coalition formula) threshold.
Proof. reflexivity. Qed.

Example observer_outside_open_sees_coalition :
  spatial_at bool_valuation nonmember_label (coalition (LocalFormula (Atom 0))) ThresholdT.
Proof.
  cbn [spatial_at coalition spatial_holds].
  exists (fun point : bool => point = true).
  split.
  - split; [exact I | exists true; reflexivity].
  - intros point Hpoint. subst point. simpl. unfold holds_at. simpl. auto.
Qed.

Theorem tomorrow_at_next_stage :
  forall P (frame : Frame P) valuation stage point current formula threshold,
    spatial_holds frame valuation stage point current (Tomorrow formula) threshold <->
    spatial_holds frame valuation (S stage) point current formula threshold.
Proof. reflexivity. Qed.

Theorem yesterday_at_successor :
  forall P (frame : Frame P) valuation stage point current formula threshold,
    spatial_holds frame valuation (S stage) point current (Yesterday formula) threshold <->
    spatial_holds frame valuation stage point current formula threshold.
Proof. reflexivity. Qed.

Theorem yesterday_at_zero :
  forall P (frame : Frame P) valuation point current formula threshold,
    ~ spatial_holds frame valuation 0 point current (Yesterday formula) threshold.
Proof. simpl. auto. Qed.

Definition stage_valuation : LabelValuation bool.
Proof.
  refine {| atom_value := fun stage _ _ _ =>
    match stage with O => TruthF | S _ => TruthT end |}.
  intros. reflexivity.
Defined.

Example tomorrow_can_hold_when_current_does_not :
  spatial_holds bool_frame stage_valuation 0 false set_full
    (Tomorrow (LocalFormula (Atom 0))) ThresholdT /\
  ~ spatial_holds bool_frame stage_valuation 0 false set_full
    (LocalFormula (Atom 0)) ThresholdT.
Proof. simpl. unfold holds_at. simpl. split; auto; intro H; inversion H. Qed.

Example yesterday_checks_previous_stage :
  spatial_holds bool_frame stage_valuation 2 false set_full
    (Yesterday (LocalFormula (Atom 0))) ThresholdT /\
  ~ spatial_holds bool_frame stage_valuation 1 false set_full
    (Yesterday (LocalFormula (Atom 0))) ThresholdT.
Proof. simpl. unfold holds_at. simpl. split; auto; intro H; inversion H. Qed.
