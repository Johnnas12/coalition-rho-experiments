From Stdlib Require Import Lists.List.
From Coalition Require Import Truth Propositional.

Import ListNotations.

Definition ParticipantSet (participant : Type) := participant -> Prop.

Definition set_empty {participant : Type} : ParticipantSet participant := fun _ => False.
Definition set_full {participant : Type} : ParticipantSet participant := fun _ => True.

Definition set_union {participant : Type}
    (family : ParticipantSet participant -> Prop) : ParticipantSet participant :=
  fun point => exists open_set, family open_set /\ open_set point.

Record Frame (participant : Type) := {
  frame_participants : list participant;
  frame_complete : forall point, In point frame_participants;
  frame_distinct : NoDup frame_participants;
  frame_nonempty : exists point : participant, True;
  frame_open : ParticipantSet participant -> Prop;
  frame_open_extensional : forall left right,
    (forall point, left point <-> right point) -> frame_open left -> frame_open right;
  frame_empty_open : frame_open set_empty;
  frame_full_open : frame_open set_full;
  frame_union_open : forall family,
    (forall open_set, family open_set -> frame_open open_set) ->
    frame_open (set_union family)
}.

Arguments frame_open {participant} _ _.
Arguments frame_empty_open {participant} _.
Arguments frame_full_open {participant} _.
Arguments frame_union_open {participant} _ _ _.

Definition actionable {participant : Type} (frame : Frame participant)
    (open_set : ParticipantSet participant) : Prop :=
  frame_open frame open_set /\ exists point, open_set point.

Record Label {participant : Type} (frame : Frame participant) := {
  label_stage : nat;
  label_point : participant;
  label_open : ParticipantSet participant;
  label_actionable : actionable frame label_open
}.

Arguments label_stage {participant frame} _.
Arguments label_point {participant frame} _.
Arguments label_open {participant frame} _ _.

Record LabelValuation (participant : Type) := {
  atom_value : nat -> participant -> ParticipantSet participant -> nat -> TruthValue;
  atom_open_extensional : forall stage point left right atom,
    (forall member, left member <-> right member) ->
    atom_value stage point left atom = atom_value stage point right atom
}.

Arguments atom_value {participant} _ _ _ _ _.

Definition valuation_at {participant : Type} {frame : Frame participant}
    (valuation : LabelValuation participant) (label : Label frame) : Valuation :=
  fun atom => atom_value valuation (label_stage label) (label_point label) (label_open label) atom.

Definition evaluate_at {participant : Type} {frame : Frame participant}
    (valuation : LabelValuation participant) (label : Label frame)
    (formula : Formula) : TruthValue :=
  evaluate (valuation_at valuation label) formula.

Definition threshold_at {participant : Type} {frame : Frame participant}
    (valuation : LabelValuation participant) (label : Label frame)
    (formula : Formula) (threshold : Threshold) : Prop :=
  threshold_meaning (valuation_at valuation label) formula threshold.

Theorem labelled_threshold_matches_evaluation :
  forall participant (frame : Frame participant) valuation (label : Label frame)
    formula threshold,
    threshold_at valuation label formula threshold <->
    holds_at (evaluate_at valuation label formula) threshold.
Proof.
  intros. apply threshold_meaning_matches_evaluation.
Qed.

Definition bool_frame : Frame bool.
Proof.
  refine {| frame_participants := [true; false]; frame_open := fun _ => True |}.
  - intros []. all: simpl; auto.
  - repeat constructor; simpl; intuition discriminate.
  - exists true. exact I.
  - intros. exact I.
  - exact I.
  - exact I.
  - intros. exact I.
Defined.

Definition nonmember_label : Label bool_frame.
Proof.
  refine {| label_stage := 0; label_point := false; label_open := fun point => point = true |}.
  split.
  - exact I.
  - exists true. reflexivity.
Defined.

Example label_point_need_not_be_in_open :
  ~ label_open nonmember_label (label_point nonmember_label).
Proof. simpl. discriminate. Qed.

Definition empty_sets_only (open_set : ParticipantSet unit) : Prop :=
  forall point, ~ open_set point.

Example empty_sets_only_is_not_a_frame :
  ~ exists frame : Frame unit,
    forall open_set, frame_open frame open_set <-> empty_sets_only open_set.
Proof.
  intros [frame Hopen].
  specialize (Hopen set_full).
  pose proof (proj1 Hopen (frame_full_open frame)) as Hempty.
  specialize (Hempty tt). apply Hempty. exact I.
Qed.

Definition set_pair_union {participant : Type}
    (first second : ParticipantSet participant) : ParticipantSet participant :=
  fun point => first point \/ second point.

Theorem pair_union_is_open :
  forall participant (frame : Frame participant) first second,
    frame_open frame first -> frame_open frame second ->
    frame_open frame (set_pair_union first second).
Proof.
  intros participant frame first second Hfirst Hsecond.
  set (family := fun candidate : ParticipantSet participant => candidate = first \/ candidate = second).
  assert (Hunion : frame_open frame (set_union family)).
  { apply frame_union_open. intros candidate [Heq | Heq]; subst; assumption. }
  eapply (@frame_open_extensional participant frame (set_union family)
    (set_pair_union first second)); [| exact Hunion].
  intros point. unfold set_union, set_pair_union, family.
  split.
  - intros [candidate [[Heq | Heq] Hpoint]]; subst; auto.
  - intros [Hfirstpoint | Hsecondpoint].
    + exists first. split; [left; reflexivity | exact Hfirstpoint].
    + exists second. split; [right; reflexivity | exact Hsecondpoint].
Qed.

Inductive ExampleParticipant := ExampleA | ExampleB | ExampleC.

Definition singleton_a : ParticipantSet ExampleParticipant := fun point => point = ExampleA.
Definition singleton_b : ParticipantSet ExampleParticipant := fun point => point = ExampleB.

Definition empty_full_or_one_singleton (open_set : ParticipantSet ExampleParticipant) : Prop :=
  (forall point, ~ open_set point) \/
  (forall point, open_set point) \/
  (forall point, open_set point <-> singleton_a point) \/
  (forall point, open_set point <-> singleton_b point).

Example non_union_closed_opens_are_not_a_frame :
  ~ exists frame : Frame ExampleParticipant,
    forall open_set, frame_open frame open_set <-> empty_full_or_one_singleton open_set.
Proof.
  intros [frame Hframe].
  assert (Ha : frame_open frame singleton_a).
  { apply Hframe. right. right. left. intros point. reflexivity. }
  assert (Hb : frame_open frame singleton_b).
  { apply Hframe. right. right. right. intros point. reflexivity. }
  pose proof (pair_union_is_open ExampleParticipant frame singleton_a singleton_b Ha Hb) as Hunion.
  apply Hframe in Hunion.
  destruct Hunion as [Hempty | [Hfull | [Haonly | Hbonly]]].
  - apply (Hempty ExampleA). left. reflexivity.
  - specialize (Hfull ExampleC). destruct Hfull as [H | H]; discriminate.
  - specialize (Haonly ExampleB). assert (Hin : set_pair_union singleton_a singleton_b ExampleB).
    { right. reflexivity. }
    apply Haonly in Hin. discriminate.
  - specialize (Hbonly ExampleA). assert (Hin : set_pair_union singleton_a singleton_b ExampleA).
    { left. reflexivity. }
    apply Hbonly in Hin. discriminate.
Qed.

Definition bool_valuation : LabelValuation bool.
Proof.
  refine {| atom_value := fun (_ : nat) (point : bool) (_ : ParticipantSet bool) (_ : nat) => if point then TruthT else TruthB |}.
  intros. reflexivity.
Defined.

Example nonmember_label_evaluates_formula :
  evaluate_at bool_valuation nonmember_label (Atom 0) = TruthB.
Proof. reflexivity. Qed.
