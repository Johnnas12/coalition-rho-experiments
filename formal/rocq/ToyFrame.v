From Stdlib Require Import Lists.List.
From Coalition Require Import Quorum Frames.

Import ListNotations.

Definition three_member_open (open_set : ParticipantSet Validator) : Prop :=
  forall point, open_set point ->
    exists first second third,
      first <> second /\ first <> third /\ second <> third /\
      open_set first /\ open_set second /\ open_set third.

Definition toy_frame : Frame Validator.
Proof.
  refine {| frame_participants := [A; B; C; D]; frame_open := three_member_open |}.
  - intros []. all: simpl; auto.
  - repeat constructor; simpl; intuition discriminate.
  - exists A. exact I.
  - intros first second Hequiv Hopen point Hpoint.
    destruct (Hopen point (proj2 (Hequiv point) Hpoint))
      as [a [b [c [Hab [Hac [Hbc [Ha [Hb Hc]]]]]]]].
    exists a, b, c. repeat split; try assumption;
      [apply (proj1 (Hequiv a)) | apply (proj1 (Hequiv b)) | apply (proj1 (Hequiv c))]; assumption.
  - intros point Hpoint. contradiction.
  - intros point Hpoint. exists A, B, C. repeat split; try discriminate; exact I.
  - intros family Hfamily point [open_set [Hmember Hpoint]].
    destruct (Hfamily open_set Hmember point Hpoint)
      as [a [b [c [Hab [Hac [Hbc [Ha [Hb Hc]]]]]]]].
    exists a, b, c. repeat split; try assumption;
      exists open_set; split; assumption.
Defined.

Definition abd_open : ParticipantSet Validator :=
  fun point => point = A \/ point = B \/ point = D.

Example abd_is_actionable : actionable toy_frame abd_open.
Proof.
  split.
  - intros point Hpoint. exists A, B, D. unfold abd_open.
    repeat split; try discriminate; auto.
  - exists A. unfold abd_open. auto.
Qed.

Definition ab_set : ParticipantSet Validator := fun point => point = A \/ point = B.

Example two_member_set_is_not_open : ~ frame_open toy_frame ab_set.
Proof.
  intros Hopen.
  destruct (Hopen A (or_introl eq_refl))
    as [a [b [c [Hab [Hac [Hbc [Ha [Hb Hc]]]]]]]].
  unfold ab_set in Ha, Hb, Hc.
  destruct a, b, c; simpl in *; intuition discriminate.
Qed.

Definition abc_open : ParticipantSet Validator :=
  fun point => point = A \/ point = B \/ point = C.

Example abc_is_actionable : actionable toy_frame abc_open.
Proof.
  split.
  - intros point Hpoint. exists A, B, C. unfold abc_open.
    repeat split; try discriminate; auto.
  - exists A. unfold abc_open. auto.
Qed.

Example actionable_intersection_need_not_be_open :
  actionable toy_frame abc_open /\ actionable toy_frame abd_open /\
  ~ frame_open toy_frame (fun point => abc_open point /\ abd_open point).
Proof.
  split; [exact abc_is_actionable |].
  split; [exact abd_is_actionable |].
  intro Hintersection.
  apply two_member_set_is_not_open.
  eapply (@frame_open_extensional Validator toy_frame
    (fun point => abc_open point /\ abd_open point) ab_set); [| exact Hintersection].
  intros point. destruct point; unfold abc_open, abd_open, ab_set; simpl; intuition discriminate.
Qed.
