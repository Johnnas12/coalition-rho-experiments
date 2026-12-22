From Stdlib Require Import Lists.List Lia.

Import ListNotations.

Inductive Validator := A | B | C | D.

Definition quorum (members : list Validator) : Prop :=
  NoDup members /\ 3 <= length members.

Example three_distinct_members_form_a_quorum : quorum [A; B; C].
Proof.
  unfold quorum.
  split.
  - repeat constructor; simpl; intros H;
      repeat (destruct H as [H | H]; [discriminate |]); contradiction.
  - simpl; lia.
Qed.

Example two_members_do_not_form_a_quorum : ~ quorum [A; B].
Proof.
  unfold quorum.
  intros [_ H].
  simpl in H.
  lia.
Qed.

Example a_duplicate_does_not_form_a_quorum : ~ quorum [A; A; B].
Proof.
  unfold quorum.
  intros [H _].
  apply NoDup_cons_iff in H.
  destruct H as [H _].
  apply H.
  simpl; auto.
Qed.

Inductive Block := X | Y.
Inductive Round := R0 | R1.

Record Vote := {
  voter : Validator;
  target : Block;
  vote_round : Round
}.

Definition supports
    (votes : list Vote) (member : Validator) (block : Block) (round : Round) : Prop :=
  exists vote, In vote votes /\
    voter vote = member /\ target vote = block /\ vote_round vote = round.

Definition certificate
    (votes : list Vote) (members : list Validator) (block : Block) (round : Round) : Prop :=
  quorum members /\
    forall member, In member members -> supports votes member block round.

Definition vote_a_x : Vote := {| voter := A; target := X; vote_round := R0 |}.
Definition vote_b_x : Vote := {| voter := B; target := X; vote_round := R0 |}.
Definition vote_c_x : Vote := {| voter := C; target := X; vote_round := R0 |}.
Definition vote_c_y : Vote := {| voter := C; target := Y; vote_round := R0 |}.

Example matching_votes_form_a_certificate :
  certificate [vote_a_x; vote_b_x; vote_c_x] [A; B; C] X R0.
Proof.
  split.
  - exact three_distinct_members_form_a_quorum.
  - intros member Hmember.
    simpl in Hmember.
    destruct Hmember as [H | [H | [H | []]]]; subst member.
    + exists vote_a_x; simpl; auto.
    + exists vote_b_x; simpl; auto.
    + exists vote_c_x; simpl; auto.
Qed.

Example mixed_votes_do_not_certify_x :
  ~ certificate [vote_a_x; vote_b_x; vote_c_y] [A; B; C] X R0.
Proof.
  intros [_ all_support].
  specialize (all_support C).
  assert (In C [A; B; C]) as HC by (simpl; auto).
  specialize (all_support HC).
  destruct all_support as [vote [Hin [Hvoter [Htarget _]]]].
  simpl in Hin.
  destruct Hin as [Heq | [Heq | [Heq | []]]]; subst vote; simpl in *; congruence.
Qed.

Inductive Channel := ChannelA | ChannelB | ChannelC.

Definition channel_owner (channel : Channel) : Validator :=
  match channel with
  | ChannelA => A
  | ChannelB => B
  | ChannelC => C
  end.

Record Message := {
  message_channel : Channel;
  message_block : Block;
  message_round : Round
}.

Definition message_vote (message : Message) : Vote :=
  {| voter := channel_owner (message_channel message);
     target := message_block message;
     vote_round := message_round message |}.

Definition fixed_join_ready
    (messages : list Message) (block : Block) (round : Round) : Prop :=
  exists ma mb mc,
    In ma messages /\ message_channel ma = ChannelA /\
      message_block ma = block /\ message_round ma = round /\
    In mb messages /\ message_channel mb = ChannelB /\
      message_block mb = block /\ message_round mb = round /\
    In mc messages /\ message_channel mc = ChannelC /\
      message_block mc = block /\ message_round mc = round.

Lemma channel_message_supports :
  forall messages message channel block round,
    In message messages ->
    message_channel message = channel ->
    message_block message = block ->
    message_round message = round ->
    supports (map message_vote messages) (channel_owner channel) block round.
Proof.
  intros messages message channel block round Hin Hchannel Hblock Hround.
  exists (message_vote message).
  split.
  - apply in_map. exact Hin.
  - simpl. rewrite Hchannel, Hblock, Hround. auto.
Qed.

Theorem fixed_join_sound :
  forall messages block round,
    fixed_join_ready messages block round ->
    certificate (map message_vote messages) [A; B; C] block round.
Proof.
  intros messages block round Hready.
  destruct Hready as
    [ma [mb [mc
      [Hma [Hca [Hba [Hra
      [Hmb [Hcb [Hbb [Hrb
      [Hmc [Hcc [Hbc Hrc]]]]]]]]]]]]]].
  split.
  - exact three_distinct_members_form_a_quorum.
  - intros member Hmember.
    simpl in Hmember.
    destruct Hmember as [H | [H | [H | []]]]; subst member.
    + eapply (channel_message_supports messages ma ChannelA block round); eassumption.
    + eapply (channel_message_supports messages mb ChannelB block round); eassumption.
    + eapply (channel_message_supports messages mc ChannelC block round); eassumption.
Qed.

Definition message_a_x : Message :=
  {| message_channel := ChannelA; message_block := X; message_round := R0 |}.
Definition message_b_x : Message :=
  {| message_channel := ChannelB; message_block := X; message_round := R0 |}.
Definition message_c_x : Message :=
  {| message_channel := ChannelC; message_block := X; message_round := R0 |}.
Definition message_c_y : Message :=
  {| message_channel := ChannelC; message_block := Y; message_round := R0 |}.

Example matching_messages_enable_join :
  fixed_join_ready [message_a_x; message_b_x; message_c_x] X R0.
Proof.
  exists message_a_x, message_b_x, message_c_x.
  repeat split; simpl; auto.
Qed.

Example mixed_messages_disable_join :
  ~ fixed_join_ready [message_a_x; message_b_x; message_c_y] X R0.
Proof.
  intro Hready.
  apply fixed_join_sound in Hready.
  change (certificate [vote_a_x; vote_b_x; vote_c_y] [A; B; C] X R0) in Hready.
  exact (mixed_votes_do_not_certify_x Hready).
Qed.
