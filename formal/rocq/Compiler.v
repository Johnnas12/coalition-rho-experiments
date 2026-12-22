From Stdlib Require Import Lists.List.
From Coalition Require Import Quorum.

Import ListNotations.

Record QuorumDerivation := {
  derivation_channels : list Channel;
  derivation_members : list Validator;
  derivation_quorum : quorum derivation_members;
  derivation_owners : map channel_owner derivation_channels = derivation_members
}.

Record JoinProcess := {
  join_channels : list Channel;
  join_block : Block;
  join_round : Round
}.

Definition compile_join
    (derivation : QuorumDerivation) (block : Block) (round : Round) : JoinProcess :=
  {| join_channels := derivation_channels derivation;
     join_block := block;
     join_round := round |}.

Definition join_can_emit (process : JoinProcess) (messages : list Message) : Prop :=
  forall channel, In channel (join_channels process) ->
    exists message,
      In message messages /\ message_channel message = channel /\
      message_block message = join_block process /\
      message_round message = join_round process.

Theorem compiled_join_sound :
  forall derivation block round messages,
    join_can_emit (compile_join derivation block round) messages ->
    certificate (map message_vote messages)
      (derivation_members derivation) block round.
Proof.
  intros derivation block round messages Hready.
  split.
  - exact (derivation_quorum derivation).
  - intros member Hmember.
    rewrite <- (derivation_owners derivation) in Hmember.
    apply in_map_iff in Hmember.
    destruct Hmember as [channel [Howner Hchannel]].
    specialize (Hready channel Hchannel).
    destruct Hready as [message [Hin [Hmatch [Hblock Hround]]]].
    rewrite <- Howner.
    eapply (channel_message_supports messages message channel block round);
      eassumption.
Qed.

Definition abc_derivation : QuorumDerivation :=
  {| derivation_channels := [ChannelA; ChannelB; ChannelC];
     derivation_members := [A; B; C];
     derivation_quorum := three_distinct_members_form_a_quorum;
     derivation_owners := eq_refl |}.

Example compiled_matching_join_can_emit :
  join_can_emit (compile_join abc_derivation X R0)
    [message_a_x; message_b_x; message_c_x].
Proof.
  intros channel Hchannel.
  simpl in Hchannel.
  destruct Hchannel as [H | [H | [H | []]]]; subst channel.
  - exists message_a_x; simpl; auto.
  - exists message_b_x; simpl; auto.
  - exists message_c_x; simpl; auto.
Qed.

Example compiled_mixed_join_cannot_emit :
  ~ join_can_emit (compile_join abc_derivation X R0)
      [message_a_x; message_b_x; message_c_y].
Proof.
  intro Hready.
  apply compiled_join_sound in Hready.
  change (certificate [vote_a_x; vote_b_x; vote_c_y] [A; B; C] X R0) in Hready.
  exact (mixed_votes_do_not_certify_x Hready).
Qed.
