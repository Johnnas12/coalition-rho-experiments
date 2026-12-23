From Stdlib Require Import Lists.List.
From Coalition Require Import Quorum Compiler CoalitionWitness.

Import ListNotations.

Definition JoinReady (process : JoinProcess) (messages : list Message) : Type :=
  forall channel, In channel (join_channels process) ->
    { message : Message |
      In message messages /\ message_channel message = channel /\
      message_block message = join_block process /\
      message_round message = join_round process }.

Definition validator_eq_dec : forall x y : Validator, {x = y} + {x <> y}.
Proof.
  decide equality.
Defined.

Definition find_owner_channel :
  forall channels member,
    In member (map channel_owner channels) ->
    { channel : Channel | channel_owner channel = member /\ In channel channels }.
Proof.
  intros channels member.
  induction channels as [| channel rest IH]; simpl; intro Hmember.
  - exfalso. exact Hmember.
  - destruct (validator_eq_dec (channel_owner channel) member) as [Heq | Hneq].
    + exists channel. split; [exact Heq | left; reflexivity].
    + assert (Hrest : In member (map channel_owner rest)).
      { destruct Hmember as [H | H]; [exfalso; apply Hneq; exact H | exact H]. }
      destruct (IH Hrest) as [found [Howner Hin]].
      exists found. split; [exact Howner | right; exact Hin].
Defined.

Definition join_witness
    (derivation : QuorumDerivation) (block : Block) (round : Round)
    (messages : list Message)
    (ready : JoinReady (compile_join derivation block round) messages)
    : CoalitionWitness block round.
Proof.
  refine {| witness_members := derivation_members derivation;
            witness_votes := map message_vote messages;
            witness_quorum := derivation_quorum derivation |}.
  intros member Hmember.
  rewrite <- (derivation_owners derivation) in Hmember.
  destruct (find_owner_channel (derivation_channels derivation) member Hmember)
    as [channel [Howner Hchannel]].
  destruct (ready channel Hchannel) as [message [Hin [Hchannel_match [Hblock Hround]]]].
  exists (message_vote message).
  split.
  - apply in_map. exact Hin.
  - simpl. rewrite Hchannel_match, Howner, Hblock, Hround. auto.
Defined.

Theorem join_witness_has_certificate :
  forall derivation block round messages (ready : JoinReady (compile_join derivation block round) messages),
    certificate (map message_vote messages) (derivation_members derivation) block round.
Proof.
  intros derivation block round messages ready.
  exact (witness_has_certificate block round
    (join_witness derivation block round messages ready)).
Qed.

Definition matching_join_ready :
  JoinReady (compile_join abc_derivation X R0)
    [message_a_x; message_b_x; message_c_x].
Proof.
  intros channel Hchannel.
  destruct channel.
  - exists message_a_x. simpl. auto.
  - exists message_b_x. simpl. auto.
  - exists message_c_x. simpl. auto.
Defined.

Example matching_join_constructs_witness : CoalitionWitness X R0 :=
  join_witness abc_derivation X R0
    [message_a_x; message_b_x; message_c_x] matching_join_ready.

Example mixed_join_has_no_ready :
  JoinReady (compile_join abc_derivation X R0)
    [message_a_x; message_b_x; message_c_y] -> False.
Proof.
  intro Hready.
  apply compiled_mixed_join_cannot_emit.
  intros channel Hchannel.
  destruct (Hready channel Hchannel) as [message Hmessage].
  exists message. exact Hmessage.
Qed.

Example matching_witness_selects_c_vote :
  proj1_sig (witness_evidence X R0 matching_join_constructs_witness C
    (or_intror (or_intror (or_introl eq_refl)))) = vote_c_x.
Proof.
  reflexivity.
Qed.
