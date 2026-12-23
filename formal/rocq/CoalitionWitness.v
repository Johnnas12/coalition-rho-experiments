From Stdlib Require Import Lists.List.
From Coalition Require Import Quorum.

Import ListNotations.

Record CoalitionWitness (block : Block) (round : Round) := {
  witness_members : list Validator;
  witness_votes : list Vote;
  witness_quorum : quorum witness_members;
  witness_evidence : forall member, In member witness_members ->
    { vote : Vote | In vote witness_votes /\ voter vote = member /\
                    target vote = block /\ vote_round vote = round }
}.

Theorem witness_has_certificate :
  forall block round (witness : CoalitionWitness block round),
    certificate (witness_votes block round witness)
      (witness_members block round witness) block round.
Proof.
  intros block round witness.
  split.
  - exact (witness_quorum block round witness).
  - intros member Hmember.
    destruct (witness_evidence block round witness member Hmember)
      as [vote Hvote].
    exists vote. exact Hvote.
Qed.

Definition abc_witness : CoalitionWitness X R0.
Proof.
  refine {| witness_members := [A; B; C];
            witness_votes := [vote_a_x; vote_b_x; vote_c_x];
            witness_quorum := three_distinct_members_form_a_quorum |}.
  intros member Hmember.
  destruct member.
  - exists vote_a_x. simpl. auto.
  - exists vote_b_x. simpl. auto.
  - exists vote_c_x. simpl. auto.
  - exfalso. simpl in Hmember. destruct Hmember as [H | [H | [H | []]]]; discriminate.
Defined.

Example mixed_votes_cannot_form_witness :
  ~ exists witness : CoalitionWitness X R0,
    witness_members X R0 witness = [A; B; C] /\
    witness_votes X R0 witness = [vote_a_x; vote_b_x; vote_c_y].
Proof.
  intros [witness [Hmembers Hvotes]].
  pose proof (witness_has_certificate X R0 witness) as Hcertificate.
  rewrite Hmembers, Hvotes in Hcertificate.
  exact (mixed_votes_do_not_certify_x Hcertificate).
Qed.
