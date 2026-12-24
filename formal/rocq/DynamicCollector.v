From Stdlib Require Import Lists.List Bool.Bool Arith.Compare_dec.
From Coalition Require Import Quorum CoalitionWitness JoinWitness.

Import ListNotations.

Definition block_eq_dec : forall x y : Block, {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition round_eq_dec : forall x y : Round, {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition vote_eq_dec : forall x y : Vote, {x = y} + {x <> y}.
Proof.
  decide equality; [apply round_eq_dec | apply block_eq_dec | apply validator_eq_dec].
Defined.

Definition distinct_dec (members : list Validator) : {NoDup members} + {~ NoDup members}.
Proof.
  induction members as [| member rest IH].
  - left. constructor.
  - destruct (in_dec validator_eq_dec member rest) as [Hin | Hnotin].
    + right. intro H. inversion H. contradiction.
    + destruct IH as [Hdistinct | Hduplicate].
      * left. constructor; assumption.
      * right. intro H. inversion H. contradiction.
Defined.

Definition quorum_dec (members : list Validator) : {quorum members} + {~ quorum members}.
Proof.
  unfold quorum.
  destruct (distinct_dec members) as [Hdistinct | Hduplicate].
  - destruct (le_dec 3 (length members)) as [Hsize | Hsize].
    + left. split; assumption.
    + right. intros [_ H]. contradiction.
  - right. intros [H _]. contradiction.
Defined.

Definition expected_vote (block : Block) (round : Round) (member : Validator) : Vote :=
  {| voter := member; target := block; vote_round := round |}.

Definition member_available (block : Block) (round : Round)
    (votes : list Vote) (member : Validator) : bool :=
  if in_dec vote_eq_dec (expected_vote block round member) votes then true else false.

Definition eligible (block : Block) (round : Round)
    (votes : list Vote) (members : list Validator) : bool :=
  if quorum_dec members
  then forallb (member_available block round votes) members
  else false.

Definition candidate_quorums : list (list Validator) :=
  [[A; B; C]; [A; B; D]; [A; C; D]; [B; C; D]; [A; B; C; D]].

Lemma eligible_quorum :
  forall block round votes members,
    eligible block round votes members = true -> quorum members.
Proof.
  intros block round votes members H.
  unfold eligible in H.
  destruct (quorum_dec members) as [Hquorum | Hnotquorum]; [exact Hquorum | discriminate].
Qed.

Lemma eligible_member_vote :
  forall block round votes members member,
    eligible block round votes members = true -> In member members ->
    In (expected_vote block round member) votes.
Proof.
  intros block round votes members member Heligible Hmember.
  unfold eligible in Heligible.
  destruct (quorum_dec members) as [Hquorum | Hnotquorum]; [| discriminate].
  apply forallb_forall with (x := member) in Heligible; [| exact Hmember].
  unfold member_available in Heligible.
  destruct (in_dec vote_eq_dec (expected_vote block round member) votes) as [Hin | Hnotin].
  - exact Hin.
  - discriminate.
Qed.

Definition pack_eligible (block : Block) (round : Round) (votes : list Vote)
    (members : list Validator) (Heligible : eligible block round votes members = true)
    : CoalitionWitness block round.
Proof.
  refine {| witness_members := members; witness_votes := votes;
            witness_quorum := eligible_quorum block round votes members Heligible |}.
  intros member Hmember.
  exists (expected_vote block round member).
  split.
  - exact (eligible_member_vote block round votes members member Heligible Hmember).
  - simpl. auto.
Defined.

Fixpoint find_eligible (block : Block) (round : Round) (votes : list Vote)
    (candidates : list (list Validator))
    : option { members : list Validator | eligible block round votes members = true } :=
  match candidates with
  | [] => None
  | members :: rest =>
      match bool_dec (eligible block round votes members) true with
      | left proof => Some (exist _ members proof)
      | right _ => find_eligible block round votes rest
      end
  end.

Definition try_collect_witness (block : Block) (round : Round) (votes : list Vote)
    : option (CoalitionWitness block round) :=
  match find_eligible block round votes candidate_quorums with
  | Some (exist _ members proof) => Some (pack_eligible block round votes members proof)
  | None => None
  end.

Theorem collected_witness_has_certificate :
  forall block round votes witness,
    try_collect_witness block round votes = Some witness ->
    certificate (witness_votes block round witness)
      (witness_members block round witness) block round.
Proof.
  intros block round votes witness _.
  apply witness_has_certificate.
Qed.

Theorem collected_witness_uses_input_votes :
  forall block round votes witness,
    try_collect_witness block round votes = Some witness ->
    witness_votes block round witness = votes.
Proof.
  intros block round votes witness Hcollect.
  unfold try_collect_witness in Hcollect.
  destruct (find_eligible block round votes candidate_quorums) as [[members Heligible] |];
    inversion Hcollect; reflexivity.
Qed.

Definition vote_d_x : Vote := expected_vote X R0 D.
Definition vote_c_x_r1 : Vote := expected_vote X R1 C.

Example collect_abd_without_c :
  match try_collect_witness X R0 [vote_a_x; vote_b_x; vote_d_x] with
  | Some witness => witness_members X R0 witness = [A; B; D]
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example duplicates_do_not_form_quorum :
  try_collect_witness X R0 [vote_a_x; vote_a_x; vote_b_x] = None.
Proof. vm_compute. reflexivity. Qed.

Example mixed_blocks_do_not_form_quorum :
  try_collect_witness X R0 [vote_a_x; vote_b_x; vote_c_y] = None.
Proof. vm_compute. reflexivity. Qed.

Example mixed_rounds_do_not_form_quorum :
  try_collect_witness X R0 [vote_a_x; vote_b_x; vote_c_x_r1] = None.
Proof. vm_compute. reflexivity. Qed.

Example duplicates_do_not_prevent_quorum :
  match try_collect_witness X R0 [vote_a_x; vote_a_x; vote_b_x; vote_d_x] with
  | Some witness => witness_members X R0 witness = [A; B; D]
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example unrelated_vote_does_not_prevent_quorum :
  match try_collect_witness X R0 [vote_a_x; vote_b_x; vote_c_y; vote_d_x] with
  | Some witness => witness_members X R0 witness = [A; B; D]
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.
