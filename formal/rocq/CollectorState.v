From Stdlib Require Import Lists.List.
From Coalition Require Import Quorum CoalitionWitness JoinWitness DynamicCollector.

Import ListNotations.

Inductive CollectorState :=
| Collecting (votes : list Vote)
| Complete.

Definition insert_vote (block : Block) (round : Round)
    (votes : list Vote) (vote : Vote) : list Vote :=
  if block_eq_dec (target vote) block then
    if round_eq_dec (vote_round vote) round then
      if in_dec validator_eq_dec (voter vote) (map voter votes)
      then votes
      else vote :: votes
    else votes
  else votes.

Definition collector_receive (block : Block) (round : Round)
    (state : CollectorState) (vote : Vote)
    : CollectorState * option (CoalitionWitness block round) :=
  match state with
  | Complete => (Complete, None)
  | Collecting votes =>
      let updated := insert_vote block round votes vote in
      match try_collect_witness block round updated with
      | Some witness => (Complete, Some witness)
      | None => (Collecting updated, None)
      end
  end.

Theorem completed_collector_emits_nothing :
  forall block round vote,
    collector_receive block round Complete vote = (Complete, None).
Proof. reflexivity. Qed.

Theorem emitted_collector_witness_has_certificate :
  forall block round state vote next witness,
    collector_receive block round state vote = (next, Some witness) ->
    certificate (witness_votes block round witness)
      (witness_members block round witness) block round.
Proof.
  intros block round state vote next witness _.
  apply witness_has_certificate.
Qed.

Theorem emitting_collector_becomes_complete :
  forall block round state vote next witness,
    collector_receive block round state vote = (next, Some witness) ->
    next = Complete.
Proof.
  intros block round state vote next witness H.
  destruct state as [votes |]; simpl in H; [| discriminate].
  destruct (try_collect_witness block round (insert_vote block round votes vote));
    inversion H; reflexivity.
Qed.

Theorem no_second_emission_after_result :
  forall block round state vote next witness later_vote,
    collector_receive block round state vote = (next, Some witness) ->
    collector_receive block round next later_vote = (Complete, None).
Proof.
  intros block round state vote next witness later_vote Hemitted.
  pose proof (emitting_collector_becomes_complete block round state vote next witness Hemitted) as Hcomplete.
  subst next. reflexivity.
Qed.

Theorem duplicate_voter_is_not_inserted :
  forall block round votes vote,
    In (voter vote) (map voter votes) ->
    insert_vote block round votes vote = votes.
Proof.
  intros block round votes vote Hin.
  unfold insert_vote.
  destruct (block_eq_dec (target vote) block); [| reflexivity].
  destruct (round_eq_dec (vote_round vote) round); [| reflexivity].
  destruct (in_dec validator_eq_dec (voter vote) (map voter votes));
    [reflexivity | contradiction].
Qed.

Theorem wrong_block_is_not_inserted :
  forall block round votes vote,
    target vote <> block -> insert_vote block round votes vote = votes.
Proof.
  intros block round votes vote Hwrong.
  unfold insert_vote.
  destruct (block_eq_dec (target vote) block); [contradiction | reflexivity].
Qed.

Theorem wrong_round_is_not_inserted :
  forall block round votes vote,
    vote_round vote <> round -> insert_vote block round votes vote = votes.
Proof.
  intros block round votes vote Hwrong.
  unfold insert_vote.
  destruct (block_eq_dec (target vote) block); [| reflexivity].
  destruct (round_eq_dec (vote_round vote) round); [contradiction | reflexivity].
Qed.

Example collector_emits_for_abd :
  let first := fst (collector_receive X R0 (Collecting []) vote_a_x) in
  let second := fst (collector_receive X R0 first vote_b_x) in
  match collector_receive X R0 second vote_d_x with
  | (Complete, Some witness) => witness_members X R0 witness = [A; B; D]
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example duplicate_does_not_add_a_vote :
  insert_vote X R0 [vote_a_x] vote_a_x = [vote_a_x].
Proof. reflexivity. Qed.

Example collector_rejects_wrong_context :
  collector_receive X R0 (Collecting []) vote_c_y = (Collecting [], None).
Proof. vm_compute. reflexivity. Qed.
