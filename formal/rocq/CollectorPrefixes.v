From Stdlib Require Import Lists.List.
From Coalition Require Import Quorum ContextCollector CollectorRuns CollectorProvenance.

Import ListNotations.

Section CollectorPrefixes.

Variable authenticated : RawEvidence -> Prop.
Variable verify : RawEvidence -> bool.
Hypothesis verifier_sound : forall evidence, verify evidence = true -> authenticated evidence.
Variable expected : ConsensusContext.
Variable value : Block.

Definition run := @collector_run authenticated verify verifier_sound expected value.
Definition receive := @context_receive authenticated verify verifier_sound expected value.
Definition complete := ContextComplete authenticated expected value.
Definition empty := ContextCollecting authenticated expected value [].

Lemma run_splits_at_emission :
  forall before inputs outputs after result,
    run before inputs outputs after -> In result outputs ->
    exists prefix raw suffix middle,
      inputs = prefix ++ raw :: suffix /\
      run before prefix [] middle /\
      receive middle raw = (complete, Some result).
Proof.
  intros before inputs outputs after result Hrun.
  induction Hrun; intro Hin.
  - contradiction.
  - destruct (IHHrun Hin) as [prefix [trigger [suffix [prior [Hinputs [Hprefix Hemit]]]]]].
    exists (raw :: prefix), trigger, suffix, prior.
    split.
    + simpl. rewrite Hinputs. reflexivity.
    + split.
      * eapply RunNoEmission; eassumption.
      * exact Hemit.
  - simpl in Hin. destruct Hin as [Heq | Hlater].
    + subst result0.
      pose proof (@emission_completes_collector authenticated verify verifier_sound
        expected value before raw middle result H) as Hcomplete.
      subst middle.
      exists [], raw, inputs, before. simpl.
      split; [reflexivity |]. split; [constructor | exact H].
    + pose proof (@emission_completes_collector authenticated verify verifier_sound
        expected value before raw middle result0 H) as Hcomplete.
      subst middle.
      pose proof (@completed_run_has_no_emissions authenticated verify verifier_sound
        expected value inputs outputs after Hrun) as Hempty.
      rewrite Hempty in Hlater. contradiction.
Qed.

Lemma state_origins_extend :
  forall allowed extra current,
    @state_from authenticated expected value allowed current ->
    @state_from authenticated expected value (allowed ++ extra) current.
Proof.
  intros allowed extra current Hfrom.
  destruct current as [pool |]; simpl in *; [| exact I].
  intros item Hin. apply in_or_app. left. apply Hfrom. exact Hin.
Qed.

Theorem emitted_witness_pool_came_from_received_prefix :
  forall inputs outputs after result,
    run empty inputs outputs after -> In result outputs ->
    exists prefix trigger suffix,
      inputs = prefix ++ trigger :: suffix /\
      @witness_from authenticated expected value (prefix ++ [trigger]) result.
Proof.
  intros inputs outputs after result Hrun Hin.
  destruct (run_splits_at_emission empty inputs outputs after result Hrun Hin)
    as [prefix [trigger [suffix [middle [Hinputs [Hprefix Hemit]]]]]].
  exists prefix, trigger, suffix. split; [exact Hinputs |].
  assert (Hempty : @state_from authenticated expected value prefix empty).
  { unfold empty. simpl. intros item Hitem. contradiction. }
  pose proof (@collector_run_preserves_origins authenticated verify verifier_sound
    expected value empty prefix [] middle Hprefix prefix Hempty (fun _ H => H)) as [Hmiddle _].
  assert (Hmiddle_extended : @state_from authenticated expected value (prefix ++ [trigger]) middle).
  { apply state_origins_extend. exact Hmiddle. }
  assert (Htrigger : In trigger (prefix ++ [trigger])).
  { apply in_or_app. right. simpl. auto. }
  pose proof (@receive_preserves_origins authenticated verify verifier_sound expected value
    (prefix ++ [trigger]) middle trigger complete (Some result)
    Hmiddle_extended Htrigger Hemit) as [_ Hresult].
  exact Hresult.
Qed.


Corollary emitted_member_evidence_came_from_received_prefix :
  forall inputs outputs after result member,
    run empty inputs outputs after -> In result outputs ->
    In member (@context_witness_members authenticated expected value result) ->
    exists prefix trigger suffix item,
      inputs = prefix ++ trigger :: suffix /\
      In item (@context_witness_pool authenticated expected value result) /\
      In (@accepted_raw authenticated expected value item) (prefix ++ [trigger]) /\
      evidence_validator (@accepted_raw authenticated expected value item) = member /\
      authenticated (@accepted_raw authenticated expected value item) /\
      evidence_context (@accepted_raw authenticated expected value item) = expected /\
      evidence_value (@accepted_raw authenticated expected value item) = value.
Proof.
  intros inputs outputs after result member Hrun Hemitted Hmember.
  destruct (emitted_witness_pool_came_from_received_prefix inputs outputs after result Hrun Hemitted)
    as [prefix [trigger [suffix [Hinputs Hpool]]]].
  destruct (@context_witness_members_have_pool_evidence authenticated expected value result member Hmember)
    as [item [Hin [Hidentity [Hauth [Hcontext Hvalue]]]]].
  exists prefix, trigger, suffix, item. repeat split; try assumption.
  apply Hpool. exact Hin.
Qed.

End CollectorPrefixes.
