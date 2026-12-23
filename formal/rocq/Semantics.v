From Stdlib Require Import Lists.List Lia.
From Coalition Require Import Quorum Compiler.

Import ListNotations.

Inductive JoinState :=
| Waiting (messages : list Message)
| Finished.

Inductive JoinEvent :=
| Received (message : Message)
| Emitted (messages : list Message).

Inductive join_step (process : JoinProcess) : JoinState -> JoinEvent -> JoinState -> Prop :=
| StepReceive : forall messages message,
    join_step process (Waiting messages) (Received message)
      (Waiting (message :: messages))
| StepEmit : forall messages,
    join_can_emit process messages ->
    join_step process (Waiting messages) (Emitted messages) Finished.

Inductive join_run (process : JoinProcess) :
    JoinState -> list JoinEvent -> JoinState -> Prop :=
| RunDone : forall state,
    join_run process state [] state
| RunNext : forall before middle after event rest,
    join_step process before event middle ->
    join_run process middle rest after ->
    join_run process before (event :: rest) after.

Theorem emitted_witness_has_certificate :
  forall derivation block round before events after messages,
    join_run (compile_join derivation block round) before events after ->
    In (Emitted messages) events ->
    certificate (map message_vote messages)
      (derivation_members derivation) block round.
Proof.
  intros derivation block round before events after messages Hrun.
  induction Hrun as
    [state | before middle after event rest Hstep Hrest IH].
  - intros Hseen. inversion Hseen.
  - intros Hseen.
    simpl in Hseen.
    destruct Hseen as [Hhere | Hlater].
    + subst event.
      inversion Hstep; subst.
      eapply compiled_join_sound; eassumption.
    + apply IH. exact Hlater.
Qed.

Lemma finished_run_has_no_events :
  forall process events after,
    join_run process Finished events after -> events = [].
Proof.
  intros process events after Hrun.
  inversion Hrun; subst.
  - reflexivity.
  - inversion H.
Qed.

Fixpoint emission_count (events : list JoinEvent) : nat :=
  match events with
  | [] => 0
  | Received _ :: rest => emission_count rest
  | Emitted _ :: rest => S (emission_count rest)
  end.

Theorem join_run_emits_at_most_once :
  forall process before events after,
    join_run process before events after -> emission_count events <= 1.
Proof.
  intros process before events after Hrun.
  induction Hrun as
    [state | before middle after event rest Hstep Hrest IH].
  - simpl. lia.
  - inversion Hstep; subst; simpl.
    + exact IH.
    + apply finished_run_has_no_events in Hrest.
      subst rest. simpl. lia.
Qed.

Example matching_run_emits_once :
  join_run (compile_join abc_derivation X R0) (Waiting [])
    [Received message_c_x; Received message_b_x; Received message_a_x;
     Emitted [message_a_x; message_b_x; message_c_x]] Finished.
Proof.
  eapply RunNext.
  - apply StepReceive.
  - eapply RunNext.
    + apply StepReceive.
    + eapply RunNext.
      * apply StepReceive.
      * eapply RunNext.
        -- apply StepEmit. exact compiled_matching_join_can_emit.
        -- apply RunDone.
Qed.

Example mixed_run_cannot_emit :
  ~ join_step (compile_join abc_derivation X R0)
      (Waiting [message_a_x; message_b_x; message_c_y])
      (Emitted [message_a_x; message_b_x; message_c_y]) Finished.
Proof.
  intro Hstep.
  inversion Hstep; subst.
  eapply compiled_mixed_join_cannot_emit; eassumption.
Qed.
