# Collector stages and conditional progress

The proposal makes progress conditional on evidence availability and scheduling
(sections 9.1 and 10.1). `CollectorTemporal.v` gives the existing context
collector a toy stage trace. At each stage, a schedule provides one evidence
item or no input. The next stage contains the state and optional emission from
that transition.

The theorem `scheduled_toy_quorum_eventually_emits` assumes an empty collector
at a stage. It also assumes that the schedule supplies matching evidence from
A, B, and D in that order over the next three transitions. Under the existing
toy verifier, the theorem proves emission at the third subsequent stage. This
is a strict-future eventuality. `any_three_distinct_scheduled_toy_validators_emit`
proves the same result for every ordering of three distinct toy validators.
A separate theorem shows that a transition with
no input cannot emit. Examples check a three-input schedule and the absence of
an emission after only two inputs.

The schedule represents both availability and processing. The theorem does not
establish delivery, fairness, or a scheduler. The toy verifier accepts every
input and does not authenticate identities. The general theorem covers three distinct toy validators in any order. It does
not cover unrelated inputs or a general quorum policy. A later theorem covers
finite idle gaps between the inputs. It does
not connect this trace to the Rholang runtime, prove protocol liveness, or prove
Cordial Miners properties. Logical stages are not wall-clock time.

## Finite idle gaps

`idle_stages_preserve_collector_state` proves that any finite sequence of
stages without input preserves the collector state. The theorem
`distinct_toy_validators_emit_with_idle_gaps` permits finite idle gaps between
three distinct matching toy inputs. It proves emission after the third input.
An example checks a delayed schedule and a stage without emission.

This result assumes the three inputs occur and all intermediate stages have no
input. It does not cover unrelated inputs, fairness, or delivery guarantees.

## Wrong-context inputs

`ignored_stages_preserve_collector_state` covers idle stages and inputs whose
context differs from the expected context. `ignored_input_cannot_emit` proves
that such an input cannot emit a witness on that transition.

`distinct_toy_validators_emit_with_ignored_inputs` proves that three distinct
matching toy inputs still cause emission when finite gaps contain only idle
stages or wrong-context inputs. An example checks an interleaved schedule.
The result does not cover every rejected input or inputs accepted by the toy
verifier. Delivery, authentication, and fairness remain assumptions outside
this model.

## Duplicate inputs

`duplicate_before_ready_preserves_state` covers an admitted input whose
validator is already in the pool when the selector finds no quorum. Under
those conditions, the transition preserves the state and emits nothing.
The condition matters because the collector checks the existing pool even
when the input is a duplicate.

`distinct_toy_validators_emit_with_harmless_inputs` extends the progress result
to finite gaps containing idle stages, wrong-context inputs, or duplicates
that satisfy the conditions above at their actual stages. The checked schedule
A, A, B, D does not emit after the second A and emits after D. A subsequent invariant establishes the no-ready condition for empty-start
traces. The progress theorem does not yet cover all other accepted inputs.

## Reachable collector states

`trace_preserves_no_ready_collecting_pool` proves an invariant for the modeled
transitions: if the initial collecting pool has no selectable quorum, every
later collecting pool also has none. The complete state is terminal for this
invariant. `empty_trace_has_no_ready_collecting_pool` establishes the premise
for an empty initial pool.

`reachable_admitted_duplicate_preserves_state` applies the invariant to an
empty-start trace. If a scheduled input is admitted and its validator is
already in a reachable collecting pool, processing that input preserves the
state and emits nothing. The result uses the current candidate selector. It
does not prove selector completeness, runtime refinement, delivery, or fairness.

## Progress with reachable duplicates

`distinct_toy_validators_emit_with_reachable_duplicates` applies the
empty-start invariant to the progress theorem. It does not require the caller
to establish the no-ready condition for each duplicate. Each duplicate must
still be admitted and its validator must already be in the collecting pool.
The theorem also assumes the three distinct matching inputs occur, with gaps
containing only idle stages, wrong-context inputs, or such duplicates.

This remains a conditional result for the toy selector and verifier. It does
not prove that messages arrive or that the runtime schedules the collector.

## Admission rejection

`unadmitted_input_preserves_state` covers every input that the admission
function rejects, including a rejected verifier result, a wrong context, or a
wrong value. `rejected_or_duplicate_stage_preserves_state` also proves that
such a stage emits nothing.

`distinct_toy_validators_emit_with_rejections` extends the progress result to
finite gaps containing rejected inputs, idle stages, or admitted duplicates
already in the reachable pool. An example checks an interleaved wrong-value
input. The theorem still assumes the three matching inputs occur. It does not
establish verifier completeness, delivery, fairness, or runtime behavior.

## New accepted validators

`new_admitted_validator_is_recorded_or_emitted` in `CollectorAccepted.v`
checks the transition for an admitted validator that is not already in the
pool. The collector either adds the accepted evidence to the pool without an
emission, or emits a witness and enters the complete state. The theorem covers
arbitrary collector parameters and starts from a collecting state.

A checked toy trace processes A, C, and B, and emits at the third subsequent
stage. This example does not prove progress for arbitrary interleavings. A
broader result needs a proof that the toy candidate selector finds a quorum
whenever three distinct matching validator votes are present, as well as a
trace invariant that tracks accepted evidence until emission.
