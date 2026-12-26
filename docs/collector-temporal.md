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
not cover delayed inputs, unrelated inputs, or a general quorum policy. It does
not connect this trace to the Rholang runtime, prove protocol liveness, or prove
Cordial Miners properties. Logical stages are not wall-clock time.
