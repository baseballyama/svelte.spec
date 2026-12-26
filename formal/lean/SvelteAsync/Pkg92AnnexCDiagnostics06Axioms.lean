/-
  Annex D.9 (SvelteAsync), work package 92-annex-c-diagnostics-06
  (diag.experimental_async_required.fork, diag.experimental_async_required.hydratable): axiom audit. Each
  `#guard_msgs` fails the build if a theorem of the files `Pkg92AnnexCDiagnostics06*.lean` depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example
  `sorryAx`. Every theorem of those files is listed here: 36 in all (sec-annex-d-lean-checking).
-/
import SvelteAsync.Pkg92AnnexCDiagnostics06Examples

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.loads_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.loads_append

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.loads_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.loads_cons

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.loads_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.loads_iff

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.Ok.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.Ok.append

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.Ok.call_raised' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.Ok.call_raised

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.Ok.raised_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.Ok.raised_call

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.Seg.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.Seg.trans

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.Seg.quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.Seg.quiet

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.Seg.event' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.Seg.event

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.Seg.load' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.Seg.load

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.Seg.refuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.Seg.refuse

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.Seg.answer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.Seg.answer

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.Seg.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.Seg.start

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.forkGate_refuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.forkGate_refuse

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.forkGate_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.forkGate_none

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.hydStart_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.hydStart_on

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.hydStart_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.hydStart_off

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.hydStart_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.hydStart_client

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.forkEnd_seg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.forkEnd_seg

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.hydEnd_seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.hydEnd_seg

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.run_seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.run_seg

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.code_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.code_iff

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.traceOf_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.traceOf_ok

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.requires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.requires

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.fork_requires_async' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.fork_requires_async

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.hydratable_requires_async' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.hydratable_requires_async

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.required_only_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.required_only_then

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.asyncMode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.asyncMode_iff

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.fork_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.fork_throws

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.hydratable_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.hydratable_throws

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.Examples.fork_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.Examples.fork_example

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.Examples.hydratable_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.Examples.hydratable_example

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.Examples.render_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.Examples.render_example

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.Examples.mount_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.Examples.mount_example

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.Examples.hydrate_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.Examples.hydrate_example

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.Examples.raised_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.Examples.raised_example
