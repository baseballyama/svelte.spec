/-
  Annex D.6 (SvelteRender): axiom audit of the event tables of read-only bindings against readings
  of the external standards (`SvelteRender/Rows1112Covers.lean`;
  sec-annex-d-render-rows-1112-thr-covers). Each `#guard_msgs` fails the build if a theorem depends
  on anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for
  example `sorryAx` (sec-annex-d-lean-checking).
-/
import SvelteRender.Rows1112Covers

/-- info: 'SvelteRender.Rows1112Thr.strictSrc_of_none' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.strictSrc_of_none

/-- info: 'SvelteRender.Rows1112Thr.dispatchN_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.dispatchN_reach

/-- info: 'SvelteRender.Rows1112Thr.stale_reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.stale_reachable

/-- info: 'SvelteRender.Rows1112Thr.naturalHeight_not_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.naturalHeight_not_covers

/-- info: 'SvelteRender.Rows1112Thr.naturalHeight_stale_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.naturalHeight_stale_reachable

/-- info: 'SvelteRender.Rows1112Thr.paused_reload_uncovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.paused_reload_uncovered

/-- info: 'SvelteRender.Rows1112Thr.paused_not_covers_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.paused_not_covers_html

/-- info: 'SvelteRender.Rows1112Thr.pausedHost_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.pausedHost_html

/-- info: 'SvelteRender.Rows1112Thr.paused_not_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.paused_not_covers

/-- info: 'SvelteRender.Rows1112Thr.paused_stale_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.paused_stale_reachable

/-- info: 'SvelteRender.Rows1112Thr.innerWidth_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.innerWidth_covers

/-- info: 'SvelteRender.Rows1112Thr.innerHeight_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.innerHeight_covers

/-- info: 'SvelteRender.Rows1112Thr.innerWidth_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.innerWidth_agrees

/-- info: 'SvelteRender.Rows1112Thr.innerHeight_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.innerHeight_agrees

/-- info: 'SvelteRender.Rows1112Thr.dpr_uncovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.dpr_uncovered

/-- info: 'SvelteRender.Rows1112Thr.dpr_not_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.dpr_not_covers

/-- info: 'SvelteRender.Rows1112Thr.dpr_stale_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.dpr_stale_reachable

/-- info: 'SvelteRender.Rows1112Thr.clientWidth_scrollbar_uncovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.clientWidth_scrollbar_uncovered

/-- info: 'SvelteRender.Rows1112Thr.clientWidth_not_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.clientWidth_not_covers

/-- info: 'SvelteRender.Rows1112Thr.offsetWidth_inline_uncovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.offsetWidth_inline_uncovered

/-- info: 'SvelteRender.Rows1112Thr.offsetWidth_not_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.offsetWidth_not_covers

/-- info: 'SvelteRender.Rows1112Thr.contentRect_padding_uncovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.contentRect_padding_uncovered

/-- info: 'SvelteRender.Rows1112Thr.contentRect_not_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.contentRect_not_covers

/-- info: 'SvelteRender.Rows1112Thr.dimRun_reports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.dimRun_reports

/-- info: 'SvelteRender.Rows1112Thr.getLast?_const' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.getLast?_const

/-- info: 'SvelteRender.Rows1112Thr.getLast?_map_getD' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.getLast?_map_getD

/-- info: 'SvelteRender.Rows1112Thr.dim_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.dim_tracks

/-- info: 'SvelteRender.Rows1112Thr.elementSize_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.elementSize_tracks

/-- info: 'SvelteRender.Rows1112Thr.entry_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.entry_tracks

/-- info: 'SvelteRender.Rows1112Thr.offsetWidth_tracks_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.offsetWidth_tracks_block

/-- info: 'SvelteRender.Rows1112Thr.clientWidth_tracks_fixed_gutter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.clientWidth_tracks_fixed_gutter

/-- info: 'SvelteRender.Rows1112Thr.borderBoxSize_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.borderBoxSize_tracks

/-- info: 'SvelteRender.Rows1112Thr.contentBoxSize_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.contentBoxSize_tracks

/-- info: 'SvelteRender.Rows1112Thr.devicePixelContentBoxSize_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.devicePixelContentBoxSize_tracks

/-- info: 'SvelteRender.Rows1112Thr.clientWidth_scrollbar_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.clientWidth_scrollbar_stale

/-- info: 'SvelteRender.Rows1112Thr.offsetWidth_inline_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.offsetWidth_inline_stale

/-- info: 'SvelteRender.Rows1112Thr.contentRect_padding_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.contentRect_padding_stale
