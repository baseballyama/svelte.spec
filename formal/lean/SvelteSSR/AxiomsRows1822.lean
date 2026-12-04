/-
  Annex D.7 (SvelteSSR): axiom audit of `SvelteSSR/Rows1822SpecInt.lean` and
  `SvelteSSR/Rows1822RefClose.lean` (sec-annex-d-ssr-rows1822-spec): the integration theorems of
  sec-annex-d-ssr-int under `Markers.Spec` and with the reference's marker texts, and the failed
  boundary with the reference's placement of its markers. Each `#guard_msgs` fails the build if a
  theorem depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx`. Every theorem of these files is listed here
  (sec-annex-d-lean-checking).
-/
import SvelteSSR.Rows1822RefClose

/-- info: 'SvelteSSR.SpecInt.ssr_hydrate_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecInt.ssr_hydrate_failed

/-- info: 'SvelteSSR.SpecInt.failedMarker_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecInt.failedMarker_clean

/-- info: 'SvelteSSR.SpecInt.ssr_parse_hydrate_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecInt.ssr_parse_hydrate_failed

/-- info: 'SvelteSSR.SpecInt.ssr_hydrate_hoisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecInt.ssr_hydrate_hoisted

/-- info: 'SvelteSSR.SpecInt.hydrateAsync_resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecInt.hydrateAsync_resolved

/-- info: 'SvelteSSR.SpecInt.core_render_hydrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecInt.core_render_hydrate

/-- info: 'SvelteSSR.SpecInt.ref_ssr_hydrate_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecInt.ref_ssr_hydrate_all

/-- info: 'SvelteSSR.SpecInt.ref_parse_hydrate_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecInt.ref_parse_hydrate_failed

/-- info: 'SvelteSSR.SpecIntRef.srvBoundaryRef_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecIntRef.srvBoundaryRef_failed

/-- info: 'SvelteSSR.SpecIntRef.ssr_hydrate_failed_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecIntRef.ssr_hydrate_failed_close

/-- info: 'SvelteSSR.SpecIntRef.ssr_parse_hydrate_failed_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecIntRef.ssr_parse_hydrate_failed_close

/-- info: 'SvelteSSR.SpecIntRef.ref_parse_hydrate_failed_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecIntRef.ref_parse_hydrate_failed_close
