/-
  Annex D.7 (SvelteSSR), package 10-template-tags-10: the axioms of the theorems that state the requirements.
  Only the axioms of Lean's core library occur (formal/lean/README.md).
-/
import SvelteSSR.Pkg10TemplateTags10Examples

/-! ## snippet.raw.render -/

/-- info: 'SvelteSSR.Pkg10TemplateTags10.raw_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.raw_tag

/-- info: 'SvelteSSR.Pkg10TemplateTags10.raw_inserted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.raw_inserted

/-- info: 'SvelteSSR.Pkg10TemplateTags10.mounted_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.mounted_now

/-- info: 'SvelteSSR.Pkg10TemplateTags10.flushed_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.flushed_now

/-- info: 'SvelteSSR.Pkg10TemplateTags10.frag_shows' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.frag_shows

/-- info: 'SvelteSSR.Pkg10TemplateTags10.mounted_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.mounted_tag

/-- info: 'SvelteSSR.Pkg10TemplateTags10.flushed_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.flushed_tag

/-! ## snippet.raw.getters -/

/-- info: 'SvelteSSR.Pkg10TemplateTags10.raw_getters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.raw_getters

/-- info: 'SvelteSSR.Pkg10TemplateTags10.effect_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.effect_reads

/-- info: 'SvelteSSR.Pkg10TemplateTags10.effect_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.effect_reruns

/-- info: 'SvelteSSR.Pkg10TemplateTags10.getter_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.getter_effect

/-! ## snippet.raw.setup -/

/-- info: 'SvelteSSR.Pkg10TemplateTags10.raw_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.raw_events

/-- info: 'SvelteSSR.Pkg10TemplateTags10.raw_setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.raw_setup

/-- info: 'SvelteSSR.Pkg10TemplateTags10.flush_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.flush_each

/-- info: 'SvelteSSR.Pkg10TemplateTags10.silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.silent

/-! ## snippet.raw.teardown -/

/-- info: 'SvelteSSR.Pkg10TemplateTags10.torn_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.torn_down

/-- info: 'SvelteSSR.Pkg10TemplateTags10.raw_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.raw_removed

/-- info: 'SvelteSSR.Pkg10TemplateTags10.unmounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.unmounted

/-! ## snippet.raw.not-reactive -/

/-- info: 'SvelteSSR.Pkg10TemplateTags10.render_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.render_once

/-- info: 'SvelteSSR.Pkg10TemplateTags10.raw_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.raw_kept

/-! ## snippet.raw.single-element -/

/-- info: 'SvelteSSR.Pkg10TemplateTags10.single_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.single_element

/-! ## snippet.raw.server -/

/-- info: 'SvelteSSR.Pkg10TemplateTags10.server_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.server_raw

/-- info: 'SvelteSSR.Pkg10TemplateTags10.server_client' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.server_client

/-- info: 'SvelteSSR.Pkg10TemplateTags10.server_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.server_tag

/-- info: 'SvelteSSR.Pkg10TemplateTags10.server_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.server_events

/-! ## snippet.raw.hydrate -/

/-- info: 'SvelteSSR.Pkg10TemplateTags10.adopt_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.adopt_order

/-- info: 'SvelteSSR.Pkg10TemplateTags10.hydrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.hydrated

/-- info: 'SvelteSSR.Pkg10TemplateTags10.hydrate_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.hydrate_same

/-- info: 'SvelteSSR.Pkg10TemplateTags10.hydrate_no_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags10.hydrate_no_mismatch
