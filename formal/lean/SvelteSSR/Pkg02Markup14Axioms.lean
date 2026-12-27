/-
  Annex D.7 (SvelteSSR), work package 02-markup-14: the axioms that each theorem of the package depends on.
  The build fails when one depends on another axiom.
-/
import SvelteSSR.Pkg02Markup14Examples

namespace SvelteSSR.Pkg02Markup14

/-- info: 'SvelteSSR.Pkg02Markup14.serialize_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms serialize_plain

/-- info: 'SvelteSSR.Pkg02Markup14.area_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_entry

/-- info: 'SvelteSSR.Pkg02Markup14.no_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_content

/-- info: 'SvelteSSR.Pkg02Markup14.area_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_inner

/-- info: 'SvelteSSR.Pkg02Markup14.readsAs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms readsAs

/-- info: 'SvelteSSR.Pkg02Markup14.area_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_attribute

/-- info: 'SvelteSSR.Pkg02Markup14.area_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_content

/-- info: 'SvelteSSR.Pkg02Markup14.area_default_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_default_value

/-- info: 'SvelteSSR.Pkg02Markup14.select_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms select_tag

/-- info: 'SvelteSSR.Pkg02Markup14.entry_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_val

/-- info: 'SvelteSSR.Pkg02Markup14.select_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms select_entry

/-- info: 'SvelteSSR.Pkg02Markup14.no_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_entry

/-- info: 'SvelteSSR.Pkg02Markup14.select_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms select_value

/-- info: 'SvelteSSR.Pkg02Markup14.select_without_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms select_without_value

/-- info: 'SvelteSSR.Pkg02Markup14.select_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms select_default

/-- info: 'SvelteSSR.Pkg02Markup14.optionText_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms optionText_core

/-- info: 'SvelteSSR.Pkg02Markup14.option_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms option_attribute

/-- info: 'SvelteSSR.Pkg02Markup14.option_no_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms option_no_value

/-- info: 'SvelteSSR.Pkg02Markup14.option_expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms option_expression

/-- info: 'SvelteSSR.Pkg02Markup14.option_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms option_text

/-- info: 'SvelteSSR.Pkg02Markup14.Cmd.host_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cmd.host_ok

/-- info: 'SvelteSSR.Pkg02Markup14.Examples.noKey_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Examples.noKey_id

/-- info: 'SvelteSSR.Pkg02Markup14.Examples.unbound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Examples.unbound

/-- info: 'SvelteSSR.Pkg02Markup14.Examples.witness_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Examples.witness_area

/-- info: 'SvelteSSR.Pkg02Markup14.Examples.witness_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Examples.witness_content

/-- info: 'SvelteSSR.Pkg02Markup14.Examples.witness_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Examples.witness_default

/-- info: 'SvelteSSR.Pkg02Markup14.Examples.witness_select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Examples.witness_select

end SvelteSSR.Pkg02Markup14
