/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-17: the axioms that the theorems use. A theorem that used
  another axiom, or `sorry`, would make the build fail.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy17Command
import SvelteRender.Pkg91AnnexBLegacy17Examples

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.safe_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.safe_eq

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.bnd_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.bnd_keep

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.env_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.env_keep

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.ex_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.ex_keep

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.resolve_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.resolve_keep

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.partsOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.partsOf_eq

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.flush_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.flush_same

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.good_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.good_write

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.step_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.step_same

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.runs_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.runs_reach

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.mark_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.mark_mode

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.place_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.place_mode

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.content_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.content_mode

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.let_signal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.let_signal

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.let_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.let_mode

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.runs_let_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.runs_let_default

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.runs_let_rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.runs_let_rename

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.runs_let_destructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.runs_let_destructure

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.runs_let_named_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.runs_let_named_element

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.runs_let_named_fragment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.runs_let_named_fragment

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.runs_let_slotted_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.runs_let_slotted_component

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.runs_let_children_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.runs_let_children_invalid

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.runs_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.runs_step

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.intact_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.intact_of

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.Cmd.eqs_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.Cmd.eqs_strict

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.Cmd.eqs_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.Cmd.eqs_lawful

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.Cmd.compile_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.Cmd.compile_mode

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.Cmd.cmd_intact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.Cmd.cmd_intact

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.Examples.lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.Examples.lawful

/-- info: 'SvelteRender.Pkg91AnnexBLegacy17.Examples.lawful'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy17.Examples.lawful'
