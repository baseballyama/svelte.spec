/-
  Annex D.7 (SvelteSSR), work package 02-markup-15: `svelte-ignore` and the runtime warnings (markup.ignore.runtime).

  Two of the runtime warning codes that a comment can ignore are warnings of hydration (`src_warning`, `html_warning` in
  `Pkg02Markup15Warn.lean`). The runtime behavior of the six others is modelled in the packages of their clauses, where
  a flag says that the warning is ignored. Here the flag is what the compiler computes: whether a comment that applies
  to the node, or to a node around it, lists the code (`flag`); and with it the behavior of the node emits no such
  warning, whatever else it does.
-/
import SvelteSSR.Pkg02Markup15Warn
import SvelteReactivity.Pkg04State11Reqs
import SvelteReactivity.Pkg06Props06Warn
import SvelteRender.Pkg11Bindings11Events
import SvelteAsync.Pkg08Async04Waterfall

namespace SvelteSSR.Pkg02Markup15

open SvelteCore SvelteStatic.Pkg02Markup05

set_option autoImplicit false

/-- Whether one of the comments with the data `cs` ignores `code`: what the compiler passes to the runtime. -/
def flag (runes : Bool) (cs : List String) (code : String) : Bool := (codesL runes cs).contains code

theorem flag_iff {runes : Bool} {cs : List String} {code : String} (hc : code ∈ SvelteStatic.warningCodes) :
    flag runes cs code = true ↔ ∃ d ∈ cs, Ignoring runes d code := by
  unfold flag; rw [List.contains_iff_mem, codesL_iff hc]

/-- The runtime warning codes that a comment can ignore (sec-svelte-ignore). -/
def runtimeCodes : List String :=
  ["await_waterfall", "await_reactivity_loss", "state_snapshot_uncloneable", "binding_property_non_reactive",
   "hydration_attribute_changed", "hydration_html_changed", "ownership_invalid_binding", "ownership_invalid_mutation"]

theorem runtime_known : ∀ c ∈ runtimeCodes, c ∈ SvelteStatic.warningCodes := by decide

theorem flag_true {runes : Bool} {cs : List String} {code : String} (hr : code ∈ runtimeCodes)
    (h : ∃ d ∈ cs, Ignoring runes d code) : flag runes cs code = true := (flag_iff (runtime_known _ hr)).mpr h

section hydration
open SvelteRender SvelteSSR
variable {V : Type} {S : MCtx V} {M : Markers} {runes : Bool} {sc : Scope V}

/-- `hydration_attribute_changed` and `hydration_html_changed` (markup.ignore.runtime): a warning of a hydration names an
    element or HTML tag to which, and to whose ancestors, no comment applies that lists the code. -/
theorem hydration_ignored {ns : List Nd} {D D' : List DT} {recs : List Adopted} {dev : Bool} {w : Warn}
    (h : hydrate S M runes sc ns D = .ok (D', recs)) (hw : w ∈ warnings S dev recs) :
    w.code ∈ runtimeCodes ∧ ∃ cs n X, Meets S M runes sc [] [] ns D cs n X ∧
      ((∃ e, n = .html w.pos e) ∨ ∃ a b c d, n = .el w.pos a b c d) ∧ ¬ ∃ d ∈ cs, Ignoring runes d w.code := by
  obtain ⟨code, pos⟩ := w
  have hcode : code = attributeChanged ∨ code = htmlChanged := by
    obtain ⟨_, a, _, ha⟩ := mem_warnings.mp hw
    cases a <;> simp only [warn1] at ha <;> split at ha
    · cases ha
    · obtain ⟨_, _, he⟩ := List.mem_map.mp ha; exact .inl (congrArg Warn.code he).symm
    · cases ha
    · rw [List.mem_singleton] at ha; exact .inr (congrArg Warn.code ha)
  rcases hcode with rfl | rfl
  · obtain ⟨_, cs, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, h2⟩ := (src_warning h).mp hw
    exact ⟨(by show attributeChanged ∈ runtimeCodes; decide), cs, _, _, h1, .inr ⟨_, _, _, _, rfl⟩, h2⟩
  · obtain ⟨_, cs, _, _, _, _, _, h1, _, _, _, h2⟩ := (html_warning h).mp hw
    exact ⟨(by show htmlChanged ∈ runtimeCodes; decide), cs, _, _, h1, .inl ⟨_, rfl⟩, h2⟩
end hydration

section others
open SvelteReactivity.StateExt (H SV XJ)
open SvelteReactivity

variable {P : Type} [DecidableEq P] {runes : Bool} {cs : List String}

/-- `state_snapshot_uncloneable` (markup.ignore.runtime): a call of `$state.snapshot` to which, or to a node around it, a
    comment applies that lists the code leaves the warnings as they are, whatever it copies. -/
theorem snapshot_ignored {C : Pkg04State11.Ctx P} {eq : Nat → SV P → SV P → Bool} (hM : Pkg04State11.Mute C.E)
    (hc : ∃ d ∈ cs, Ignoring runes d "state_snapshot_uncloneable") (v : XJ P) (h : H P) (σ : Nat → SV P) :
    ((Pkg04State11.snapshotCall C (codesL runes cs) v h).exec eq σ).1.mem.warns = h.warns :=
  Pkg04State11.ignored_silent hM ((codesL_iff (runtime_known _ (by decide))).mpr hc) v h σ

/-- `ownership_invalid_mutation` (markup.ignore.runtime): a mutation of a prop, in the situation of
    `Pkg06Props06.mutation_warning_iff`, to which such a comment applies adds no warning to those that the same mutation
    gives in production mode. -/
theorem mutation_ignored (E : StateExt.Env P) (hE : Pkg06Props06.EnvKeepW E) {I : Pkg06Props06.Inst P}
    (hA : ∀ k, Pkg06Props06.KeepW (Pkg06Props06.propGet I.args k)) {m : Pkg06Props06.Mutation P} {d : Pkg06Props06.Field P}
    (hroot : m.root = .prop d) (hf : m.ignored = flag runes cs "ownership_invalid_mutation")
    (hc : ∃ d ∈ cs, Ignoring runes d "ownership_invalid_mutation")
    {eq : Nat → SV P → SV P → Bool} {σ σ1 : Nat → SV P} {h h1 h2 : H P} {B : List (StateExt.Prg.Act (SV P))}
    (hprod : (Pkg06Props06.mutate E (Pkg06Props06.prod I) m h).exec eq σ = (.ok () h1, B, σ1))
    (hdev : ((Pkg06Props06.mutate E I m h).exec eq σ).1 = .ok () h2) (hn : Pkg06Props06.NotAssigned d h1 σ1)
    (hd : ∀ v h', ((Pkg06Props06.propGet I.args d.key h1).exec eq σ1).1 = .ok v h' → v = .undef → d.fallback = none) :
    h2.warns = h1.warns := by
  refine (Pkg06Props06.mutation_warning_iff E hE hA hroot hprod hdev hn hd).2 fun hw => ?_
  have := hw.notIgnored
  rw [hf, flag_true (by decide) hc] at this; cases this

/-- `ownership_invalid_binding` (markup.ignore.runtime): a component that passes the local binding of a prop with `bind:`,
    where such a comment applies to the child component, emits no warning. -/
theorem binding_ignored (E : StateExt.Env P) {I : Pkg06Props06.Inst P} {d : Pkg06Props06.Field P}
    (hA : Pkg06Props06.KeepW (Pkg06Props06.readLocal I.args d))
    (hc : ∃ d ∈ cs, Ignoring runes d "ownership_invalid_binding")
    {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {h : H P}
    (hr : ∃ v h1, ((Pkg06Props06.readLocal I.args d h).exec eq σ).1 = .ok v h1) :
    ∃ h2, ((Pkg06Props06.bindChild E I d (flag runes cs "ownership_invalid_binding") h).exec eq σ).1 =
      .ok (Pkg06Props06.bindAttr E I d) h2 ∧ h2.warns = h.warns := by
  obtain ⟨h2, h3, _, h4⟩ := Pkg06Props06.binding_warning_iff E hA (flag runes cs "ownership_invalid_binding") hr
  refine ⟨h2, h3, h4 fun hw => ?_⟩
  have := hw.notIgnored
  rw [flag_true (by decide) hc] at this; cases this

/-- `binding_property_non_reactive` (markup.ignore.runtime): on every page and for every list of events, a `bind:`
    directive of an element to which such a comment applies is never warned about. -/
theorem non_reactive_ignored {S : SvelteRender.Pkg11Bindings11.Sys P} (n : Nat) (ops : List (SvelteRender.Pkg11Bindings11.Op P))
    {e i : Nat} {el : SvelteRender.Pkg11Bindings11.Elem P} {b : SvelteRender.Pkg11Bindings11.Bind P}
    (he : S.els[e]? = some el) (hb : el.bindAt i = some b)
    (hf : b.ignored = flag runes cs "binding_property_non_reactive")
    (hc : ∃ d ∈ cs, Ignoring runes d "binding_property_non_reactive") :
    .warn e i ∉ (SvelteRender.Pkg11Bindings11.run S n ops).log := by
  intro hm
  obtain ⟨pre, post, hl⟩ := List.append_of_mem hm
  obtain ⟨⟨el', b', h1, h2, h3⟩, _⟩ := SvelteRender.Pkg11Bindings11.warn_once n ops hl
  rw [he] at h1; cases h1
  rw [hb] at h2; cases h2
  have := (SvelteRender.Pkg11Bindings11.checked_iff el b).mp h3
  rw [hf, flag_true (by decide) hc] at this
  cases this.2.2.1
end others

section async
open SvelteAsync.Full.Pkg08Async04
variable {V : Type} {runes : Bool} {cs : List String}

/-- How an `await` or `for await` of a component is compiled (sec-async-expressions-warnings), with the comments `cs` that
    apply to it or to a node around it. -/
def awaitMode (runes : Bool) (cs : List String) : AwK := if flag runes cs "await_reactivity_loss" then .ignored else .watched

/-- `await_reactivity_loss` (markup.ignore.runtime): after an `await` to which such a comment applies, no read of the
    thread up to its next compiled await warns, nor one of a function that it calls then. -/
theorem loss_ignored (hc : ∃ d ∈ cs, Ignoring runes d "await_reactivity_loss") (t : Trace V) (i : Nat) (a : Except String V)
    {r : Trace V} (hr : ∀ l', (i, l') ∈ r → l'.cover = none) :
    (∀ l : Lab V, ¬ IsLoss (r ++ (i, .aw (awaitMode runes cs) a) :: t) (i, l)) ∧
    ∀ (r' : Trace V) (j : Nat) (l : Lab V), (∀ l', (j, l') ∈ r' → l'.cover = none) →
      ¬ IsLoss (r' ++ (i, .spawn j) :: (r ++ (i, .aw (awaitMode runes cs) a) :: t)) (j, l) := by
  have : awaitMode runes cs = .ignored := by unfold awaitMode; rw [flag_true (by decide) hc]; rfl
  rw [this]; exact ignored_covers t i a hr

/-- `await_reactivity_loss` for a `for await` statement (markup.ignore.runtime): the reads of the iterator do not warn. -/
theorem for_loss_ignored (hc : ∃ d ∈ cs, Ignoring runes d "await_reactivity_loss") (t r : Trace V) (i j : Nat) (l : Lab V)
    (hr : ∀ l', (j, l') ∈ r → l'.cover = none) :
    ¬ IsLoss (r ++ (i, .spawn j) :: (i, .mark (.iter (awaitMode runes cs))) :: t) (j, l) := by
  have : awaitMode runes cs = .ignored := by unfold awaitMode; rw [flag_true (by decide) hc]; rfl
  rw [this]; exact for_await_ignored t r i j l hr

variable [DecidableEq V] [Inhabited V]

/-- The async deriveds that are checked for `await_waterfall`: those of an instance script (`der`) to whose declaration no
    comment applies that lists the code; `at_ j` are the comments of async derived `j`. -/
def watched (runes : Bool) (at_ : Nat → List String) (der : Nat → Bool) (j : Nat) : Bool :=
  der j && !flag runes (at_ j) "await_waterfall"

theorem warned_der (c : Cmp V) (der : Nat → Bool) : ∀ l : List (WOp V),
    (∀ j ∈ (wrun c der l).fresh, der j = true) ∧ ∀ j ∈ (wrun c der l).warned, der j = true
  | [] => ⟨nofun, nofun⟩
  | w :: l => by
    obtain ⟨h1, h2⟩ := warned_der c der l
    cases w with
    | op o =>
      refine ⟨fun j hj => ?_, h2⟩
      simp only [wrun, wstep, List.mem_filter, List.mem_append, Bool.and_eq_true] at hj
      rcases hj.1 with h | h
      · exact h.2.1.1
      · exact h1 j h
    | peek k => exact ⟨fun j hj => h1 j (List.mem_filter.mp hj).1, h2⟩
    | timer =>
      refine ⟨nofun, fun j hj => ?_⟩
      simp only [wrun, wstep] at hj
      split at hj
      · rcases List.mem_append.mp hj with h | h
        · exact h1 j h
        · exact h2 j h
      · exact h2 j hj

/-- `await_waterfall` (markup.ignore.runtime): for every component and every list of inputs, an async derived to whose
    declaration such a comment applies is never warned about. -/
theorem waterfall_ignored (c : Cmp V) (at_ : Nat → List String) (der : Nat → Bool) (l : List (WOp V)) {j : Nat}
    (hc : ∃ d ∈ at_ j, Ignoring runes d "await_waterfall") : j ∉ (wrun c (watched runes at_ der) l).warned := by
  intro hj
  have := (warned_der c _ l).2 j hj
  unfold watched at this
  rw [flag_true (by decide) hc] at this
  simp at this
end async

end SvelteSSR.Pkg02Markup15
