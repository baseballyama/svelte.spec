/-
  Annex D.5 (SvelteStatic), work package 08-async-12: examples. The hypotheses of the theorems of
  `Pkg08Async12Positions.lean` hold for the component `<p title={await c}>{#await await c}{/await}</p>` in async mode.
-/
import SvelteStatic.Pkg08Async12Positions
import SvelteStatic.Pkg08Async01Examples
import SvelteAsync.Pkg08Async12Examples

namespace SvelteStatic.Pkg08Async12.Examples

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg08Async01 SvelteStatic.Pkg08Async01.Examples
open SvelteAsync.Pkg08Async12 (T Ex Prg Pos App St Reach Seen dom)
open SvelteAsync.Pkg08Async12.Examples (aw)

/-- `{await c}` at another place. -/
def tag : ExpressionTag := ⟨js 120 127 "await c", ⟨119, 128⟩⟩
/-- `{#await await c}{/await}` -/
def block : AwaitBlock := ⟨js 130 137 "await c", some [], none, none, ⟨122, 146⟩⟩
/-- `<p title={await c}>{await c}{#await await c}{/await}</p>` -/
def el : Element := ⟨.regular, "p", ⟨71, 72⟩, [.attribute title], [.expressionTag tag, .awaitBlock block], .endTag, ⟨70, 150⟩⟩
/-- The component. -/
def compA : Component := { SvelteStatic.Pkg08Async01.Examples.comp with scripts := [], fragment := [.element el] }

/-- The input: the option is on, runes mode. -/
def inp : UInput :=
  { input (opts true true) with
    groups := [⟨[SvelteStatic.Pkg08Async01.Examples.aw "c" 80], ⟨80, 87⟩, .template⟩,
      ⟨[SvelteStatic.Pkg08Async01.Examples.aw "c" 120], ⟨120, 127⟩, .template⟩,
      ⟨[SvelteStatic.Pkg08Async01.Examples.aw "c" 130], ⟨130, 137⟩, .template⟩] }

/-- Every expression awaits the source 0. -/
def lang : Lang Int where
  expr := fun _ => .asy [] aw
  operand := fun _ => ([], aw)
  args := fun _ => [.asy [] aw]
  content := fun _ => .nil
  body := fun _ => .nil
  text := fun _ => 0

/-- The running component. -/
def app : App Int := { SvelteAsync.Pkg08Async12.Examples.app with tmpl := Pkg08Async12.comp lang compA.fragment }

theorem visits : ∀ v ∈ fragVisits (inp.ctx compA).st compA, v.nodes = compA.fragment ∨ v.nodes = el.children ∨ v.nodes = [] := by
  have h : (fragVisits (inp.ctx compA).st compA).map (·.nodes) = [compA.fragment, el.children, []] := rfl
  intro v hv
  have : v.nodes ∈ (fragVisits (inp.ctx compA).st compA).map (·.nodes) := List.mem_map_of_mem hv
  rw [h] at this
  simpa using this

/-- No `await` is where it is forbidden. -/
theorem no_banned : ∀ v ∈ fragVisits (inp.ctx compA).st compA, ∀ n ∈ v.nodes, ∀ js k, Position n js k → k = .allowed := by
  intro v hv n hn js k hp
  have hel : ∀ {js k}, Position (.element el) js k → k = .allowed := by
    intro js k hp
    have hd : ∀ {d}, AttrItem.directive d ∉ el.attributes := by simp [el]
    have ha : ∀ {j sp}, AttrItem.attach j sp ∉ el.attributes := by simp [el]
    cases hp with
    | bannedDirective h => exact absurd h hd
    | bind h => exact absurd h hd
    | attach h => exact absurd h ha
    | _ => rfl
  rcases visits v hv with h | h | h <;> rw [h] at hn
  · have : n = .element el := List.mem_singleton.1 hn
    subst this; exact hel hp
  · have : n = .expressionTag tag ∨ n = .awaitBlock block := by simpa [el] using hn
    rcases this with rfl | rfl <;> cases hp <;> rfl
  · cases hn

theorem on_ : asyncOn inp compA := rfl
theorem runes_ : (inp.ctx compA).mode = .runes := rfl

/-- The root fragment is the template, and that of the element is in it (`inside_sub`). -/
theorem in_root : Sub app.tmpl (Pkg08Async12.comp lang compA.fragment) := .refl
theorem in_el : Sub app.tmpl (Pkg08Async12.comp lang el.children) :=
  inside_sub lang (.element (e := el) .refl (List.mem_singleton.2 rfl) rfl)

/-- The value of the attribute contains a suspending `await`. -/
theorem title_suspends : Suspends inp compA titleJs := by
  refine ⟨SvelteStatic.Pkg08Async01.Examples.aw "c" 80, List.mem_singleton.2 rfl, [], _, _, .root _, ?_, by simp⟩
  intro pre q post h
  simp at h

/-- The attribute `title={await c}` is evaluated at its position (`suspending_positions`). -/
example : (∀ d ∈ checkAsync inp compA, isAwaitDiag d = false) ∧
    ∃ t i, Sub app.tmpl t ∧ (SvelteAsync.Pkg08Async12.exprs t)[i]? = some (.attr "title" 0, .asy [] aw) ∧
      EvaluatedAt app t i (.attr "title" 0) (.asy [] aw) :=
  ⟨(suspending_positions (V := Int) inp compA on_ runes_ (fun v hv n hn js k hp hk => absurd (no_banned v hv n hn js k hp) hk)).1,
    listed_evaluated (n := .element el) in_root (List.mem_singleton.2 rfl) (.attribute (e := el) (a := title) (i := 0) (List.mem_singleton.2 rfl) (by decide) rfl)⟩

/-- The await block (`await_evaluated`). -/
example := await_evaluated (A := app) in_el (b := block) (by simp [el])

/-! ## An argument of a `{@render}` tag -/

/-- `s(await c)` -/
def callJs : Js := js 80 90 "s(await c)"
/-- `{@render s(await c)}` -/
def render : RenderTag := ⟨callJs, ⟨70, 91⟩⟩
/-- The component. -/
def compB : Component := { SvelteStatic.Pkg08Async01.Examples.comp with scripts := [], fragment := [.renderTag render] }
/-- The argument `await c`, and the call. -/
def argB : Es := SvelteStatic.Pkg08Async01.Examples.aw "c" 82
def callB : Es := .call (.ident "s" ⟨80, 81⟩) [argB] false ⟨80, 90⟩
/-- The input: the option is on, runes mode. -/
def inpB : UInput := { input (opts true true) with groups := [⟨[callB], ⟨80, 90⟩, .template⟩] }
/-- The running component. -/
def appB : App Int := { app with tmpl := Pkg08Async12.comp lang compB.fragment }

theorem arg_suspends : SuspendsIn inpB compB argB := ⟨[], _, _, .root _, fun pre q post h => by simp at h, by simp⟩

/-- The only tree of the component is that of the call. -/
theorem treesB {js : Js} {e : Es} (h : e ∈ (treesOf inpB.groups).tmpl js) : e = callB := by
  have : (treesOf inpB.groups).tmpl js = [callB] ∨ (treesOf inpB.groups).tmpl js = [] := by
    simp only [treesOf, inpB, List.find?_cons, List.find?_nil]
    split <;> simp
  rcases this with h' | h' <;> rw [h'] at h
  · exact List.mem_singleton.1 h
  · cases h

/-- The semantics makes every expression with an `await` async. -/
theorem respectsB : Respects inpB compB lang where
  expr := fun _ _ => ⟨[], aw, rfl⟩
  args := by
    intro js e he f as hc k a hk _
    cases treesB he
    cases hc
    cases k with
    | zero => exact ⟨[], aw, rfl⟩
    | succ k => simp at hk

theorem visitsB : ∀ v ∈ fragVisits (inpB.ctx compB).st compB, v.nodes = compB.fragment := by
  have h : (fragVisits (inpB.ctx compB).st compB).map (·.nodes) = [compB.fragment] := rfl
  intro v hv
  have : v.nodes ∈ (fragVisits (inpB.ctx compB).st compB).map (·.nodes) := List.mem_map_of_mem hv
  rw [h] at this
  simpa using this

/-- The argument of the `{@render}` tag is evaluated at its position (`suspending_positions`). -/
example : ∃ us p t i, (lang.args callJs)[0]? = some (.asy us p) ∧ Sub appB.tmpl t ∧
    (SvelteAsync.Pkg08Async12.exprs t)[i]? = some (.arg 0, .asy us p) ∧ EvaluatedAt appB t i (.arg 0) (.asy us p) := by
  have h := (suspending_positions (V := Int) inpB compB rfl rfl (fun v hv n hn js k hp hk => by
    rw [visitsB v hv] at hn
    cases List.mem_singleton.1 hn
    cases hp; exact absurd rfl hk)).2 lang respectsB appB _ List.mem_cons_self .refl (.renderTag render) List.mem_cons_self
  exact h.2.1 render rfl callB (List.mem_singleton.2 rfl) _ _ .call 0 argB rfl arg_suspends

/-- The `await` of the call is in the argument (`call_split`). -/
example : SuspendsIn inpB compB (.ident "s" ⟨80, 81⟩) ∨ ∃ (k : Nat) (a : Es), [argB][k]? = some a ∧ SuspendsIn inpB compB a :=
  .inr ⟨0, argB, rfl, arg_suspends⟩

end SvelteStatic.Pkg08Async12.Examples
