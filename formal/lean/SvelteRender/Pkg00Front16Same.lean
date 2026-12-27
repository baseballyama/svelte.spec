/-
  Annex D.6 (SvelteRender), work package 00-front-16: **the command `render` on two components that differ
  only in the amount or kind of white space** (notation.tests.whitespace-insignificant). The components of a
  program are lowered one after the other, each with its own source text, and the output of the command
  is the same: the DOM of every step, the identity of its nodes, the listeners that run, and the errors.
-/
import SvelteRender.Pkg00Front16Lower
import SvelteRender.Pkg00Front16Runs
import SvelteRender.Command

set_option linter.unusedVariables false

namespace SvelteRender.Pkg00Front16

open SvelteCore SvelteRender SvelteRender.Lower SvelteRender.Cmd SvelteRender.Tiny Lean
open SvelteStatic.Pkg00Front16 (Mv L2 E2)

/-! ## The components of a program -/

/-- Two components of a program that differ only in positions: the same name and the same props, and
    fragments that are one fragment with two moves of its positions. For two source texts that differ only
    in the white space of `_` and `__`, `SvelteStatic.Pkg00Front16.placed_of` gives the fragment and the moves
    (notation.tests.whitespace-insignificant). -/
structure SameComp (c₁ c₂ : CompIn) : Prop where
  name : c₁.name = c₂.name
  props : c₁.props = c₂.props
  fragment : ∃ (σ₁ σ₂ : Mv) (ns : List Node), c₁.fragment = ns.map (SvelteStatic.Pkg00Front16.A.SvelteCore.Node σ₁) ∧
    c₂.fragment = ns.map (SvelteStatic.Pkg00Front16.A.SvelteCore.Node σ₂)

/-- The components of a program, lowered in order, with the lowering `lower` of a fragment
    (sec-annex-d-render-executable). -/
def lowerAll (lower : List Node → LM (List RNode)) (cs : List CompIn) : LM (List (String × CompDef)) :=
  cs.mapM fun c => do
    let body ← lower c.fragment
    pure (c.name, { props := c.props.map (fun p => (p.name, p.default.map mkJs)), body := body })

/-- Two states of the lowering that are the same up to positions (sec-snippet-block). -/
def SameState (s₁ s₂ : LState) : Prop :=
  s₁.next = s₂.next ∧ s₁.snippets.map (fun p => (p.1, jSnip noPos p.2)) = s₂.snippets.map (fun p => (p.1, jSnip noPos p.2))

theorem snippets_iff (σ : Mv) : ∀ l₁ l₂ : List (Nat × SnipDef),
    L2 (fun x' x => SvelteStatic.Pkg00Front16.P2 (fun x' x => x' = x)
      (fun x' x => SvelteStatic.Pkg00Front16.S.SvelteRender.SnipDef σ x' x) x' x) l₁ l₂ ↔
    l₁.map (fun p => (p.1, jSnip noPos p.2)) = l₂.map (fun p => (p.1, jSnip noPos p.2))
  | [], [] => ⟨fun _ => rfl, fun _ => .nil⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | x :: l₁, y :: l₂ => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, ← snippets_iff σ l₁ l₂]
    constructor
    · intro h
      cases h with
      | cons h hl => exact ⟨⟨h.1, h.2⟩, hl⟩
    · exact fun h => .cons ⟨h.1.1, h.1.2⟩ h.2

theorem state_iff (σ : Mv) (s₁ s₂ : LState) :
    SvelteStatic.Pkg00Front16.S.SvelteRender.Lower.LState σ s₁ s₂ ↔ SameState s₁ s₂ :=
  and_congr_right fun _ => (and_true _).to_iff.trans (snippets_iff σ _ _)

/-- A lowering of fragments that does not depend on positions (sec-annex-d-render-core). -/
def Moves (lower : List Node → LM (List RNode)) : Prop :=
  ∀ (σ : Mv) (ns : List Node) (s₁ s₂ : LState), SameState s₁ s₂ →
    E2 (fun r₁ r₂ => r₁.1 = jL (SvelteStatic.Pkg00Front16.A.SvelteCore.Js σ) r₂.1 ∧ SameState r₁.2 r₂.2)
      (lower (ns.map (SvelteStatic.Pkg00Front16.A.SvelteCore.Node σ)) s₁) (lower ns s₂)

theorem moves_of {lower : List Node → LM (List RNode)}
    (h : ∀ (σ : Mv) (ns' ns : List Node), L2 (fun x' x => x' = SvelteStatic.Pkg00Front16.A.SvelteCore.Node σ x) ns' ns →
      ∀ a' a : LState, SvelteStatic.Pkg00Front16.S.SvelteRender.Lower.LState σ a' a →
        E2 (fun x' x => SvelteStatic.Pkg00Front16.P2 (fun x' x => L2 (fun x' x =>
            x' = SvelteStatic.Pkg00Front16.A.SvelteRender.RNode σ x) x' x)
          (fun x' x => SvelteStatic.Pkg00Front16.S.SvelteRender.Lower.LState σ x' x) x' x) (lower ns' a') (lower ns a)) :
    Moves lower := by
  intro σ ns s₁ s₂ hs
  have g := h σ (ns.map _) ns (by
    induction ns with
    | nil => exact .nil
    | cons x l ih => exact .cons rfl ih) s₁ s₂ ((state_iff σ _ _).mpr hs)
  generalize lower (ns.map _) s₁ = r₁ at g ⊢
  generalize lower ns s₂ = r₂ at g ⊢
  cases g with
  | error => exact .error
  | ok g =>
    refine .ok ⟨?_, (state_iff σ _ _).mp g.2⟩
    rw [g.1.toMap fun _ _ h => h, ← SvelteStatic.Pkg00Front16.AL.SvelteRender.RNode_map, SvelteStatic.Pkg00Front16.nodes_j]

/-- The shape of render tags of the tiny language reads the text of the expression only, and its fragments
    have the place of the tag (sec-render-tag-syntax, sec-annex-d-render-tiny). -/
theorem renderCall_moves (σ : Mv) (e' e : Js) (h : e' = SvelteStatic.Pkg00Front16.A.SvelteCore.Js σ e) :
    SvelteStatic.Pkg00Front16.O2 (fun x' x => SvelteStatic.Pkg00Front16.P2 (fun x' x => x' = x) (fun x' x =>
      SvelteStatic.Pkg00Front16.P2 (fun x' x => L2 (fun x' x => x' = SvelteStatic.Pkg00Front16.A.SvelteCore.Js σ x) x' x)
        (fun x' x => x' = x) x' x) x' x) (Tiny.renderCall e') (Tiny.renderCall e) := by
  subst h
  unfold Tiny.renderCall
  dsimp only
  repeat' split
  all_goals first
    | exact .none
    | exact .some ⟨rfl, SvelteStatic.Pkg00Front16.R.List.map (fun x' x => x' = x) _ _ _ (fun _ _ h => by subst h; rfl) _ _
        (L2.rfl' (fun _ => rfl) _), rfl⟩

/-- The lowering of the command `render` does not depend on positions. -/
theorem unify_moves (names : List String) : Moves (Unify.lowerComponent names Tiny.renderCall) :=
  moves_of fun σ ns' ns h => SvelteStatic.Pkg00Front16.R.SvelteRender.Unify.lowerComponent σ names names rfl _ _
    (renderCall_moves σ) ns' ns h

/-- The lowering of the commands `ssr` and `hydrate` does not depend on positions. -/
theorem lower_moves (names : List String) : Moves (Lower.lowerComponent names Tiny.renderCall) :=
  moves_of fun σ ns' ns h => SvelteStatic.Pkg00Front16.R.SvelteRender.Lower.lowerComponent σ names names rfl _ _
    (renderCall_moves σ) ns' ns h

theorem lowerAll_cons (lower : List Node → LM (List RNode)) (c : CompIn) (l : List CompIn) (s : LState) :
    lowerAll lower (c :: l) s = match lower c.fragment s with
      | .error e => .error e
      | .ok a => match lowerAll lower l a.2 with
        | .error e => .error e
        | .ok b => .ok ((c.name, { props := c.props.map (fun p => (p.name, p.default.map mkJs)), body := a.1 }) :: b.1, b.2) := by
  unfold lowerAll
  rw [List.mapM_cons]
  generalize (List.mapM _ l : LM _) = q
  simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  cases lower c.fragment s with
  | error => rfl
  | ok a =>
    dsimp only
    cases q a.2 <;> rfl

/-- The lowering of the components of a program gives the same program up to positions, or the same error. -/
theorem lowerAll_same {lower : List Node → LM (List RNode)} (hl : Moves lower) {cs₁ cs₂ : List CompIn}
    (hc : L2 SameComp cs₁ cs₂) : ∀ {s₁ s₂ : LState}, SameState s₁ s₂ →
      E2 (fun r₁ r₂ => r₁.1.map (fun p => (p.1, jComp noPos p.2)) = r₂.1.map (fun p => (p.1, jComp noPos p.2)) ∧
        SameState r₁.2 r₂.2) (lowerAll lower cs₁ s₁) (lowerAll lower cs₂ s₂) := by
  induction hc with
  | nil => intro s₁ s₂ hs; exact .ok ⟨rfl, hs⟩
  | @cons c₁ c₂ l₁ l₂ h _ ih =>
    intro s₁ s₂ hs
    obtain ⟨hn, hp, σ₁, σ₂, ns, e₁, e₂⟩ := h
    have g₁ := hl σ₁ ns s₁ s₁ ⟨rfl, rfl⟩
    have g₂ := hl σ₂ ns s₂ s₁ ⟨hs.1.symm, hs.2.symm⟩
    rw [lowerAll_cons, lowerAll_cons, e₁, e₂]
    generalize lower (ns.map _) s₁ = r₁ at g₁ ⊢
    generalize lower (ns.map _) s₂ = r₂ at g₂ ⊢
    generalize lower ns s₁ = r at g₁ g₂
    cases g₁ with
    | error => cases g₂; exact .error
    | @ok a₁ a h₁ =>
      cases g₂ with
      | @ok a₂ _ h₂ =>
        have ih := ih (s₁ := a₁.2) (s₂ := a₂.2) ⟨h₁.2.1.trans h₂.2.1.symm, h₁.2.2.trans h₂.2.2.symm⟩
        dsimp only
        generalize lowerAll lower l₁ a₁.2 = q₁ at ih ⊢
        generalize lowerAll lower l₂ a₂.2 = q₂ at ih ⊢
        cases ih with
        | error => exact .error
        | ok ih =>
          refine .ok ⟨?_, ih.2⟩
          rw [List.map_cons, List.map_cons, ih.1]
          simp only [hn, hp, jComp, h₁.1, h₂.1, jL_comp, SvelteRender.Pkg00Front16.noPos_move]

/-- The program that a list of components is lowered to (sec-annex-d-render-executable). -/
def progOf (lower : List Node → LM (List RNode)) (cs : List CompIn) : Except String Prog := do
  let (comps, st) ← (lowerAll lower cs).run {}
  pure { snippets := st.snippets, comps := comps }

/-- **Two programs whose components differ only in the amount or kind of white space** are lowered to
    the same program up to positions, or give the same error (notation.tests.whitespace-insignificant). -/
theorem progOf_same {lower : List Node → LM (List RNode)} (hl : Moves lower) {cs₁ cs₂ : List CompIn}
    (hc : L2 SameComp cs₁ cs₂) :
    E2 (fun P₁ P₂ => jProg noPos P₁ = jProg noPos P₂) (progOf lower cs₁) (progOf lower cs₂) := by
  have h := lowerAll_same hl hc (s₁ := {}) (s₂ := {}) ⟨rfl, rfl⟩
  simp only [progOf, StateT.run, bind, Except.bind]
  generalize lowerAll lower cs₁ {} = r₁ at h ⊢
  generalize lowerAll lower cs₂ {} = r₂ at h ⊢
  cases h with
  | error => exact .error
  | ok h =>
    refine .ok ?_
    simp only [jProg, h.1, h.2.2]

/-! ## Evaluation reads the text of a fragment -/

/-- The operations on values read no position of an expression (sec-annex-d-core-javascript): the
    JavaScript of a fragment is given by its text and its syntactic goal. -/
def TextOnly {V : Type} (C : RCtx V) : Prop := onJs noPos C = C

/-- An oracle for ECMAScript whose evaluation of a fragment reads its text and its goal, not its place in
    the component (sec-annex-d-core-javascript). -/
structure OracleText {V H : Type} (O : JsOracle V H) : Prop where
  evaluate : ∀ {m : Type → Type} [Monad m] [MonadExceptOf V m] (h : JsHost m V H) (e : Js),
    O.evaluate h (noPos e) = O.evaluate h e
  bindPattern : ∀ {m : Type → Type} [Monad m] [MonadExceptOf V m] (h : JsHost m V H) (p : Js) (v : V),
    O.bindPattern h (noPos p) v = O.bindPattern h p v
  bindParameters : ∀ {m : Type → Type} [Monad m] [MonadExceptOf V m] (h : JsHost m V H) (p : Js) (vs : List V),
    O.bindParameters h (noPos p) vs = O.bindParameters h p vs

/-- The operations of rendering read the text of a fragment when the oracle does. -/
theorem OracleText.ctx {V H : Type} {O : JsOracle V H} (h : OracleText O) (E : Env V H) :
    TextOnly (ctxOf O E) := by
  simp only [TextOnly, onJs, ctxOf, h.evaluate, h.bindPattern, h.bindParameters]

/-- The tiny oracle of the executable reads the text of a fragment only: `OracleText` can be satisfied
    (sec-annex-d-render-tiny). -/
theorem oracle_text : OracleText Tiny.oracle := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem ctx_text : TextOnly Tiny.ctx := oracle_text.ctx _

/-! ## Rendering, mounting and updating -/

section
variable {V : Type} {C : RCtx V} (hC : TextOnly C) {P₁ P₂ : Prog} (hP : jProg noPos P₁ = jProg noPos P₂)
  {b₁ b₂ : List RNode} (hb : jL noPos b₁ = jL noPos b₂)
include hC hP hb

/-- Two fragments that are the same up to positions render the same DOM (sec-instantiatefragment). -/
theorem render_same (n : Nat) (sc : Scope V) : render P₁ C n sc b₁ = render P₂ C n sc b₂ := by
  have h₁ := render_j noPos P₁ C n sc b₁
  have h₂ := render_j noPos P₂ C n sc b₂
  rw [show onJs noPos C = C from hC] at h₁ h₂
  rw [← h₁, ← h₂, hP, hb]

/-- They mount the same instance, with the same identities of the nodes (sec-term-mount). -/
theorem mount_same (g n : Nat) (p : List Nat) (sc : Scope V) : mount P₁ C g n p sc b₁ = mount P₂ C g n p sc b₂ := by
  have h₁ := mount_j noPos P₁ C g n p sc b₁
  have h₂ := mount_j noPos P₂ C g n p sc b₂
  rw [show onJs noPos C = C from hC] at h₁ h₂
  rw [← h₁, ← h₂, hP, hb]

/-- An update of the same instance gives the same instance (sec-effects, sec-term-flush). -/
theorem update_same (g n : Nat) (p : List Nat) (sc : Scope V) (is : List (Inst V)) :
    update P₁ C g n p sc b₁ is = update P₂ C g n p sc b₂ is := by
  have h₁ := update_j noPos P₁ C g n p sc b₁ is
  have h₂ := update_j noPos P₂ C g n p sc b₂ is
  rw [show onJs noPos C = C from hC] at h₁ h₂
  rw [← h₁, ← h₂, hP, hb]

end

/-! ## The command `render` -/

/-- The steps of the command `render` (sec-annex-d-render-executable), with what they need of the program:
    the bound elements of the main component, and its `render`, `mount` and `update`. -/
def stepsOf (bound : Option (List (String × Js))) (rend : Scope TV → R TV (List (Tree TV)))
    (mnt : Nat → Scope TV → R TV (List (Inst TV)))
    (upd : Nat → Scope TV → List (Inst TV) → R TV (List (Inst TV))) (steps : List Json) : Except String Json := do
  let mut out : Array Json := #[]
  let mut cur : Option (List (Inst TV)) := none
  let mut g := 0
  let mut prevScope : Scope TV := []
  let mut title : Option String := none
  let mut prevTitles : List (NodeId × String) := []
  for stj in steps do
    let (sc, set) ← match stj with
      | .obj _ => do
        let ev ← (stj.getObjValAs? EventIn "event" : Except String EventIn)
        let sites ← match bound with
          | some s => pure s
          | none => throw "an event step with a bound element that is not static"
        let (sc, n, v) ← eventScope sites prevScope ev
        pure (sc, some (n, v))
      | _ => do
        let stp ← (fromJson? stj : Except String (List (String × String)))
        let sc ← stepScope stp
        pure (sc, none)
    prevScope := sc
    let setJson : List (String × Json) := match set with
      | some (n, v) => [("set", toJson [n, Tiny.toStr v])]
      | none => []
    let rendered := rend sc
    let res := match cur with
      | none => mnt g sc
      | some is => upd g sc is
    match res with
    | .ok is =>
      if !rawOkL (Inst.viewL is) then
        out := out.push (errJson (.model "an HTML tag with markup that the model does not parse"))
        cur := some is
      else
      let shown := match rendered with
        | .ok ts => Json.str (canon (Tree.stripL ts))
        | .error e => errJson e
      let view := Inst.viewL is
      let ts := titlesOfL false is
      title := nextTitle prevTitles ts title
      prevTitles := ts
      out := out.push (Json.mkObj ([("html", Json.str (canon (Tree.stripL view))), ("rendered", shown),
        ("elements", toJson (elemIdsL is)), ("texts", toJson (textIdsL is)),
        ("clicks", toJson (clicks is))] ++ headJson view title ++ setJson))
      cur := some is
    | .error e =>
      out := out.push (errJson e)
      cur := none
      prevTitles := []
    g := g + 1
  pure (Json.mkObj [("steps", Json.arr out)])

/-- The command `render` is the lowering of the components, and the steps (sec-annex-d-render-executable). -/
theorem runRender_eq (j : Json) : runRender j = (do
    let inp ← (fromJson? j : Except String RenderInE)
    let P ← progOf (Unify.lowerComponent (inp.components.map (·.name)) Tiny.renderCall) inp.components
    let mainDef ← match P.comp inp.main with
      | some d => pure d
      | none => throw s!"unknown main component {inp.main}"
    let fuel := inp.fuel.getD 64
    stepsOf (boundSites mainDef.body) (fun sc => render P ctx fuel sc mainDef.body)
      (fun g sc => mount P ctx g fuel [] sc mainDef.body)
      (fun g sc is => update P ctx g fuel [] sc mainDef.body is) inp.steps) := by
  simp only [runRender, progOf, bind_assoc, pure_bind]
  rfl

theorem ite_j {α β : Type} (g : List α → List β) (hg : g [] = []) {b' b : Bool} (h : b' = b) :
    (if b' then none else some []) = (if b then none else some []).map g := by
  subst h; cases b' <;> simp [hg]

mutual
theorem hasBound_j (f : Js → Js) : ∀ n : RNode, hasBound (jN f n) = hasBound n
  | .text _ | .html _ | .snippet _ _ | .constTag _ _ | .comp _ _ _ | .render _ _ _ => rfl
  | .element _ _ _ cs | .dynamic _ _ _ cs => by
    simp only [jN, hasBound, hasBoundL_j f cs, List.any_map]
    refine congrArg (fun g => List.any _ g || hasBoundL cs) (funext fun a => ?_)
    cases a <;> rfl
  | .ifb _ a b | .each _ _ _ _ a b => by simp only [jN, hasBound, hasBoundL_j f a, hasBoundL_j f b]
  | .key _ a | .boundary _ a => by simp only [jN, hasBound, hasBoundL_j f a]
  | .await _ a _ b _ c _ => by simp only [jN, hasBound, hasBoundL_j f a, hasBoundL_j f b, hasBoundL_j f c]
theorem hasBoundL_j (f : Js → Js) : ∀ l : List RNode, hasBoundL (jL f l) = hasBoundL l
  | [] => rfl
  | n :: l => by simp only [jL, hasBoundL, hasBound_j f n, hasBoundL_j f l]
end

mutual
/-- The bound elements of a fragment with other expressions (bind.runtime.update). -/
theorem boundSites_j (f : Js → Js) : ∀ l : List RNode,
    boundSites (jL f l) = (boundSites l).map (·.map fun p => (p.1, f p.2))
  | [] => rfl
  | n :: l => by
    simp only [jL, boundSites, boundSite_j f n, boundSites_j f l]
    cases boundSite n <;> cases boundSites l <;> simp
theorem boundSite_j (f : Js → Js) : ∀ n : RNode, boundSite (jN f n) = (boundSite n).map (·.map fun p => (p.1, f p.2))
  | .element ns t as cs => by
    simp only [jN, boundSite, boundSites_j f cs]
    cases boundSites cs with
    | none => rfl
    | some k =>
      simp only [Option.map_some, bind, Option.bind, pure, List.map_append, List.filterMap_map, List.map_filterMap]
      congr 2
      refine congrArg (fun g => List.filterMap g as) (funext fun a => ?_)
      cases a with
      | attr n v =>
        cases v with
        | expr e =>
          simp only [Function.comp, jAttr, jVal]
          split <;> rfl
        | _ => rfl
      | _ => rfl
  | .text _ | .html _ | .snippet _ _ | .constTag _ _ => rfl
  | .dynamic _ _ _ _ | .ifb _ _ _ | .each _ _ _ _ _ _ | .key _ _ | .await _ _ _ _ _ _ _ | .boundary _ _
  | .comp _ _ _ | .render _ _ _ => ite_j _ rfl (hasBound_j f _)
end

theorem eventScope_j (l : List (String × Js)) (sc : Scope TV) (ev : EventIn) :
    eventScope (l.map fun p => (p.1, noPos p.2)) sc ev = eventScope l sc ev := by
  unfold eventScope
  rw [List.getElem?_map]
  cases l[ev.bound]? <;> rfl

theorem stepsOf_j (bound : Option (List (String × Js))) (rend mnt upd steps) :
    stepsOf (bound.map (·.map fun p => (p.1, noPos p.2))) rend mnt upd steps = stepsOf bound rend mnt upd steps := by
  cases bound with
  | none => rfl
  | some l => simp only [stepsOf, Option.map_some, pure_bind, eventScope_j]

theorem names_same {a b : List CompIn} (hc : L2 SameComp a b) : a.map (·.name) = b.map (·.name) := by
  induction hc with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, ih, h.name]

/-- The command `render` on an input that is not JSON (sec-annex-d-render-executable): the lowering of the
    components, and the steps. -/
def renderIn (inp : RenderInE) : Except String Json := do
  let P ← progOf (Unify.lowerComponent (inp.components.map (·.name)) Tiny.renderCall) inp.components
  let mainDef ← match P.comp inp.main with
    | some d => pure d
    | none => throw s!"unknown main component {inp.main}"
  let fuel := inp.fuel.getD 64
  stepsOf (boundSites mainDef.body) (fun sc => render P ctx fuel sc mainDef.body)
    (fun g sc => mount P ctx g fuel [] sc mainDef.body)
    (fun g sc is => update P ctx g fuel [] sc mainDef.body is) inp.steps

/-- `render` reads its input and runs `renderIn` (sec-annex-d-render-executable). -/
theorem runRender_in (j : Json) : runRender j = (fromJson? j : Except String RenderInE) >>= renderIn := runRender_eq j

/-- **The command `render` does not depend on the amount or kind of white space**
    (notation.tests.whitespace-insignificant): two inputs with the same steps whose components differ only in
    the positions of their nodes give the same output, or the same error. The output has, for every
    step, the DOM, the identities of the elements and of the text nodes, the handlers that a click runs, the
    content of `document.head` and the title. -/
theorem renderIn_same {i₁ i₂ : RenderInE}
    (hm : i₁.main = i₂.main) (hs : i₁.steps = i₂.steps) (hf : i₁.fuel = i₂.fuel) (hc : L2 SameComp i₁.components i₂.components) :
    renderIn i₁ = renderIn i₂ := by
  have hn := names_same hc
  unfold renderIn
  simp only [bind, Except.bind]
  rw [hn]
  have hp := progOf_same (unify_moves (i₂.components.map (·.name))) hc
  generalize progOf _ i₁.components = r₁ at hp ⊢
  generalize progOf _ i₂.components = r₂ at hp ⊢
  cases hp with
  | error => rfl
  | @ok P₁ P₂ hp =>
    have hd : (P₁.comp i₁.main).map (jComp noPos) = (P₂.comp i₂.main).map (jComp noPos) := by
      rw [← comp_j, ← comp_j, hp, hm]
    dsimp only
    rw [hm] at hd ⊢
    cases h1 : P₁.comp i₂.main <;> cases h2 : P₂.comp i₂.main <;> rw [h1, h2] at hd <;> try cases hd
    · rfl
    · rename_i d₁ d₂
      have hb : jL noPos d₁.body = jL noPos d₂.body := congrArg CompDef.body (Option.some.inj hd)
      simp only [pure, Except.pure]
      rw [← stepsOf_j, ← stepsOf_j (boundSites d₂.body), ← boundSites_j, ← boundSites_j, hb, hs, hf]
      simp only [render_same ctx_text hp hb, mount_same ctx_text hp hb, update_same ctx_text hp hb]

/-- `renderIn_same` for the inputs of the command as JSON. -/
theorem runRender_same {j₁ j₂ : Json} {i₁ i₂ : RenderInE} (h₁ : fromJson? j₁ = .ok i₁) (h₂ : fromJson? j₂ = .ok i₂)
    (hm : i₁.main = i₂.main) (hs : i₁.steps = i₂.steps) (hf : i₁.fuel = i₂.fuel) (hc : L2 SameComp i₁.components i₂.components) :
    runRender j₁ = runRender j₂ := by
  rw [runRender_in, runRender_in, h₁, h₂]
  exact renderIn_same hm hs hf hc

end SvelteRender.Pkg00Front16
