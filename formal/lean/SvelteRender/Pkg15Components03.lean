/-
  Annex D.6 (SvelteRender), package 15-components-03: the component of a component element
  (sec-component-reference, sec-isdynamiccomponentelement, sec-instantiatecomponentelement).

  * `evalName`: the component name expression, evaluated in the scope of the element through a host
    (`JsHost`) that sees the bindings of that scope (`SvelteStatic.Env`, resolved as the static
    semantics does), the global object, and the property signals of state proxies.
    component.name.capitalized: `capitalized`; component.name.dotted: `dotted`;
    component.name.unresolved: `unresolved_global`, `unresolved_throws`.
  * `Machine`: the component elements of a component on the reactivity machine of Annex D.1. A
    static element (`SvelteStatic.Pkg15Components03.isDynamic` is false) evaluates its expression
    when it is instantiated; a dynamic one has a block effect, whose runs evaluate it again and
    perform UpdateBranchSlot. component.name.evaluation: `static_component`, `dynamic_follows`;
    component.dynamic.static: `static_never_switches`, `let_never_switches`;
    component.dynamic.legacy: `legacy_never_switches`; component.dynamic.reactive:
    `dynamic_follows`, `dynamic_reevaluates`, `dynamic_binding`.
-/
import SvelteRender.Oracle
import SvelteRender.Pkg15Components03Reads
import SvelteStatic.Pkg15Components03

namespace SvelteRender.Pkg15Components03

open SvelteCore
open SvelteReactivity (Sig Src St Dep Graph Event trueVal)
open SvelteStatic (Binding CheckOptions JsStatic Mode determineMode bindingRune)
open SvelteStatic.Pkg15Components03 (rootName pathOf joinName isDotted name_plain name_parts isDynamic
  dynamic_legacy let_static)

/-! ## Evaluation with reads -/

/-- What holds a value: a signal (a state, derived or prop binding, a property of a state proxy), or
    a variable that is no signal (sec-isdynamiccomponentelement: an ordinary binding). -/
inductive Cell where
  | signal (s : Sig)
  | plain (i : Nat)
deriving DecidableEq, Repr

/-- The value in a cell, for the values `o` of the signals and `u` of the plain variables
    (sec-get). -/
def Cell.value {V : Type} (o : Sig → V) (u : Nat → V) : Cell → V
  | .signal s => o s
  | .plain i => u i

/-- The monad in which the oracle evaluates the expression: it threads the oracle's heap, reads
    cells (`RP`) and can complete abruptly (`Err`) (sec-algorithm-completions). -/
def PM (V H α : Type) : Type := H → RP V (Except (Err V) (α × H))

namespace PM
variable {V H α β : Type}

/-- Sequencing: an abrupt completion ends the evaluation (the `?` of
    sec-algorithm-completions). -/
def bind (m : PM V H α) (f : α → PM V H β) : PM V H β := fun h =>
  RP.bind (m h) fun
    | .ok (a, h') => f a h'
    | .error e => .pure (.error e)

/-- Sequencing of evaluations (sec-algorithm-completions). -/
instance : Monad (PM V H) where
  pure a := fun h => .pure (.ok (a, h))
  bind := bind

/-- A thrown JavaScript value is an abrupt completion (sec-algorithm-completions). -/
instance : MonadExceptOf V (PM V H) where
  throw v := fun _ => .pure (.error (.js v))
  tryCatch m f := fun h => RP.bind (m h) fun
    | .error (.js v) => f v h
    | r => .pure r

/-- An evaluation that the model does not represent (sec-annex-d-render-javascript). -/
def bad (msg : String) : PM V H α := fun _ => .pure (.error (.model msg))

/-- The completion of an evaluation, for the values `o` of the signals and `u` of the plain
    variables (sec-algorithm-completions). -/
def out (m : PM V H α) (h : H) (o : Sig → V) (u : Nat → V) : Except (Err V) (α × H) := (m h).run o u

theorem out_bind (m : PM V H α) (f : α → PM V H β) (h : H) (o : Sig → V) (u : Nat → V) :
    out (m >>= f) h o u = match out m h o u with
      | .ok (a, h') => out (f a) h' o u
      | .error e => .error e := by
  show (RP.bind (m h) _).run o u = _
  rw [RP.run_bind]
  unfold out
  cases (m h).run o u with
  | ok p => rfl
  | error e => rfl

theorem out_pure (a : α) (h : H) (o : Sig → V) (u : Nat → V) :
    out (pure a : PM V H α) h o u = .ok (a, h) := rfl

end PM

/-- Read a cell: Get for a signal (sec-get), an ordinary variable read otherwise. -/
def Cell.get {V H : Type} : Cell → PM V H V
  | .signal s => fun h => .read s (fun v => .pure (.ok (v, h)))
  | .plain i => fun h => .plain i (fun v => .pure (.ok (v, h)))

theorem Cell.out_get {V H : Type} (c : Cell) (h : H) (o : Sig → V) (u : Nat → V) :
    PM.out (c.get : PM V H V) h o u = .ok (c.value o u, h) := by cases c <;> rfl

/-- What the evaluation sees besides the scope: the oracle's heap, the properties of the state
    proxies (host objects; a property without a cell is `undefined`), the global object
    (component.name.unresolved), and the ReferenceError that reading a missing global throws
    (ECMA-262 GetValue). -/
structure World (V H : Type) where
  heap : H
  undef : V
  prop : Nat → String → Option Cell
  global : String → Option Cell
  refError : String → V

variable {V H : Type}

/-- The host for a scope, a list of names with their cells, innermost first (sec-resolvebinding).
    A component name expression assigns and calls nothing. -/
def host (W : World V H) (sc : List (String × Cell)) : JsHost (PM V H) V H where
  resolve n := sc.findIdx? (fun b => b.1 == n)
  read l := match sc[l]? with
    | some (_, c) => c.get
    | none => PM.bad "unknown location"
  write _ _ := PM.bad "assignment"
  readGlobal n := match W.global n with
    | some c => c.get
    | none => throwThe V (W.refError n)
  writeGlobal _ _ := PM.bad "assignment"
  hostGet n k := match W.prop n k with
    | some c => c.get
    | none => pure W.undef
  hostSet _ _ _ := PM.bad "assignment"
  hostCall _ _ _ := PM.bad "call"
  getHeap := fun h => .pure (.ok (h, h))
  setHeap h := fun _ => .pure (.ok ((), h))

/-- The names of a scope of the static semantics, innermost first, with the cells of their
    bindings (sec-resolvebinding). -/
def scopeOf (cell : Binding → Cell) (env : SvelteStatic.Env) : List (String × Cell) :=
  env.flatMap (fun f => f.bindings.map (fun b => (b.name, cell b)))

/-! ## The component name expression (sec-component-reference) -/

section
variable (O : JsOracle V H) (W : World V H)

/-- ResolveBinding and GetValue for the root identifier: its binding, or a global
    (component.name.capitalized, component.name.unresolved). -/
def evalRoot (h : JsHost (PM V H) V H) (n : String) : PM V H V :=
  match h.resolve n with
  | some l => h.read l
  | none => h.readGlobal n

/-- The property accesses of a dotted name on the value `v`, from left to right
    (component.name.dotted). -/
def getPath (h : JsHost (PM V H) V H) : V → List String → PM V H V
  | v, [] => pure v
  | v, p :: ps => do
    let w ← O.get h v p
    getPath h w ps

/-- Evaluate the component name expression of a component element with this name
    (sec-componentnameexpression, component.name.evaluation). -/
def evalName (h : JsHost (PM V H) V H) (name : String) : PM V H V := do
  let v ← evalRoot h (rootName name)
  getPath O h v (pathOf name)

/-- A component element with what the model knows of its bindings: its name, the scope at the
    element (`SvelteStatic.ElementScope`), and the cell of each binding
    (sec-component-reference). -/
structure Elem where
  name : String
  env : SvelteStatic.Env
  cell : Binding → Cell

/-- The host of the element (the scope at the element, component.name.evaluation). -/
def Elem.host (el : Elem) : JsHost (PM V H) V H :=
  Pkg15Components03.host W (scopeOf el.cell el.env)

/-- The value of the component name expression of the element, without the heap
    (sec-component-reference). -/
def Elem.expr (el : Elem) : RP V (Except (Err V) V) :=
  RP.bind (evalName O (el.host W) el.name W.heap) (fun r => .pure (r.map Prod.fst))

/-- The completion of the expression for the values `o` of the signals and `u` of the plain
    variables (sec-component-reference). -/
def Elem.value (el : Elem) (o : Sig → V) (u : Nat → V) : Except (Err V) V := (el.expr O W).run o u

theorem value_eq (el : Elem) (o : Sig → V) (u : Nat → V) :
    el.value O W o u = ((evalName O (el.host W) el.name).out W.heap o u).map Prod.fst := by
  unfold Elem.value Elem.expr
  rw [RP.run_bind]; rfl

/-- The runtime scope finds the binding that the static semantics resolves (scope.resolution). -/
theorem scopeOf_find (cell : Binding → Cell) (n : String) : ∀ env : SvelteStatic.Env,
    match SvelteStatic.resolve env n with
    | some b => ∃ l, (scopeOf cell env).findIdx? (fun b => b.1 == n) = some l ∧
        (scopeOf cell env)[l]? = some (n, cell b)
    | none => (scopeOf cell env).findIdx? (fun b => b.1 == n) = none
  | [] => rfl
  | fr :: env => by
    have ih := scopeOf_find cell n env
    have hf : ∀ l : List Binding, match l.find? (fun b => b.name == n) with
        | some b => ∃ i, (l.map (fun b => (b.name, cell b))).findIdx? (fun b => b.1 == n) = some i ∧
            (l.map (fun b => (b.name, cell b)))[i]? = some (n, cell b)
        | none => (l.map (fun b => (b.name, cell b))).findIdx? (fun b => b.1 == n) = none := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih =>
        rw [List.find?_cons, List.map_cons, List.findIdx?_cons]
        by_cases hb : (b.name == n) = true
        · simp only [hb, ite_true]
          exact ⟨0, rfl, by simp [beq_iff_eq.mp hb]⟩
        · simp only [Bool.not_eq_true] at hb
          simp only [hb, Bool.false_eq_true, ite_false]
          cases h : l.find? (fun b => b.name == n) with
          | none => rw [h] at ih; simp only at ih ⊢; rw [ih]; rfl
          | some b' =>
            rw [h] at ih
            obtain ⟨i, h1, h2⟩ := ih
            exact ⟨i + 1, by rw [h1]; rfl, by simpa using h2⟩
    have hf := hf fr.bindings
    have hs : scopeOf cell (fr :: env) =
        fr.bindings.map (fun b => (b.name, cell b)) ++ scopeOf cell env := rfl
    unfold SvelteStatic.resolve SvelteStatic.Frame.lookup
    rw [hs, List.findIdx?_append]
    cases h : fr.bindings.find? (fun b => b.name == n) with
    | some b =>
      rw [h] at hf
      obtain ⟨i, h1, h2⟩ := hf
      dsimp only
      refine ⟨i, by rw [h1]; rfl, ?_⟩
      rw [List.getElem?_append_left (by
        rcases Nat.lt_or_ge i (fr.bindings.map (fun b => (b.name, cell b))).length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at h2; cases h2)]
      exact h2
    | none =>
      rw [h] at hf
      simp only at hf ⊢
      rw [hf]
      cases hr : SvelteStatic.resolve env n with
      | none => rw [hr] at ih; simp only at ih ⊢; rw [ih]; rfl
      | some b =>
        rw [hr] at ih
        obtain ⟨i, h1, h2⟩ := ih
        dsimp only
        refine ⟨i + fr.bindings.length, by rw [h1]; simp, ?_⟩
        rw [List.getElem?_append_right (by simp)]
        simpa using h2

theorem root_bound {el : Elem} {n : String} {b : Binding}
    (hb : SvelteStatic.resolve el.env n = some b) (h : H) (o : Sig → V) (u : Nat → V) :
    (evalRoot (el.host W) n).out h o u = .ok ((el.cell b).value o u, h) := by
  have hf := scopeOf_find el.cell n el.env
  rw [hb] at hf
  obtain ⟨l, h1, h2⟩ := hf
  have hr : evalRoot (el.host W) n = ((el.cell b).get : PM V H V) := by
    unfold evalRoot
    show (match (scopeOf el.cell el.env).findIdx? _ with | some l => _ | none => _) = _
    rw [h1]
    show (match (scopeOf el.cell el.env)[l]? with | some (_, c) => _ | none => _) = _
    rw [h2]
  rw [hr]; exact Cell.out_get _ _ _ _

theorem root_free {el : Elem} {n : String} (hb : SvelteStatic.resolve el.env n = none) :
    evalRoot (el.host W) n = match W.global n with
      | some c => (c.get : PM V H V)
      | none => throwThe V (W.refError n) := by
  have hf := scopeOf_find el.cell n el.env
  rw [hb] at hf
  unfold evalRoot
  show (match (scopeOf el.cell el.env).findIdx? _ with | some l => _ | none => _) = _
  rw [hf]
  rfl

/-- The value that the root identifier has at the element: that of the binding it resolves to, or
    that of the global variable of its name (sec-component-reference). -/
inductive RootValue (el : Elem) (o : Sig → V) (u : Nat → V) : V → Prop where
  | binding {b : Binding} : SvelteStatic.resolve el.env (rootName el.name) = some b →
      RootValue el o u ((el.cell b).value o u)
  | global {c : Cell} : SvelteStatic.resolve el.env (rootName el.name) = none →
      W.global (rootName el.name) = some c → RootValue el o u (c.value o u)

/-- `n` property reads, one after the other: `Reads ps v r` holds when reading the properties `ps`
    from `v`, each from the value of the one before, gives `r` (component.name.dotted). -/
inductive Reads (h : JsHost (PM V H) V H) (o : Sig → V) (u : Nat → V) :
    H → List String → V → V → Prop where
  | nil {hp : H} {v : V} : Reads h o u hp [] v v
  | cons {hp hp' : H} {p : String} {ps : List String} {v w r : V} :
      (O.get h v p).out hp o u = .ok (w, hp') → Reads h o u hp' ps w r →
      Reads h o u hp (p :: ps) v r

theorem getPath_iff (h : JsHost (PM V H) V H) (o : Sig → V) (u : Nat → V) (r : V) :
    ∀ (ps : List String) (hp : H) (v : V),
      ((getPath O h v ps).out hp o u).map Prod.fst = .ok r ↔ Reads O h o u hp ps v r
  | [], hp, v => by
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | p :: ps, hp, v => by
    unfold getPath
    rw [PM.out_bind]
    cases hg : (O.get h v p).out hp o u with
    | error e =>
      constructor
      · intro h; cases h
      · intro h; cases h with | cons h1 h2 => rw [hg] at h1; cases h1
    | ok q =>
      obtain ⟨w, hp'⟩ := q
      dsimp only
      rw [getPath_iff h o u r ps hp' w]
      constructor
      · intro h; exact .cons hg h
      · intro h; cases h with | cons h1 h2 => rw [hg] at h1; cases h1; exact h2

/-- **component.name.capitalized**: a component element whose name contains no `.` refers to the
    binding `b` of that name in its scope: for every such name (any first letter, `$` and other
    code points anywhere) and every kind of binding, the component is the value of `b`.
    (`SvelteStatic.Pkg15Components03.component_innermost` says which binding `b` is.) -/
theorem capitalized (el : Elem) (hd : '.' ∉ el.name.toList) {b : Binding}
    (hb : SvelteStatic.resolve el.env el.name = some b) (o : Sig → V) (u : Nat → V) :
    el.value O W o u = .ok ((el.cell b).value o u) := by
  obtain ⟨h1, h2⟩ := name_plain (name := el.name) (by simpa [isDotted] using hd)
  rw [value_eq]
  unfold evalName
  rw [h1, h2, PM.out_bind, root_bound W hb]
  rfl

/-- **component.name.dotted**: the component of `<r.p₁.….pₙ>` is `v` exactly when `v` is the result
    of reading `p₁`, …, `pₙ` in turn from the value of `r` at the element. It holds for every number
    of property names, and for every root `r` (lowercase, a binding or a global). -/
theorem dotted (el : Elem) (r : String) (ps : List String) (hn : el.name = joinName r ps)
    (hr : '.' ∉ r.toList) (hp : ∀ p ∈ ps, '.' ∉ p.toList) (o : Sig → V) (u : Nat → V) (v : V) :
    el.value O W o u = .ok v ↔ ∃ v0, RootValue W el o u v0 ∧
      Reads O (el.host W) o u W.heap ps v0 v := by
  obtain ⟨h1, h2⟩ := name_parts r ps hr hp
  rw [← hn] at h1 h2
  rw [value_eq]
  unfold evalName
  rw [h2, PM.out_bind]
  cases hb : SvelteStatic.resolve el.env (rootName el.name) with
  | some b =>
    rw [root_bound W hb]
    dsimp only
    rw [getPath_iff]
    constructor
    · intro h; exact ⟨_, .binding hb, h⟩
    · rintro ⟨v0, h, h'⟩
      cases h with
      | binding hb' => rw [hb] at hb'; cases hb'; exact h'
      | global hb' _ => rw [hb] at hb'; cases hb'
  | none =>
    rw [root_free W hb]
    cases hg : W.global (rootName el.name) with
    | some c =>
      dsimp only
      rw [Cell.out_get]
      dsimp only
      rw [getPath_iff]
      constructor
      · intro h; exact ⟨_, .global hb hg, h⟩
      · rintro ⟨v0, h, h'⟩
        cases h with
        | binding hb' => rw [hb] at hb'; cases hb'
        | global _ hg' => rw [hg] at hg'; cases hg'; exact h'
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨v0, h, h'⟩
        cases h with
        | binding hb' => rw [hb] at hb'; cases hb'
        | global _ hg' => rw [hg] at hg'; cases hg'

/-- **component.name.unresolved, a global**: when the root resolves to no binding and the global
    object has a property of that name, an undotted name denotes its value (for a dotted name, see
    `dotted` with `RootValue.global`). -/
theorem unresolved_global (el : Elem) (hd : '.' ∉ el.name.toList)
    (hb : SvelteStatic.resolve el.env el.name = none) {c : Cell} (hg : W.global el.name = some c)
    (o : Sig → V) (u : Nat → V) : el.value O W o u = .ok (c.value o u) := by
  obtain ⟨h1, h2⟩ := name_plain (name := el.name) (by simpa [isDotted] using hd)
  rw [value_eq]
  unfold evalName
  rw [h1, h2, PM.out_bind, root_free W hb, hg]
  dsimp only
  rw [Cell.out_get]
  rfl

/-- **component.name.unresolved, no such global**: evaluating the expression throws a
    ReferenceError for the root identifier, for an undotted and for a dotted name. -/
theorem unresolved_throws (el : Elem)
    (hb : SvelteStatic.resolve el.env (rootName el.name) = none)
    (hg : W.global (rootName el.name) = none) (o : Sig → V) (u : Nat → V) :
    el.value O W o u = .error (.js (W.refError (rootName el.name))) := by
  rw [value_eq]
  unfold evalName
  rw [PM.out_bind, root_free W hb, hg]
  rfl

end

end SvelteRender.Pkg15Components03
