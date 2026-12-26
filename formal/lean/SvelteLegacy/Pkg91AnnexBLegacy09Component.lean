/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-09): the mode and the `on:` directives that
  `Pkg91AnnexBLegacy09` does not have, for legacy.on.runes-mode: those of component elements
  (sec-component-events) and forwarding directives on elements and component elements.

  A chain of components, each with its own mode: component `k + 1` is rendered by the template of component
  `k`, where its element has the directives `comp (k + 1)`; the template of component `k` also has an element with the
  directives `el k`. An event is dispatched on such an element, or by a dispatcher of a component.
  `deliver` is DispatchComponentEvent (sec-dispatchcomponentevent). The handler expression of a directive in the
  template of component `k` is evaluated as the mode of component `k` says (`Chain.value`); `specValue`
  evaluates it at each call, as step 2 of OnDirectiveHandler, and has no mode.

  * `run_spec`: for every assignment of modes to the components, the calls are those of OnDirectiveHandler and
    DispatchComponentEvent without a mode; `comp_runes_same`: two assignments give the same calls.

  The this value of the listeners of a dispatcher is not in the model (SvelteLegacy/RBThis.lean).
  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy09

namespace SvelteLegacy.Pkg91AnnexBLegacy09.Component

open Lean (ToJson FromJson)

/-- An `on:` directive of a component element or an element: its event type, whether it has `once`, and its
    handler expression, absent for a forwarding directive (sec-on-directive-syntax). -/
structure CDir where
  type : String
  once : Bool
  h : Option HE
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- The event: a DOM event dispatched on the element of component `k`, or an event dispatched by a dispatcher
    of component `k`. A forwarding directive passes the same event on, with the same this value. -/
inductive Src where
  | dom (k : Nat)
  | dispatcher (k : Nat)
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- A directive: number `n` of the component element that makes component `k` (`comp k n`), or number `n` of the
    element in the template of component `k` (`el k n`). -/
inductive Site where
  | comp (k n : Nat)
  | el (k n : Nat)
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- A chain of components. `runes k` is the mode of component `k`; `isState`, `inModule` and `rereads` are as in
    `Prog`; a function of user code assigns variables; `vars0` are the values when the chain is mounted. -/
structure Chain where
  runes : Nat → Bool
  isState : Nat → Bool
  inModule : Nat → Bool
  rereads : Bool
  fns : Nat → List (Nat × Val)
  vars0 : Nat → Val
  comp : Nat → List CDir
  el : Nat → List CDir

/-- A call of the function `u` with the event as its argument, or a TypeError. -/
inductive CObs where
  | call (site : Site) (u : Nat) (type : String) (src : Src)
  | typeError (site : Site)
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- The variables, the directives with `once` that were called, and the calls. -/
structure CSt where
  vars : Nat → Val
  used : List Site
  log : List CObs

/-- How a handler expression in the template of component `k` is evaluated: its value for the current values
    of the variables. -/
abbrev Eval := Nat → HE → (Nat → Val) → Val

/-- OnDirectiveHandler step 2 without a mode: the expression is evaluated at each call. -/
def specValue : Eval := fun _ h vars => h.eval vars

/-- The value that a component in its mode calls. -/
def Chain.value (C : Chain) : Eval := fun k h vars =>
  if freshIn C.rereads (C.runes k) C.isState C.inModule h then h.eval vars else h.eval C.vars0

/-- `Call(f, t, « event »)` unless f is undefined or null (sec-ondirectivehandler step 2). -/
def callV (C : Chain) (site : Site) (type : String) (src : Src) (v : Val) (st : CSt) : CSt := match v with
  | .undef | .null => st
  | .fn u => { st with
      log := st.log ++ [.call site u type src]
      vars := (C.fns u).foldl (fun vs p y => if y = p.1 then p.2 else vs y) st.vars }
  | _ => { st with log := st.log ++ [.typeError site] }

/-- One listener, of a directive in the template of component `k`: `once` (step 9), then the handler expression
    (step 2), or for a forwarding directive DispatchComponentEvent on component `k` (step 1), `sub`. -/
def runDir (C : Chain) (E : Eval) (k : Nat) (site : Site) (type : String) (src : Src) (sub : CSt → CSt)
    (d : CDir) (st : CSt) : CSt :=
  if d.type ≠ type then st
  else if d.once && st.used.contains site then st
  else
    let st := if d.once then { st with used := site :: st.used } else st
    match d.h with
    | none => sub st
    | some h => callV C site type src (E k h st.vars) st

/-- DispatchComponentEvent on component `k` (sec-dispatchcomponentevent): its listeners are the directives of
    the element that makes it, in source order. The root has none. -/
def deliver (C : Chain) (E : Eval) (type : String) (src : Src) : Nat → CSt → CSt
  | 0, st => st
  | k + 1, st => (C.comp (k + 1)).zipIdx.foldl
      (fun st p => runDir C E k (.comp (k + 1) p.2) type src (deliver C E type src k) p.1 st) st

/-- An event is dispatched on the element of component `k`; component `k` dispatches an event; the program
    assigns a variable. -/
inductive COp where
  | fire (k : Nat) (type : String)
  | dispatch (k : Nat) (type : String)
  | assign (x : Nat) (v : Val)
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

def cstep (C : Chain) (E : Eval) (st : CSt) : COp → CSt
  | .fire k type => (C.el k).zipIdx.foldl
      (fun st p => runDir C E k (.el k p.2) type (.dom k) (deliver C E type (.dom k) k) p.1 st) st
  | .dispatch k type => deliver C E type (.dispatcher k) k st
  | .assign x v => { st with vars := fun y => if y = x then v else st.vars y }

/-- The execution of a chain whose components have their modes. -/
def Chain.run (C : Chain) (ops : List COp) : CSt := ops.foldl (cstep C C.value) ⟨C.vars0, [], []⟩

/-- The execution that the steps of OnDirectiveHandler and DispatchComponentEvent give; they have no mode. -/
def Chain.runSpec (C : Chain) (ops : List COp) : CSt := ops.foldl (cstep C specValue) ⟨C.vars0, [], []⟩

/-- No handler expression of the chain depends on a variable that is not state in one of the modes, unless the
    implementation evaluates every expression at each call (`HE.steady`; event.handler.reevaluated). -/
def Chain.Steady (C : Chain) : Prop := C.rereads = true ∨
  ∀ k, ∀ d ∈ C.comp k ++ C.el k, ∀ h, d.h = some h → h.steady C.isState C.inModule = true

theorem foldl_congr_mem {α β : Type} (f g : β → α → β) : ∀ (l : List α) (b : β),
    (∀ a ∈ l, ∀ b, f b a = g b a) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    rw [List.foldl_cons, List.foldl_cons, h a (.head _), foldl_congr_mem f g l _ fun x hx => h x (.tail _ hx)]

theorem value_spec {C : Chain} (hs : C.Steady) {k k' : Nat} {d : CDir} (hd : d ∈ C.comp k ++ C.el k) {h : HE}
    (hh : d.h = some h) (vars : Nat → Val) : C.value k' h vars = specValue k' h vars := by
  have : freshIn C.rereads (C.runes k') C.isState C.inModule h = true := by
    rcases hs with hs | hs
    · simp [freshIn, hs]
    · exact freshIn_steady (hs k d hd h hh) _ _
  simp [Chain.value, specValue, this]

theorem runDir_spec {C : Chain} (hs : C.Steady) {j k : Nat} {d : CDir} (hd : d ∈ C.comp j ++ C.el j)
    (site : Site) (type : String) (src : Src) {sub sub' : CSt → CSt} (h : ∀ st, sub st = sub' st) (st : CSt) :
    runDir C C.value k site type src sub d st = runDir C specValue k site type src sub' d st := by
  unfold runDir
  cases hh : d.h with
  | none => simp only [h]
  | some he => simp only [value_spec hs hd hh]

theorem mem_zipIdx_fst {α : Type} {l : List α} {p : α × Nat} (h : p ∈ l.zipIdx) : p.1 ∈ l :=
  List.fst_mem_of_mem_zipIdx h

theorem deliver_spec {C : Chain} (hs : C.Steady) (type : String) (src : Src) : ∀ (k : Nat) (st : CSt),
    deliver C C.value type src k st = deliver C specValue type src k st
  | 0, _ => rfl
  | k + 1, st => foldl_congr_mem _ _ _ st fun _ hp st =>
      runDir_spec hs (List.mem_append_left _ (mem_zipIdx_fst hp)) _ _ _ (deliver_spec hs type src k) st

/-- **legacy.on.runes-mode**, component elements and forwarding: whatever the mode of each component of the
    chain, every sequence of dispatches and assignments gives the calls of OnDirectiveHandler and
    DispatchComponentEvent, which have no mode: the same handlers, with the same events, in the same order, and
    `once` as in legacy mode. -/
theorem run_spec {C : Chain} (hs : C.Steady) (ops : List COp) : C.run ops = C.runSpec ops := by
  refine foldl_congr_mem _ _ ops _ fun o _ st => ?_
  cases o with
  | fire k type =>
    exact foldl_congr_mem _ _ _ st fun _ hp st =>
      runDir_spec hs (List.mem_append_right _ (mem_zipIdx_fst hp)) _ _ _ (deliver_spec hs _ _ k) st
  | dispatch k type => exact deliver_spec hs _ _ k st
  | assign x v => rfl

theorem deliver_modes (C : Chain) (E : Eval) (m : Nat → Bool) (type : String) (src : Src) :
    ∀ (k : Nat) (st : CSt), deliver { C with runes := m } E type src k st = deliver C E type src k st
  | 0, _ => rfl
  | k + 1, st => foldl_congr_mem _ _ _ st fun p _ st => by
      have : deliver { C with runes := m } E type src k = deliver C E type src k :=
        funext (deliver_modes C E m type src k)
      show runDir { C with runes := m } E k _ type src (deliver { C with runes := m } E type src k) p.1 st = _
      rw [this]; rfl

/-- **legacy.on.runes-mode**: changing the modes of any components of a chain, for example migrating one of them to
    runes, changes no call. -/
theorem comp_runes_same {C : Chain} (hs : C.Steady) (m : Nat → Bool) (ops : List COp) :
    ({ C with runes := m } : Chain).run ops = C.run ops := by
  have hs' : ({ C with runes := m } : Chain).Steady := hs
  rw [run_spec hs, run_spec hs']
  refine foldl_congr_mem _ _ ops _ fun o _ st => ?_
  cases o with
  | fire k type =>
    have : deliver { C with runes := m } specValue type (.dom k) k = deliver C specValue type (.dom k) k :=
      funext (deliver_modes C _ m _ _ k)
    simp only [cstep]
    rw [this]; rfl
  | dispatch k type => exact deliver_modes C _ m _ _ k st
  | assign x v => rfl

/-! ## Examples -/

/-- `<C on:ping={x0} on:ping|once={f1} on:dom={x0}/>` in the root; `<D on:ping/> <p on:dom on:dom={f3}/>` in the
    component C; function 1 assigns the function 2 to the variable 0. -/
def ex : Chain :=
  { runes := fun k => k == 1, isState := fun x => x == 0, inModule := fun _ => false, rereads := false
    fns := fun u => if u = 1 then [(0, .fn 2)] else [], vars0 := fun x => if x = 0 then .fn 0 else .null
    comp := fun k => match k with
      | 1 => [⟨"ping", false, some (.var 0)⟩, ⟨"ping", true, some (.fn 1)⟩, ⟨"dom", false, some (.call (.var 0))⟩]
      | 2 => [⟨"ping", false, none⟩]
      | _ => []
    el := fun k => if k = 1 then [⟨"dom", false, none⟩, ⟨"dom", false, some (.fn 3)⟩] else [] }

theorem ex_steady : ex.Steady := by
  refine .inr fun k d hd h hh => ?_
  simp only [ex, List.mem_append] at hd
  rcases hd with hd | hd
  · split at hd <;> simp at hd
    · rcases hd with rfl | rfl | rfl <;> simp at hh <;> subst hh <;> decide
    · subst hd; simp at hh
  · split at hd
    · simp at hd; rcases hd with rfl | rfl <;> simp at hh; subst hh; decide
    · simp at hd

example : (ex.run [.dispatch 2 "ping", .dispatch 2 "ping", .fire 1 "dom"]).log =
    [.call (.comp 1 0) 0 "ping" (.dispatcher 2), .call (.comp 1 1) 1 "ping" (.dispatcher 2),
      .call (.comp 1 0) 2 "ping" (.dispatcher 2), .call (.comp 1 2) 2 "dom" (.dom 1),
      .call (.el 1 1) 3 "dom" (.dom 1)] := by decide +kernel

/-- The hypothesis is needed: without state, the root in runes mode may keep the first function (Annex E). -/
example : (({ ex with isState := fun _ => false, runes := fun _ => true } : Chain).run
      [.dispatch 2 "ping", .dispatch 2 "ping"]).log ≠ (ex.run [.dispatch 2 "ping", .dispatch 2 "ping"]).log := by
  decide +kernel

end SvelteLegacy.Pkg91AnnexBLegacy09.Component
