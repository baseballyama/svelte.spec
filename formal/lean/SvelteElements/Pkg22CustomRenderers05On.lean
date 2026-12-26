/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-05": `on` of `svelte/events` anywhere in a program
  (renderer.event.on, sec-custom-renderer-on).

  In `Pkg22CustomRenderers05.lean` only actions and attachments call `on`. The requirement is about every call
  that is made while a custom renderer is current: also in the script of a component, in `onMount` and in effects.
  Here `Code` is code that calls `on`, calls the functions that it returned, renders something of another
  renderer (`under`: a mount, a component, a crossing) and creates effects. `OSt` has the current renderer as
  runtime state, which `under` and the runs of effects set and restore (sec-custom-renderers-terms); `onsAt` says
  where in the code a call stands, without running it.
-/
import SvelteElements.Pkg22CustomRenderers05Kept

namespace SvelteElements.Pkg22CustomRenderers05

open SvelteCore SvelteRender
open SvelteElements (Rd)

set_option autoImplicit false

/-- Code that is about `on`: `on(element, type, handler, options)`; a call of the function that the `i`-th call
    of `on` in the whole program returned; content of the renderer `r` that is rendered here; the creation of an
    effect. Each is followed by the rest of the code. -/
inductive Code (V : Type) where
  | done
  | on (x : Nat) (type : String) (h opts : V) (k : Code V)
  | off (i : Nat) (k : Code V)
  | under (r : Rd) (b k : Code V)
  | effect (b k : Code V)

/-- A call of `on` that was made: the renderer that was current, and the arguments. -/
structure OnCall (V : Type) where
  r : Rd
  x : Nat
  type : String
  h : V
  opts : V

/-- The state of a program: the current renderer, the calls of `on` so far, the effects so far, each with the
    renderer that was current when it was created, and the listener calls so far, each with its renderer. -/
structure OSt (V : Type) where
  cur : Rd
  ons : List (OnCall V)
  effs : List (Rd × Code V)
  tr : List (Rd × LOp V)

variable {V : Type}

/-- The call that adds the listener of the `i`-th `on`. -/
def OnCall.add (o : OnCall V) (i : Nat) : Rd × LOp V := (o.r, .add o.x o.type (.given o.opts) (.user 0 i))
/-- The call that removes it. -/
def OnCall.rem (o : OnCall V) (i : Nat) : Rd × LOp V := (o.r, .rem o.x o.type (.given o.opts) (.user 0 i))

/-- A call of `on` (sec-custom-renderer-on): `addEventListener` of the current renderer. -/
def OSt.on (s : OSt V) (x : Nat) (type : String) (h opts : V) : OSt V :=
  { s with ons := s.ons ++ [⟨s.cur, x, type, h, opts⟩], tr := s.tr ++ [OnCall.add ⟨s.cur, x, type, h, opts⟩ s.ons.length] }

/-- A call of the function that the `i`-th `on` returned: `removeEventListener` of the renderer of this `on`. -/
def OSt.off (s : OSt V) (i : Nat) : OSt V := match s.ons[i]? with
  | some o => { s with tr := s.tr ++ [o.rem i] }
  | none => s

/-- **The execution of code**. -/
def Code.exec : Code V → OSt V → OSt V
  | .done, s => s
  | .on x t h o k, s => k.exec (s.on x t h o)
  | .off i k, s => k.exec (s.off i)
  | .under r b k, s => k.exec { b.exec { s with cur := r } with cur := s.cur }
  | .effect b k, s => k.exec { s with effs := s.effs ++ [(s.cur, b)] }

/-- What the runtime does: code that the host runs, or a run of the `i`-th effect, whose renderer is current
    meanwhile. -/
inductive Turn (V : Type) where
  | code (b : Code V)
  | effect (i : Nat)

/-- One turn. -/
def OSt.turn (s : OSt V) : Turn V → OSt V
  | .code b => b.exec s
  | .effect i => match s.effs[i]? with
    | some (r, b) => { b.exec { s with cur := r } with cur := s.cur }
    | none => s

/-- **A program**: any sequence of turns; at the start no custom renderer is current. -/
def runO (ts : List (Turn V)) : OSt V := ts.foldl OSt.turn ⟨.dom, [], [], []⟩

/-! ## Where a call stands -/

/-- The calls of `on` in code that is written in content of the renderer `r`: in content of another renderer they
    are calls for that one. Those in effects are not among them: they are made when the effect runs. -/
def Code.onsAt : Rd → Code V → List (OnCall V)
  | _, .done => []
  | r, .on x t h o k => ⟨r, x, t, h, o⟩ :: k.onsAt r
  | r, .off _ k => k.onsAt r
  | r, .under r' b k => b.onsAt r' ++ k.onsAt r
  | r, .effect _ k => k.onsAt r

/-- The effects in code that is written in content of `r`, each with the renderer of its content. -/
def Code.effsAt : Rd → Code V → List (Rd × Code V)
  | _, .done => []
  | r, .on _ _ _ _ k => k.effsAt r
  | r, .off _ k => k.effsAt r
  | r, .under r' b k => b.effsAt r' ++ k.effsAt r
  | r, .effect b k => (r, b) :: k.effsAt r

theorem off_same (s : OSt V) (i : Nat) : (s.off i).cur = s.cur ∧ (s.off i).ons = s.ons ∧ (s.off i).effs = s.effs := by
  unfold OSt.off; split <;> exact ⟨rfl, rfl, rfl⟩

/-- Code restores the current renderer, makes the calls of `on` that are written in it, for the renderer of the
    content that they are written in, and creates its effects with their renderers. -/
theorem exec_at : ∀ (b : Code V) (s : OSt V),
    (b.exec s).cur = s.cur ∧ (b.exec s).ons = s.ons ++ b.onsAt s.cur ∧ (b.exec s).effs = s.effs ++ b.effsAt s.cur
  | .done, s => by simp [Code.exec, Code.onsAt, Code.effsAt]
  | .on x t h o k, s => by
    obtain ⟨h1, h2, h3⟩ := exec_at k (s.on x t h o)
    exact ⟨h1, by rw [Code.exec, h2]; simp [OSt.on, Code.onsAt], by rw [Code.exec, h3]; simp [OSt.on, Code.effsAt]⟩
  | .off i k, s => by
    obtain ⟨h1, h2, h3⟩ := exec_at k (s.off i)
    obtain ⟨g1, g2, g3⟩ := off_same s i
    rw [g1] at h1 h2 h3
    rw [g2] at h2
    rw [g3] at h3
    exact ⟨h1, h2, h3⟩
  | .under r b k, s => by
    obtain ⟨h1, h2, h3⟩ := exec_at k { b.exec { s with cur := r } with cur := s.cur }
    obtain ⟨_, g2, g3⟩ := exec_at b { s with cur := r }
    refine ⟨h1, ?_, ?_⟩
    · rw [Code.exec, h2]; dsimp only; rw [g2]; simp [Code.onsAt]
    · rw [Code.exec, h3]; dsimp only; rw [g3]; simp [Code.effsAt]
  | .effect b k, s => by
    obtain ⟨h1, h2, h3⟩ := exec_at k { s with effs := s.effs ++ [(s.cur, b)] }
    exact ⟨h1, h2, by rw [Code.exec, h3]; simp [Code.effsAt]⟩

/-- A turn, in the same terms: the host has no current renderer, and an effect has the one that it was created
    with. -/
theorem turn_at (ts : List (Turn V)) (t : Turn V) :
    (runO (ts ++ [t])).cur = .dom ∧
      (∀ b, t = .code b → (runO (ts ++ [t])).ons = (runO ts).ons ++ b.onsAt .dom ∧
        (runO (ts ++ [t])).effs = (runO ts).effs ++ b.effsAt .dom) ∧
      (∀ i r b, t = .effect i → (runO ts).effs[i]? = some (r, b) →
        (runO (ts ++ [t])).ons = (runO ts).ons ++ b.onsAt r ∧ (runO (ts ++ [t])).effs = (runO ts).effs ++ b.effsAt r) := by
  have hs : runO (ts ++ [t]) = (runO ts).turn t := by simp [runO, List.foldl_append]
  have hcur : ∀ (ts : List (Turn V)) (s : OSt V), (ts.foldl OSt.turn s).cur = s.cur := by
    intro ts
    induction ts with
    | nil => intro s; rfl
    | cons t ts ih =>
      intro s
      rw [List.foldl_cons, ih]
      cases t with
      | code b => exact (exec_at b s).1
      | effect i => simp only [OSt.turn]; split <;> rfl
  have h0 : (runO ts).cur = .dom := hcur ts _
  refine ⟨hcur _ _, fun b hb => ?_, fun i r b hi hb => ?_⟩
  · subst hb
    obtain ⟨_, h2, h3⟩ := exec_at b (runO ts)
    rw [h0] at h2 h3
    rw [hs]; exact ⟨h2, h3⟩
  · subst hi
    rw [hs]
    simp only [OSt.turn, hb]
    exact ⟨(exec_at b _).2.1, (exec_at b _).2.2⟩

/-! ## The listener calls -/

/-- Whether a call adds a listener. -/
def isAdd (a : Rd × LOp V) : Bool := match a.2 with
  | .add _ _ _ _ => true
  | .rem _ _ _ _ => false

/-- The listener calls of a state: one addition for each call of `on`, in order, and each removal is that of a call
    of `on` whose addition comes before it. -/
structure OnOKs (s : OSt V) : Prop where
  adds : s.tr.filter isAdd = s.ons.zipIdx.map fun o => o.1.add o.2
  rems : ∀ a b q, s.tr = a ++ q :: b → isAdd q = false → ∃ (i : Nat) (o : OnCall V), s.ons[i]? = some o ∧ q = o.rem i ∧ o.add i ∈ a

theorem OnOKs.mem {s : OSt V} (h : OnOKs s) {i : Nat} {o : OnCall V} (ho : s.ons[i]? = some o) : o.add i ∈ s.tr := by
  have : o.add i ∈ s.tr.filter isAdd := by
    rw [h.adds]
    exact List.mem_map.mpr ⟨(o, i), List.mem_zipIdx_iff_getElem?.mpr ho, rfl⟩
  exact (List.mem_filter.mp this).1

/-- One more call at the end. -/
theorem split_snoc {α : Type} {l a b : List α} {x q : α} (h : l ++ [x] = a ++ q :: b) :
    (b = [] ∧ q = x ∧ a = l) ∨ ∃ b', b = b' ++ [x] ∧ l = a ++ q :: b' := by
  rcases List.eq_nil_or_concat b with rfl | ⟨b', y, rfl⟩
  · obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    cases h2; exact .inl ⟨rfl, rfl, h1.symm⟩
  · have h : l ++ [x] = (a ++ q :: b') ++ [y] := by simpa using h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    cases h2
    exact .inr ⟨b', by simp, h1⟩

theorem OnOKs.on {s : OSt V} (h : OnOKs s) (x : Nat) (t : String) (f o : V) : OnOKs (s.on x t f o) := by
  constructor
  · simp only [OSt.on, List.filter_append, h.adds]
    simp [isAdd, OnCall.add, List.zipIdx_append]
  · intro a b q he hq
    have lift : ∀ {i : Nat} {o' : OnCall V}, s.ons[i]? = some o' → (s.on x t f o).ons[i]? = some o' := by
      intro i o' hi
      obtain ⟨hl, _⟩ := List.getElem?_eq_some_iff.mp hi
      simp only [OSt.on]
      rw [List.getElem?_append_left hl]; exact hi
    rcases split_snoc (show s.tr ++ [_] = a ++ q :: b from he) with ⟨_, rfl, _⟩ | ⟨b', _, h2⟩
    · cases hq
    · obtain ⟨i, o', h3, h4, h5⟩ := h.rems a b' q h2 hq
      exact ⟨i, o', lift h3, h4, h5⟩

theorem OnOKs.off {s : OSt V} (h : OnOKs s) (i : Nat) : OnOKs (s.off i) := by
  unfold OSt.off
  split
  · rename_i o ho
    constructor
    · simp only [List.filter_append, h.adds]; simp [isAdd, OnCall.rem]
    · intro a b q he hq
      rcases split_snoc (show s.tr ++ [_] = a ++ q :: b from he) with ⟨_, rfl, rfl⟩ | ⟨b', _, h2⟩
      · exact ⟨i, o, ho, rfl, h.mem ho⟩
      · exact h.rems a b' q h2 hq
  · exact h

theorem OnOKs.exec : ∀ (b : Code V) {s : OSt V}, OnOKs s → OnOKs (b.exec s)
  | .done, _, h => h
  | .on x t f o k, _, h => OnOKs.exec k (h.on x t f o)
  | .off i k, _, h => OnOKs.exec k (h.off i)
  | .under r b k, s, h => by
    have h1 := OnOKs.exec b (s := { s with cur := r }) ⟨h.adds, h.rems⟩
    exact OnOKs.exec k ⟨h1.adds, h1.rems⟩
  | .effect b k, s, h => OnOKs.exec k (s := { s with effs := s.effs ++ [(s.cur, b)] }) ⟨h.adds, h.rems⟩

/-- **`on` while a custom renderer is current** (renderer.event.on): in every program, at any time, the
    `addEventListener` calls so far are exactly one for each call of `on`, in order, on the renderer that was current
    when `on` was called (`exec_at`, `turn_at`: that of the content in which the call is written, also in effects), with
    the element, the type and the options that `on` was called with and a listener function of its own; and every
    `removeEventListener` call has the renderer, the element, the type, the options and the function of an
    `addEventListener` call before it. -/
theorem on_anywhere (ts : List (Turn V)) : OnOKs (runO ts) := by
  have h : ∀ (ts : List (Turn V)) (s : OSt V), OnOKs s → OnOKs (ts.foldl OSt.turn s) := by
    intro ts
    induction ts with
    | nil => intro s hs; exact hs
    | cons t ts ih =>
      intro s hs
      refine ih _ ?_
      cases t with
      | code b => exact OnOKs.exec b hs
      | effect i =>
        simp only [OSt.turn]
        split
        · rename_i r b _
          have h1 := OnOKs.exec b (s := { s with cur := r }) ⟨hs.adds, hs.rems⟩
          exact ⟨h1.adds, h1.rems⟩
        · exact hs
  refine h ts _ ⟨rfl, fun a b q he => ?_⟩
  cases a <;> cases he

/-- **The function that `on` returned** (renderer.event.on), called in any state that a program reaches (`OnOKs`:
    `on_anywhere`, and `OnOKs.exec` in the middle of code), whatever renderer `r` is current then: exactly one
    `removeEventListener` on the renderer on which `on` added the listener, with the arguments of that call, which
    was made before. -/
theorem off_anywhere {s : OSt V} (h : OnOKs s) {i : Nat} {o : OnCall V} (ho : s.ons[i]? = some o) (r : Rd) :
    ({ s with cur := r }.off i).tr = s.tr ++ [o.rem i] ∧ o.add i ∈ s.tr := by
  refine ⟨?_, h.mem ho⟩
  simp [OSt.off, ho]

/-! ## Calls of the listeners -/

/-- The renderer calls the listener of the `i`-th `on`. -/
def callO (C : RCtx V) (F : Fns V) (n : Nat) (s : OSt V) (i : Nat) (this : V) (args : List V) (w : World V) :
    Option (World V × Except (Err V) V) := match s.ons[i]? with
  | some o => callH C F n (.val o.h) this args w
  | none => some (w, .ok C.undefined)

/-- **The listener of `on` calls the handler** that `on` was called with, with the same this value and the same
    arguments (renderer.event.on), without a reactive context (renderer.event.arguments). -/
theorem on_anywhere_called (C : RCtx V) (F : Fns V) {s : OSt V} {i : Nat} {o : OnCall V} (ho : s.ons[i]? = some o)
    (hn : C.nullish o.h = false) {n : Nat} {this : V} {args : List V} {w w' : World V} {res : Except (Err V) V}
    (hc : callO C F (n + 1) s i this args w = some (w', res)) :
    (∃ later, w'.log = w.log ++ ⟨o.h, this, args⟩ :: later) ∧
      (∃ w1, execP C F n (F.body o.h this args) { w.quiet with log := w.log ++ [⟨o.h, this, args⟩] } = some (w1, res)) ∧
      w'.act = w.act ∧ w'.eff = w.eff ∧ w'.deps = w.deps ∧ w'.effs = w.effs := by
  unfold callO at hc
  rw [ho] at hc
  obtain ⟨h1, h2⟩ := (listener_call C F hc (v := o.h) rfl).1 hn
  exact ⟨h1, h2, (listener_context C F hc).2⟩

/-! ## Actions and attachments are such code -/

/-- What an action or attachment of the element `x` does, as code. -/
def codeOf (x : Nat) : List (UOp V) → Code V
  | [] => .done
  | .on t h o :: us => .on x t h o (codeOf x us)
  | .off i :: us => .off i (codeOf x us)

/-- A listener call of a run, with the numbers of a program. -/
def LOp.inProgram : LOp V → LOp V
  | .add x t o (.user _ i) => .add x t o (.user 0 i)
  | .rem x t o (.user _ i) => .rem x t o (.user 0 i)
  | a => a

/-- **The runs of actions and attachments** (`runOps`) make the calls of this code, with the renderer of the element
    current. -/
theorem runOps_code (r : Rd) (x g : Nat) : ∀ (us : List (UOp V)) (ons : List (OnRec V)) (s : OSt V), s.cur = r →
    s.ons = ons.map (fun o => ⟨r, x, o.type, o.h, o.opts⟩) →
      ((codeOf x us).exec s).tr = s.tr ++ (runOps x g us ons).1.map fun a => (r, a.inProgram)
  | [], ons, s, _, _ => by simp [codeOf, Code.exec, runOps]
  | .on t h o :: us, ons, s, hr, ho => by
    have ih := runOps_code r x g us (ons ++ [⟨t, h, o⟩]) (s.on x t h o) hr (by simp [OSt.on, ho, hr])
    rw [codeOf, Code.exec, ih]
    simp [OSt.on, runOps, OnCall.add, LOp.inProgram, ho, hr]
  | .off i :: us, ons, s, hr, ho => by
    obtain ⟨g1, g2, _⟩ := off_same s i
    have ih := runOps_code r x g us ons (s.off i) (g1.trans hr) (g2.trans ho)
    rw [codeOf, Code.exec, ih]
    have : (s.off i).tr = s.tr ++ (offOp x g ons i).map fun a => (r, a.inProgram) := by
      unfold OSt.off offOp
      rw [ho, List.getElem?_map]
      cases ons[i]? with
      | none => simp
      | some o => simp [OnCall.rem, LOp.inProgram]
    rw [this]
    simp [runOps]

end SvelteElements.Pkg22CustomRenderers05
