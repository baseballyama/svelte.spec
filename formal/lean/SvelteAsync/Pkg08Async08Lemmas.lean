/-
  Annex D.9 (SvelteAsync), work package 08-async-08: what a synchronous execution leaves unchanged, and the
  functions that read the log.
-/
import SvelteAsync.Pkg08Async08

namespace SvelteAsync.Pkg08Async08

set_option linter.unusedSectionVars false

section
variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Reading the log -/

/-- The last value that `f` takes in a list. -/
def lastOf {α β : Type} (f : α → Option β) (l : List α) : Option β := (l.filterMap f).getLast?

theorem lastOf_snoc {α β : Type} (f : α → Option β) (l : List α) (e : α) :
    lastOf f (l ++ [e]) = (f e).or (lastOf f l) := by
  unfold lastOf
  rw [List.filterMap_append]
  cases h : f e <;> simp [h]

theorem lastOf_some {α β : Type} {f : α → Option β} {l : List α} {b : β} (h : lastOf f l = some b) : ∃ a ∈ l, f a = some b := by
  have := List.mem_of_getLast? h
  simpa using this

theorem lastOf_isSome {α β : Type} {f : α → Option β} {l : List α} {a : α} {b : β} (ha : a ∈ l) (h : f a = some b) :
    ∃ b', lastOf f l = some b' := by
  have : b ∈ l.filterMap f := List.mem_filterMap.2 ⟨a, ha, h⟩
  cases hl : lastOf f l with
  | some b' => exact ⟨b', rfl⟩
  | none =>
    rw [lastOf, List.getLast?_eq_none_iff] at hl
    rw [hl] at this; cases this

/-- `setContext(key, ...)` in the component `c`. -/
def setOf (c key : Nat) : Ent V → Option V
  | .act t (.setCtx k v) => if t.own = c ∧ k = key then some v else none
  | _ => none

/-- An assignment of the variable `x` of `c`. -/
def expOf (c x : Nat) : Ent V → Option (Ref V)
  | .act t (.expose y r) => if t.own = c ∧ y = x then some r else none
  | _ => none

/-- An action of the top level of the script of `c`. -/
def sactOf (c : Nat) : Ent V → Option (Act V)
  | .act t a => if t.own = c ∧ t.kind = .script then some a else none
  | _ => none

/-- What the top level of the script of `c` has done, in order. -/
def sacts (c : Nat) (l : List (Ent V)) : List (Act V) := l.filterMap (sactOf c)

theorem sacts_append (c : Nat) (l l' : List (Ent V)) : sacts c (l ++ l') = sacts c l ++ sacts c l' :=
  List.filterMap_append

/-- The value that `getContext(key)` finds (sec-context): the last one set by the closest component of the chain. -/
def ctxAt (l : List (Ent V)) (chain : List Nat) (key : Nat) : Option V :=
  chain.findSome? (fun a => lastOf (setOf a key) l)

/-! ## What an execution leaves unchanged -/

/-- What synchronous code cannot change, and that it only adds to the log, the async deriveds and the threads. -/
structure Same (w w' : W V) : Prop where
  src : w'.src = w.src
  tbl : w'.tbl = w.tbl
  shown : w'.shown = w.shown
  comp : w'.amb.comp = w.amb.comp
  made : ∀ c, (w'.comps c).made = (w.comps c).made
  dead : ∀ c, (w'.comps c).dead = (w.comps c).dead
  inited : ∀ c, (w'.comps c).inited = (w.comps c).inited
  fin : ∀ c, (w'.comps c).fin = (w.comps c).fin
  chain : ∀ c, (w'.comps c).chain = (w.comps c).chain
  placed : ∀ c, (w'.comps c).placed = (w.comps c).placed
  log : ∃ l, w'.log = w.log ++ l ∧ ∀ e ∈ l, ∃ t a, e = .act t a
  ders : ∃ l, w'.ders = w.ders ++ l
  threads : ∃ l, w'.threads = w.threads ++ l ∧ ∀ t ∈ l, t.kind = .func

theorem Same.refl (w : W V) : Same w w :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    ⟨[], by simp, by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem Same.trans {a b c : W V} (h : Same a b) (g : Same b c) : Same a c := by
  obtain ⟨l1, e1, p1⟩ := h.log; obtain ⟨l2, e2, p2⟩ := g.log
  obtain ⟨m1, f1⟩ := h.ders; obtain ⟨m2, f2⟩ := g.ders
  obtain ⟨n1, k1, q1⟩ := h.threads; obtain ⟨n2, k2, q2⟩ := g.threads
  refine ⟨g.src.trans h.src, g.tbl.trans h.tbl, g.shown.trans h.shown, g.comp.trans h.comp,
    fun c => (g.made c).trans (h.made c), fun c => (g.dead c).trans (h.dead c), fun c => (g.inited c).trans (h.inited c),
    fun c => (g.fin c).trans (h.fin c), fun c => (g.chain c).trans (h.chain c), fun c => (g.placed c).trans (h.placed c),
    ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun e he => (List.mem_append.1 he).elim (p1 e) (p2 e)⟩, ⟨m1 ++ m2, by rw [f2, f1, List.append_assoc]⟩,
    ⟨n1 ++ n2, by rw [k2, k1, List.append_assoc], ?_⟩⟩
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · exact q1 t ht
  · exact q2 t ht

theorem same_act (w : W V) (t : Tag) (a : Act V) : Same w (w.act t a) :=
  { Same.refl w with log := ⟨[.act t a], rfl, by simp⟩ }

theorem same_upd {w : W V} {c : Nat} {f : Comp V → Comp V} (h1 : ∀ s, (f s).made = s.made) (h2 : ∀ s, (f s).dead = s.dead)
    (h3 : ∀ s, (f s).inited = s.inited) (h4 : ∀ s, (f s).fin = s.fin) (h5 : ∀ s, (f s).chain = s.chain) (h6 : ∀ s, (f s).placed = s.placed) :
    Same w (w.upd c f) := by
  refine { Same.refl w with made := ?_, dead := ?_, inited := ?_, fin := ?_, chain := ?_, placed := ?_ } <;>
    · intro a; simp only [W.upd]; split <;> simp_all

theorem same_enter (w : W V) (kd : Kind) : Same w (w.enter kd) := by
  unfold W.enter; split
  · exact { Same.refl w with comp := rfl }
  · exact Same.refl w

theorem same_thread (w : W V) {t : Thread V} (h : t.kind = .func) : Same w { w with threads := w.threads ++ [t] } :=
  { Same.refl w with threads := ⟨[t], rfl, by simp [h]⟩ }

/-- Synchronous code changes only variables, contexts, the log, and adds async deriveds and suspended functions. -/
theorem exec_same (srv : Bool) (own : Nat) (code : Code V) : ∀ (kd : Kind) (pos : Pos) (w : W V),
    Same w (exec srv own kd pos code w).1 := by
  induction code with
  | ret r => intro kd pos w; exact same_act w _ _
  | say v k ih => intro kd pos w; exact (same_act w _ _).trans (ih _ _ _)
  | fail v => intro kd pos w; exact same_act w _ _
  | read r k ih => intro kd pos w; exact (same_act w _ _).trans (ih _ _ _ _)
  | expose x r k ih =>
    intro kd pos w
    exact ((same_act w _ _).trans (same_upd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))).trans (ih _ _ _)
  | getCtx key k ih =>
    intro kd pos w; simp only [exec]; split
    · exact same_act w _ _
    · exact (same_act w _ _).trans (ih _ _ _ _)
  | setCtx key v k ih =>
    intro kd pos w; simp only [exec]; split
    · exact same_act w _ _
    · split
      · exact same_act w _ _
      · exact ((same_act w _ _).trans (same_upd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))).trans (ih _ _ _)
  | await p k ih => intro kd pos w; exact (same_enter w kd).trans (same_act _ _ _)
  | der p dep k ih =>
    intro kd pos w; simp only [exec]; split
    · refine (same_enter w kd).trans ?_
      exact { Same.refl (w.enter kd) with log := ⟨[_], rfl, by simp⟩, ders := ⟨[_], rfl⟩ }
    · exact (same_enter w kd).trans (same_act _ _ _)
  | call f k ihf ihk =>
    intro kd pos w; simp only [exec]
    have h := (same_act w ⟨own, kd, pos⟩ .call).trans (ihf .func pos (w.act ⟨own, kd, pos⟩ .call))
    refine Same.trans ?_ (ihk _ _ _)
    split
    · exact h.trans (same_thread _ rfl)
    · exact h.trans (same_thread _ rfl)
    · exact h
  | awaitCall f k ihf ihk =>
    intro kd pos w; simp only [exec]
    exact ((same_enter w kd).trans (same_act _ _ _)).trans (ihf _ _ _)

/-- A function or module leaves the global variables as they are. -/
theorem exec_amb (srv : Bool) (own : Nat) (code : Code V) : ∀ (kd : Kind) (pos : Pos) (w : W V), kd ≠ .script →
    (exec srv own kd pos code w).1.amb = w.amb := by
  induction code with
  | ret r => intro kd pos w _; rfl
  | say v k ih => intro kd pos w h; exact ih _ _ _ h
  | fail v => intro kd pos w _; rfl
  | read r k ih => intro kd pos w h; exact ih _ _ _ _ h
  | expose x r k ih => intro kd pos w h; exact ih _ _ _ h
  | getCtx key k ih =>
    intro kd pos w h; simp only [exec]; split
    · rfl
    · exact ih _ _ _ _ h
  | setCtx key v k ih =>
    intro kd pos w h; simp only [exec]; split
    · rfl
    · split
      · rfl
      · exact ih _ _ _ h
  | await p k ih => intro kd pos w h; simp [exec, W.enter, h, W.act, W.emit]
  | der p dep k ih =>
    intro kd pos w h; simp only [exec, W.enter, h, ite_false]; split <;> rfl
  | call f k ihf ihk =>
    intro kd pos w h; simp only [exec]
    rw [ihk _ _ _ h]
    have := ihf .func pos (w.act ⟨own, kd, pos⟩ .call) (by simp)
    split <;> exact this
  | awaitCall f k ihf ihk =>
    intro kd pos w h; simp only [exec]
    rw [ihf _ _ _ (by simp)]; simp [W.enter, h, W.act, W.emit]

/-- When a script suspends or throws, or ends, the current component is still the same, and a step is running if it is
  suspended. -/
theorem exec_susp_amb (srv : Bool) (own : Nat) (code : Code V) : ∀ (pos : Pos) (w : W V) {wt : Wait V} {fs : List (Frame V)},
    (exec srv own .script pos code w).2 = .susp wt fs → (exec srv own .script pos code w).1.amb = ⟨w.amb.comp, true⟩ := by
  induction code with
  | ret r => intro pos w wt fs h; cases h
  | say v k ih => intro pos w wt fs h; exact ih _ _ h
  | fail v => intro pos w wt fs h; cases h
  | read r k ih => intro pos w wt fs h; exact ih _ _ _ h
  | expose x r k ih => intro pos w wt fs h; exact ih _ _ h
  | getCtx key k ih =>
    intro pos w wt fs h; simp only [exec] at h ⊢
    cases hc : w.amb.comp with
    | none => rw [hc] at h; cases h
    | some c => rw [hc] at h; exact (ih _ _ _ h).trans (by simp [W.act, W.emit, hc])
  | setCtx key v k ih =>
    intro pos w wt fs h; simp only [exec] at h ⊢
    cases hc : w.amb.comp with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h; simp only at h ⊢
      split at h
      · cases h
      · rename_i hi; rw [ite_eq_right hi]; exact (ih _ _ h).trans (by simp [W.act, W.emit, W.upd, hc])
  | await p k ih => intro pos w wt fs h; rfl
  | der p dep k ih =>
    intro pos w wt fs h; simp [exec, W.enter]; rfl
  | call f k ihf ihk =>
    intro pos w wt fs h; simp only [exec] at h ⊢
    rw [ihk _ _ h]
    have := exec_amb srv own f .func pos (w.act ⟨own, .script, pos⟩ .call) (by simp)
    congr 1
    split <;> · show (exec srv own .func pos f _).1.amb.comp = _; rw [this]; rfl
  | awaitCall f k ihf ihk =>
    intro pos w wt fs h; simp only [exec]
    rw [exec_amb _ _ _ _ _ _ (by simp)]; rfl

/-- A suspended execution has a frame. -/
theorem exec_susp_ne (srv : Bool) (own : Nat) (code : Code V) : ∀ (kd : Kind) (pos : Pos) (w : W V) {wt : Wait V} {fs : List (Frame V)},
    (exec srv own kd pos code w).2 = .susp wt fs → fs ≠ [] := by
  induction code with
  | ret r => intro kd pos w wt fs h; cases h
  | say v k ih => intro kd pos w wt fs h; exact ih _ _ _ h
  | fail v => intro kd pos w wt fs h; cases h
  | read r k ih => intro kd pos w wt fs h; exact ih _ _ _ _ h
  | expose x r k ih => intro kd pos w wt fs h; exact ih _ _ _ h
  | getCtx key k ih =>
    intro kd pos w wt fs h; simp only [exec] at h; split at h
    · cases h
    · exact ih _ _ _ _ h
  | setCtx key v k ih =>
    intro kd pos w wt fs h; simp only [exec] at h; split at h
    · cases h
    · split at h
      · cases h
      · exact ih _ _ _ h
  | await p k ih => intro kd pos w wt fs h; cases h; simp
  | der p dep k ih =>
    intro kd pos w wt fs h; simp only [exec] at h; split at h
    · cases h; simp
    · cases h
  | call f k ihf ihk => intro kd pos w wt fs h; exact ihk _ _ _ h
  | awaitCall f k ihf ihk =>
    intro kd pos w wt fs h; simp only [exec] at h
    split at h <;> cases h <;> simp

/-- Code that runs is not dropped. -/
theorem exec_not_stop (srv : Bool) (own : Nat) (code : Code V) : ∀ (kd : Kind) (pos : Pos) (w : W V),
    (exec srv own kd pos code w).2 ≠ .stop := by
  induction code with
  | ret r => intro kd pos w h; cases h
  | say v k ih => intro kd pos w h; exact ih _ _ _ h
  | fail v => intro kd pos w h; cases h
  | read r k ih => intro kd pos w h; exact ih _ _ _ _ h
  | expose x r k ih => intro kd pos w h; exact ih _ _ _ h
  | getCtx key k ih =>
    intro kd pos w h; simp only [exec] at h; split at h
    · cases h
    · exact ih _ _ _ _ h
  | setCtx key v k ih =>
    intro kd pos w h; simp only [exec] at h; split at h
    · cases h
    · split at h
      · cases h
      · exact ih _ _ _ h
  | await p k ih => intro kd pos w h; cases h
  | der p dep k ih =>
    intro kd pos w h; simp only [exec] at h; split at h <;> cases h
  | call f k ihf ihk => intro kd pos w h; exact ihk _ _ _ h
  | awaitCall f k ihf ihk =>
    intro kd pos w h; simp only [exec] at h
    split at h
    · cases h
    · cases h
    · cases h
    · rename_i hs; exact ihf _ _ _ hs

/-! ## The actions of scripts -/

theorem sacts_act (c : Nat) (w : W V) (t : Tag) (a : Act V) :
    sacts c (w.act t a).log = sacts c w.log ++ (if t.own = c ∧ t.kind = .script then [a] else []) := by
  simp only [W.act, W.emit, sacts, List.filterMap_append]
  congr 1
  by_cases h : t.own = c ∧ t.kind = .script <;> simp [sactOf, h]

theorem enter_log (w : W V) (kd : Kind) : (w.enter kd).log = w.log := by unfold W.enter; split <;> rfl
theorem enter_comps (w : W V) (kd : Kind) : (w.enter kd).comps = w.comps := by unfold W.enter; split <;> rfl

/-- Code of another component, and of functions, does nothing at the top level of the script of `c`. -/
theorem exec_sacts_other (srv : Bool) (own c : Nat) (code : Code V) : ∀ (kd : Kind) (pos : Pos) (w : W V), ¬(own = c ∧ kd = .script) →
    sacts c (exec srv own kd pos code w).1.log = sacts c w.log := by
  have e : ∀ (w : W V) (kd : Kind) (pos : Pos) (a : Act V), ¬(own = c ∧ kd = .script) → sacts c (w.act ⟨own, kd, pos⟩ a).log = sacts c w.log := by
    intro w kd pos a h; rw [sacts_act]; simp [h]
  induction code with
  | ret r => intro kd pos w h; exact e _ _ _ _ h
  | say v k ih => intro kd pos w h; exact (ih _ _ _ h).trans (e _ _ _ _ h)
  | fail v => intro kd pos w h; exact e _ _ _ _ h
  | read r k ih => intro kd pos w h; exact (ih _ _ _ _ h).trans (e _ _ _ _ h)
  | expose x r k ih => intro kd pos w h; exact (ih _ _ _ h).trans (e _ _ _ _ h)
  | getCtx key k ih =>
    intro kd pos w h; simp only [exec]; split
    · exact e _ _ _ _ h
    · exact (ih _ _ _ _ h).trans (e _ _ _ _ h)
  | setCtx key v k ih =>
    intro kd pos w h; simp only [exec]; split
    · exact e _ _ _ _ h
    · split
      · exact e _ _ _ _ h
      · exact (ih _ _ _ h).trans (e _ _ _ _ h)
  | await p k ih => intro kd pos w h; exact (e _ _ _ _ h).trans (by rw [enter_log])
  | der p dep k ih =>
    intro kd pos w h; simp only [exec]; split
    · refine (e _ _ _ _ h).trans ?_; show sacts c (w.enter kd).log = _; rw [enter_log]
    · exact (e _ _ _ _ h).trans (by rw [enter_log])
  | call f k ihf ihk =>
    intro kd pos w h; simp only [exec]
    refine (ihk _ _ _ h).trans ?_
    have := (ihf .func pos (w.act ⟨own, kd, pos⟩ .call) (by simp)).trans (e _ _ _ _ h)
    split <;> exact this
  | awaitCall f k ihf ihk =>
    intro kd pos w h; simp only [exec]
    exact ((ihf _ _ _ (by simp)).trans (e _ _ _ _ h)).trans (by rw [enter_log])

/-! ## The values of awaited functions -/

/-- `Returns f r`: some run of the code `f` returns `r`, whatever it reads and whatever its awaits give. -/
inductive Returns : Code V → Ref V → Prop where
  | ret {r} : Returns (.ret r) r
  | say {v k r} : Returns k r → Returns (.say v k) r
  | read {x k v r} : Returns (k v) r → Returns (.read x k) r
  | expose {x y k r} : Returns k r → Returns (.expose x y k) r
  | getCtx {key k v r} : Returns (k v) r → Returns (.getCtx key k) r
  | setCtx {key v k r} : Returns k r → Returns (.setCtx key v k) r
  | await {p k v r} : Returns (k v) r → Returns (.await p k) r
  | der {p dep k d r} : Returns (k (.der d)) r → Returns (.der p dep k) r
  | call {f k r} : Returns k r → Returns (.call f k) r
  | awaitCall {f k v r} : Returns f v → Returns (k v) r → Returns (.awaitCall f k) r

/-- What frames that await each other return, given the value of the innermost `await`. -/
inductive Chain : List (Frame V) → Ref V → Ref V → Prop where
  | nil {r} : Chain [] r r
  | cons {g : Frame V} {fs r s t} : Returns (g r) s → Chain fs s t → Chain (g :: fs) r t

theorem Chain.split : ∀ {fs gs : List (Frame V)} {r t : Ref V}, Chain (fs ++ gs) r t → ∃ s, Chain fs r s ∧ Chain gs s t
  | [], _, r, _, h => ⟨r, .nil, h⟩
  | _ :: _, _, _, _, h => by
    cases h with
    | cons h1 h2 => obtain ⟨s, h3, h4⟩ := Chain.split h2; exact ⟨s, .cons h1 h3, h4⟩

/-- The values that a wait can end with. -/
def Gives (wt : Wait V) (r : Ref V) : Prop :=
  match wt with
  | .ready (.ok v) => r = v
  | .ready (.error _) => False
  | .prom _ => ∃ v, r = .val v
  | .der d => r = .der d

/-- Synchronous code that ends returns a value of the code; if it is suspended, what its frames return is one. -/
theorem exec_returns (srv : Bool) (own : Nat) (code : Code V) : ∀ (kd : Kind) (pos : Pos) (w : W V),
    (∀ r, (exec srv own kd pos code w).2 = .fin r → Returns code r) ∧
      ∀ wt fs, (exec srv own kd pos code w).2 = .susp wt fs → ∀ r0 r, Gives wt r0 → Chain fs r0 r → Returns code r := by
  induction code with
  | ret r => intro kd pos w; exact ⟨fun r h => by cases h; exact .ret, fun _ _ h => by cases h⟩
  | say v k ih => intro kd pos w; exact ⟨fun r h => .say ((ih _ _ _).1 r h), fun a b h c d e f => .say ((ih _ _ _).2 a b h c d e f)⟩
  | fail v => intro kd pos w; exact ⟨fun r h => (by cases h), fun _ _ h => by cases h⟩
  | read r k ih => intro kd pos w; exact ⟨fun r h => .read ((ih _ _ _ _).1 r h), fun a b h c d e f => .read ((ih _ _ _ _).2 a b h c d e f)⟩
  | expose x r k ih => intro kd pos w; exact ⟨fun r h => .expose ((ih _ _ _).1 r h), fun a b h c d e f => .expose ((ih _ _ _).2 a b h c d e f)⟩
  | getCtx key k ih =>
    intro kd pos w; simp only [exec]; split
    · exact ⟨fun r h => (by cases h), fun _ _ h => by cases h⟩
    · exact ⟨fun r h => .getCtx ((ih _ _ _ _).1 r h), fun a b h c d e f => .getCtx ((ih _ _ _ _).2 a b h c d e f)⟩
  | setCtx key v k ih =>
    intro kd pos w; simp only [exec]; split
    · exact ⟨fun r h => (by cases h), fun _ _ h => by cases h⟩
    · split
      · exact ⟨fun r h => (by cases h), fun _ _ h => by cases h⟩
      · exact ⟨fun r h => .setCtx ((ih _ _ _).1 r h), fun a b h c d e f => .setCtx ((ih _ _ _).2 a b h c d e f)⟩
  | await p k ih =>
    intro kd pos w
    refine ⟨fun r h => (by cases h), fun wt fs h r0 r _ hc => ?_⟩
    cases h
    cases hc with
    | cons h1 h2 => cases h2; exact .await h1
  | der p dep k ih =>
    intro kd pos w; simp only [exec]; split
    · refine ⟨fun r h => (by cases h), fun wt fs h r0 r hg hc => ?_⟩
      cases h
      cases hc with
      | cons h1 h2 => cases h2; rw [show r0 = _ from hg] at h1; exact .der h1
    · exact ⟨fun r h => (by cases h), fun _ _ h => by cases h⟩
  | call f k ihf ihk => intro kd pos w; exact ⟨fun r h => .call ((ihk _ _ _).1 r h), fun a b h c d e f => .call ((ihk _ _ _).2 a b h c d e f)⟩
  | awaitCall f k ihf ihk =>
    intro kd pos w; simp only [exec]
    obtain ⟨h1, h2⟩ := ihf .func (pos.enter kd) ((w.enter kd).act ⟨own, kd, pos.enter kd⟩ .callA)
    refine ⟨fun r h => ?_, fun wt fs h r0 r hg hc => ?_⟩
    · split at h <;> cases h
    · split at h
      · rename_i v hv
        cases h
        cases hc with
        | cons h3 h4 => cases h4; rw [show r0 = _ from hg] at h3; exact .awaitCall (h1 _ hv) h3
      · rename_i wt' fs' hv
        cases h
        obtain ⟨s, h3, h4⟩ := hc.split
        cases h4 with
        | cons h4 h5 => cases h5; exact .awaitCall (h2 _ _ hv _ _ hg h3) h4
      · cases h; exact hg.elim
      · cases h

/-- After the last action of the script of `c`, a function of `c` has returned `r`: the promise of the function that the
  script awaits has fulfilled with `r`. -/
def DoneAfter (l : List (Ent V)) (c : Nat) (r : Ref V) : Prop :=
  ∃ l1 t l2, l = l1 ++ .act t (.done r) :: l2 ∧ t.own = c ∧ t.kind = .func ∧ sacts c l1 = sacts c l

theorem DoneAfter.mono {l m : List (Ent V)} {c : Nat} {r : Ref V} (h : DoneAfter l c r) (e : sacts c (l ++ m) = sacts c l) : DoneAfter (l ++ m) c r := by
  obtain ⟨l1, t, l2, rfl, h2, h3, h4⟩ := h
  exact ⟨l1, t, l2 ++ m, by simp, h2, h3, h4.trans e.symm⟩

/-- A wait that has ended with the value of a function. -/
def DoneIn (l : List (Ent V)) (c : Nat) (wt : Wait V) : Prop := ∀ v, wt = .ready (.ok v) → DoneAfter l c v

theorem DoneIn.mono {l m : List (Ent V)} {c : Nat} {wt : Wait V} (h : DoneIn l c wt) (e : sacts c (l ++ m) = sacts c l) : DoneIn (l ++ m) c wt :=
  fun v hv => (h v hv).mono e

/-- The last entry of the log when code returns, or is suspended at the await of a function that has returned. -/
theorem exec_last (srv : Bool) (own : Nat) (code : Code V) : ∀ (kd : Kind) (pos : Pos) (w : W V),
    (∀ r, (exec srv own kd pos code w).2 = .fin r → ∃ l p, (exec srv own kd pos code w).1.log = l ++ [.act ⟨own, kd, p⟩ (.done r)]) ∧
      ∀ r fs, (exec srv own kd pos code w).2 = .susp (.ready (.ok r)) fs → ∃ l p, (exec srv own kd pos code w).1.log = l ++ [.act ⟨own, .func, p⟩ (.done r)] := by
  induction code with
  | ret r => intro kd pos w; exact ⟨fun r h => by cases h; exact ⟨w.log, pos, rfl⟩, fun _ _ h => by cases h⟩
  | say v k ih => intro kd pos w; exact ih _ _ _
  | fail v => intro kd pos w; exact ⟨fun r h => (by cases h), fun _ _ h => by cases h⟩
  | read r k ih => intro kd pos w; exact ih _ _ _ _
  | expose x r k ih => intro kd pos w; exact ih _ _ _
  | getCtx key k ih =>
    intro kd pos w; simp only [exec]; split
    · exact ⟨fun r h => (by cases h), fun _ _ h => by cases h⟩
    · exact ih _ _ _ _
  | setCtx key v k ih =>
    intro kd pos w; simp only [exec]; split
    · exact ⟨fun r h => (by cases h), fun _ _ h => by cases h⟩
    · split
      · exact ⟨fun r h => (by cases h), fun _ _ h => by cases h⟩
      · exact ih _ _ _
  | await p k ih => intro kd pos w; exact ⟨fun r h => (by cases h), fun _ _ h => by cases h⟩
  | der p dep k ih =>
    intro kd pos w; simp only [exec]; split <;> exact ⟨fun r h => (by cases h), fun _ _ h => by cases h⟩
  | call f k ihf ihk => intro kd pos w; exact ihk _ _ _
  | awaitCall f k ihf ihk =>
    intro kd pos w; simp only [exec]
    obtain ⟨h1, h2⟩ := ihf .func (pos.enter kd) ((w.enter kd).act ⟨own, kd, pos.enter kd⟩ .callA)
    refine ⟨fun r h => ?_, fun r fs h => ?_⟩
    · split at h <;> cases h
    · split at h
      · rename_i v hv; cases h; exact h1 _ hv
      · rename_i wt' fs' hv; cases h; exact h2 _ _ hv
      · cases h
      · cases h

/-- The last entry of the log when code throws. -/
theorem exec_throws (srv : Bool) (own : Nat) (code : Code V) : ∀ (kd : Kind) (pos : Pos) (w : W V),
    ∀ e, (exec srv own kd pos code w).2 = .err e → ∃ l p, (exec srv own kd pos code w).1.log = l ++ [.act ⟨own, kd, p⟩ (.throw e)] := by
  induction code with
  | ret r => intro kd pos w e h; cases h
  | say v k ih => intro kd pos w; exact ih _ _ _
  | fail v => intro kd pos w e h; cases h; exact ⟨w.log, pos, rfl⟩
  | read r k ih => intro kd pos w; exact ih _ _ _ _
  | expose x r k ih => intro kd pos w; exact ih _ _ _
  | getCtx key k ih =>
    intro kd pos w; simp only [exec]; split
    · intro e h; cases h; exact ⟨w.log, pos, rfl⟩
    · exact ih _ _ _ _
  | setCtx key v k ih =>
    intro kd pos w; simp only [exec]; split
    · intro e h; cases h; exact ⟨w.log, pos, rfl⟩
    · split
      · intro e h; cases h; exact ⟨w.log, pos, rfl⟩
      · exact ih _ _ _
  | await p k ih => intro kd pos w e h; cases h
  | der p dep k ih =>
    intro kd pos w; simp only [exec]; split
    · intro e h; cases h
    · intro e h; cases h; exact ⟨(w.enter kd).log, pos.enter kd, rfl⟩
  | call f k ihf ihk => intro kd pos w; exact ihk _ _ _
  | awaitCall f k ihf ihk =>
    intro kd pos w e h; simp only [exec] at h
    split at h <;> cases h

theorem doneAfter_last {l : List (Ent V)} {c : Nat} {p : Pos} {r : Ref V} : DoneAfter (l ++ [.act ⟨c, .func, p⟩ (.done r)]) c r :=
  ⟨l, _, [], rfl, rfl, rfl, by simp [sacts, sactOf]⟩

theorem exec_doneIn (srv : Bool) (own : Nat) (code : Code V) (kd : Kind) (pos : Pos) (w : W V) {wt : Wait V} {fs : List (Frame V)}
    (h : (exec srv own kd pos code w).2 = .susp wt fs) : DoneIn (exec srv own kd pos code w).1.log own wt := by
  intro v hv
  subst hv
  obtain ⟨l, p, hl⟩ := (exec_last srv own code kd pos w).2 v fs h
  rw [hl]; exact doneAfter_last

theorem result_gives {w : W V} {wt : Wait V} {r : Ref V} (h : w.result wt = some (.ok r)) : Gives wt r := by
  cases wt with
  | ready x => cases h; exact rfl
  | prom q =>
    simp only [W.result, Option.map_eq_some_iff] at h
    obtain ⟨x, -, h⟩ := h
    cases x with
    | error v => cases h
    | ok v => cases h; exact ⟨v, rfl⟩
  | der d =>
    simp only [W.result] at h
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact rfl
        · cases h
    · cases h

end

end SvelteAsync.Pkg08Async08
