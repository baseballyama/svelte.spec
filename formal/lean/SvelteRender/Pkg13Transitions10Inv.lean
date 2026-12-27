/-
  Annex D.6 (SvelteRender), package 13-transitions-10: the invariant of the runs of the animated each
  block, and what one operation on a run does to it (sec-transition-run, sec-applyanimation).

  `Inv` holds inside a flush too: every run of an animation is an intro run without counterpart whose
  timing is that of StartRun from progress 0, the animation record of an element holds the only run of an
  animation that is not aborted, and each entry of the log belongs to a run (animate.play, animate.abort,
  animate.no-events).
-/
import SvelteRender.Pkg13Transitions10

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace Pkg13Transitions10

open Lean.Grind
open Motion (Config Timing startTiming Rect)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- The timing of a run that has started. -/
def Run.tm (x : Run F) : Option (Timing F) :=
  match x.phase with
  | .wait _ => none
  | .play tm => some tm
  | .fin tm _ => some tm

/-- Two states of one run: what does not change, the timing once the run has started, and [[Aborted]] once
    it is set. -/
structure Later (x y : Run F) : Prop where
  el : y.el = x.el
  dir : y.dir = x.dir
  cfg : y.cfg = x.cfg
  cp : y.cp = x.cp
  req : y.req = x.req
  tm : ∀ t, x.tm = some t → y.tm = some t
  ab : x.aborted = true → y.aborted = true

theorem Later.refl (x : Run F) : Later x x := ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun h => h⟩

theorem Later.trans {x y z : Run F} (h : Later x y) (k : Later y z) : Later x z :=
  ⟨k.el.trans h.el, k.dir.trans h.dir, k.cfg.trans h.cfg, k.cp.trans h.cp, k.req.trans h.req,
    fun t e => k.tm t (h.tm t e), fun e => k.ab (h.ab e)⟩

/-- A run of an animation (sec-applyanimation step 7) at the clock time `now`. -/
structure RunOK (now : F) (x : Run F) : Prop where
  intro : x.intro = true
  cp : x.cp = none
  active : x.active = true
  delay : 0 ≤ x.cfg.delay
  dur : 0 ≤ x.cfg.duration
  req : x.req ≤ now
  wait : ∀ due, x.phase = .wait due → due = x.req + x.cfg.delay
  tm : ∀ t, x.tm = some t → ∃ s, t = startTiming x.cfg 1 0 s ∧ x.req + x.cfg.delay ≤ s ∧ s ≤ now
  fin : ∀ t a, x.phase = .fin t a → x.aborted = true ∧ t.endsAt ≤ a ∧ a ≤ now
  ab : x.aborted = true → x.styled = false
  st : x.aborted = false → x.begun = true → x.styled = x.cfg.css
  nb : x.aborted = false → x.begun = false → x.req = now

/-- An entry of the log at the clock time `T`, given the runs. -/
def LogOK (P : Prog F) (runs : List (Run F)) (T : F) : Log F → Prop
  | .event r _ _ => ∃ x : Run F, runs[r]? = some x ∧ x.dir ≠ none
  | .tick r el t => ∃ x : Run F, runs[r]? = some x ∧ (x.dir = none → x.el = el ∧
      ((t = 0 ∧ T = x.req) ∨ ∃ tm, x.tm = some tm ∧ t = tm.progress T ∧ tm.start ≤ T))
  | .anim r el f p a b => ∃ x : Run F, runs[r]? = some x ∧ x.dir = none ∧ x.el = el ∧
      x.cfg = P.anim f a b p ∧ x.req = T ∧ a.same b = false

/-- The invariant. -/
structure Inv (P : Prog F) (S : St F) : Prop where
  run : ∀ (r : Nat) (x : Run F), S.runs[r]? = some x → x.dir = none → RunOK S.now x
  cpT : ∀ (r : Nat) (x : Run F) (q : Nat), S.runs[r]? = some x → x.cp = some q →
    ∃ y : Run F, S.runs[q]? = some y ∧ y.dir ≠ none
  latT : ∀ el d b (q : Nat), S.latest el d b = some q → ∃ y : Run F, S.runs[q]? = some y ∧ y.dir ≠ none
  recd : ∀ (r : Nat) (x : Run F), S.runs[r]? = some x → x.dir = none → x.aborted = false →
    S.anims x.el = some r
  recT : ∀ el (q : Nat), S.anims el = some q → ∃ y : Run F, S.runs[q]? = some y ∧ y.dir = none ∧ y.el = el
  log : ∀ T e, (T, e) ∈ S.log → LogOK P S.runs T e

variable {P : Prog F} {H : Host F}

/-- Runs that only become later runs. -/
def Grow (l l' : List (Run F)) : Prop := ∀ (r : Nat) (x : Run F), l[r]? = some x → ∃ y : Run F, l'[r]? = some y ∧ Later x y

theorem Grow.refl (l : List (Run F)) : Grow l l := fun _ x h => ⟨x, h, Later.refl x⟩

theorem Grow.trans {a b c : List (Run F)} (h : Grow a b) (k : Grow b c) : Grow a c := fun r x e => by
  obtain ⟨y, hy, l⟩ := h r x e
  obtain ⟨z, hz, m⟩ := k r y hy
  exact ⟨z, hz, l.trans m⟩

theorem LogOK.grow {l l' : List (Run F)} {T : F} {e : Log F} (g : Grow l l') (h : LogOK P l T e) :
    LogOK P l' T e := by
  cases e with
  | event r el n =>
    obtain ⟨x, hx, hd⟩ := h
    obtain ⟨y, hy, k⟩ := g r x hx
    exact ⟨y, hy, by rw [k.dir]; exact hd⟩
  | tick r el t =>
    obtain ⟨x, hx, hd⟩ := h
    obtain ⟨y, hy, k⟩ := g r x hx
    refine ⟨y, hy, fun hn => ?_⟩
    obtain ⟨h1, h2⟩ := hd (by rw [← k.dir]; exact hn)
    refine ⟨by rw [k.el]; exact h1, ?_⟩
    rcases h2 with ⟨a, b⟩ | ⟨tm, a, b⟩
    · exact .inl ⟨a, by rw [k.req]; exact b⟩
    · exact .inr ⟨tm, k.tm tm a, b⟩
  | anim r el f p a b =>
    obtain ⟨x, hx, h1, h2, h3, h4, h5⟩ := h
    obtain ⟨y, hy, k⟩ := g r x hx
    exact ⟨y, hy, k.dir.trans h1, k.el.trans h2, k.cfg.trans h3, k.req.trans h4, h5⟩

/-! ## The primitive changes of the state -/

theorem getElem?_setRun (S : St F) (r q : Nat) (f : Run F → Run F) :
    (S.setRun r f).runs[q]? = (S.runs[q]?).map (fun x => if r = q then f x else x) := by
  simp only [St.setRun, List.getElem?_modify]
  cases S.runs[q]? <;> rfl

theorem grow_setRun (S : St F) (r : Nat) (f : Run F → Run F) (h : ∀ x, S.runs[r]? = some x → Later x (f x)) :
    Grow S.runs (S.setRun r f).runs := fun q x e => by
  rw [getElem?_setRun, e]
  by_cases c : r = q
  · subst c; exact ⟨_, by simp only [Option.map_some, ite_true], h x e⟩
  · exact ⟨_, by simp only [Option.map_some, c, ite_false], Later.refl x⟩

theorem grow_push (l : List (Run F)) (x : Run F) : Grow l (l ++ [x]) := fun r y e =>
  ⟨y, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e, Later.refl y⟩

theorem inv_setRun {S : St F} (i : Inv P S) (r : Nat) (f : Run F → Run F)
    (h : ∀ x, S.runs[r]? = some x → Later x (f x))
    (k : ∀ x, S.runs[r]? = some x → x.dir = none → RunOK S.now (f x)) : Inv P (S.setRun r f) := by
  have g := grow_setRun S r f h
  have back : ∀ (q : Nat) (y : Run F), (S.setRun r f).runs[q]? = some y → ∃ x : Run F, S.runs[q]? = some x ∧
      Later x y ∧ ((r = q ∧ y = f x) ∨ y = x) := by
    intro q y e
    rw [getElem?_setRun] at e
    cases hx : S.runs[q]? with
    | none => rw [hx] at e; cases e
    | some x =>
      rw [hx] at e
      simp only [Option.map_some, Option.some.injEq] at e
      by_cases c : r = q
      · simp only [c, ite_true] at e; subst c
        exact ⟨x, rfl, e ▸ h x hx, .inl ⟨rfl, e.symm⟩⟩
      · simp only [c, ite_false] at e
        exact ⟨x, rfl, e ▸ Later.refl x, .inr e.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q y e hd
    obtain ⟨x, hx, l, ⟨rfl, rfl⟩ | rfl⟩ := back q y e
    · exact k x hx (l.dir ▸ hd)
    · exact i.run q y hx hd
  · intro q y p e hc
    obtain ⟨x, hx, l, _⟩ := back q y e
    obtain ⟨z, hz, hd⟩ := i.cpT q x p hx (l.cp ▸ hc)
    obtain ⟨w, hw, m⟩ := g p z hz
    exact ⟨w, hw, by rw [m.dir]; exact hd⟩
  · intro el d b q e
    obtain ⟨z, hz, hd⟩ := i.latT el d b q e
    obtain ⟨w, hw, m⟩ := g q z hz
    exact ⟨w, hw, by rw [m.dir]; exact hd⟩
  · intro q y e hd ha
    obtain ⟨x, hx, l, _⟩ := back q y e
    have : x.aborted = false := by
      cases hq : x.aborted with
      | false => rfl
      | true => rw [l.ab hq] at ha; cases ha
    rw [l.el]
    exact i.recd q x hx (l.dir ▸ hd) this
  · intro el q e
    obtain ⟨z, hz, hd, he⟩ := i.recT el q e
    obtain ⟨w, hw, m⟩ := g q z hz
    exact ⟨w, hw, m.dir.trans hd, m.el.trans he⟩
  · intro T e he
    exact (i.log T e he).grow g

theorem inv_add {S : St F} (i : Inv P S) (e : Log F) (h : LogOK P S.runs S.now e) : Inv P (S.add e) := by
  refine ⟨i.run, i.cpT, i.latT, i.recd, i.recT, ?_⟩
  intro T e' he
  rcases List.mem_append.1 he with he | he
  · exact i.log T e' he
  · simp only [List.mem_singleton, Prod.mk.injEq] at he
    rw [he.1, he.2]; exact h

theorem inv_setLatest {S : St F} (i : Inv P S) (el d : Nat) (b : Bool) (r : Option Nat)
    (h : ∀ q, r = some q → ∃ y : Run F, S.runs[q]? = some y ∧ y.dir ≠ none) : Inv P (S.setLatest el d b r) := by
  refine ⟨i.run, i.cpT, ?_, i.recd, i.recT, i.log⟩
  intro e d' b' q hq
  simp only [St.setLatest] at hq
  split at hq
  · exact h q hq
  · exact i.latT e d' b' q hq

/-- Pushes a run of a transition. -/
theorem inv_push {S : St F} (i : Inv P S) (x : Run F) (hd : x.dir ≠ none)
    (hc : ∀ q, x.cp = some q → ∃ y : Run F, S.runs[q]? = some y ∧ y.dir ≠ none) :
    Inv P { S with runs := S.runs ++ [x] } := by
  have g := grow_push S.runs x
  have back : ∀ (q : Nat) (y : Run F), (S.runs ++ [x])[q]? = some y → S.runs[q]? = some y ∨ y = x := by
    intro q y e
    by_cases c : q < S.runs.length
    · rw [List.getElem?_append_left c] at e; exact .inl e
    · rw [List.getElem?_append_right (by omega)] at e
      exact .inr (by
        have := List.mem_of_getElem? e
        simpa using this)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q y e hn
    rcases back q y e with h | rfl
    · exact i.run q y h hn
    · exact absurd hn hd
  · intro q y p e hp
    rcases back q y e with h | rfl
    · obtain ⟨z, hz, hd⟩ := i.cpT q y p h hp
      obtain ⟨w, hw, m⟩ := g p z hz
      exact ⟨w, hw, by rw [m.dir]; exact hd⟩
    · obtain ⟨z, hz, hd⟩ := hc p hp
      obtain ⟨w, hw, m⟩ := g p z hz
      exact ⟨w, hw, by rw [m.dir]; exact hd⟩
  · intro el d b q e
    obtain ⟨z, hz, hd⟩ := i.latT el d b q e
    obtain ⟨w, hw, m⟩ := g q z hz
    exact ⟨w, hw, by rw [m.dir]; exact hd⟩
  · intro q y e hn ha
    rcases back q y e with h | rfl
    · exact i.recd q y h hn ha
    · exact absurd hn hd
  · intro el q e
    obtain ⟨z, hz, hd, he⟩ := i.recT el q e
    obtain ⟨w, hw, m⟩ := g q z hz
    exact ⟨w, hw, m.dir.trans hd, m.el.trans he⟩
  · intro T e he
    exact (i.log T e he).grow g

/-- Empties the animation record of an element whose runs of animations are aborted. -/
theorem inv_setAnim_none {S : St F} (i : Inv P S) (el : Nat)
    (h : ∀ (r : Nat) (x : Run F), S.runs[r]? = some x → x.dir = none → x.el = el → x.aborted = true) :
    Inv P (S.setAnim el none) := by
  refine ⟨i.run, i.cpT, i.latT, ?_, ?_, i.log⟩
  · intro r x e hd ha
    simp only [St.setAnim]
    by_cases c : x.el = el
    · rw [h r x e hd c] at ha; cases ha
    · simp only [c, ite_false]; exact i.recd r x e hd ha
  · intro e q hq
    simp only [St.setAnim] at hq
    split at hq
    · cases hq
    · exact i.recT e q hq

/-! ## Relations between two states -/

/-- What the operations on runs do not change, and that they only add to the log, no call of the animation
    function. -/
structure Base (S S' : St F) : Prop where
  now : S'.now = S.now
  env : S'.env = S.env
  order : S'.order = S.order
  items : S'.items = S.items
  next : S'.next = S.next
  inline : S'.inline = S.inline
  saved : S'.saved = S.saved
  user : S'.user = S.user
  log : ∃ L, S'.log = S.log ++ L ∧ ∀ e ∈ L, e.2.isAnim = false
  grow : Grow S.runs S'.runs

theorem Base.refl (S : St F) : Base S S :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], by simp, by simp⟩, Grow.refl _⟩

theorem Base.trans {S S' S'' : St F} (h : Base S S') (k : Base S' S'') : Base S S'' := by
  obtain ⟨L, hL, nL⟩ := h.log
  obtain ⟨M, hM, nM⟩ := k.log
  refine ⟨k.now.trans h.now, k.env.trans h.env, k.order.trans h.order, k.items.trans h.items,
    k.next.trans h.next, k.inline.trans h.inline, k.saved.trans h.saved, k.user.trans h.user,
    ⟨L ++ M, by rw [hM, hL, List.append_assoc], ?_⟩, h.grow.trans k.grow⟩
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact nL e he
  · exact nM e he

theorem base_setRun (S : St F) (r : Nat) (f : Run F → Run F) (h : ∀ x, S.runs[r]? = some x → Later x (f x)) :
    Base S (S.setRun r f) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], by simp [St.setRun], by simp⟩, grow_setRun S r f h⟩

theorem base_add (S : St F) (e : Log F) (h : e.isAnim = false) : Base S (S.add e) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[(S.now, e)], rfl, by simpa using h⟩, Grow.refl _⟩

theorem base_setLatest (S : St F) (el d : Nat) (b : Bool) (r : Option Nat) : Base S (S.setLatest el d b r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], by simp [St.setLatest], by simp⟩, Grow.refl _⟩

theorem base_setAnim (S : St F) (el : Nat) (r : Option Nat) : Base S (S.setAnim el r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], by simp [St.setAnim], by simp⟩, Grow.refl _⟩

theorem base_push (S : St F) (x : Run F) : Base S { S with runs := S.runs ++ [x] } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], by simp, by simp⟩, grow_push _ x⟩

/-- The runs of animations and the animation records are the same in both states. -/
structure Same (S S' : St F) : Prop where
  anims : S'.anims = S.anims
  runs : ∀ (r : Nat) (x : Run F), x.dir = none → (S'.runs[r]? = some x ↔ S.runs[r]? = some x)

theorem Same.refl (S : St F) : Same S S := ⟨rfl, fun _ _ _ => Iff.rfl⟩
theorem Same.trans {S S' S'' : St F} (h : Same S S') (k : Same S' S'') : Same S S'' :=
  ⟨k.anims.trans h.anims, fun r x d => (k.runs r x d).trans (h.runs r x d)⟩

/-- An operation on transitions: the invariant, and nothing about the animations changes. -/
def Trans (P : Prog F) (S S' : St F) : Prop := Inv P S' ∧ Base S S' ∧ Same S S'

theorem Trans.trans {S S' S'' : St F} (h : Trans P S S') (k : Trans P S' S'') : Trans P S S'' :=
  ⟨k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩

theorem Trans.refl {S : St F} (i : Inv P S) : Trans P S S := ⟨i, Base.refl S, Same.refl S⟩

/-- A list of operations. -/
theorem trans_foldl {α : Type} (f : St F → α → St F) (h : ∀ S a, Inv P S → Trans P S (f S a)) :
    ∀ (l : List α) (S : St F), Inv P S → Trans P S (l.foldl f S)
  | [], _, i => Trans.refl i
  | a :: l, S, i => (h S a i).trans (trans_foldl f h l (f S a) (h S a i).1)

theorem trans_setRun {S : St F} (i : Inv P S) (r : Nat) (f : Run F → Run F)
    (h : ∀ x, S.runs[r]? = some x → x.dir ≠ none ∧ Later x (f x)) : Trans P S (S.setRun r f) := by
  refine ⟨inv_setRun i r f (fun x e => (h x e).2) (fun x e d => absurd d (h x e).1),
    base_setRun S r f (fun x e => (h x e).2), rfl, ?_⟩
  intro q x hd
  rw [getElem?_setRun]
  cases hq : S.runs[q]? with
  | none => simp
  | some y =>
    simp only [Option.map_some, Option.some.injEq]
    by_cases c : r = q
    · subst c
      simp only [ite_true]
      constructor
      · intro e; exact absurd (((h y hq).2.dir).symm.trans (by rw [e]; exact hd)) (h y hq).1
      · intro e; exact absurd (e ▸ hd) (h y hq).1
    · simp only [c, ite_false]

theorem trans_add {S : St F} (i : Inv P S) (e : Log F) (n : e.isAnim = false)
    (h : LogOK P S.runs S.now e) : Trans P S (S.add e) :=
  ⟨inv_add i e h, base_add S e n, rfl, fun _ _ _ => Iff.rfl⟩

theorem trans_setLatest {S : St F} (i : Inv P S) (el d : Nat) (b : Bool) (r : Option Nat)
    (h : ∀ q, r = some q → ∃ y : Run F, S.runs[q]? = some y ∧ y.dir ≠ none) : Trans P S (S.setLatest el d b r) :=
  ⟨inv_setLatest i el d b r h, base_setLatest S el d b r, rfl, fun _ _ _ => Iff.rfl⟩

theorem trans_push {S : St F} (i : Inv P S) (x : Run F) (hd : x.dir ≠ none)
    (hc : ∀ q, x.cp = some q → ∃ y : Run F, S.runs[q]? = some y ∧ y.dir ≠ none) :
    Trans P S { S with runs := S.runs ++ [x] } := by
  refine ⟨inv_push i x hd hc, base_push S x, rfl, ?_⟩
  intro q y hy
  constructor
  · intro e
    by_cases c : q < S.runs.length
    · have e : (S.runs ++ [x])[q]? = some y := e
      rwa [List.getElem?_append_left c] at e
    · have e : (S.runs ++ [x])[q]? = some y := e
      rw [List.getElem?_append_right (by omega)] at e
      have := List.mem_of_getElem? e
      simp only [List.mem_singleton] at this
      exact absurd (this ▸ hy) hd
  · intro e
    change (S.runs ++ [x])[q]? = some y
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e

theorem later_abort (x : Run F) : Later x { x with aborted := true, styled := false } :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ => rfl⟩

theorem RunOK.abort {now : F} {x : Run F} (h : RunOK now x) :
    RunOK now { x with aborted := true, styled := false } :=
  ⟨h.intro, h.cp, h.active, h.delay, h.dur, h.req, h.wait, h.tm,
    fun t a e => ⟨rfl, (h.fin t a e).2⟩, fun _ => rfl, fun e => (by cases e), fun e => (by cases e)⟩

theorem inv_abortRun {S : St F} (i : Inv P S) (r : Nat) : Inv P (abortRun S r) :=
  inv_setRun i r _ (fun x _ => later_abort x) (fun x e d => (i.run r x e d).abort)

theorem trans_abortRun {S : St F} (i : Inv P S) (r : Nat)
    (h : ∃ y : Run F, S.runs[r]? = some y ∧ y.dir ≠ none) : Trans P S (abortRun S r) := by
  obtain ⟨y, hy, hd⟩ := h
  exact trans_setRun i r _ (fun x e => ⟨by rw [hy] at e; cases e; exact hd, later_abort x⟩)

theorem trans_abortOpt {S : St F} (i : Inv P S) (o : Option Nat)
    (h : ∀ r, o = some r → ∃ y : Run F, S.runs[r]? = some y ∧ y.dir ≠ none) : Trans P S (abortOpt S o) := by
  cases o with
  | none => exact Trans.refl i
  | some r => exact trans_abortRun i r (h r rfl)

/-- A transition run that exists stays one. -/
theorem Trans.tr {S S' : St F} (t : Trans P S S') {r : Nat}
    (h : ∃ y : Run F, S.runs[r]? = some y ∧ y.dir ≠ none) : ∃ y : Run F, S'.runs[r]? = some y ∧ y.dir ≠ none := by
  obtain ⟨y, hy, hd⟩ := h
  obtain ⟨z, hz, l⟩ := t.2.1.grow r y hy
  exact ⟨z, hz, by rw [l.dir]; exact hd⟩

/-! ## Runs of transitions -/

theorem trans_finishRun {S : St F} (i : Inv P S) (r : Nat)
    (h : ∃ y : Run F, S.runs[r]? = some y ∧ y.dir ≠ none) : Trans P S (finishRun S r) := by
  obtain ⟨x, hx, hd⟩ := h
  simp only [finishRun, hx]
  cases hp : x.phase with
  | wait due => exact Trans.refl i
  | fin tm a => exact Trans.refl i
  | play tm =>
    simp only
    have t1 : Trans P S (S.setRun r (fun x => { x with phase := .fin tm S.now })) := by
      refine trans_setRun i r _ (fun y e => ?_)
      rw [hx] at e; cases e
      refine ⟨hd, rfl, rfl, rfl, rfl, rfl, fun t e => ?_, fun e => e⟩
      simp only [Run.tm, hp] at e ⊢; exact e
    generalize S.setRun r (fun x => { x with phase := .fin tm S.now }) = S1 at t1 ⊢
    have r1 := t1.tr ⟨x, hx, hd⟩
    have t2 : Trans P S (if x.cfg.tick then S1.add (.tick r x.el x.target) else S1) := by
      split
      · refine t1.trans (trans_add t1.1 _ rfl ?_)
        obtain ⟨y, hy, hd'⟩ := r1
        exact ⟨y, hy, fun e => absurd e hd'⟩
      · exact t1
    generalize (if x.cfg.tick then S1.add (.tick r x.el x.target) else S1) = S2 at t2 ⊢
    split
    · exact t2
    · cases hd' : x.dir with
      | none => exact absurd hd' hd
      | some d =>
        simp only
        have t3 : Trans P S (S2.add (.event r x.el (if x.intro then "introend" else "outroend"))) :=
          t2.trans (trans_add t2.1 _ rfl (t2.tr ⟨x, hx, hd⟩))
        generalize S2.add (.event r x.el (if x.intro then "introend" else "outroend")) = S3 at t3 ⊢
        split
        · have t4 := t3.trans (trans_abortRun t3.1 r (t3.tr ⟨x, hx, hd⟩))
          exact t4.trans (trans_setLatest t4.1 _ _ _ _ (fun q e => by cases e))
        · exact t3

theorem trans_startRun {S : St F} (i : Inv P S) (r : Nat)
    (h : ∃ y : Run F, S.runs[r]? = some y ∧ y.dir ≠ none ∧ y.tm = none) : Trans P S (startRun S r) := by
  obtain ⟨x, hx, hd, hw⟩ := h
  simp only [startRun, hx]
  have t1 : Trans P S (if x.dir.isSome then
      S.add (.event r x.el (if x.intro then "introstart" else "outrostart")) else S) := by
    split
    · exact trans_add i _ rfl ⟨x, hx, hd⟩
    · exact Trans.refl i
  have e1 : (if x.dir.isSome then
      S.add (.event r x.el (if x.intro then "introstart" else "outrostart")) else S).runs = S.runs := by
    split <;> rfl
  generalize (if x.dir.isSome then
      S.add (.event r x.el (if x.intro then "introstart" else "outrostart")) else S) = S1 at t1 e1 ⊢
  generalize startsAt S1 x = t
  have t2 : Trans P S (abortOpt S1 x.cp) :=
    t1.trans (trans_abortOpt t1.1 x.cp (fun q e => t1.tr (i.cpT r x q hx e)))
  have w2 : ∀ y : Run F, (abortOpt S1 x.cp).runs[r]? = some y → y.dir ≠ none ∧ y.tm = none := by
    intro y e
    cases hc : x.cp with
    | none =>
      rw [hc] at e; simp only [abortOpt, e1, hx, Option.some.injEq] at e; rw [← e]; exact ⟨hd, hw⟩
    | some q =>
      rw [hc] at e
      simp only [abortOpt, abortRun, getElem?_setRun, e1, hx, Option.map_some, Option.some.injEq] at e
      rw [← e]; split <;> exact ⟨hd, hw⟩
  generalize abortOpt S1 x.cp = S2 at t2 w2 ⊢
  split
  · have t3 : Trans P S (S2.setRun r (fun y => { y with
        phase := .play (startTiming x.cfg x.target t S2.now), styled := y.cfg.css && !y.intro })) := by
      refine t2.trans (trans_setRun t2.1 r _ (fun y e => ⟨(w2 y e).1, rfl, rfl, rfl, rfl, rfl, ?_, fun h => h⟩))
      intro t' h; rw [(w2 y e).2] at h; cases h
    exact t3.trans (trans_finishRun t3.1 r (t3.tr ⟨x, hx, hd⟩))
  · refine t2.trans (trans_setRun t2.1 r _ (fun y e => ⟨(w2 y e).1, rfl, rfl, rfl, rfl, rfl, ?_, fun h => h⟩))
    intro t' h; rw [(w2 y e).2] at h; cases h

theorem trans_request {S : St F} (i : Inv P S) (el d : Nat) (c : Config F) (b : Bool) (cp : Option Nat)
    (h : ∀ q, cp = some q → ∃ y : Run F, S.runs[q]? = some y ∧ y.dir ≠ none) :
    Trans P S (request S el (some d) c b cp).1 ∧
      ∃ y : Run F, (request S el (some d) c b cp).1.runs[(request S el (some d) c b cp).2]? = some y ∧
        y.dir ≠ none := by
  have t1 : Trans P S (deactivate S cp) := by
    cases cp with
    | none => exact Trans.refl i
    | some q =>
      obtain ⟨y, hy, hd⟩ := h q rfl
      exact trans_setRun i q _ (fun x e => ⟨by rw [hy] at e; cases e; exact hd,
        rfl, rfl, rfl, rfl, rfl, fun _ e => e, fun e => e⟩)
  have l1 : (deactivate S cp).runs.length = S.runs.length := by
    cases cp <;> simp [deactivate, St.setRun]
  simp only [request]
  generalize (deactivate S cp) = S1 at t1 l1 ⊢
  have t2 := t1.trans (trans_push t1.1
    (⟨el, some d, b, c, cp, S1.now, .wait (S1.now + c.delay), c.immediate, true, false, false⟩ : Run F)
    (by simp) (fun q e => t1.tr (h q e)))
  have g2 : ({ S1 with runs := S1.runs ++
      [(⟨el, some d, b, c, cp, S1.now, .wait (S1.now + c.delay), c.immediate, true, false, false⟩ : Run F)] }
        : St F).runs[S.runs.length]? =
      some ⟨el, some d, b, c, cp, S1.now, .wait (S1.now + c.delay), c.immediate, true, false, false⟩ := by
    simp [← l1]
  split
  · have t3 := t2.trans (trans_startRun t2.1 S.runs.length ⟨_, g2, by simp, rfl⟩)
    exact ⟨t3, Trans.tr (trans_startRun t2.1 S.runs.length ⟨_, g2, by simp, rfl⟩) ⟨_, g2, by simp⟩⟩
  · exact ⟨t2, _, g2, by simp⟩

theorem trans_transitionIn {S : St F} (i : Inv P S) (el : Nat) (d : Nat × Dir F) :
    Trans P S (transitionIn S el d) := by
  simp only [transitionIn]
  split
  · exact trans_abortOpt i _ (fun q e => i.latT _ _ _ q e)
  · have t1 : Trans P S (if !d.2.isOut then abortOpt S (S.latest el d.1 true) else S) := by
      split
      · exact trans_abortOpt i _ (fun q e => i.latT _ _ _ q e)
      · exact Trans.refl i
    generalize (if !d.2.isOut then abortOpt S (S.latest el d.1 true) else S) = S1 at t1 ⊢
    obtain ⟨t2, hr⟩ := trans_request t1.1 el d.1 d.2.cfg true (S1.latest el d.1 false)
      (fun q e => t1.1.latT _ _ _ q e)
    exact t1.trans (t2.trans (trans_setLatest t2.1 _ _ _ _ (fun q e => by cases e; exact hr)))

theorem trans_transitionOut {S : St F} (i : Inv P S) (el : Nat) (d : Nat × Dir F) :
    Trans P S (transitionOut S el d).1 := by
  simp only [transitionOut]
  split
  · exact Trans.refl i
  · obtain ⟨t2, hr⟩ := trans_request i el d.1 d.2.cfg false (S.latest el d.1 true)
      (fun q e => i.latT _ _ _ q e)
    exact t2.trans (trans_setLatest t2.1 _ _ _ _ (fun q e => by cases e; exact hr))

theorem trans_intros {S : St F} (i : Inv P S) (el : Nat) : Trans P S (intros P S el) :=
  trans_foldl _ (fun _ d i => trans_transitionIn i el d) _ S i

theorem trans_outros {S : St F} (i : Inv P S) (el : Nat) : Trans P S (outros P S el).1 := by
  have : ∀ (l : List (Nat × Dir F)) (acc : St F × List Nat), Inv P acc.1 →
      Trans P acc.1 (l.foldl (fun acc d =>
        let (S, r) := transitionOut acc.1 el d
        (S, acc.2 ++ r)) acc).1 := by
    intro l
    induction l with
    | nil => intro acc i; exact Trans.refl i
    | cons d l ih =>
      intro acc i
      have t := trans_transitionOut i el d
      exact t.trans (ih _ t.1)
  exact this _ (S, []) i

end Pkg13Transitions10
end SvelteRender
