/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-05": elements stay when only handlers change
  (renderer.event.handler-update), and calls of listeners have a result.

  `handler_update` is about an element that is mounted before and after an update. It would also hold if an
  update with a new handler destroyed the element and created another one, with a new listener. `same_kept`
  excludes this: when the new trees have, place by place, the same keys, kinds, names and start tags as the
  mounted ones (`sameL`, which does not look at handlers, attribute values, texts), no element is
  created or destroyed, and no listener call at all is made for the event attributes of elements without a spread.

  `execP_mono`, `callL_some`, `execP_plain`: the bound of nested calls in `callL` only cuts off calls that need
  more of them, so the hypothesis that a call has a result, in `event_called` and `on_called`, says that the
  handler ends.
-/
import SvelteElements.Pkg22CustomRenderers05Reqs

namespace SvelteElements.Pkg22CustomRenderers05

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteElements (NewKind Rd place)
open SvelteElements.Pkg22CustomRenderers03
open SvelteElements.Pkg22CustomRenderers04

set_option autoImplicit false

variable {V : Type} (c : CfgE V)

/-! ## The same trees up to handlers and values -/

/-- The children of a node. -/
def kidsOf {P : Type} : T V P → List (T V P)
  | .elem _ _ _ _ cs => cs
  | _ => []

mutual
/-- Whether a mounted node and a new one, and their children place by place, have the same key, kind, name and
    start tag. Handlers, values of attributes and texts can differ. -/
def sameT : M V → T V (Evs V) → Bool
  | .text k a s, t => compatE c (.text k a s) t
  | .comment k a m d, t => compatE c (.comment k a m d) t
  | .elem k a n as cs, t => compatE c (.elem k a n as cs) t && sameL cs (kidsOf t)
/-- `sameT` for lists of the same length. -/
def sameL : List (M V) → List (T V (Evs V)) → Bool
  | [], [] => true
  | o :: os, t :: ts => sameT o t && sameL os ts
  | _, _ => false
end

variable {c}

theorem sameT_compat {o : M V} {t : T V (Evs V)} (h : sameT c o t = true) : compatE c o t = true := by
  cases o with
  | text | comment => unfold sameT at h; exact h
  | elem => unfold sameT at h; exact (Bool.and_eq_true_iff.mp h).1

/-- A step that is about a node, or that updates an element which was mounted. -/
def Keeps (s : Step V) : Prop := ∀ r e, s = .el r e → ∃ x st ev, e = .upd x st ev

theorem keeps_node (r : Rd) (a : Call V) : Keeps (Step.node r a) := by intro _ _ h; cases h

mutual
/-- An update with the same tree keeps every element of a node, … -/
theorem upT_kept (r : Rd) (p : Nat) (o : M V) (t : T V (Evs V)) (len : Nat) (h : sameT c o t = true) :
    (elts r (upT c r p (some o) t len).lay).map (·.x) = (elts r o).map (·.x) ∧
      ∀ s ∈ (upT c r p (some o) t len).steps, Keeps s := by
  have hc := sameT_compat h
  cases t with
  | text k ev s =>
    cases o with
    | text k0 a s0 =>
      refine ⟨by simp [upT, elts], fun q hq => ?_⟩
      simp only [upT] at hq
      split at hq <;> simp at hq
      · subst hq; exact keeps_node _ _
      · rcases hq with rfl | rfl <;> exact keeps_node _ _
    | comment => simp [compatE, compat, shell] at hc
    | elem => simp [compatE, compat, shell] at hc
  | comment k ev m d =>
    cases o with
    | comment k0 a m0 d0 =>
      refine ⟨by simp [upT, elts], fun q hq => ?_⟩
      simp only [upT, List.mem_singleton] at hq
      subst hq; exact keeps_node _ _
    | text => simp [compatE, compat, shell] at hc
    | elem => simp [compatE, compat, shell] at hc
  | elem k ev n as cs =>
    cases o with
    | text => simp [compatE, compat, shell] at hc
    | comment => simp [compatE, compat, shell] at hc
    | elem k0 a n0 as0 cs0 =>
      simp only [compatE, compat, shell, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨_, rfl⟩, _⟩ := hc
      unfold sameT at h
      obtain ⟨h1, h2⟩ := upL_kept (under r n0) a.1 cs0 cs len (Bool.and_eq_true_iff.mp h).2
      refine ⟨by simp only [upT, elts, List.map_cons, h1], fun q hq => ?_⟩
      simp only [upT, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hq
      rcases hq with ⟨b, _, rfl⟩ | rfl | hq | rfl
      · exact keeps_node _ _
      · intro _ _ h; cases h; exact ⟨_, _, _, rfl⟩
      · exact h2 q hq
      · exact keeps_node _ _
/-- … and of a list. -/
theorem upL_kept (r : Rd) (p : Nat) (os : List (M V)) (ts : List (T V (Evs V))) (len : Nat) (h : sameL c os ts = true) :
    (eltsL r (upL c r p os ts len).lay).map (·.x) = (eltsL r os).map (·.x) ∧ ∀ s ∈ (upL c r p os ts len).steps, Keeps s := by
  cases ts with
  | nil =>
    cases os with
    | nil => exact ⟨by simp [upL, eltsL], by simp [upL]⟩
    | cons => unfold sameL at h; cases h
  | cons t ts =>
    cases os with
    | nil => unfold sameL at h; cases h
    | cons o os =>
      unfold sameL at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      have hp : pickE c t (o :: os) = (some o, os) := by unfold pickE; simp only [sameT_compat h1, ite_true]
      obtain ⟨a1, a2⟩ := upT_kept r p o t len h1
      obtain ⟨b1, b2⟩ := upL_kept r p os ts (upT c r p (some o) t len).len h2
      refine ⟨by simp only [upL, hp, eltsL, List.map_append, a1, b1], fun s hs => ?_⟩
      simp only [upL, hp, List.mem_append] at hs
      exact hs.elim (a2 s) (b2 s)
end

/-- **New handlers keep the elements and their listeners** (renderer.event.handler-update): when an update shows
    trees that have the keys, kinds, names and start tags of the mounted ones, whatever the handlers are now,

    * the mounted elements are the same ones as before, in the same order;
    * the update makes a call of `addEventListener` or `removeEventListener` for an event attribute only for
      elements with a spread attribute. -/
theorem same_kept {r : Rd} {p len : Nat} {is : List (Inp V)} {ts : List (T V (Evs V))}
    (h : sameL c (runR c r p len is).lay ts = true) :
    (eltsL r (runR c r p len (is ++ [.show ts])).lay).map (·.x) = (eltsL r (runR c r p len is).lay).map (·.x) ∧
      ∀ q a, (q, Cl.lis a) ∈ callsOf c (updSteps c r p (runR c r p len is) ts) → a.isAttr = true →
        ∃ e ∈ eltsL r (runR c r p len is).lay, e.x = a.x ∧ e.r = q ∧ e.st.src.merged = true := by
  obtain ⟨h1, h2⟩ := upL_kept r p (runR c r p len is).lay ts (runR c r p len is).len h
  refine ⟨by rw [runR_snoc]; exact h1, fun q a ha hb => ?_⟩
  obtain ⟨s, hs, ha⟩ := List.mem_flatMap.mp ha
  cases s with
  | node r' b => simp [Step.calls] at ha
  | el r' e =>
    obtain ⟨x, st, ev, rfl⟩ := h2 _ hs r' e rfl
    have E := upL_evo (c := c) r p (runR c r p len is).lay ts (runR c r p len is).len
    have hin : (⟨r', x, st⟩ : El V) ∈ eltsL r (runR c r p len is).lay :=
      E.bef.mem_iff.mp (List.mem_filterMap.mpr ⟨_, hs, rfl⟩)
    obtain ⟨d, hd, he⟩ := List.mem_map.mp ha
    cases he
    have hx : x = a.x := by simpa [subj] using ops_x (c := c) (.upd x st ev) a hd
    refine ⟨_, hin, hx, rfl, ?_⟩
    cases hm : st.src.merged with
    | true => rfl
    | false =>
      have hat := (late_life ((run_life (c := c) r p len is).alive _ hin) hm).2
      have h3 := (late_upd (c := c) (x := x) (E.good _ hs) hm hat).2.2.1
      have : a ∈ ((elUpd c x st ev).1).filter LOp.isAttr := List.mem_filter.mpr ⟨hd, hb⟩
      rw [h3] at this; cases this

/-! ## Calls of listeners have a result -/

variable (C : RCtx V) (F : Fns V)

theorem runP_mono {sub sub' : Option (Prg V → World V → Option (World V × Except (Err V) V))}
    (hs : ∀ f, sub = some f → ∃ f', sub' = some f' ∧ ∀ p w q, f p w = some q → f' p w = some q) :
    ∀ p w q, runP C F sub p w = some q → runP C F sub' p w = some q := by
  intro p
  induction p with
  | ret v => intro w q h; exact h
  | throw e => intro w q h; exact h
  | read s k ih => intro w q h; exact ih _ _ _ h
  | write s v k ih =>
    intro w q h
    rw [runP] at h ⊢
    split at h
    · exact h
    · exact ih _ _ h
  | tracking k ih => intro w q h; exact ih _ _ _ h
  | effect k ih =>
    intro w q h
    rw [runP] at h ⊢
    split at h
    · exact h
    · exact ih _ _ h
  | fire h' this args k ih =>
    intro w q h
    cases sub with
    | none => cases h
    | some f =>
      obtain ⟨f', rfl, hf⟩ := hs f rfl
      rw [runP] at h ⊢
      cases h1 : f (enter C F h' this args).2 { w.quiet with log := w.log ++ (enter C F h' this args).1 } with
      | none => rw [h1] at h; cases h
      | some q1 =>
        rw [h1] at h
        rw [hf _ _ _ h1]
        exact ih _ _ _ h

/-- A larger bound of nested calls gives the same result. -/
theorem execP_succ : ∀ (n : Nat) (p : Prg V) (w : World V) (q : World V × Except (Err V) V),
    execP C F n p w = some q → execP C F (n + 1) p w = some q
  | 0 => runP_mono C F (by rintro f ⟨⟩)
  | n + 1 => runP_mono C F (by rintro f ⟨⟩; exact ⟨_, rfl, execP_succ n⟩)

theorem execP_mono {n m : Nat} (hm : n ≤ m) {p : Prg V} {w : World V} {q : World V × Except (Err V) V}
    (h : execP C F n p w = some q) : execP C F m p w = some q := by
  induction hm with
  | refl => exact h
  | step _ ih => exact execP_succ C F _ _ _ _ ih

/-- Code that does not call listeners itself. -/
inductive Prg.Plain : Prg V → Prop where
  | ret (v : V) : Plain (.ret v)
  | throw (e : Err V) : Plain (.throw e)
  | read (s : Nat) {k : V → Prg V} (h : ∀ v, Plain (k v)) : Plain (.read s k)
  | write (s : Nat) (v : V) {k : Prg V} (h : Plain k) : Plain (.write s v k)
  | tracking {k : Bool → Prg V} (h : ∀ b, Plain (k b)) : Plain (.tracking k)
  | effect {k : Prg V} (h : Plain k) : Plain (.effect k)

/-- Such code has a result for every bound. -/
theorem execP_plain (n : Nat) {p : Prg V} (h : p.Plain) (w : World V) : ∃ q, execP C F n p w = some q := by
  have key : ∀ sub, ∃ q, runP C F sub p w = some q := by
    intro sub
    induction h generalizing w with
    | ret v => exact ⟨_, rfl⟩
    | throw e => exact ⟨_, rfl⟩
    | read s _ ih => exact ih _ _
    | write s v _ ih =>
      rw [runP]
      split
      · exact ⟨_, rfl⟩
      · exact ih _
    | tracking _ ih => exact ih _ _
    | effect _ ih =>
      rw [runP]
      split
      · exact ⟨_, rfl⟩
      · exact ih _
  cases n <;> exact key _

/-- **A call of a listener has a result** exactly when the body of its handler has one (renderer.event.arguments):
    the hypotheses `callL … = some …` of `event_called` and `on_called` exclude only handlers that do not end. -/
theorem callL_some (n : Nat) {st : ElSt V} {l : Lis} {h : Hd V} (hl : handlerOf st l = some h) (this : V) (args : List V)
    (w : World V) :
    (∃ q, callL C F (n + 1) st l this args w = some q) ↔
      ∃ q, execP C F n (enter C F h this args).2 { w.quiet with log := w.log ++ (enter C F h this args).1 } = some q := by
  unfold callL
  rw [hl]
  dsimp only
  rw [callH_eq]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨q', h1, _⟩ := Option.map_eq_some_iff.mp hq
    exact ⟨q', h1⟩
  · rintro ⟨q, hq⟩
    rw [hq]; exact ⟨_, rfl⟩

/-- In particular when no handler calls a listener itself: one level is enough. -/
theorem callL_plain (hF : ∀ v this args, (F.body v this args).Plain) (n : Nat) {st : ElSt V} {l : Lis} {h : Hd V}
    (hl : handlerOf st l = some h) (this : V) (args : List V) (w : World V) :
    ∃ q, callL C F (n + 1) st l this args w = some q := by
  refine (callL_some C F n hl this args w).mpr (execP_plain C F n ?_ _)
  unfold enter
  split
  · exact .throw _
  · split
    · exact .ret _
    · exact hF _ _ _

end SvelteElements.Pkg22CustomRenderers05
