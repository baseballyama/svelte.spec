/-
  Annex D.1, package 05-derived-effects-04: the primitive changes of the machine as a relation (`Mic`), with the
  condition under which `go` performs each of them.

  Clause references: those of `Pkg05DerivedEffects04Machine.lean`.
-/
import SvelteReactivity.Pkg05DerivedEffects04Machine

namespace SvelteReactivity.Pkg05DerivedEffects04

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type}

/-- The events that a primitive change without another effect on the state records. -/
def plain : Ev V → Bool
  | .say _ | .inert _ | .evald _ | .stop _ | .failed _ | .destroying _ | .rerun _ | .renew _
  | .out _ => true
  | .ended _ _ t => !t
  | _ => false

/-- The effect of a run. -/
def Rx.eff? : Rx → Option Nat
  | .eff e => some e
  | .der _ => none

/-- The effects whose functions are running, innermost first. -/
def running (st : St V) : List Nat := st.runs.filterMap (fun F => F.rx.eff?)

/-- Why the function of effect `e` may be called: it has not run yet; it is suspended and its derived is being
  connected; or, in a flush (`1 ≤ lv`) and outside every other run, it has dependencies. -/
def MayRun (lv : Nat) (st : St V) (e : Nat) : Prop :=
  (st.effs e).pending = true ∨ ((st.effs e).susp = true ∧ ∃ d, d ∈ st.recs ∧ (st.effs e).maker = some d) ∨
  (1 ≤ lv ∧ (st.effs e).deps ≠ [] ∧ st.runs = [] ∧ (st.effs e).pending = false)

/-- One primitive change, with its condition. `lv` says what performs it: 0 for code (the functions of programs and
  everything they cause), 1 for what a flush does with one effect, 2 for its traversal, 3 for its rounds. -/
inductive Mic (cf : Cfg V) (lv : Nat) (st : St V) : St V → Prop where
  | note (e : Ev V) (h : plain e = true) : Mic cf lv st (st.emit e)
  | setSrc (i : Nat) (v : V) : Mic cf lv st (setSrc i v st)
  | newSrc (tr : Bool) (v : V) : Mic cf lv st (newSrc tr v st)
  | newDer (tr : Bool) (fn : Prog V) (ae : Option Nat) : Mic cf lv st (newDer tr fn ae st)
  | newEff (kind : EKind) (fn : Prog V) (c : Ctx) (h : validate (V := V) c kind = none) : Mic cf lv st (newEff kind fn c st)
  | attach (p : Option Nat) (e : Nat) (h : e < st.ne) : Mic cf lv st (attach p e st)
  | track (s : Sig) : Mic cf lv st (track s st)
  | stamp (s : Sig) : Mic cf lv st (stampS s (st.curVer s) st)
  | beginD (d : Nat) (h : (st.ders d).owned = []) : Mic cf lv st (beginD d st)
  | beginE (e : Nat) (h : MayRun lv st e) (hd : (st.effs e).dead = false) (ht : (st.effs e).td = none) :
      Mic cf lv st (beginE e st)
  | commitE (e : Nat) (F : Run) (rest : List Run) (h : st.runs = F :: rest) (hx : F.rx = .eff e)
      (hc : F.done = false) : Mic cf lv st (commitE e F st)
  | commitD (d : Nat) (F : Run) (rest : List Run) (h : st.runs = F :: rest) (hx : F.rx = .der d) :
      Mic cf lv st (commitD d F st)
  | popRun : Mic cf lv st (popRun st)
  | setVal (d : Nat) (r : Except (Err V) V) (h : d < st.nd) : Mic cf lv st (setVal cf d r st)
  | addReact (rx : Rx) (s : Sig) : Mic cf lv st (addReact rx s st)
  | delReact (rx : Rx) (k : Nat) : Mic cf lv st (delReact rx k st)
  | disconnect (k : Nat) : Mic cf lv st (disconnect k st)
  | connect (d : Nat) : Mic cf lv st (connect d st)
  | beginRec (d : Nat) : Mic cf lv st (beginRec d st)
  | endRec : Mic cf lv st (endRec st)
  | takeTd (e : Nat) (h : 1 ≤ lv) (ht : (st.effs e).td.isSome = true) : Mic cf lv st (takeTd e st)
  | takeTdDead (e : Nat) (ht : (st.effs e).td.isSome = true) (hy : Ev.destroying e ∈ st.log) : Mic cf lv st (takeTdDead e st)
  | setTd (e : Nat) (F : Run) (rest : List Run) (p : Prog V) (h : st.runs = F :: rest) (hx : F.rx = .eff e)
      (hd : (st.effs e).dead = false) : Mic cf lv st (setTd e F.id p st)
  | endDead (e : Nat) (F : Run) (rest : List Run) (h : st.runs = F :: rest) (hx : F.rx = .eff e)
      (hd : (st.effs e).dead = true) : Mic cf lv st (endDead e F.id st)
  | suspE (e : Nat) (ht : (st.effs e).td.isSome = true) : Mic cf lv st (suspE e st)
  | clearKids (e : Nat) : Mic cf lv st (clearKids e st)
  | detach (e : Nat) : Mic cf lv st (detach e st)
  | clearDeps (e : Nat) (hy : Ev.destroying e ∈ st.log) : Mic cf lv st (clearDeps e st)
  | markDead (e : Nat) (ht : (st.effs e).td = none) (hy : (st.effs e).dead = false → Ev.destroying e ∈ st.log)
      (hr : (st.effs e).kind = .root → (st.effs e).dead = false → Ev.stop e ∈ st.log ∨ Ev.failed e ∈ st.log) :
      Mic cf lv st (markDead e st)
  | popOwned (d e : Nat) (h : (st.effs e).dead = true) : Mic cf lv st (popOwned d e st)
  | beginRound (h : 3 ≤ lv) : Mic cf lv st (beginRound st)
  | endTrav (h : 3 ≤ lv) : Mic cf lv st (endTrav st)
  | reach (e : Nat) (h : 2 ≤ lv) : Mic cf lv st (reach e st)

/-- A sequence of primitive changes. -/
inductive Steps (cf : Cfg V) (lv : Nat) (st : St V) : St V → Prop where
  | refl : Steps cf lv st st
  | snoc {a b : St V} (h : Steps cf lv st a) (m : Mic cf lv a b) : Steps cf lv st b

variable {cf : Cfg V} {lv : Nat}

theorem Mic.one {a b : St V} (m : Mic cf lv a b) : Steps cf lv a b := .snoc .refl m

theorem Steps.trans {a b c : St V} (h1 : Steps cf lv a b) (h2 : Steps cf lv b c) : Steps cf lv a c := by
  induction h2 with
  | refl => exact h1
  | snoc _ m ih => exact .snoc ih m

theorem Mic.mono {l l' : Nat} (hl : l ≤ l') {a b : St V} (m : Mic cf l a b) : Mic cf l' a b := by
  cases m
  case beginE e h hd ht =>
    refine .beginE e ?_ hd ht
    rcases h with h | h | ⟨h, h'⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨by omega, h'⟩)
  all_goals (constructor <;> first | assumption | omega)

theorem Steps.mono {l l' : Nat} (hl : l ≤ l') {a b : St V} (h : Steps cf l a b) : Steps cf l' a b := by
  induction h with
  | refl => exact .refl
  | snoc _ m ih => exact .snoc ih (m.mono hl)

/-- A property that every primitive change keeps holds after a sequence of them. -/
theorem Steps.keep {P : St V → Prop} (hP : ∀ a b, Mic cf lv a b → P a → P b) {a b : St V}
    (h : Steps cf lv a b) (ha : P a) : P b := by
  induction h with
  | refl => exact ha
  | snoc _ m ih => exact hP _ _ m ih

/-! ### The log -/

/-- Whether effect `e` has a teardown function that was not called yet, according to a log: the last run that
  returned one was not followed by the call. -/
def owes (log : List (Ev V)) (e : Nat) : Bool :=
  log.foldl (fun b x => match x with
    | .ended e' _ true => if e' = e then true else b
    | .td e' => if e' = e then false else b
    | _ => b) false

theorem owes_snoc (log : List (Ev V)) (x : Ev V) (e : Nat) : owes (log ++ [x]) e = match x with
    | .ended e' _ true => if e' = e then true else owes log e
    | .td e' => if e' = e then false else owes log e
    | _ => owes log e := by
  unfold owes; rw [List.foldl_append]; rfl

/-- **The requirement effect.owned-derived for a log**: whenever the function of derived `d` is called, every effect
  that an earlier evaluation of `d` created, other than a root effect, is destroyed, and no teardown function of it
  is left to call. -/
def OwnedGone (log : List (Ev V)) : Prop :=
  ∀ pre d r post, log = pre ++ Ev.eval d r :: post →
    ∀ e k p, Ev.made e k (some d) p ∈ pre → k ≠ .root → Ev.dead e ∈ pre ∧ owes pre e = false

theorem snoc_split {α : Type} {l : List α} {x y : α} {pre post : List α} (h : l ++ [x] = pre ++ y :: post) :
    (post = [] ∧ pre = l ∧ y = x) ∨ ∃ post', l = pre ++ y :: post' := by
  rcases List.eq_nil_or_concat post with rfl | ⟨p', z, rfl⟩
  · have := List.append_inj' h rfl
    exact .inl ⟨rfl, this.1.symm, by simpa using this.2.symm⟩
  · refine .inr ⟨p', ?_⟩
    have h' : l ++ [x] = (pre ++ y :: p') ++ [z] := by simpa using h
    exact (List.append_inj' h' rfl).1

theorem OwnedGone.snoc {log : List (Ev V)} (h : OwnedGone log) {x : Ev V}
    (hx : ∀ d r, x = Ev.eval d r → ∀ e k p, Ev.made e k (some d) p ∈ log → k ≠ .root →
      Ev.dead e ∈ log ∧ owes log e = false) : OwnedGone (log ++ [x]) := by
  intro pre d r post heq
  rcases snoc_split heq with ⟨_, rfl, h2⟩ | ⟨post', h2⟩
  · exact hx d r h2.symm
  · exact h pre d r post' h2

end SvelteReactivity.Pkg05DerivedEffects04
