/-
  Annex D.6 (SvelteRender), work package 16-special-elements-11: outside async mode, the `pending` properties
  of a template make no difference (svelte-boundary.pending-sync).

  `nop` removes the `pending` properties. `run_nop`: without async mode, the run of the template without them is the run
  of the template, up to the templates that the instance keeps: the same state, with the same evaluated
  deriveds and the same events, the same outcomes, and the same document (`dom_nop`).
-/
import SvelteRender.Pkg16SpecialElements11

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg16SpecialElements11

variable {V X : Type}

mutual
/-- The template without the `pending` properties of its boundaries. -/
def nop : Cm V X → Cm V X
  | .lit s => .lit s
  | .err => .err
  | .text e => .text e
  | .wait => .wait
  | .elem t on cs => .elem t on (nopL cs)
  | .ife e a b => .ife e (nopL a) (nopL b)
  | .comp ds cs => .comp ds (nopL cs)
  | .snip n cs => .snip n (nopL cs)
  | .bnd o f ftbl _ _ cs => .bnd o f (nopL ftbl) (fun _ => .nullish) [] (nopL cs)
def nopL : List (Cm V X) → List (Cm V X)
  | [] => []
  | c :: cs => nop c :: nopL cs
end

mutual
/-- The instance with the templates that it keeps replaced by those without `pending` properties. -/
def nopI : Inst V X → Inst V X
  | .none => .none
  | .lit id s => .lit id s
  | .err id x => .err id x
  | .text id e seen v => .text id e seen v
  | .wait => .wait
  | .elem id t on ks => .elem id t on (nopIL ks)
  | .ife e seen c a b ev ks => .ife e seen c (nopL a) (nopL b) ev (nopIL ks)
  | .comp its ks => .comp its (nopIL ks)
  | .bnd b ftbl m main alt => .bnd b (nopL ftbl) m (nopIL main) (nopIL alt)
def nopIL : List (Inst V X) → List (Inst V X)
  | [] => []
  | i :: is => nopI i :: nopIL is
end

theorem lookup_nop (n : String) (cs : List (Cm V X)) : lookup n (nopL cs) = nopL (lookup n cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp only [nopL, nop, lookup, ih]
    split <;> rfl

variable [Vals V] (cfg : Cfg V X) (h : cfg.async = false) (env : Env V)
include h

mutual
/-- Instantiation without the `pending` properties. -/
theorem mkN_nop : ∀ (c : Cm V X) (ds : List (D V X)) (S : List (B V)) (ev : Option X) (s : St V X),
    mkN cfg env (nop c) ds S ev s = ((mkN cfg env c ds S ev s).1, (mkN cfg env c ds S ev s).2.map nopI)
  | .lit t, _, _, _, s => rfl
  | .err, _, _, some x, s => rfl
  | .err, _, _, none, s => rfl
  | .wait, _, _, _, s => rfl
  | .snip _ _, _, _, _, s => rfl
  | .text e, ds, S, _, s => by
    simp only [nop, mkN]
    rcases runR env .text ds S e s with ⟨s1, r⟩
    cases r <;> rfl
  | .elem t on cs, ds, S, ev, s => by
    simp only [nop, mkN, mkL_nop cs]
    rcases mkL cfg env cs ds S ev { s with nid := s.nid + 1 } with ⟨s1, r⟩
    cases r <;> rfl
  | .ife e a b, ds, S, ev, s => by
    simp only [nop, mkN, mkL_nop a, mkL_nop b]
    rcases runR env .block ds S e s with ⟨s1, r⟩
    cases r with
    | error e => rfl
    | ok r =>
      obtain ⟨v, seen⟩ := r
      dsimp only
      cases cfg.truthy v with
      | true =>
        dsimp only
        rcases mkL cfg env a ds S ev s1 with ⟨s2, r⟩
        cases r <;> rfl
      | false =>
        dsimp only
        rcases mkL cfg env b ds S ev s1 with ⟨s2, r⟩
        cases r <;> rfl
  | .comp dl cs, ds, S, ev, s => by
    simp only [nop, mkN, mkL_nop cs]
    rcases mkS env S dl ds s with ⟨s1, r⟩
    cases r with
    | error e => rfl
    | ok r =>
      obtain ⟨is, ds'⟩ := r
      dsimp only
      rcases mkL cfg env cs ds' S ev s1 with ⟨s2, r⟩
      cases r <;> rfl
  | .bnd o f ftbl pu pt cs, ds, S, ev, s => by
    simp only [nop, mkN, mkL_nop cs, mkB, h, Bool.false_and]
    rcases mkL cfg env cs ds (⟨s.nb, o, f⟩ :: S) ev { s with nb := s.nb + 1 } with ⟨s1, r⟩
    cases r with
    | ok main => rfl
    | error e =>
      dsimp only [Except.map]
      cases catches env ⟨s.nb, o, f⟩ S.length e <;> rfl
theorem mkL_nop : ∀ (cs : List (Cm V X)) (ds : List (D V X)) (S : List (B V)) (ev : Option X) (s : St V X),
    mkL cfg env (nopL cs) ds S ev s = ((mkL cfg env cs ds S ev s).1, (mkL cfg env cs ds S ev s).2.map nopIL)
  | [], _, _, _, s => rfl
  | c :: cs, ds, S, ev, s => by
    simp only [nopL, mkL, mkN_nop c, mkL_nop cs]
    rcases mkN cfg env c ds S ev s with ⟨s1, r⟩
    cases r with
    | error e => rfl
    | ok i =>
      dsimp only [Except.map]
      rcases mkL cfg env cs ds S ev s1 with ⟨s2, r⟩
      cases r <;> rfl
end

omit [Vals V] h in
theorem guardB_nop (b : B V) (ftbl : List (Cm V X)) (n : Nat) (i : Inst V X) (s : St V X) (e : Option (Exn X)) :
    guardB env b (nopL ftbl) n (nopI i, s, e) = (nopI (guardB env b ftbl n (i, s, e)).1, (guardB env b ftbl n (i, s, e)).2) := by
  unfold guardB
  cases e with
  | none => rfl
  | some e =>
    dsimp only
    cases catches env b n e <;> rfl

theorem failB_nop (b : B V) (ftbl : List (Cm V X)) (x : X) (f : PV) (main alt : List (Inst V X)) (ds : List (D V X)) (S : List (B V))
    (s : St V X) : failB cfg env b (nopL ftbl) x f (nopIL main) (nopIL alt) ds S s =
      (nopI (failB cfg env b ftbl x f main alt ds S s).1, (failB cfg env b ftbl x f main alt ds S s).2) := by
  unfold failB
  rcases callOnerror cfg env b x S s with ⟨s1, r⟩
  cases r with
  | some e => rfl
  | none =>
    cases f with
    | nullish | falsy | junk => rfl
    | fn n =>
      simp only [lookup_nop, mkL_nop cfg h env]
      rcases mkL cfg env (lookup n ftbl) ds S (some x) s1 with ⟨s2, r⟩
      cases r <;> rfl

mutual
/-- A walk without the `pending` properties. -/
theorem stepN_nop (p : Phase) : ∀ (i : Inst V X) (ds : List (D V X)) (S : List (B V)) (s : St V X),
    stepN cfg env p (nopI i) ds S s = (nopI (stepN cfg env p i ds S s).1, (stepN cfg env p i ds S s).2)
  | .none, _, _, s | .lit _ _, _, _, s | .err _ _, _, _, s | .wait, _, _, s => rfl
  | .text id e seen v, ds, S, s => by
    simp only [nopI, stepN]
    split
    · rcases react env .text ds S e (some seen) s with ⟨s1, r⟩
      rcases r with e | (_ | ⟨v, seen⟩) <;> rfl
    · rfl
  | .elem id t on ks, ds, S, s => by
    simp only [nopI, stepN, stepL_nop p ks]
    rcases handlerAt env p id on ds s with ⟨s1, r⟩
    cases r <;> rfl
  | .ife e seen c a b ev ks, ds, S, s => by
    simp only [nopI, stepN, stepL_nop p ks]
    rcases (if p = .render then react env .block ds S e (some seen) s else (s, .ok none)) with ⟨s1, r⟩
    rcases r with e | (_ | ⟨v, seen'⟩)
    · rfl
    · rfl
    · dsimp only
      split
      · rfl
      · have : (if cfg.truthy v = true then nopL a else nopL b) = nopL (if cfg.truthy v = true then a else b) := by
          split <;> rfl
        rw [this, mkL_nop cfg h env]
        rcases mkL cfg env (if cfg.truthy v = true then a else b) ds S ev s1 with ⟨s2, r⟩
        cases r <;> rfl
  | .comp its ks, ds, S, s => by
    simp only [nopI, stepN, stepL_nop p ks]
    split
    · rcases stepL cfg env p ks (scopeOf S its ds) S s with ⟨ks', s1, r⟩
      cases r <;> rfl
    · rcases stepS env p S its ds s with ⟨its', s1, r⟩
      cases r <;> rfl
  | .bnd b ftbl m main alt, ds, S, s => by
    simp only [nopI, stepN]
    cases m with
    | content =>
      dsimp only
      rw [stepL_nop p main]
      exact guardB_nop env b ftbl S.length (.bnd b ftbl .content (stepL cfg env p main ds (b :: S) s).1 alt) _ _
    | failed x =>
      dsimp only
      rw [stepL_nop p alt]
      exact guardB_nop env b ftbl S.length (.bnd b ftbl (.failed x) main (stepL cfg env p alt ds (b :: S) s).1) _ _
    | hold x f =>
      dsimp only
      split
      · exact failB_nop cfg h env ..
      · rfl
    | pending =>
      dsimp only
      have : (if p = .effects then (nopIL main, s, none) else stepL cfg env p (nopIL main) ds (b :: S) s) =
          (nopIL (if p = .effects then (main, s, none) else stepL cfg env p main ds (b :: S) s).1,
            (if p = .effects then (main, s, none) else stepL cfg env p main ds (b :: S) s).2) := by
        split
        · rfl
        · exact stepL_nop p main ..
      rw [this]
      rcases (if p = .effects then (main, s, none) else stepL cfg env p main ds (b :: S) s) with ⟨main', s1, r⟩
      cases r with
      | some e => exact guardB_nop env b ftbl S.length (.bnd b ftbl .pending main' alt) _ _
      | none =>
        dsimp only
        rw [stepL_nop p alt]
        rfl
theorem stepL_nop (p : Phase) : ∀ (is : List (Inst V X)) (ds : List (D V X)) (S : List (B V)) (s : St V X),
    stepL cfg env p (nopIL is) ds S s = (nopIL (stepL cfg env p is ds S s).1, (stepL cfg env p is ds S s).2)
  | [], _, _, s => rfl
  | i :: is, ds, S, s => by
    simp only [nopIL, stepL, stepN_nop p i, stepL_nop p is]
    rcases stepN cfg env p i ds S s with ⟨i', s1, r⟩
    cases r <;> rfl
end

theorem settle_nop (n : Nat) (k : List (Inst V X)) (s : St V X) :
    settle cfg env n (nopIL k) s = (nopIL (settle cfg env n k s).1, (settle cfg env n k s).2) := by
  induction n generalizing k s with
  | zero => rfl
  | succ n ih =>
    simp only [settle, stepL_nop cfg h env]
    cases s.tasks with
    | cons t ts =>
      dsimp only
      rcases stepL cfg env (.task t) k [] [] { s with tasks := ts } with ⟨k1, s1, r⟩
      cases r with
      | some e => rfl
      | none => exact ih k1 s1
    | nil =>
      dsimp only
      rcases stepL cfg env .render k [] [] s with ⟨k1, s1, r⟩
      cases r with
      | some e => rfl
      | none =>
        dsimp only
        rw [stepL_nop cfg h env]
        rcases stepL cfg env .effects k1 [] [] s1 with ⟨k2, s2, r⟩
        cases r with
        | some e => rfl
        | none =>
          dsimp only
          split
          · rfl
          · exact ih k2 s2

omit h in
/-- The page with the templates that the instance keeps replaced by those without `pending` properties. -/
def Page.nop (p : Page V X) : Page V X := { p with kids := nopIL p.kids }

theorem mount_nop (n : Nat) (cs : List (Cm V X)) : mount cfg env n (nopL cs) = (mount cfg env n cs).nop := by
  simp only [mount, mkL_nop cfg h env]
  rcases mkL cfg env cs [] [] none St.init with ⟨s1, r⟩
  cases r with
  | error e => rfl
  | ok k =>
    dsimp only [Except.map]
    rw [settle_nop cfg h env]
    rfl

omit env in
theorem step_nop (n : Nat) (p : Page V X) (o : Op V) : p.nop.step cfg n o = (p.step cfg n o).nop := by
  unfold Page.step
  have : p.nop.over = p.over := rfl
  rw [this]
  split
  · rfl
  · cases o with
    | set env =>
      dsimp only [Page.nop]
      rw [settle_nop cfg h env]
    | code c =>
      dsimp only [Page.nop]
      rw [stepL_nop cfg h p.env]
      rcases stepL cfg p.env (.code c) p.kids [] [] p.st with ⟨k, s, r⟩
      cases r with
      | some e => rfl
      | none =>
        dsimp only
        rw [settle_nop cfg h p.env]

/-- Outside async mode, the run of a template without its `pending` properties is the run of the template: the same
    state, events and outcomes. -/
theorem run_nop (n : Nat) (cs : List (Cm V X)) (ops : List (Op V)) :
    run cfg n env (nopL cs) ops = (run cfg n env cs ops).nop := by
  unfold run
  rw [mount_nop cfg h env]
  generalize mount cfg env n cs = p
  induction ops generalizing p with
  | nil => rfl
  | cons o ops ih =>
    simp only [List.foldl_cons]
    rw [step_nop cfg h]
    exact ih _

omit [Vals V] h
mutual
theorem dom_nop (sv : V → String) (sx : X → String) : ∀ i : Inst V X, dom sv sx (nopI i) = dom sv sx i
  | .none | .lit _ _ | .err _ _ | .text _ _ _ _ | .wait => rfl
  | .elem _ _ _ ks => by simp only [nopI, dom, domL_nop sv sx ks]
  | .ife _ _ _ _ _ _ ks => by simp only [nopI, dom, domL_nop sv sx ks]
  | .comp _ ks => by simp only [nopI, dom, domL_nop sv sx ks]
  | .bnd _ _ m main alt => by cases m <;> simp only [nopI, dom, domL_nop sv sx main, domL_nop sv sx alt]
theorem domL_nop (sv : V → String) (sx : X → String) : ∀ is : List (Inst V X), domL sv sx (nopIL is) = domL sv sx is
  | [] => rfl
  | i :: is => by simp only [nopIL, domL, dom_nop sv sx i, domL_nop sv sx is]
end

end SvelteRender.Pkg16SpecialElements11
