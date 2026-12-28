/-
  Annex D.7 (SvelteSSR), work package 00-front-25: the functions of event handlers with an event object
  (conformance.runtime.client).

  A handler is a list of statements (`HA`) that can also call `stopPropagation`, `stopImmediatePropagation` and
  `preventDefault`, throw, and branch. A handler that is an expression, `onclick={c ? f : g}`, is a branch too: the expression is
  evaluated when the event is dispatched (event.handler.reevaluated). Its expressions can read the event (`Fld`): its type, whether
  its default was prevented, the names of the target and of the current element, and what the user has given to an element.

  `exL` is the meaning of such a function. The machine of package 00-front-22 holds a handler as a list of the statements that it
  knows, so `HA.enc` translates the branches to jumps, whose operation is in the label of a statement, and `exec` runs
  the result. `enc_ok`: they do the same, for all handlers, scopes and states. `exec_done`: what a handler does to the signals is what
  the machine does for the statements that `exec` lists.
-/
import SvelteSSR.Pkg00Front22Hydrate

namespace SvelteSSR.Pkg00Front25

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front22

set_option autoImplicit false

/-! ## The language of handlers -/

/-- What an expression of a handler reads of the event `e`: `e.type`, `e.defaultPrevented`, the names of `e.target` and of
    `e.currentTarget`, the `value` of the target or of the current element, the `value` of the current element as a number, its
    `checked` property (or the one that a binding has), and the values of the checked inputs of its group. -/
inductive Fld where
  | type | prevented | target | current | value (own : Bool) | number | checked | group
deriving DecidableEq, Repr, Inhabited

/-- All of them. -/
def Fld.all : List Fld := [.type, .prevented, .target, .current, .value false, .value true, .number, .checked, .group]

/-- The number of a field. -/
def Fld.code (f : Fld) : Nat := Fld.all.idxOf f

theorem Fld.code_ok (f : Fld) : Fld.all[f.code]? = some f := by
  cases f <;> (try cases ‹Bool›) <;> rfl

/-- The function that marks a field of the event in an expression. No part of a start tag gives an expression with it, because a
    `style:` directive has a name. -/
def mark : Un := .decl "" true

/-- The field as an expression. -/
def Fld.exp (f : Fld) : Exp := .un mark (.lit (.num f.code))

/-- The expression with the values `F` of the fields. A derived keeps its expression. -/
def sub (F : Nat → Val) : CE → CE
  | .un f e => if f = mark then match e with
      | .lit (.num k) => .lit (F k)
      | e => .un f (sub F e)
    else .un f (sub F e)
  | .nth e i => .nth (sub F e) i
  | .add a b => .add (sub F a) (sub F b)
  | .cat a b => .cat (sub F a) (sub F b)
  | .eq a b => .eq (sub F a) (sub F b)
  | .cond c a b => .cond (sub F c) (sub F a) (sub F b)
  | e => e

/-- A statement of a handler: `console.log(l, e)`, an assignment, the methods of the event, `throw`, and `if`. -/
inductive HA where
  | log (l : Nat) (e : Exp)
  | set (x : Nat) (e : Exp)
  | stop
  | stopNow
  | prevent
  | fail (l : Nat)
  | ite (c : Exp) (a b : List HA)
deriving Repr, Inhabited

/-- The state of a dispatch: `stopPropagation`, `stopImmediatePropagation` and `preventDefault` were called
    (https://dom.spec.whatwg.org/#stop-propagation-flag). -/
structure Evt where
  stop : Bool := false
  now : Bool := false
  prevented : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- What a function has done: the signals, the event, what it logged, and the error that it threw. -/
structure Res where
  S : Sto
  q : Evt
  logs : List (Nat × Val)
  err : Option Nat

section
variable (env : Env) (F : Bool → Nat → Val) (passive : Bool)

mutual
/-- **The meaning of a statement** in a scope. `F` gives the fields of the event, `passive` says that the listener is passive, so that
    `preventDefault` does nothing. -/
def HA.ex : HA → Evt → Sto → Res
  | .log l e, q, S => let r := Pkg00Front22.run (sub (F q.prevented) (e.close env)) S; ⟨r.1, q, [(l, r.2.1.v)], none⟩
  | .set x e, q, S => match env[x]? with
    | some (.get s) => let r := Pkg00Front22.run (sub (F q.prevented) (e.close env)) S; ⟨(r.1.set (.get s) r.2.1).1, q, [], none⟩
    | _ => ⟨S, q, [], none⟩
  | .stop, q, S => ⟨S, { q with stop := true }, [], none⟩
  | .stopNow, q, S => ⟨S, { q with stop := true, now := true }, [], none⟩
  | .prevent, q, S => ⟨S, { q with prevented := q.prevented || !passive }, [], none⟩
  | .fail l, q, S => ⟨S, q, [], some l⟩
  | .ite c a b, q, S =>
    let r := Pkg00Front22.run (sub (F q.prevented) (c.close env)) S
    if r.2.1.v.truthy then exL a q r.1 else exL b q r.1

/-- The meaning of a function: its statements one after the other, until one throws. -/
def exL : List HA → Evt → Sto → Res
  | [], q, S => ⟨S, q, [], none⟩
  | h :: hs, q, S =>
    let r := h.ex q S
    match r.err with
    | some l => ⟨r.S, r.q, r.logs, some l⟩
    | none => let r' := exL hs r.q r.S; ⟨r'.S, r'.q, r.logs ++ r'.logs, r'.err⟩
end
end

/-! ## Handlers on the machine -/

mutual
/-- A statement as statements of the machine. The label of a log is `8 * n + k`: `k = 0` is a log with the label `n`, `1`, `2` and
    `3` are the methods of the event, `4` throws `n`, `5` skips the next `n` statements if its expression is falsy, `6` skips them
    always. -/
def HA.enc : HA → List Act
  | .log l e => [.log (8 * l) e]
  | .set x e => [.set x e]
  | .stop => [.log 1 (.lit .undef)]
  | .stopNow => [.log 2 (.lit .undef)]
  | .prevent => [.log 3 (.lit .undef)]
  | .fail l => [.log (8 * l + 4) (.lit .undef)]
  | .ite c a b => .log (8 * ((encL a).length + 1) + 5) c :: (encL a ++ .log (8 * (encL b).length + 6) (.lit .undef) :: encL b)

/-- `enc` of a function. -/
def encL : List HA → List Act
  | [] => []
  | h :: hs => h.enc ++ encL hs
end

/-- What the machine has done for a function: `done` are the statements that ran, with the values of the event in them. -/
structure Out where
  S : Sto
  q : Evt
  done : List CAct
  err : Option Nat

/-- One statement of the machine, from outside of an effect. -/
def one (a : CAct) (S : Sto) : Sto := (runFn none true [a] S).S

/-- The statements `as` without the first `k`, for an event. -/
def exec (F : Bool → Nat → Val) (passive : Bool) : Nat → List CAct → Evt → Sto → Out
  | _, [], q, S => ⟨S, q, [], none⟩
  | k + 1, _ :: as, q, S => exec F passive k as q S
  | 0, .skip :: as, q, S => exec F passive 0 as q S
  | 0, .set s e :: as, q, S =>
    let a := CAct.set s (sub (F q.prevented) e)
    let r := exec F passive 0 as q (one a S)
    { r with done := a :: r.done }
  | 0, .log l e :: as, q, S =>
    let a := CAct.log l (sub (F q.prevented) e)
    match l % 8 with
    | 0 => let r := exec F passive 0 as q (one a S); { r with done := a :: r.done }
    | 1 => let r := exec F passive 0 as { q with stop := true } (one a S); { r with done := a :: r.done }
    | 2 => let r := exec F passive 0 as { q with stop := true, now := true } (one a S); { r with done := a :: r.done }
    | 3 => let r := exec F passive 0 as { q with prevented := q.prevented || !passive } (one a S); { r with done := a :: r.done }
    | 4 => ⟨one a S, q, [a], some (l / 8)⟩
    | 5 =>
      let r := exec F passive (if (Pkg00Front22.run (sub (F q.prevented) e) S).2.1.v.truthy then 0 else l / 8) as q (one a S)
      { r with done := a :: r.done }
    | _ => let r := exec F passive (l / 8) as q (one a S); { r with done := a :: r.done }

/-- The logs that the source has: those with an operation in the label are left out. -/
def visible (evs : List Ev) : List (Nat × Val) := (logged evs).filterMap fun x => if x.1 % 8 = 0 then some (x.1 / 8, x.2) else none

theorem runFn_cons (t : Option Tag) (a : CAct) (as : List CAct) (S : Sto) :
    (runFn t true (a :: as) S).S = (runFn t true as (runFn t true [a] S).S).S ∧
      (runFn t true (a :: as) S).evs = (runFn t true [a] S).evs ++ (runFn t true as (runFn t true [a] S).S).evs ∧
      (runFn t true (a :: as) S).ws = (runFn t true [a] S).ws ++ (runFn t true as (runFn t true [a] S).S).ws := by
  cases a <;> simp [runFn]

theorem runFn_append (t : Option Tag) : ∀ (as bs : List CAct) (S : Sto),
    (runFn t true (as ++ bs) S).S = (runFn t true bs (runFn t true as S).S).S ∧
      (runFn t true (as ++ bs) S).evs = (runFn t true as S).evs ++ (runFn t true bs (runFn t true as S).S).evs
  | [], _, _ => ⟨rfl, rfl⟩
  | a :: as, bs, S => by
    obtain ⟨h1, h2, _⟩ := runFn_cons t a (as ++ bs) S
    obtain ⟨g1, g2, _⟩ := runFn_cons t a as S
    obtain ⟨i1, i2⟩ := runFn_append t as bs (runFn t true [a] S).S
    rw [List.cons_append, h1, h2, i1, i2, g1, g2, List.append_assoc]
    exact ⟨rfl, rfl⟩

/-- **What a handler does to the signals**: it is what the statements `done` do. -/
theorem exec_done (F : Bool → Nat → Val) (pas : Bool) : ∀ (as : List CAct) (k : Nat) (q : Evt) (S : Sto),
    (exec F pas k as q S).S = (runFn none true (exec F pas k as q S).done S).S
  | [], _, _, _ => by simp [exec, runFn]
  | _ :: as, k + 1, q, S => by simp only [exec]; exact exec_done F pas as k q S
  | .skip :: as, 0, q, S => by simp only [exec]; exact exec_done F pas as 0 q S
  | .set s e :: as, 0, q, S => by
    simp only [exec]
    rw [(runFn_cons none _ _ S).1]
    exact exec_done F pas as 0 q _
  | .log l e :: as, 0, q, S => by
    simp only [exec]
    split
    all_goals first
      | (rw [(runFn_cons none _ _ S).1]; exact exec_done F pas as _ _ _)
      | rfl

/-! ## The translation keeps the meaning -/

theorem logged_append (a b : List Ev) : logged (a ++ b) = logged a ++ logged b := List.filterMap_append

theorem visible_append (a b : List Ev) : visible (a ++ b) = visible a ++ visible b := by
  simp [visible, logged_append]

/-- A jump over the first statements. -/
theorem exec_skip (F : Bool → Nat → Val) (pas : Bool) (q : Evt) (S : Sto) : ∀ (as bs : List CAct),
    exec F pas as.length (as ++ bs) q S = exec F pas 0 bs q S
  | [], _ => rfl
  | a :: as, bs => by simp only [List.length_cons, List.cons_append, exec]; exact exec_skip F pas q S as bs

/-- The machine does for the statements `as` what `r` says, and then what follows. -/
def Same' (F : Bool → Nat → Val) (pas : Bool) (as : List CAct) (q : Evt) (S : Sto) (r : Res) : Prop :=
  ∃ d : List CAct, visible (runFn none true d S).evs = r.logs ∧ (runFn none true d S).S = r.S ∧ ∀ bs : List CAct,
    exec F pas 0 (as ++ bs) q S = match r.err with
      | some l => ⟨r.S, r.q, d, some l⟩
      | none => let o := exec F pas 0 bs r.q r.S; { o with done := d ++ o.done }

theorem lit_run (S : Sto) (l : Nat) : (runFn none true [.log l (.lit .undef)] S).S = S := by simp [runFn, Pkg00Front22.run, ev]

mutual
/-- **The translation of a statement keeps its meaning.** -/
theorem enc_one (env : Env) (F : Bool → Nat → Val) (pas : Bool) : ∀ (h : HA) (q : Evt) (S : Sto),
    Same' F pas (h.enc.map (Act.close env)) q S (h.ex env F pas q S)
  | .log l e, q, S => by
    refine ⟨[.log (8 * l) (sub (F q.prevented) (e.close env))], ?_, rfl, fun bs => ?_⟩
    · simp [HA.ex, visible, logged, runFn]
    · have : 8 * l % 8 = 0 := by omega
      simp only [HA.enc, List.map_cons, List.map_nil, Act.close, List.cons_append, List.nil_append, exec, this, HA.ex]
      rfl
  | .set x e, q, S => by
    have hc : (∃ s, env[x]? = some (.get s)) ∨ ((Act.set x e).close env = .skip ∧ HA.ex env F pas (.set x e) q S = ⟨S, q, [], none⟩) := by
      simp only [Act.close, HA.ex]
      cases env[x]? with
      | none => exact .inr ⟨rfl, rfl⟩
      | some c => cases c <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨rfl, rfl⟩
    rcases hc with ⟨s, hs⟩ | ⟨h1, h2⟩
    · refine ⟨[.set s (sub (F q.prevented) (e.close env))], by simp [HA.ex, hs, visible, logged, runFn], by simp [HA.ex, hs, runFn], fun bs => ?_⟩
      simp [HA.enc, Act.close, HA.ex, hs, exec, one, runFn]
    · refine ⟨[], by rw [h2]; rfl, by rw [h2]; rfl, fun bs => ?_⟩
      rw [h2]
      simp only [HA.enc, List.map_cons, List.map_nil, h1, List.cons_append, List.nil_append, exec]
  | .stop, q, S => by
    refine ⟨[.log 1 (.lit .undef)], by rw [HA.ex]; simp [visible, logged, runFn], by rw [HA.ex]; exact lit_run S _, fun bs => ?_⟩
    simp only [HA.enc, HA.ex, List.map_cons, List.map_nil, Act.close, Exp.close, List.cons_append, List.nil_append, exec, one, sub, lit_run]
  | .stopNow, q, S => by
    refine ⟨[.log 2 (.lit .undef)], by rw [HA.ex]; simp [visible, logged, runFn], by rw [HA.ex]; exact lit_run S _, fun bs => ?_⟩
    simp only [HA.enc, HA.ex, List.map_cons, List.map_nil, Act.close, Exp.close, List.cons_append, List.nil_append, exec, one, sub, lit_run]
  | .prevent, q, S => by
    refine ⟨[.log 3 (.lit .undef)], by rw [HA.ex]; simp [visible, logged, runFn], by rw [HA.ex]; exact lit_run S _, fun bs => ?_⟩
    simp only [HA.enc, HA.ex, List.map_cons, List.map_nil, Act.close, Exp.close, List.cons_append, List.nil_append, exec, one, sub, lit_run]
  | .fail l, q, S => by
    have h1 : (8 * l + 4) % 8 = 4 := by omega
    have h2 : (8 * l + 4) / 8 = l := by omega
    refine ⟨[.log (8 * l + 4) (.lit .undef)], by rw [HA.ex]; simp [visible, logged, runFn, h1], by rw [HA.ex]; exact lit_run S _, fun bs => ?_⟩
    simp only [HA.enc, HA.ex, List.map_cons, List.map_nil, Act.close, Exp.close, List.cons_append, List.nil_append, exec, one, sub, lit_run, h1, h2]
  | .ite c a b, q, S => by
    have h1 : ∀ n, (8 * n + 5) % 8 = 5 := fun n => by omega
    have h2 : ∀ n, (8 * n + 5) / 8 = n := fun n => by omega
    have h3 : ∀ n, (8 * n + 6) % 8 = 6 := fun n => by omega
    have h4 : ∀ n, (8 * n + 6) / 8 = n := fun n => by omega
    let a0 : CAct := .log (8 * ((encL a).length + 1) + 5) (sub (F q.prevented) (c.close env))
    let S1 := (Pkg00Front22.run (sub (F q.prevented) (c.close env)) S).1
    have hs : (runFn none true [a0] S).S = S1 := rfl
    have hv : visible (runFn none true [a0] S).evs = [] := by simp [a0, visible, logged, runFn]
    have key : ∀ d : List CAct, visible (runFn none true (a0 :: d) S).evs = visible (runFn none true d S1).evs ∧
        (runFn none true (a0 :: d) S).S = (runFn none true d S1).S := fun d => by
      obtain ⟨k1, k2, _⟩ := runFn_cons none a0 d S
      rw [k1, k2, visible_append, hv, hs]; exact ⟨rfl, rfl⟩
    simp only [HA.ex]
    split
    · rename_i ht
      obtain ⟨d, e1, e2, e3⟩ := enc_list env F pas a q S1
      cases he : (exL env F pas a q S1).err with
      | some l =>
        refine ⟨a0 :: d, (key d).1.trans e1, (key d).2.trans e2, fun bs => ?_⟩
        have := e3 (.log (8 * (encL b).length + 6) (.lit .undef) :: ((encL b).map (Act.close env) ++ bs))
        rw [he] at this
        simp only [HA.enc, List.map_cons, List.map_append, Act.close, Exp.close, List.cons_append, List.append_assoc, exec, h1, ht, ite_true]
        rw [show one _ S = S1 from hs, this]
        simp only [S1] at he ⊢
        rw [he]
      | none =>
        let j : CAct := .log (8 * (encL b).length + 6) (.lit .undef)
        refine ⟨a0 :: (d ++ [j]), ?_, ?_, fun bs => ?_⟩
        · rw [(key _).1, (runFn_append none d [j] S1).2, visible_append, e1]
          simp [j, visible, logged, runFn, h3, S1]
        · rw [(key _).2, (runFn_append none d [j] S1).1, e2]; exact lit_run _ _
        · have := e3 (.log (8 * (encL b).length + 6) (.lit .undef) :: ((encL b).map (Act.close env) ++ bs))
          rw [he] at this
          have hl : (encL b).length = ((encL b).map (Act.close env)).length := by simp
          simp only [HA.enc, List.map_cons, List.map_append, Act.close, Exp.close, List.cons_append, List.append_assoc, exec, h1, ht, ite_true]
          rw [show one _ S = S1 from hs, this]
          simp only [exec, h3, h4, sub, one, lit_run]
          rw [hl, exec_skip]
          simp only [S1] at he ⊢
          rw [he]
          simp [j, a0]
    · rename_i ht
      obtain ⟨d, e1, e2, e3⟩ := enc_list env F pas b q S1
      refine ⟨a0 :: d, (key d).1.trans e1, (key d).2.trans e2, fun bs => ?_⟩
      have hl : (encL a).length + 1 = ((encL a).map (Act.close env) ++ [CAct.log (8 * (encL b).length + 6) (.lit .undef)]).length := by simp
      have hb := exec_skip F pas q S1 ((encL a).map (Act.close env) ++ [CAct.log (8 * (encL b).length + 6) (.lit .undef)])
        ((encL b).map (Act.close env) ++ bs)
      rw [← hl, List.append_assoc] at hb
      simp only [HA.enc, List.map_cons, List.map_append, Act.close, Exp.close, List.cons_append, List.append_assoc, exec, h1, h2, ht,
        Bool.false_eq_true, ite_false]
      rw [show one _ S = S1 from hs]
      simp only [List.cons_append, List.nil_append] at hb
      rw [hb, e3 bs]
      simp only [S1]
      cases (exL env F pas b q (Pkg00Front22.run (sub (F q.prevented) (c.close env)) S).1).err <;> rfl

theorem enc_list (env : Env) (F : Bool → Nat → Val) (pas : Bool) : ∀ (hs : List HA) (q : Evt) (S : Sto),
    Same' F pas ((encL hs).map (Act.close env)) q S (exL env F pas hs q S)
  | [], q, S => ⟨[], rfl, rfl, fun bs => by simp [encL, exL]⟩
  | h :: hs, q, S => by
    obtain ⟨d, h1, h2, h3⟩ := enc_one env F pas h q S
    simp only [exL]
    split
    · rename_i l hl
      refine ⟨d, h1, h2, fun bs => ?_⟩
      rw [encL, List.map_append, List.append_assoc, h3, hl]
    · rename_i hl
      obtain ⟨d', g1, g2, g3⟩ := enc_list env F pas hs (h.ex env F pas q S).q (h.ex env F pas q S).S
      obtain ⟨k1, k2⟩ := runFn_append none d d' S
      refine ⟨d ++ d', ?_, ?_, fun bs => ?_⟩
      · rw [k2, visible_append, h1, h2, g1]
      · rw [k1, h2, g2]
      · rw [encL, List.map_append, List.append_assoc, h3, hl]
        simp only [g3 bs]
        cases (exL env F pas hs (h.ex env F pas q S).q (h.ex env F pas q S).S).err <;> simp
end

/-- **A handler on the machine does what it means** (event.handler.reevaluated, sec-event-attributes-client): the machine leaves the
    signals and the event as the function of the source does, logs what it logs, and stops with its error. -/
theorem enc_ok (env : Env) (F : Bool → Nat → Val) (pas : Bool) (hs : List HA) (q : Evt) (S : Sto) :
    let r := exL env F pas hs q S
    let o := exec F pas 0 ((encL hs).map (Act.close env)) q S
    o.S = r.S ∧ o.q = r.q ∧ o.err = r.err ∧ visible (runFn none true o.done S).evs = r.logs := by
  obtain ⟨d, h1, h2, h3⟩ := enc_list env F pas hs q S
  have := h3 []
  rw [List.append_nil] at this
  simp only [this]
  cases h : (exL env F pas hs q S).err with
  | some l => exact ⟨rfl, rfl, rfl, h1⟩
  | none => exact ⟨rfl, rfl, rfl, by simpa [exec] using h1⟩

end SvelteSSR.Pkg00Front25
