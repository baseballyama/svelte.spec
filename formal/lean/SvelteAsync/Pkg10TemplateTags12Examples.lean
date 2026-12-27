/-
  Annex D.9 (SvelteAsync), package 10-template-tags-12: the hypotheses of the theorems of `Pkg10TemplateTags12Reqs.lean`
  hold in reachable states. The fragment is

    {const a = await load(s0) + getContext(7), d = $derived(await load(a + s0))}{const b = getContext(7) + a}

  in two instances of components with different contexts. `Ev.other` leaves the context of the other instance before every
  resumption.
-/
import SvelteAsync.Pkg10TemplateTags12Reqs

namespace SvelteAsync.Pkg10TemplateTags12.Examples

set_option autoImplicit false

/-- `await load(s0) + getContext(7)`. -/
def ca : Ini Nat := .sig 0 fun s => .await s fun v => .ctx 7 fun r => .ret (v + r.getD 0)
/-- `await load(a + s0)`. -/
def cd : Ini Nat := .var 0 fun a => .sig 0 fun s => .await (a + s) .ret
/-- `getContext(7) + a`. -/
def cb : Ini Nat := .ctx 7 fun r => .var 0 fun a => .ret (r.getD 0 + a)
def decls : List (Decl Nat) := [.plain ca, .derived cd, .plain cb]
/-- The contexts of a component: the value `v` for the key 7. -/
def ctxs (v : Nat) : Nat → Option Nat := fun k => if k = 7 then some v else none

/-- Two instances; the first one has all its values, the second one is suspended at its first `await`. -/
def es : List (Ev Nat) := [.create decls (ctxs 100), .create decls (ctxs 200), .settle 1 10, .other (some 1), .resume 0,
  .settle 111 5, .other (some 1), .resumeD 0, .other none, .resume 0]
def w : W Nat := steps (init fun _ => 1) es

theorem w_reach : Reach (fun _ => 1) w := .steps es .init

/-- The instances. -/
def I0 : Inst Nat := (w.insts 0).getD ⟨[], fun _ => none, false, [], [], .fin⟩
def I1 : Inst Nat := (w.insts 1).getD ⟨[], fun _ => none, false, [], [], .fin⟩
theorem w0 : w.insts 0 = some I0 := rfl
theorem w1 : w.insts 1 = some I1 := rfl

/-- The texts are 110 (10 + 100), 5 and 210 (100 + 110); the log of the declarators has one evaluation each. -/
example : I0.dom = [110, 5, 210] ∧
    proj (.ini 0 0) w.log = [.begin, .sig 0 1, .start 1, .got 1 10, .ctx 7 (some 100)] ∧
    proj (.ini 0 2) w.log = [.begin, .ctx 7 (some 100), .var 0 110] := by decide +kernel

/-- `await_once` and `await_keeps`, for a later change of the state that the initializer has read. -/
example : ∃ I', (steps w [.write 0 2, .resumeD 0]).insts 0 = some I' ∧ I'.dom[0]? = some 110 ∧
    proj (.ini 0 0) (steps w [.write 0 2, .resumeD 0]).log = proj (.ini 0 0) w.log := by
  obtain ⟨v, as, h1, h2, _⟩ := await_once w_reach (x := 0) (c := ca) w0 rfl (b := .val 110) rfl
  cases h1
  obtain ⟨I', k1, _, k3, k4⟩ := await_keeps w_reach (x := 0) w0 rfl [.write 0 2, .resumeD 0]
  exact ⟨I', k1, k3, k4⟩

/-- `derived_shown`: the derived has its value for the current state. -/
example : Gives w 0 I0.map cd 5 := by
  obtain ⟨j, D, v, h1, h2, _, h4, _, h6⟩ := derived_shown w_reach (x := 1) (c := cd) w0 rfl (b := .der 0) rfl
  cases h1
  cases (show some _ = some D from h2)
  cases (show some 5 = some v from h4)
  exact ((h6 5 rfl).2 5).2 rfl

/-- `derived_again`: a change of the state that it has read. -/
example : (step w (.write 0 2)).canResumeD 0 = true :=
  (derived_again w_reach (j := 0) (s := 0) (u := 1) (v := 2) rfl (by decide +kernel) (by decide +kernel)).2 I0 rfl rfl |>.1

/-- `derived_settled` and `goes_on`: after everything that can go on has gone on. The second instance goes on when its promise
    is fulfilled, and then waits for that of its derived. -/
def q : W Nat := drain 20 w
example : q.next = none ∧ I0.alive = true ∧ I0.decls[1]?.isSome = true := by decide +kernel
example : Reach (fun _ => 1) q := drain_reach 20 w_reach
example : (q.insts 1).map (·.dom) = some [210] := by decide +kernel
/-- When all promises are fulfilled, both instances have all their bindings, each with its own context. -/
example : ((drain 20 (step q (.settle 211 6))).insts 1).map (·.dom) = some [210, 6, 410] ∧
    (drain 20 (step q (.settle 211 6))).next = none := by decide +kernel

/-- The hypothesis of `goes_on_ordered`: `ca` reads no binding, and `cd` and `cb` read that of the declarator 0. -/
theorem ordered_a (as : List (Act Nat)) : ¬ Forward ca 0 as := by
  rintro ⟨y, k, h, _⟩
  -- the positions of an evaluation of `ca`
  have key : ∀ {as p}, Path ca as p → p = .at ca ∨ (∃ s, p = .at (.await s fun v => .ctx 7 fun r => .ret (v + r.getD 0))) ∨
      (∃ s, p = .wait s fun v => .ctx 7 fun r => .ret (v + r.getD 0)) ∨
      (∃ v, p = .at (.ctx 7 fun r => .ret (v + r.getD 0))) ∨ ∃ v, p = .at (.ret v) := by
    intro as p h
    induction h with
    | nil => exact .inl rfl
    | sig v _ ih => rcases ih with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e; exact .inr (.inl ⟨v, rfl⟩)
    | var v _ ih => rcases ih with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    | ctx r _ ih => rcases ih with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e; exact .inr (.inr (.inr (.inr ⟨_, rfl⟩)))
    | start _ ih => rcases ih with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e; exact .inr (.inr (.inl ⟨_, rfl⟩))
    | got v _ ih => rcases ih with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e; exact .inr (.inr (.inr (.inl ⟨v, rfl⟩)))
  rcases key h with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

/-- `goes_on_ordered` for the fragment `{const a = await load(s0) + getContext(7)}`. -/
example : ∀ x d, [Decl.plain ca][x]? = some d → ∀ as, ¬ Forward d.code x as := by
  intro x d h as
  match x, h with
  | 0, h => cases h; exact ordered_a as

/-- `destroyed_stops`: an instance that is destroyed while its first declarator is suspended finishes the initializer of it when
    the promise is fulfilled, and evaluates nothing of the following ones; without the destruction it evaluates them. -/
def d0 : W Nat := step (init fun _ => 1) (.create decls (ctxs 100))
example : ((drain 20 (step (step d0 (.destroy 0)) (.settle 1 10))).insts 0).map (fun I => (I.dom, I.cur matches .stop)) = some ([110], true) ∧
    (drain 20 (step (step d0 (.destroy 0)) (.settle 1 10))).log.all (fun e => e.1 = .ini 0 0) = true ∧
    ((drain 20 (step d0 (.settle 1 10))).log.any fun e => e.1 = .der 0) = true := by decide +kernel

/-- `context_restored`: there are such calls of `getContext`. -/
example : .ctx 7 (some 100) ∈ proj (.ini 0 2) w.log ∧ I0.map 7 = some 100 ∧ I1.map 7 = some 200 := by decide +kernel

/-- `no_context_error` holds because the context is restored: the same code without a context throws. -/
example : (exec (fun _ => 1) (fun _ => none) none cb).2 = End.fail .outside := rfl

/-- `no_context_error`: an evaluation can throw the other error: `{const a = b}{const b = 1}`. -/
example : ((step (init fun _ => 1) (.create [.plain (.var 1 .ret), .plain (.ret 1)] (ctxs 1))).insts 0).map
    (fun I => I.cur matches .fail .tdz) = some true := rfl
/-- Its evaluation comes to the read of the later binding. -/
example : Forward (V := Nat) (.var 1 .ret) 0 [] := ⟨1, .ret, .nil, by decide⟩

end SvelteAsync.Pkg10TemplateTags12.Examples
