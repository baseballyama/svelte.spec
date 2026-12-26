/-
  Annex D.9 (SvelteAsync), work package 08-async-08: the theorems for the steps of a script (async.script.suspend),
  its context functions (async.script.context-restored, async.script.set-context), destruction
  (async.script.destroyed) and exports (async.script.exports). They hold on the client and on the server
  (`Prog.srv` is arbitrary), for every program and every order of events.
-/
import SvelteAsync.Pkg08Async08Step

namespace SvelteAsync.Pkg08Async08

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## async.script.suspend -/

/-- An action of a script, with what its component did before it and does after it. -/
theorem sacts_split {c : Nat} : ∀ (l : List (Ent V)) {as bs : List (Act V)} {a : Act V}, sacts c l = as ++ a :: bs →
    ∃ l1 t l2, l = l1 ++ .act t a :: l2 ∧ t.own = c ∧ t.kind = .script ∧ sacts c l1 = as ∧ sacts c l2 = bs
  | [], as, bs, a, h => by simp [sacts] at h
  | e :: l, as, bs, a, h => by
    cases he : sactOf c e with
    | none =>
      have : sacts c l = as ++ a :: bs := by simpa [sacts, he] using h
      obtain ⟨l1, t, l2, h1, h2, h3, h4, h5⟩ := sacts_split l this
      exact ⟨e :: l1, t, l2, by rw [h1]; rfl, h2, h3, by simpa [sacts, he] using h4, h5⟩
    | some x =>
      have h : x :: sacts c l = as ++ a :: bs := by simpa [sacts, he] using h
      cases as with
      | nil =>
        cases h
        cases e with
        | act t y =>
          simp only [sactOf] at he
          split at he
          · rename_i ht; cases he; exact ⟨[], t, l, rfl, ht.1, ht.2, rfl, rfl⟩
          · cases he
        | _ => cases he
      | cons y as =>
        obtain ⟨rfl, h'⟩ := List.cons.inj h
        obtain ⟨l1, t, l2, h1, h2, h3, h4, h5⟩ := sacts_split l h'
        exact ⟨e :: l1, t, l2, by rw [h1]; rfl, h2, h3, by simp only [sacts, List.filterMap_cons, he]; exact congrArg _ h4, h5⟩

/-- The actions with which a script is suspended: a plain await, an async derived, an awaited function. -/
def Act.suspends : Act V → Bool
  | .start _ => true
  | .derNew _ _ => true
  | .callA => true
  | _ => false

/-- After such an action, the next one is the resumption. -/
theorem Path.next {b : Bool} {s : Code V} {as : List (Act V)} {e : End V} (h : Path b s as e) : ∀ {xs ys : List (Act V)} {a : Act V},
    as = xs ++ a :: ys → a.suspends = true → ys ≠ [] → ∃ r zs, ys = .got r :: zs := by
  have single : ∀ {xs ys : List (Act V)} {a x : Act V}, [x] = xs ++ a :: ys → ys = [] := by
    intro xs ys a x h; cases xs with
    | nil => cases h; rfl
    | cons y xs => simp at h
  have cons1 : ∀ {x : Act V} {as xs ys : List (Act V)} {a : Act V}, x.suspends = false →
      (∀ {xs ys : List (Act V)} {a : Act V}, as = xs ++ a :: ys → a.suspends = true → ys ≠ [] → ∃ r zs, ys = .got r :: zs) →
      x :: as = xs ++ a :: ys → a.suspends = true → ys ≠ [] → ∃ r zs, ys = .got r :: zs := by
    intro x as xs ys a hx ih h ha hy
    cases xs with
    | nil => cases h; rw [hx] at ha; cases ha
    | cons y xs => cases h; exact ih rfl ha hy
  have cons2 : ∀ {x : Act V} {r : Ref V} {as xs ys : List (Act V)} {a : Act V},
      (∀ {xs ys : List (Act V)} {a : Act V}, as = xs ++ a :: ys → a.suspends = true → ys ≠ [] → ∃ r zs, ys = .got r :: zs) →
      x :: .got r :: as = xs ++ a :: ys → a.suspends = true → ys ≠ [] → ∃ r zs, ys = .got r :: zs := by
    intro x r as xs ys a ih h ha hy
    cases xs with
    | nil => cases h; exact ⟨r, as, rfl⟩
    | cons y xs => exact cons1 rfl ih (List.cons.inj h).2 ha hy
  induction h with
  | ret => intro xs ys a h _ hy; exact absurd (single h) hy
  | fail => intro xs ys a h _ hy; exact absurd (single h) hy
  | setLate => intro xs ys a h _ hy; exact absurd (single h) hy
  | await => intro xs ys a h _ hy; exact absurd (single h) hy
  | der => intro xs ys a h _ hy; exact absurd (single h) hy
  | awaitCall => intro xs ys a h _ hy; exact absurd (single h) hy
  | say _ ih => intro xs ys a; exact cons1 rfl ih
  | read _ ih => intro xs ys a; exact cons1 rfl ih
  | expose _ ih => intro xs ys a; exact cons1 rfl ih
  | getCtx _ ih => intro xs ys a; exact cons1 rfl ih
  | setCtx _ ih => intro xs ys a; exact cons1 rfl ih
  | call _ ih => intro xs ys a; exact cons1 rfl ih
  | awaited _ ih => intro xs ys a; exact cons2 ih
  | derived _ _ ih => intro xs ys a; exact cons2 ih
  | called _ _ ih => intro xs ys a; exact cons2 ih

/-- **The script follows its code, one step after the other** (async.script.suspend, async.ssr.script). In every
  reachable state, what the top level of the script of a created component has done is a run of its code in which
  every `await` is followed by the rest of the code with its value (`Path`), where the value of `await f()` is one that the
  code of `f` returns (`Returns`); and either that run is
  complete, or it has thrown, which was reported, or the script is suspended and one thread holds its rest, or its
  component was destroyed while it was suspended. -/
theorem script_follows {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {c : Nat} (hc : (w.comps c).made = true) :
    ∃ e, Path false (P.script c) (sacts c w.log) e ∧ Ended w c e := (reach_inv h).k.path c (by simp) hc

/-- **The statements after a top-level await run only after the awaited promise has fulfilled, with its value**
  (async.script.suspend, async.ssr.script). In every reachable state, if the script of `c` has done anything (`bs`)
  after an action `s` that suspends it, then the first such thing is the resumption with a value `r`, and before
  it in the log (`l1`) is what justifies that value (`Prov`): for `await load(q)`, `r` is the fulfillment value
  of a settlement of `q` in `l1`; for `$derived(await load(q))`, `r` is the async derived, and a call of `load` for it
  has fulfilled in `l1`; for `await f()`, a function that the component called has returned `r` in `l1` after the script
  called `f` (`DoneAfter`), and by `script_follows` the code of `f` returns `r`. -/
theorem resumes_after {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {c : Nat} {as bs : List (Act V)} {s : Act V}
    (hs : sacts c w.log = as ++ s :: bs) (h1 : s.suspends = true) (h2 : bs ≠ []) :
    ∃ r bs' l1 t l2, bs = .got r :: bs' ∧ w.log = l1 ++ .act t (.got r) :: l2 ∧ sacts c l1 = as ++ [s] ∧ sacts c l2 = bs' ∧ Prov l1 c r := by
  have i := reach_inv h
  have hm : (w.comps c).made = true := by
    cases hm : (w.comps c).made with
    | true => rfl
    | false => rw [(i.k.unmade c hm).1] at hs; simp at hs
  obtain ⟨e, p, -⟩ := i.k.path c (by simp) hm
  obtain ⟨r, bs', rfl⟩ := p.next hs h1 h2
  obtain ⟨l1, t, l2, q1, q2, q3, q4, q5⟩ := sacts_split w.log (as := as ++ [s]) (a := .got r) (bs := bs') (by simpa using hs)
  refine ⟨r, bs', l1, t, l2, rfl, q1, q4, q5, ?_⟩
  have := (i.j.good l1 _ l2 q1).2 q3
  rw [q2] at this; exact this

/-- `resumes_after` for a plain `await`: the value is the fulfillment value of the awaited promise. -/
theorem await_value {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {c : Nat} {as bs : List (Act V)} {q : Req V}
    (hs : sacts c w.log = as ++ .start q :: bs) (h2 : bs ≠ []) :
    ∃ v bs' l1 t l2, bs = .got (.val v) :: bs' ∧ w.log = l1 ++ .act t (.got (.val v)) :: l2 ∧ sacts c l1 = as ++ [.start q] ∧
      sacts c l2 = bs' ∧ .settle q (.ok v) ∈ l1 := by
  obtain ⟨r, bs', l1, t, l2, h3, h4, h5, h6, h7⟩ := resumes_after h hs rfl h2
  have hl : lastOf (sactOf c) l1 = some (.start q) := by
    show (sacts c l1).getLast? = _; rw [h5]; simp
  simp only [Prov, hl] at h7
  obtain ⟨v, rfl, h7⟩ := h7
  exact ⟨v, bs', l1, t, l2, h3, h4, h5, h6, h7⟩

/-- `resumes_after` for `await f()`: the script goes on with the value `r` that a function of the component has returned after the
  script called `f` (entry `.done r` of the log, after the call, and before the script went on), and `r` is a value that the code
  of `f` returns: `f` is the function that the script calls at that place. -/
theorem called_value {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {c : Nat} {as bs : List (Act V)}
    (hs : sacts c w.log = as ++ .callA :: bs) (h2 : bs ≠ []) :
    ∃ r bs' l1 u m t l2 f k e, bs = .got r :: bs' ∧ w.log = l1 ++ .act u (.done r) :: m ++ .act t (.got r) :: l2 ∧ u.own = c ∧ u.kind = .func ∧
      sacts c l1 = as ++ [.callA] ∧ sacts c l2 = bs' ∧
      Path false (P.script c) (as ++ [.callA]) (.susp k (Returns f)) ∧ Returns f r ∧ Path true (k r) bs' e := by
  obtain ⟨r, bs', l1, t, l2, h3, h4, h5, h6, h7⟩ := resumes_after h hs rfl h2
  have hl : lastOf (sactOf c) l1 = some .callA := by
    show (sacts c l1).getLast? = _; rw [h5]; simp
  simp only [Prov, hl] at h7
  obtain ⟨m1, u, m2, rfl, q1, q2, q3⟩ := h7
  have hm : (w.comps c).made = true := by
    cases hm : (w.comps c).made with
    | true => rfl
    | false => rw [((reach_inv h).k.unmade c hm).1] at hs; simp at hs
  obtain ⟨e, p, -⟩ := script_follows h hm
  rw [hs, h3] at p
  have cut : ∀ {b : Bool} {s : Code V} {xs : List (Act V)} {e : End V}, Path b s xs e → ∀ {as bs : List (Act V)}, xs = as ++ .callA :: .got r :: bs →
      ∃ f k e, Path b s (as ++ [.callA]) (.susp k (Returns f)) ∧ Returns f r ∧ Path true (k r) bs e := by
    have one : ∀ {x : Act V} {as bs : List (Act V)}, [x] ≠ as ++ .callA :: .got r :: bs := by
      intro x as bs h; cases as with
      | nil => cases h
      | cons y as => simp at h
    intro b s xs e p
    induction p with
    | ret => intro as bs h; exact absurd h one
    | fail => intro as bs h; exact absurd h one
    | setLate => intro as bs h; exact absurd h one
    | await => intro as bs h; exact absurd h one
    | der => intro as bs h; exact absurd h one
    | awaitCall => intro as bs h; exact absurd h one
    | say _ ih => intro as bs h; cases as with
      | nil => cases h
      | cons y as => cases h; obtain ⟨f, k, e, a, b⟩ := ih rfl; exact ⟨f, k, e, .say a, b⟩
    | read _ ih => intro as bs h; cases as with
      | nil => cases h
      | cons y as => cases h; obtain ⟨f, k, e, a, b⟩ := ih rfl; exact ⟨f, k, e, .read a, b⟩
    | expose _ ih => intro as bs h; cases as with
      | nil => cases h
      | cons y as => cases h; obtain ⟨f, k, e, a, b⟩ := ih rfl; exact ⟨f, k, e, .expose a, b⟩
    | getCtx _ ih => intro as bs h; cases as with
      | nil => cases h
      | cons y as => cases h; obtain ⟨f, k, e, a, b⟩ := ih rfl; exact ⟨f, k, e, .getCtx a, b⟩
    | setCtx _ ih => intro as bs h; cases as with
      | nil => cases h
      | cons y as => cases h; obtain ⟨f, k, e, a, b⟩ := ih rfl; exact ⟨f, k, e, .setCtx a, b⟩
    | @call _ f' _ _ _ _ ih => intro as bs h; cases as with
      | nil => cases h
      | cons y as => cases h; obtain ⟨f, k, e, a, b⟩ := ih rfl; exact ⟨f, k, e, .call a, b⟩
    | awaited _ ih => intro as bs h; match as, h with
      | [], h => cases h
      | [_], h => simp at h
      | _ :: _ :: as, h => cases h; obtain ⟨f, k, e, a, b⟩ := ih rfl; exact ⟨f, k, e, .awaited a, b⟩
    | derived hq _ ih => intro as bs h; match as, h with
      | [], h => cases h
      | [_], h => simp at h
      | _ :: _ :: as, h => cases h; obtain ⟨f, k, e, a, b⟩ := ih rfl; exact ⟨f, k, e, .derived hq a, b⟩
    | called hf p ih => intro as bs h; match as, h with
      | [], h => cases h; exact ⟨_, _, _, .awaitCall, hf, p⟩
      | [_], h => simp at h
      | _ :: _ :: as, h => cases h; obtain ⟨f, k, e, a, b⟩ := ih rfl; exact ⟨f, k, e, .called hf a, b⟩
  obtain ⟨f, k, e, a1, a2, a3⟩ := cut p rfl
  exact ⟨r, bs', m1, u, m2, t, l2, f, k, e, h3, by simpa using h4, q1, q2, q3.trans h5, h6, a1, a2, a3⟩

/-- A promise settles once. -/
theorem settle_once {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {q : Req V} {r r' : Except V V}
    (h1 : .settle q r ∈ w.log) (h2 : .settle q r' ∈ w.log) : r = r' := by
  have j := (reach_inv h).j
  have := (j.tbl q r).2 h1
  rw [(j.tbl q r').2 h2] at this
  exact (Option.some.inj this).symm

/-- **Content that depends on a variable is not created before the variable is set** (async.script.suspend,
  sec-async-template-instantiation): before the creation of a node, in the log, is an assignment of every
  variable on which it depends. -/
theorem content_after {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {c i : Nat} {l1 l2 : List (Ent V)}
    (hl : w.log = l1 ++ .place c i :: l2) :
    ∃ it, (P.items c)[i]? = some it ∧ ∀ x ∈ it.needs, ∃ t r, .act t (.expose x r) ∈ l1 ∧ t.own = c := by
  obtain ⟨it, h1, h2⟩ := (reach_inv h).j.good l1 _ l2 hl
  refine ⟨it, h1, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := h2 x hx
  obtain ⟨e, he, he2⟩ := lastOf_some hr
  cases e with
  | act t a =>
    cases a <;> simp only [expOf, reduceCtorEq] at he2
    split at he2
    · rename_i ht; cases he2; exact ⟨t, _, by rw [← ht.2]; exact he, ht.1⟩
    · cases he2
  | _ => cases he2

/-- **The texts in the document have the values of variables that were set** (async.script.suspend,
  async.ssr.script): the text of the node `i` of `c` is the current value of the last assignment of its variable.
  In particular, while no assignment of the variable has been executed, for example since the script is
  suspended before it, the text is not in the document. -/
theorem text_value {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {c i : Nat} {v : V} (hv : (i, v) ∈ w.dom P c) :
    ∃ x r, (P.items c)[i]? = some (.text x) ∧ lastOf (expOf c x) w.log = some r ∧ v = w.value r := by
  simp only [W.dom] at hv
  split at hv
  · simp only [W.texts] at hv
    split at hv
    · cases hv
    · obtain ⟨⟨it, j⟩, h1, h2⟩ := List.mem_filterMap.1 hv
      have h1 := List.mem_zipIdx_iff_getElem?.1 h1
      simp only at h1 h2
      split at h2
      · rename_i x _
        split at h2
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h2
          obtain ⟨r, h3, rfl, h4⟩ := h2
          exact ⟨x, r, h1, by rw [← (reach_inv h).j.bind]; exact h3, h4.symm⟩
        · cases h2
      · cases h2
  · cases hv

/-- The value of an async derived is the fulfillment value of one of its calls. -/
theorem derived_value {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {d : Nat} {s : Der V} {v : V}
    (hd : w.ders[d]? = some s) (hv : s.val = some v) : w.value (.der d) = v ∧ ∃ q, q.1 = s.p ∧ .settle q (.ok v) ∈ w.log :=
  ⟨by simp [W.value, hd, hv], ((reach_inv h).j.der d s hd).1 v hv⟩

/-- **A suspended script goes on when what it awaits has settled** (async.script.suspend). In a reachable state, let the
  component `c` be created, not destroyed, and its script not finished. Then one suspended thread holds the rest of the
  script, and waits for what the last statement says (`WaitsFor`); if the script itself awaits, not a function that it
  called, and the wait is over, then the resumption continues the script with the value. For the functions that it called, see
  `awaited_goes_on`. -/
theorem suspended_goes_on {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {c : Nat} (hc : (w.comps c).made = true)
    (hd : (w.comps c).dead = false) (hf : (w.comps c).fin = false) :
    ∃ n t g R, w.threads[n]? = some t ∧ t.own = c ∧ t.kind = .script ∧ t.frames.getLast? = some g ∧ Path false (P.script c) (sacts c w.log) (.susp g R) ∧
      WaitsFor t.wait t.frames (sacts c w.log).getLast? ∧
      ∀ r, t.frames = [g] → w.result t.wait = some (.ok r) →
        ∃ bs e, sacts c (step P w (.resume n)).log = sacts c w.log ++ .got r :: bs ∧ Path true (g r) bs e := by
  have i := reach_inv h
  obtain ⟨e, p1, p2⟩ := i.k.path c (by simp) hc
  cases e with
  | fin r => rw [show (w.comps c).fin = true from p2] at hf; cases hf
  | err x => rw [p2.2] at hd; cases hd
  | susp g0 R0 =>
    rcases p2 with p2 | ⟨t, ht, rfl⟩
    · rw [p2] at hd; cases hd
    obtain ⟨ht1, ht2⟩ := List.mem_filter.1 ht
    obtain ⟨n, hn⟩ := List.getElem?_of_mem ht1
    have hk : t.kind = .script := by simpa [Thread.isScript] using ht2
    obtain ⟨-, m1, m2, g, R, m3, m4, m5, -⟩ := i.k.thr t ht
    refine ⟨n, t, g, R, hn, rfl, hk, m3, m4, m5.1, ?_⟩
    intro r hfr hr
    have a1 : AmbOk t.own (({ w with threads := w.threads.eraseIdx n, amb := ⟨some t.own, true⟩ } : W V).act ⟨t.own, .script, .step t.own⟩ (.got r)) (.step t.own) :=
      ⟨rfl, rfl, m1⟩
    obtain ⟨as, q1, q2⟩ := exec_path P.srv t.own (g r) (.step t.own) _ a1 (by simp)
    rw [sacts_act] at q1
    simp only [and_self, ite_true, List.append_assoc, List.singleton_append] at q1
    rw [show (((({ w with threads := w.threads.eraseIdx n, amb := ⟨some t.own, true⟩ } : W V).act ⟨t.own, .script, .step t.own⟩ (.got r)).comps t.own).inited) = true from
      (i.mi _).symm.trans m1] at q2
    have fl : ∀ (x : W V × Out V), sacts t.own (finish t.own .script (some t.saved) x).log = sacts t.own x.1.log := by
      rintro ⟨w1, o⟩
      cases o with
      | err e => simp [finish, W.emit, sacts, sactOf]
      | fin r => rfl
      | susp wt fs => rfl
      | stop => rfl
    have hstep : sacts t.own (step P w (.resume n)).log = sacts t.own w.log ++ .got r :: as := by
      simp only [step, hn, hr, resume, hk]
      show sacts t.own (finish t.own .script (some t.saved) _).log = _
      rw [fl, hfr]
      simp only [resumeF, ite_true, hd, Bool.false_eq_true, ite_false, m2]
      exact q1
    cases ho : (exec P.srv t.own .script (.step t.own) (g r) (({ w with threads := w.threads.eraseIdx n, amb := ⟨some t.own, true⟩ } : W V).act ⟨t.own, .script, .step t.own⟩ (.got r))).2 with
    | fin r' => rw [ho] at q2; exact ⟨as, _, hstep, q2⟩
    | err e => rw [ho] at q2; exact ⟨as, _, hstep, q2⟩
    | stop => rw [ho] at q2; exact q2.elim
    | susp wt fs => rw [ho] at q2; obtain ⟨g', R', -, q2, -⟩ := q2; exact ⟨as, _, hstep, q2⟩

/-- What the resumption of a script that is not destroyed does: the script goes on, or it is still suspended in a function, or a
  function threw. -/
theorem resumeF_goes_on (srv : Bool) {c : Nat} {sv : Amb} : ∀ (fs : List (Frame V)) (r : Ref V) (w : W V), fs ≠ [] → (w.comps c).dead = false →
    let x := resumeF srv c .script sv r fs w
    (∃ r' bs, sacts c x.1.log = sacts c w.log ++ .got r' :: bs) ∨
      (sacts c x.1.log = sacts c w.log ∧ ((∃ wt g gs, x.2 = .susp wt (g :: gs) ∧ gs ≠ [] ∧ gs.getLast? = fs.getLast?) ∨
        ∃ e l u, x.2 = .err e ∧ x.1.log = l ++ [.act u (.throw e)] ∧ u.own = c ∧ u.kind = .func))
  | [], _, _, h, _ => absurd rfl h
  | [k], r, w, _, hd => by
    simp only [resumeF, ite_true, hd, Bool.false_eq_true, ite_false]
    left
    obtain ⟨l, hl, -⟩ := (exec_same srv c (k r) .script (.step c) (({ w with amb := sv } : W V).act ⟨c, .script, .step c⟩ (.got r))).log
    exact ⟨r, sacts c l, by rw [hl, sacts_append, sacts_act]; simp⟩
  | k :: k2 :: fs, r, w, _, hd => by
    have f : Fr w (exec srv c .func .lost (k r) (w.act ⟨c, .func, .lost⟩ (.got r))).1 :=
      (fr_act w _ _ (by simp)).trans (exec_fr srv c .func .lost (k r) _ (by simp))
    have hdd := (exec_same srv c (k r) .func .lost (w.act ⟨c, .func, .lost⟩ (.got r))).dead c
    have hne := fun wt fs => exec_susp_ne srv c (k r) .func .lost (w.act ⟨c, .func, .lost⟩ (.got r)) (wt := wt) (fs := fs)
    have hns := exec_not_stop srv c (k r) .func .lost (w.act ⟨c, .func, .lost⟩ (.got r))
    have her := exec_throws srv c (k r) .func .lost (w.act ⟨c, .func, .lost⟩ (.got r))
    simp only [resumeF]
    generalize exec srv c .func .lost (k r) (w.act ⟨c, .func, .lost⟩ (.got r)) = x at f hdd hne hns her
    obtain ⟨w1, o⟩ := x
    have hdw : (w1.comps c).dead = false := hdd.trans hd
    cases o with
    | fin r' =>
      have := resumeF_goes_on srv (sv := sv) (k2 :: fs) r' w1 (by simp) hdw
      rw [f.sacts] at this
      simpa using this
    | susp wt gs =>
      right
      refine ⟨f.sacts c, .inl ?_⟩
      cases gs with
      | nil => exact absurd rfl (hne wt [] rfl)
      | cons a gs => exact ⟨wt, a, gs ++ k2 :: fs, rfl, by simp, by
        have : (k2 :: fs).getLast? = some ((k2 :: fs).getLast (by simp)) := List.getLast?_eq_some_getLast _
        rw [List.getLast?_append, List.getLast?_cons_cons, this]; rfl⟩
    | err e =>
      right
      obtain ⟨l, p, hl⟩ := her e rfl
      exact ⟨f.sacts c, .inr ⟨e, l, _, by simp [hdw], hl, rfl, rfl⟩⟩
    | stop => exact absurd rfl hns

/-- **A script that awaits a function goes on when the function has returned** (async.script.suspend). In a reachable state, let the
  suspended script of a component that is not destroyed (its thread is `t`) wait for something that has fulfilled, at any depth
  of functions that await each other. When the thread resumes, then either the script goes on after its await (with the
  value of the function, `called_value`); or it has done nothing, since a function is suspended at another await: the thread
  still has a frame of a function, and ends with the same rest of the script; or it has done nothing, since a function threw,
  and the error is reported for the component. -/
theorem awaited_goes_on {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {n : Nat} {t : Thread V} {r : Ref V}
    (ht : w.threads[n]? = some t) (hk : t.kind = .script) (hd : (w.comps t.own).dead = false) (hr : w.result t.wait = some (.ok r)) :
    (∃ r' bs, sacts t.own (step P w (.resume n)).log = sacts t.own w.log ++ .got r' :: bs) ∨
      (sacts t.own (step P w (.resume n)).log = sacts t.own w.log ∧
        ((∃ t' ∈ (step P w (.resume n)).threads, t'.own = t.own ∧ t'.kind = .script ∧ 2 ≤ t'.frames.length ∧ t'.frames.getLast? = t.frames.getLast?) ∨
          ∃ e l u, (step P w (.resume n)).log = l ++ [.act u (.throw e), .report t.own e] ∧ u.own = t.own ∧ u.kind = .func)) := by
  have i := reach_inv h
  have tm : t ∈ w.scripts := List.mem_filter.2 ⟨List.mem_of_getElem? ht, by simp [Thread.isScript, hk]⟩
  obtain ⟨-, -, -, g, R, m3, -⟩ := i.k.thr t tm
  have hne : t.frames ≠ [] := fun h => by rw [h] at m3; cases m3
  have key := resumeF_goes_on P.srv (sv := t.saved) t.frames r { w with threads := w.threads.eraseIdx n } hne hd
  simp only [step, ht, hr, resume, hk]
  generalize resumeF P.srv t.own .script t.saved r t.frames { w with threads := w.threads.eraseIdx n } = x at key
  obtain ⟨w1, o⟩ := x
  have fl : sacts t.own (finish t.own .script (some t.saved) (w1, o)).log = sacts t.own w1.log := by
    cases o <;> simp [finish, W.upd, W.emit, sacts, sactOf]
  rcases key with key | ⟨k1, ⟨wt, g', gs, rfl, k2, k3⟩ | ⟨e, l, u, rfl, k2, k3, k4⟩⟩
  · exact .inl (by rw [fl]; exact key)
  · refine .inr ⟨fl.trans k1, .inl ⟨⟨t.own, .script, wt, g' :: gs, t.saved⟩, by simp [finish], rfl, rfl, ?_, ?_⟩⟩
    · cases gs with
      | nil => exact absurd rfl k2
      | cons a gs => simp
    · rw [← k3]; exact getLast?_cons_ne _ k2
  · refine .inr ⟨fl.trans k1, .inr ⟨e, l, u, ?_, k3, k4⟩⟩
    simp only at k2
    simp [finish, W.emit, k2]

/-! ## async.script.context-restored and async.script.set-context -/

/-- **`setContext` succeeds only during the synchronous initialisation** (async.script.set-context): when the component of
  the code that called it has already continued after a top-level await, or a node of its template has been created, it
  does not succeed. The code may be the script itself or a function; a call without a component context never
  succeeds. -/
theorem set_context_before {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {t : Tag} {key : Nat} {v : V} {l1 l2 : List (Ent V)}
    (hl : w.log = l1 ++ .act t (.setCtx key v) :: l2) :
    (t.pos = .pre t.own ∨ t.pos = .step t.own) ∧ (∀ r, .got r ∉ sacts t.own l1) ∧ ∀ i, .place t.own i ∉ l1 := by
  obtain ⟨h1, h2, h3, h4⟩ := (reach_inv h).j.good l1 _ l2 hl
  refine ⟨?_, h3, h4⟩
  cases hp : t.pos with
  | lost => exact absurd hp h2
  | pre c => simp only [TagOk, hp] at h1; exact .inl (by rw [h1])
  | step c => simp only [TagOk, hp] at h1; exact .inr (by rw [h1])

/-- **`getContext` works after a top-level await, and the children see what was set before it**
  (async.script.context-restored). Every successful `getContext(key)` in the log of a reachable state, by a script or
  by a function that it calls, before or after any awaits, returns the value that the component itself last
  set before the call, or else the one from its closest ancestor that set the key. `ctxAt w.log` for the
  ancestors says that this is the final value of the ancestors: whatever they set, they had set before the
  child was created. -/
theorem get_context {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {t : Tag} {key : Nat} {r : Option V} {l1 l2 : List (Ent V)}
    (hl : w.log = l1 ++ .act t (.getCtx key r) :: l2) :
    ∃ up, Anc P l1 t.own (t.own :: up) ∧ r = (lastOf (setOf t.own key) l1).or (ctxAt w.log up key) := by
  have j := (reach_inv h).j
  obtain ⟨-, -, ch, h1, h2⟩ := j.good l1 _ l2 hl
  -- the template of every ancestor has a node that was created before
  have above : ∀ {c : Nat} {ch : List Nat}, Anc P l1 c ch → ∃ up, ch = c :: up ∧ ∀ a ∈ up, ∃ i, .place a i ∈ l1 := by
    intro c ch ha
    induction ha with
    | root => exact ⟨[], rfl, by simp⟩
    | child _ _ hp ih =>
      obtain ⟨up, rfl, hu⟩ := ih
      refine ⟨_, rfl, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, hp⟩
      · exact hu x hx
  obtain ⟨up, rfl, hu⟩ := above h1
  refine ⟨up, h1, ?_⟩
  have key2 : ∀ a ∈ up, lastOf (setOf a key) w.log = lastOf (setOf a key) l1 := by
    intro a ha
    obtain ⟨i, hi⟩ := hu a ha
    have hnone : (Ent.act t (Act.getCtx key r) :: l2).filterMap (setOf a key) = [] := by
      refine List.filterMap_eq_nil_iff.2 (fun e he => ?_)
      cases hs : setOf a key e with
      | none => rfl
      | some v =>
        obtain ⟨m1, m2, hm⟩ := List.append_of_mem he
        cases e with
        | act t' x =>
          cases x with
          | setCtx k' v' =>
            simp only [setOf] at hs
            split at hs
            · rename_i ht
              have hl' : w.log = (l1 ++ m1) ++ .act t' (.setCtx k' v') :: m2 := by rw [hl, hm, List.append_assoc]
              have := (set_context_before h hl').2.2 i
              rw [ht.1] at this
              exact absurd (List.mem_append_left _ hi) this
            · cases hs
          | _ => cases hs
        | _ => cases hs
    unfold lastOf; rw [hl, List.filterMap_append, hnone, List.append_nil]
  have : ctxAt w.log up key = ctxAt l1 up key := by
    unfold ctxAt
    clear h1 hu h2
    induction up with
    | nil => rfl
    | cons a up ih =>
      simp only [List.findSome?_cons]
      rw [key2 a List.mem_cons_self, ih (fun b hb => key2 b (List.mem_cons_of_mem _ hb))]
  rw [this, h2]
  simp only [ctxAt, List.findSome?_cons]
  cases lastOf (setOf t.own key) l1 <;> rfl

/-- **After a top-level await, the context functions find the context** (async.script.context-restored):
  `lifecycle_outside_component` is thrown only where the context is lost (`Pos.lost`: after an await of a function,
  and outside of components), never by a script or by the synchronous part of a function that it calls. -/
theorem context_found {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {t : Tag} (ht : .act t (.throw .outside) ∈ w.log) :
    t.pos = .lost ∧ t.kind ≠ .script := by
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem ht
  obtain ⟨h1, h2⟩ := (reach_inv h).j.good l1 _ l2 hl
  have h2 : t.pos = .lost := h2
  exact ⟨h2, by simpa only [TagOk, h2] using h1⟩

/-- Code that reaches a call of `setContext` synchronously, whatever it reads. -/
inductive ReachesSet : Code V → Prop where
  | here {key v k} : ReachesSet (.setCtx key v k)
  | say {v k} : ReachesSet k → ReachesSet (.say v k)
  | read {r k} : (∀ v, ReachesSet (k v)) → ReachesSet (.read r k)
  | expose {x r k} : ReachesSet k → ReachesSet (.expose x r k)
  | getCtx {key k} : (∀ r, ReachesSet (k r)) → ReachesSet (.getCtx key k)
  | call {f k} : ReachesSet k → ReachesSet (.call f k)

/-- **`setContext` throws `set_context_after_init` after the synchronous initialisation** (async.script.set-context), also
  in the functions that a step calls, on the client and on the server; it sets nothing. -/
theorem set_context_throws (srv : Bool) (own c : Nat) {code : Code V} (hr : ReachesSet code) : ∀ (kd : Kind) (pos : Pos) (w : W V),
    w.amb.comp = some c → (∀ a, (w.comps a).made = true → (w.comps a).inited = true) → (w.comps c).made = true →
    (exec srv own kd pos code w).2 = .err .setCtx ∧ (exec srv own kd pos code w).1.log.getLast? = some (.act ⟨own, kd, pos⟩ (.throw .setCtx)) ∧
      ∀ a, (w.comps a).made = true → ((exec srv own kd pos code w).1.comps a).map = (w.comps a).map := by
  -- no code can set a context
  have maps : ∀ (code : Code V) (kd : Kind) (pos : Pos) (w : W V), (∀ d, w.amb.comp = some d → (w.comps d).inited = true) →
      ∀ a, ((exec srv own kd pos code w).1.comps a).map = (w.comps a).map := by
    intro code
    induction code with
    | ret r => intro kd pos w _ a; rfl
    | say v k ih => intro kd pos w hi a; exact ih _ _ (w.act _ _) hi a
    | fail v => intro kd pos w _ a; rfl
    | read r k ih => intro kd pos w hi a; exact ih _ _ _ (w.act _ _) hi a
    | expose x r k ih =>
      intro kd pos w hi a
      refine (ih _ _ _ ?_ a).trans ?_
      · intro d hd; have := hi d hd; simp only [W.act, W.emit, W.upd]; split <;> exact this
      · simp only [W.act, W.emit, W.upd]; split <;> rfl
    | getCtx key k ih =>
      intro kd pos w hi a; simp only [exec]; split
      · rfl
      · exact ih _ _ _ (w.act _ _) hi a
    | setCtx key v k ih =>
      intro kd pos w hi a; simp only [exec]; split
      · rfl
      · rename_i d hd; rw [hi d hd]; rfl
    | await p k ih => intro kd pos w hi a; simp only [exec]; show ((w.enter kd).comps a).map = _; rw [enter_comps]
    | der p dep k ih =>
      intro kd pos w hi a; simp only [exec]; split <;> (show ((w.enter kd).comps a).map = _; rw [enter_comps])
    | call f k ihf ihk =>
      intro kd pos w hi a; simp only [exec]
      have s := exec_same srv own f .func pos (w.act ⟨own, kd, pos⟩ .call)
      have q := ihf .func pos (w.act ⟨own, kd, pos⟩ .call) hi a
      have hi' : ∀ d, (exec srv own .func pos f (w.act ⟨own, kd, pos⟩ .call)).1.amb.comp = some d → ((exec srv own .func pos f (w.act ⟨own, kd, pos⟩ .call)).1.comps d).inited = true := by
        intro d hd; rw [s.comp] at hd; exact (s.inited d).trans (hi d hd)
      refine (ihk _ _ _ ?_ a).trans ?_
      · split <;> exact hi'
      · split <;> exact q
    | awaitCall f k ihf ihk =>
      intro kd pos w hi a; simp only [exec]
      have c1 : (w.enter kd).comps = w.comps := enter_comps w kd
      refine (ihf _ _ _ ?_ a).trans (by show ((w.enter kd).comps a).map = _; rw [c1])
      intro d hd
      show ((w.enter kd).comps d).inited = true
      rw [c1]; refine hi d ?_
      rw [← hd]; unfold W.enter; split <;> rfl
  induction hr with
  | here =>
    intro kd pos w ha hi hm
    simp only [exec, ha, hi c hm, ite_true]
    exact ⟨by trivial, by simp [W.act, W.emit], fun _ _ => rfl⟩
  | say _ ih => intro kd pos w ha hi hm; exact ih _ _ (w.act _ _) ha hi hm
  | read _ ih => intro kd pos w ha hi hm; exact ih _ _ _ (w.act _ _) ha hi hm
  | getCtx _ ih => intro kd pos w ha hi hm; simp only [exec, ha]; exact ih _ _ _ (w.act _ _) ha hi hm
  | @expose x r k _ ih =>
    intro kd pos w ha hi hm
    have cu : ∀ {β : Type} (f : Comp V → β), (∀ s j, f { s with bind := j } = f s) → ∀ a,
        f (((w.act ⟨own, kd, pos⟩ (.expose x r)).upd own (fun s => { s with bind := fun y => if y = x then some r else s.bind y })).comps a) = f (w.comps a) := by
      intro β f h a; simp only [W.act, W.emit, W.upd]; split
      · exact h _ _
      · rfl
    obtain ⟨h1, h2, h3⟩ := ih kd pos ((w.act ⟨own, kd, pos⟩ (.expose x r)).upd own (fun s => { s with bind := fun y => if y = x then some r else s.bind y })) ha
      (fun a h => (cu Comp.inited (fun _ _ => rfl) a).trans (hi a ((cu Comp.made (fun _ _ => rfl) a).symm.trans h))) ((cu Comp.made (fun _ _ => rfl) c).trans hm)
    exact ⟨h1, h2, fun a h => (h3 a ((cu Comp.made (fun _ _ => rfl) a).trans h)).trans (cu Comp.map (fun _ _ => rfl) a)⟩
  | @call f k _ ih =>
    intro kd pos w ha hi hm
    simp only [exec]
    have s := exec_same srv own f .func pos (w.act ⟨own, kd, pos⟩ .call)
    have q := maps f .func pos (w.act ⟨own, kd, pos⟩ .call) (fun d hd => by
      rw [show (w.act ⟨own, kd, pos⟩ .call).amb.comp = w.amb.comp from rfl, ha] at hd; cases hd; exact hi c hm)
    have go : ∀ w1 : W V, w1.comps = (exec srv own .func pos f (w.act ⟨own, kd, pos⟩ .call)).1.comps → w1.amb = (exec srv own .func pos f (w.act ⟨own, kd, pos⟩ .call)).1.amb →
        (exec srv own kd pos k w1).2 = .err .setCtx ∧ (exec srv own kd pos k w1).1.log.getLast? = some (.act ⟨own, kd, pos⟩ (.throw .setCtx)) ∧
          ∀ a, (w.comps a).made = true → ((exec srv own kd pos k w1).1.comps a).map = (w.comps a).map := by
      intro w1 e1 e2
      obtain ⟨h1, h2, h3⟩ := ih kd pos w1 (by rw [e2, s.comp]; exact ha) (fun a h => by rw [e1] at h ⊢; exact (s.inited a).trans (hi a ((s.made a).symm.trans h)))
        (by rw [e1]; exact (s.made c).trans hm)
      exact ⟨h1, h2, fun a h => (h3 a (by rw [e1]; exact (s.made a).trans h)).trans (by rw [e1]; exact q a)⟩
    split <;> exact go _ rfl rfl

/-- **An error of `setContext` in a step goes to the error boundary** (async.script.set-context, step 4 of
  sec-runscriptsteps). In a reachable state, let the script of a component that is not destroyed be suspended at an
  await of its own whose value `r` is there, and let the rest `g r` reach `setContext`. When the script resumes,
  the error `set_context_after_init` is reported as an error of the component (on the server: the render rejects with it),
  nothing of the script runs after it, and no context changes. -/
theorem set_context_reported {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {n : Nat} {t : Thread V} {g : Frame V} {r : Ref V}
    (ht : w.threads[n]? = some t) (hk : t.kind = .script) (hf : t.frames = [g]) (hd : (w.comps t.own).dead = false)
    (hr : w.result t.wait = some (.ok r)) (hs : ReachesSet (g r)) :
    ∃ l, (step P w (.resume n)).log = l ++ [.act ⟨t.own, .script, .step t.own⟩ (.throw .setCtx), .report t.own .setCtx] ∧
      (∀ a, (w.comps a).made = true → ((step P w (.resume n)).comps a).map = (w.comps a).map) ∧
      ∀ a, ((step P w (.resume n)).comps a).dead = true := by
  have i := reach_inv h
  have tm : t ∈ w.scripts := List.mem_filter.2 ⟨List.mem_of_getElem? ht, by simp [Thread.isScript, hk]⟩
  obtain ⟨-, m1, m2, -⟩ := i.k.thr t tm
  obtain ⟨h1, h2, h3⟩ := set_context_throws P.srv t.own t.own hs .script (.step t.own)
    (({ w with threads := w.threads.eraseIdx n, amb := ⟨some t.own, true⟩ } : W V).act ⟨t.own, .script, .step t.own⟩ (.got r)) rfl
    (fun a ha => (i.mi a).symm.trans ha) m1
  simp only [step, ht, hr, resume, hk, hf, resumeF, ite_true, hd, Bool.false_eq_true, ite_false, m2]
  generalize exec P.srv t.own .script (.step t.own) (g r) (({ w with threads := w.threads.eraseIdx n, amb := ⟨some t.own, true⟩ } : W V).act ⟨t.own, .script, .step t.own⟩ (.got r)) = x at h1 h2 h3
  obtain ⟨w1, o⟩ := x
  simp only at h1 h2 h3
  subst h1
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 h2
  exact ⟨l, by simp [finish, W.emit, hl], h3, fun _ => rfl⟩

/-! ## async.script.destroyed -/

theorem resumeF_dead {srv : Bool} {own c : Nat} {kd : Kind} {sv : Amb} : ∀ (fs : List (Frame V)) (r : Ref V) (w : W V), (w.comps c).dead = true →
    let x := resumeF srv own kd sv r fs w
    sacts c x.1.log = sacts c w.log ∧ (∀ y, .report c y ∈ x.1.log ↔ .report c y ∈ w.log) ∧ (∀ a, (x.1.comps a).dead = (w.comps a).dead)
  | [], _, _, _ => ⟨rfl, fun _ => Iff.rfl, fun _ => rfl⟩
  | [k], r, w, hd => by
    have key : ∀ (kd' : Kind) (pos : Pos) (w0 : W V), w0.log = w.log → w0.comps = w.comps → ¬(own = c ∧ kd' = .script) →
        sacts c (exec srv own kd' pos (k r) (w0.act ⟨own, kd', pos⟩ (.got r))).1.log = sacts c w.log ∧
        (∀ y, .report c y ∈ (exec srv own kd' pos (k r) (w0.act ⟨own, kd', pos⟩ (.got r))).1.log ↔ .report c y ∈ w.log) ∧
        (∀ a, ((exec srv own kd' pos (k r) (w0.act ⟨own, kd', pos⟩ (.got r))).1.comps a).dead = (w.comps a).dead) := by
      intro kd' pos w0 e1 e2 hn
      have s := (same_act w0 ⟨own, kd', pos⟩ (.got r)).trans (exec_same srv own (k r) kd' pos (w0.act ⟨own, kd', pos⟩ (.got r)))
      obtain ⟨l, hl, hl2⟩ := s.log
      refine ⟨?_, fun y => ?_, fun a => (s.dead a).trans (by rw [e2])⟩
      · rw [exec_sacts_other _ _ _ _ _ _ _ hn, sacts_act, ite_eq_right hn, List.append_nil, e1]
      · rw [hl, e1, List.mem_append]
        exact ⟨fun h => h.elim id (fun h => by obtain ⟨t, a, he⟩ := hl2 _ h; cases he), .inl⟩
    simp only [resumeF]
    split
    · split
      · exact ⟨rfl, fun _ => Iff.rfl, fun _ => rfl⟩
      · rename_i hn
        exact key .script (.step own) _ rfl rfl (fun h => hn (by rw [h.1]; exact hd))
    · rename_i hk; exact key kd .lost w rfl rfl (fun h => hk h.2)
  | k :: k2 :: fs, r, w, hd => by
    have s := (same_act w ⟨own, .func, .lost⟩ (.got r)).trans (exec_same srv own (k r) .func .lost (w.act ⟨own, .func, .lost⟩ (.got r)))
    have hs : sacts c (exec srv own .func .lost (k r) (w.act ⟨own, .func, .lost⟩ (.got r))).1.log = sacts c w.log := by
      rw [exec_sacts_other _ _ _ _ _ _ _ (by simp), sacts_act]; simp
    obtain ⟨l, hl, hl2⟩ := s.log
    have hrep : ∀ y, .report c y ∈ (exec srv own .func .lost (k r) (w.act ⟨own, .func, .lost⟩ (.got r))).1.log ↔ .report c y ∈ w.log := by
      intro y; rw [hl, List.mem_append]
      exact ⟨fun h => h.elim id (fun h => by obtain ⟨t, a, he⟩ := hl2 _ h; cases he), .inl⟩
    have hdd := s.dead
    simp only [resumeF]
    generalize exec srv own .func .lost (k r) (w.act ⟨own, .func, .lost⟩ (.got r)) = x at hs hrep hdd
    obtain ⟨w1, o⟩ := x
    cases o with
    | fin r' =>
      obtain ⟨q1, q2, q3⟩ := resumeF_dead (srv := srv) (own := own) (c := c) (kd := kd) (sv := sv) (k2 :: fs) r' w1 ((hdd c).trans hd)
      exact ⟨q1.trans hs, fun y => (q2 y).trans (hrep y), fun a => (q3 a).trans (hdd a)⟩
    | susp wt gs => exact ⟨hs, hrep, hdd⟩
    | err e => exact ⟨hs, hrep, hdd⟩
    | stop => exact ⟨hs, hrep, hdd⟩

/-- A script whose component is destroyed never ends with an exception or a new suspension. -/
theorem resumeF_dead_stop {srv : Bool} {own : Nat} {sv : Amb} : ∀ (fs : List (Frame V)) (r : Ref V) (w : W V), (w.comps own).dead = true →
    ∀ e, (resumeF srv own .script sv r fs w).2 ≠ .err e
  | [], _, _, _, _ => by simp [resumeF]
  | [k], r, w, hd, e => by simp [resumeF, hd]
  | k :: k2 :: fs, r, w, hd, e => by
    have s := (same_act w ⟨own, .func, .lost⟩ (.got r)).trans (exec_same srv own (k r) .func .lost (w.act ⟨own, .func, .lost⟩ (.got r)))
    have hdd := (s.dead own).trans hd
    simp only [resumeF]
    generalize exec srv own .func .lost (k r) (w.act ⟨own, .func, .lost⟩ (.got r)) = x at hdd
    obtain ⟨w1, o⟩ := x
    simp only at hdd
    cases o with
    | fin r' => exact resumeF_dead_stop (k2 :: fs) r' w1 hdd e
    | susp wt gs => simp
    | err e => simp [hdd]
    | stop => simp

theorem finish_quiet {own c : Nat} {kd : Kind} {sv : Option Amb} {w : W V} {o : Out V} (hd : (w.comps c).dead = true)
    (h : ¬(own = c ∧ kd = .script) ∨ ∀ e, o ≠ .err e) :
    let x := finish own kd sv (w, o)
    sacts c x.log = sacts c w.log ∧ (∀ y, .report c y ∈ x.log → .report c y ∈ w.log) ∧ (x.comps c).dead = true := by
  cases o with
  | fin r =>
    simp only [finish]; split
    · refine ⟨rfl, fun _ h => h, ?_⟩; simp only [W.upd]; split <;> exact hd
    · exact ⟨rfl, fun _ h => h, hd⟩
  | susp wt fs => exact ⟨rfl, fun _ h => h, hd⟩
  | stop => exact ⟨rfl, fun _ h => h, hd⟩
  | err e =>
    have h : ¬(own = c ∧ kd = .script) := h.elim id (fun h => absurd rfl (h e))
    simp only [finish]; split
    · rename_i hk
      refine ⟨by simp [W.emit, sacts, sactOf], fun y hy => ?_, rfl⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact hy
      · cases List.mem_singleton.1 hy; exact absurd ⟨rfl, hk⟩ h
    · refine ⟨by simp [W.emit, sacts, sactOf], fun y hy => ?_, hd⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact hy
      · cases List.mem_singleton.1 hy

/-- What an event does to a component that is destroyed. -/
theorem step_dead {P : Prog V} {w : W V} {c : Nat} (hd : (w.comps c).dead = true) (e : Ev V) :
    sacts c (step P w e).log = sacts c w.log ∧ (∀ y, .report c y ∈ (step P w e).log → .report c y ∈ w.log) ∧ ((step P w e).comps c).dead = true := by
  have other : ∀ (own : Nat) (kd : Kind) (pos : Pos) (code : Code V) (w0 : W V), (w0.comps c).dead = true → ¬(own = c ∧ kd = .script) →
      sacts c (finish own kd none (exec P.srv own kd pos code w0)).log = sacts c w0.log ∧
      (∀ y, .report c y ∈ (finish own kd none (exec P.srv own kd pos code w0)).log → .report c y ∈ w0.log) ∧
      ((finish own kd none (exec P.srv own kd pos code w0)).comps c).dead = true := by
    intro own kd pos code w0 hd hn
    have s := exec_same P.srv own code kd pos w0
    have q := exec_sacts_other P.srv own c code kd pos w0 hn
    obtain ⟨l, hl, hl2⟩ := s.log
    obtain ⟨f1, f2, f3⟩ := finish_quiet (sv := none) (o := (exec P.srv own kd pos code w0).2) ((s.dead c).trans hd) (.inl hn)
    refine ⟨f1.trans q, fun y hy => ?_, f3⟩
    have := f2 y hy
    rw [hl, List.mem_append] at this
    exact this.elim id (fun h => by obtain ⟨t, a, he⟩ := hl2 _ h; cases he)
  have crea : ∀ (a : Nat) (w0 : W V), (w0.comps c).dead = true → a ≠ c → sacts c (create P a w0).log = sacts c w0.log ∧
      (∀ y, .report c y ∈ (create P a w0).log → .report c y ∈ w0.log) ∧ ((create P a w0).comps c).dead = true := by
    intro a w0 hd hac
    simp only [create]
    generalize (a :: (match w0.amb.comp with | some p => (w0.comps p).chain | none => []) : List Nat) = ch
    have hd1 : ((({ (w0.emit (.create a)).upd a (fun s => { s with made := true, chain := ch }) with amb := ⟨some a, false⟩ } : W V)).comps c).dead = true := by
      simp only [W.upd]; split <;> exact hd
    obtain ⟨h1, h2, h3⟩ := other a .script (.pre a) (P.script a) _ hd1 (fun h => hac h.1)
    refine ⟨h1.trans (by simp [W.upd, W.emit, sacts, sactOf]), fun y hy => ?_, ?_⟩
    · have := h2 y hy
      simpa [W.upd, W.emit] using this
    · simp only [W.upd]; split <;> exact h3
  cases e with
  | mount =>
    simp only [step]; split
    · exact ⟨rfl, fun _ h => h, hd⟩
    · rename_i hm
      refine crea 0 w hd (fun h => hm ?_)
      rw [h]; simp [hd]
  | place a i =>
    simp only [step]; split
    · exact ⟨rfl, fun _ h => h, hd⟩
    · split
      · have h1 : sacts c ((w.emit (.place a i)).upd a (fun s => { s with placed := fun j => decide (j = i) || s.placed j })).log = sacts c w.log := by simp [W.upd, W.emit, sacts, sactOf]
        have h2 : ∀ y, .report c y ∈ ((w.emit (.place a i)).upd a (fun s => { s with placed := fun j => decide (j = i) || s.placed j })).log → .report c y ∈ w.log := by
          intro y hy; simpa [W.upd, W.emit] using hy
        have h3 : (((w.emit (.place a i)).upd a (fun s => { s with placed := fun j => decide (j = i) || s.placed j })).comps c).dead = true := by
          simp only [W.upd]; split <;> exact hd
        generalize (w.emit (.place a i)).upd a (fun s => { s with placed := fun j => decide (j = i) || s.placed j }) = w1 at h1 h2 h3
        split
        · exact ⟨h1, h2, h3⟩
        · split
          · exact ⟨h1, h2, h3⟩
          · rename_i b _ _ _ hm
            obtain ⟨q1, q2, q3⟩ := crea b { w1 with amb := ⟨some a, false⟩ } h3 (fun h => hm (by rw [h]; simp [h3]))
            exact ⟨q1.trans h1, fun y hy => h2 y (q2 y hy), q3⟩
      · exact ⟨rfl, fun _ h => h, hd⟩
  | settle q r =>
    simp only [step]; split
    · exact ⟨rfl, fun _ h => h, hd⟩
    · exact ⟨by simp [deliver, W.emit, sacts, sactOf], fun y hy => by simpa [deliver, W.emit] using hy, hd⟩
  | handler a f =>
    simp only [step]; split
    · exact ⟨rfl, fun _ h => h, hd⟩
    · exact other a .func .lost f w hd (by simp)
  | module m f => exact other m .mod .lost f w hd (by simp)
  | write i v =>
    simp only [step]; split
    · exact ⟨rfl, fun _ h => h, hd⟩
    · split
      · exact ⟨rfl, fun _ h => h, hd⟩
      · refine ⟨?_, fun y hy => ?_, hd⟩
        · simp only [deliver, sacts, List.filterMap_append, List.filterMap_map]
          refine (congrArg _ (List.filterMap_eq_nil_iff.2 (fun x _ => rfl))).trans (List.append_nil _)
        · simpa [deliver] using hy
  | destroy a =>
    simp only [step]; split
    · exact ⟨rfl, fun _ h => h, hd⟩
    · refine ⟨by simp [W.emit, sacts, sactOf], fun y hy => by simpa [W.emit] using hy, ?_⟩
      show (if _ then _ else _ : Comp V).dead = true
      split
      · rfl
      · exact hd
  | reveal =>
    simp only [step]; split
    · exact ⟨rfl, fun _ h => h, hd⟩
    · exact ⟨by simp [W.emit, sacts, sactOf], fun y hy => by simpa [W.emit] using hy, hd⟩
  | resume n =>
    simp only [step]; split
    · exact ⟨rfl, fun _ h => h, hd⟩
    · rename_i t ht
      split
      · exact ⟨rfl, fun _ h => h, hd⟩
      · rename_i r hr
        cases r with
        | error e =>
          simp only [resume]; split
          · exact ⟨rfl, fun _ h => h, hd⟩
          · rename_i hn
            exact finish_quiet (w := { w with threads := w.threads.eraseIdx n }) hd (.inl (fun h => hn ⟨h.2, by rw [h.1]; exact hd⟩))
        | ok r =>
          obtain ⟨q1, q2, q3⟩ := resumeF_dead (srv := P.srv) (own := t.own) (kd := t.kind) (sv := t.saved) t.frames r { w with threads := w.threads.eraseIdx n } hd
          have hcase : ¬(t.own = c ∧ t.kind = .script) ∨ ∀ e, (resumeF P.srv t.own t.kind t.saved r t.frames { w with threads := w.threads.eraseIdx n }).2 ≠ .err e := by
            by_cases h : t.own = c ∧ t.kind = .script
            · right; rw [h.2]; exact resumeF_dead_stop _ _ _ (by rw [h.1]; exact hd)
            · exact .inl h
          obtain ⟨f1, f2, f3⟩ := finish_quiet (own := t.own) (sv := some t.saved) ((q3 c).trans hd) hcase
          exact ⟨f1.trans q1, fun y hy => (q2 y).1 (f2 y hy), f3⟩

/-- **When a component is destroyed, the rest of its script does not run and no error is reported for it**
  (async.script.destroyed). After any events on the client, let the component `c` be destroyed, and let `a` be `c` or a
  descendant of it. Then, whatever happens afterwards, whether the promises for which the script of `a` waits fulfill
  or reject, the top level of the script does nothing more, and no error of it is reported. -/
theorem destroyed_silent {P : Prog V} (hP : P.srv = false) {w : W V} {c a : Nat} (ha : a = c ∨ c ∈ (w.comps a).chain) (es : List (Ev V)) :
    sacts a (run P (step P w (.destroy c)) es).log = sacts a w.log ∧
      ∀ y, .report a y ∈ (run P (step P w (.destroy c)) es).log → .report a y ∈ w.log := by
  have hd : ((step P w (.destroy c)).comps a).dead = true := by
    simp only [step, hP, Bool.false_eq_true, ite_false]
    show (if _ then _ else _ : Comp V).dead = true
    rw [ite_eq_left ha]
  have h0 : sacts a (step P w (.destroy c)).log = sacts a w.log ∧ ∀ y, .report a y ∈ (step P w (.destroy c)).log → .report a y ∈ w.log := by
    simp only [step, hP, Bool.false_eq_true, ite_false]
    exact ⟨by simp [W.emit, sacts, sactOf], fun y hy => by simpa [W.emit] using hy⟩
  have go : ∀ (es : List (Ev V)) {w : W V}, (w.comps a).dead = true → sacts a (run P w es).log = sacts a w.log ∧
      ∀ y, .report a y ∈ (run P w es).log → .report a y ∈ w.log := by
    intro es
    induction es with
    | nil => intro w _; exact ⟨rfl, fun _ h => h⟩
    | cons e es ih =>
      intro w hd
      obtain ⟨h1, h2, h3⟩ := step_dead (P := P) hd e
      obtain ⟨q1, q2⟩ := ih h3
      exact ⟨q1.trans h1, fun y hy => h2 y (q2 y hy)⟩
  obtain ⟨q1, q2⟩ := go es hd
  exact ⟨q1.trans h0.1, fun y hy => h0.2 y (q2 y hy)⟩

/-! ## async.script.exports -/

/-- **The instance has the value of the last assignment that has run** (async.script.exports): an exported variable is
  available on the component instance exactly when an assignment of it has been executed. -/
theorem instance_eq {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {c x : Nat} (hx : x ∈ P.exports c) :
    w.instance P c x = lastOf (expOf c x) w.log := by
  rw [W.instance, ite_eq_left hx]; exact (reach_inv h).j.bind c x

/-- **An export is available once its step has run** (async.script.exports). -/
theorem export_available {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {c x : Nat} (hx : x ∈ P.exports c) {r : Ref V}
    (hr : .expose x r ∈ sacts c w.log) : ∃ r', w.instance P c x = some r' := by
  rw [instance_eq h hx]
  obtain ⟨e, he, he2⟩ := List.mem_filterMap.1 hr
  cases e with
  | act t a =>
    simp only [sactOf] at he2
    split at he2
    · rename_i ht; cases he2; exact lastOf_isSome he (b := r) (by simp [expOf, ht.1])
    · cases he2
  | _ => cases he2

/-- The variable `x` is declared before the first top-level await of a script. -/
inductive Early (x : Nat) : Code V → Prop where
  | here {r k} : Early x (.expose x r k)
  | say {v k} : Early x k → Early x (.say v k)
  | read {r k} : (∀ v, Early x (k v)) → Early x (.read r k)
  | expose {y r k} : Early x k → Early x (.expose y r k)
  | getCtx {key k} : (∀ r, Early x (k r)) → Early x (.getCtx key k)
  | setCtx {key v k} : Early x k → Early x (.setCtx key v k)
  | call {f k} : Early x k → Early x (.call f k)

theorem Path.early {s : Code V} {as : List (Act V)} {e : End V} {x : Nat} (p : Path false s as e) (h : Early x s) : ∃ r, .expose x r ∈ as := by
  generalize hb : false = b at p
  have cons : ∀ {a : Act V} {as : List (Act V)}, (∃ r, .expose x r ∈ as) → ∃ r, .expose x r ∈ a :: as :=
    fun ⟨r, hr⟩ => ⟨r, List.mem_cons_of_mem _ hr⟩
  induction p with
  | ret => cases h
  | fail => cases h
  | setLate => cases hb
  | await => cases h
  | awaited => cases h
  | der => cases h
  | derived => cases h
  | awaitCall => cases h
  | called => cases h
  | say _ ih => cases h with | say h => exact cons (ih h hb)
  | read _ ih => cases h with | read h => exact cons (ih (h _) hb)
  | getCtx _ ih => cases h with | getCtx h => exact cons (ih (h _) hb)
  | setCtx _ ih => cases h with | setCtx h => exact cons (ih h hb)
  | call _ ih => cases h with | call h => exact cons (ih h hb)
  | expose _ ih =>
    cases h with
    | here => exact ⟨_, List.mem_cons_self⟩
    | expose h => exact cons (ih h hb)

/-- **The exports declared before the first step are available as in a synchronous script** (async.script.exports): as
  soon as the instance exists. -/
theorem export_early {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {c x : Nat} (hx : x ∈ P.exports c)
    (hc : (w.comps c).made = true) (he : Early x (P.script c)) : ∃ r, w.instance P c x = some r := by
  obtain ⟨e, p, -⟩ := script_follows h hc
  obtain ⟨r, hr⟩ := p.early he
  exact export_available h hx hr

end

end SvelteAsync.Pkg08Async08
