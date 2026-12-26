/-
  Annex D.1, package 14-element-directives-06: the requirements of `use:` directives:
  use.untracked, use.not-reapplied, use.update, use.update.tracked, use.effect-context.

  Clause references: sec-applyaction, sec-use-directive-runtime.
-/
import SvelteReactivity.Pkg14ElementDirectives06Flush

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg14ElementDirectives06

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.XSim (VR)

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X R} (h : Host V X)

/-! ### The events of an applied action -/

/-- The events of an update effect whose re-evaluations give the values `vs`, when `prev` is the value of
  the last invocation of `update` (`none` before the first one): each value invokes `update` with it
  exactly when `needs` says so (step 1.c.iii.3 of sec-applyaction). -/
def trace (h : Host V X) (j : Nat) (f : V) : Option V → List V → List (Ev V X)
  | _, [] => []
  | prev, v :: vs => if h.needs prev v then .param j v :: .update j f v :: trace h j f (some v) vs else .param j v :: trace h j f prev vs

/-- The moves of an applied action are re-evaluations: its function, `update` and `destroy` stay. -/
theorem moves_use {el j : Nat} : ∀ {v v' : Vis V X} {l : List (Ev V X)}, Moves h el j v l v' → ∀ {f u dd}, v = .use f u dd →
    match u with
    | none => l = [] ∧ v' = v
    | some (un, pr) => ∃ vs pr', l = trace h j f pr vs ∧ v' = .use f (some (un, pr')) dd := by
  intro v v' l hm
  induction hm with
  | nil s =>
    intro f u dd hv
    subst hv
    cases u with
    | none => exact ⟨rfl, rfl⟩
    | some u => exact ⟨[], u.2, rfl, rfl⟩
  | cons hm hms ih =>
    intro f u dd hv
    subst hv
    cases hm with
    | idle => exact ih rfl
    | same _ _ un pr v hn =>
      obtain ⟨vs, pr', h1, h2⟩ := ih rfl
      exact ⟨v :: vs, pr', by simp [trace, hn, h1], h2⟩
    | update _ _ un pr v hn =>
      obtain ⟨vs, pr', h1, h2⟩ := ih rfl
      exact ⟨v :: vs, pr', by simp [trace, hn, h1], h2⟩

/-- The whole life of a `use:` directive until its element is removed: nothing; or the action reference
  was `undefined` or `null` or an exception was thrown before the call; or the action was called
  once, and nothing else happens; or it was called once, the parameter was evaluated by the update
  effect, without an invocation of `update`, and re-evaluations follow. -/
theorem moves_pend {el j : Nat} : ∀ {v v' : Vis V X} {l : List (Ev V X)}, Moves h el j v l v' → v = .pend →
    (l = [] ∧ v' = .pend) ∨ (∃ f, l = [] ∧ v' = .use f none none) ∨
    (∃ f arg dd, l = [.action j f arg el] ∧ v' = .use f none dd) ∨
    (∃ f arg dd v0 un vs pr, l = .action j f arg el :: .init j v0 :: trace h j f none vs ∧ v' = .use f (some (un, pr)) dd) := by
  intro v v' l hm
  induction hm with
  | nil s => intro hv; exact Or.inl ⟨rfl, hv⟩
  | cons hm hms ih =>
    intro hv
    subst hv
    cases hm with
    | idle => exact ih rfl
    | fail f =>
      obtain ⟨h1, h2⟩ := moves_use h hms rfl
      exact Or.inr (Or.inl ⟨f, by simp [h1], h2⟩)
    | call f arg dd =>
      obtain ⟨h1, h2⟩ := moves_use h hms rfl
      exact Or.inr (Or.inr (Or.inl ⟨f, arg, dd, by simp [h1], h2⟩))
    | callUpd f arg dd v0 un =>
      obtain ⟨vs, pr, h1, h2⟩ := moves_use h hms rfl
      exact Or.inr (Or.inr (Or.inr ⟨f, arg, dd, v0, un, vs, pr, by simp [h1], h2⟩))

/-- The history of a directive from the creation of the element, through any operations: the events of
  its moves and, if the element has been removed, those of the destruction of its effects. -/
theorem history (hg : g.Acyclic) (vals : Nat → V) (dirs : List (Dir V X)) (el : Nat) (b : Bool) (ops : List (Op V X)) {j : Nat} {d : Dir V X}
    (hj : dirs[j]? = some d) :
    ∃ v l, Moves h el j (d.start h).vis l v ∧
      ((((mount g h vals dirs el b).runOps g h ops).alive = true ∧ proj j ((mount g h vals dirs el b).runOps g h ops).m.log = l ∧
        ∃ s, ((mount g h vals dirs el b).runOps g h ops).dirs[j]? = some (d, s) ∧ s.vis = v) ∨
       (((mount g h vals dirs el b).runOps g h ops).alive = false ∧
        proj j ((mount g h vals dirs el b).runOps g h ops).m.log = l ++ v.ending j el)) := by
  obtain ⟨a1, a2⟩ := mount_ok (g := g) h hg vals dirs el b
  have t := a1.trans h (runOps_ok h hg ops _ a1.good a2).1
  have hl : since (blank (R := R) h vals dirs el b).m ((mount g h vals dirs el b).runOps g h ops).m = ((mount g h vals dirs el b).runOps g h ops).m.log := by
    simp [since, blank]
  have hb : (blank (R := R) h vals dirs el b).dirs[j]? = some (d, d.start h) := by simp [blank, hj]
  rcases t.track j d _ hb with ⟨c1, s', c2, c3, _⟩ | ⟨_, c1, v, l, c2, c3, _⟩
  · rw [hl] at c3; exact ⟨_, _, c3, Or.inl ⟨c1, rfl, s', c2, rfl⟩⟩
  · rw [hl] at c3; exact ⟨v, l, c2, Or.inr ⟨c1, c3⟩⟩

/-- A call of the action of directive `j`. -/
def Ev.isAction {V X : Type} (j : Nat) : Ev V X → Bool
  | .action i _ _ _ => i == j
  | _ => false

theorem trace_shape (j : Nat) (f : V) : ∀ (vs : List V) (pr : Option V), ∀ e ∈ trace h j f pr vs, (∃ v, e = .param j v) ∨ ∃ v, e = .update j f v
  | [], _, e, he => by simp [trace] at he
  | v :: vs, pr, e, he => by
    rw [trace] at he
    split at he
    · simp only [List.mem_cons] at he
      rcases he with he | he | he
      · exact Or.inl ⟨v, he⟩
      · exact Or.inr ⟨v, he⟩
      · exact trace_shape j f vs _ e he
    · simp only [List.mem_cons] at he
      rcases he with he | he
      · exact Or.inl ⟨v, he⟩
      · exact trace_shape j f vs _ e he

/-! ### use.untracked -/

/-- **use.untracked**, for a whole component: whatever the parameter expression, the action reference and
  the action read, and whatever is written later, the action is called at most once in the life of
  the element. (The code of all functions, the writes of the handlers, and the flushes are
  arbitrary.) -/
theorem use_untracked (hg : g.Acyclic) (vals : Nat → V) (dirs : List (Dir V X)) (el : Nat) (b : Bool) (ops : List (Op V X)) {j : Nat}
    {ref : Code V X} {param : Option (Code V X)} (hj : dirs[j]? = some (.use ref param)) :
    (((mount g h vals dirs el b).runOps g h ops).m.log.filter (Ev.isAction j)).length ≤ 1 := by
  have hf : ∀ l : List (Ev V X), l.filter (Ev.isAction j) = (proj j l).filter (Ev.isAction j) := by
    intro l
    rw [proj, List.filter_filter]
    congr 1
    funext e
    cases e <;> simp [Ev.isAction, Ev.dirOf]
  have htr : ∀ f vs pr, (trace h j f pr vs).filter (Ev.isAction j) = [] := by
    intro f vs pr
    rw [List.filter_eq_nil_iff]
    intro e he
    rcases trace_shape h j f vs pr e he with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> simp [Ev.isAction]
  rw [hf]
  obtain ⟨v, l, h1, h2⟩ := history h hg vals dirs el b ops hj
  have hend : ∀ v : Vis V X, (v.ending j el).filter (Ev.isAction j) = [] := by
    intro v
    rw [List.filter_eq_nil_iff]
    intro e he
    cases v with
    | pend => simp [Vis.ending] at he
    | use f u dd => cases hd : dd.isSome <;> simp [Vis.ending, hd] at he; subst he; simp [Ev.isAction]
    | att cur c =>
      cases c with
      | none => simp [Vis.ending, closing] at he
      | some c =>
        obtain ⟨n, r, t⟩ := c
        cases t <;> simp [Vis.ending, closing] at he
        · subst he; simp [Ev.isAction]
        · rcases he with rfl | rfl <;> simp [Ev.isAction]
  have hl : (l.filter (Ev.isAction j)).length ≤ 1 := by
    rcases moves_pend h h1 rfl with ⟨rfl, _⟩ | ⟨f, rfl, _⟩ | ⟨f, arg, dd, rfl, _⟩ | ⟨f, arg, dd, v0, un, vs, pr, rfl, _⟩
    · simp
    · simp
    · simp [Ev.isAction]
    · simp [Ev.isAction, htr]
  rcases h2 with ⟨_, h2, _⟩ | ⟨_, h2⟩
  · rw [h2]; exact hl
  · rw [h2, List.filter_append, hend, List.append_nil]; exact hl

/-- **use.untracked**, for the effect that calls the action: the run recorded no dependency at all, so
  no change makes it dirty (sec-isdirty). -/
theorem use_untracked_effect {p : Page V X R} (hp : Ready g h p) {j : Nat} {ref : Code V X} {param : Option (Code V X)} {a : App V X}
    (hj : p.dirs[j]? = some (.use ref param, .use (some a))) (d : DS V X R) : a.deps = [] ∧ (stale g a.deps d).1 = false := by
  obtain ⟨_, _, _, h2, _⟩ := hp.good.2 j _ _ hj
  exact ⟨h2, by rw [h2]; rfl⟩

/-! ### use.not-reapplied -/

/-- **use.not-reapplied.** Once the action has been applied, no operation applies one again, whatever
  value the action reference would have now (its signals may have been written: `ops` is
  arbitrary). While the element exists, the function `f` that was called, the `update` and the
  `destroy` of the object that it returned stay the ones in effect: all events of the directive
  are re-evaluations of the parameter and invocations of that `update`. -/
theorem use_not_reapplied (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {ref : Code V X} {param : Option (Code V X)} {a : App V X}
    (hj : p.dirs[j]? = some (.use ref param, .use (some a))) (ops : List (Op V X)) :
    (∀ f arg el, .action j f arg el ∉ since p.m (p.runOps g h ops).m) ∧
    ((p.runOps g h ops).alive = true → ∃ a', (p.runOps g h ops).dirs[j]? = some (.use ref param, .use (some a')) ∧
      a'.f = a.f ∧ a'.upd.map Upd.fn = a.upd.map Upd.fn ∧ a'.destroy = a.destroy ∧
      ∀ e ∈ proj j (since p.m (p.runOps g h ops).m), (∃ v, e = .param j v) ∨ ∃ v, e = .update j a.f v) ∧
    ((p.runOps g h ops).alive = false → ∃ l, proj j (since p.m (p.runOps g h ops).m) = l ++ (if a.destroy.isSome then [.destroy j a.f] else []) ∧
      ∀ e ∈ l, (∃ v, e = .param j v) ∨ ∃ v, e = .update j a.f v) := by
  have t := (runOps_ok h hg ops p hp.good hp.exc).1
  have key : ∀ {l : List (Ev V X)} {v'}, Moves h p.el j (DSt.use (some a)).vis l v' →
      (∀ e ∈ l, (∃ v, e = .param j v) ∨ ∃ v, e = .update j a.f v) ∧ ∃ u', v' = .use a.f u' a.destroy ∧ u'.map (·.1) = a.upd.map Upd.fn := by
    intro l v' hm
    have := moves_use h hm (f := a.f) (u := a.upd.map (fun u => (u.fn, u.prev))) (dd := a.destroy) rfl
    cases hu : a.upd with
    | none =>
      rw [hu] at this
      obtain ⟨h1, h2⟩ := this
      exact ⟨by simp [h1], none, by rw [h2]; simp [DSt.vis, hu], rfl⟩
    | some u =>
      rw [hu] at this
      obtain ⟨vs, pr, h1, h2⟩ := this
      exact ⟨by rw [h1]; exact trace_shape h j a.f vs _, _, h2, rfl⟩
  have hmem : ∀ {l : List (Ev V X)} {f arg el}, .action j f arg el ∈ l → .action j f arg el ∈ proj j l := by
    intro l f arg el he; exact List.mem_filter.mpr ⟨he, by simp [Ev.dirOf]⟩
  rcases t.track j _ _ hj with ⟨c1, s', c2, c3, _⟩ | ⟨_, c1, v, l, c2, c3, _⟩
  · obtain ⟨k1, u', k2, k3⟩ := key c3
    refine ⟨fun f arg el he => ?_, fun _ => ?_, fun hd => ?_⟩
    · rcases k1 _ (hmem he) with ⟨v, hv⟩ | ⟨v, hv⟩ <;> cases hv
    · match s', k2, c2 with
      | .use (some a'), k2, c2 =>
        simp only [DSt.vis, Vis.use.injEq] at k2
        obtain ⟨e1, e2, e3⟩ := k2
        refine ⟨a', c2, e1, ?_, e3, k1⟩
        rw [← k3, ← e2, Option.map_map]; rfl
    · rw [c1, hp.alive] at hd; cases hd
  · obtain ⟨k1, u', k2, k3⟩ := key c2
    subst k2
    refine ⟨fun f arg el he => ?_, fun hd => ?_, fun _ => ⟨l, c3, k1⟩⟩
    · have := hmem he
      rw [c3] at this
      rcases List.mem_append.mp this with he | he
      · rcases k1 _ he with ⟨v, hv⟩ | ⟨v, hv⟩ <;> cases hv
      · cases hd : a.destroy.isSome <;> simp [Vis.ending, hd] at he
    · rw [c1] at hd; cases hd

/-! ### use.update -/

theorem stepA_use {el j : Nat} {ref : Code V X} {param : Option (Code V X)} {s : DSt V X} {m : Mem V X R} :
    stepA g h el j (.use ref param) s m = (s, m) := by
  unfold stepA; split <;> cases s <;> rfl

/-- **use.update.** An action has been applied to a directive with the parameter expression `pc`, and the
  object that it returned has `update` (`a.upd = some u`; `update_of_payload`). If one of the signals
  that the last run of the update effect read has changed when a flush begins, and the flush does
  not end with an exception, then in the flush the parameter expression is evaluated again, to a
  value `v`, and `update` is invoked with `v` exactly when `v` is not SafeEquals to the value of the
  last invocation, or always if there was none (`trace`); `vs` are the values of further
  re-evaluations in the same flush. -/
theorem use_update (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {ref pc : Code V X} {a : App V X} {u : Upd V X}
    (hj : p.dirs[j]? = some (.use ref (some pc), .use (some a))) (hu : a.upd = some u)
    (hd : ∃ x ∈ u.deps, p.m.ds.curVer x.sig ≠ x.ver) {n : Nat} (hf : (p.flush g h (n + 1)).2.Fine) :
    ∃ v vs m0, VerStep p.m.ds m0.ds ∧ (exec g h true true pc [] [] m0).res.toVal = .ok v ∧
      proj j (since p.m (p.flush g h (n + 1)).1.m) = trace h j a.f u.prev (v :: vs) := by
  obtain ⟨r1, r2, r3, r4⟩ := flush_first h hg n p hp hf
  obtain ⟨r, v1, v2, v3, x1, x3, x5, x2, x4, x6⟩ := round_mems h hg hp.good r2 hj
  obtain ⟨x, hx, hne⟩ := hd
  obtain ⟨_, _, _, _, _, h4⟩ := hp.good.2 j _ _ hj
  obtain ⟨u1, _⟩ := h4 u hu
  have e1 : p.st1 g h j (.use ref (some pc)) (.use (some a)) = .use (some a) := by unfold Page.st1; rw [stepA_use]
  have eA : proj j (since (p.memA g h j) (stepA g h p.el j (.use ref (some pc)) (.use (some a)) (p.memA g h j)).2) = [] := by
    rw [stepA_use, since_same rfl]; rfl
  have rb := r.b
  have rc := r.c
  have rg := rb.good
  rw [e1] at rg x4
  obtain ⟨d, w1, w2, w3⟩ := stepB_run h hg (i := j) (ref := ref) (pc := pc) rb.inv (u1.step v2) hu x3 hx (moved_later v2 u1 hx hne)
  obtain ⟨_, _, _, _, g3, _⟩ := rg
  obtain ⟨_, g2⟩ := goodL_split _ _ g3
  rw [hu] at g2
  have q := rerunUpd_ok h hg j a.f pc u { p.memB g h j with ds := d } w2 (GoodL.step w1 (Nat.le_refl _) _ g2)
  have k1 := (killL_ok h hg u.kids { p.memB g h j with ds := d } w2 (GoodL.step w1 (Nat.le_refl _) _ g2)).1
  have hm : VerStep p.m.ds (killL g h u.kids { p.memB g h j with ds := d }).tick.ds := (v2.trans w1).trans k1.vs
  have hproj := r.proj
  rw [eA, e1, w3, List.nil_append] at hproj
  have e2 : p.st2 g h j (.use ref (some pc)) (.use (some a)) = .use (some { a with upd := some (rerunUpd g h j a.f pc u { p.memB g h j with ds := d }).1 }) := by
    unfold Page.st2; rw [e1, w3]
  rw [e2] at hproj rc
  have mC := Moves.one h (stepC_ok h hg p.el j _ _ _ rc.inv rc.good).move
  obtain ⟨s', _, t1, _⟩ := r3.live h r4 r.out
  have hall : proj j (since p.m (p.flush g h (n + 1)).1.m) =
      proj j (since (p.memB g h j) (rerunUpd g h j a.f pc u { p.memB g h j with ds := d }).2) ++
      (proj j (since (p.memC g h j) (stepC g h p.el j (.use ref (some pc)) (.use (some { a with upd := some (rerunUpd g h j a.f pc u { p.memB g h j with ds := d }).1 })) (p.memC g h j)).2) ++
        proj j (since (p.round g h).m (p.flush g h (n + 1)).1.m)) := by
    rw [since_trans r1.step r3.step, proj_append, hproj, List.append_assoc]
  have hvis : (p.st3 g h j (.use ref (some pc)) (.use (some a))).vis =
      (stepC g h p.el j (.use ref (some pc)) (.use (some { a with upd := some (rerunUpd g h j a.f pc u { p.memB g h j with ds := d }).1 })) (p.memC g h j)).1.vis := by
    unfold Page.st3; rw [e2]
  rw [hvis] at t1
  have mm := mC.trans h t1
  obtain ⟨vs, pr', z1, _⟩ := moves_use h mm (f := a.f) (u := some ((rerunUpd g h j a.f pc u { p.memB g h j with ds := d }).1.fn, (rerunUpd g h j a.f pc u { p.memB g h j with ds := d }).1.prev))
    (dd := a.destroy) rfl
  have hs0 : since (p.memB g h j) (rerunUpd g h j a.f pc u { p.memB g h j with ds := d }).2 =
      since { p.memB g h j with ds := d } (rerunUpd g h j a.f pc u { p.memB g h j with ds := d }).2 := rfl
  rcases q.2.2.2.2.2.2.2 with ⟨c1, _⟩ | ⟨v, c0, c1, c2, c3⟩ | ⟨v, c0, c1, c2, c3⟩
  · rw [w3] at x4; exact absurd x4 c1
  · refine ⟨v, vs, _, hm, c3, ?_⟩
    rw [hall, z1, hs0, c2, c1]
    simp [trace, c0]
  · refine ⟨v, vs, _, hm, c3, ?_⟩
    rw [hall, z1, hs0, c2, c1]
    simp [trace, c0]

/-- `update` is not called on mount: in the whole history of a directive, `update` is only invoked after
  the call of the action, after the first evaluation by the update effect (`init`), and right
  after a re-evaluation; the first re-evaluation always invokes it. -/
theorem use_update_history (hg : g.Acyclic) (vals : Nat → V) (dirs : List (Dir V X)) (el : Nat) (b : Bool) (ops : List (Op V X)) {j : Nat}
    {ref : Code V X} {param : Option (Code V X)} (hj : dirs[j]? = some (.use ref param)) :
    ∃ tail, tail.length ≤ 1 ∧ (∀ e ∈ tail, ∃ f, e = .destroy j f) ∧
      (proj j ((mount g h vals dirs el b).runOps g h ops).m.log = tail ∨
       ∃ f arg, proj j ((mount g h vals dirs el b).runOps g h ops).m.log = .action j f arg el :: tail ∨
        ∃ v0 vs, proj j ((mount g h vals dirs el b).runOps g h ops).m.log = .action j f arg el :: .init j v0 :: (trace h j f none vs ++ tail)) := by
  obtain ⟨v, l, h1, h2⟩ := history h hg vals dirs el b ops hj
  have hend : ∀ f u dd, ((Vis.use f u dd : Vis V X).ending j el).length ≤ 1 ∧ ∀ e ∈ (Vis.use f u dd : Vis V X).ending j el, ∃ f, e = .destroy j f := by
    intro f u dd
    cases hd : dd.isSome <;> simp [Vis.ending, hd]
  have hp := moves_pend h h1 rfl
  rcases h2 with ⟨_, h2, _⟩ | ⟨_, h2⟩
  · refine ⟨[], by simp, by simp, ?_⟩
    rw [h2]
    rcases hp with ⟨rfl, _⟩ | ⟨f, rfl, _⟩ | ⟨f, arg, dd, rfl, _⟩ | ⟨f, arg, dd, v0, un, vs, pr, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨f, arg, Or.inl rfl⟩
    · exact Or.inr ⟨f, arg, Or.inr ⟨v0, vs, by simp⟩⟩
  · rw [h2]
    rcases hp with ⟨rfl, rfl⟩ | ⟨f, rfl, rfl⟩ | ⟨f, arg, dd, rfl, rfl⟩ | ⟨f, arg, dd, v0, un, vs, pr, rfl, rfl⟩
    · exact ⟨[], by simp, by simp, Or.inl rfl⟩
    · exact ⟨[], by simp, by simp, Or.inl rfl⟩
    · exact ⟨_, (hend f none dd).1, (hend f none dd).2, Or.inr ⟨f, arg, Or.inl rfl⟩⟩
    · exact ⟨_, (hend f (some (un, pr)) dd).1, (hend f (some (un, pr)) dd).2, Or.inr ⟨f, arg, Or.inr ⟨v0, vs, rfl⟩⟩⟩

/-- The function that the update effect invokes, `u.fn`, is the `update` of an object that a call of the
  applied action `a.f` returned (the invocation is a method call on that object, step 1.c.iii.3.b),
  and the parameter expression that it evaluates is that of the directive. -/
theorem update_of_payload {p : Page V X R} (hp : Ready g h p) {j : Nat} {ref : Code V X} {param : Option (Code V X)} {a : App V X} {u : Upd V X}
    (hj : p.dirs[j]? = some (.use ref param, .use (some a))) (hu : a.upd = some u) :
    param.isSome ∧ ∃ el arg ks m0 hd dc, (exec g h false true (h.action a.f el arg) [] ks m0).res = .obj true u.fn hd dc := by
  obtain ⟨_, _, h1, _, _, h4⟩ := hp.good.2 j _ _ hj
  obtain ⟨_, pc, h2, h3⟩ := h4 u hu
  cases h1
  exact ⟨by rw [h2]; rfl, h3.called⟩

/-- When an exception propagates from the first round of a flush, the flush ends and hands the exception to
  HandleError. -/
theorem flush_fails {p : Page V X R} {x : X} (hx : (p.round g h).m.exc = some x) (n : Nat) :
    p.flush g h (n + 1) = ((p.round g h).fail g h x, .failed x) := by
  unfold Page.flush; simp only [hx]

/-- HandleError (sec-handleerror): the exception is handed to the error boundary, which destroys the
  element, or it leaves the flush. -/
theorem fail_handles (x : X) (p : Page V X R) :
    (p.boundary = true → (p.fail g h x).alive = false ∧ ∃ l, (p.fail g h x).m.log = l ++ [.handled x]) ∧
    (p.boundary = false → (p.fail g h x).m.log = p.m.log ++ [.uncaught x] ∧ (p.fail g h x).alive = p.alive ∧ (p.fail g h x).dirs = p.dirs) := by
  unfold Page.fail
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · dsimp only
    rw [ite_eq_left hb]
    refine ⟨?_, _, rfl⟩
    show (Page.remove g h _).alive = false
    unfold Page.remove
    cases ha : p.alive with
    | true => simp only [ha, ↓reduceIte]
    | false => simp only [ha, Bool.false_eq_true, ↓reduceIte]
  · dsimp only
    rw [ite_eq_right (by simp [hb])]
    exact ⟨rfl, rfl, rfl⟩

/-- The memory in which the update effect with the state `u` runs in the first round of a flush of `p`: after
  the attachment expressions and the update effects of the directives before `j`, when its
  dependencies were found changed and its children destroyed. -/
def Page.updMem (g : XGraph V X R) (h : Host V X) (p : Page V X R) (j : Nat) (u : Upd V X) : Mem V X R :=
  (killL g h u.kids { p.memB g h j with ds := (stale g u.deps (p.memB g h j).ds).2 }).tick

/-- **use.update, exceptions.** If the run of the update effect of directive `j` in the first round of a
  flush, which begins in the memory `Page.updMem`, invokes `update` and the call throws `x`, then `x` is the
  exception of that effect: the flush ends with it, the later effects do not run, and `x` goes to
  the error boundary (`fail_handles`) or out of the flush. -/
theorem use_update_throws (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {ref pc : Code V X} {a : App V X} {u : Upd V X}
    (hj : p.dirs[j]? = some (.use ref (some pc), .use (some a))) (hu : a.upd = some u) {x : X}
    (hx : (p.memB g h j).exc = none) (hd : ∃ y ∈ u.deps, p.m.ds.curVer y.sig ≠ y.ver)
    (ht : let o1 := exec g h true true pc [] [] (p.updMem g h j u)
      ∃ v w, o1.res.toVal = .ok v ∧ h.needs u.prev v = true ∧
        let o2 := exec g h true true (h.deep v) o1.acc o1.kids o1.m
        o2.res.toVal = .ok w ∧ (exec g h true true (u.fn v) o2.acc o2.kids ((o2.m.push (.param j v)).push (.update j a.f v))).res = .throw x) (n : Nat) :
    p.flush g h (n + 1) = ((p.round g h).fail g h x, .failed x) := by
  apply flush_fails
  have r := (round_ok h hg p hp.good).2.2.2.2.2.2 j _ _ hj
  have e1 : p.st1 g h j (.use ref (some pc)) (.use (some a)) = .use (some a) := by unfold Page.st1; rw [stepA_use]
  have rb := r.b
  rw [e1] at rb
  obtain ⟨_, _, _, _, _, h4⟩ := hp.good.2 j _ _ hj
  obtain ⟨u1, _⟩ := h4 u hu
  have v2 := ((r.a.before.vs.trans r.a.own.vs).trans r.a.after.vs).trans rb.before.vs
  obtain ⟨y, hy, hne⟩ := hd
  have : (stepB g h j (.use ref (some pc)) (.use (some a)) (p.memB g h j)).2.exc = some x := by
    have w3 : (stepB g h j (.use ref (some pc)) (.use (some a)) (p.memB g h j)).2 =
        (rerunUpd g h j a.f pc u { p.memB g h j with ds := (stale g u.deps (p.memB g h j).ds).2 }).2 := by
      unfold stepB
      rw [ite_eq_right (by simp [hx])]
      simp only [hu]
      rw [ite_eq_left (stale_moved hg rb.inv (u1.step v2) hy (moved_later v2 u1 hy hne))]
    rw [w3]
    obtain ⟨v, w, t1, t2, t3, t4⟩ := ht
    unfold Page.updMem at t1 t3 t4
    unfold rerunUpd
    simp only [t1, t3, t2, ↓reduceIte, Out.finish, t4, Mem.raise]
  have x4 := rb.t3.2.1 x this
  exact r.c.t3.2.1 x (r.c.t2.2.1 x (r.c.t1.2.1 x x4))

/-! ### use.update.tracked -/

/-- An object or function value always invokes `update`; the primitive value of the last invocation does
  not (SafeEquals, sec-safeequals). -/
theorem needs_same (v : V) : (h.isObj v = true → h.strictEq v v = true → h.needs (some v) v = true) ∧
    (h.isObj v = false → h.needs (some v) v = false) := by
  unfold Host.needs Host.safeEq
  refine ⟨fun h1 h2 => by simp [h1, h2], fun h1 => ?_⟩
  cases h2 : h.strictEq v v <;> simp [h1, h2]

/-- **use.update.tracked.** The signals that the call `update(v)` read synchronously are among those of
  the last run of the update effect (`updReads`), so if one of them (or one that the parameter
  expression or the deep read read) has changed since that run (`Upd.Changed`), a flush that does
  not throw evaluates the parameter expression again, to `v`, and invokes `update` subject to
  SafeEquals: again for an object value, and not for the primitive value of the last invocation
  (`needs_same`). `hl` is a law of IsStrictlyEqual: values that it equates are both Objects or both
  not. -/
theorem use_update_tracked (hg : g.Acyclic) (hl : ∀ a b, h.strictEq a b = true → h.isObj a = h.isObj b) {p : Page V X R} (hp : Ready g h p) {j : Nat} {ref pc : Code V X} {a : App V X} {u : Upd V X}
    (hj : p.dirs[j]? = some (.use ref (some pc), .use (some a))) (hu : a.upd = some u) {s : Sig}
    (hs : u.Changed g h j a.f pc s p.m.ds) {n : Nat} (hf : (p.flush g h (n + 1)).2.Fine) :
    ∃ v vs m0, VerStep p.m.ds m0.ds ∧ (exec g h true true pc [] [] m0).res.toVal = .ok v ∧
      proj j (since p.m (p.flush g h (n + 1)).1.m) = trace h j a.f u.prev (v :: vs) ∧
      (h.isObj v = true → h.strictEq v v = true → .update j a.f v ∈ since p.m (p.flush g h (n + 1)).1.m) ∧
      (h.isObj v = false → u.prev = some v → proj j (since p.m (p.flush g h (n + 1)).1.m) = .param j v :: trace h j a.f u.prev vs) := by
  obtain ⟨v, vs, m0, a1, a2, a3⟩ := use_update h hg hp hj hu (hs.dep h hg) hf
  refine ⟨v, vs, m0, a1, a2, a3, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have hn : h.needs u.prev v = true := by
      cases hpr : u.prev with
      | none => rfl
      | some w =>
        unfold Host.needs Host.safeEq
        cases hww : h.strictEq w w with
        | false => simp [h2, hww]
        | true =>
          cases hwo : h.isObj w with
          | true => simp [hww, hwo]
          | false =>
            cases hwv : h.strictEq w v with
            | false => simp [hww, hwv]
            | true => have := hl _ _ hwv; rw [hwo, h1] at this; cases this
    have : .update j a.f v ∈ proj j (since p.m (p.flush g h (n + 1)).1.m) := by rw [a3, trace, ite_eq_left hn]; simp
    exact (List.mem_filter.mp this).1
  · rw [a3, trace, h2, ite_eq_right (by rw [(needs_same h v).2 h1]; simp)]

/-- The converse: while none of these signals has another version, no operation evaluates the parameter
  expression again or invokes `update`. -/
theorem use_update_only (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {ref pc : Code V X} {a : App V X} {u : Upd V X}
    (hj : p.dirs[j]? = some (.use ref (some pc), .use (some a))) (hu : a.upd = some u) (ops : List (Op V X))
    (ha : (p.runOps g h ops).alive = true) (hs : Same (p.runOps g h ops).m.ds u.deps) :
    proj j (since p.m (p.runOps g h ops).m) = [] := by
  have t := (runOps_ok h hg ops p hp.good hp.exc).1
  obtain ⟨_, _, _, _, k⟩ := t.live h ha hj
  refine (k _ (VerStep.refl (curVer_le t.good.1)) ?_).2
  intro x hx
  rw [hu] at hx
  cases hx
  exact hs

/-! ### use.effect-context -/

/-- **use.effect-context**, creation: the action runs while an effect is active. No action can observe the
  error that `$effect` throws without one, and each `$effect` that the call makes adds one effect
  below the user effect of the directive. -/
theorem use_effect_active (x : X) (i el : Nat) (ref : Code V X) (p : Option (Code V X)) (m : Mem V X R) :
    applyUse g { h with orphan := x } i el ref p m = applyUse g h i el ref p m := by
  have he : ∀ m, evalArg g { h with orphan := x } p m = evalArg g h p m := by
    intro m; unfold evalArg; cases p <;> simp only [exec_active]
  have hi : ∀ u pc m, initUpd g { h with orphan := x } i u pc m = initUpd g h i u pc m := by
    intro u pc m; unfold initUpd; simp only [exec_active]
  unfold applyUse
  simp only [he, exec_active, hi]

/-- The effects below an applied action whose call completed are exactly those that the evaluation of the
  directive and the call created with `$effect`, in order; here `r` is the state after the
  evaluation of the parameter expression and the action reference. -/
theorem use_effect_created (i el : Nat) (ref : Code V X) (p : Option (Code V X)) (m : Mem V X R) {arg : Option V} {f : V}
    (h1 : (evalArg g h p m.tick).1 = .ok arg)
    (h2 : (exec g h false true ref (evalArg g h p m.tick).2.acc (evalArg g h p m.tick).2.kids (evalArg g h p m.tick).2.m).res.toVal = .ok f)
    (h3 : h.nullish f = false) :
    let r := exec g h false true ref (evalArg g h p m.tick).2.acc (evalArg g h p m.tick).2.kids (evalArg g h p m.tick).2.m
    (applyUse g h i el ref p m).1.kids.map Eff.body = r.kids.map Eff.body ++ created g false (h.action f el arg) (r.m.push (.action i f arg el)) := by
  have key : (applyUse g h i el ref p m).1.kids =
      (exec g h false true (h.action f el arg) (exec g h false true ref (evalArg g h p m.tick).2.acc (evalArg g h p m.tick).2.kids (evalArg g h p m.tick).2.m).acc
        (exec g h false true ref (evalArg g h p m.tick).2.acc (evalArg g h p m.tick).2.kids (evalArg g h p m.tick).2.m).kids
        ((exec g h false true ref (evalArg g h p m.tick).2.acc (evalArg g h p m.tick).2.kids (evalArg g h p m.tick).2.m).m.push (.action i f arg el))).kids := by
    unfold applyUse
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl
  dsimp only
  rw [key, exec_created]

/-- **use.effect-context**, destruction: every effect that the action or `update` created and that still
  exists is destroyed when the element is removed, by whatever operation; and from then on no
  operation runs any effect. -/
theorem use_effect_destroyed (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {ref : Code V X} {param : Option (Code V X)} {a : App V X}
    (hj : p.dirs[j]? = some (.use ref param, .use (some a))) (ops : List (Op V X)) :
    ((p.runOps g h ops).alive = true → ∃ a', (p.runOps g h ops).dirs[j]? = some (.use ref param, .use (some a')) ∧
      ∀ n ∈ idsL a.below, n ∈ idsL a'.below ∨ Killed n (since p.m (p.runOps g h ops).m)) ∧
    ((p.runOps g h ops).alive = false → (∀ n ∈ idsL a.below, Killed n (since p.m (p.runOps g h ops).m)) ∧
      ∀ ops' n, ¬ Ran n (since (p.runOps g h ops).m ((p.runOps g h ops).runOps g h ops').m)) := by
  obtain ⟨t, tx⟩ := runOps_ok h hg ops p hp.good hp.exc
  refine ⟨fun ha => ?_, fun ha => ⟨?_, fun ops' n hn => ?_⟩⟩
  · obtain ⟨a', k1, _⟩ := (use_not_reapplied h hg hp hj ops).2.1 ha
    obtain ⟨s', c1, _, c3, _⟩ := t.live h ha hj
    rw [k1] at c1
    cases c1
    exact ⟨a', k1, c3⟩
  · rcases t.track j _ _ hj with ⟨c1, _⟩ | ⟨_, _, _, _, _, _, k⟩
    · rw [c1, hp.alive] at ha; cases ha
    · exact k
  · obtain ⟨w, hw⟩ := hn
    exact (((runOps_ok h hg ops' _ t.good tx).1.dead ha).2.since.2 _ hw).2 w n rfl

/-- The removal of the element removes it. -/
theorem remove_dead (p : Page V X R) : (p.step g h .remove).alive = false := by
  unfold Page.step Page.remove
  cases ha : p.alive <;> simp [ha]

/-- The effects that the action created behave as effects do: when a flush ends normally they all have
  run and are up to date, and one whose signals have changed runs again, or is destroyed. -/
theorem use_effect_runs (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {n : Nat} {j : Nat} {ref : Code V X} {param : Option (Code V X)} :
    ((p.flush g h n).2 = .settled → ∀ s, (p.flush g h n).1.dirs[j]? = some (.use ref param, s) →
      ∃ a, s = .use (some a) ∧ CleanL (p.flush g h n).1.m.ds a.below) ∧
    (∀ a, p.dirs[j]? = some (.use ref param, .use (some a)) → (p.flush g h (n + 1)).2.Fine →
      ∀ e ∈ nodesL a.below, (∃ x ∈ e.deps, p.m.ds.curVer x.sig ≠ x.ver) →
        Ran e.id (since p.m (p.flush g h (n + 1)).1.m) ∨ Killed e.id (since p.m (p.flush g h (n + 1)).1.m)) := by
  refine ⟨fun hs s hj => ?_, fun a hj hf e he hm => ?_⟩
  · have := flush_settled h hg n p hp hs j _ s hj
    match s, this with
    | .use (some a), this => exact ⟨a, rfl, this.1⟩
    | .att a, _ =>
      have t := (flush_ok h hg n p hp.good hp.alive hp.exc).1
      obtain ⟨_, h1, _⟩ := t.good.2 j _ _ hj
      cases h1
  · obtain ⟨r1, r2, r3, r4⟩ := flush_first h hg n p hp hf
    obtain ⟨r, v1, v2, v3, x1, x3, x5, x2, x4, x6⟩ := round_mems h hg hp.good r2 hj
    obtain ⟨x, hx, hne⟩ := hm
    have hle : x.ver ≤ p.m.ds.wv := by
      obtain ⟨_, _, _, _, h3, _⟩ := hp.good.2 j _ _ hj
      exact goodL_deps (g := g) h _ h3 e he x hx
    have e1 : p.st1 g h j (.use ref param) (.use (some a)) = .use (some a) := by unfold Page.st1; rw [stepA_use]
    rw [since_trans r1.step r3.step, r.whole]
    have rb := r.b
    have rc := r.c
    rw [e1] at rb
    have case2 : (p.st2 g h j (.use ref param) (.use (some a)) = .use (some a)) →
        (Ran e.id (since (p.afterB g h).2 (p.round g h).m) ∨ Killed e.id (since (p.afterB g h).2 (p.round g h).m)) := by
      intro e2
      rw [e2] at rc x6
      rw [rc.whole]
      rcases stepC_moved h hg p.el j _ _ _ rc.inv rc.good x6 e he x hx (moved_step v3 hle hne) with k | k
      · exact Or.inl k.right.left
      · exact Or.inr k.right.left
    have : (p.st2 g h j (.use ref param) (.use (some a)) = .use (some a)) ∨
        (Killed e.id (since (p.afterA g h).2 (p.afterB g h).2)) ∨
        (Ran e.id (since (p.afterB g h).2 (p.round g h).m) ∨ Killed e.id (since (p.afterB g h).2 (p.round g h).m)) := by
      have hB : p.st2 g h j (.use ref param) (.use (some a)) = (stepB g h j (.use ref param) (.use (some a)) (p.memB g h j)).1 := by
        unfold Page.st2; rw [e1]
      cases hpa : param with
      | none => refine Or.inl ?_; rw [← hpa, hB, hpa]; unfold stepB; split <;> rfl
      | some pc =>
        subst hpa
        cases hu : a.upd with
        | none => refine Or.inl ?_; rw [hB]; unfold stepB; split <;> simp [hu]
        | some u =>
          by_cases hst : (stale g u.deps (p.memB g h j).ds).1 = true
          · have hB' : stepB g h j (.use ref (some pc)) (.use (some a)) (p.memB g h j) =
                (.use (some { a with upd := some (rerunUpd g h j a.f pc u { p.memB g h j with ds := (stale g u.deps (p.memB g h j).ds).2 }).1 }),
                  (rerunUpd g h j a.f pc u { p.memB g h j with ds := (stale g u.deps (p.memB g h j).ds).2 }).2) := by
              unfold stepB
              rw [ite_eq_right (by simp [x3])]
              simp only [hu]
              rw [ite_eq_left hst]
            obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg u.deps (p.memB g h j).ds rb.inv
            obtain ⟨_, _, _, _, g3, _⟩ := rb.good
            obtain ⟨_, g2⟩ := goodL_split _ _ g3
            rw [hu] at g2
            have q := rerunUpd_ok h hg j a.f pc u { p.memB g h j with ds := (stale g u.deps (p.memB g h j).ds).2 } b3 (GoodL.step b2 (Nat.le_refl _) _ g2)
            simp only [App.below, hu, nodesL_append] at he
            rcases List.mem_append.mp he with he | he
            · rw [hB, hB'] at rc x6
              refine Or.inr (Or.inr ?_)
              rw [rc.whole]
              rcases stepC_moved h hg p.el j _ _ _ rc.inv rc.good x6 e (by simp only [DSt.nodes, App.below, nodesL_append]; exact List.mem_append_left _ he) x hx (moved_step v3 hle hne) with k | k
              · exact Or.inl k.right.left
              · exact Or.inr k.right.left
            · refine Or.inr (Or.inl ?_)
              rw [rb.whole, hB']
              exact Killed.left (Killed.right (q.2.2.2.2.2.2.1 e.id (nodesL_ids _ _ he)))
          · refine Or.inl ?_
            rw [hB]
            unfold stepB
            rw [ite_eq_right (by simp [x3])]
            simp only [hu]
            rw [ite_eq_right hst]
    rcases this with e2 | k | k
    · rcases case2 e2 with k | k
      · exact Or.inl k.right.left
      · exact Or.inr k.right.left
    · exact Or.inr (k.right.left.left)
    · rcases k with k | k
      · exact Or.inl k.right.left
      · exact Or.inr k.right.left

end SvelteReactivity.Pkg14ElementDirectives06
