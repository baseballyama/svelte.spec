/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-12: invariants of the pages of a program.

  * `Page.WF`: the runs, nodes and boundaries of a page fit its log (`Inv`), and every boundary occurs once. Every step keeps
    it, and gives new boundaries new numbers (`Ok`), so a destroyed boundary does not come back.
  * `Story`: the events of every boundary task, in order, are one of the words of `Fin` (or the task is queued, or its thenable
    is pending). Fin spells out sec-boundaryhandleerrornow step 3 and sec-boundaryfail as sequences of events.
-/
import SvelteAsync.Pkg16SpecialElements12Story

namespace SvelteAsync.Pkg16SpecialElements12

variable {σ V X : Type} {Old : Nat → List Nat → Prop}

/-! ## Well-formed pages -/

/-- See the header. -/
structure Page.WFo (Old : Nat → List Nat → Prop) (p : Page σ V X) : Prop where
  inv : Inv Old p.st (At p.root [])
  nodup : p.root.bids.Nodup
  lt : ∀ b ∈ p.root.bids, b < p.st.n

/-- An operation from `p` to `q` keeps the page well-formed, and new boundaries have new numbers. -/
structure OkO (Old : Nat → List Nat → Prop) (p q : Page σ V X) : Prop where
  wf : q.WFo Old
  grow : Grow p.st.n q.st.n p.root.bids q.root.bids

/-- Well-formed pages, with no condition on where their nodes come from. -/
abbrev Page.WF (p : Page σ V X) : Prop := p.WFo AnyOld

/-- See `OkO`. -/
abbrev Ok (p q : Page σ V X) : Prop := OkO AnyOld p q

theorem OkO.refl {p : Page σ V X} (h : p.WFo Old) : OkO Old p p := ⟨h, .refl h.nodup⟩

theorem OkO.trans {p q r : Page σ V X} (h1 : OkO Old p q) (h2 : OkO Old q r) : OkO Old p r := ⟨h2.wf, h1.grow.trans h2.grow⟩

/-- A page with the same instance and state. -/
theorem OkO.same {p q r : Page σ V X} (h : OkO Old p q) (h1 : r.root = q.root) (h2 : r.st = q.st) : OkO Old p r :=
  ⟨⟨by rw [h1, h2]; exact h.wf.inv, by rw [h1]; exact h.wf.nodup, by rw [h1, h2]; exact h.wf.lt⟩, by rw [h1, h2]; exact h.grow⟩

theorem Page.WFo.same {p q : Page σ V X} (h : p.WFo Old) (h1 : q.root = p.root) (h2 : q.st = p.st) : q.WFo Old := ((OkO.refl h).same h1 h2).wf

theorem emit_ok {p : Page σ V X} (h : p.WFo Old) {e : Ev V X} (hc : e.calm = true) : OkO Old p (p.emit e) :=
  ⟨⟨h.inv.emit hc, h.nodup, h.lt⟩, .refl h.nodup⟩

theorem newReset_ok {p : Page σ V X} (h : p.WFo Old) (b : Nat) : OkO Old p (p.newReset b) :=
  ⟨⟨h.inv.next, h.nodup, fun b hb => Nat.lt_succ_of_lt (h.lt b hb)⟩, ⟨Nat.le_succ _, h.nodup, fun _ hb => .inl hb⟩⟩

theorem unmount_ok {p : Page σ V X} (h : p.WFo Old) : OkO Old p p.unmount :=
  ⟨⟨(Inv.kill (S := []) (A := fun _ _ _ => False) (h.inv.congr (by simp))).congr (by simp [Page.unmount, At]), List.nodup_nil, by simp [Page.unmount, F.bids]⟩,
    .nil (Nat.le_refl _)⟩

theorem called_ok {p : Page σ V X} (h : p.WFo Old) (q : σ × Bool) : OkO Old p (p.called q) := by
  have h' : Page.WFo Old { p with env := q.1 } := ⟨h.inv, h.nodup, h.lt⟩
  simp only [Page.called]
  split
  · exact ((OkO.refl h).same (r := { p with env := q.1 }) rfl rfl).trans (unmount_ok h')
  · exact (OkO.refl h).same rfl rfl

theorem after_ok {p : Page σ V X} (hp : p.WFo Old) {r : Res σ V X} (h : Inv Old r.1 (At r.2.1 [])) (g : Grow p.st.n r.1.n p.root.bids r.2.1.bids) :
    OkO Old p (p.after r) := by
  have hl : ∀ b ∈ r.2.1.bids, b < r.1.n := fun b hb => by
    rcases g.mem b hb with h1 | h1
    · exact Nat.lt_of_lt_of_le (hp.lt b h1) g.le
    · exact h1.2
  obtain ⟨s, i, _ | y⟩ := r
  · exact ⟨⟨h, g.nodup, hl⟩, g⟩
  · exact ⟨⟨h.emit (e := .escaped y) rfl, g.nodup, hl⟩, g⟩

variable [DecidableEq V]

theorem walk_ok {p : Page σ V X} (h : p.WFo Old) (env : σ) (ph : Phase X) :
    Inv Old (walk env ph p.root [] p.st).1 (At (walk env ph p.root [] p.st).2.1 []) ∧
      Grow p.st.n (walk env ph p.root [] p.st).1.n p.root.bids (walk env ph p.root [] p.st).2.1.bids := by
  obtain ⟨h1, h2⟩ := walk_inv env ph p.root [] p.st (fun _ _ _ => False) (h.inv.congr (by simp))
    ⟨h.nodup, h.lt, by simp, by simp, by simp⟩
  exact ⟨h1.congr (by simp), h2⟩

theorem at_ok {p : Page σ V X} (h : p.WFo Old) (b : Nat) (a : Act X) : OkO Old p (p.at b a) :=
  after_ok h (walk_ok h _ _).1 (walk_ok h _ _).2

theorem pass_ok {p : Page σ V X} (h : p.WFo Old) : OkO Old p p.pass := by
  obtain ⟨h1, h2⟩ := walk_ok h p.env .render
  simp only [Page.pass]
  split
  · exact after_ok h h1 h2
  · have o1 : OkO Old p { p with root := (walk p.env .render p.root [] p.st).2.1, st := (walk p.env .render p.root [] p.st).1 } := by
      have := after_ok h (r := ((walk p.env .render p.root [] p.st).1, (walk p.env .render p.root [] p.st).2.1, none)) h1 h2
      exact this
    obtain ⟨h3, h4⟩ := walk_ok o1.wf p.env .effects
    exact after_ok h h3 (h2.trans h4)

theorem raise_ok {p : Page σ V X} (h : p.WFo Old) (t : Task X) (y : X) : OkO Old p (p.raise t y) :=
  (emit_ok h rfl).trans (at_ok (emit_ok h rfl).wf _ _)

theorem show_ok (cfg : Cfg σ X) {p : Page σ V X} (h : p.WFo Old) (t : Task X) (a : Args X) : OkO Old p (p.show cfg t a) := by
  simp only [Page.show]
  split
  · exact emit_ok h rfl
  · split
    · exact emit_ok h rfl
    · exact raise_ok h t _
    · exact at_ok h _ _

theorem fail_ok (cfg : Cfg σ X) {p : Page σ V X} (h : p.WFo Old) (t : Task X) (v : X) : OkO Old p (p.fail cfg t v) := by
  simp only [Page.fail]
  have hr := newReset_ok h t.b
  split
  · exact emit_ok h rfl
  · split
    · exact hr.trans (show_ok cfg hr.wf t _)
    · exact hr.trans (raise_ok hr.wf t _)
    · exact hr.trans (raise_ok hr.wf t _)
    · have hc := fun e he q => hr.trans ((emit_ok hr.wf (e := e) he).trans (called_ok (emit_ok hr.wf (e := e) he).wf q))
      split
      · exact (hc _ rfl _).trans (raise_ok (hc _ rfl _).wf t _)
      · exact (hc _ rfl _).trans (show_ok cfg (hc _ rfl _).wf t _)

theorem start_ok (cfg : Cfg σ X) {p : Page σ V X} (h : p.WFo Old) (t : Task X) : OkO Old p (p.start cfg t) := by
  simp only [Page.start]
  split
  · exact emit_ok h rfl
  · have h1 : OkO Old p { p.emit (.trans t.n t.x) with env := (cfg.tf t.x p.env).1 } := (emit_ok h (e := .trans t.n t.x) rfl).same rfl rfl
    split
    · exact h1.trans (fail_ok cfg h1.wf t _)
    · exact h1.trans (raise_ok h1.wf t _)
    · exact h1.same rfl rfl

omit [DecidableEq V] in
/-- The page without the first task of its queue. -/
theorem pop_wf {p : Page σ V X} (h : p.WFo Old) (q : List (Task X)) : Page.WFo Old { p with st := { p.st with queue := q } } :=
  ⟨⟨h.inv.led, h.inv.clean, h.inv.fresh, h.inv.lt, h.inv.tlt, h.inv.uniq, h.inv.org, h.inv.new⟩, h.nodup, h.lt⟩

theorem task_ok (cfg : Cfg σ X) {p : Page σ V X} (h : p.WFo Old) : OkO Old p (p.task cfg) := by
  simp only [Page.task]
  split
  · exact .refl h
  · next t q _ =>
    have := start_ok cfg (pop_wf h q) t
    exact ⟨this.wf, this.grow⟩

theorem settle_ok (cfg : Cfg σ X) {p : Page σ V X} (h : p.WFo Old) (n : Nat) (r : Except X X) : OkO Old p (p.settle cfg n r) := by
  simp only [Page.settle]
  split
  · exact .refl h
  · next t _ =>
    have h1 : OkO Old p { p.emit (.settled t.n r) with waiting := p.waiting.filter (·.n != n) } := (emit_ok h (e := .settled t.n r) rfl).same rfl rfl
    split
    · exact h1.trans (fail_ok cfg h1.wf t _)
    · exact h1.trans (raise_ok h1.wf t _)

theorem reset_ok {p : Page σ V X} (h : p.WFo Old) (r : Nat) : OkO Old p (p.reset r) := by
  simp only [Page.reset]
  split
  · exact .refl h
  · split
    · exact .refl h
    · have h1 : OkO Old p { p with used := r :: p.used } := (OkO.refl h).same rfl rfl
      exact h1.trans (at_ok h1.wf _ _)

theorem takes_ok : ∀ (l : List (Nat × X)) {p : Page σ V X}, p.WFo Old → OkO Old p (l.foldl Page.takeAt p)
  | [], _, h => .refl h
  | q :: l, _, h => (at_ok h q.1 (.take q.2)).trans (takes_ok l (at_ok h q.1 (.take q.2)).wf)

theorem commit_ok {p : Page σ V X} (h : p.WFo Old) (i : Nat) : OkO Old p (p.commit i) := by
  simp only [Page.commit]
  split
  · next f _ =>
    have h1 : OkO Old p { p with env := f.upd p.env, forks := p.forks.set i none } := (OkO.refl h).same rfl rfl
    have h2 := h1.trans (takes_ok f.errs h1.wf)
    exact h2.trans (pass_ok h2.wf)
  · exact .refl h

/-- Every step keeps a page well-formed. -/
theorem step_ok (cfg : Cfg σ X) {p : Page σ V X} (h : p.WFo Old) (s : Step σ X) : OkO Old p (p.step cfg s) := by
  cases s with
  | write u => exact (OkO.refl h).same rfl rfl
  | task => exact task_ok cfg h
  | pass => exact pass_ok h
  | settle n r => exact settle_ok cfg h n r
  | reset r => exact reset_ok h r
  | fork u => exact (OkO.refl h).same rfl rfl
  | commit i => exact commit_ok h i
  | discard i => exact (OkO.refl h).same rfl rfl
  | unmount => exact unmount_ok h

theorem run_ok (cfg : Cfg σ X) : ∀ (l : List (Step σ X)) {p : Page σ V X}, p.WFo Old → OkO Old p (p.run cfg l)
  | [], _, h => .refl h
  | s :: l, _, h => (step_ok cfg h s).trans (run_ok cfg l (step_ok cfg h s).wf)

omit [DecidableEq V] in
theorem mount_wf (env : σ) (t : T σ V X) : (mount env t).WF := by
  have h0 : Inv AnyOld (⟨0, [], []⟩ : St V X) (fun _ _ _ => False) := ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨h1, h2⟩ := mk_inv env t [] none ⟨0, [], []⟩ _ h0 (by simp)
  simp only [mount]
  split <;> rename_i he <;> rw [he] at h1 h2
  · exact ⟨h1.congr (by simp), h2.nodup, fun b hb => by rcases h2.mem b hb with h | h; simp at h; exact h.2⟩
  · exact ⟨(h1.kill.emit (e := .escaped _) rfl).congr (by simp [At]), List.nodup_nil, by simp [F.bids]⟩

/-- Every page of a program is well-formed. -/
theorem reach_wf {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) : p.WF := by
  obtain ⟨env, t, l, rfl⟩ := h
  exact (run_ok cfg l (mount_wf env t)).wf

/-! ## An action at a boundary of a page -/

omit [DecidableEq V] in
theorem props_look {b : Nat} : ∀ {i : F σ V X} {S : List Nat}, i.props b = (look b i S).map (·.p)
  | .nil, _ => rfl
  | .lit _ _ nx, _ | .err _ _ nx, _ | .text _ _ _ _ nx, _ | .eff _ _ _ nx, _ => props_look (i := nx)
  | .elem _ _ k nx, S | .ife _ _ _ _ k nx, S => by
    simp only [F.props, look, props_look (i := k) (S := S), props_look (i := nx) (S := S)]
    cases look b k S <;> simp
  | .bnd c _ _ _ _ _ k nx, S => by
    simp only [F.props, look, props_look (i := k) (S := c :: S), props_look (i := nx) (S := S)]
    split
    · rfl
    · cases look b k (c :: S) <;> simp

omit [DecidableEq V] in
theorem props_none {b : Nat} {i : F σ V X} : i.props b = none ↔ b ∉ i.bids := by
  rw [props_look (S := []), Option.map_eq_none_iff, look_none]

omit [DecidableEq V] in
theorem props_some {b : Nat} {i : F σ V X} {pr : Props σ X} (h : i.props b = some pr) : ∃ d, look b i [] = some d ∧ d.p = pr := by
  rw [props_look (S := [])] at h
  simpa using h

/-- An action at a boundary that exists. -/
theorem at_some {p : Page σ V X} (h : p.WF) {b : Nat} (a : Act X) {d : Nd σ V X} (hd : look b p.root [] = some d) :
    p.at b a = p.after (atRes p.env b p.root d.E (doAct p.env b d.p d.sn d.t d.ev d.S d.m d.k p.st a)) := by
  rw [Page.at, walk_at p.env a h.nodup hd]

/-- An action at a boundary that has been destroyed. -/
theorem at_none (p : Page σ V X) {b : Nat} (a : Act X) (hb : b ∉ p.root.bids) : p.at b a = p := by
  rw [Page.at, walk_absent p.env a hb]
  rfl

omit [DecidableEq V] in
theorem after_adds {o : List (Ev V X)} {p : Page σ V X} {r : Res σ V X} (h : Adds o p.st r.1) : Adds o p.st (p.after r).st := by
  obtain ⟨s, i, _ | y⟩ := r
  · exact h
  · have := h.trans (adds_quiet s (e := .escaped y) rfl rfl)
    rw [List.append_nil] at this
    exact this

omit [DecidableEq V] in
theorem atRes_adds {o : List (Ev V X)} {env : σ} {b : Nat} {i : F σ V X} {E : List (Nat × Props σ X)} {r : BRes σ V X} {s : St V X} (h : Adds o s r.1) :
    Adds o s (atRes env b i E r).1 := by
  simp only [atRes]
  split
  · exact h
  · split
    · exact h
    · simpa using h.trans ((adds_kill _ _).then (adds_take _ _ _ _))

/-- What an action adds to the log. -/
theorem at_adds {p : Page σ V X} (h : p.WF) (b : Nat) (a : Act X) :
    ∃ o, Adds o p.st (p.at b a).st ∧
      match a with
      | .show n c j => b ∈ p.root.bids → o = [.shown n b c j] ∨ ∃ y, o = [.raised n y]
      | _ => o = [] := by
  by_cases hb : b ∈ p.root.bids
  · obtain ⟨d, hd⟩ := look_some [] hb
    obtain ⟨o, h1, h2⟩ := act_adds p.env b d.p d.sn d.t d.ev d.S d.m d.k p.st a
    rw [at_some h a hd]
    refine ⟨o, after_adds (atRes_adds h1), ?_⟩
    cases a with
    | «show» n c j =>
      intro _
      simp only at h2
      split at h2
      · exact .inl h2
      · exact .inr ⟨_, h2⟩
    | _ => exact h2
  · rw [at_none p a hb]
    refine ⟨[], .refl _, ?_⟩
    cases a <;> first | rfl | exact fun h => absurd h hb

theorem pass_adds (p : Page σ V X) : Adds [] p.st p.pass.st := by
  have h1 := walk_adds p.env (.render : Phase X) (fun _ => rfl) p.root [] p.st
  simp only [Page.pass]
  split
  · exact after_adds h1
  · exact after_adds (h1.then (walk_adds p.env (.effects : Phase X) (fun _ => rfl) _ [] _))

/-! ## The events of a boundary task -/

/-- The events of BoundaryFail steps 5 to 7 (sec-boundaryfail) for task `t`, with the arguments `a`: the boundary has been destroyed;
    there is no snippet; or the snippet that `failed` was when the boundary took the exception is rendered, or this throws. -/
inductive ShowW (cfg : Cfg σ X) (t : Task X) (a : Args X) : List (Ev V X) → Prop
  | gone : ShowW cfg t a [.drop t.n]
  | empty : t.f = .falsy → ShowW cfg t a [.empty t.n]
  | junk : t.f = .junk → ShowW cfg t a [.raised t.n cfg.te]
  | shown (j : Nat) : t.f = .snip j → ShowW cfg t a [.shown t.n t.b a j]
  | threw (j : Nat) (y : X) : t.f = .snip j → ShowW cfg t a [.raised t.n y]

/-- The events of BoundaryFail for task `t` with the transformed exception `v`: `onerror` is called with `v` and a reset function `r`,
    if it is a function, before the failed snippet gets the same two; when it throws, or is no function, nothing is rendered. -/
inductive FailW (cfg : Cfg σ X) (t : Task X) (v : X) : List (Ev V X) → Prop
  | gone : FailW cfg t v [.drop t.n]
  | nullish (r : Nat) {w : List (Ev V X)} : ShowW cfg t (v, r) w → FailW cfg t v w
  | junk : FailW cfg t v [.raised t.n cfg.te]
  | called (h : String) (r : Nat) (d : List (DN V X)) {w : List (Ev V X)} : ShowW cfg t (v, r) w → FailW cfg t v (.onerror t.n t.b h v r d :: w)
  | threw (h : String) (r : Nat) (d : List (DN V X)) (y : X) : FailW cfg t v [.onerror t.n t.b h v r d, .raised t.n y]

/-- The events of a task that has ended, after the event that queued it (sec-boundaryhandleerrornow step 3): the boundary has been
    destroyed; `transformError` returned `v`; it threw; or it returned a thenable, which was fulfilled with `v`, or rejected. -/
inductive Fin (cfg : Cfg σ X) (t : Task X) : List (Ev V X) → Prop
  | gone : Fin cfg t [.drop t.n]
  | val (env : σ) {v : X} {w : List (Ev V X)} : (cfg.tf t.x env).2 = .val v → FailW cfg t v w → Fin cfg t (.trans t.n t.x :: w)
  | throw (env : σ) {y : X} : (cfg.tf t.x env).2 = .throw y → Fin cfg t [.trans t.n t.x, .raised t.n y]
  | fulfilled (env : σ) (v : X) {w : List (Ev V X)} : (cfg.tf t.x env).2 = .wait → FailW cfg t v w →
      Fin cfg t (.trans t.n t.x :: .settled t.n (.ok v) :: w)
  | rejected (env : σ) (y : X) : (cfg.tf t.x env).2 = .wait → Fin cfg t [.trans t.n t.x, .settled t.n (.error y), .raised t.n y]

/-- The reset functions in an event are reset functions of its boundary. -/
def ResetOf (l : List (Nat × Nat)) : Ev V X → Prop
  | .onerror _ b _ _ r _ => (r, b) ∈ l
  | .shown _ b a _ => (a.2, b) ∈ l
  | _ => True

/-- What a part of a boundary task does to a page: it adds the events `w` of the task, and new reset functions. -/
structure Doing (p q : Page σ V X) (w : List (Ev V X)) : Prop where
  adds : Adds w p.st q.st
  waiting : q.waiting = p.waiting
  mono : ∀ e ∈ p.resets, e ∈ q.resets
  resets : ∀ e ∈ w, ResetOf q.resets e

omit [DecidableEq V] in
theorem Doing.trans {p q r : Page σ V X} {w1 w2 : List (Ev V X)} (h1 : Doing p q w1) (h2 : Doing q r w2) : Doing p r (w1 ++ w2) :=
  ⟨h1.adds.trans h2.adds, h2.waiting.trans h1.waiting, fun e he => h2.mono e (h1.mono e he), fun e he => by
    rcases List.mem_append.1 he with he | he
    · have := h1.resets e he
      cases e <;> first | exact h2.mono _ this | trivial
    · exact h2.resets e he⟩

theorem raise_word (p : Page σ V X) (h : p.WF) (t : Task X) (y : X) : Doing p (p.raise t y) [.raised t.n y] := by
  obtain ⟨o, h1, h2⟩ := at_adds (emit_ok h (e := .raised t.n y) rfl).wf t.b (.raise y)
  subst h2
  exact ⟨(adds_emit p.st (e := .raised t.n y) rfl).trans h1, rfl, fun _ he => he, by simp [ResetOf]⟩

omit [DecidableEq V] in
theorem drop_word (p : Page σ V X) (n : Nat) : Doing p (p.emit (.drop n)) [.drop n] :=
  ⟨adds_emit _ rfl, rfl, fun _ he => he, by simp [ResetOf]⟩

theorem show_word (cfg : Cfg σ X) (p : Page σ V X) (h : p.WF) (t : Task X) (a : Args X) (ha : (a.2, t.b) ∈ p.resets) :
    ∃ w, ShowW cfg t a w ∧ Doing p (p.show cfg t a) w := by
  simp only [Page.show]
  split
  · exact ⟨_, .gone, drop_word p _⟩
  · next pr hp =>
    split
    · next hf => exact ⟨_, .empty hf, adds_emit _ rfl, rfl, fun _ he => he, by simp [ResetOf]⟩
    · next hf => exact ⟨_, .junk hf, raise_word p h t _⟩
    · next j hf =>
      have hb : t.b ∈ p.root.bids := Decidable.byContradiction fun hb => by rw [props_none.2 hb] at hp; cases hp
      obtain ⟨o, h1, h2⟩ := at_adds h t.b (.show t.n a j)
      rcases h2 hb with rfl | ⟨y, rfl⟩
      · exact ⟨_, .shown j hf, h1, rfl, fun _ he => he, by
          intro e he
          rw [List.mem_singleton.1 he]
          exact ha⟩
      · exact ⟨_, .threw j y hf, h1, rfl, fun _ he => he, by simp [ResetOf]⟩

omit [DecidableEq V] in
theorem called_word (p : Page σ V X) (q : σ × Bool) : Doing p (p.called q) [] := by
  simp only [Page.called]
  split
  · exact ⟨adds_kill _ _, rfl, fun _ he => he, by simp⟩
  · exact ⟨.refl _, rfl, fun _ he => he, by simp⟩

theorem fail_word (cfg : Cfg σ X) (p : Page σ V X) (h : p.WF) (t : Task X) (v : X) :
    ∃ w, FailW cfg t v w ∧ Doing p (p.fail cfg t v) w := by
  have hr := (newReset_ok h t.b).wf
  have h0 : Doing p (p.newReset t.b) [] := ⟨adds_next _, rfl, fun _ he => List.mem_cons_of_mem _ he, by simp⟩
  have hm : (p.st.n, t.b) ∈ (p.newReset t.b).resets := List.mem_cons_self ..
  simp only [Page.fail]
  split
  · exact ⟨_, .gone, drop_word p _⟩
  · split
    · obtain ⟨w, h1, h2⟩ := show_word cfg _ hr t (v, p.st.n) hm
      exact ⟨w, .nullish _ h1, h0.trans h2⟩
    · exact ⟨_, .junk, h0.trans (raise_word _ hr t _)⟩
    · exact ⟨_, .junk, h0.trans (raise_word _ hr t _)⟩
    · next hn g _ =>
      have h1 : Doing (p.newReset t.b) ((p.newReset t.b).emit (.onerror t.n t.b hn v p.st.n (p.newReset t.b).root.dom))
          [.onerror t.n t.b hn v p.st.n (p.newReset t.b).root.dom] :=
        ⟨adds_emit _ rfl, rfl, fun _ he => he, by
          intro e he
          rw [List.mem_singleton.1 he]
          exact hm⟩
      have w1 := (emit_ok hr (e := .onerror t.n t.b hn v p.st.n (p.newReset t.b).root.dom) rfl).wf
      have h2 := h0.trans (h1.trans (called_word _ ((g v (p.newReset t.b).env).1, (g v (p.newReset t.b).env).2.1)))
      have w2 := (called_ok w1 ((g v (p.newReset t.b).env).1, (g v (p.newReset t.b).env).2.1)).wf
      split
      · exact ⟨_, .threw _ _ _ _, h2.trans (raise_word _ w2 t _)⟩
      · obtain ⟨w, h3, h4⟩ := show_word cfg _ w2 t (v, p.st.n) ((called_word _ _).mono _ (h1.mono _ hm))
        exact ⟨_, .called _ _ _ h3, h2.trans h4⟩

end SvelteAsync.Pkg16SpecialElements12
