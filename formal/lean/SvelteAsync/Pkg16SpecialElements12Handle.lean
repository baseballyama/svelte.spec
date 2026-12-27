/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-12: what a boundary task does to the page, and where exceptions
  go. `p.fail cfg t v` is BoundaryFail for task `t` with the transformed exception `v`; `task_val`, `settle_ok` and the other
  first theorems say when a step of a page is such a call.
-/
import SvelteAsync.Pkg16SpecialElements12Events

namespace SvelteAsync.Pkg16SpecialElements12

variable {σ V X : Type}

/-! ## The handler of an exception -/

/-- The next enclosing boundary that is able to handle errors: all boundaries between it and the exception are not. -/
theorem firstAble_some {env : σ} {E : List (Nat × Props σ X)} {c : Nat × Props σ X} :
    firstAble env E = some c ↔ c.2.able env = true ∧ ∃ l1 l2, E = l1 ++ c :: l2 ∧ ∀ q ∈ l1, q.2.able env = false := by
  simp [firstAble, List.find?_eq_some_iff_append]

theorem firstAble_none {env : σ} {E : List (Nat × Props σ X)} : firstAble env E = none ↔ ∀ q ∈ E, q.2.able env = false := by
  simp [firstAble]

/-- From `p` to `q`, a function that task `t` called threw `y`, and the exception went to the boundaries `E` around the boundary of
    `t`, the innermost first: the first one that is able to handle errors takes it, with a new task, and shows nothing; if there is none,
    the exception leaves the operation and the page stays as it is. -/
structure Passed (p q : Page σ V X) (E : List (Nat × Props σ X)) (t : Task X) (y : X) : Prop where
  env : q.env = p.env
  taken : ∀ c, firstAble p.env E = some c → q.root = put c.1 .hold .nil p.root ∧ q.st.queue = p.st.queue ++ [⟨p.st.n, c.1, y, c.2.failed p.env⟩] ∧
    ∃ l, q.st.log = p.st.log ++ .raised t.n y :: l ++ [.took ⟨p.st.n, c.1, y, c.2.failed p.env⟩] ∧ ∀ e ∈ l, ∃ r v, e = .td r v
  escaped : firstAble p.env E = none → q.root = p.root ∧ q.st.queue = p.st.queue ∧ q.st.log = p.st.log ++ [.raised t.n y, .escaped y]

theorem kill_log (s : St V X) (i : F σ V X) : ∃ l, (s.kill i).log = s.log ++ l ∧ ∀ e ∈ l, ∃ r v, e = .td r v :=
  ⟨_, rfl, by simp only [List.mem_map]; rintro _ ⟨q, _, rfl⟩; exact ⟨_, _, rfl⟩⟩

variable [DecidableEq V]

/-- `Passed` holds for the exceptions of `transformError`, `onerror` and the thenable. -/
theorem raise_passed {p : Page σ V X} (h : p.WF) (t : Task X) (y : X) {d : Nd σ V X} (hd : look t.b p.root [] = some d) :
    Passed p (p.raise t y) d.E t y := by
  have w1 := (emit_ok h (e := .raised t.n y) rfl).wf
  have h1 : p.raise t y = (p.emit (.raised t.n y)).after (atRes p.env t.b p.root d.E ((p.emit (.raised t.n y)).st, d.m, d.k, some y)) :=
    at_some w1 (.raise y) hd
  have h2 := put_look h.nodup hd
  refine ⟨by rw [h1]; rfl, fun c hc => ?_, fun hc => ?_⟩
  · rw [h1]
    simp only [atRes, hc]
    obtain ⟨l, h3, h4⟩ := kill_log (p.emit (.raised t.n y)).st (kids c.1 (put t.b d.m d.k p.root))
    refine ⟨rfl, rfl, l, ?_, h4⟩
    simp only [Page.after, St.take, h3]
    simp [Page.emit, St.emit, St.kill]
  · rw [h1]
    simp only [atRes, hc]
    exact ⟨h2, rfl, by simp [Page.after, St.emit, Page.emit]⟩

omit [DecidableEq V] in
theorem props_of_look {p : Page σ V X} {b : Nat} {d : Nd σ V X} (hd : look b p.root [] = some d) : p.root.props b = some d.p := by
  rw [props_look (S := []), hd]; rfl

/-! ## The steps of a task -/

/-- The page in which the next task `t` of the queue starts BoundaryFail: `env` is the state after `transformError`. -/
def Page.popped (p : Page σ V X) (t : Task X) (q : List (Task X)) (env : σ) : Page σ V X :=
  { p with env := env, st := ⟨p.st.n, q, p.st.log ++ [.trans t.n t.x]⟩ }

/-- The page in which the task `t`, whose thenable settled with `r`, goes on. -/
def Page.settled (p : Page σ V X) (t : Task X) (r : Except X X) : Page σ V X :=
  { p.emit (.settled t.n r) with waiting := p.waiting.filter (·.n != t.n) }

section
variable {cfg : Cfg σ X} {p : Page σ V X} {t : Task X} {q : List (Task X)} {d : Nd σ V X}

/-- `transformError` returned `v` (or is not given, `noTransform`). -/
theorem task_val (hq : p.st.queue = t :: q) (hd : look t.b p.root [] = some d) {env : σ} {v : X} (ht : cfg.tf t.x p.env = (env, .val v)) :
    p.step cfg .task = (p.popped t q env).fail cfg t v := by
  simp only [Page.step, Page.task, hq, Page.start, props_of_look hd, ht]
  rfl

/-- `transformError` threw. -/
theorem task_throw (hq : p.st.queue = t :: q) (hd : look t.b p.root [] = some d) {env : σ} {y : X} (ht : cfg.tf t.x p.env = (env, .throw y)) :
    p.step cfg .task = (p.popped t q env).raise t y := by
  simp only [Page.step, Page.task, hq, Page.start, props_of_look hd, ht]
  rfl

/-- `transformError` returned a thenable: the task waits. -/
theorem task_wait (hq : p.st.queue = t :: q) (hd : look t.b p.root [] = some d) {env : σ} (ht : cfg.tf t.x p.env = (env, .wait)) :
    p.step cfg .task = { p.popped t q env with waiting := p.waiting ++ [t] } := by
  simp only [Page.step, Page.task, hq, Page.start, props_of_look hd, ht]
  rfl

/-- The boundary has been destroyed. -/
theorem task_gone (hq : p.st.queue = t :: q) (hb : t.b ∉ p.root.bids) :
    p.step cfg .task = { p with st := ⟨p.st.n, q, p.st.log ++ [.drop t.n]⟩ } := by
  simp only [Page.step, Page.task, hq, Page.start, props_none.2 hb]
  rfl

omit [DecidableEq V] in
theorem find_waiting (h : Story cfg p none) (ht : t ∈ p.waiting) : p.waiting.find? (·.n == t.n) = some t := by
  cases hf : p.waiting.find? (·.n == t.n) with
  | none => have := List.find?_eq_none.1 hf t ht; simp at this
  | some t' =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : t'.n = t.n := by simpa using List.find?_some hf
    have hn := h.nodup
    rw [List.map_append] at hn
    rw [inj_of_nodup (List.nodup_append.1 hn).2.1 h1 ht h2]

/-- The thenable was fulfilled. -/
theorem settle_fulfilled (h : Reach cfg p) (ht : t ∈ p.waiting) (v : X) : p.step cfg (.settle t.n (.ok v)) = (p.settled t (.ok v)).fail cfg t v := by
  simp only [Page.step, Page.settle, find_waiting (reach_story h) ht]
  rfl

/-- The thenable was rejected. -/
theorem settle_rejected (h : Reach cfg p) (ht : t ∈ p.waiting) (y : X) : p.step cfg (.settle t.n (.error y)) = (p.settled t (.error y)).raise t y := by
  simp only [Page.step, Page.settle, find_waiting (reach_story h) ht]
  rfl
end

/-- A page in the middle of a task `t`: the page before the step `s`, with the changes that are visible to the task. -/
inductive Mid (cfg : Cfg σ X) (p : Page σ V X) (t : Task X) : Step σ X → X → Page σ V X → Prop
  | val {q : List (Task X)} {env : σ} {v : X} : p.st.queue = t :: q → t.b ∈ p.root.bids → cfg.tf t.x p.env = (env, .val v) →
      Mid cfg p t .task v (p.popped t q env)
  | fulfilled (v : X) : t ∈ p.waiting → Mid cfg p t (.settle t.n (.ok v)) v (p.settled t (.ok v))

theorem Mid.step {cfg : Cfg σ X} {p p' : Page σ V X} (h : Reach cfg p) {t : Task X} {s : Step σ X} {v : X} (hm : Mid cfg p t s v p') :
    p.step cfg s = p'.fail cfg t v ∧ p'.WF ∧ p'.root = p.root ∧ p'.st.n = p.st.n := by
  cases hm with
  | @val q env v hq hb ht =>
    obtain ⟨d, hd⟩ := look_some [] hb
    have w1 := (emit_ok (pop_wf (reach_wf h) q) (e := .trans t.n t.x) rfl).wf
    exact ⟨task_val hq hd ht, w1.same rfl rfl, rfl, rfl⟩
  | fulfilled v ht => exact ⟨settle_fulfilled h ht v, (emit_ok (reach_wf h) (e := .settled t.n (.ok v)) rfl).wf.same rfl rfl, rfl, rfl⟩

/-! ## BoundaryFail -/

section
variable {cfg : Cfg σ X} {p : Page σ V X} {t : Task X} {d : Nd σ V X} {v : X}

/-- The page in which the call of `onerror` starts. -/
def Page.calling (p : Page σ V X) (t : Task X) (v : X) (h : String) : Page σ V X :=
  (p.newReset t.b).emit (.onerror t.n t.b h v p.st.n p.root.dom)

/-- `svelte-boundary.onerror`: if `onerror` is a function `g` now, it is called, with the transformed exception and a new reset function of the
    boundary; what it does to the state, or throws, is what `g` does for these. If it does not throw, the failed snippet comes next. -/
theorem fail_fn (hd : look t.b p.root [] = some d) {h : String} {g : X → σ → σ × Bool × Option X} (ho : d.p.onerror p.env = .fn h g)
    {env : σ} {u : Bool} (hg : g v p.env = (env, u, none)) :
    p.fail cfg t v = ((p.calling t v h).called (env, u)).show cfg t (v, p.st.n) := by
  have ho' : d.p.onerror (p.newReset t.b).env = .fn h g := ho
  simp only [Page.fail, props_of_look hd, ho']
  have hg' : g v (p.newReset t.b).env = (env, u, none) := hg
  simp only [hg']
  rfl

theorem fail_fn_throws (hd : look t.b p.root [] = some d) {h : String} {g : X → σ → σ × Bool × Option X} (ho : d.p.onerror p.env = .fn h g)
    {env : σ} {u : Bool} {y : X} (hg : g v p.env = (env, u, some y)) :
    p.fail cfg t v = ((p.calling t v h).called (env, u)).raise t y := by
  have ho' : d.p.onerror (p.newReset t.b).env = .fn h g := ho
  simp only [Page.fail, props_of_look hd, ho']
  have hg' : g v (p.newReset t.b).env = (env, u, some y) := hg
  simp only [hg']
  rfl

theorem fail_nullish (hd : look t.b p.root [] = some d) (ho : d.p.onerror p.env = .nullish) :
    p.fail cfg t v = (p.newReset t.b).show cfg t (v, p.st.n) := by
  have ho' : d.p.onerror (p.newReset t.b).env = .nullish := ho
  simp only [Page.fail, props_of_look hd, ho']

theorem fail_junk (hd : look t.b p.root [] = some d) (ho : d.p.onerror p.env = .falsy ∨ d.p.onerror p.env = .junk) :
    p.fail cfg t v = (p.newReset t.b).raise t cfg.te := by
  have ho' : d.p.onerror (p.newReset t.b).env = .falsy ∨ d.p.onerror (p.newReset t.b).env = .junk := ho
  simp only [Page.fail, props_of_look hd]
  rcases ho' with ho' | ho' <;> simp only [ho']

/-! ## The failed snippet -/

/-- The parameters that the nodes of a document show. -/
def DN.args : DN V X → List (Args X)
  | .err _ a => [a]
  | .elem _ _ k => go k
  | _ => []
where
  go : List (DN V X) → List (Args X)
    | [] => []
    | n :: l => n.args ++ go l

omit [DecidableEq V] in
theorem args_append : ∀ (l1 l2 : List (DN V X)), DN.args.go (l1 ++ l2) = DN.args.go l1 ++ DN.args.go l2
  | [], _ => rfl
  | n :: l, l2 => by simp only [List.cons_append, DN.args.go, args_append l l2, List.append_assoc]

omit [DecidableEq V] in
/-- Everything in a new instance of a snippet that shows the parameters shows the arguments with which it is rendered. -/
theorem mk_args (env : σ) (a : Args X) : ∀ (t : T σ V X) (S : List Nat) (s : St V X), ∀ c ∈ DN.args.go (mk env t S (some a) s).2.1.dom, c = a := by
  intro t
  induction t with
  | nil => intro S s c h; simp [mk, F.dom, DN.args.go] at h
  | lit _ nx ih => intro S s c h; exact ih S _ c (by simpa [mk, F.dom, DN.args.go, DN.args] using h)
  | err nx ih =>
    intro S s c h
    simp only [mk, F.dom, DN.args.go, DN.args, List.cons_append, List.nil_append, List.mem_cons] at h
    exact h.elim id (ih S _ c)
  | text f nx ih =>
    intro S s c h
    simp only [mk] at h
    split at h
    · simp [F.dom, DN.args.go] at h
    · exact ih S _ c (by simpa [F.dom, DN.args.go, DN.args] using h)
  | eff pre f nx ih =>
    intro S s c h
    simp only [mk] at h
    split at h
    · exact ih S _ c h
    · split at h
      · simp [F.dom, DN.args.go] at h
      · exact ih S _ c h
  | elem tag k nx ihk ih =>
    intro S s c h
    have h1 := ihk S s.next c
    simp only [mk] at h
    split at h <;> rename_i he <;> rw [he] at h1
    · exact h1 (by simpa [F.dom, DN.args.go, DN.args] using h)
    · simp only [F.dom, DN.args.go, DN.args, List.mem_append] at h
      exact h.elim h1 (ih S _ c)
  | ife cond k nx ihk ih =>
    intro S s c h
    simp only [mk] at h
    split at h
    · simp [F.dom, DN.args.go] at h
    · exact ih S _ c (by simpa [F.dom] using h)
    · have h1 := ihk S s c
      split at h <;> rename_i he <;> rw [he] at h1
      · simp [F.dom, DN.args.go] at h
      · simp only [F.dom, args_append, List.mem_append] at h
        exact h.elim h1 (ih S _ c)
  | bnd p sn k nx _ ihk ih =>
    intro S s c h
    have h1 := ihk (s.n :: S) s.next c
    simp only [mk] at h
    split at h <;> rename_i he <;> rw [he] at h1
    · simp only [F.dom, args_append, List.mem_append] at h
      exact h.elim h1 (ih S _ c)
    · split at h
      · exact ih S _ c (by simpa [F.dom] using h)
      · simp [F.dom, DN.args.go] at h

/-- `svelte-boundary.failed`: snippet `j` is rendered with the arguments `a` in the boundary, which shows nothing: the document
    is that before with the nodes of the new instance in the place of the content. -/
theorem show_snip (h : p.WF) (hd : look t.b p.root [] = some d) (hk : d.k = .nil) {j : Nat} (hj : t.f = .snip j) {a : Args X}
    {s : St V X} {k' : F σ V X} (hm : mk p.env (d.sn j) (t.b :: d.S) (some a) p.st = (s, k', none)) :
    (p.show cfg t a).root = put t.b (.failed a) k' p.root ∧ (p.show cfg t a).root.dom = fill t.b k'.dom p.root ∧
      (p.show cfg t a).st = s.emit (.shown t.n t.b a j) ∧ (p.show cfg t a).env = p.env ∧ ∀ c ∈ DN.args.go k'.dom, c = a := by
  have h1 : p.show cfg t a = p.at t.b (.show t.n a j) := by simp only [Page.show, props_of_look hd, hj]
  rw [h1, at_some h _ hd]
  simp only [doAct, hm, atRes, hk, F.app]
  refine ⟨rfl, dom_put, rfl, rfl, ?_⟩
  have := mk_args p.env a (d.sn j) (t.b :: d.S) p.st
  rw [hm] at this
  exact this

/-- `svelte-boundary.failed-falsy`: if `failed` was falsy, nothing is rendered: the page stays as it is. -/
theorem show_falsy (hd : look t.b p.root [] = some d) (hj : t.f = .falsy) (a : Args X) : p.show cfg t a = p.emit (.empty t.n) := by
  simp only [Page.show, props_of_look hd, hj]

/-- `svelte-boundary.failed-throws`: an exception `y` that creating the failed snippet throws goes to the boundaries around the
    boundary (`d.E`, which does not have the boundary itself), and the snippet is not rendered. -/
theorem show_throws (h : p.WF) (hd : look t.b p.root [] = some d) {j : Nat} (hj : t.f = .snip j) {a : Args X}
    {s : St V X} {k' : F σ V X} {y : X} (hm : mk p.env (d.sn j) (t.b :: d.S) (some a) p.st = (s, k', some y)) :
    Passed { p with st := s.kill k' } (p.show cfg t a) d.E t y ∧ ∀ q ∈ d.E, q.1 ≠ t.b := by
  have h1 : p.show cfg t a = p.at t.b (.show t.n a j) := by simp only [Page.show, props_of_look hd, hj]
  have h2 := put_look h.nodup hd
  refine ⟨?_, fun q hq => (look_E h.nodup hd q hq).2⟩
  rw [h1, at_some h _ hd]
  simp only [doAct, hm]
  refine ⟨rfl, fun c hc => ?_, fun hc => ?_⟩
  · have hc' : firstAble p.env d.E = some c := hc
    simp only [atRes, hc']
    obtain ⟨l, h3, h4⟩ := kill_log ((s.kill k').emit (.raised t.n y)) (kids c.1 (put t.b d.m d.k p.root))
    refine ⟨rfl, rfl, l, ?_, h4⟩
    simp only [Page.after, St.take, h3]
    simp [St.emit, St.kill]
  · have hc' : firstAble p.env d.E = none := hc
    simp only [atRes, hc']
    exact ⟨h2, rfl, by simp [Page.after, St.emit]⟩

end

omit [DecidableEq V] in
/-- `svelte-boundary.failed-throws`, second sentence: the first run of an `$effect.pre`, or of an expression, that throws while the snippet is created is such an exception. -/
theorem mk_first_run (env : σ) (f : Fn σ V X) (nx : T σ V X) (S : List Nat) (ev : Option (Args X)) (s : St V X) {y : X}
    (hf : f.run (f.dep env) = .error y) :
    mk env (.eff true f nx) S ev s = (s, .nil, some y) ∧ mk env (.text f nx) S ev s = (s, .nil, some y) := by
  simp only [mk, hf, and_self]

end SvelteAsync.Pkg16SpecialElements12
