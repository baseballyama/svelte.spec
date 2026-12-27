/-
  Annex D.7 (SvelteSSR), package 15-components-11: a program and the program without its wrappers that only
  call the component (`Code.simp`) do the same, in any two states that look alike from the current component
  context (`run_sim`), and so do their pages under all events (`page_sim`).
  See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Pkg15Components11Contexts

namespace SvelteSSR.Pkg15Components11

open SvelteRender.Pkg15Components06 (Val Lit Ctx)

/-! ## Programs without wrappers that only call the component -/

/-- A wrapper, or the component itself if the function does nothing before the call. -/
def wrapOf : Code → Code → Code
  | .skip, c => c
  | w, c => .wrap w c

/-- The program without the functions that only call a component with the arguments that they receive and return
    the result (component.function.wrapper), at every place: roots of nested calls, static and dynamic component
    elements, wrapped components. -/
def Code.simp : Code → Code
  | .seq a b => .seq a.simp b.simp
  | .api l f t c e opt => .api l f t c.simp e opt
  | .render l t c e opt => .render l t c.simp e opt
  | .reg h l fn => .reg h l fn.simp
  | .el k => .el k.simp
  | .elem ref c e => .elem ref c.simp e
  | .dyn l i cs e => .dyn l i (fun n => (cs n).simp) e
  | .comp a b exp => .comp a.simp b.simp exp
  | .wrap w c => wrapOf w.simp c.simp
  | c => c

theorem close_wrapOf (p : Ex) (w c : Code) : (wrapOf w c).close p = wrapOf (w.close p) (c.close p) := by
  cases w <;> rfl

theorem close_simp (p : Ex) (c : Code) : (c.close p).simp = c.simp.close p := by
  induction c with
  | seq a b iha ihb => simp [Code.close, Code.simp, iha, ihb]
  | wrap a b iha ihb => simp [Code.close, Code.simp, iha, ihb, close_wrapOf]
  | _ => rfl

theorem deps_simp (c : Code) : c.simp.deps = c.deps := by
  induction c with
  | seq a b iha ihb => simp [Code.deps, Code.simp, iha, ihb]
  | wrap a b iha ihb =>
    rw [Code.simp, Code.deps, ← iha, ← ihb]
    cases a.simp <;> simp [wrapOf, Code.deps]
  | api l f t c e opt _ => cases f <;> rfl
  | _ => rfl

theorem run_wrapOf (srv : Bool) (w c : Code) (p : Ex) (s : St) :
    run srv (wrapOf w c) p s = run srv (.wrap w c) p s := by
  cases w <;> rfl

theorem callback_wrapOf (w c : Code) (s : St) : callback (wrapOf w c) s = callback (.wrap w c) s := by
  cases w <;> rfl

theorem run_nullish (srv : Bool) {c : Code} (h : c.nullish = true) (p : Ex) (s : St) : run srv c p s = (none, s) := by
  cases c <;> first | rfl | cases h

/-! ## Corresponding nodes and states -/

/-- Corresponding callbacks: the same up to wrappers and the numbers of the contexts, which exist. -/
structure JRel (c N n : Nat) (j j' : Job) : Prop where
  h : j.h = j'.h
  l : j.l = j'.l
  ran : j.ran = j'.ran
  ctx : j.ctx = j'.ctx.map (idx c N)
  lt : ∀ i, j'.ctx = some i → i < n
  fn : j'.fn = j.fn.simp

/-- Corresponding nodes. -/
inductive NRel (c N n : Nat) : Nd → Nd → Prop where
  | nil : NRel c N n .nil .nil
  | seq {a b a' b' : Nd} : NRel c N n a a' → NRel c N n b b' → NRel c N n (.seq a b) (.seq a' b')
  | text (k : Nat) : NRel c N n (.text k) (.text k)
  | live (e : Ex) : NRel c N n (.live e) (.live e)
  | el {k k' : Nd} : NRel c N n k k' → NRel c N n (.el k) (.el k')
  | comp (ref : Option Nat) (ret : Option Ex) {k k' : Nd} : NRel c N n k k' → NRel c N n (.comp ref ret k) (.comp ref ret k')
  | slot (l : Nat) {k k' : Nd} : NRel c N n k k' → NRel c N n (.slot l k) (.slot l k')
  | tree (l d d' : Nat) (ret : Option Ex) {k k' : Nd} : NRel c N n k k' → NRel c N n (.tree l d ret k) (.tree l d' ret k')
  | job {j j' : Job} {k k' : Nd} : JRel c N n j j' → NRel c N n k k' → NRel c N n (.job j k) (.job j' k')

variable {c N : Nat}

theorem NRel.mono {n m : Nat} (hnm : n ≤ m) {a b : Nd} (h : NRel c N n a b) : NRel c N m a b := by
  induction h with
  | nil => exact .nil
  | seq _ _ ih ih' => exact .seq ih ih'
  | text k => exact .text k
  | live e => exact .live e
  | el _ ih => exact .el ih
  | comp ref ret _ ih => exact .comp ref ret ih
  | slot l _ ih => exact .slot l ih
  | tree l d d' ret _ ih => exact .tree l d d' ret ih
  | job hj _ ih => exact .job ⟨hj.h, hj.l, hj.ran, hj.ctx, fun i hi => Nat.lt_of_lt_of_le (hj.lt i hi) hnm, hj.fn⟩ ih

/-- The number of component contexts of a state. -/
def St.size (s : St) : Nat := s.x.recs.length

/-- Corresponding states: the contexts look alike from the current one, and all the rest is equal up to wrappers
    and the numbers of the contexts. -/
structure SRel (c N : Nat) (s t : St) : Prop where
  x : CSim c N s.x t.x
  vars : s.vars = t.vars
  counts : s.counts = t.counts
  log : s.log = t.log
  ret : s.ret = t.ret
  own : NRel c N t.size s.own t.own
  cbs : NRel c N t.size s.cbs t.cbs
  out : NRel c N t.size s.out t.out

/-- Corresponding results of corresponding states, of which `t` was the smaller one. -/
structure RRel (c N : Nat) (t : St) (r q : Res) : Prop where
  res : r.1 = q.1
  st : SRel c N r.2 q.2
  size : t.size ≤ q.2.size

theorem RRel.of {s t : St} (h : SRel c N s t) : RRel c N t (none, s) (none, t) := ⟨rfl, h, Nat.le_refl _⟩

theorem RRel.andThen {t : St} {r q : Res} {f g : St → Res} (h : RRel c N t r q)
    (hf : ∀ s' t', SRel c N s' t' → RRel c N t' (f s') (g t')) : RRel c N t (r.andThen f) (q.andThen g) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases r with ⟨_ | e, s'⟩ <;> rcases q with ⟨_ | e', t'⟩ <;> cases h1
  · have := hf s' t' h2
    exact ⟨this.res, this.st, Nat.le_trans h3 this.size⟩
  · exact ⟨rfl, h2, h3⟩

theorem SRel.emit {s t : St} (h : SRel c N s t) (e : Ev) : SRel c N (s.emit e) (t.emit e) :=
  ⟨h.x, h.vars, h.counts, by simp [St.emit, h.log], h.ret, h.own, h.cbs, h.out⟩

theorem SRel.emitted {s t : St} (h : SRel c N s t) (e : Ev) : RRel c N t (none, s.emit e) (none, t.emit e) :=
  ⟨rfl, h.emit e, Nat.le_refl _⟩

theorem RRel.attempt {t : St} {r q : Res} (h : RRel c N t r q) (l : Nat) (b : Bool) :
    RRel c N t (r.attempt l b) (q.attempt l b) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases r with ⟨_ | e, s'⟩ <;> rcases q with ⟨_ | e', t'⟩ <;> cases h1
  · exact ⟨rfl, h2, h3⟩
  · cases b
    · exact ⟨rfl, h2, h3⟩
    · exact ⟨rfl, h2.emit _, h3⟩

theorem acts_size {x : Ctx} : (∀ k, (x.get k).1.recs.length = x.recs.length) ∧ (∀ k, (x.has k).1.recs.length = x.recs.length) ∧
    x.all.1.recs.length = x.recs.length ∧ ∀ k v, (x.set k v).1.recs.length = x.recs.length := by
  have h : ∀ d m y, x.getMap = some (d, m, y) → y.recs.length = x.recs.length := by
    intro d m y h
    simp only [Ctx.getMap] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; rfl
        · cases h; exact setMap_length _ _ _
  refine ⟨fun k => ?_, fun k => ?_, ?_, fun k v => ?_⟩
  · simp only [Ctx.get]; split
    · rfl
    · next e => exact h _ _ _ e
  · simp only [Ctx.has]; split
    · rfl
    · next e => exact h _ _ _ e
  · simp only [Ctx.all]; split
    · rfl
    · next e => exact h _ _ _ e
  · simp only [Ctx.set]; split
    · rfl
    · next e => exact (setMap_length _ _ _).trans (h _ _ _ e)

/-- The state with other component contexts of the same number. -/
theorem SRel.setX {s t : St} (h : SRel c N s t) {x y : Ctx} (hx : CSim c N x y) (hl : y.recs.length = t.x.recs.length) :
    SRel c N { s with x := x } { t with x := y } := by
  have hs : St.size { t with x := y } = t.size := hl
  exact ⟨hx, h.vars, h.counts, h.log, h.ret, hs ▸ h.own, hs ▸ h.cbs, hs ▸ h.out⟩

theorem look_sim {s t : St} (h : SRel c N s t) (l : Nat) (k : Lit) : RRel c N t (none, look s l k) (none, look t l k) := by
  have h1 := h.x.has k.val
  have h2 := h1.2.get k.val
  have hl : ((t.x.has k.val).1.get k.val).1.recs.length = t.x.recs.length := by
    rw [acts_size.1, acts_size.2.1]
  refine ⟨rfl, ?_, Nat.le_of_eq hl.symm⟩
  simp only [look]
  rw [h1.1, h2.1]
  exact (h.setX h2.2 hl).emit _

theorem lookAll_sim {s t : St} (h : SRel c N s t) (l : Nat) : RRel c N t (none, lookAll s l) (none, lookAll t l) := by
  have h1 := h.x.all
  refine ⟨rfl, ?_, Nat.le_of_eq acts_size.2.2.1.symm⟩
  simp only [lookAll]
  rw [h1.1]
  exact (h.setX h1.2 acts_size.2.2.1).emit _

theorem callback_sim (f : Code) : ∀ s t : St, SRel c N s t → RRel c N t (callback f s) (callback f.simp t) := by
  induction f with
  | seq a b iha ihb => intro s t h; exact (iha s t h).andThen ihb
  | wrap a b iha ihb =>
    intro s t h
    rw [Code.simp, callback_wrapOf]
    exact (iha s t h).andThen ihb
  | say l e => intro s t h; simp only [callback, Code.simp, h.vars]; exact h.emitted _
  | get l k => intro s t h; exact look_sim h l k
  | all l => intro s t h; exact lookAll_sim h l
  | api l f b c e opt _ => intro s t h; exact RRel.attempt (r := (some _, s)) (q := (some _, t)) ⟨rfl, h, Nat.le_refl _⟩ l b
  | _ => intro s t h; exact .of h

theorem calls_sim {n : Nat} {a b : Nd} (h : NRel c N n a b) : ∀ s t : St, SRel c N s t → RRel c N t (calls a s) (calls b t) := by
  induction h with
  | seq _ _ ih ih' =>
    intro s t h
    have h1 := ih s t h
    have h2 := ih' _ _ h1.st
    exact ⟨by simp only [calls, h1.res, h2.res], h2.st, Nat.le_trans h1.size h2.size⟩
  | @job j j' k k' hj _ _ =>
    intro s t h
    simp only [calls, hj.h, hj.l, hj.fn]
    have := callback_sim j.fn _ _ (h.emit (.called j'.h j'.l))
    exact ⟨this.res, this.st, this.size⟩
  | _ => intro s t h; exact .of h

theorem html_sim {n : Nat} {a b : Nd} (h : NRel c N n a b) (vs : Nat → Nat) : a.html vs = b.html vs := by
  induction h with
  | seq _ _ ih ih' => simp only [Nd.html, ih, ih']
  | el _ ih => simp only [Nd.html, ih]
  | comp ref ret _ ih => simpa only [Nd.html] using ih
  | slot l _ ih => simpa only [Nd.html] using ih
  | _ => rfl

/-- The state in which a root is called. -/
theorem openT_sim {s t : St} (h : SRel c N s t) (d : Option Nat) (hd : ∀ j, d = some j → j < t.x.recs.length)
    (opt : Option (List (Lit × Lit))) : SRel c N (openT s (d.map (idx c N)) opt) (openT t d opt) :=
  ⟨h.x.enter d hd _, h.vars, h.counts, h.log, rfl, .nil, .nil, .nil⟩

theorem openT_size (t : St) (d : Option Nat) (opt : Option (List (Lit × Lit))) : (openT t d opt).size = t.size + 1 := by
  simp [openT, enter, St.size]

/-- The state after the call. -/
theorem closeT_sim {s t s' t' : St} (l : Nat) (h : SRel c N s t) (h' : SRel c N s' t') (hl : t.size ≤ t'.size) :
    SRel c N (closeT l s s') (closeT l t t') := by
  refine ⟨?_, h'.vars, h'.counts, h'.log, h.ret, h.own.mono hl, h.cbs.mono hl, ?_⟩
  · have := h'.x.cur' t.x.cur (fun j hj => Nat.lt_of_lt_of_le (h.x.lt j hj) hl)
    simp only [closeT, h.x.cur]
    exact this
  · simp only [closeT, h'.ret]
    exact .seq (h.out.mono hl) (.tree _ _ _ _ (.seq h'.out h'.own))

theorem mounted_sim {s t : St} {r q : Res} (l : Nat) (h : SRel c N s t) {u : St} (h' : RRel c N u r q)
    (hl : t.size ≤ u.size) : RRel c N t (mounted l s r) (mounted l t q) := by
  refine ⟨h'.res, ?_, Nat.le_trans hl h'.size⟩
  simp only [mounted, h'.st.ret, h'.st.vars]
  exact (closeT_sim l h h'.st (Nat.le_trans hl h'.size)).emit _

theorem rendered_sim {s t : St} {r q : Res} (l : Nat) (h : SRel c N s t) {u : St} (h' : RRel c N u r q)
    (hl : t.size ≤ u.size) : RRel c N t (rendered l s r) (rendered l t q) := by
  have hl' := Nat.le_trans hl h'.size
  have h1 := calls_sim (.seq h'.st.cbs h'.st.own) _ _ (closeT_sim l h h'.st hl')
  have hm : t.size ≤ (calls (.seq q.2.cbs q.2.own) (closeT l t q.2)).2.size := Nat.le_trans hl' h1.size
  simp only [rendered, h'.res, h1.res]
  cases q.1.or (calls (.seq q.2.cbs q.2.own) (closeT l t q.2)).1 with
  | some e => exact ⟨rfl, h1.st, hm⟩
  | none =>
    simp only [h1.st.vars, html_sim h'.st.out]
    exact ⟨rfl, h1.st.emit _, hm⟩

theorem openI_sim {s t : St} (h : SRel c N s t) : SRel c N (openI s) (openI t) := by
  have hl : t.size ≤ (openI t).size := by simp [openI, enter, St.size]
  refine ⟨?_, h.vars, h.counts, h.log, h.ret, .nil, h.cbs.mono hl, .nil⟩
  simp only [openI, h.x.cur]
  exact h.x.enter _ h.x.lt _

/-- **What code does depends only on what it can see** (component.function.wrapper, context.mount-option): in
    corresponding states, code and the code without the wrappers that only call a component have the same
    exception, log, exports and state variables, and corresponding output, callbacks and contexts. -/
theorem run_sim (srv : Bool) (k : Code) : ∀ (p : Ex) (s t : St), SRel c N s t →
    RRel c N t (run srv k p s) (run srv k.simp p t) := by
  induction k with
  | seq a b iha ihb => intro p s t h; exact (iha p s t h).andThen (ihb p)
  | wrap a b iha ihb =>
    intro p s t h
    rw [Code.simp, run_wrapOf]
    exact (iha p s t h).andThen (ihb p)
  | say l e => intro p s t h; simp only [run, Code.simp, h.vars]; exact h.emitted _
  | get l k => intro p s t h; exact look_sim h l k
  | all l => intro p s t h; exact lookAll_sim h l
  | set k v =>
    intro p s t h
    exact ⟨rfl, h.setX (h.x.set k.val v.val) (acts_size.2.2.2 _ _), Nat.le_of_eq (acts_size.2.2.2 _ _).symm⟩
  | api l f b k e opt ih =>
    intro p s t h
    cases srv
    · have h1 := ih (.lit ((e.subst p).eval t.vars)) _ _ (openT_sim h t.x.cur h.x.lt opt)
      have h2 := mounted_sim l h h1 (by rw [openT_size]; omega)
      rw [← h.x.cur] at h2
      cases f
      · simp only [run, Code.simp, h.vars]; exact h2
      · simp only [run, Code.simp, h.vars]; exact h2
      · exact .of h
    · exact RRel.attempt (r := (some _, s)) (q := (some _, t)) ⟨rfl, h, Nat.le_refl _⟩ l b
  | render l b k e opt ih =>
    intro p s t h
    cases srv
    · exact .of h
    · have h1 := ih (.lit ((e.subst p).eval t.vars)) _ _ (openT_sim h none (by simp) opt)
      have h2 := rendered_sim l h h1 (by rw [openT_size]; omega)
      simp only [run, Code.simp, h.vars]
      exact h2.attempt l b
  | reg k l fn _ =>
    intro p s t h
    simp only [run, Code.simp]
    split
    · exact .of h
    · refine ⟨rfl, ⟨h.x, h.vars, h.counts, h.log, h.ret, .seq h.own (.job ⟨rfl, rfl, rfl, h.x.cur, h.x.lt, ?_⟩ .nil),
        h.cbs, h.out⟩, Nat.le_refl _⟩
      exact (close_simp p fn).symm
  | text n => intro p s t h; exact ⟨rfl, ⟨h.x, h.vars, h.counts, h.log, h.ret, h.own, h.cbs, .seq h.out (.text n)⟩, Nat.le_refl _⟩
  | live e => intro p s t h; exact ⟨rfl, ⟨h.x, h.vars, h.counts, h.log, h.ret, h.own, h.cbs, .seq h.out (.live _)⟩, Nat.le_refl _⟩
  | el k ih =>
    intro p s t h
    have h1 := ih p { s with out := .nil } { t with out := .nil } ⟨h.x, h.vars, h.counts, h.log, h.ret, h.own, h.cbs, .nil⟩
    exact ⟨h1.res, ⟨h1.st.x, h1.st.vars, h1.st.counts, h1.st.log, h1.st.ret, h1.st.own, h1.st.cbs,
      .seq (h.out.mono h1.size) (.el h1.st.out)⟩, h1.size⟩
  | elem ref k e ih =>
    intro p s t h
    have h1 := ih (e.subst p) { s with out := .nil, ret := none } { t with out := .nil, ret := none }
      ⟨h.x, h.vars, h.counts, h.log, rfl, h.own, h.cbs, .nil⟩
    simp only [run, Code.simp, h1.st.ret]
    exact ⟨h1.res, ⟨h1.st.x, h1.st.vars, h1.st.counts, h1.st.log, h.ret, h1.st.own, h1.st.cbs,
      .seq (h.out.mono h1.size) (.comp _ _ h1.st.out)⟩, h1.size⟩
  | dyn l i cs e ih =>
    intro p s t h
    have hc := h.counts
    have h0 : SRel c N (St.emit { s with counts := fun j => if j = i then s.counts i + 1 else s.counts j } (.pick l))
        (St.emit { t with counts := fun j => if j = i then t.counts i + 1 else t.counts j } (.pick l)) :=
      SRel.emit (s := { s with counts := fun j => if j = i then s.counts i + 1 else s.counts j })
        (t := { t with counts := fun j => if j = i then t.counts i + 1 else t.counts j })
        ⟨h.x, h.vars, by rw [hc], h.log, h.ret, h.own, h.cbs, h.out⟩ (.pick l)
    have h1 := ih (t.counts i) (e.subst p)
      { (St.emit { s with counts := fun j => if j = i then s.counts i + 1 else s.counts j } (.pick l)) with out := .nil }
      { (St.emit { t with counts := fun j => if j = i then t.counts i + 1 else t.counts j } (.pick l)) with out := .nil }
      ⟨h0.x, h0.vars, h0.counts, h0.log, h0.ret, h0.own, h0.cbs, .nil⟩
    simp only [run, Code.simp]
    rw [show s.counts i = t.counts i by rw [hc]] at h1 h0 ⊢
    by_cases hn : (cs (t.counts i)).nullish = true
    · have hn' : (cs (t.counts i)).simp.nullish = true := by
        cases hh : cs (t.counts i) <;> rw [hh] at hn <;> first | rfl | cases hn
      rw [ite_eq_left hn, ite_eq_left hn']
      exact ⟨rfl, ⟨h0.x, h0.vars, h0.counts, h0.log, h0.ret, h0.own, h0.cbs, .seq h0.out (.slot l .nil)⟩, Nat.le_refl _⟩
    · rw [ite_eq_right hn]
      by_cases hn' : (cs (t.counts i)).simp.nullish = true
      · -- a wrapper of undefined or null
        rw [ite_eq_left hn']
        rw [run_nullish srv hn'] at h1
        exact ⟨h1.res, ⟨h1.st.x, h1.st.vars, h1.st.counts, h1.st.log, h.ret, h1.st.own, h1.st.cbs,
          .seq h.out (.slot l h1.st.out)⟩, Nat.le_refl _⟩
      · rw [ite_eq_right hn']
        exact ⟨h1.res, ⟨h1.st.x, h1.st.vars, h1.st.counts, h1.st.log, h.ret, h1.st.own, h1.st.cbs,
          .seq (h.out.mono h1.size) (.slot l h1.st.out)⟩, h1.size⟩
  | comp a b exp iha ihb =>
    intro p s t h
    have h1 := (iha p _ _ (openI_sim h)).andThen (ihb p)
    have hl : t.size ≤ ((run srv a.simp p (openI t)).andThen (run srv b.simp p)).2.size :=
      Nat.le_trans (by simp [openI, enter, St.size]) h1.size
    refine ⟨h1.res, ⟨?_, h1.st.vars, h1.st.counts, h1.st.log, rfl, h.own.mono hl, .seq h1.st.cbs h1.st.own,
      .seq (h.out.mono hl) (.seq h1.st.out h1.st.own)⟩, hl⟩
    have := h1.st.x.cur' t.x.cur (fun j hj => Nat.lt_of_lt_of_le (h.x.lt j hj) hl)
    simp only [run, closeI, h.x.cur]
    exact this
  | skip => intro p s t h; exact .of h
  | undef => intro p s t h; exact .of h
  | null => intro p s t h; exact .of h

/-! ## The later life of pages -/

theorem start_sim {j j' : Job} {s t : St} (hj : JRel c N t.size j j') (h : SRel c N s t) :
    SRel c N (j.start s) (j'.start t) ∧ t.size ≤ (j'.start t).size := by
  have h0 := (SRel.emit (s := { s with x := { s.x with cur := j.ctx }, out := .nil, own := .nil })
    (t := { t with x := { t.x with cur := j'.ctx }, out := .nil, own := .nil })
    ⟨by rw [hj.ctx]; exact h.x.cur' j'.ctx hj.lt, h.vars, h.counts, h.log, h.ret, .nil, h.cbs, .nil⟩ (.called j'.h j'.l))
  have h1 := run_sim false j.fn (.lit 0) _ _ h0
  have hl : t.size ≤ (run false j.fn.simp (.lit 0) (St.emit { t with x := { t.x with cur := j'.ctx }, out := .nil, own := .nil }
    (.called j'.h j'.l))).2.size := h1.size
  simp only [Job.start, hj.fn, hj.h, hj.l]
  refine ⟨⟨?_, h1.st.vars, h1.st.counts, h1.st.log, h1.st.ret, h1.st.own, h1.st.cbs, h1.st.out⟩, hl⟩
  have := h1.st.x.cur' t.x.cur (fun j hj => Nat.lt_of_lt_of_le (h.x.lt j hj) hl)
  simp only [h.x.cur]
  exact this

theorem due_sim {n : Nat} {j j' : Job} (hj : JRel c N n j j') (d : List Nat) : j.due d = j'.due d := by
  simp only [Job.due, hj.ran, hj.h, hj.fn, deps_simp]

/-- What a function on nodes and states does with corresponding arguments. -/
structure VRel (c N : Nat) (t : St) (r q : Nd × St) : Prop where
  nd : NRel c N q.2.size r.1 q.1
  st : SRel c N r.2 q.2
  size : t.size ≤ q.2.size

theorem visit_sim (d : List Nat) {n : Nat} {a b : Nd} (h : NRel c N n a b) : ∀ s t : St, SRel c N s t → n ≤ t.size →
    VRel c N t (visit d a s) (visit d b t) := by
  induction h with
  | seq _ _ ih ih' =>
    intro s t h hn
    have h1 := ih s t h hn
    have h2 := ih' _ _ h1.st (Nat.le_trans hn h1.size)
    exact ⟨.seq (h1.nd.mono h2.size) h2.nd, h2.st, Nat.le_trans h1.size h2.size⟩
  | el _ ih => intro s t h hn; have h1 := ih s t h hn; exact ⟨.el h1.nd, h1.st, h1.size⟩
  | comp ref ret _ ih => intro s t h hn; have h1 := ih s t h hn; exact ⟨.comp _ _ h1.nd, h1.st, h1.size⟩
  | slot l _ ih => intro s t h hn; have h1 := ih s t h hn; exact ⟨.slot _ h1.nd, h1.st, h1.size⟩
  | tree l x x' ret _ ih => intro s t h hn; have h1 := ih s t h hn; exact ⟨.tree _ _ _ _ h1.nd, h1.st, h1.size⟩
  | @job j j' k k' hj _ ih =>
    intro s t h hn
    have hj' : ∀ m, t.size ≤ m → JRel c N m { j with h := j'.h, ran := true } { j' with ran := true } := fun m hm =>
      ⟨rfl, hj.l, rfl, hj.ctx, fun i hi => Nat.lt_of_lt_of_le (hj.lt i hi) (Nat.le_trans hn hm), hj.fn⟩
    simp only [visit, due_sim hj, hj.h]
    split
    · have h1 := start_sim ⟨hj.h, hj.l, hj.ran, hj.ctx, fun i hi => Nat.lt_of_lt_of_le (hj.lt i hi) hn, hj.fn⟩ h
      have h2 := ih _ _ h1.1 (Nat.le_trans hn h1.2)
      have hl := Nat.le_trans h1.2 h2.size
      exact ⟨.job (hj' _ hl) (.seq h2.nd (h1.1.out.mono h2.size)), h2.st, hl⟩
    · have h2 := ih s t h hn
      exact ⟨.job (hj' _ h2.size) h2.nd, h2.st, h2.size⟩
  | nil => intro s t h hn; exact ⟨.nil, h, Nat.le_refl _⟩
  | text k => intro s t h hn; exact ⟨.text k, h, Nat.le_refl _⟩
  | live e => intro s t h hn; exact ⟨.live e, h, Nat.le_refl _⟩

theorem fresh_sim {n : Nat} {a b : Nd} (h : NRel c N n a b) : a.fresh = b.fresh := by
  induction h with
  | seq _ _ ih ih' => simp only [Nd.fresh, ih, ih']
  | job hj _ ih => simp only [Nd.fresh, ih, hj.ran]
  | el _ ih => simpa only [Nd.fresh] using ih
  | comp ref ret _ ih => simpa only [Nd.fresh] using ih
  | slot l _ ih => simpa only [Nd.fresh] using ih
  | tree l x x' ret _ ih => simpa only [Nd.fresh] using ih
  | _ => rfl

theorem rounds_sim (m : Nat) : ∀ (d : List Nat) {n : Nat} {a b : Nd}, NRel c N n a b → ∀ s t : St, SRel c N s t →
    n ≤ t.size → VRel c N t (rounds m d a s) (rounds m d b t) := by
  induction m with
  | zero => intro d n a b h s t hs hn; exact visit_sim d h s t hs hn
  | succ m ih =>
    intro d n a b h s t hs hn
    have h1 := visit_sim d h s t hs hn
    simp only [rounds, fresh_sim h1.nd]
    split
    · have h2 := ih [] h1.nd _ _ h1.st (Nat.le_refl _)
      exact ⟨h2.nd, h2.st, Nat.le_trans h1.size h2.size⟩
    · exact h1

theorem down_sim {n : Nat} {a b : Nd} (h : NRel c N n a b) : ∀ s t : St, SRel c N s t →
    SRel c N (down a s) (down b t) ∧ t.size ≤ (down b t).size := by
  induction h with
  | seq _ _ ih ih' =>
    intro s t h
    have h1 := ih s t h
    have h2 := ih' _ _ h1.1
    exact ⟨h2.1, Nat.le_trans h1.2 h2.2⟩
  | el _ ih => exact ih
  | comp ref ret _ ih => exact ih
  | slot l _ ih => exact ih
  | @job j j' k k' hj _ _ =>
    intro s t h
    simp only [down, hj.ran, hj.h, hj.l, hj.fn]
    split
    · have := run_sim false j.fn (.lit 0) _ _ (h.emit (.called j'.h j'.l))
      exact ⟨this.st, this.size⟩
    · exact ⟨h, Nat.le_refl _⟩
  | _ => intro s t h; exact ⟨h, Nat.le_refl _⟩

theorem trees_sim {n : Nat} {a b : Nd} (h : NRel c N n a b) : NRel c N n a.trees b.trees := by
  induction h with
  | seq _ _ ih ih' => exact .seq ih ih'
  | el _ ih => exact ih
  | comp ref ret _ ih => exact ih
  | slot l _ ih => exact ih
  | job hj _ ih => exact ih
  | tree l x x' ret h _ => exact .tree _ _ _ _ h
  | _ => exact .nil

theorem downRoots_sim {n : Nat} {a b : Nd} (h : NRel c N n a b) : ∀ s t : St, SRel c N s t →
    SRel c N (downRoots a s) (downRoots b t) ∧ t.size ≤ (downRoots b t).size := by
  induction h with
  | seq _ _ ih ih' =>
    intro s t h
    have h1 := ih s t h
    have h2 := ih' _ _ h1.1
    exact ⟨h2.1, Nat.le_trans h1.2 h2.2⟩
  | tree l x x' ret h _ => exact down_sim h
  | el h _ => exact down_sim (.el h)
  | comp ref ret h _ => exact down_sim (.comp ref ret h)
  | slot l h _ => exact down_sim (.slot l h)
  | job hj h _ => exact down_sim (.job hj h)
  | _ => intro s t h; exact ⟨h, Nat.le_refl _⟩

theorem leftRoots_sim {n : Nat} {a b : Nd} (h : NRel c N n a b) : NRel c N n (leftRoots a) (leftRoots b) := by
  induction h with
  | seq _ _ ih ih' => exact .seq ih ih'
  | tree l x x' ret h _ => exact trees_sim h
  | el h _ => exact trees_sim (.el h)
  | comp ref ret h _ => exact trees_sim (.comp ref ret h)
  | slot l h _ => exact trees_sim (.slot l h)
  | job hj h _ => exact trees_sim (.job hj h)
  | _ => exact .nil

/-- Corresponding pages. The component context that is current between two events does not matter. -/
structure PRel (c N : Nat) (g g' : Page) : Prop where
  ts : NRel c N g'.s.size g.ts g'.ts
  pend : g.pend = g'.pend
  s : SRel c N { g.s with x := { g.s.x with cur := none } } { g'.s with x := { g'.s.x with cur := none } }

theorem PRel.of {g g' : Page} (h1 : NRel c N g'.s.size g.ts g'.ts) (h2 : g.pend = g'.pend) (h3 : SRel c N g.s g'.s) :
    PRel c N g g' :=
  ⟨h1, h2, ⟨h3.x.cur' none (by simp), h3.vars, h3.counts, h3.log, h3.ret, h3.own, h3.cbs, h3.out⟩⟩

theorem step_sim (fuel : Nat) {g g' : Page} (h : PRel c N g g') (ev : Event) :
    PRel c N (step fuel g ev) (step fuel g' ev) := by
  cases ev with
  | flush =>
    simp only [step, h.pend]
    have h1 := rounds_sim fuel g'.pend h.ts _ _ h.s (Nat.le_refl _)
    exact .of h1.nd rfl h1.st
  | write i n =>
    have hv : g.s.vars = g'.s.vars := h.s.vars
    simp only [step, h.pend, hv]
    split
    · refine .of h.ts rfl ?_
      exact ⟨h.s.x, rfl, h.s.counts, h.s.log, h.s.ret, h.s.own, h.s.cbs, h.s.out⟩
    · refine .of h.ts rfl ?_
      exact ⟨h.s.x, rfl, h.s.counts, h.s.log, h.s.ret, h.s.own, h.s.cbs, h.s.out⟩
  | unmount =>
    simp only [step]
    have h1 := downRoots_sim h.ts { g.s with x := { g.s.x with cur := none }, out := .nil, own := .nil }
      { g'.s with x := { g'.s.x with cur := none }, out := .nil, own := .nil }
      ⟨h.s.x, h.s.vars, h.s.counts, h.s.log, h.s.ret, .nil, h.s.cbs, .nil⟩
    refine .of (.seq ((leftRoots_sim h.ts).mono h1.2) h1.1.out) h.pend ?_
    exact ⟨h1.1.x, h1.1.vars, h1.1.counts, h1.1.log, h1.1.ret, h1.1.own, h1.1.cbs, .nil⟩

theorem play_sim (fuel : Nat) (evs : List Event) : ∀ {g g' : Page}, PRel c N g g' →
    PRel c N (play fuel g evs) (play fuel g' evs) := by
  induction evs with
  | nil => intro g g' h; exact h
  | cons ev evs ih => intro g g' h; exact ih (step_sim fuel h ev)

theorem targets_sim {n : Nat} {a b : Nd} (h : NRel c N n a b) (vs : Nat → Nat) : a.targets vs = b.targets vs := by
  induction h with
  | seq _ _ ih ih' => simp only [Nd.targets, ih, ih']
  | tree l x x' ret h ih => simp only [Nd.targets, ih, html_sim h]
  | el _ ih => simpa only [Nd.targets] using ih
  | comp ref ret _ ih => simpa only [Nd.targets] using ih
  | slot l _ ih => simpa only [Nd.targets] using ih
  | job hj _ ih => simpa only [Nd.targets] using ih
  | _ => rfl

theorem refs_sim {n : Nat} {a b : Nd} (h : NRel c N n a b) (vs : Nat → Nat) : a.refs vs = b.refs vs := by
  induction h with
  | seq _ _ ih ih' => simp only [Nd.refs, ih, ih']
  | tree l x x' ret h ih => simpa only [Nd.refs] using ih
  | el _ ih => simpa only [Nd.refs] using ih
  | comp ref ret _ ih => simp only [Nd.refs, ih]
  | slot l _ ih => simpa only [Nd.refs] using ih
  | job hj _ ih => simpa only [Nd.refs] using ih
  | _ => rfl

theorem obs_sim {g g' : Page} (h : PRel c N g g') : g.obs = g'.obs := by
  have hv : g.s.vars = g'.s.vars := h.s.vars
  have hl : g.s.log = g'.s.log := h.s.log
  simp only [Page.obs, hv, hl, targets_sim h.ts, refs_sim h.ts]

end SvelteSSR.Pkg15Components11
