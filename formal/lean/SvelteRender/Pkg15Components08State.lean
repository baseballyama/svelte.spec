/-
  Annex D.6 (SvelteRender), package 15-components-08: what always holds of the state of a page: the sources
  of the instances, the log, and the counts of the callbacks (`SInv`); that the code of a callback, a teardown
  and a run of a user effect keep it.
-/
import SvelteRender.Pkg15Components08

namespace SvelteRender.Pkg15Components08

/-! ## The log -/

/-- The event is a run of a user effect. See component.mount.effects-deferred. -/
def Ev.isRun : Ev → Bool
  | .run _ _ => true
  | _ => false

/-- The event is a teardown. See component.mount.effects-deferred. -/
def Ev.isClean : Ev → Bool
  | .clean _ _ => true
  | _ => false

@[simp] theorem runs_append (a b : List Ev) (k : Key) : runs (a ++ b) k = runs a k + runs b k := by
  simp [runs, List.countP_append]

@[simp] theorem cleans_append (a b : List Ev) (k : Key) : cleans (a ++ b) k = cleans a k + cleans b k := by
  simp [cleans, List.countP_append]

@[simp] theorem hist_append (a b : List Ev) (n i : Nat) : hist (a ++ b) n i = hist a n i ++ hist b n i := by
  simp [hist, List.filterMap_append]

theorem runs_zero {es : List Ev} {k : Key} (h : ∀ c, Ev.run k c ∉ es) : runs es k = 0 := by
  unfold runs
  rw [List.countP_eq_zero]
  intro e he
  cases e <;> simp
  rintro rfl; exact h _ he

theorem cleans_zero {es : List Ev} {k : Key} (h : ∀ c, Ev.clean k c ∉ es) : cleans es k = 0 := by
  unfold cleans
  rw [List.countP_eq_zero]
  intro e he
  cases e <;> simp
  rintro rfl; exact h _ he

theorem cleans_pos {es : List Ev} {k : Key} {c : Bool} (h : Ev.clean k c ∈ es) : 0 < cleans es k := by
  unfold cleans
  rw [List.countP_pos_iff]
  exact ⟨_, h, by simp⟩

theorem runs_pos {es : List Ev} {k : Key} {c : Bool} (h : Ev.run k c ∈ es) : 0 < runs es k := by
  unfold runs
  rw [List.countP_pos_iff]
  exact ⟨_, h, by simp⟩

/-- What holds of an event when `l` is the log before it: a callback runs after the initialization of its
    instance, while its nodes are in the document (lifecycle.onmount.timing), and a read gives the last value
    that the code of the same instance has given to the variable (component.instance.independent). -/
def OkAt (l : List Ev) : Ev → Prop
  | .run k c => c = true ∧ Ev.ready k.n ∈ l
  | .val n i v => (hist l n i).getLast? = some v
  | _ => True

/-- `OkAt` holds of every event of the log. See component.mount.effects-deferred. -/
def LogOk (l : List Ev) : Prop := ∀ l1 e l2, l = l1 ++ e :: l2 → OkAt l1 e

theorem logOk_snoc {l : List Ev} {e : Ev} (h : LogOk l) (he : OkAt l e) : LogOk (l ++ [e]) := by
  intro l1 x l2 heq
  rcases List.eq_nil_or_concat l2 with rfl | ⟨l3, y, rfl⟩
  · have h2 := List.append_inj' heq (by simp)
    obtain ⟨rfl, h3⟩ := h2
    simp only [List.cons.injEq, and_true] at h3
    subst h3; exact he
  · rw [List.concat_eq_append] at heq
    have h2 := List.append_inj' (s₁ := l) (s₂ := l1 ++ x :: l3) (t₁ := [e]) (t₂ := [y]) (by simpa using heq) (by simp)
    exact h l1 x l3 h2.1

/-! ## The sources of the instances -/

/-- `e` is the scope of an instance that has been created. See sec-component-structure-runtime. -/
def InstEnv (M : List Made) (e : Env) : Prop := ∃ m, M[e.inst]? = some m ∧ m.isInst = true ∧ m.env = e

/-- The user effect that statement or directive `k.r` of the node `k.n` registers. See sec-createusereffect. -/
def want (M : List Made) (k : Key) : Option Decl := (M[k.n]?).bind (·.wants k.r)

/-- The variables of the scopes `E`: each has a source of its own, whose value is the last one that the code of
    the instance has given to the variable. See sec-set. -/
structure Vars (s : St) (E : Env → Prop) : Prop where
  val : ∀ e : Env, E e → ∀ i a : Nat, e.vars[i]? = some a →
    a < s.srcs.length ∧ (hist s.log e.inst i).getLast? = some (s.val a)
  inj : ∀ e e' : Env, E e → E e' → ∀ i i' a : Nat, e.vars[i]? = some a → e'.vars[i']? = some a → e = e' ∧ i = i'
  fn : ∀ e e' : Env, E e → E e' → e.inst = e'.inst → e = e'

/-- What the operations of a callback of the instance `e.inst` leave as it is.
    See component.instance.independent. -/
structure Ops (e : Env) (s s' : St) : Prop where
  made : s'.made = s.made
  doc : s'.doc = s.doc
  dyn : s'.dyn = s.dyn
  len : s'.srcs.length = s.srcs.length
  other : ∀ a, a ∉ e.vars → s'.val a = s.val a ∧ s'.ver a = s.ver a
  log : ∃ es, s'.log = s.log ++ es ∧ ∀ x ∈ es, x.isRun = false ∧ x.isClean = false ∧
    ∀ n i, n ≠ e.inst ∨ e.vars.length ≤ i → hist [x] n i = []

theorem Ops.refl (e : Env) (s : St) : Ops e s s := ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, [], by simp, by simp⟩

theorem Ops.trans {e : Env} {a b c : St} (h : Ops e a b) (g : Ops e b c) : Ops e a c := by
  obtain ⟨es, h1, h2⟩ := h.log
  obtain ⟨es', g1, g2⟩ := g.log
  refine ⟨g.made.trans h.made, g.doc.trans h.doc, g.dyn.trans h.dyn, g.len.trans h.len,
    fun a ha => ⟨(g.other a ha).1.trans (h.other a ha).1, (g.other a ha).2.trans (h.other a ha).2⟩, es ++ es', by rw [g1, h1, List.append_assoc], ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h2 x hx
  · exact g2 x hx

theorem hist_nil {es : List Ev} {n i : Nat} (h : ∀ x ∈ es, hist [x] n i = []) : hist es n i = [] := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    rw [show x :: xs = [x] ++ xs from rfl, hist_append, h x (by simp), ih fun y hy => h y (by simp [hy])]
    rfl

theorem val_set (s : St) (a b v w : Nat) (l : List Ev) (ha : a < s.srcs.length) :
    ({ s with srcs := s.srcs.set a (v, w), log := l } : St).val b = if b = a then v else s.val b := by
  by_cases h : b = a
  · subst h; simp [St.val, ha]
  · have : a ≠ b := fun h' => h h'.symm
    simp [St.val, h, List.getElem?_set_ne this]

theorem ver_set (s : St) (a b v w : Nat) (l : List Ev) (h : b ≠ a) :
    ({ s with srcs := s.srcs.set a (v, w), log := l } : St).ver b = s.ver b := by
  simp [St.ver, List.getElem?_set_ne (Ne.symm h)]

theorem hist_wrote (n i v n' i' : Nat) : hist [.wrote n i v] n' i' = if n = n' ∧ i = i' then [v] else [] := by
  simp only [hist, List.filterMap_cons, List.filterMap_nil]
  split <;> rename_i h <;> split at h <;> simp_all

theorem getElem?_lt {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : i < l.length := by
  rw [List.getElem?_eq_some_iff] at h; exact h.1

/-- Set keeps the sources of the scopes. -/
theorem write_spec {s : St} {E : Env → Prop} (h : Vars s E) (hl : LogOk s.log) {e : Env} (he : E e)
    (i v : Nat) : Vars (write e i v s) E ∧ LogOk (write e i v s).log ∧ Ops e s (write e i v s) := by
  unfold write
  split
  · exact ⟨h, hl, Ops.refl e s⟩
  · rename_i a ha
    have hlt := (h.val e he i a ha).1
    have hmem : a ∈ e.vars := List.mem_of_getElem? ha
    have key : ∀ s' : St, s'.log = s.log ++ [.wrote e.inst i v] → s'.srcs.length = s.srcs.length →
        s'.val a = v → (∀ b, b ≠ a → s'.val b = s.val b) → Vars s' E := by
      intro s' h1 h2 h3 h4
      refine ⟨fun e' he' i' a' ha' => ⟨by rw [h2]; exact (h.val e' he' i' a' ha').1, ?_⟩, h.inj, h.fn⟩
      rw [h1, hist_append, hist_wrote]
      by_cases hc : e.inst = e'.inst ∧ i = i'
      · obtain ⟨hc1, rfl⟩ := hc
        have := h.fn e e' he he' hc1
        subst this
        have haa : a' = a := by rw [ha] at ha'; exact (Option.some.inj ha').symm
        subst haa
        simp [h3]
      · rw [ite_eq_right hc, List.append_nil]
        have hne : a' ≠ a := by
          rintro rfl
          have := h.inj e e' he he' i i' a' ha ha'
          exact hc ⟨by rw [this.1], this.2⟩
        rw [h4 a' hne]; exact (h.val e' he' i' a' ha').2
    have entry : ∀ x ∈ [Ev.wrote e.inst i v], x.isRun = false ∧ x.isClean = false ∧
        ∀ n j, n ≠ e.inst ∨ e.vars.length ≤ j → hist [x] n j = [] := by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      refine ⟨rfl, rfl, fun n j hn => ?_⟩
      rw [hist_wrote, ite_eq_right]
      rintro ⟨h1, h2⟩
      have := getElem?_lt ha
      rcases hn with hn | hn
      · exact hn h1.symm
      · omega
    split
    · rename_i hv
      exact ⟨key _ rfl rfl hv fun _ _ => rfl, logOk_snoc hl trivial, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, _, rfl, entry⟩
    · have hval := fun b => val_set s a b v (s.ver a + 1) (s.log ++ [.wrote e.inst i v]) hlt
      refine ⟨key _ rfl (by simp [St.put]) ((hval a).trans (by simp)) (fun b hb => (hval b).trans (by simp [hb])),
        logOk_snoc hl trivial, rfl, rfl, rfl, by simp [St.put], fun b hb => ?_, _, rfl, entry⟩
      have hne : b ≠ a := by rintro rfl; exact hb hmem
      exact ⟨(hval b).trans (by rw [ite_eq_right hne]), ver_set s a b v _ _ hne⟩

theorem hist_val (n i v n' i' : Nat) : hist [.val n i v] n' i' = [] := rfl

theorem runOp_spec {s : St} {E : Env → Prop} (h : Vars s E) (hl : LogOk s.log) {e : Env} (he : E e) (o : Op) :
    Vars (runOp e s o) E ∧ LogOk (runOp e s o).log ∧ Ops e s (runOp e s o) := by
  cases o with
  | write i v => exact write_spec h hl he i v
  | inc i =>
    simp only [runOp]
    split
    · exact ⟨h, hl, Ops.refl e s⟩
    · exact write_spec h hl he i _
  | read i =>
    simp only [runOp]
    split
    · exact ⟨h, hl, Ops.refl e s⟩
    · rename_i a ha
      refine ⟨⟨fun e' he' i' a' ha' => ?_, h.inj, h.fn⟩, logOk_snoc hl (h.val e he i a ha).2,
        rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, _, rfl, ?_⟩
      · have := h.val e' he' i' a' ha'
        simp only [St.put, hist_append, hist_val, List.append_nil]
        exact this
      · intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        exact ⟨rfl, rfl, fun _ _ _ => rfl⟩

/-- The operations of a callback keep the sources of all scopes, and change only the variables of their own
    instance (component.instance.independent). -/
theorem runOps_spec {E : Env → Prop} {e : Env} (he : E e) : ∀ (ops : List Op) {s : St}, Vars s E → LogOk s.log →
    Vars (runOps e ops s) E ∧ LogOk (runOps e ops s).log ∧ Ops e s (runOps e ops s)
  | [], s, h, hl => ⟨h, hl, Ops.refl e s⟩
  | o :: os, s, h, hl => by
    obtain ⟨h1, h2, h3⟩ := runOp_spec h hl he o
    obtain ⟨g1, g2, g3⟩ := runOps_spec he os h1 h2
    exact ⟨g1, g2, h3.trans g3⟩

/-! ## The invariant of the state -/

/-- The counts of one user effect. It has not run: no callback, no teardown. It has run: the callback once,
    if its reads are not tracked, and it then has no dependency (lifecycle.onmount.untracked); if the callback
    returns a function, there is a teardown for each run except the last, whose function is [[Teardown]]
    until it is called; otherwise there is none (lifecycle.onmount.cleanup). -/
def KeyOk (M : List Made) (l : List Ev) (k : Key) (d : Dyn) : Prop :=
  (d.ran = false → runs l k = 0 ∧ cleans l k = 0 ∧ d.td = false) ∧
  (d.ran = true → ∃ c, want M k = some c ∧ 1 ≤ runs l k ∧ (c.kind.tracked = false → runs l k = 1 ∧ d.deps = []) ∧
    (c.ret.callable = true → cleans l k + (if d.td then 1 else 0) = runs l k) ∧
    (c.ret.callable = false → cleans l k = 0 ∧ d.td = false))

/-- What always holds of the state. See sec-reactivity-effect-records. -/
structure SInv (s : St) : Prop where
  vars : Vars s (InstEnv s.made)
  log : LogOk s.log
  dyn : ∀ k, KeyOk s.made s.log k (s.dyn k)
  removed : ∀ k c, Ev.clean k c ∈ s.log → ∀ d, want s.made k = some d → d.kind.tracked = false → c = false
  owner : ∀ (n : Nat) (m : Made), s.made[n]? = some m → InstEnv s.made m.env
  first : ∀ (n : Nat) (m : Made) (ps : List Nat) (ss : List Stmt), s.made[n]? = some m → m.what = .inst ps ss →
    m.env.inst = n ∧ m.env.vars.length = (inits ps ss).length ∧
      ∀ i v, (inits ps ss)[i]? = some v → (hist s.log n i).head? = some v
  fresh : ∀ n i, s.made.length ≤ n → hist s.log n i = []
  deps : ∀ k, ∀ d ∈ (s.dyn k).deps, ∃ m, s.made[k.n]? = some m ∧ d.1 ∈ m.env.vars

theorem want_lt {M : List Made} {k : Key} {d : Decl} (h : want M k = some d) : k.n < M.length := by
  unfold want at h
  cases hm : M[k.n]? with
  | none => simp [hm] at h
  | some m => exact getElem?_lt hm

theorem want_append {M N : List Made} {k : Key} (h : k.n < M.length) : want (M ++ N) k = want M k := by
  simp [want, List.getElem?_append_left h]

theorem instEnv_append {M N : List Made} {e : Env} (h : InstEnv M e) : InstEnv (M ++ N) e := by
  obtain ⟨m, h1, h2⟩ := h
  exact ⟨m, by rw [List.getElem?_append_left (getElem?_lt h1)]; exact h1, h2⟩

theorem SInv.ran_lt {s : St} (h : SInv s) {k : Key} (hr : (s.dyn k).ran = true) : k.n < s.made.length := by
  obtain ⟨c, hc, _⟩ := (h.dyn k).2 hr
  exact want_lt hc

theorem SInv.clean_lt {s : St} (h : SInv s) {k : Key} {c : Bool} (hc : Ev.clean k c ∈ s.log) : k.n < s.made.length := by
  cases hr : (s.dyn k).ran with
  | true => exact h.ran_lt hr
  | false => have := ((h.dyn k).1 hr).2.1; have := cleans_pos hc; omega

/-- An event that is neither a call nor a write keeps the sources. -/
theorem vars_put {s s' : St} {E : Env → Prop} (h : Vars s E) {es : List Ev} (h1 : s'.srcs = s.srcs)
    (h2 : s'.log = s.log ++ es) (h3 : ∀ e, E e → ∀ i, i < e.vars.length → hist es e.inst i = []) : Vars s' E := by
  refine ⟨fun e he i a ha => ?_, h.inj, h.fn⟩
  have := h.val e he i a ha
  rw [h2, hist_append, h3 e he i (getElem?_lt ha), List.append_nil, h1]
  exact ⟨this.1, by rw [this.2]; simp [St.val, h1]⟩

/-! ## Teardowns and runs -/

/-- `u` is the effect of statement or directive `u.key.r` of its node, in the scope of this node.
    See sec-createusereffect. -/
def IsUser (M : List Made) (u : User) : Prop :=
  want M u.key = some u.decl ∧ ∃ m, M[u.key.n]? = some m ∧ m.env = u.env

/-- RunTeardown leaves the rest of the state as it is: a teardown of `u` may be appended to the log, and [[Teardown]] of `u` is cleared.
    See sec-runteardown. -/
structure Torn (u : User) (s s' : St) : Prop where
  made : s'.made = s.made
  doc : s'.doc = s.doc
  srcs : s'.srcs = s.srcs
  other : ∀ k, k ≠ u.key → s'.dyn k = s.dyn k
  self : (s'.dyn u.key).ran = (s.dyn u.key).ran ∧ (s'.dyn u.key).deps = (s.dyn u.key).deps ∧ (s'.dyn u.key).td = false
  log : ∃ es, s'.log = s.log ++ es ∧ ∀ x ∈ es, x = .clean u.key (s.partly u.key.n)

theorem teardown_torn (s : St) (u : User) : Torn u s (teardown s u) := by
  unfold teardown
  split
  · refine ⟨rfl, rfl, rfl, fun k hk => by simp [St.put, hk], by simp [St.put], _, rfl, by simp [St.partly, St.has]⟩
  · rename_i h
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl, ⟨rfl, rfl, by simpa using h⟩, [], by simp, by simp⟩

theorem runs_clean (k k' : Key) (c : Bool) : runs [.clean k c] k' = 0 := rfl
theorem cleans_clean (k k' : Key) (c : Bool) : cleans [.clean k c] k' = if k = k' then 1 else 0 := by
  simp [cleans, List.countP_cons]
theorem runs_run (k k' : Key) (c : Bool) : runs [.run k c] k' = if k = k' then 1 else 0 := by
  simp [runs, List.countP_cons]
theorem cleans_run (k k' : Key) (c : Bool) : cleans [.run k c] k' = 0 := rfl

/-- A teardown keeps the invariant, if no node of the instance is in the document or the reads of the effect are
    tracked. -/
theorem teardown_inv {s : St} (h : SInv s) {u : User} (hu : IsUser s.made u)
    (hc : u.decl.kind.tracked = false → (s.dyn u.key).td = true → s.partly u.key.n = false) : SInv (teardown s u) := by
  unfold teardown
  split
  · rename_i ht
    have hran : (s.dyn u.key).ran = true := by
      cases hr : (s.dyn u.key).ran with
      | true => rfl
      | false => rw [((h.dyn u.key).1 hr).2.2] at ht; cases ht
    obtain ⟨c, c1, c2, c3, c4, c5⟩ := (h.dyn u.key).2 hran
    have hcd : c = u.decl := by rw [hu.1] at c1; exact (Option.some.inj c1).symm
    subst hcd
    refine ⟨vars_put h.vars rfl rfl fun _ _ _ _ => rfl, logOk_snoc h.log trivial, fun k => ?_, fun k c hk d hd hd' => ?_,
      h.owner, fun n m ps ss h1 h2 => ?_, fun n i hn => ?_, fun k d hd => h.deps k d ?_⟩
    · by_cases hk : k = u.key
      · subst hk
        simp only [St.put, ↓reduceIte]
        refine ⟨fun hf => ?_, fun _ => ⟨_, hu.1, ?_⟩⟩
        · simp [hran] at hf
        · simp only [runs_append, cleans_append, runs_clean, cleans_clean, ↓reduceIte, Nat.add_zero]
          refine ⟨c2, c3, fun hx => ?_, fun hx => ?_⟩
          · have := c4 hx; rw [ht] at this; simpa using this
          · rw [(c5 hx).2] at ht; cases ht
      · have : KeyOk s.made s.log k (s.dyn k) := h.dyn k
        simp only [St.put, ite_eq_right hk]
        unfold KeyOk at *
        simp only [runs_append, cleans_append, runs_clean, cleans_clean, ite_eq_right (Ne.symm hk), Nat.add_zero]
        exact this
    · simp only [St.put, List.mem_append, List.mem_singleton] at hk
      rcases hk with hk | hk
      · exact h.removed k c hk d hd hd'
      · injection hk with hk1 hk2
        subst hk1
        replace hd : want s.made u.key = some d := hd
        rw [hu.1] at hd
        rw [hk2]
        exact hc (by rw [Option.some.inj hd]; exact hd') ht
    · simp only [St.put, hist_append]
      obtain ⟨f1, f2, f3⟩ := h.first n m ps ss h1 h2
      exact ⟨f1, f2, fun i v hv => by rw [List.head?_append, f3 i v hv]; rfl⟩
    · simp only [St.put, hist_append, h.fresh n i hn]; rfl
    · by_cases hk : k = u.key
      · subst hk; simpa [St.put] using hd
      · simpa [St.put, hk] using hd
  · exact h

theorem keyOk_ext {M : List Made} {l es : List Ev} {k : Key} {d : Dyn} (h : KeyOk M l k d)
    (h1 : runs es k = 0) (h2 : cleans es k = 0) : KeyOk M (l ++ es) k d := by
  unfold KeyOk at *
  simp only [runs_append, cleans_append, h1, h2, Nat.add_zero]
  exact h

theorem ops_counts {e : Env} {s s' : St} (h : Ops e s s') : ∃ es, s'.log = s.log ++ es ∧
    (∀ x ∈ es, x.isRun = false ∧ x.isClean = false) ∧ (∀ k, runs es k = 0) ∧ (∀ k, cleans es k = 0) ∧
    ∀ n i, n ≠ e.inst ∨ e.vars.length ≤ i → hist es n i = [] := by
  obtain ⟨es, h1, h2⟩ := h.log
  refine ⟨es, h1, fun x hx => ⟨(h2 x hx).1, (h2 x hx).2.1⟩, fun k => runs_zero fun c hc => ?_,
    fun k => cleans_zero fun c hc => ?_, fun n i hn => hist_nil fun x hx => (h2 x hx).2.2 n i hn⟩
  · have := (h2 _ hc).1; simp [Ev.isRun] at this
  · have := (h2 _ hc).2.1; simp [Ev.isClean] at this

/-- The code of an instance keeps the invariant. -/
theorem runOps_inv {s : St} (h : SInv s) {e : Env} (he : InstEnv s.made e) (ops : List Op) :
    SInv (runOps e ops s) := by
  obtain ⟨h1, h2, h3⟩ := runOps_spec he ops h.vars h.log
  obtain ⟨es, g1, g2, g3, g4, g5⟩ := ops_counts h3
  refine ⟨by rw [h3.made]; exact h1, h2, fun k => ?_, fun k c hk => ?_, ?_, fun n m ps ss hm hw => ?_, fun n i hn => ?_,
    by rw [h3.made, h3.dyn]; exact h.deps⟩
  · rw [h3.made, h3.dyn, g1]; exact keyOk_ext (h.dyn k) (g3 k) (g4 k)
  · rw [g1, List.mem_append] at hk
    rw [h3.made]
    rcases hk with hk | hk
    · exact h.removed k c hk
    · have := (g2 _ hk).2; simp [Ev.isClean] at this
  · rw [h3.made]; exact h.owner
  · rw [h3.made] at hm
    obtain ⟨f1, f2, f3⟩ := h.first n m ps ss hm hw
    exact ⟨f1, f2, fun i v hv => by rw [g1, hist_append, List.head?_append, f3 i v hv]; rfl⟩
  · rw [h3.made] at hn
    rw [g1, hist_append, h.fresh n i hn, g5 n i (.inl ?_)]; · rfl
    obtain ⟨m, hm, _⟩ := he
    have := getElem?_lt hm
    omega

/-- A run of the user effect `u`: what changes. See lifecycle.onmount.untracked. -/
structure Ran (u : User) (s s' : St) : Prop where
  made : s'.made = s.made
  doc : s'.doc = s.doc
  other : ∀ k, k ≠ u.key → s'.dyn k = s.dyn k
  self : (s'.dyn u.key).ran = true
  log : ∃ es, s'.log = s.log ++ es ∧ (∀ k c, k ≠ u.key → Ev.run k c ∉ es ∧ Ev.clean k c ∉ es) ∧
    ((s.dyn u.key).ran = false → ∀ c, Ev.clean u.key c ∉ es)

theorem Torn.whole {u : User} {s s' : St} (t : Torn u s s') (n : Nat) : s'.whole n = s.whole n := by
  unfold St.whole St.has; rw [t.made, t.doc]

theorem reads_mem {e : Env} {ops : List Op} {a : Nat} (h : a ∈ reads e ops) : a ∈ e.vars := by
  simp only [reads, List.mem_filterMap] at h
  obtain ⟨o, _, h⟩ := h
  split at h
  · exact List.mem_of_getElem? h
  · exact List.mem_of_getElem? h
  · cases h

/-- RunEffect of a dirty user effect whose nodes are in the document keeps the invariant. An effect whose reads
    are not tracked is dirty only before its first run, so it has no teardown yet
    (lifecycle.onmount.untracked). -/
theorem runUser_spec {s : St} (h : SInv s) {u : User} (hu : IsUser s.made u) (hd : dirty s u = true)
    (hdoc : s.whole u.key.n = true) (hready : Ev.ready u.key.n ∈ s.log) : SInv (runUser u s) ∧ Ran u s (runUser u s) := by
  have hfirst : u.decl.kind.tracked = false → (s.dyn u.key).ran = false := by
    intro ht
    cases hr : (s.dyn u.key).ran with
    | false => rfl
    | true =>
      obtain ⟨c, c1, _, c3, _⟩ := (h.dyn u.key).2 hr
      have hcd : c = u.decl := by rw [hu.1] at c1; exact (Option.some.inj c1).symm
      subst hcd
      simp [dirty, hr, (c3 ht).2] at hd
  have t := teardown_torn s u
  have hi := teardown_inv h hu fun ht htd => by rw [((h.dyn u.key).1 (hfirst ht)).2.2] at htd; cases htd
  unfold runUser
  generalize teardown s u = s1 at t hi
  dsimp only
  have hdyn : ∀ x : Dyn, x.ran = true → x.td = u.decl.ret.callable → (u.decl.kind.tracked = false → x.deps = []) →
      (∀ d ∈ x.deps, d.1 ∈ u.env.vars) →
      SInv ({ s1 with dyn := fun k => if k = u.key then x else s1.dyn k }.put (.run u.key (s1.whole u.key.n))) := by
    intro x x1 x2 x3 x4
    refine ⟨vars_put hi.vars rfl rfl fun _ _ _ _ => rfl, logOk_snoc hi.log ⟨?_, ?_⟩, fun k => ?_,
      fun k c hk => ?_, hi.owner, fun n m ps ss h1 h2 => ?_, fun n i hn => ?_, fun k d hd => ?_⟩
    · exact (t.whole _).trans hdoc
    · obtain ⟨es, he, _⟩ := t.log; rw [he]; exact List.mem_append_left _ hready
    · by_cases hk : k = u.key
      · subst hk
        simp only [St.put, ↓reduceIte]
        refine ⟨fun hf => by simp [x1] at hf, fun _ => ⟨u.decl, by rw [t.made]; exact hu.1, ?_⟩⟩
        have ho := hi.dyn u.key
        simp only [runs_append, cleans_append, runs_run, cleans_run, ↓reduceIte, Nat.add_zero, x2]
        refine ⟨by omega, fun ht => ⟨?_, x3 ht⟩, fun hc => ?_, fun hc => ⟨?_, hc⟩⟩
        · have : (s1.dyn u.key).ran = false := by rw [t.self.1]; exact hfirst ht
          rw [(ho.1 this).1]
        · rw [ite_eq_left hc]
          cases hr : (s1.dyn u.key).ran with
          | false => rw [(ho.1 hr).1, (ho.1 hr).2.1]
          | true =>
            obtain ⟨c, c1, _, _, c4, _⟩ := ho.2 hr
            rw [t.made, hu.1] at c1
            have := c4 (by rw [← Option.some.inj c1]; exact hc)
            rw [t.self.2.2] at this
            simp at this; omega
        · cases hr : (s1.dyn u.key).ran with
          | false => exact (ho.1 hr).2.1
          | true =>
            obtain ⟨c, c1, _, _, _, c5⟩ := ho.2 hr
            rw [t.made, hu.1] at c1
            exact (c5 (by rw [← Option.some.inj c1]; exact hc)).1
      · simp only [St.put, ite_eq_right hk]
        exact keyOk_ext (hi.dyn k) (by rw [runs_run, ite_eq_right (Ne.symm hk)]) (cleans_run _ _ _)
    · simp only [St.put, List.mem_append, List.mem_singleton] at hk
      rcases hk with hk | hk
      · exact hi.removed k c hk
      · cases hk
    · simp only [St.put, hist_append]
      obtain ⟨f1, f2, f3⟩ := hi.first n m ps ss h1 h2
      exact ⟨f1, f2, fun i v hv => by rw [List.head?_append, f3 i v hv]; rfl⟩
    · simp only [St.put, hist_append, hi.fresh n i hn]; rfl
    · by_cases hk : k = u.key
      · subst hk
        obtain ⟨m, hm, hme⟩ := hu.2
        exact ⟨m, by rw [← t.made] at hm; exact hm, by rw [hme]; exact x4 d (by simpa [St.put] using hd)⟩
      · exact hi.deps k d (by simpa [St.put, hk] using hd)
  have hs := hdyn { ran := true, deps := (if u.decl.kind.tracked then (reads u.env u.decl.body).map (fun a => (a, s1.ver a)) else []), td := u.decl.ret.callable }
    rfl rfl (by intro ht; simp only [ht, Bool.false_eq_true, ite_false]) (by
      intro d hd
      dsimp only at hd
      split at hd
      · simp only [List.mem_map] at hd
        obtain ⟨a, ha, rfl⟩ := hd
        exact reads_mem ha
      · simp at hd)
  have he : InstEnv s1.made u.env := by
    obtain ⟨m, hm, hme⟩ := hu.2
    rw [t.made, ← hme]; exact h.owner _ m hm
  refine ⟨runOps_inv hs he u.decl.body, ?_⟩
  obtain ⟨_, _, h3⟩ := runOps_spec (e := u.env) (E := InstEnv s1.made) he u.decl.body hs.vars hs.log
  obtain ⟨es, g1, g2, _⟩ := ops_counts h3
  obtain ⟨es', e1, e2⟩ := t.log
  refine ⟨by rw [h3.made]; exact t.made, by rw [h3.doc]; exact t.doc, fun k hk => ?_, ?_,
    es' ++ [.run u.key (s1.whole u.key.n)] ++ es, ?_, fun k c hk => ⟨?_, ?_⟩, fun hr c hc => ?_⟩
  · rw [h3.dyn]; simp only [St.put, ite_eq_right hk]; exact t.other k hk
  · rw [h3.dyn]; simp [St.put]
  · rw [g1]; simp [St.put, e1]
  · simp only [List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨fun hx => ?_, fun hx => ?_⟩, fun hx => ?_⟩
    · cases e2 _ hx
    · injection hx with hx1; exact hk hx1
    · have := (g2 _ hx).1; simp [Ev.isRun] at this
  · simp only [List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨fun hx => ?_, fun hx => ?_⟩, fun hx => ?_⟩
    · have := e2 _ hx; injection this with hx1; exact hk hx1
    · cases hx
    · have := (g2 _ hx).2; simp [Ev.isClean] at this
  · have ho := (h.dyn u.key).1 hr
    have h1 := (hi.dyn u.key).1 (by rw [t.self.1]; exact hr)
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | hc) | hc
    · have := h1.2.1
      rw [e1, cleans_append] at this
      have := cleans_pos hc
      omega
    · cases hc
    · have := (g2 _ hc).2; simp [Ev.isClean] at this

end SvelteRender.Pkg15Components08
