/-
  Annex D.6 (SvelteRender), package 15-components-08: the requirements.

  A page is any page that a sequence of events reaches (`Reach`): `mount` calls of any programs, handlers of any
  instances, flushes, `unmount` calls and the end of outros, in any order. A user effect is named by its node
  and the number of its statement or directive (`Key`); `want` gives what that statement registers, and
  `isOnMount`, `isOnDestroy` say that it is an `onMount` or `onDestroy` call.
-/
import SvelteRender.Pkg15Components08World

namespace SvelteRender.Pkg15Components08

open SvelteRender.Comp (Path)

/-- Statement `k.r` of the script of the instance `k.n` is `onMount(() => { body; return ret })`.
    See sec-onmount. -/
def IsOnMount (w : World) (k : Key) (body : List Op) (ret : Ret) : Prop :=
  ∃ m ps ss, w.s.made[k.n]? = some m ∧ m.what = .inst ps ss ∧ ss[k.r]? = some (.onMount body ret)

/-- Statement `k.r` of the script of the instance `k.n` is an `onDestroy` call. See sec-ondestroy. -/
def IsOnDestroy (w : World) (k : Key) : Prop :=
  ∃ m ps ss, w.s.made[k.n]? = some m ∧ m.what = .inst ps ss ∧ ss[k.r]? = some .onDestroy

theorem IsOnMount.want {w : World} {k : Key} {b : List Op} {t : Ret} (h : IsOnMount w k b t) :
    want w.s.made k = some ⟨.onMount, b, t⟩ := by
  obtain ⟨m, ps, ss, h1, h2, h3⟩ := h
  simp [Pkg15Components08.want, h1, Made.wants, h2, h3, Stmt.decl]

theorem IsOnDestroy.want {w : World} {k : Key} (h : IsOnDestroy w k) :
    want w.s.made k = some ⟨.onDestroy, [], .func⟩ := by
  obtain ⟨m, ps, ss, h1, h2, h3⟩ := h
  simp [Pkg15Components08.want, h1, Made.wants, h2, h3, Stmt.decl]

/-! ## The counts of one user effect -/

section
variable {limit : Nat} {w : World}

/-- A user effect whose reads are not tracked runs at most once (lifecycle.onmount.untracked). -/
theorem runs_le_one (h : Reach limit w) {k : Key} {d : Decl} (hd : want w.s.made k = some d)
    (ht : d.kind.tracked = false) : runs w.s.log k ≤ 1 := by
  have hk := (reach_ok h).ti.inv.dyn k
  cases hr : (w.s.dyn k).ran with
  | false => rw [(hk.1 hr).1]; omega
  | true =>
    obtain ⟨c, c1, _, c3, _⟩ := hk.2 hr
    rw [hd] at c1
    rw [(c3 (by rw [← Option.some.inj c1]; exact ht)).1]
    exact Nat.le_refl 1

/-- While the node of such an effect is in the document no teardown of it has run; when the node is not in the
    document any more, a teardown has run once for a run whose callback returned a function, and none
    otherwise (lifecycle.onmount.cleanup, lifecycle.ondestroy). -/
theorem cleans_eq (h : Reach limit w) {k : Key} {d : Decl} (hd : want w.s.made k = some d)
    (ht : d.kind.tracked = false) :
    cleans w.s.log k = if k.n ∈ w.s.doc then 0 else if d.ret.callable then runs w.s.log k else 0 := by
  have ok := reach_ok h
  have hk := ok.ti.inv.dyn k
  split
  · rename_i hn
    exact ok.ti.alive k.n (mem_ids.mpr ⟨_, (ok.ti.doc _).mp hn⟩) k.r d hd ht
  · rename_i hn
    cases hr : (w.s.dyn k).ran with
    | false => rw [(hk.1 hr).1, (hk.1 hr).2.1]; simp
    | true =>
      obtain ⟨c, c1, _, _, c4, c5⟩ := hk.2 hr
      rw [hd] at c1
      cases Option.some.inj c1
      cases hc : d.ret.callable with
      | false => simp [(c5 hc).1]
      | true =>
        have hg : (w.s.dyn k).td = false := by
          refine ok.ti.gone k.n (fun hi => ?_) k.r
          obtain ⟨b, hb⟩ := mem_ids.mp hi
          cases b with
          | true => exact hn ((ok.ti.doc _).mpr hb)
          | false => exact ok.ti.shown k.n k.r hr hb
        have := c4 hc
        rw [hg] at this
        simpa using this

theorem want_later {w' : World} (h : Reach limit w) (hl : Later limit w w') {k : Key} {d : Decl}
    (hd : want w.s.made k = some d) : want w'.s.made k = some d := by
  obtain ⟨ms, hms⟩ := (later_spec (reach_ok h) hl).2.made
  rw [hms, want_append (want_lt hd)]; exact hd

theorem reach_later {w' : World} (h : Reach limit w) (hl : Later limit w w') : Reach limit w' := by
  induction hl with
  | refl => exact h
  | step ev _ hs ih => exact Later.step ev ih hs

theorem runs_mono {w' : World} (h : Reach limit w) (hl : Later limit w w') (k : Key) : runs w.s.log k ≤ runs w'.s.log k := by
  obtain ⟨es, he, _⟩ := (later_spec (reach_ok h) hl).2.log
  rw [he, runs_append]; omega

/-- After a flush, every callback that a statement or a directive registers has run, if its node is in the
    document and is not being removed by an outro. This holds for the instances that `mount` calls created and for
    those that the flush itself has created. -/
theorem flush_runs {w' : World} (h : Reach limit w) (hf : stepW limit w .flush = some w') {k : Key} {d : Decl}
    (hd : want w'.s.made k = some d) (hn : k.n ∈ w'.s.doc) (hl : k.n ∉ w'.leaving) : 1 ≤ runs w'.s.log k := by
  obtain ⟨ok, _, hs, hr⟩ := flush_spec limit (reach_ok h) hf
  rcases activeSL_all none w'.roots ok.wf hs k.n ((ok.ti.doc _).mp hn) with hc | hc
  · exact absurd hc hl
  · obtain ⟨u, u1, u2⟩ := hc k.r d hd
    have := hr u u1
    rw [u2] at this
    exact ((ok.ti.inv.dyn k).2 this).choose_spec.2.1

/-- An event other than a flush calls no callback (component.mount.effects-deferred). -/
theorem only_flush_runs {w' : World} (h : Reach limit w) {ev : Event} (hs : stepW limit w ev = some w') (hv : ev ≠ .flush) :
    ∃ es, w'.s.log = w.s.log ++ es ∧ ∀ k c, Ev.run k c ∉ es := by
  have ok := reach_ok h
  have fin : ∀ {w' : World}, (∃ es, w'.s.log = w.s.log ++ es ∧ ∀ x ∈ es, x.isRun = false) →
      ∃ es, w'.s.log = w.s.log ++ es ∧ ∀ k c, Ev.run k c ∉ es := by
    rintro w' ⟨es, a, b⟩
    exact ⟨es, a, fun k c hc => by have := b _ hc; simp [Ev.isRun] at this⟩
  cases ev with
  | mount ps ss b =>
    injection hs with hs; subst hs
    obtain ⟨es, a, b⟩ := (mount_spec ok ps ss b).2.2.1
    exact fin ⟨es, a, fun x hx => (b x hx).1⟩
  | unmount k o => injection hs with hs; subst hs; exact fin (unmount_spec ok k o).2.2
  | act n ops => injection hs with hs; subst hs; exact fin (act_spec ok n ops).2.2
  | flush => exact absurd rfl hv
  | finish => injection hs with hs; subst hs; exact fin (World.pass_spec ok .finish).2.2.2.2

/-- A node that has left the document does not come back, and nothing of it is called any more. -/
theorem gone_forever {w1 w2 : World} (h : Reach limit w) {k : Key} (hn : k.n ∈ w.s.doc) (h1 : Later limit w w1)
    (hg : k.n ∉ w1.s.doc) (h2 : Later limit w1 w2) :
    k.n ∉ w2.s.doc ∧ runs w2.s.log k = runs w1.s.log k ∧ cleans w2.s.log k = cleans w1.s.log k := by
  have ok := reach_ok h
  obtain ⟨ok1, m1⟩ := later_spec ok h1
  obtain ⟨ok2, m2⟩ := later_spec ok1 h2
  have hmem := (ok.ti.doc _).mp hn
  have hlt := ok.ti.lt k.n (mem_ids.mpr ⟨_, hmem⟩)
  have hout : k.n ∉ ids w1.items := by
    intro hc
    obtain ⟨b, hb⟩ := mem_ids.mp hc
    cases b with
    | true => exact hg ((ok1.ti.doc _).mpr hb)
    | false =>
      rcases m1.new _ hb with h3 | h3 | ⟨h3, _⟩
      · simp only at h3; omega
      · have : ∀ (I : List (Nat × Bool)), (ids I).Nodup → (k.n, true) ∈ I → (k.n, false) ∈ I → False := by
          intro I
          induction I with
          | nil => simp
          | cons x xs ih =>
            intro h1 h2 h3
            simp only [ids, List.map_cons, List.nodup_cons] at h1
            rcases List.mem_cons.mp h2 with h2 | h2 <;> rcases List.mem_cons.mp h3 with h3 | h3
            · rw [← h2] at h3; cases h3
            · exact h1.1 (by rw [← h2]; exact mem_ids.mpr ⟨_, h3⟩)
            · exact h1.1 (by rw [← h3]; exact mem_ids.mpr ⟨_, h2⟩)
            · exact ih h1.2 h2 h3
        exact this _ ok.ti.nd hmem h3
      · cases h3
  have hlt1 : k.n < w1.s.made.length := Nat.lt_of_lt_of_le hlt m1.le
  obtain ⟨es, l1, l2⟩ := m2.log
  refine ⟨fun hc => m2.gone hlt1 hout (mem_ids.mpr ⟨_, (ok2.ti.doc _).mp hc⟩), ?_, ?_⟩
  · rw [l1, runs_append, runs_zero fun c => (l2 k hlt1 hout c).1]; rfl
  · rw [l1, cleans_append, cleans_zero fun c => (l2 k hlt1 hout c).2]; rfl

/-! ## lifecycle.onmount.timing -/

/-- **lifecycle.onmount.timing**: after a flush, the `onMount` callback of every instance that is in the document,
    and is not only there until an outro ends, has run exactly once. So the first flush after the
    creation of an instance runs it, and a flush also runs those of the instances that it creates. -/
theorem onMount_runs {w' : World} (h : Reach limit w) (hf : stepW limit w .flush = some w') {k : Key} {b : List Op} {t : Ret}
    (hk : IsOnMount w' k b t) (hn : k.n ∈ w'.s.doc) (hl : k.n ∉ w'.leaving) : runs w'.s.log k = 1 :=
  Nat.le_antisymm (runs_le_one (Later.step .flush h hf) hk.want rfl) (flush_runs h hf hk.want hn hl)

/-- **lifecycle.onmount.timing**: whenever a callback runs, the initialization of its instance has ended before,
    and the nodes of the instance are in the document (`St.whole`, which `runUser` puts in the log): its marker and
    every element that its template has in no block. -/
theorem callback_in_document (h : Reach limit w) {l1 l2 : List Ev} {k : Key} {c : Bool}
    (hl : w.s.log = l1 ++ .run k c :: l2) : c = true ∧ Ev.ready k.n ∈ l1 :=
  (reach_ok h).ti.inv.log l1 _ l2 hl

/-- **lifecycle.onmount.timing**, in every page: when the marker of an instance is in the document, every element
    that its template has in no block is too. -/
theorem nodes_together (h : Reach limit w) {n i : Nat} (hn : n ∈ w.s.doc) (hd : direct w.s.made n i = true) : i ∈ w.s.doc := by
  have ok := reach_ok h
  exact (ok.ti.doc i).mpr (fitSL_direct true w.roots ok.fit n true ((ok.ti.doc n).mp hn) i hd)

/-! ## component.mount.effects-deferred -/

/-- **component.mount.effects-deferred**: `mount` creates the DOM synchronously. When it returns, the created
    nodes are those that the template shows (`ShowsE`): an instance with its script for every component
    element, and every element with its directives; all of them are in the document. And no callback of a
    `$effect`, `onMount`, action or attachment, of these or of other instances, and no teardown, has run. -/
theorem mount_defers (h : Reach limit w) (ps : List Nat) (ss : List Stmt) (b : List Tmpl) :
    (∃ l, ShowsE [w.count] (.comp ps ss b) l ∧
      ((mount w ps ss b).s.made.drop w.s.made.length).map (fun m => (m.path, m.what)) = l) ∧
    (∀ n, w.s.made.length ≤ n → n < (mount w ps ss b).s.made.length → n ∈ (mount w ps ss b).s.doc) ∧
    (∀ k, runs (mount w ps ss b).s.log k = runs w.s.log k ∧ cleans (mount w ps ss b).s.log k = cleans w.s.log k) ∧
    ∀ k, w.s.made.length ≤ k.n → runs (mount w ps ss b).s.log k = 0 := by
  have ok := reach_ok h
  obtain ⟨_, _, ⟨es, l1, l2⟩, h4, h5⟩ := mount_spec ok ps ss b
  have hz : ∀ k, runs (mount w ps ss b).s.log k = runs w.s.log k ∧ cleans (mount w ps ss b).s.log k = cleans w.s.log k := by
    intro k
    have z1 : runs es k = 0 := runs_zero fun c hc => by have := (l2 _ hc).1; simp [Ev.isRun] at this
    have z2 : cleans es k = 0 := cleans_zero fun c hc => by have := (l2 _ hc).2; simp [Ev.isClean] at this
    rw [l1, runs_append, cleans_append, z1, z2]
    exact ⟨rfl, rfl⟩
  refine ⟨h4, h5, hz, fun k hk => ?_⟩
  rw [(hz k).1]
  cases hr : (w.s.dyn k).ran with
  | false => exact ((ok.ti.inv.dyn k).1 hr).1
  | true => have := ok.ti.inv.ran_lt hr; omega

/-- **component.mount.effects-deferred**: the next flush runs them: after `mount` and a flush, every `$effect`,
    `onMount` callback, action and attachment of the created nodes that are still in the document has run, those
    whose reads are not tracked exactly once. -/
theorem mount_flush_runs (h : Reach limit w) (ps : List Nat) (ss : List Stmt) (b : List Tmpl) {w' : World}
    (hf : stepW limit (mount w ps ss b) .flush = some w') {k : Key} {d : Decl} (hd : want w'.s.made k = some d)
    (hn : k.n ∈ w'.s.doc) (hl : k.n ∉ w'.leaving) :
    1 ≤ runs w'.s.log k ∧ (d.kind.tracked = false → runs w'.s.log k = 1) := by
  have h1 : Reach limit (mount w ps ss b) := Later.step (.mount ps ss b) h rfl
  have h2 := flush_runs h1 hf hd hn hl
  exact ⟨h2, fun ht => Nat.le_antisymm (runs_le_one (Later.step .flush h1 hf) hd ht) h2⟩

/-! ## lifecycle.onmount.untracked -/

/-- **lifecycle.onmount.untracked**: whatever the callback reads and writes, and whatever happens to the page, an
    `onMount` callback runs at most once. -/
theorem onMount_once (h : Reach limit w) {k : Key} {b : List Op} {t : Ret} (hk : IsOnMount w k b t) :
    runs w.s.log k ≤ 1 := runs_le_one h hk.want rfl

/-- **lifecycle.onmount.untracked**, exactly once: once a flush has run it, it never runs again: later changes of
    the state that it has read do not run it. -/
theorem onMount_stays {w1 w2 : World} (h : Reach limit w) (hf : stepW limit w .flush = some w1) {k : Key} {b : List Op} {t : Ret}
    (hk : IsOnMount w1 k b t) (hn : k.n ∈ w1.s.doc) (hl : k.n ∉ w1.leaving) (h2 : Later limit w1 w2) :
    runs w2.s.log k = 1 := by
  have r1 : Reach limit w1 := Later.step .flush h hf
  have := runs_mono r1 h2 k
  rw [onMount_runs h hf hk hn hl] at this
  exact Nat.le_antisymm (runs_le_one (reach_later r1 h2) (want_later r1 h2 hk.want) rfl) this

/-- **lifecycle.onmount.untracked**, **lifecycle.ondestroy**, not at all: if the instance is removed before a flush
    has run the callback, then neither the callback nor its cleanup is ever called, and the same holds for an
    `onDestroy` callback, whose effect has not run either. -/
theorem never_called {w1 w2 : World} (h : Reach limit w) {k : Key} (hn : k.n ∈ w.s.doc) (h1 : Later limit w w1)
    (hg : k.n ∉ w1.s.doc) (hr : runs w1.s.log k = 0) (h2 : Later limit w1 w2) :
    runs w2.s.log k = 0 ∧ cleans w2.s.log k = 0 := by
  obtain ⟨_, a, b⟩ := gone_forever h hn h1 hg h2
  rw [a, b]
  refine ⟨hr, ?_⟩
  have hk := (reach_ok (reach_later h h1)).ti.inv.dyn k
  cases hd : (w1.s.dyn k).ran with
  | false => exact (hk.1 hd).2.1
  | true => obtain ⟨_, _, hp, _⟩ := hk.2 hd; omega

/-- **lifecycle.ondestroy**, the general form of "not at all": in every page, a callback whose effect has not run has
    no teardown that was called, whether its instance has been destroyed or not, and whether its nodes have ever
    been in the document or not. -/
theorem not_run_not_cleaned (h : Reach limit w) {k : Key} (hr : runs w.s.log k = 0) : cleans w.s.log k = 0 := by
  have hk := (reach_ok h).ti.inv.dyn k
  cases hd : (w.s.dyn k).ran with
  | false => exact (hk.1 hd).2.1
  | true => obtain ⟨_, _, hp, _⟩ := hk.2 hd; omega

/-- `Unflushed w w'`: events that are not flushes lead from `w` to `w'`. See sec-component-mount. -/
inductive Unflushed (limit : Nat) (w : World) : World → Prop where
  | refl : Unflushed limit w w
  | step {w1 w2 : World} (ev : Event) : Unflushed limit w w1 → ev ≠ .flush → stepW limit w1 ev = some w2 →
      Unflushed limit w w2

theorem Unflushed.later {w' : World} (h : Unflushed limit w w') : Later limit w w' := by
  induction h with
  | refl => exact .refl
  | step ev _ _ hs ih => exact .step ev ih hs

theorem unflushed_runs {w' : World} (h : Reach limit w) (hu : Unflushed limit w w') (k : Key) :
    runs w'.s.log k = runs w.s.log k := by
  induction hu with
  | refl => rfl
  | step ev hp hv hs ih =>
    obtain ⟨es, a, b⟩ := only_flush_runs (reach_later h hp.later) hs hv
    rw [a, runs_append, runs_zero (b k), ih, Nat.add_zero]

/-- **lifecycle.ondestroy**, **lifecycle.onmount.untracked**: if a tree is mounted and an instance of it is
    destroyed, by whatever events, before the next flush, then no callback of this instance is ever called. -/
theorem destroyed_before_flush (h : Reach limit w) (ps : List Nat) (ss : List Stmt) (b : List Tmpl) {w1 w2 : World} {k : Key}
    (hk : w.s.made.length ≤ k.n) (hk' : k.n < (mount w ps ss b).s.made.length) (h1 : Unflushed limit (mount w ps ss b) w1)
    (hg : k.n ∉ w1.s.doc) (h2 : Later limit w1 w2) : runs w2.s.log k = 0 ∧ cleans w2.s.log k = 0 := by
  obtain ⟨_, a, _, c⟩ := mount_defers h ps ss b
  have hr : Reach limit (mount w ps ss b) := Later.step (.mount ps ss b) h rfl
  exact never_called hr (a k.n hk hk') h1.later hg (by rw [unflushed_runs hr h1]; exact c k hk) h2

/-! ## lifecycle.onmount.cleanup and lifecycle.ondestroy -/

/-- **lifecycle.onmount.cleanup**: when a flush has run the `onMount` callback of an instance, then at any later
    time: while the instance is in the document nothing has been called; when it has been destroyed, a
    returned function has been called exactly once, and any other value (undefined, a number, a promise)
    never. -/
theorem onMount_cleanup {w1 w2 : World} (h : Reach limit w) (hf : stepW limit w .flush = some w1) {k : Key} {b : List Op} {t : Ret}
    (hk : IsOnMount w1 k b t) (hn : k.n ∈ w1.s.doc) (hl : k.n ∉ w1.leaving) (h2 : Later limit w1 w2) :
    cleans w2.s.log k = if k.n ∈ w2.s.doc then 0 else if t = .func then 1 else 0 := by
  have r1 : Reach limit w1 := Later.step .flush h hf
  rw [cleans_eq (reach_later r1 h2) (want_later r1 h2 hk.want) rfl, onMount_stays h hf hk hn hl h2]
  cases t <;> simp [Ret.callable]

/-- **lifecycle.ondestroy**: when a flush has run the effects of an instance, then at any later time its
    `onDestroy` callback has not been called while the instance is in the document, and has been called exactly
    once when it has been destroyed, by `unmount`, by a block, or by the end of an outro. -/
theorem onDestroy_once {w1 w2 : World} (h : Reach limit w) (hf : stepW limit w .flush = some w1) {k : Key}
    (hk : IsOnDestroy w1 k) (hn : k.n ∈ w1.s.doc) (hl : k.n ∉ w1.leaving) (h2 : Later limit w1 w2) :
    cleans w2.s.log k = if k.n ∈ w2.s.doc then 0 else 1 := by
  have r1 : Reach limit w1 := Later.step .flush h hf
  have hw := want_later r1 h2 hk.want
  have hr : runs w2.s.log k = 1 := by
    have := runs_mono r1 h2 k
    have := flush_runs h hf hk.want hn hl
    have := runs_le_one (reach_later r1 h2) hw rfl
    omega
  rw [cleans_eq (reach_later r1 h2) hw rfl, hr]
  simp [Ret.callable]

/-! ## lifecycle.ondestroy.after-removal -/

/-- **lifecycle.ondestroy.after-removal**: whenever an `onMount` cleanup or an `onDestroy` callback runs, in any
    page, no node of its instance is in the document (`St.partly`, which `teardown` puts in the log): neither its
    marker nor any element of its template, in a block or not. (While an outro plays the nodes are in the
    document, and by `cleans_eq` nothing has been called.) -/
theorem called_after_removal (h : Reach limit w) {k : Key} {c : Bool} (hc : Ev.clean k c ∈ w.s.log)
    (hk : IsOnDestroy w k ∨ ∃ b t, IsOnMount w k b t) : c = false := by
  rcases hk with hk | ⟨b, t, hk⟩
  · exact (reach_ok h).ti.inv.removed k c hc _ hk.want rfl
  · exact (reach_ok h).ti.inv.removed k c hc _ hk.want rfl

/-- **lifecycle.ondestroy.after-removal**: DestroyEffect removes all nodes of the destroyed branch, those of the
    descendants included, before its first teardown: this is the document that each of its teardowns finds. -/
theorem destroy_order (x : Sub) (s : St) : ∃ s0 : St, destroy x s = (usersS x).foldl teardown s0 ∧ s0.log = s.log ∧
    (∀ n ∈ ids (nodesS true x), n ∉ s0.doc) ∧
    ∀ us : List User, (us.foldl teardown s0).doc = s0.doc := by
  refine ⟨_, rfl, rfl, fun n hn hc => ?_, fun us => ?_⟩
  · simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
    exact hc.2 hn
  · generalize ({ s with doc := _ } : St) = s0
    induction us generalizing s0 with
    | nil => rfl
    | cons u us ih => rw [List.foldl_cons, ih, (teardown_torn s0 u).doc]

/-! ## component.instance.independent -/

/-- **component.instance.independent**, own state and props: the variable `i` of an instance has a source; the
    values that it has had are first the initial value that the script gives with the props of this instance, and
    then those that the code of this instance has assigned; the last of them is the value. Nothing that other
    instances do, of the same component or not, is in this list. -/
theorem own_state (h : Reach limit w) {n : Nat} {m : Made} {ps : List Nat} {ss : List Stmt} (hm : w.s.made[n]? = some m)
    (hw : m.what = .inst ps ss) {i v : Nat} (hv : (inits ps ss)[i]? = some v) :
    ∃ a, m.env.vars[i]? = some a ∧ (hist w.s.log n i).head? = some v ∧ (hist w.s.log n i).getLast? = some (w.s.val a) := by
  have hi := (reach_ok h).ti.inv
  obtain ⟨f1, f2, f3⟩ := hi.first n m ps ss hm hw
  have hlt : i < m.env.vars.length := by rw [f2]; exact getElem?_lt hv
  refine ⟨m.env.vars[i], List.getElem?_eq_getElem hlt, f3 i v hv, ?_⟩
  have := (hi.vars.val m.env (hi.owner n m hm) i _ (List.getElem?_eq_getElem hlt)).2
  rw [f1] at this; exact this

/-- **component.instance.independent**, reads: every value that the code of an instance reads from its variable is
    the last one that the code of the same instance has given to it before. -/
theorem own_reads (h : Reach limit w) {l1 l2 : List Ev} {n i v : Nat} (hl : w.s.log = l1 ++ .val n i v :: l2) :
    (hist l1 n i).getLast? = some v :=
  (reach_ok h).ti.inv.log l1 _ l2 hl

/-- **component.instance.independent**, own sources: two instances have no source in common. -/
theorem own_sources (h : Reach limit w) {n n' : Nat} {m m' : Made} (hm : w.s.made[n]? = some m) (hm' : w.s.made[n']? = some m')
    (hi : m.isInst = true) (hi' : m'.isInst = true) (hne : n ≠ n') : ∀ a ∈ m.env.vars, a ∉ m'.env.vars := by
  intro a ha ha'
  have inv := (reach_ok h).ti.inv
  obtain ⟨i, hi1⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨j, hj1⟩ := List.mem_iff_getElem?.mp ha'
  have he := (inv.vars.inj m.env m'.env (inv.owner n m hm) (inv.owner n' m' hm') i j a hi1 hj1).1
  have inst : ∀ (n : Nat) (m : Made), w.s.made[n]? = some m → m.isInst = true → m.env.inst = n := by
    intro n m h1 h2
    cases hw : m.what with
    | inst ps ss => exact (inv.first n m ps ss h1 hw).1
    | el ds => simp [Made.isInst, hw] at h2
  exact hne (by rw [← inst n m hm hi, ← inst n' m' hm' hi', he])

/-- **component.instance.independent**, writes: code of an instance, in an event handler or a callback, changes no
    variable of another instance. -/
theorem writes_own (h : Reach limit w) {n n' : Nat} {m m' : Made} (hm : w.s.made[n]? = some m) (hm' : w.s.made[n']? = some m')
    (hi : m.isInst = true) (hi' : m'.isInst = true) (hne : n ≠ n') (ops : List Op) :
    ∀ a ∈ m'.env.vars, (runOps m.env ops w.s).val a = w.s.val a := by
  intro a ha
  have inv := (reach_ok h).ti.inv
  obtain ⟨_, _, o⟩ := runOps_spec (e := m.env) (E := InstEnv w.s.made) (inv.owner n m hm) ops inv.vars inv.log
  exact (o.other a fun hc => own_sources h hm hm' hi hi' hne a hc ha).1

/-- **component.instance.independent**, reruns: code of an instance does not make an effect of another instance dirty,
    nor clean: an effect depends only on variables of its own instance. -/
theorem reruns_own (h : Reach limit w) {n : Nat} {ops : List Op} {u : User} (hu : u ∈ usersSL w.roots) (hne : u.env.inst ≠ n) :
    dirty (act w n ops).s u = dirty w.s u := by
  have ok := reach_ok h
  have inv := ok.ti.inv
  unfold act
  split
  · rename_i m hm
    split
    · rename_i hi
      have he := inv.owner n m hm
      obtain ⟨_, _, o⟩ := runOps_spec (e := m.env) (E := InstEnv w.s.made) he ops inv.vars inv.log
      obtain ⟨_, m', hm', hme⟩ := (usersSL_ok w.roots ok.wf u hu).2
      have hinst : m.env.inst = n := by
        cases hw : m.what with
        | inst ps ss => exact (inv.first n m ps ss hm hw).1
        | el ds => simp [Made.isInst, hw] at hi
      have hver : ∀ d ∈ (w.s.dyn u.key).deps, (runOps m.env ops w.s).ver d.1 = w.s.ver d.1 := by
        intro d hd
        obtain ⟨x, hx, hv⟩ := inv.deps u.key d hd
        rw [hm'] at hx; cases hx
        refine (o.other d.1 fun hc => hne ?_).2
        obtain ⟨i, hi1⟩ := List.mem_iff_getElem?.mp hv
        obtain ⟨j, hj1⟩ := List.mem_iff_getElem?.mp hc
        rw [← hme, (inv.vars.inj m'.env m.env (inv.owner _ m' hm') he i j _ hi1 hj1).1, hinst]
      simp only [dirty, o.dyn]
      congr 1
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      constructor
      · rintro ⟨d, h1, h2⟩; exact ⟨d, h1, by rw [← hver d h1]; exact h2⟩
      · rintro ⟨d, h1, h2⟩; exact ⟨d, h1, by rw [hver d h1]; exact h2⟩
    · rfl
  · rfl

/-- **component.instance.independent**, own effects: while an instance is in the document, each of its statements
    that registers a callback has a user effect in the mounted trees whose key is that of the instance and of the
    statement, and whose scope is that of the instance. -/
theorem own_effects (h : Reach limit w) {k : Key} {d : Decl} {m : Made} (hm : w.s.made[k.n]? = some m)
    (hd : m.wants k.r = some d) (hn : k.n ∈ w.s.doc) : ∃ u ∈ usersSL w.roots, u.key = k ∧ u.decl = d ∧ u.env = m.env := by
  have ok := reach_ok h
  have hw : want w.s.made k = some d := by simp [want, hm, hd]
  obtain ⟨u, u1, u2⟩ := usersSL_all w.roots ok.wf k.n (mem_ids.mpr ⟨_, (ok.ti.doc _).mp hn⟩) k.r d hw
  have u3 := (usersSL_ok w.roots ok.wf u u1).2
  obtain ⟨u4, m', u5, u6⟩ := u3
  rw [u2] at u4 u5
  have u4 : want w.s.made k = some u.decl := u4
  have u5 : w.s.made[k.n]? = some m' := u5
  rw [hw] at u4
  rw [hm] at u5
  exact ⟨u, u1, u2, (Option.some.inj u4).symm, by rw [← u6, Option.some.inj u5]⟩

end

end SvelteRender.Pkg15Components08
