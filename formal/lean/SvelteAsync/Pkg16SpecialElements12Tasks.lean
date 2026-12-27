/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-12: the events of every boundary task of a run are one of the words
  of `Fin` (`reach_story`).
-/
import SvelteAsync.Pkg16SpecialElements12Page

namespace SvelteAsync.Pkg16SpecialElements12

variable {σ V X : Type}

/-- The events of task `m`, in order. -/
def word (m : Nat) (l : List (Ev V X)) : List (Ev V X) := l.filter fun e => e.num == some m

theorem word_append (m : Nat) (l1 l2 : List (Ev V X)) : word m (l1 ++ l2) = word m l1 ++ word m l2 := List.filter_append ..

theorem word_nil_of {m : Nat} {l : List (Ev V X)} (h : ∀ e ∈ l, e.num ≠ some m) : word m l = [] :=
  List.filter_eq_nil_iff.2 fun e he => by simpa using h e he

theorem num_quiet {e : Ev V X} (h : e.quiet = true) {m : Nat} (hn : e.num = some m) : ∃ t, e = .took t ∧ t.n = m := by
  cases e <;> simp_all [Ev.quiet, Ev.num]

theorem task_mem {l : List (Ev V X)} {t : Task X} : t ∈ l.filterMap Ev.task ↔ .took t ∈ l := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    cases e <;> simp only [Ev.task, Option.some.injEq, reduceCtorEq] at h
    exact h ▸ he
  · exact fun h => ⟨_, h, rfl⟩

theorem word_own {l w : List (Ev V X)} (hw : l.filter (fun e => !e.quiet) = w) {m : Nat} (h : ∀ t, .took t ∈ l → t.n ≠ m) : word m l = word m w := by
  subst hw
  simp only [word, List.filter_filter]
  refine List.filter_congr fun e he => ?_
  cases hq : e.quiet
  · simp
  · by_cases hn : e.num = some m
    · obtain ⟨t, rfl, ht⟩ := num_quiet hq hn
      exact absurd ht (h t he)
    · simp [hn]

theorem word_took {t : Task X} : ∀ {l : List (Ev V X)}, ((l.filterMap Ev.task).map (·.n)).Nodup → .took t ∈ l →
    (∀ e ∈ l, e.num = some t.n → ∃ t', e = .took t') → word t.n l = [.took t]
  | [], _, h, _ => by simp at h
  | e :: l, hn, ht, he => by
    have he' : ∀ e ∈ l, e.num = some t.n → ∃ t', e = .took t' := fun e h => he e (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.1 ht with rfl | ht2
    · have : word t.n l = [] := word_nil_of fun e h hm => by
        obtain ⟨t', rfl⟩ := he' e h hm
        simp only [List.filterMap_cons, Ev.task, List.map_cons, List.nodup_cons] at hn
        simp only [Ev.num, Option.some.injEq] at hm
        exact hn.1 (List.mem_map.2 ⟨t', task_mem.2 h, hm⟩)
      have h1 : word t.n (.took t :: l) = .took t :: word t.n l := List.filter_cons_of_pos (by simp [Ev.num])
      rw [h1, this]
    · have hn' : ((l.filterMap Ev.task).map (·.n)).Nodup := by
        cases e <;> simp only [List.filterMap_cons, Ev.task, List.map_cons, List.nodup_cons] at hn <;> first | exact hn.2 | exact hn
      have ih := word_took hn' ht2 he'
      have : ¬ e.num = some t.n := fun hm => by
        obtain ⟨t', rfl⟩ := he e (List.mem_cons_self ..) hm
        simp only [List.filterMap_cons, Ev.task, List.map_cons, List.nodup_cons] at hn
        simp only [Ev.num, Option.some.injEq] at hm
        exact hn.1 (List.mem_map.2 ⟨t, task_mem.2 ht2, hm.symm⟩)
      have h1 : word t.n (e :: l) = word t.n l := List.filter_cons_of_neg (by simpa using this)
      rw [h1, ih]

/-- The boundary tasks of a page: the events of a queued task are only that a boundary took the exception; if its thenable is
    pending, also the call of `transformError`; and the events of any other task are those of an ended one, or, for the task `cur` that
    runs now, the events of `cur`. -/
structure Story (cfg : Cfg σ X) (p : Page σ V X) (cur : Option (Task X × List (Ev V X))) : Prop where
  num : ∀ e ∈ p.st.log, ∀ m, e.num = some m → m < p.st.n
  queued : ∀ t ∈ p.st.queue, word t.n p.st.log = [.took t]
  waiting : ∀ t ∈ p.waiting, word t.n p.st.log = [.took t, .trans t.n t.x] ∧ ∃ env, (cfg.tf t.x env).2 = .wait
  nodup : ((p.st.queue ++ p.waiting).map (·.n)).Nodup
  now : ∀ t w, cur = some (t, w) → word t.n p.st.log = .took t :: w ∧ t.n ∉ (p.st.queue ++ p.waiting).map (·.n)
  done : ∀ t, .took t ∈ p.st.log → t ∈ p.st.queue ∨ t ∈ p.waiting ∨ (∃ w, cur = some (t, w)) ∨ ∃ w, Fin cfg t w ∧ word t.n p.st.log = .took t :: w
  resets : ∀ e ∈ p.st.log, ResetOf p.resets e
  src : ∀ e ∈ p.st.log, ∀ m, e.num = some m → ∃ t, .took t ∈ p.st.log ∧ t.n = m

theorem mem_of_word {m : Nat} {l w : List (Ev V X)} {e : Ev V X} (h : word m l = w) (he : e ∈ w) : e ∈ l := by
  subst h; exact (List.mem_filter.1 he).1

/-- An operation that adds events of the running task and quiet events. -/
theorem Story.adds {cfg : Cfg σ X} {p q : Page σ V X} {cur : Option (Task X × List (Ev V X))} (h : Story cfg p cur) {w : List (Ev V X)}
    (d : Doing p q w) (hw : ∀ e ∈ w, ∃ t w0, cur = some (t, w0) ∧ e.num = some t.n) : Story cfg q (cur.map fun c => (c.1, c.2 ++ w)) := by
  obtain ⟨⟨l, a⟩, d2, d3, d4⟩ := d
  have hle := a.le
  -- the numbers of the old tasks
  have old : ∀ t : Task X, t.n < p.st.n → word t.n q.st.log = word t.n p.st.log ++ word t.n w := fun t ht => by
    rw [a.log, word_append, word_own a.own]
    intro t' ht' e
    have := (a.num t' (task_mem.2 ht')).1
    omega
  have wn : ∀ e ∈ w, ∀ m, e.num = some m → m < p.st.n ∧ ∃ t w0, cur = some (t, w0) ∧ m = t.n := fun e he m hm => by
    obtain ⟨t, w0, hc, h1⟩ := hw e he
    rw [h1] at hm
    cases hm
    refine ⟨h.num (.took t) (mem_of_word (h.now t w0 hc).1 (by simp)) _ rfl, t, w0, hc, rfl⟩
  have none_of : ∀ t : Task X, (∀ w0, cur ≠ some (t, w0)) → (∀ t' w0, cur = some (t', w0) → t'.n ≠ t.n) → word t.n w = [] := fun t _ h2 =>
    word_nil_of fun e he hm => by
      obtain ⟨_, t', w0, hc, h3⟩ := wn e he _ hm
      exact h2 t' w0 hc h3.symm
  have pend : ∀ t ∈ p.st.queue ++ p.waiting, t.n < p.st.n ∧ word t.n w = [] := fun t ht => by
    have hc : ∀ t' w0, cur = some (t', w0) → t'.n ≠ t.n := fun t' w0 hc e => (h.now t' w0 hc).2 (e ▸ List.mem_map.2 ⟨t, ht, rfl⟩)
    refine ⟨?_, none_of t (fun w0 e => hc t w0 e rfl) hc⟩
    rcases List.mem_append.1 ht with ht | ht
    · exact h.num _ (mem_of_word (h.queued t ht) (List.mem_singleton_self _)) t.n rfl
    · exact h.num _ (mem_of_word (h.waiting t ht).1 (List.mem_cons_self ..)) t.n rfl
  have new : ∀ t ∈ l.filterMap Ev.task, word t.n q.st.log = [.took t] := fun t ht => by
    have h1 := (a.num t ht).1
    rw [a.log, word_append, word_nil_of (l := p.st.log) (fun e he hm => by have := h.num e he _ hm; omega), List.nil_append]
    refine word_took a.nodup (task_mem.1 ht) fun e he hm => ?_
    cases hq : e.quiet
    · have : e ∈ w := by rw [← a.own]; exact List.mem_filter.2 ⟨he, by simp [hq]⟩
      have := (wn e this _ hm).1
      omega
    · obtain ⟨t', rfl, _⟩ := num_quiet hq hm
      exact ⟨t', rfl⟩
  refine ⟨fun e he m hm => ?_, fun t ht => ?_, fun t ht => ?_, ?_, fun t w' hc => ?_, fun t ht => ?_, fun e he => ?_, fun e he m hm => ?_⟩
  · rw [a.log] at he
    rcases List.mem_append.1 he with he | he
    · have := h.num e he m hm; omega
    · cases hq : e.quiet
      · have : e ∈ w := by rw [← a.own]; exact List.mem_filter.2 ⟨he, by simp [hq]⟩
        have := (wn e this m hm).1
        omega
      · obtain ⟨t, rfl, rfl⟩ := num_quiet hq hm
        exact (a.num t (task_mem.2 he)).2
  · rw [a.queue] at ht
    rcases List.mem_append.1 ht with ht | ht
    · have := pend t (List.mem_append_left _ ht)
      rw [old t this.1, this.2, List.append_nil, h.queued t ht]
    · exact new t ht
  · rw [d2] at ht
    have := pend t (List.mem_append_right _ ht)
    rw [old t this.1, this.2, List.append_nil]
    exact h.waiting t ht
  · rw [a.queue, d2]
    have hn := h.nodup
    simp only [List.map_append, List.nodup_append, List.mem_append, List.mem_map] at hn ⊢
    refine ⟨⟨hn.1, a.nodup, ?_⟩, hn.2.1, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ e
      have := (pend t (List.mem_append_left _ ht)).1
      have := (a.num t' ht').1
      omega
    · rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) _ ⟨t', ht', rfl⟩
      · exact hn.2.2 _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
      · intro e
        have := (pend t' (List.mem_append_right _ ht')).1
        have := (a.num t ht).1
        omega
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hc
    obtain ⟨⟨t0, w0⟩, hc, rfl, rfl⟩ := hc
    have h1 := h.now t0 w0 hc
    have hl : t0.n < p.st.n := h.num _ (mem_of_word h1.1 (List.mem_cons_self ..)) t0.n rfl
    have hs : word t0.n w = w := List.filter_eq_self.2 fun e he => by
      obtain ⟨t', w', hc', h2⟩ := hw e he
      rw [hc] at hc'
      cases hc'
      simp [h2]
    refine ⟨by rw [old t0 hl, h1.1, hs]; rfl, ?_⟩
    rw [a.queue, d2]
    simp only [List.map_append, List.mem_append, List.mem_map, not_or] at h1 ⊢
    refine ⟨⟨h1.2.1, ?_⟩, h1.2.2⟩
    rintro ⟨t, ht, e⟩
    have := (a.num t ht).1
    omega
  · rw [a.log] at ht
    rcases List.mem_append.1 ht with ht | ht
    · have hl : t.n < p.st.n := h.num _ ht t.n rfl
      rcases h.done t ht with h1 | h1 | ⟨w0, h1⟩ | ⟨w0, h1, h2⟩
      · exact .inl (by rw [a.queue]; exact List.mem_append_left _ h1)
      · exact .inr (.inl (by rw [d2]; exact h1))
      · exact .inr (.inr (.inl ⟨w0 ++ w, by simp [h1]⟩))
      · by_cases hc : ∃ t' w', cur = some (t', w') ∧ t'.n = t.n
        · obtain ⟨t', w', hc, hn⟩ := hc
          have := (h.now t' w' hc).1
          rw [hn, h2] at this
          simp only [List.cons.injEq, Ev.took.injEq] at this
          exact .inr (.inr (.inl ⟨w' ++ w, by simp [hc, this.1]⟩))
        · refine .inr (.inr (.inr ⟨w0, h1, ?_⟩))
          rw [old t hl, h2, none_of t (fun w' e => hc ⟨t, w', e, rfl⟩) (fun t' w' e hn => hc ⟨t', w', e, hn⟩), List.append_nil]
    · exact .inl (by rw [a.queue]; exact List.mem_append_right _ (task_mem.2 ht))
  · rw [a.log] at he
    rcases List.mem_append.1 he with he | he
    · have := h.resets e he
      cases e <;> first | exact d3 _ this | trivial
    · cases hq : e.quiet
      · exact d4 e (by rw [← a.own]; exact List.mem_filter.2 ⟨he, by simp [hq]⟩)
      · cases e <;> first | trivial | simp [Ev.quiet] at hq
  · rw [a.log] at he ⊢
    rcases List.mem_append.1 he with he | he
    · obtain ⟨t, h1, h2⟩ := h.src e he m hm
      exact ⟨t, List.mem_append_left _ h1, h2⟩
    · cases hq : e.quiet
      · obtain ⟨_, t, w0, hc, h1⟩ := wn e (by rw [← a.own]; exact List.mem_filter.2 ⟨he, by simp [hq]⟩) m hm
        exact ⟨t, List.mem_append_left _ (mem_of_word (h.now t w0 hc).1 (List.mem_cons_self ..)), h1.symm⟩
      · obtain ⟨t, rfl, h1⟩ := num_quiet hq hm
        exact ⟨t, List.mem_append_right _ he, h1⟩

/-- An operation outside a boundary task. -/
theorem Story.quiet {cfg : Cfg σ X} {p q : Page σ V X} (h : Story cfg p none) (d : Doing p q []) : Story cfg q none := h.adds d (by simp)

/-- The running task ends. -/
theorem Story.fin {cfg : Cfg σ X} {p : Page σ V X} {t : Task X} {w : List (Ev V X)} (h : Story cfg p (some (t, w))) (hf : Fin cfg t w) :
    Story cfg p none :=
  ⟨h.num, h.queued, h.waiting, h.nodup, by simp, fun t' ht => by
    rcases h.done t' ht with h1 | h1 | ⟨w0, h1⟩ | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · cases h1
      exact .inr (.inr (.inr ⟨w, hf, (h.now t w rfl).1⟩))
    · exact .inr (.inr (.inr h1)), h.resets, h.src⟩

theorem ShowW.nums {cfg : Cfg σ X} {t : Task X} {a : Args X} {w : List (Ev V X)} (h : ShowW cfg t a w) : ∀ e ∈ w, e.num = some t.n := by
  cases h <;> simp [Ev.num]

theorem FailW.nums {cfg : Cfg σ X} {t : Task X} {v : X} {w : List (Ev V X)} (h : FailW cfg t v w) : ∀ e ∈ w, e.num = some t.n := by
  cases h with
  | nullish r h => exact h.nums
  | called _ _ _ h => intro e he; rcases List.mem_cons.1 he with rfl | he; rfl; exact h.nums e he
  | _ => simp [Ev.num]

variable [DecidableEq V]

theorem at_doing {p : Page σ V X} (h : p.WF) (b : Nat) (a : Act X) (ha : ∀ n c j, a ≠ .show n c j) : Doing p (p.at b a) [] := by
  obtain ⟨o, h1, h2⟩ := at_adds h b a
  have : o = [] := by cases a <;> first | exact h2 | exact absurd rfl (ha _ _ _)
  subst this
  exact ⟨h1, rfl, fun _ he => he, by simp⟩

theorem pass_doing (p : Page σ V X) : Doing p p.pass [] := by
  refine ⟨pass_adds p, ?_, ?_, by simp⟩ <;> simp only [Page.pass] <;> split <;> first | rfl | exact fun _ he => he

theorem takes_doing : ∀ (l : List (Nat × X)) {p : Page σ V X}, p.WF → Doing p (l.foldl Page.takeAt p) []
  | [], _, _ => ⟨.refl _, rfl, fun _ he => he, by simp⟩
  | q :: l, _, h => (at_doing h q.1 (.take q.2) (by simp)).trans (takes_doing l (at_ok h q.1 (.take q.2)).wf)

theorem commit_doing {p : Page σ V X} (h : p.WF) (i : Nat) : Doing p (p.commit i) [] := by
  simp only [Page.commit]
  split
  · next f _ =>
    have h1 : Page.WF { p with env := f.upd p.env, forks := p.forks.set i none } := h.same rfl rfl
    have d := (takes_doing f.errs h1).trans (pass_doing _)
    exact ⟨d.adds, d.waiting, d.mono, by simp⟩
  · exact ⟨.refl _, rfl, fun _ he => he, by simp⟩

theorem reset_doing {p : Page σ V X} (h : p.WF) (r : Nat) : Doing p (p.reset r) [] := by
  simp only [Page.reset]
  split
  · exact ⟨.refl _, rfl, fun _ he => he, by simp⟩
  · next b _ =>
    split
    · exact ⟨.refl _, rfl, fun _ he => he, by simp⟩
    · have h1 : Page.WF { p with used := r :: p.used } := h.same rfl rfl
      have d := at_doing h1 b .reset (by simp)
      exact ⟨d.adds, d.waiting, d.mono, by simp⟩

/-- A boundary task up to its end, or up to a pending thenable. -/
theorem start_word (cfg : Cfg σ X) (p : Page σ V X) (h : p.WF) (t : Task X) :
    (∃ w, Fin cfg t w ∧ Doing p (p.start cfg t) w) ∨
    ((cfg.tf t.x p.env).2 = .wait ∧ p.start cfg t = { p.emit (.trans t.n t.x) with env := (cfg.tf t.x p.env).1, waiting := p.waiting ++ [t] }) := by
  have h1 : Ok p { p.emit (.trans t.n t.x) with env := (cfg.tf t.x p.env).1 } := (emit_ok h (e := .trans t.n t.x) rfl).same rfl rfl
  have d1 : Doing p { p.emit (.trans t.n t.x) with env := (cfg.tf t.x p.env).1 } [.trans t.n t.x] :=
    ⟨adds_emit _ rfl, rfl, fun _ he => he, by simp [ResetOf]⟩
  simp only [Page.start]
  split
  · exact .inl ⟨_, .gone, drop_word p _⟩
  · split
    · next v hv =>
      obtain ⟨w, h2, h3⟩ := fail_word cfg _ h1.wf t v
      exact .inl ⟨_, .val p.env hv h2, d1.trans h3⟩
    · next y hy => exact .inl ⟨_, .throw p.env hy, d1.trans (raise_word _ h1.wf t y)⟩
    · next hw => exact .inr ⟨hw, rfl⟩

theorem task_story {cfg : Cfg σ X} {p : Page σ V X} (h : p.WF) (hs : Story cfg p none) : Story cfg (p.task cfg) none := by
  simp only [Page.task]
  split
  · exact hs
  · next t q hq =>
    have hn := hs.nodup
    rw [hq] at hn
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hn
    have h0 : Story cfg { p with st := { p.st with queue := q } } (some (t, [])) := by
      refine ⟨hs.num, fun t' ht => hs.queued t' (by rw [hq]; exact List.mem_cons_of_mem _ ht), hs.waiting, hn.2, fun t' w hc => ?_, fun t' ht => ?_, hs.resets, hs.src⟩
      · cases hc
        exact ⟨hs.queued t (by rw [hq]; exact List.mem_cons_self ..), hn.1⟩
      · rcases hs.done t' ht with h1 | h1 | ⟨w, h1⟩ | h1
        · rw [hq] at h1
          rcases List.mem_cons.1 h1 with rfl | h1
          · exact .inr (.inr (.inl ⟨[], rfl⟩))
          · exact .inl h1
        · exact .inr (.inl h1)
        · cases h1
        · exact .inr (.inr (.inr h1))
    rcases start_word cfg _ (pop_wf h q) t with ⟨w, h1, h2⟩ | ⟨h1, h2⟩
    · have hnum : ∀ e ∈ w, e.num = some t.n := by
        cases h1 with
        | val _ _ hw | fulfilled _ _ _ hw =>
          intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · rfl
          · first | exact hw.nums e he | (rcases he with rfl | he; rfl; exact hw.nums e he)
        | _ => simp [Ev.num]
      exact (h0.adds h2 (fun e he => ⟨t, [], rfl, hnum e he⟩)).fin h1
    · have d1 : Doing { p with st := { p.st with queue := q } }
          { ({ p with st := { p.st with queue := q } } : Page σ V X).emit (.trans t.n t.x) with env := (cfg.tf t.x p.env).1 } [.trans t.n t.x] :=
        ⟨adds_emit _ rfl, rfl, fun _ he => he, by simp [ResetOf]⟩
      have h3 := h0.adds d1 (by simp [Ev.num])
      rw [h2]
      refine ⟨h3.num, h3.queued, fun t' ht => ?_, ?_, by simp, fun t' ht => ?_, h3.resets, h3.src⟩
      · rcases List.mem_append.1 ht with ht | ht
        · exact h3.waiting t' ht
        · rw [List.mem_singleton.1 ht]
          exact ⟨(h3.now t _ rfl).1, p.env, h1⟩
      · have := h3.nodup
        have h4 := (h3.now t _ rfl).2
        show ((q ++ (p.waiting ++ [t])).map (·.n)).Nodup
        rw [← List.append_assoc, List.map_append, List.nodup_append]
        refine ⟨this, by simp, fun a ha b hb e => h4 ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        rw [← hb, ← e]
        exact ha
      · rcases h3.done t' ht with h5 | h5 | ⟨w, h5⟩ | h5
        · exact .inl h5
        · exact .inr (.inl (List.mem_append_left _ h5))
        · cases h5
          exact .inr (.inl (List.mem_append_right _ (by simp)))
        · exact .inr (.inr (.inr h5))

theorem settle_story {cfg : Cfg σ X} {p : Page σ V X} (h : p.WF) (hs : Story cfg p none) (n : Nat) (r : Except X X) : Story cfg (p.settle cfg n r) none := by
  simp only [Page.settle]
  split
  · exact hs
  · next t ht =>
    have htm := List.mem_of_find?_eq_some ht
    have htn : t.n = n := by simpa using List.find?_some ht
    obtain ⟨hw, env, he⟩ := hs.waiting t htm
    have hnd := hs.nodup
    have h0 : Story cfg { p with waiting := p.waiting.filter (·.n != n) } (some (t, [.trans t.n t.x])) := by
      refine ⟨hs.num, hs.queued, fun t' ht' => hs.waiting t' (List.mem_filter.1 ht').1, ?_, fun t' w hc => ?_, fun t' ht' => ?_, hs.resets, hs.src⟩
      · refine List.Sublist.nodup ?_ hnd
        exact ((List.Sublist.refl _).append List.filter_sublist).map _
      · cases hc
        refine ⟨hw, ?_⟩
        simp only [List.map_append, List.mem_append, List.mem_map, not_or, List.nodup_append] at hnd ⊢
        refine ⟨fun hq => ?_, ?_⟩
        · obtain ⟨t', h1, h2⟩ := hq
          exact hnd.2.2 _ ⟨t', h1, rfl⟩ _ ⟨t, htm, rfl⟩ h2
        · rintro ⟨t', h1, h2⟩
          have := (List.mem_filter.1 h1).2
          simp [h2, htn] at this
      · rcases hs.done t' ht' with h1 | h1 | ⟨w, h1⟩ | h1
        · exact .inl h1
        · by_cases hn : t'.n = n
          · have := (hs.waiting t' h1).1
            rw [hn, ← htn, hw] at this
            simp only [List.cons.injEq, Ev.took.injEq] at this
            exact .inr (.inr (.inl ⟨_, by rw [this.1]⟩))
          · exact .inr (.inl (List.mem_filter.2 ⟨h1, by simpa using hn⟩))
        · cases h1
        · exact .inr (.inr (.inr h1))
    have w1 : Page.WF { p.emit (.settled t.n r) with waiting := p.waiting.filter (·.n != n) } := (emit_ok h (e := .settled t.n r) rfl).wf.same rfl rfl
    have d1 : Doing { p with waiting := p.waiting.filter (·.n != n) } { p.emit (.settled t.n r) with waiting := p.waiting.filter (·.n != n) }
        [.settled t.n r] := ⟨adds_emit _ rfl, rfl, fun _ he => he, by simp [ResetOf]⟩
    split
    · next v =>
      obtain ⟨w, h2, h3⟩ := fail_word cfg _ w1 t v
      refine (h0.adds (d1.trans h3) fun e hm => ⟨t, _, rfl, ?_⟩).fin (.fulfilled env v he h2)
      rcases List.mem_append.1 hm with hm | hm
      · rw [List.mem_singleton.1 hm]; rfl
      · exact h2.nums e hm
    · next y =>
      refine (h0.adds (d1.trans (raise_word _ w1 t y)) fun e hm => ⟨t, _, rfl, ?_⟩).fin (.rejected env y he)
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> rfl

theorem step_story {cfg : Cfg σ X} {p : Page σ V X} (h : p.WF) (hs : Story cfg p none) (s : Step σ X) : Story cfg (p.step cfg s) none := by
  cases s with
  | write u => exact hs.quiet ⟨.refl _, rfl, fun _ he => he, by simp⟩
  | task => exact task_story h hs
  | pass => exact hs.quiet (pass_doing p)
  | settle n r => exact settle_story h hs n r
  | reset r => exact hs.quiet (reset_doing h r)
  | fork u => exact hs.quiet ⟨.refl _, rfl, fun _ he => he, by simp⟩
  | commit i => exact hs.quiet (commit_doing h i)
  | discard i => exact hs.quiet ⟨.refl _, rfl, fun _ he => he, by simp⟩
  | unmount => exact hs.quiet ⟨adds_kill _ _, rfl, fun _ he => he, by simp⟩

theorem run_story {cfg : Cfg σ X} : ∀ (l : List (Step σ X)) {p : Page σ V X}, p.WF → Story cfg p none → Story cfg (p.run cfg l) none
  | [], _, _, hs => hs
  | s :: l, _, h, hs => run_story l (step_ok cfg h s).wf (step_story h hs s)

omit [DecidableEq V] in
theorem mount_story (cfg : Cfg σ X) (env : σ) (t : T σ V X) : Story cfg (mount env t) none := by
  have h0 : Story cfg (⟨.nil, env, ⟨0, [], []⟩, [], [], [], []⟩ : Page σ V X) none := ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  have h1 := mk_adds env t [] none ⟨0, [], []⟩
  simp only [mount]
  split <;> rename_i he <;> rw [he] at h1
  · exact h0.quiet ⟨h1, rfl, fun _ he => he, by simp⟩
  · exact h0.quiet ⟨h1.then ((adds_kill _ _).then (adds_quiet _ rfl rfl)), rfl, fun _ he => he, by simp⟩

/-- The events of every boundary task of a run are those that the specification lists. -/
theorem reach_story {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) : Story cfg p none := by
  obtain ⟨env, t, l, rfl⟩ := h
  exact run_story l (mount_wf env t) (mount_story cfg env t)

end SvelteAsync.Pkg16SpecialElements12
