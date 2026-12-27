/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-12: requirements about the events of a run, for every program
  (`Cfg`, template and state) and every run (`Reach`).
-/
import SvelteAsync.Pkg16SpecialElements12Hold

namespace SvelteAsync.Pkg16SpecialElements12

variable {σ V X : Type}

/-! ## Words -/

/-- An event after which its task does nothing more. -/
def Ev.last : Ev V X → Bool
  | .drop _ | .shown _ _ _ _ | .empty _ | .raised _ _ => true
  | _ => false

theorem ShowW.single {cfg : Cfg σ X} {t : Task X} {a : Args X} {w : List (Ev V X)} (h : ShowW cfg t a w) : ∃ e, w = [e] ∧ e.last = true := by
  cases h <;> exact ⟨_, rfl, rfl⟩

theorem single_last {w u u' : List (Ev V X)} {e : Ev V X} (h : ∃ e, w = [e] ∧ e.last = true) (hw : w = u ++ e :: u') : u' = [] := by
  obtain ⟨e', rfl, _⟩ := h
  cases u with
  | nil => simp at hw; exact hw.2
  | cons a u => simp at hw

theorem cons_last {w u u' : List (Ev V X)} {a e : Ev V X} (he : e.last = true) (ha : a.last = false) (hw : a :: w = u ++ e :: u')
    (h : ∀ u, w = u ++ e :: u' → u' = []) : u' = [] := by
  cases u with
  | nil => simp only [List.nil_append, List.cons.injEq] at hw; rw [hw.1, he] at ha; cases ha
  | cons b u => simp only [List.cons_append, List.cons.injEq] at hw; exact h u hw.2

theorem FailW.last {cfg : Cfg σ X} {t : Task X} {v : X} {w : List (Ev V X)} (h : FailW cfg t v w) {e : Ev V X} (he : e.last = true) {u u' : List (Ev V X)}
    (hw : w = u ++ e :: u') : u' = [] := by
  cases h with
  | gone | junk => exact single_last ⟨_, rfl, rfl⟩ hw
  | nullish _ h => exact single_last h.single hw
  | called _ _ _ h => exact cons_last he rfl hw fun u h' => single_last h.single h'
  | threw => exact cons_last he rfl hw fun u h' => single_last ⟨_, rfl, rfl⟩ h'

theorem Fin.last {cfg : Cfg σ X} {t : Task X} {w : List (Ev V X)} (h : Fin cfg t w) {e : Ev V X} (he : e.last = true) {u u' : List (Ev V X)}
    (hw : w = u ++ e :: u') : u' = [] := by
  cases h with
  | gone => exact single_last ⟨_, rfl, rfl⟩ hw
  | val _ _ h => exact cons_last he rfl hw fun u h' => h.last he h'
  | throw => exact cons_last he rfl hw fun u h' => single_last ⟨_, rfl, rfl⟩ h'
  | fulfilled _ _ _ h => exact cons_last he rfl hw fun u h' => cons_last he rfl h' fun u h' => h.last he h'
  | rejected => exact cons_last he rfl hw fun u h' => cons_last he rfl h' fun u h' => single_last ⟨_, rfl, rfl⟩ h'

/-- A call of `onerror` in the word of a task. -/
theorem ShowW.no_onerror {cfg : Cfg σ X} {t : Task X} {a : Args X} {w : List (Ev V X)} (h : ShowW cfg t a w) {n b h' v r d} : .onerror n b h' v r d ∉ w := by
  cases h <;> simp

theorem ShowW.of_shown {cfg : Cfg σ X} {t : Task X} {a : Args X} {w : List (Ev V X)} (h : ShowW cfg t a w) {n b a' k} (he : .shown n b a' k ∈ w) :
    w = [.shown t.n t.b a k] ∧ b = t.b ∧ a' = a ∧ t.f = .snip k := by
  cases h <;> simp_all

/-- The words with a call of `onerror`: it is the only one; it gets the value `v`; and what comes after it belongs to a failed snippet that
    gets the same value and the same reset function. -/
theorem FailW.of_onerror {cfg : Cfg σ X} {t : Task X} {v : X} {w : List (Ev V X)} (h : FailW cfg t v w) {n b h' v' r d} (he : .onerror n b h' v' r d ∈ w) :
    b = t.b ∧ v' = v ∧ ∃ w', w = .onerror t.n t.b h' v r d :: w' ∧ (ShowW cfg t (v, r) w' ∨ ∃ y, w' = [.raised t.n y]) := by
  cases h with
  | gone | junk => simp at he
  | nullish _ h => exact absurd he h.no_onerror
  | called _ _ _ h =>
    rcases List.mem_cons.1 he with he | he
    · cases he; exact ⟨rfl, rfl, _, rfl, .inl h⟩
    · exact absurd he h.no_onerror
  | threw =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at he
    cases he; exact ⟨rfl, rfl, _, rfl, .inr ⟨_, rfl⟩⟩

/-- The value that the task hands on: `transformError` returned it, or a thenable that was fulfilled with it. -/
def Value (cfg : Cfg σ X) (t : Task X) (l : List (Ev V X)) (v : X) : Prop :=
  (∃ env, (cfg.tf t.x env).2 = .val v) ∨ ((∃ env, (cfg.tf t.x env).2 = .wait) ∧ .settled t.n (.ok v) ∈ l)

/-- Events before BoundaryFail. -/
def Pre (w : List (Ev V X)) : Prop := ∀ e ∈ w, (∃ n x, e = .trans n x) ∨ ∃ n r, e = .settled n r

theorem Fin.fail {cfg : Cfg σ X} {t : Task X} {w : List (Ev V X)} (h : Fin cfg t w) {e : Ev V X} (he : e ∈ w)
    (hk : (∃ n b h v r d, e = .onerror n b h v r d) ∨ ∃ n b a k, e = .shown n b a k) : ∃ v w1 w2, w = w1 ++ w2 ∧ Pre w1 ∧ FailW cfg t v w2 ∧ e ∈ w2 ∧ Value cfg t w v := by
  have ne : ∀ {l : List (Ev V X)}, (∀ e' ∈ l, e'.isEscaped = false ∧ (∀ n b h v r d, e' ≠ .onerror n b h v r d) ∧ ∀ n b a k, e' ≠ .shown n b a k) → e ∉ l := fun hl hm => by
    rcases hk with ⟨n, b, h, v, r, d, rfl⟩ | ⟨n, b, a, k, rfl⟩
    · exact (hl _ hm).2.1 _ _ _ _ _ _ rfl
    · exact (hl _ hm).2.2 _ _ _ _ rfl
  cases h with
  | gone | throw | rejected => exact absurd he (ne (by simp [Ev.isEscaped]))
  | val env hv h =>
    rcases List.mem_cons.1 he with rfl | he
    · simp at hk
    · exact ⟨_, [_], _, rfl, by simp [Pre], h, he, .inl ⟨env, hv⟩⟩
  | fulfilled env v hv h =>
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | he
    · simp at hk
    · simp at hk
    · exact ⟨_, [_, _], _, rfl, by simp [Pre], h, he, .inr ⟨⟨env, hv⟩, by simp⟩⟩

variable [DecidableEq V]

/-! ## From the log to the words -/

/-- The task of an event `onerror` or `shown`, with its word. -/
theorem handled_word {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) {e : Ev V X} {m : Nat} (he : e ∈ p.st.log) (hm : e.num = some m)
    (hk : (∃ n b h v r d, e = .onerror n b h v r d) ∨ ∃ n b a k, e = .shown n b a k) :
    ∃ t v w1 w2, .took t ∈ p.st.log ∧ t.n = m ∧ word t.n p.st.log = .took t :: (w1 ++ w2) ∧ Pre w1 ∧ FailW cfg t v w2 ∧ e ∈ w2 ∧ Value cfg t p.st.log v := by
  have hs := reach_story h
  obtain ⟨t, h1, rfl⟩ := hs.src e he m hm
  have hew : e ∈ word t.n p.st.log := List.mem_filter.2 ⟨he, by simp [hm]⟩
  have hne : ∀ t', e ≠ .took t' := fun t' h => by subst h; simp at hk
  rcases hs.done t h1 with h2 | h2 | ⟨_, h2⟩ | ⟨w, h2, h3⟩
  · rw [hs.queued t h2, List.mem_singleton] at hew; exact absurd hew (hne t)
  · rw [(hs.waiting t h2).1] at hew
    rcases hk with ⟨n, b, h, v, r, d, rfl⟩ | ⟨n, b, a, k, rfl⟩ <;> simp at hew
  · cases h2
  · rw [h3] at hew
    rcases List.mem_cons.1 hew with h4 | h4
    · exact absurd h4 (hne t)
    · obtain ⟨v, w1, w2, rfl, hp, h5, h6, h7⟩ := h2.fail h4 hk
      refine ⟨t, v, w1, w2, h1, rfl, h3, hp, h5, h6, h7.imp id fun h => ⟨h.1, ?_⟩⟩
      exact mem_of_word h3 (List.mem_cons_of_mem _ h.2)

/-- `svelte-boundary.onerror`, `svelte-boundary.transform-error`: a call of `onerror` for the exception `t.x` that boundary `b`
    took gets the value that `transformError` returned for it, or with which the thenable that it returned was fulfilled, and a
    reset function of `b`. The word of the task shows that there is no other call for this exception. -/
theorem onerror_args {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) {n b hn v r d} (he : .onerror n b hn v r d ∈ p.st.log) :
    ∃ t, .took t ∈ p.st.log ∧ t.n = n ∧ t.b = b ∧ Value cfg t p.st.log v ∧ (r, b) ∈ p.resets ∧
      ∃ w1 w2, word n p.st.log = .took t :: w1 ++ .onerror n b hn v r d :: w2 ∧ ∀ e ∈ w1 ++ w2, ∀ n' b' h' v' r' d', e ≠ .onerror n' b' h' v' r' d' := by
  obtain ⟨t, v', w1, w2, h1, h2, h3, hp, h4, h5, h6⟩ := handled_word h he rfl (.inl ⟨_, _, _, _, _, _, rfl⟩)
  subst h2
  obtain ⟨rfl, rfl, w', rfl, h7⟩ := h4.of_onerror h5
  refine ⟨t, h1, rfl, rfl, h6, (reach_story h).resets _ he, w1, w', by simpa using h3, fun e hm n' b' h' v' r' d' e' => ?_⟩
  subst e'
  rcases List.mem_append.1 hm with hm | hm
  · simpa using hp _ hm
  · rcases h7 with h7 | ⟨y, rfl⟩
    · exact h7.no_onerror hm
    · simp at hm

/-- `svelte-boundary.failed`, `svelte-boundary.transform-error`, `svelte-boundary.failed-read`: a failed snippet is the one that the
    `failed` property was when the boundary took the exception (`t.f`). It gets the transformed exception and a reset function of the
    boundary; and it is the last event of the task: if `onerror` was called for the exception, then before, and with the same two
    arguments. -/
theorem shown_args {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) {n b v r k} (he : .shown n b (v, r) k ∈ p.st.log) :
    ∃ t, .took t ∈ p.st.log ∧ t.n = n ∧ t.b = b ∧ t.f = .snip k ∧ Value cfg t p.st.log v ∧ (r, b) ∈ p.resets ∧
      ∃ w, word n p.st.log = .took t :: w ++ [.shown n b (v, r) k] ∧
        ∀ n' b' h' v' r' d', .onerror n' b' h' v' r' d' ∈ w → n' = n ∧ b' = b ∧ v' = v ∧ r' = r := by
  obtain ⟨t, v', w1, w2, h1, h2, h3, hp, h4, h5, h6⟩ := handled_word h he rfl (.inr ⟨_, _, _, _, rfl⟩)
  subst h2
  have hr := (reach_story h).resets _ he
  have no1 : ∀ {n' b' h' v' r' d'}, .onerror n' b' h' v' r' d' ∉ w1 := fun hm => by simpa using hp _ hm
  cases h4 with
  | gone | junk | threw => simp at h5
  | nullish r' hw =>
    obtain ⟨rfl, rfl, ha, hk⟩ := hw.of_shown h5
    cases ha
    exact ⟨t, h1, rfl, rfl, hk, h6, hr, w1, by simpa using h3, fun _ _ _ _ _ _ hm => absurd hm no1⟩
  | called hn r' d hw =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at h5
    obtain ⟨rfl, rfl, ha, hk⟩ := hw.of_shown h5
    cases ha
    refine ⟨t, h1, rfl, rfl, hk, h6, hr, w1 ++ [.onerror t.n t.b hn v r d], by simpa using h3, fun _ _ _ _ _ _ hm => ?_⟩
    rcases List.mem_append.1 hm with hm | hm
    · exact absurd hm no1
    · cases List.mem_singleton.1 hm
      exact ⟨rfl, rfl, rfl, rfl⟩

omit [DecidableEq V] in
/-- An event of the log and the word of its task. -/
theorem word_split {m : Nat} {l1 l2 : List (Ev V X)} {e : Ev V X} (he : e.num = some m) : word m (l1 ++ e :: l2) = word m l1 ++ e :: word m l2 := by
  rw [word_append]
  exact congrArg _ (List.filter_cons_of_pos (by simp [he]))

/-- `svelte-boundary.onerror-throws`, `svelte-boundary.destroyed-before-handled`, `svelte-boundary.transform-error-throws`: after an event that ends
    a task (a function that the task called threw; its boundary was found destroyed; the snippet was rendered; or there was none), nothing
    is done for this exception. So the failed snippet is not rendered after `onerror` threw, and neither is `onerror` called nor the
    snippet rendered after `transformError` threw. -/
theorem last_event {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) {l1 l2 : List (Ev V X)} {e : Ev V X} {m : Nat} (hl : p.st.log = l1 ++ e :: l2)
    (he : e.last = true) (hm : e.num = some m) : ∀ e' ∈ l2, e'.num ≠ some m := by
  have hs := reach_story h
  have hmem : e ∈ p.st.log := by rw [hl]; simp
  obtain ⟨t, h1, rfl⟩ := hs.src e hmem m hm
  have hw := word_split (l1 := l1) (l2 := l2) hm
  rw [← hl] at hw
  have hne : ∀ t', e ≠ .took t' := fun t' h => by subst h; simp [Ev.last] at he
  have key : word t.n l2 = [] := by
    rcases hs.done t h1 with h2 | h2 | ⟨_, h2⟩ | ⟨w, h2, h3⟩
    · rw [hs.queued t h2] at hw
      have : e ∈ [Ev.took t] := by rw [hw]; simp
      exact absurd (List.mem_singleton.1 this) (hne t)
    · rw [(hs.waiting t h2).1] at hw
      have : e ∈ [Ev.took t, .trans t.n t.x] := by rw [hw]; simp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl <;> simp [Ev.last] at he
    · cases h2
    · rw [h3] at hw
      exact cons_last he rfl hw fun u hu => h2.last he hu
  intro e' he' hn
  have : e' ∈ word t.n l2 := List.mem_filter.2 ⟨he', by simp [hn]⟩
  rw [key] at this
  simp at this

/-- `svelte-boundary.remove-content`: before `onerror` is called or the failed snippet is rendered for an exception, the boundary took the exception, and
    before that the teardown function ran of every run of an effect inside the boundary (of its content or of its failed snippet; `b ∈ S`:
    the boundary is around the effect). -/
theorem teardown_before {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) {l1 l2 : List (Ev V X)} {e : Ev V X} {m b : Nat} (hl : p.st.log = l1 ++ e :: l2)
    (hk : (∃ hn v r d, e = .onerror m b hn v r d) ∨ ∃ a k, e = .shown m b a k) :
    ∃ l0 t l0', l1 = l0 ++ .took t :: l0' ∧ t.n = m ∧ t.b = b ∧ ∀ r v S, .ran r v S ∈ l0 → b ∈ S → ∃ w, .td r w ∈ l0 := by
  have hmem : e ∈ p.st.log := by rw [hl]; simp
  have hm : e.num = some m := by rcases hk with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have h0 : ∃ t w, .took t ∈ p.st.log ∧ t.n = m ∧ t.b = b ∧ word m p.st.log = .took t :: w := by
    rcases hk with ⟨_, _, _, _, rfl⟩ | ⟨a, _, rfl⟩
    · obtain ⟨t, h1, h2, h3, _, _, w1, w2, h4, _⟩ := onerror_args h hmem
      exact ⟨t, _, h1, h2, h3, h4⟩
    · obtain ⟨t, h1, h2, h3, _, _, _, w, h4, _⟩ := shown_args (v := a.1) (r := a.2) h hmem
      exact ⟨t, _, h1, h2, h3, h4⟩
  obtain ⟨t, w, h1, rfl, rfl, h4⟩ := h0
  have hw := word_split (l1 := l1) (l2 := l2) hm
  rw [← hl, h4] at hw
  have ht : .took t ∈ l1 := by
    cases h5 : word t.n l1 with
    | nil =>
      rw [h5] at hw
      simp only [List.nil_append, List.cons.injEq] at hw
      rcases hk with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at hw
    | cons c u =>
      rw [h5] at hw
      simp only [List.cons_append, List.cons.injEq] at hw
      exact mem_of_word h5 (by rw [hw.1]; exact List.mem_cons_self ..)
  obtain ⟨l0, l0', rfl⟩ := List.append_of_mem ht
  exact ⟨l0, t, l0', rfl, rfl, rfl, (reach_wf h).inv.clean l0 t (l0' ++ e :: l2) (by rw [hl]; simp)⟩

end SvelteAsync.Pkg16SpecialElements12
