/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-12: exceptions that a fork keeps (`svelte-boundary.fork-deferred`).

  `p.step (.fork u)` computes the fork offscreen (`scan`) and keeps the exceptions that boundaries would take. The theorems compare the run with the
  fork with the run in which its slot is empty (`none`: a fork that was discarded): a run that does not commit the fork is the same
  but for the slot, and after a discard it is the same.
-/
import SvelteAsync.Pkg16SpecialElements12Timing

namespace SvelteAsync.Pkg16SpecialElements12

variable {σ V X : Type}

/-- The page with other forks. -/
def Page.withForks (p : Page σ V X) (F : List (Option (Fork σ X))) : Page σ V X := { p with forks := F }

variable [DecidableEq V]

theorem show_withForks (cfg : Cfg σ X) (p : Page σ V X) (F : List (Option (Fork σ X))) (t : Task X) (a : Args X) :
    (p.withForks F).show cfg t a = (p.show cfg t a).withForks F := by
  simp only [Page.show]
  show (match p.root.props t.b with | none => _ | some _ => _) = _
  cases p.root.props t.b with
  | none => rfl
  | some _ => cases t.f <;> rfl

omit [DecidableEq V] in
theorem called_withForks (p : Page σ V X) (F : List (Option (Fork σ X))) (q : σ × Bool) : (p.withForks F).called q = (p.called q).withForks F := by
  obtain ⟨e, _ | _⟩ := q <;> rfl

theorem fail_withForks (cfg : Cfg σ X) (p : Page σ V X) (F : List (Option (Fork σ X))) (t : Task X) (v : X) :
    (p.withForks F).fail cfg t v = (p.fail cfg t v).withForks F := by
  cases hp : p.root.props t.b with
  | none =>
    have hp' : (p.withForks F).root.props t.b = none := hp
    simp only [Page.fail, hp, hp']; rfl
  | some pr =>
    obtain ⟨d, hd, rfl⟩ := props_some hp
    have hd' : look t.b (p.withForks F).root [] = some d := hd
    cases ho : d.p.onerror p.env with
    | nullish =>
      rw [fail_nullish hd ho, fail_nullish hd' ho, ← show_withForks]; rfl
    | falsy => rw [fail_junk hd (.inl ho), fail_junk hd' (.inl ho)]; rfl
    | junk => rw [fail_junk hd (.inr ho), fail_junk hd' (.inr ho)]; rfl
    | fn h g =>
      rcases hg : g v p.env with ⟨env, u, _ | y⟩
      · rw [fail_fn hd ho hg, fail_fn hd' ho hg, ← show_withForks, ← called_withForks]; rfl
      · rw [fail_fn_throws hd ho hg, fail_fn_throws hd' ho hg]
        have : (Page.calling (p.withForks F) t v h).called (env, u) = ((p.calling t v h).called (env, u)).withForks F :=
          called_withForks (p.calling t v h) F (env, u)
        rw [this]; rfl

theorem start_withForks (cfg : Cfg σ X) (p : Page σ V X) (F : List (Option (Fork σ X))) (t : Task X) :
    (p.withForks F).start cfg t = (p.start cfg t).withForks F := by
  have hr : (p.withForks F).root = p.root := rfl
  have he : (p.withForks F).env = p.env := rfl
  simp only [Page.start, hr, he]
  cases p.root.props t.b with
  | none => rfl
  | some pr =>
    rcases cfg.tf t.x p.env with ⟨env, v | y | _⟩
    · exact fail_withForks cfg { p.emit (.trans t.n t.x) with env := env } F t v
    · rfl
    · rfl

theorem pass_withForks (p : Page σ V X) (F : List (Option (Fork σ X))) : (p.withForks F).pass = p.pass.withForks F := by
  simp only [Page.pass, Page.withForks]
  split <;> rfl

theorem reset_cases (p : Page σ V X) (r : Nat) :
    (p.reset r = p ∧ ∀ b, p.resets.lookup r = some b → ¬(r ∉ p.used ∧ b ∈ p.root.bids)) ∨
      ∃ b, p.resets.lookup r = some b ∧ r ∉ p.used ∧ b ∈ p.root.bids ∧ p.reset r = { p with used := r :: p.used }.at b .reset := by
  simp only [Page.reset]
  split
  · next h => exact .inl ⟨rfl, by simp [h]⟩
  · next b h =>
    split
    · next hc => exact .inl ⟨rfl, fun b' hb hn => by rw [h] at hb; cases hb; exact hc.elim hn.1 (· hn.2)⟩
    · next hc =>
      rw [not_or, Decidable.not_not] at hc
      exact .inr ⟨b, h, hc.1, hc.2, rfl⟩

/-- A step other than one that uses a fork does not depend on the forks. -/
theorem step_withForks (cfg : Cfg σ X) (p : Page σ V X) (F : List (Option (Fork σ X))) (s : Step σ X)
    (hs : (∀ u, s ≠ .fork u) ∧ (∀ i, s ≠ .commit i) ∧ ∀ i, s ≠ .discard i) : (p.withForks F).step cfg s = (p.step cfg s).withForks F := by
  cases s with
  | write u => rfl
  | task =>
    have hq : (p.withForks F).st = p.st := rfl
    simp only [Page.step, Page.task, hq]
    cases p.st.queue with
    | nil => rfl
    | cons t q => exact start_withForks cfg { p with st := { p.st with queue := q } } F t
  | pass => exact pass_withForks p F
  | settle n r =>
    have hq : (p.withForks F).waiting = p.waiting := rfl
    simp only [Page.step, Page.settle, hq]
    cases p.waiting.find? (·.n == n) with
    | none => rfl
    | some t =>
      cases r with
      | ok v => exact fail_withForks cfg { p.emit (.settled t.n (.ok v)) with waiting := p.waiting.filter (·.n != n) } F t v
      | error y => rfl
  | reset r =>
    show (p.withForks F).reset r = (p.reset r).withForks F
    rcases reset_cases p r with ⟨h1, h2⟩ | ⟨b, h1, h2, h3, h4⟩
    · rcases reset_cases (p.withForks F) r with ⟨h5, _⟩ | ⟨b, h5, h6, h7, _⟩
      · rw [h1, h5]
      · exact absurd ⟨h6, h7⟩ (h2 b h5)
    · rcases reset_cases (p.withForks F) r with ⟨_, h5⟩ | ⟨b', h5, _, _, h6⟩
      · exact absurd ⟨h2, h3⟩ (h5 b h1)
      · have : b' = b := by
          have h5' : p.resets.lookup r = some b' := h5
          rw [h1] at h5'; exact (Option.some.inj h5').symm
        subst this
        rw [h4, h6]; rfl
  | fork u => exact absurd rfl (hs.1 u)
  | commit i => exact absurd rfl (hs.2.1 i)
  | discard i => exact absurd rfl (hs.2.2 i)
  | unmount => rfl

/-! ## While the fork is pending, and after a discard -/

/-- The page without fork `i`. -/
def Page.clear (p : Page σ V X) (i : Nat) : Page σ V X := p.withForks (p.forks.set i none)

omit [DecidableEq V] in
theorem clear_clear (p : Page σ V X) (i : Nat) : (p.clear i).clear i = p.clear i := by
  simp [Page.clear, Page.withForks]

theorem step_forks (cfg : Cfg σ X) (p : Page σ V X) (s : Step σ X)
    (hs : (∀ u, s ≠ .fork u) ∧ (∀ i, s ≠ .commit i) ∧ ∀ i, s ≠ .discard i) : (p.step cfg s).forks = p.forks := by
  cases s with
  | write u => rfl
  | task => exact task_forks cfg p
  | pass => exact pass_forks p
  | settle n r => exact settle_forks cfg p n r
  | reset r => exact reset_forks p r
  | fork u => exact absurd rfl (hs.1 u)
  | commit i => exact absurd rfl (hs.2.1 i)
  | discard i => exact absurd rfl (hs.2.2 i)
  | unmount => rfl

theorem takes_withForks (F : List (Option (Fork σ X))) : ∀ (l : List (Nat × X)) (p : Page σ V X),
    l.foldl Page.takeAt (p.withForks F) = (l.foldl Page.takeAt p).withForks F
  | [], _ => rfl
  | q :: l, p => takes_withForks F l (p.takeAt q)

/-- A step that does not commit fork `i` does the same without it. -/
theorem step_clear (cfg : Cfg σ X) (p : Page σ V X) {i : Nat} (hi : i < p.forks.length) (s : Step σ X) (hs : s ≠ .commit i) :
    (p.clear i).step cfg s = (p.step cfg s).clear i ∧ i < (p.step cfg s).forks.length := by
  have plain : ((∀ u, s ≠ .fork u) ∧ (∀ i, s ≠ .commit i) ∧ ∀ i, s ≠ .discard i) →
      (p.clear i).step cfg s = (p.step cfg s).clear i ∧ i < (p.step cfg s).forks.length := fun h => by
    have h1 := step_forks cfg p s h
    refine ⟨?_, by rw [h1]; exact hi⟩
    rw [Page.clear, step_withForks cfg p _ s h, Page.clear, h1]
  cases s with
  | fork u =>
    refine ⟨?_, by simp only [Page.step, List.length_append]; omega⟩
    simp only [Page.step, Page.clear, Page.withForks]
    rw [List.set_append_left _ _ hi]
  | commit j =>
    have hj : j ≠ i := fun h => hs (h ▸ rfl)
    refine ⟨?_, by simp only [Page.step, commit_forks, List.length_set]; exact hi⟩
    have hg : (p.forks.set i none)[j]? = p.forks[j]? := List.getElem?_set_ne (Ne.symm hj)
    simp only [Page.step, Page.clear]
    rw [commit_forks]
    simp only [Page.commit]
    have hg' : (p.withForks (p.forks.set i none)).forks[j]? = p.forks[j]? := hg
    rw [hg']
    cases hf : p.forks[j]? with
    | none =>
      simp only [Page.withForks]
      rw [List.set_eq_of_length_le (List.getElem?_eq_none_iff.1 hf)]
    | some o =>
      cases o with
      | none =>
        have : p.forks.set j none = p.forks := by
          obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hf
          rw [← h2, List.set_getElem_self]
        simp only [this]
      | some f =>
        have h1 := takes_withForks ((p.forks.set j none).set i none) f.errs { p with env := f.upd p.env, forks := p.forks.set j none }
        have h2 := pass_withForks (f.errs.foldl Page.takeAt { p with env := f.upd p.env, forks := p.forks.set j none }) ((p.forks.set j none).set i none)
        simp only
        rw [← h2, ← h1]
        simp only [Page.withForks]
        rw [List.set_comm _ _ hj]
  | discard j =>
    refine ⟨?_, by simp only [Page.step, List.length_set]; exact hi⟩
    by_cases hj : j = i
    · subst hj; simp [Page.step, Page.clear, Page.withForks]
    · simp only [Page.step, Page.clear, Page.withForks]
      rw [List.set_comm _ _ hj]
  | _ => exact plain (by simp)

theorem run_clear (cfg : Cfg σ X) {i : Nat} : ∀ (l : List (Step σ X)) (p : Page σ V X), i < p.forks.length → (∀ s ∈ l, s ≠ .commit i) →
    (p.clear i).run cfg l = (p.run cfg l).clear i ∧ i < (p.run cfg l).forks.length
  | [], _, hi, _ => ⟨rfl, hi⟩
  | s :: l, p, hi, hs => by
    obtain ⟨h1, h2⟩ := step_clear cfg p hi s (hs s (List.mem_cons_self ..))
    obtain ⟨h3, h4⟩ := run_clear cfg l (p.step cfg s) h2 fun s hs' => hs s (List.mem_cons_of_mem _ hs')
    exact ⟨(congrArg (fun q => Page.run cfg q l) h1).trans h3, h4⟩

/-- The page `p` with an empty slot in the place of the fork that is created next. -/
def Page.noFork (p : Page σ V X) : Page σ V X := p.withForks (p.forks ++ [none])

omit [DecidableEq V] in
theorem fork_clear (cfg : Cfg σ X) [DecidableEq V] (p : Page σ V X) (u : σ → σ) : (p.step cfg (.fork u)).clear p.forks.length = p.noFork := by
  simp [Page.step, Page.clear, Page.withForks, Page.noFork, List.set_append_right]

/-- `svelte-boundary.fork-deferred`, "MUST NOT be handled while the fork is pending": creating the fork changes neither the content nor the state nor the log; and
    as long as it is not committed, whatever else happens, the page is the one without the fork (`p.noFork`): the same content, tasks and events. -/
theorem fork_pending (cfg : Cfg σ X) (p : Page σ V X) (u : σ → σ) (l : List (Step σ X)) (hl : ∀ s ∈ l, s ≠ .commit p.forks.length) :
    let q := (p.step cfg (.fork u)).run cfg l
    let q0 := p.noFork.run cfg l
    q.root = q0.root ∧ q.st = q0.st ∧ q.env = q0.env ∧ q.waiting = q0.waiting := by
  have h := (run_clear cfg (i := p.forks.length) l (p.step cfg (.fork u)) (by simp [Page.step]) hl).1
  rw [fork_clear] at h
  simp only [h]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `svelte-boundary.fork-deferred`, "if the fork is discarded, it MUST NOT be handled": after a discard the page is that of the run without the fork, whatever
    follows, also a `commit` of the discarded fork, which does nothing. -/
theorem fork_discarded (cfg : Cfg σ X) (p : Page σ V X) (u : σ → σ) (l l' : List (Step σ X)) (hl : ∀ s ∈ l, s ≠ .commit p.forks.length) :
    (p.step cfg (.fork u)).run cfg (l ++ .discard p.forks.length :: l') = p.noFork.run cfg (l ++ l') := by
  have h := (run_clear cfg (i := p.forks.length) l (p.step cfg (.fork u)) (by simp [Page.step]) hl).1
  rw [fork_clear] at h
  rw [run_append, run_append, h]
  rfl

theorem commit_discarded (cfg : Cfg σ X) (p : Page σ V X) (i : Nat) (h : p.forks[i]? = some none) : p.step cfg (.commit i) = p := by
  simp only [Page.step, Page.commit, h]

/-! ## What a fork keeps, and a commit -/

omit [DecidableEq V] in
/-- The exceptions that a fork keeps are those that reach a boundary that is able to handle errors, from the computation of what it shows in the state of
    the fork. -/
theorem scan_sound {env : σ} : ∀ {i : F σ V X} (S : List Nat) {q : Nat × X}, i.bids.Nodup → q ∈ (scan env i).1 →
    ∃ d, look q.1 i S = some d ∧ d.p.able env = true ∧ (scan env d.k).2 = some q.2
  | .nil, _, _, _, h => by simp [scan] at h
  | .lit _ _ nx, S, _, hn, h | .err _ _ nx, S, _, hn, h | .text _ _ _ _ nx, S, _, hn, h | .eff _ _ _ nx, S, _, hn, h => scan_sound (i := nx) S hn h
  | .elem _ _ k nx, S, q, hn, h => by
    obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 hn
    rcases pick h with h | h
    · obtain ⟨d, h1, h2⟩ := scan_sound S n1 h
      exact ⟨d, by simp [look, h1], h2⟩
    · obtain ⟨d, h1, h2⟩ := scan_sound S n2 h
      exact ⟨d, by rw [look, look_none.2 fun hc => hd _ hc _ (look_mem h1) rfl]; exact h1, h2⟩
  | .ife c t ev on k nx, S, q, hn, h => by
    obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 hn
    rcases pick (q := match c env with
      | .error y => ([], some y)
      | .ok true => if on then scan env k else ([], (mk env t [] ev (⟨0, [], []⟩ : St V X)).2.2)
      | .ok false => if on then ([], none) else scan env k) h with h | h
    · have h : q ∈ (scan env k).1 := by
        split at h
        · simp at h
        · split at h
          · exact h
          · simp at h
        · split at h
          · simp at h
          · exact h
      obtain ⟨d, h1, h2⟩ := scan_sound S n1 h
      exact ⟨d, by simp [look, h1], h2⟩
    · obtain ⟨d, h1, h2⟩ := scan_sound S n2 h
      exact ⟨d, by rw [look, look_none.2 fun hc => hd _ hc _ (look_mem h1) rfl]; exact h1, h2⟩
  | .bnd b p sn t ev m k nx, S, q, hn, h => by
    have hn' : (b :: k.bids ++ nx.bids).Nodup := hn
    obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 hn'
    obtain ⟨n0, n1⟩ := List.nodup_cons.1 n1
    have inner : q ∈ (scan env k).1 → ∃ d, look q.1 (.bnd b p sn t ev m k nx) S = some d ∧ d.p.able env = true ∧ (scan env d.k).2 = some q.2 := fun h => by
      obtain ⟨d, h1, h2⟩ := scan_sound (b :: S) n1 h
      have hb : b ≠ q.1 := fun e => n0 (e ▸ look_mem h1)
      exact ⟨{ d with E := d.E ++ [(b, p)] }, by simp [look, hb, h1], h2⟩
    rcases pick (q := match scan env k with
      | (d, some y) => if p.able env then (d ++ [(b, y)], none) else (d, some y)
      | (d, none) => (d, none)) h with h | h
    · split at h <;> rename_i he <;> rw [he] at inner
      · split at h
        · next ha =>
          rcases List.mem_append.1 h with h | h
          · exact inner h
          · rw [List.mem_singleton.1 h]
            exact ⟨_, by simp only [look, ite_true]; rfl, ha, by rw [he]⟩
        · exact inner h
      · exact inner h
    · obtain ⟨d, h1, h2⟩ := scan_sound S n2 h
      have hb : b ≠ q.1 := fun e => hd b (List.mem_cons_self ..) _ (look_mem h1) e
      exact ⟨d, by simp only [look, ite_eq_right hb]; rw [look_none.2 fun hc => hd _ (List.mem_cons_of_mem _ hc) _ (look_mem h1) rfl]; exact h1, h2⟩
where
  pick {q r : List (Nat × X) × Option X} {a : Nat × X} (h : a ∈ (match q with | (d, some y) => (d, some y) | (d, none) => (d ++ r.1, r.2) : List (Nat × X) × Option X).1) :
      a ∈ q.1 ∨ a ∈ r.1 := by
    obtain ⟨d, _ | y⟩ := q
    · exact List.mem_append.1 h
    · exact .inl h

omit [DecidableEq V] in
/-- Such an exception is kept, and does not leave the boundary. -/
theorem scan_keeps {env : σ} {b : Nat} {p : Props σ X} {sn : Nat → T σ V X} {t : T σ V X} {ev : Option (Args X)} {m : Mode X} {k nx : F σ V X} {y : X}
    (h : (scan env k).2 = some y) (ha : p.able env = true) :
    (b, y) ∈ (scan env (.bnd b p sn t ev m k nx)).1 ∧ (scan env (.bnd b p sn t ev m k nx)).2 = (scan env nx).2 := by
  rcases hk : scan env k with ⟨d, e⟩
  rw [hk] at h
  subst h
  simp [scan, hk, ha]

/-- The computation of a fork in the state `env` comes to boundary `b` of an instance: the blocks around it stay as they are, and what comes before it
    in tree order, outside the elements, blocks and boundaries around it, is computed without an exception that no boundary takes. -/
def Visits (env : σ) (b : Nat) : F σ V X → Prop
  | .nil => False
  | .lit _ _ nx | .err _ _ nx | .text _ _ _ _ nx | .eff _ _ _ nx => Visits env b nx
  | .elem i t k nx => Visits env b k ∨ ((scan env (.elem i t k .nil)).2 = none ∧ Visits env b nx)
  | .ife c t ev on k nx => (c env = .ok on ∧ Visits env b k) ∨ ((scan env (.ife c t ev on k .nil)).2 = none ∧ Visits env b nx)
  | .bnd c p sn t ev m k nx => c = b ∨ Visits env b k ∨ ((scan env (.bnd c p sn t ev m k .nil)).2 = none ∧ Visits env b nx)

/-- The computation of a part of a page and of the rest: an exception ends it. -/
def join (q r : List (Nat × X) × Option X) : List (Nat × X) × Option X :=
  match q with
  | (d, some y) => (d, some y)
  | (d, none) => (d ++ r.1, r.2)

theorem join_mem {q r s : List (Nat × X) × Option X} {a : Nat × X} (hs : s = join q r) (h : a ∈ q.1 ∨ (q.2 = none ∧ a ∈ r.1)) : a ∈ s.1 := by
  subst hs
  obtain ⟨d, _ | y⟩ := q
  · exact List.mem_append.2 (h.imp id And.right)
  · exact h.elim id fun h => by cases h.1

theorem join_none {q s : List (Nat × X) × Option X} (hs : s = join q ([], none)) (h : s.2 = none) : q.2 = none := by
  subst hs
  obtain ⟨d, _ | y⟩ := q
  · rfl
  · cases h

omit [DecidableEq V] in
/-- `svelte-boundary.fork-deferred`: no exception is lost. If the computation of the fork comes to boundary `b`, what `b` shows throws `y` in it, and `b` is able to handle errors,
    then the fork keeps `y` for `b`, wherever `b` is in the page. -/
theorem scan_complete {env : σ} {b : Nat} {y : X} : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, i.bids.Nodup → look b i S = some d → Visits env b i →
    d.p.able env = true → (scan env d.k).2 = some y → (b, y) ∈ (scan env i).1
  | .nil, _, _, _, h, _, _, _ => by simp [look] at h
  | .lit _ _ nx, _, _, hn, h, hv, ha, hy | .err _ _ nx, _, _, hn, h, hv, ha, hy | .text _ _ _ _ nx, _, _, hn, h, hv, ha, hy
  | .eff _ _ _ nx, _, _, hn, h, hv, ha, hy => scan_complete (i := nx) hn h hv ha hy
  | .elem j t k nx, S, d, hn, h, hv, ha, hy => by
    obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 hn
    simp only [look, Option.or_eq_some_iff] at h
    refine join_mem (r := scan env nx) rfl ?_
    rcases h with h | ⟨h0, h⟩
    · rcases hv with hv | ⟨_, hv⟩
      · exact .inl (scan_complete n1 h hv ha hy)
      · exact absurd rfl (hd b (look_mem h) b (visits_mem hv))
    · rcases hv with hv | ⟨h1, hv⟩
      · exact absurd (visits_mem hv) (look_none.1 h0)
      · exact .inr ⟨join_none rfl h1, scan_complete n2 h hv ha hy⟩
  | .ife c t ev on k nx, S, d, hn, h, hv, ha, hy => by
    obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 hn
    simp only [look, Option.or_eq_some_iff] at h
    refine join_mem (r := scan env nx) rfl ?_
    rcases h with h | ⟨h0, h⟩
    · rcases hv with ⟨hc, hv⟩ | ⟨_, hv⟩
      · refine .inl ?_
        have := scan_complete n1 h hv ha hy
        cases on <;> simpa [hc] using this
      · exact absurd rfl (hd b (look_mem h) b (visits_mem hv))
    · rcases hv with ⟨_, hv⟩ | ⟨h1, hv⟩
      · exact absurd (visits_mem hv) (look_none.1 h0)
      · exact .inr ⟨join_none rfl h1, scan_complete n2 h hv ha hy⟩
  | .bnd c p sn t ev m k nx, S, d, hn, h, hv, ha, hy => by
    have hn' : (c :: k.bids ++ nx.bids).Nodup := hn
    obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 hn'
    obtain ⟨n0, n1⟩ := List.nodup_cons.1 n1
    simp only [look] at h
    split at h
    · next hc =>
      cases h; subst hc
      exact (scan_keeps (sn := sn) (t := t) (ev := ev) (m := m) (nx := nx) hy ha).1
    · next hc =>
      simp only [Option.or_eq_some_iff, Option.map_eq_some_iff] at h
      refine join_mem (r := scan env nx) rfl ?_
      rcases h with ⟨d', h, rfl⟩ | ⟨h0, h⟩
      · rcases hv with hv | hv | ⟨_, hv⟩
        · exact absurd hv hc
        · refine .inl ?_
          have := scan_complete n1 h hv ha hy
          rcases hk : scan env k with ⟨e, _ | z⟩ <;> rw [hk] at this
          · exact this
          · simp only
            split
            · exact List.mem_append_left _ this
            · exact this
        · exact absurd rfl (hd b (List.mem_cons_of_mem _ (look_mem h)) b (visits_mem hv))
      · rcases hv with hv | hv | ⟨h1, hv⟩
        · exact absurd hv hc
        · exact absurd (visits_mem hv) (look_none.1 (by simpa using h0))
        · exact .inr ⟨join_none rfl h1, scan_complete n2 h hv ha hy⟩
where
  visits_mem : ∀ {i : F σ V X}, Visits env b i → b ∈ i.bids
    | .nil, h => h.elim
    | .lit _ _ nx, h | .err _ _ nx, h | .text _ _ _ _ nx, h | .eff _ _ _ nx, h => visits_mem (i := nx) h
    | .elem _ _ k nx, h => h.elim (fun h => List.mem_append_left _ (visits_mem h)) fun h => List.mem_append_right _ (visits_mem h.2)
    | .ife _ _ _ _ k nx, h => h.elim (fun h => List.mem_append_left _ (visits_mem h.2)) fun h => List.mem_append_right _ (visits_mem h.2)
    | .bnd _ _ _ _ _ _ k nx, h => by
      rcases h with rfl | h | h
      · simp [F.bids]
      · simp [F.bids, visits_mem h]
      · simp [F.bids, visits_mem h.2]

/-- As long as fork `i` is neither committed nor discarded, it keeps its writes and its exceptions, whatever else happens. -/
theorem fork_kept (cfg : Cfg σ X) {i : Nat} {f : Fork σ X} : ∀ (l : List (Step σ X)) {p : Page σ V X}, p.forks[i]? = some (some f) →
    (∀ s ∈ l, s ≠ .commit i ∧ s ≠ .discard i) → (p.run cfg l).forks[i]? = some (some f)
  | [], _, h, _ => h
  | s :: l, p, h, hl => by
    have h1 := hl s (List.mem_cons_self ..)
    refine fork_kept cfg l (p := p.step cfg s) ?_ fun s hs => hl s (List.mem_cons_of_mem _ hs)
    cases s with
    | fork u =>
      show (p.forks ++ _)[i]? = _
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
    | commit j =>
      show (p.commit j).forks[i]? = _
      rw [commit_forks, List.getElem?_set_ne (fun e => h1.1 (congrArg Step.commit e))]; exact h
    | discard j =>
      show (p.forks.set j none)[i]? = _
      rw [List.getElem?_set_ne (fun e => h1.2 (congrArg Step.discard e))]; exact h
    | _ => rw [step_forks cfg p _ (by simp)]; exact h

theorem takes_env : ∀ (l : List (Nat × X)) (p : Page σ V X), (l.foldl Page.takeAt p).env = p.env
  | [], _ => rfl
  | q :: l, p => takes_env l (p.takeAt q)

/-- `svelte-boundary.fork-deferred`, "if the fork is committed, the exception MUST then be handled": for every exception `x` that the fork keeps for a boundary
    `b`: when its turn comes (`p1`), and `b` has not been destroyed, `b` shows nothing any more and has queued a task for `x`, which the commit
    leaves in the log. By `flush_handles` and `queued_handled` this task then runs as any other. -/
theorem commit_handles {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) {i : Nat} {f : Fork σ X} (hf : p.forks[i]? = some (some f)) {l1 l2 : List (Nat × X)}
    {b : Nat} {x : X} (he : f.errs = l1 ++ (b, x) :: l2) :
    let p1 := l1.foldl Page.takeAt { p with env := f.upd p.env, forks := p.forks.set i none }
    ∀ d, look b p1.root [] = some d →
      (p1.takeAt (b, x)).root = put b .hold .nil p1.root ∧ (p1.takeAt (b, x)).st.queue = p1.st.queue ++ [⟨p1.st.n, b, x, d.p.failed (f.upd p.env)⟩] ∧
        .took ⟨p1.st.n, b, x, d.p.failed (f.upd p.env)⟩ ∈ (p.step cfg (.commit i)).st.log := by
  intro p1 d hd
  have w0 : Page.WF { p with env := f.upd p.env, forks := p.forks.set i none } := (reach_wf h).same rfl rfl
  have w1 := (takes_ok l1 w0).wf
  have h1 : p1.env = f.upd p.env := takes_env l1 _
  have h2 : p1.takeAt (b, x) = p1.after ((p1.st.kill d.k).take b x (d.p.failed p1.env), put b .hold .nil p1.root, none) := at_some w1 (.take x) hd
  refine ⟨by rw [h2]; rfl, by rw [h2, h1]; rfl, ?_⟩
  have h3 : p.step cfg (.commit i) = (l2.foldl Page.takeAt (p1.takeAt (b, x))).pass := by
    simp only [Page.step, Page.commit, hf, he, List.foldl_append, List.foldl_cons]; rfl
  have w2 := (at_ok w1 b (.take x)).wf
  obtain ⟨l3, h4, _⟩ := ((takes_doing l2 w2).trans (pass_doing _)).log
  have h4' : (p.step cfg (.commit i)).st.log = (p1.takeAt (b, x)).st.log ++ l3 := by rw [h3]; exact h4
  rw [h4', h2, h1]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- `svelte-boundary.fork-deferred`, from the fork to the commit: when `fork` with the writes `u` is called, its computation comes to boundary `b`, whose content throws `y` in it. Then,
    after any steps that neither commit nor discard this fork, it keeps `y` for `b`; if the commit comes to `b` and `b` has not been destroyed (`hd`), `b` takes `y`. -/
theorem fork_commit {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) (u : σ → σ) {b : Nat} {y : X} {d : Nd σ V X} (hd : look b p.root [] = some d)
    (hv : Visits (u p.env) b p.root) (ha : d.p.able (u p.env) = true) (hy : (scan (u p.env) d.k).2 = some y) (l : List (Step σ X))
    (hl : ∀ s ∈ l, s ≠ .commit p.forks.length ∧ s ≠ .discard p.forks.length) :
    let q := (p.step cfg (.fork u)).run cfg l
    ∃ l1 l2, q.forks[p.forks.length]? = some (some ⟨u, l1 ++ (b, y) :: l2⟩) ∧
      let p1 := l1.foldl Page.takeAt { q with env := u q.env, forks := q.forks.set p.forks.length none }
      ∀ d', look b p1.root [] = some d' → .took ⟨p1.st.n, b, y, d'.p.failed (u q.env)⟩ ∈ (q.step cfg (.commit p.forks.length)).st.log := by
  intro q
  obtain ⟨l1, l2, h1⟩ := List.append_of_mem (scan_complete (reach_wf h).nodup hd hv ha hy)
  have h2 : (p.step cfg (.fork u)).forks[p.forks.length]? = some (some ⟨u, l1 ++ (b, y) :: l2⟩) := by
    rw [← h1]; simp [Page.step]
  have h3 := fork_kept cfg l h2 hl
  exact ⟨l1, l2, h3, fun d' hd' => (commit_handles ((h.step _).run l) h3 rfl d' hd').2.2⟩

end SvelteAsync.Pkg16SpecialElements12
