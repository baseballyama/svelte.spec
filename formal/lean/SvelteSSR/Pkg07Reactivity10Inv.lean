/-
  Annex D.7 (SvelteSSR), package 07-reactivity-10: the invariant of the server of `Pkg07Reactivity10.lean`.

  `eval_good`: while code of the rendering `o` (or of none) is evaluated, the walk through the current contexts finds `o`,
  whatever the code does: nested renderings, exceptions, boundaries. `Good` says what holds of the renderings, their
  controllers and the log in every state (`run_good`).
-/
import SvelteSSR.Pkg07Reactivity10

namespace SvelteSSR.Pkg07Reactivity10

/-- The controller of the rendering `r` and whether it is aborted; none if there is no such rendering. -/
def St.ctl (s : St) (r : Nat) : Option (Option Nat × Bool) := (s.rends[r]?).map fun rd => (rd.controller, rd.aborted)

/-- What holds now of a past call of an export (the requirements of sec-reactivity-server). -/
def Now (s : St) : Ev → Prop
  | .call .flushSync _ r _ => r = .ok .undef
  | .call .tick _ r _ | .call .settled _ r _ => ∃ p, r = .ok (.promise p) ∧ s.promises[p]? = some (some (.ok .undef))
  | .call .getAbortSignal o r _ => ∃ n, r = .ok (.signal n) ∧
      match o with
      | some i => ∃ a, s.ctl i = some (some n, a)
      | none => s.signals[n]? = some false ∧ ∀ i a, s.ctl i ≠ some (some n, a)
  | _ => True

/-- What held of a call of `getAbortSignal()` when it was made, after the events `l`. -/
def Past (l : List Ev) : Ev → Prop
  | .call .getAbortSignal o (.ok (.signal n)) b =>
      (∀ o' b', .call .getAbortSignal o' (.ok (.signal n)) b' ∈ l → ∃ i, o = some i ∧ o' = some i) ∧
      match o with
      | some i => (b = true ↔ .ended i ∈ l)
      | none => b = false
  | _ => True

structure Good (s : St) : Prop where
  jobs : ∀ j ∈ s.jobs, (walk j.ctx = j.owner ∧ ∀ h ∈ j.handlers, walk h.ctx = j.owner) ∧ ∀ i, j.owner = some i → s.ctl i ≠ none
  ctrl : ∀ i n a, s.ctl i = some (some n, a) → s.signals[n]? = some a
  inj : ∀ i i' n a a', s.ctl i = some (some n, a) → s.ctl i' = some (some n, a') → i = i'
  over : ∀ i c a, s.ctl i = some (c, a) → (a = true ↔ .ended i ∈ s.log)
  lt : ∀ i, .ended i ∈ s.log → s.ctl i ≠ none
  now : ∀ e ∈ s.log, Now s e
  past : ∀ l e l', s.log = l ++ e :: l' → Past l e

/-- What an evaluation by code of `o` from `s` gives. -/
structure Post (o : Option Nat) (s : St) (t : St) : Prop where
  good : Good t
  ctx : walk t.ctx = o
  mono : ∀ i, s.ctl i ≠ none → t.ctl i ≠ none
  log : ∃ l, t.log = s.log ++ l

theorem Post.trans {o o' : Option Nat} {s t u : St} (h : Post o s t) (h' : Post o' t u) : Post o' s u :=
  ⟨h'.good, h'.ctx, fun i hi => h'.mono i (h.mono i hi), by
    obtain ⟨l, h⟩ := h.log; obtain ⟨l', h'⟩ := h'.log; exact ⟨l ++ l', by rw [h', h, List.append_assoc]⟩⟩

theorem ctl_new (s : St) : s.ctl s.rends.length = none := by simp [St.ctl]

/-- The invariant depends on the controllers, the signals and the log; settled promises stay settled. -/
theorem Good.congr {s t : St} (h : Good s) (hc : t.ctl = s.ctl) (hs : t.signals = s.signals) (hl : t.log = s.log)
    (hp : ∀ (p : Nat) (r : Res), s.promises[p]? = some (some r) → t.promises[p]? = some (some r))
    (hj : ∀ j ∈ t.jobs, j ∈ s.jobs ∨ ((walk j.ctx = j.owner ∧ ∀ h ∈ j.handlers, walk h.ctx = j.owner) ∧ ∀ i, j.owner = some i → s.ctl i ≠ none)) : Good t := by
  refine ⟨fun j hm => ?_, by rw [hc, hs]; exact h.ctrl, by rw [hc]; exact h.inj, by rw [hc, hl]; exact h.over,
    by rw [hc, hl]; exact h.lt, fun e he => ?_, by rw [hl]; exact h.past⟩
  · rw [hc]; exact (hj j hm).elim (h.jobs j) id
  · have := h.now e (hl ▸ he)
    revert this
    unfold Now
    split
    all_goals first
      | exact id
      | exact fun ⟨p, h1, h2⟩ => ⟨p, h1, hp _ _ h2⟩
      | (rw [hc, hs]; exact id)

theorem snoc_split {l l1 l2 : List Ev} {a e : Ev} (h : l ++ [a] = l1 ++ e :: l2) :
    (l1 = l ∧ e = a) ∨ ∃ l3, l = l1 ++ e :: l3 := by
  rcases List.eq_nil_or_concat l2 with rfl | ⟨l3, b, rfl⟩
  · have := List.append_inj' h rfl
    exact .inl ⟨this.1.symm, by simpa using this.2.symm⟩
  · refine .inr ⟨l3, ?_⟩
    have h' : l ++ [a] = (l1 ++ e :: l3) ++ [b] := by simpa using h
    exact (List.append_inj' h' rfl).1

theorem getElem?_push {α : Type} {l : List α} {n : Nat} {b : α} {m : List α} (h : l[n]? = some b) :
    (l ++ m)[n]? = some b := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

/-- An entry of the log that is not the end of a rendering. -/
theorem Good.push {s : St} (h : Good s) (e : Ev) (hn : Now s e) (hp : Past s.log e) (he : ∀ i, e ≠ .ended i) :
    Good { s with log := s.log ++ [e] } := by
  have hm : ∀ i, Ev.ended i ∈ s.log ++ [e] ↔ Ev.ended i ∈ s.log := fun i => by
    simp only [List.mem_append, List.mem_singleton, or_iff_left_iff_imp]
    exact fun h => absurd h.symm (he i)
  refine ⟨h.jobs, h.ctrl, h.inj, fun i c a hi => ?_, fun i hi => h.lt i ((hm i).1 hi), fun e' he' => ?_, fun l1 e' l2 hl => ?_⟩
  · exact (h.over i c a hi).trans (hm i).symm
  · rcases List.mem_append.1 he' with he' | he'
    · exact h.now e' he'
    · rw [List.mem_singleton.1 he']; exact hn
  · rcases snoc_split hl with ⟨rfl, rfl⟩ | ⟨l3, hl⟩
    · exact hp
    · exact h.past _ _ _ hl

theorem ctl_set (s : St) {r : Nat} {rd : Rend} (h : s.rends[r]? = some rd) (rd' : Rend) (i : Nat) :
    ((s.rends.set r rd')[i]?).map (fun rd => (rd.controller, rd.aborted)) =
      if i = r then some (rd'.controller, rd'.aborted) else s.ctl i := by
  have hr := (List.getElem?_eq_some_iff.1 h).1
  rw [List.getElem?_set]
  by_cases hi : r = i
  · subst hi; simp [hr]
  · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.symm)]; rfl

/-- The entry of a call of `getAbortSignal()`. -/
theorem call_signal {s t : St} (h : Good s) (o : Option Nat) (hw : walk s.ctx = o) (ho : ∀ i, o = some i → s.ctl i ≠ none)
    (ht : s.abortSignal.2 = t) : Good { t with log := t.log ++ [.call .getAbortSignal o s.abortSignal.1 (t.abortedOf s.abortSignal.1)] } ∧
      t.ctx = s.ctx ∧ (∀ i, s.ctl i ≠ none → t.ctl i ≠ none) ∧ t.log = s.log := by
  subst ht
  unfold St.abortSignal
  rw [hw]
  -- a new signal is not in the log, and is no controller
  have hnew : ∀ o' b', Ev.call .getAbortSignal o' (.ok (.signal s.signals.length)) b' ∉ s.log := by
    intro o' b' hm
    obtain ⟨n, h1, h2⟩ := h.now _ hm
    cases h1
    cases o' with
    | none => have := (List.getElem?_eq_some_iff.1 h2.1).1; omega
    | some i =>
      obtain ⟨a, h2⟩ := h2
      have := (List.getElem?_eq_some_iff.1 (h.ctrl _ _ _ h2)).1; omega
  have hnc : ∀ i a, s.ctl i ≠ some (some s.signals.length, a) := fun i a hi => by
    have := (List.getElem?_eq_some_iff.1 (h.ctrl _ _ _ hi)).1; omega
  -- what the log says about older signals stays true
  cases o with
  | none =>
    have hg : Good { s with signals := s.signals ++ [false] } := by
      refine ⟨h.jobs, fun i n a hi => getElem?_push (h.ctrl i n a hi), h.inj, h.over, h.lt, fun e he => ?_, h.past⟩
      have := h.now e he
      revert this
      unfold Now
      split <;> try exact id
      rintro ⟨n, h1, h2⟩
      refine ⟨n, h1, ?_⟩
      split at h2
      · exact h2
      · exact ⟨getElem?_push h2.1, h2.2⟩
    refine ⟨hg.push _ ⟨_, rfl, by simp, hnc⟩ ⟨fun o' b' hm => absurd hm (hnew o' b'), ?_⟩ (by simp), rfl, fun _ h => h, rfl⟩
    simp [St.abortedOf]
  | some i =>
    obtain ⟨rd, hrd⟩ : ∃ rd, s.rends[i]? = some rd := by
      have := ho i rfl
      cases hr : s.rends[i]? with
      | none => simp [St.ctl, hr] at this
      | some rd => exact ⟨rd, rfl⟩
    have hci : s.ctl i = some (rd.controller, rd.aborted) := by simp [St.ctl, hrd]
    simp only [St.rendSignal, hrd]
    cases hc : rd.controller with
    | some n =>
      rw [hc] at hci
      have hsn := h.ctrl i n _ hci
      have hset : (if rd.aborted then { s with signals := s.signals.set n true } else s) = s := by
        split
        · rename_i ha
          rw [ha] at hsn
          have : s.signals.set n true = s.signals := by
            apply List.ext_getElem?
            intro k
            rw [List.getElem?_set]
            split
            · rename_i hk; subst hk; rw [hsn]; simp [(List.getElem?_eq_some_iff.1 hsn).1]
            · rfl
          rw [this]
        · rfl
      simp only [hset]
      refine ⟨h.push _ ⟨n, rfl, _, hci⟩ ⟨fun o' b' hm => ?_, ?_⟩ (by simp), trivial, fun _ h => h, trivial⟩
      · obtain ⟨n', h1, h2⟩ := h.now _ hm
        cases h1
        cases o' with
        | none => exact absurd hci (h2.2 _ _)
        | some i' =>
          obtain ⟨a, h2⟩ := h2
          exact ⟨i, rfl, by rw [h.inj _ _ _ _ _ h2 hci]⟩
      · simp only [St.abortedOf, hsn, Option.getD_some]; exact h.over _ _ _ hci
    | none =>
      rw [hc] at hci
      have hctl : ∀ k, St.ctl { s with signals := s.signals ++ [rd.aborted], rends := s.rends.set i { rd with controller := some s.signals.length } } k =
          if k = i then some (some s.signals.length, rd.aborted) else s.ctl k := fun k => ctl_set s hrd _ k
      have hg : Good { s with signals := s.signals ++ [rd.aborted], rends := s.rends.set i { rd with controller := some s.signals.length } } := by
        refine ⟨fun j hj => ⟨(h.jobs j hj).1, fun k hk => ?_⟩, fun k n a hk => ?_, fun k k' n a a' hk hk' => ?_, fun k c a hk => ?_,
          fun k hk => ?_, fun e he => ?_, h.past⟩
        · rw [hctl]; split
          · simp
          · exact (h.jobs j hj).2 k hk
        · rw [hctl] at hk; split at hk
          · cases hk; simp
          · exact getElem?_push (h.ctrl _ _ _ hk)
        · rw [hctl] at hk hk'; split at hk <;> split at hk'
          · simp_all
          · cases hk; exact absurd hk' (hnc _ _)
          · cases hk'; exact absurd hk (hnc _ _)
          · exact h.inj _ _ _ _ _ hk hk'
        · rw [hctl] at hk; split at hk
          · rename_i e; subst e; cases hk; exact h.over _ _ _ hci
          · exact h.over _ _ _ hk
        · rw [hctl]; split
          · simp
          · exact h.lt k hk
        · have := h.now e he
          revert this
          unfold Now
          split <;> try exact id
          rintro ⟨n, h1, h2⟩
          refine ⟨n, h1, ?_⟩
          split at h2
          · rename_i k
            obtain ⟨a, h2⟩ := h2
            refine ⟨a, ?_⟩
            rw [hctl, ite_eq_right]
            · exact h2
            · rintro rfl; rw [hci] at h2; cases h2
          · refine ⟨getElem?_push h2.1, fun k a hk => ?_⟩
            rw [hctl] at hk; split at hk
            · cases hk; have := (List.getElem?_eq_some_iff.1 h2.1).1; omega
            · exact h2.2 _ _ hk
      refine ⟨hg.push _ ⟨_, rfl, _, by rw [hctl, ite_eq_left rfl]⟩ ⟨fun o' b' hm => absurd hm (hnew o' b'), ?_⟩ (by simp), rfl, fun k hk => ?_, rfl⟩
      · simp only [St.abortedOf, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact h.over _ _ _ hci
      · rw [hctl]; split
        · simp
        · exact hk

/-- The end of a rendering. -/
theorem abort_good {s : St} (h : Good s) (r : Nat) :
    Good (s.abort r) ∧ (∀ i, s.ctl i ≠ none → (s.abort r).ctl i ≠ none) ∧ (∃ l, (s.abort r).log = s.log ++ l) ∧ (s.abort r).ctx = s.ctx := by
  unfold St.abort
  split
  · exact ⟨h, fun _ h => h, ⟨[], by simp⟩, rfl⟩
  · rename_i rd hrd
    split
    · exact ⟨h, fun _ h => h, ⟨[], by simp⟩, rfl⟩
    · rename_i ha
      have ha : rd.aborted = false := by simpa using ha
      have hci : s.ctl r = some (rd.controller, false) := by simp [St.ctl, hrd, ha]
      generalize hsg : abortController rd.controller s.signals = sg
      have hsig : ∀ n, sg[n]? = if rd.controller = some n then some true else s.signals[n]? := by
        intro n
        subst hsg
        cases hc : rd.controller with
        | none => simp [abortController]
        | some m =>
          rw [hc] at hci
          have := (List.getElem?_eq_some_iff.1 (h.ctrl _ _ _ hci)).1
          simp only [abortController, List.getElem?_set, Option.some.injEq]
          split
          · rename_i e; subst e; simp
          · rfl
      have hctl : ∀ (lg : List Ev) k, St.ctl { s with rends := s.rends.set r { rd with aborted := true }, signals := sg, log := lg } k =
          if k = r then some (rd.controller, true) else s.ctl k := fun _ k => ctl_set s hrd _ k
      refine ⟨⟨fun j hj => ⟨(h.jobs j hj).1, fun k hk => ?_⟩, fun k n a hk => ?_, fun k k' n a a' hk hk' => ?_, fun k c a hk => ?_,
        fun k hk => ?_, fun e he => ?_, fun l1 e l2 hl => ?_⟩, fun k hk => ?_, ⟨_, rfl⟩, rfl⟩
      · rw [hctl]; split
        · simp
        · exact (h.jobs j hj).2 k hk
      · rw [hctl] at hk
        show sg[n]? = _
        rw [hsig]
        split at hk
        · simp only [Option.some.injEq, Prod.mk.injEq] at hk; simp [hk.1, ← hk.2]
        · rename_i hkr
          rw [ite_eq_right]
          · exact h.ctrl _ _ _ hk
          · intro hc; rw [hc] at hci; exact hkr (h.inj _ _ _ _ _ hk hci)
      · rw [hctl] at hk hk'
        have key : ∀ k a, (if k = r then some (rd.controller, true) else s.ctl k) = some (some n, a) → ∃ a, s.ctl k = some (some n, a) := by
          intro k a hk
          by_cases e : k = r
          · rw [ite_eq_left e] at hk
            simp only [Option.some.injEq, Prod.mk.injEq] at hk
            exact ⟨false, by rw [e, hci, hk.1]⟩
          · rw [ite_eq_right e] at hk
            exact ⟨_, hk⟩
        obtain ⟨b, hb⟩ := key _ _ hk
        obtain ⟨b', hb'⟩ := key _ _ hk'
        exact h.inj _ _ _ _ _ hb hb'
      · rw [hctl] at hk
        simp only [List.mem_append, List.mem_singleton, Ev.ended.injEq]
        split at hk
        · simp only [Option.some.injEq, Prod.mk.injEq] at hk; rename_i e; simp [← hk.2, e]
        · rename_i hkr; simp only [hkr, or_false]; exact h.over _ _ _ hk
      · rw [hctl]
        split
        · simp
        · rename_i hkr
          simp only [List.mem_append, List.mem_singleton, Ev.ended.injEq, hkr, or_false] at hk
          exact h.lt k hk
      · rcases List.mem_append.1 he with he | he
        · have := h.now e he
          revert this
          unfold Now
          split <;> try exact id
          rintro ⟨n, h1, h2⟩
          refine ⟨n, h1, ?_⟩
          split at h2
          · rename_i k
            obtain ⟨a, h2⟩ := h2
            rw [hctl]
            split
            · rename_i e; subst e; rw [hci] at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h2; exact ⟨true, by rw [h2.1]⟩
            · exact ⟨a, h2⟩
          · refine ⟨?_, fun k a hk => ?_⟩
            · show sg[n]? = _
              rw [hsig, ite_eq_right]
              · exact h2.1
              · intro hc; rw [hc] at hci; exact h2.2 _ _ hci
            · rw [hctl] at hk
              split at hk
              · simp only [Option.some.injEq, Prod.mk.injEq] at hk; exact h2.2 r false (by rw [hci, hk.1])
              · exact h2.2 _ _ hk
        · rw [List.mem_singleton.1 he]; trivial
      · rcases snoc_split hl with ⟨rfl, rfl⟩ | ⟨l3, hl⟩
        · trivial
        · exact h.past _ _ _ hl
      · rw [hctl]; split
        · simp
        · exact hk

/-- A new rendering. -/
theorem open_good {s : St} (h : Good s) (rd : Rend) (hc : rd.controller = none) (ha : rd.aborted = false) :
    Good { s with rends := s.rends ++ [rd] } ∧ ∀ i, St.ctl { s with rends := s.rends ++ [rd] } i =
      if i = s.rends.length then some (none, false) else s.ctl i := by
  have hctl : ∀ i, St.ctl { s with rends := s.rends ++ [rd] } i = if i = s.rends.length then some (none, false) else s.ctl i := by
    intro i
    simp only [St.ctl, List.getElem?_append]
    split
    · rw [ite_eq_right (by omega)]
    · split
      · rename_i e; subst e; simp [hc, ha]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  refine ⟨⟨fun j hj => ⟨(h.jobs j hj).1, fun k hk => ?_⟩, fun k n a hk => ?_, fun k k' n a a' hk hk' => ?_, fun k c a hk => ?_,
    fun k hk => ?_, fun e he => ?_, h.past⟩, hctl⟩
  · rw [hctl]; split
    · simp
    · exact (h.jobs j hj).2 k hk
  · rw [hctl] at hk; split at hk
    · cases hk
    · exact h.ctrl _ _ _ hk
  · rw [hctl] at hk hk'; split at hk <;> split at hk'
    · cases hk
    · cases hk
    · cases hk'
    · exact h.inj _ _ _ _ _ hk hk'
  · rw [hctl] at hk; split at hk
    · rename_i e; subst e; cases hk
      simp only [Bool.false_eq_true, false_iff]
      exact fun hm => h.lt _ hm (ctl_new s)
    · exact h.over _ _ _ hk
  · rw [hctl]; split
    · simp
    · exact h.lt k hk
  · have := h.now e he
    revert this
    unfold Now
    split <;> try exact id
    rintro ⟨n, h1, h2⟩
    refine ⟨n, h1, ?_⟩
    split at h2
    · rename_i k
      obtain ⟨a, h2⟩ := h2
      refine ⟨a, ?_⟩
      rw [hctl, ite_eq_right]
      · exact h2
      · rintro rfl; rw [ctl_new] at h2; cases h2
    · refine ⟨h2.1, fun k a hk => ?_⟩
      rw [hctl] at hk; split at hk
      · cases hk
      · exact h2.2 _ _ hk

theorem fail_same (s : St) (o : Option Nat) (e : Val) :
    (s.fail o e).ctl = s.ctl ∧ (s.fail o e).signals = s.signals ∧ (s.fail o e).log = s.log ∧ (s.fail o e).promises = s.promises ∧
      (s.fail o e).jobs = s.jobs ∧ (s.fail o e).ctx = s.ctx := by
  unfold St.fail
  split
  · simp
  · rename_i r
    split
    · simp
    · rename_i rd hrd
      refine ⟨funext fun i => ?_, rfl, rfl, rfl, rfl, rfl⟩
      refine (ctl_set s hrd _ i).trans ?_
      split
      · rename_i e; subst e; simp [St.ctl, hrd]
      · rfl

theorem fail_good {s : St} (h : Good s) (o : Option Nat) (e : Val) : Good (s.fail o e) := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := fail_same s o e
  exact h.congr h1 h2 h3 (fun p r hp => by rw [h4]; exact hp) (fun j hj => .inl (h5 ▸ hj))

/-- Boundaries that were reached in a context of `o`. -/
theorem guard_good {s : St} (h : Good s) (k : Nat) (o : Option Nat) (hs : List Handler) (hh : ∀ h ∈ hs, walk h.ctx = o) :
    Good (s.guard k o hs) := by
  refine h.congr rfl rfl rfl (fun _ _ h => h) (fun j hj => ?_)
  rcases List.mem_append.1 hj with hj | hj
  · exact .inl (List.mem_of_mem_take hj)
  · obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
    have hj' := List.mem_of_mem_drop hj'
    split
    · rename_i ho
      have := h.jobs j' hj'
      refine .inr ⟨⟨this.1.1, fun h hm => ?_⟩, this.2⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact this.1.2 h hm
      · exact (hh h hm).trans ho.symm
    · exact .inl hj'

/-- An exception of waiting work, with or without a boundary around it. -/
theorem failJob_good {s : St} (h : Good s) (o : Option Nat) (hs : List Handler) (e : Val) (hh : ∀ h ∈ hs, walk h.ctx = o)
    (ho : ∀ i, o = some i → s.ctl i ≠ none) :
    Good (s.failJob o hs e) ∧ (s.failJob o hs e).ctl = s.ctl ∧ (s.failJob o hs e).log = s.log ∧ (s.failJob o hs e).ctx = s.ctx := by
  unfold St.failJob
  split
  · cases hs with
    | nil =>
      obtain ⟨h1, _, h3, _, _, h6⟩ := fail_same s o e
      exact ⟨fail_good h o e, h1, h3, h6⟩
    | cons b hs =>
      refine ⟨h.congr rfl rfl rfl (fun _ _ hp => getElem?_push hp) (fun j hj => ?_), rfl, rfl, rfl⟩
      rcases List.mem_append.1 hj with hj | hj
      · exact .inl hj
      · rw [List.mem_singleton.1 hj]
        exact .inr ⟨⟨hh b (by simp), fun h hm => hh h (by simp [hm])⟩, ho⟩
  · exact ⟨h, rfl, rfl, rfl⟩

theorem settle_good {s : St} (h : Good s) (p : Nat) (r : Res) :
    Good (s.settle p r) ∧ (s.settle p r).ctl = s.ctl ∧ (s.settle p r).log = s.log ∧ (s.settle p r).ctx = s.ctx := by
  unfold St.settle
  split
  · rename_i hp
    refine ⟨h.congr rfl rfl rfl (fun q r' hq => ?_) (fun j hj => .inl hj), rfl, rfl, rfl⟩
    show (s.promises.set p (some r))[q]? = _
    rw [List.getElem?_set_ne]
    · exact hq
    · rintro rfl; rw [hp] at hq; cases hq
  · exact ⟨h, rfl, rfl, rfl⟩

theorem assign?_same (s : St) (x : Option Nat) (v : Val) :
    (s.assign? x v).ctx = s.ctx ∧ (Good s → Good (s.assign? x v)) ∧ (s.assign? x v).ctl = s.ctl ∧ (s.assign? x v).log = s.log := by
  cases x with
  | none => exact ⟨rfl, id, rfl, rfl⟩
  | some x => exact ⟨rfl, fun h => h.congr rfl rfl rfl (fun _ _ h => h) (fun _ h => .inl h), rfl, rfl⟩

/-- A change of the current context and of variables only. -/
theorem Good.local {s : St} (h : Good s) (c : Ctx) (vars : Nat → Val) : Good { s with ctx := c, vars } :=
  h.congr rfl rfl rfl (fun _ _ h => h) (fun _ h => .inl h)

theorem Post.refl {o : Option Nat} {s : St} (h : Good s) (hw : walk s.ctx = o) : Post o s s :=
  ⟨h, hw, fun _ h => h, [], by simp⟩

theorem andThen_post {o : Option Nat} {s : St} {q : Res × St} {k : Val → St → Res × St} (h : Post o s q.2)
    (hk : ∀ v, Post o q.2 (k v q.2).2) : Post o s (andThen q k).2 := by
  unfold andThen
  split
  · exact h.trans (hk _)
  · exact h

theorem call_post {o : Option Nat} {s t : St} {e : Ev} (h : Post o s t) (hn : Now t e) (hp : Past t.log e) (he : ∀ i, e ≠ .ended i) :
    Post o s { t with log := t.log ++ [e] } :=
  ⟨h.good.push e hn hp he, h.ctx, h.mono, by obtain ⟨l, h⟩ := h.log; exact ⟨l ++ [e], by simp [h]⟩⟩

/-- A call of `tick()` or `settled()`. -/
theorem promise_post {o : Option Nat} {s : St} (h : Good s) (hw : walk s.ctx = o) (v : Res) (js : List (Option Res)) :
    Post o s { s with promises := s.promises ++ some v :: js } :=
  ⟨h.congr rfl rfl rfl (fun _ _ hp => getElem?_push hp) (fun _ h => .inl h), hw, fun _ h => h, [], by simp⟩

theorem toPromise_post {o : Option Nat} {s : St} (h : Good s) (hw : walk s.ctx = o) (v : Val) : Post o s (s.toPromise v).2 := by
  unfold St.toPromise
  split
  · exact .refl h hw
  · exact promise_post h hw _ []

/-- **The owner is found**: evaluating code of `o` keeps the invariant, and the walk through the current contexts finds `o`
    after it, also when it ends with an exception. -/
theorem eval_good (I : Impl) : ∀ (e : Exp) (o : Option Nat) (s : St), Good s → walk s.ctx = o → (∀ i, o = some i → s.ctl i ≠ none) →
    Post o s (e.eval I o s).2 := by
  intro e
  induction e with
  | lit v => intro o s h hw _; exact .refl h hw
  | var x => intro o s h hw _; exact .refl h hw
  | set x e ih =>
    intro o s h hw ho
    have h1 := ih o s h hw ho
    exact andThen_post h1 fun v => ⟨h1.good.local _ _, h1.ctx, fun _ h => h, [], by simp [St.assign]⟩
  | seq a b iha ihb =>
    intro o s h hw ho
    have h1 := iha o s h hw ho
    exact andThen_post h1 fun v => ihb o _ h1.good h1.ctx fun i hi => h1.mono i (ho i hi)
  | add a b iha ihb =>
    intro o s h hw ho
    have h1 := iha o s h hw ho
    refine andThen_post h1 fun v => ?_
    have h2 := ihb o _ h1.good h1.ctx fun i hi => h1.mono i (ho i hi)
    exact andThen_post h2 fun w => .refl h2.good h2.ctx
  | say e ih =>
    intro o s h hw ho
    have h1 := ih o s h hw ho
    exact andThen_post h1 fun v => call_post (.refl h1.good h1.ctx) trivial trivial (by simp)
  | aborted e ih =>
    intro o s h hw ho
    have h1 := ih o s h hw ho
    exact andThen_post h1 fun v => .refl h1.good h1.ctx
  | throw e ih =>
    intro o s h hw ho
    have h1 := ih o s h hw ho
    exact andThen_post h1 fun v => .refl h1.good h1.ctx
  | tryCatch a x b iha ihb =>
    intro o s h hw ho
    have h1 := iha o s h hw ho
    simp only [Exp.eval]
    split
    · exact h1
    · rename_i e _
      have h2 : Post o s ((a.eval I o s).2.assign x e) := ⟨h1.good.local _ _, h1.ctx, h1.mono, h1.log⟩
      exact h2.trans (ihb o _ h2.good h2.ctx fun i hi => h2.mono i (ho i hi))
  | flushSync => intro o s h hw _; exact call_post (.refl h hw) rfl trivial (by simp)
  | flushSyncWith fn ih =>
    intro o s h hw ho
    simp only [Exp.eval]
    split
    · exact ih o s h hw ho
    · exact .refl h hw
  | untrack fn ih => intro o s h hw ho; exact call_post (ih o s h hw ho) trivial trivial (by simp)
  | tick => intro o s h hw _; exact call_post (promise_post h hw _ []) ⟨_, rfl, by simp [Fn.invoke, exports, Body.run]⟩ trivial (by simp)
  | settled => intro o s h hw _; exact call_post (promise_post h hw _ []) ⟨_, rfl, by simp [Fn.invoke, exports, Body.run]⟩ trivial (by simp)
  | getAbortSignal =>
    intro o s h hw ho
    obtain ⟨h1, h2, h3, h4⟩ := call_signal h o hw ho rfl
    refine ⟨h1, ?_, h3, [.call .getAbortSignal o s.abortSignal.1 (s.abortSignal.2.abortedOf s.abortSignal.1)], ?_⟩
    · show walk s.abortSignal.2.ctx = o
      rw [h2]; exact hw
    · show s.abortSignal.2.log ++ _ = _
      rw [h4]; rfl
  | comp body ih =>
    intro o s h hw ho
    cases o with
    | none => exact .refl h hw
    | some r =>
      have h1 := ih (some r) { s with ctx := some r :: none :: s.ctx } (h.local _ _) rfl ho
      have h2 : Post (some r) s (body.eval I (some r) { s with ctx := some r :: none :: s.ctx }).2 := ⟨h1.good, h1.ctx, h1.mono, h1.log⟩
      exact andThen_post h2 fun v => ⟨h1.good.local _ _, hw, fun _ h => h, [], by simp⟩
  | boundary body x failed ihb ihf =>
    intro o s h hw ho
    cases o with
    | none => exact .refl h hw
    | some r =>
      have h1 := ihb (some r) { s with ctx := some r :: s.ctx, boundaries := s.boundaries + 1 }
        (h.congr rfl rfl rfl (fun _ _ h => h) (fun _ h => .inl h)) rfl ho
      simp only [Exp.eval]
      generalize body.eval I (some r) { s with ctx := some r :: s.ctx, boundaries := s.boundaries + 1 } = q at h1 ⊢
      have hg : Good (St.guard { q.2 with ctx := s.ctx } s.jobs.length (some r) [⟨s.boundaries, s.ctx, x, failed⟩]) :=
        guard_good (h1.good.local _ _) _ _ _ (by intro h hm; rw [List.mem_singleton.1 hm]; exact hw)
      split
      · exact ⟨hg, hw, h1.mono, h1.log⟩
      · rename_i e _
        have h2 : Post (some r) s (St.assign { St.guard { q.2 with ctx := s.ctx } s.jobs.length (some r) [⟨s.boundaries, s.ctx, x, failed⟩] with
            replaced := s.boundaries :: q.2.replaced } x e) :=
          ⟨hg.congr rfl rfl rfl (fun _ _ h => h) (fun _ h => .inl h), hw, h1.mono, h1.log⟩
        exact h2.trans (ihf (some r) _ h2.good h2.ctx fun i hi => h2.mono i (ho i hi))
  | render body destroy ih ihd =>
    intro o s h hw ho
    obtain ⟨h0, hctl⟩ := open_good h {} rfl rfl
    have h1 := ih (some s.rends.length) { s with rends := s.rends ++ [{}], ctx := [some s.rends.length] } (h0.local _ _) rfl
      (fun i hi => by cases hi; exact (hctl _).symm ▸ by simp)
    simp only [Exp.eval]
    generalize body.eval I (some s.rends.length) { s with rends := s.rends ++ [{}], ctx := [some s.rends.length] } = q at h1 ⊢
    have h0 : Post o s { q.2 with ctx := s.ctx } := by
      refine ⟨h1.good.local _ _, hw, fun i hi => h1.mono i ?_, h1.log⟩
      show St.ctl { s with rends := s.rends ++ [{}] } i ≠ none
      rw [hctl]; split
      · simp
      · exact hi
    have h2 := h0.trans (ihd o _ h0.good hw fun i hi => h0.mono i (ho i hi))
    obtain ⟨h3, h4, h5, h6⟩ := abort_good h2.good s.rends.length
    exact h2.trans ⟨h3, by rw [h6]; exact h2.ctx, h4, h5⟩
  | start body destroy _ _ =>
    intro o s h hw ho
    obtain ⟨h0, hctl⟩ := open_good h { result := some s.promises.length, destroy } rfl rfl
    refine ⟨h0.congr rfl rfl rfl (fun _ _ hp => getElem?_push hp) (fun j hj => ?_), hw, fun i hi => ?_, [], by simp [Exp.eval]⟩
    · rcases List.mem_append.1 hj with hj | hj
      · exact .inl hj
      · rw [List.mem_singleton.1 hj]
        exact .inr ⟨⟨rfl, by simp⟩, fun i hi => by cases hi; rw [hctl]; simp⟩
    · show St.ctl { s with rends := s.rends ++ [{ result := some s.promises.length, destroy }] } i ≠ none
      rw [hctl]; split
      · simp
      · exact hi
  | react inside e x body ihe _ =>
    intro o s h hw ho
    have h1 := ihe o s h hw ho
    refine andThen_post h1 fun v => ?_
    have h2 := toPromise_post h1.good h1.ctx v
    refine ⟨h2.good.congr rfl rfl rfl (fun _ _ h => h) (fun j hj => ?_), h2.ctx, h2.mono, h2.log⟩
    rcases List.mem_append.1 hj with hj | hj
    · exact .inl hj
    · rw [List.mem_singleton.1 hj]
      cases inside with
      | false => exact .inr ⟨⟨rfl, by simp⟩, by simp⟩
      | true => exact .inr ⟨⟨h2.ctx, by simp⟩, fun i hi => h2.mono i (h1.mono i (ho i hi))⟩

theorem step_good (I : Impl) {s : St} (h : Good s) (hw : walk s.ctx = none) (i : In) : Post none s (step I s i) := by
  cases i with
  | code e => exact eval_good I e none s h hw (by simp)
  | settle p r =>
    obtain ⟨h1, h2, h3, h4⟩ := settle_good h p r
    exact ⟨h1, by rw [step, h4]; exact hw, by rw [step, h2]; exact fun _ h => h, [], by simp [step, h3]⟩
  | finish r =>
    have abort : ∀ {t}, Post none s t → Post none s (t.abort r) := by
      intro t ht
      obtain ⟨h1, h2, h3, h4⟩ := abort_good ht.good r
      exact ht.trans ⟨h1, by rw [h4]; exact ht.ctx, h2, h3⟩
    have settle : ∀ {t} p v, Post none s t → Post none s (t.settle p v) := by
      intro t p v ht
      obtain ⟨h1, h2, h3, h4⟩ := settle_good ht.good p v
      exact ht.trans ⟨h1, by rw [h4]; exact ht.ctx, by rw [h2]; exact fun _ h => h, [], by simp [h3]⟩
    have destroy : ∀ {t} (e : Exp), Post none s t → Post none s (e.eval I none t).2 := fun e ht =>
      ht.trans (eval_good I e none _ ht.good ht.ctx (by simp))
    have start : Post none s s := .refl h hw
    simp only [step, St.finish]
    split
    · exact .refl h hw
    · split
      · exact start
      · split
        · exact start
        · exact settle _ _ (destroy _ (abort start))
        · split
          · exact start
          · exact settle _ _ (abort (destroy _ start))
  | job k =>
    simp only [step, St.runJob]
    split
    · exact .refl h hw
    · rename_i j hj
      have hj := h.jobs j (List.mem_of_getElem? hj)
      split
      · rename_i v _
        unfold St.goOn
        have hg : Good { s with jobs := s.jobs.eraseIdx k, ctx := j.ctx } :=
          h.congr rfl rfl rfl (fun _ _ h => h) (fun j hj => .inl (List.mem_of_mem_eraseIdx hj))
        obtain ⟨a1, a2, a3, a4⟩ := assign?_same { s with jobs := s.jobs.eraseIdx k, ctx := j.ctx } j.x v
        have h1 := eval_good I j.body j.owner _ (a2 hg) (by rw [a1]; exact hj.1.1) (by rw [a3]; exact hj.2)
        have h2 : Post none s { (j.body.eval I j.owner ({ s with jobs := s.jobs.eraseIdx k, ctx := j.ctx }.assign? j.x v)).2 with ctx := s.ctx } :=
          ⟨h1.good.local _ _, hw, by have := h1.mono; rw [a3] at this; exact this, by have := h1.log; rw [a4] at this; exact this⟩
        have h3 : Post none s (St.guard { (j.body.eval I j.owner ({ s with jobs := s.jobs.eraseIdx k, ctx := j.ctx }.assign? j.x v)).2 with
            ctx := s.ctx } (s.jobs.eraseIdx k).length j.owner j.handlers) :=
          ⟨guard_good h2.good _ _ _ hj.1.2, hw, h2.mono, h2.log⟩
        show Post none s (match (j.body.eval I j.owner ({ s with jobs := s.jobs.eraseIdx k, ctx := j.ctx }.assign? j.x v)).1 with
          | .ok _ => _
          | .error e => _)
        split
        · exact h3
        · rename_i e _
          obtain ⟨f1, f2, f3, f4⟩ := failJob_good h3.good j.owner j.handlers e hj.1.2 fun i hi => h3.mono i (hj.2 i hi)
          exact ⟨f1, by rw [f4]; exact hw, by rw [f2]; exact h3.mono, by rw [f3]; exact h3.log⟩
      · rename_i e _
        have hg : Good { s with jobs := s.jobs.eraseIdx k } :=
          h.congr rfl rfl rfl (fun _ _ h => h) (fun j hj => .inl (List.mem_of_mem_eraseIdx hj))
        obtain ⟨f1, f2, f3, f4⟩ := failJob_good hg j.owner j.handlers e hj.1.2 hj.2
        exact ⟨f1, by rw [f4]; exact hw, by rw [f2]; exact fun _ h => h, [], by rw [f3]; simp⟩
      · exact .refl h hw

theorem steps_good (I : Impl) : ∀ (is : List In) {s : St}, Good s → walk s.ctx = none → Post none s (is.foldl (step I) s)
  | [], _, h, hw => .refl h hw
  | i :: is, _, h, hw => by
    have h1 := step_good I h hw i
    exact h1.trans (steps_good I is h1.good h1.ctx)

theorem init_good (n : Nat) : Good { promises := List.replicate n none } :=
  ⟨by simp, by simp [St.ctl], by simp [St.ctl], by simp [St.ctl], by simp, by simp, by simp⟩

/-- The invariant holds in every state of the server. -/
theorem run_good (I : Impl) (n : Nat) (is : List In) : Good (run I n is) := (steps_good I is (init_good n) rfl).good

theorem run_ctx (I : Impl) (n : Nat) (is : List In) : walk (run I n is).ctx = none := (steps_good I is (init_good n) rfl).ctx

theorem run_append (I : Impl) (n : Nat) (is js : List In) : run I n (is ++ js) = js.foldl (step I) (run I n is) := by
  simp [run, List.foldl_append]

/-- The log only grows. -/
theorem log_grows (I : Impl) (n : Nat) (is js : List In) : ∃ l, (run I n (is ++ js)).log = (run I n is).log ++ l := by
  rw [run_append]; exact (steps_good I js (run_good I n is) (run_ctx I n is)).log

end SvelteSSR.Pkg07Reactivity10
