/-
  Annex D.1, package 06-props-09: how often the label of a traced function is evaluated (inspect.trace.label,
  inspect.trace.production).

  Every call of a traced function has a number, and `S.tl` records the calls, the ends of their bodies and the
  evaluations of their labels. `Counts` says, for the calls that a part of a program makes, that the body of each call
  ends once, and that its label is evaluated once if the body completed normally and the program runs in development
  mode on the client, and never otherwise. It holds for every program, flush, destruction and history, so also for
  calls inside labels, effects, teardown functions and microtasks.

  Clause references: sec-inspect-trace-runtime.
-/
import SvelteReactivity.Pkg06Props09Life

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg06Props09

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg06Props08

variable {P : Type} [DecidableEq P]

/-- The number of the call to which an event belongs. -/
def TEv.num : TEv → Nat
  | .call c => c
  | .body c _ => c
  | .label c => c
  | .out c => c

/-- What the events `l` of the calls with the numbers from `lo` to below `hi` say: see the header. -/
structure Counts (live : Bool) (lo hi : Nat) (l : List TEv) : Prop where
  num : ∀ e ∈ l, lo ≤ e.num ∧ e.num < hi
  ends : ∀ c, lo ≤ c → c < hi → l.count (.call c) = 1 ∧ l.count (.body c true) + l.count (.body c false) = 1
  label : ∀ c, l.count (.label c) = if live then l.count (.body c true) else 0
  out : ∀ c, l.count (.out c) ≤ l.count (.label c)

theorem count_out {l : List TEv} {lo hi : Nat} (h : ∀ e ∈ l, lo ≤ e.num ∧ e.num < hi) {e : TEv} (he : ¬ (lo ≤ e.num ∧ e.num < hi)) :
    l.count e = 0 := List.count_eq_zero.mpr fun hm => he (h e hm)

theorem Counts.nil (live : Bool) (n : Nat) : Counts live n n [] :=
  ⟨by simp, fun c h1 h2 => absurd h1 (Nat.not_le.mpr h2), by simp, by simp⟩

theorem Counts.append {live : Bool} {a b c : Nat} {l1 l2 : List TEv} (h1 : Counts live a b l1) (h2 : Counts live b c l2) (hab : a ≤ b) (hbc : b ≤ c) :
    Counts live a c (l1 ++ l2) := by
  refine ⟨fun e he => ?_, fun x hx hx' => ?_, fun x => ?_, fun x => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · have := h1.num e he; omega
    · have := h2.num e he; omega
  · simp only [List.count_append]
    by_cases hb : x < b
    · have h := h1.ends x hx hb
      have z : ∀ e : TEv, e.num = x → l2.count e = 0 := fun e he => count_out h2.num (by omega)
      rw [z (.call x) rfl, z (.body x true) rfl, z (.body x false) rfl]
      omega
    · have h := h2.ends x (by omega) hx'
      have z : ∀ e : TEv, e.num = x → l1.count e = 0 := fun e he => count_out h1.num (by omega)
      rw [z (.call x) rfl, z (.body x true) rfl, z (.body x false) rfl]
      omega
  · simp only [List.count_append, h1.label x, h2.label x]
    split <;> rfl
  · simp only [List.count_append]
    have := h1.out x; have := h2.out x; omega

/-- What every part of a program does to the calls of traced functions: see the header. -/
def Calls (E : U P) (s s' : S P) : Prop :=
  s.calls ≤ s'.calls ∧ ∃ l, s'.tl = s.tl ++ l ∧ Counts E.mode.live s.calls s'.calls l

theorem Calls.refl (E : U P) (s : S P) : Calls E s s := ⟨Nat.le_refl _, [], by simp, Counts.nil _ _⟩

theorem Calls.trans {E : U P} {a b c : S P} (h1 : Calls E a b) (h2 : Calls E b c) : Calls E a c := by
  obtain ⟨n1, l1, t1, k1⟩ := h1
  obtain ⟨n2, l2, t2, k2⟩ := h2
  exact ⟨Nat.le_trans n1 n2, l1 ++ l2, by rw [t2, t1, List.append_assoc], k1.append k2 n1 n2⟩

/-- A step that calls no traced function. -/
theorem Calls.same {E : U P} {s s' : S P} (hc : s'.calls = s.calls) (ht : s'.tl = s.tl) : Calls E s s' :=
  ⟨by rw [hc]; exact Nat.le_refl _, [], by rw [ht, List.append_nil], by rw [hc]; exact Counts.nil _ _⟩

/-- One call: its number `n`, the events `lb` of the calls in its body, and, if the label is evaluated, the events
  `ll` of the calls in the label. -/
theorem Counts.one {live : Bool} {n b hi : Nat} {lb : List TEv} (h1 : Counts live (n + 1) b lb) (hb : n + 1 ≤ b) (hh : b ≤ hi) (ok : Bool)
    (r : List TEv) (hr : if (live && ok) = true then ∃ (ll : List TEv) (o : Bool), Counts live b hi ll ∧ r = .label n :: ll ++ (if o then [.out n] else [])
      else r = [] ∧ hi = b) :
    Counts live n hi (.call n :: lb ++ [.body n ok] ++ r) := by
  have z1 : ∀ e : TEv, e.num = n → lb.count e = 0 := fun e he => count_out h1.num (by omega)
  split at hr
  · rename_i hlive
    obtain ⟨rfl, rfl⟩ : live = true ∧ ok = true := by simpa using hlive
    obtain ⟨ll, o, h2, rfl⟩ := hr
    have z2 : ∀ e : TEv, e.num = n → ll.count e = 0 := fun e he => count_out h2.num (by omega)
    have h := h1.append h2 hb hh
    refine ⟨fun e he => ?_, fun c hc hc' => ?_, fun c => ?_, fun c => ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ((rfl | he) | rfl) | (rfl | he) | he
      · simp only [TEv.num]; omega
      · have := h1.num e he; omega
      · simp only [TEv.num]; omega
      · simp only [TEv.num]; omega
      · have := h2.num e he; omega
      · cases o with
        | true => simp only [↓reduceIte, List.mem_singleton] at he; subst he; simp only [TEv.num]; omega
        | false => cases he
    · by_cases hcn : c = n
      · subst hcn
        cases o <;> simp [List.count_append, z1 (.call c) rfl, z1 (.body c true) rfl, z1 (.body c false) rfl,
          z2 (.call c) rfl, z2 (.body c true) rfl, z2 (.body c false) rfl]
      · have := h.ends c (by omega) hc'
        simp only [List.count_append] at this
        have hnc : ¬ n = c := fun h => hcn h.symm
        cases o <;> simpa [List.count_append, List.count_cons, hnc] using this
    · have := h.label c
      simp only [List.count_append, ↓reduceIte] at this
      by_cases hcn : n = c
      · subst hcn
        cases o <;> simp [List.count_append, z1 (.label n) rfl, z1 (.body n true) rfl, z2 (.label n) rfl, z2 (.body n true) rfl]
      · cases o <;> simpa [List.count_append, List.count_cons, hcn] using this
    · have := h.out c
      simp only [List.count_append] at this
      by_cases hcn : n = c
      · subst hcn
        cases o <;> simp [List.count_append, z1 (.label n) rfl, z1 (.out n) rfl, z2 (.label n) rfl, z2 (.out n) rfl]
      · cases o <;> simpa [List.count_append, List.count_cons, hcn] using this
  · rename_i hlive
    obtain ⟨rfl, rfl⟩ := hr
    rw [List.append_nil]
    refine ⟨fun e he => ?_, fun c hc hc' => ?_, fun c => ?_, fun c => ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (rfl | he) | rfl
      · simp only [TEv.num]; omega
      · have := h1.num e he; omega
      · simp only [TEv.num]; omega
    · by_cases hcn : c = n
      · subst hcn
        cases ok <;> simp [List.count_append, z1 (.call c) rfl, z1 (.body c true) rfl, z1 (.body c false) rfl]
      · have hnc : ¬ n = c := fun h => hcn h.symm
        simpa [List.count_append, List.count_cons, hnc] using h1.ends c (by omega) hc'
    · have := h1.label c
      by_cases hcn : n = c
      · subst hcn
        cases live <;> cases ok <;> simp_all [List.count_append]
      · simpa [List.count_append, List.count_cons, hcn] using this
    · simpa [List.count_append, List.count_cons] using h1.out c

/-- `flushSync()` and DestroyEffect are parts of a program. -/
structure Low.Counted (E : U P) (L : Low P) : Prop where
  flush : ∀ s, Calls E s (L.flush s).2
  destroy : ∀ n c s, Calls E s (L.destroy n c s).2

theorem upd_calls (s : S P) (n : Nat) (f : Node → Node) : (s.upd n f).calls = s.calls ∧ (s.upd n f).tl = s.tl := by
  unfold S.upd; split <;> exact ⟨rfl, rfl⟩

theorem Calls.upd (E : U P) (s : S P) (n : Nat) (f : Node → Node) : Calls E s (s.upd n f) :=
  Calls.same (upd_calls s n f).1 (upd_calls s n f).2

theorem evalI_calls (E : U P) (c : Cur) (I : Inspect P) (s : S P) : Calls E s (evalI E c I s).2 := by
  unfold evalI
  split
  · exact Calls.refl E s
  · split
    · exact Calls.same rfl rfl
    · split
      · exact Calls.refl E s
      · dsimp only
        split <;> exact Calls.same rfl rfl

theorem stopAll_calls (E : U P) {L : Low P} (hL : L.Counted E) : ∀ (as : List Nat) (c : Cur) (s : S P), Calls E s (stopAll L.destroy as c s).2
  | [], _, s => Calls.refl E s
  | a :: as, c, s => by
    unfold stopAll
    have h := hL.destroy a c s
    split
    · rename_i heq; rw [heq] at h; exact h.trans (Calls.same rfl rfl)
    · rename_i heq; rw [heq] at h; exact (h.trans (Calls.same (s' := leave s _) rfl rfl)).trans (stopAll_calls E hL as c _)

theorem notify_calls (E : U P) {L : Low P} (hL : L.Counted E) (td : Bool) : ∀ (is : List Nat) (s : S P), Calls E s (notify E L td is s).2
  | [], s => Calls.refl E s
  | i :: is, s => by
    unfold notify
    split
    · exact notify_calls E hL td is s
    · split
      · rename_i x _ _
        have h1 : Calls E s { s with w := (runInsp E.C i x s.w).2 } := Calls.same rfl rfl
        split
        · exact h1
        · have h2 := h1.trans (stopAll_calls E hL (stops E i x s.w (runInsp E.C i x s.w).2.h) ⟨some (s.nodes.findIdx (fun nd => nd.kind = .insp i)), td⟩ _)
          dsimp only
          split
          · exact h2
          · exact h2.trans (notify_calls E hL td is _)
      · exact notify_calls E hL td is s

theorem opS_calls {α : Type} (E : U P) {L : Low P} (hL : L.Counted E) (m : M P α) (c : Cur) (s : S P) : Calls E s (opS E L m c s).2 := by
  unfold opS
  dsimp only
  split
  · exact Calls.same rfl rfl
  · exact (Calls.trans (b := { s with w := after E.C.E m s.w }) (Calls.same rfl rfl) (notify_calls E hL c.td _ _)).trans (Calls.same rfl rfl)

theorem runPg_calls (E : U P) {L : Low P} (hL : L.Counted E) : ∀ (p : Pg P) (c : Cur) (s : S P), Calls E s (runPg E L p c s).2 := by
  intro p
  induction p with
  | done r => exact fun c s => Calls.refl E s
  | op m k ih => exact fun c s => (opS_calls E hL m c s).trans (ih _ c _)
  | say vs k ih => exact fun c s => Calls.trans (b := { s with w := { s.w with trace := s.w.trace ++ [.say vs s.w.h] } }) (Calls.same rfl rfl) (ih c _)
  | inspect I k ih => exact fun c s => (evalI_calls E c I s).trans (ih _ c _)
  | call b k ihb ihk => exact fun c s => (ihb c s).trans (ihk _ c _)
  | traced b l k ihb ihl ihk =>
    intro c s
    obtain ⟨n1, lb, t1, k1⟩ := ihb c s.begin
    unfold runPg
    dsimp only
    split
    · rename_i hlive
      refine Calls.trans ?_ (ihk _ c _)
      obtain ⟨n2, ll, t2, k2⟩ := ihl c ((((runPg E L b c s.begin).2.log (.body s.calls (isOk (runPg E L b c s.begin).1))).log (.label s.calls)).untr true)
      generalize hx : runPg E L l c ((((runPg E L b c s.begin).2.log (.body s.calls (isOk (runPg E L b c s.begin).1))).log (.label s.calls)).untr true) = x at n2 t2 k2 ⊢
      have hc : ∀ s2 : S P, s2 = (if isOk x.1 = true then (x.2.untr ((runPg E L b c s.begin).2.log (.body s.calls (isOk (runPg E L b c s.begin).1))).w.h.untrack).log (.out s.calls)
          else x.2.untr ((runPg E L b c s.begin).2.log (.body s.calls (isOk (runPg E L b c s.begin).1))).w.h.untrack) →
          s2.calls = x.2.calls ∧ s2.tl = x.2.tl ++ (if isOk x.1 then [.out s.calls] else []) := by
        intro s2 h; subst h
        split
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, (List.append_nil _).symm⟩
      obtain ⟨c1, c2⟩ := hc _ rfl
      have n1' : s.calls + 1 ≤ (runPg E L b c s.begin).2.calls := n1
      have n2' : (runPg E L b c s.begin).2.calls ≤ x.2.calls := n2
      refine ⟨by rw [c1]; omega, .call s.calls :: lb ++ [.body s.calls (isOk (runPg E L b c s.begin).1)] ++ (.label s.calls :: ll ++ (if isOk x.1 then [.out s.calls] else [])), ?_, ?_⟩
      · have t1' : (runPg E L b c s.begin).2.tl = (s.tl ++ [.call s.calls]) ++ lb := t1
        have t2' : x.2.tl = (((runPg E L b c s.begin).2.tl ++ [.body s.calls (isOk (runPg E L b c s.begin).1)]) ++ [.label s.calls]) ++ ll := t2
        rw [c2, t2', t1']
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      · rw [c1]
        exact Counts.one k1 n1' n2' _ _ (by rw [ite_eq_left hlive]; exact ⟨ll, isOk x.1, k2, rfl⟩)
    · rename_i hlive
      refine Calls.trans ?_ (ihk _ c _)
      have n1' : s.calls + 1 ≤ (runPg E L b c s.begin).2.calls := n1
      refine ⟨Nat.le_of_succ_le n1', .call s.calls :: lb ++ [.body s.calls (isOk (runPg E L b c s.begin).1)] ++ [], ?_, ?_⟩
      · have t1' : (runPg E L b c s.begin).2.tl = (s.tl ++ [.call s.calls]) ++ lb := t1
        show (runPg E L b c s.begin).2.tl ++ [.body s.calls (isOk (runPg E L b c s.begin).1)] = _
        rw [t1']
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
      · exact Counts.one k1 n1' (Nat.le_refl _) _ _ (by rw [ite_eq_right hlive]; exact ⟨rfl, rfl⟩)
  | untracked b k ihb ihk =>
    intro c s
    unfold runPg
    refine Calls.trans ?_ (ihk _ c _)
    exact (Calls.trans (b := s.untr true) (Calls.same rfl rfl) (ihb c _)).trans (Calls.same rfl rfl)
  | scope root b k ihb ihk =>
    intro c s
    unfold runPg
    split
    · exact ihk _ c s
    · dsimp only
      have hb := (Calls.trans (E := E) (a := s) (b := (s.push ⟨if root then .root else .comp, none, false, none⟩).free) (Calls.same rfl rfl)
        (ihb ⟨some s.nodes.length, c.td⟩ _)).trans (c := leave s _) (Calls.same rfl rfl)
      split
      · exact (hb.trans (Calls.upd E _ _ _)).trans (ihk _ c _)
      · refine ((hb.trans (hL.destroy s.nodes.length c _)).trans ?_).trans (ihk _ c _)
        exact Calls.same rfl rfl
  | unowned b k ihb ihk =>
    intro c s
    unfold runPg
    refine Calls.trans ?_ (ihk _ c _)
    exact (Calls.trans (b := s.enterDer) (Calls.same rfl rfl) (ihb _ _)).trans (Calls.same rfl rfl)
  | effect b k ih =>
    intro c s
    unfold runPg
    split
    · exact ih _ c s
    · split
      · exact ih _ c s
      · exact Calls.trans (b := newEffect c b s) (Calls.same rfl rfl) (ih _ c _)
  | destroy n k ih =>
    intro c s
    unfold runPg
    split
    · exact ih _ c s
    · refine ((hL.destroy n c s).trans ?_).trans (ih _ c _)
      exact Calls.same rfl rfl
  | flush k ih =>
    intro c s
    unfold runPg
    split
    · exact ih _ c s
    · refine ((hL.flush s).trans ?_).trans (ih _ c _)
      exact Calls.same rfl rfl
  | later q k _ ihk => exact fun c s => Calls.trans (b := { s with micro := s.micro ++ [q] }) (Calls.same rfl rfl) (ihk c _)

theorem tear_calls (E : U P) {L : Low P} (hL : L.Counted E) (n : Nat) (c : Cur) (s : S P) : Calls E s (tear E L n c s).2 := by
  unfold tear
  split
  · exact Calls.refl E s
  · dsimp only
    refine Calls.trans (b := (s.setTd n none).free) ?_ ((runPg_calls E hL _ _ _).trans (Calls.same rfl rfl))
    exact (Calls.upd E s n _).trans (Calls.same rfl rfl)

theorem killAll_calls (E : U P) {L : Low P} (hL : L.Counted E) : ∀ (as : List Nat) (c : Cur) (s : S P), Calls E s (killAll L.destroy as c s).2
  | [], _, s => Calls.refl E s
  | a :: as, c, s => by
    unfold killAll
    split
    · exact (Calls.upd E s a _).trans (killAll_calls E hL as c _)
    · have h := hL.destroy a c s
      split
      · rename_i heq; rw [heq] at h; exact h
      · rename_i heq; rw [heq] at h; exact h.trans (killAll_calls E hL as c _)

theorem destroyS_calls (E : U P) {L : Low P} (hL : L.Counted E) (n : Nat) (c : Cur) (s : S P) : Calls E s (destroyS E L n c s).2 := by
  unfold destroyS
  split
  · exact Calls.refl E s
  · rename_i nd _
    split
    · exact Calls.refl E s
    · have hk := killAll_calls E hL (s.kids n) c s
      split
      · rename_i heq; rw [heq] at hk; exact hk
      · rename_i s1 heq
        rw [heq] at hk
        have ht := (hk.trans (c := { s1 with w := unlink nd.kind s1.w }) (Calls.same rfl rfl)).trans (tear_calls E hL n c { s1 with w := unlink nd.kind s1.w })
        split
        · rename_i heq2; rw [heq2] at ht; exact ht
        · rename_i heq2; rw [heq2] at ht; exact ht.trans (Calls.upd E _ _ _)

theorem runE_calls (E : U P) {L : Low P} (hL : L.Counted E) (n e : Nat) (x : Pkg06Props08.Eff P) (s : S P) : Calls E s (runE E L n e x s).2 := by
  unfold runE
  have hk := killAll_calls E hL (s.kids n) ⟨some n, false⟩ s
  split
  · rename_i heq; rw [heq] at hk; exact hk
  · rename_i s1 heq
    rw [heq] at hk
    have ht := hk.trans (tear_calls E hL n ⟨some n, false⟩ s1)
    split
    · rename_i heq2; rw [heq2] at ht; exact ht
    · rename_i s2 heq2
      rw [heq2] at ht
      split
      · exact ht
      · have h2 := (ht.trans (c := s2.enterEff e x) (Calls.same rfl rfl)).trans (runPg_calls E hL (E.B x.body) ⟨some n, false⟩ _)
        have hq : ∀ (d : Bool) (s' : S P), Calls E s' (commitEff s2 e x d s') := fun _ _ => Calls.same rfl rfl
        have h3 := fun (d : Bool) (t : Option Nat) => (h2.trans (hq d _)).trans (Calls.upd E _ n (fun nd => { nd with td := t }))
        dsimp only
        split
        · exact (h3 _ _).trans (tear_calls E hL n _ _)
        · exact h3 _ _

theorem pass_calls (E : U P) {L : Low P} (hL : L.Counted E) : ∀ (ns : List Nat) (s : S P), Calls E s (pass E L ns s).2
  | [], s => Calls.refl E s
  | n :: ns, s => by
    unfold pass
    split
    · rename_i e x _
      split
      · have h := runE_calls E hL n e x s
        split
        · rename_i heq; rw [heq] at h; exact h
        · rename_i heq; rw [heq] at h; exact h.trans (pass_calls E hL ns _)
      · exact pass_calls E hL ns s
    · exact pass_calls E hL ns s

theorem lowN_counted (E : U P) : ∀ n, (lowN E n).Counted E
  | 0 => ⟨fun s => Calls.refl E s, fun _ _ s => Calls.refl E s⟩
  | n + 1 => by
    refine ⟨fun s => ?_, destroyS_calls E (lowN_counted E n)⟩
    show Calls E s (flushS E (lowN E n) s).2
    unfold flushS
    split
    · have h := pass_calls E (lowN_counted E n) (List.range s.nodes.length) s
      split
      · rename_i heq; rw [heq] at h; exact h
      · rename_i heq; rw [heq] at h; exact h.trans ((lowN_counted E n).flush _)
    · exact Calls.refl E s

theorem task_calls (E : U P) (n : Nat) (t : Task P) (s : S P) : Calls E s (task E n t s) := by
  unfold task
  split
  · exact Calls.trans (b := s.free) (Calls.same rfl rfl) (runPg_calls E (lowN_counted E n) _ _ _)
  · split
    · exact Calls.refl E s
    · rename_i q qs _
      exact Calls.trans (b := S.free { s with micro := qs }) (Calls.same rfl rfl) (runPg_calls E (lowN_counted E n) _ _ _)
  · split
    · exact Calls.refl E s
    · exact Calls.trans (b := s.free) (Calls.same rfl rfl) ((lowN_counted E n).flush _)

theorem history_calls (E : U P) (n : Nat) : ∀ (ts : List (Task P)) (s : S P), Calls E s (history E n ts s)
  | [], s => Calls.refl E s
  | t :: ts, s => (task_calls E n t s).trans (history_calls E n ts _)

end SvelteReactivity.Pkg06Props09
