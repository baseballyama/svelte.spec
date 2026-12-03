/-
  Annex D (SvelteLegacy): the body oracle of the executable satisfies the hypotheses of the
  run-time theorems whenever `hypCheck` accepts the program (sec-annex-d-legacy-executable,
  sec-annex-d-legacy-theorems), so the runs that `svelte-model legacy-reactive` reports with
  `hyp` true, and the generated tests built from them, are instances of the flush theorems.
-/
import SvelteLegacy.Command
import SvelteLegacy.FlushProofs

namespace SvelteLegacy

theorem tinyFold_mem : ∀ (ws : List TinyWrite) (acc : (String → Int) × List (String × Int))
    (w : String × Int),
    w ∈ (ws.foldl (fun (acc : (String → Int) × List (String × Int)) w =>
      let v := evalWrite acc.1 w
      (upd acc.1 w.target v, acc.2 ++ [(w.target, v)])) acc).2 →
      w ∈ acc.2 ∨ ∃ t ∈ ws, t.target = w.1 := by
  intro ws
  induction ws with
  | nil => intro acc w h; exact Or.inl h
  | cons t ts ih =>
    intro acc w h
    simp only [List.foldl_cons] at h
    rcases ih _ w h with h' | ⟨t', ht', he⟩
    · simp only [List.mem_append, List.mem_singleton] at h'
      rcases h' with h' | rfl
      · exact Or.inl h'
      · exact Or.inr ⟨t, by simp, rfl⟩
    · exact Or.inr ⟨t', by simp [ht'], he⟩

/-- Every write of the tiny body of a statement of the program is to one of the targets of its
    assignments (sec-annex-d-legacy-executable). -/
theorem tinyBody_targets (prog : List TinyStmt) (r : RStmt) (env : String → Int)
    (w : String × Int) (h : w ∈ tinyBody prog r env) :
    ∃ s, prog[r.id]? = some s ∧ ∃ t ∈ s.body, t.target = w.1 := by
  unfold tinyBody at h
  split at h
  · simp at h
  · rename_i s hs
    rcases tinyFold_mem s.body (env, []) w h with h' | h'
    · simp at h'
    · exact ⟨s, hs, h'⟩

theorem mem_progStmts (prog : List TinyStmt) (r : RStmt) (h : r ∈ progStmts prog) :
    ∃ s, prog[r.id]? = some s ∧ r.assigns = s.assigns := by
  unfold progStmts at h
  obtain ⟨⟨s, i⟩, hm, rfl⟩ := List.mem_map.1 h
  exact ⟨s, List.mem_zipIdx_iff_getElem?.1 hm, rfl⟩

/-- **The executable's bodies satisfy the hypotheses** (sec-annex-d-legacy-executable,
    sec-annex-d-legacy-theorems). For every program that `hypCheck` accepts and whose
    statements OrderReactiveStatements orders, the body oracle `tinyBody` of the executable
    satisfies `Hyp`: the flush theorems apply to every run that `svelte-model legacy-reactive`
    reports with `hyp` true. -/
theorem tiny_hyp (prog : List TinyStmt) (o : List RStmt)
    (ho : orderReactiveStatements (progStmts prog) = .ok o) (hc : hypCheck prog = true) :
    Hyp (progStmts prog) o (tinyBody prog) := by
  simp only [hypCheck, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hw, hu⟩ := hc
  refine ⟨ho, ?_, ?_⟩
  · intro r hr env w hwb
    obtain ⟨s, hs, t, ht, hte⟩ := tinyBody_targets prog r env w hwb
    obtain ⟨s', hs', ha⟩ := mem_progStmts prog r hr
    rw [hs] at hs'
    cases hs'
    rw [ha, ← hte]
    have := hw s (List.mem_of_getElem? hs) t ht
    simpa using this
  · intro s1 h1 s2 h2 n hn1 hn2
    have := hu s1 h1 s2 h2
    simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at this
    rcases this with h | h
    · exact h
    · have := h n hn1
      simp [hn2] at this

end SvelteLegacy
