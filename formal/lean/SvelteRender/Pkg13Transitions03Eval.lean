/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: the value of a parameters expression
  (transition.params.lazy).

  `evalP_ok`: evaluating a parameters expression in a state of the reactivity machine gives its meaning
  `denP` for the values that the sources have now, whether or not anything has read the deriveds of the
  expression before; the exception is a derived of content being removed that was evaluated before
  (derived.inert.paused).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions03Hist

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg13Transitions03

open SvelteReactivity (Sig Prog Graph)
open SvelteRender.MotionU (Val UDir)

theorem prog_below (n : Nat) : ∀ (e : DExp) (k : Val → Prog Val), (∀ v, (k v).Below n) → (e.prog n k).Below n
  | .lit v, _, h => h v
  | .src _, _, h => ⟨(fun _ e => nomatch e), h⟩
  | .der d, k, h => by
    unfold DExp.prog
    split
    · exact ⟨fun j e => by cases e; assumption, h⟩
    · exact h _
  | .add a b, _, h => prog_below n a _ (fun _ => prog_below n b _ (fun _ => h _))

theorem graph_acyclic (globs : List DExp) : (graphOf globs).Acyclic :=
  fun d => prog_below d _ _ (fun _ => trivial)

theorem trueVal_congr (g : Graph Val) {a b : SvelteReactivity.Src Val} (h : a.val = b.val) (s : Sig) :
    SvelteReactivity.trueVal g a s = SvelteReactivity.trueVal g b s := by
  have hd : ∀ j, SvelteReactivity.trueDer g a j = SvelteReactivity.trueDer g b j := by
    intro j
    induction j using Nat.strongRecOn with
    | _ j ih =>
      rw [SvelteReactivity.trueDer, SvelteReactivity.trueDer]
      congr 1
      funext s
      cases s with
      | src i => simp [h]
      | der m =>
        by_cases hm : m < j
        · simp [hm, ih m hm]
        · simp [hm]
  cases s with
  | src i => simp [SvelteReactivity.trueVal, h]
  | der j => exact hd j

/-- A state of the sources and deriveds in which the sources have the values `env`. -/
structure DOk (globs : List DExp) (env : Nat → Val) (ds : DS) : Prop where
  src : ∀ v, ds.sval v = env v
  inv : SvelteReactivity.XM.Inv (xg globs) ds
  asg : ∀ j, ds.asg j = false

theorem readSig_ok {globs : List DExp} {env : Nat → Val} {ds : DS} (h : DOk globs env ds) (s : Sig) :
    DOk globs env (readSig globs s ds).1 ∧
      (readSig globs s ds).2 = SvelteReactivity.trueVal (graphOf globs) ⟨env, fun _ => 0⟩ s := by
  have hv := SvelteReactivity.XM.get_agree (graph_acyclic globs) (se := fun a b => a == b) (stale := ())
    (ie := fun _ => false) h.inv h.asg s
  refine ⟨?_, ?_⟩
  · cases s with
    | src i => exact h
    | der j =>
      have hu := SvelteReactivity.XM.upd_ok (xg globs)
        (SvelteReactivity.XM.ofBase_acyclic (graph_acyclic globs) _ _ _) j ds h.inv
      refine ⟨fun v => ?_, hu.mono.inv, fun m => ?_⟩
      · rw [← h.src v]; exact congrFun hu.mono.frame.sval v
      · cases hm : (readSig globs (.der j) ds).1.asg m
        · rfl
        · have := hu.mono.asgF m hm; rw [h.asg m] at this; cases this
  · unfold readSig
    dsimp only
    rw [hv]
    exact trueVal_congr _ (funext h.src) s

theorem evalD_ok {globs : List DExp} {env : Nat → Val} : ∀ (e : DExp) {ds : DS}, DOk globs env ds →
    DOk globs env (evalD globs e ds).1 ∧ (evalD globs e ds).2 = denD globs env e
  | .lit _, _, h => ⟨h, rfl⟩
  | .src v, _, h => readSig_ok h (.src v)
  | .der d, _, h => readSig_ok h (.der d)
  | .add a b, _, h => by
    obtain ⟨h1, e1⟩ := evalD_ok a h
    obtain ⟨h2, e2⟩ := evalD_ok b h1
    exact ⟨h2, by simp only [evalD, denD, e1, e2]⟩

/-- **The value of a parameters expression** (transition.params.lazy) of element `iid`: it is the meaning of the
    expression for the current values of the sources, whether or not anything has read its deriveds before, where a
    derived of the component of the element has the value that it had in `old`, if the content is being removed
    (`inert`) and there is one (derived.inert.paused). The sources keep their values, and the deriveds of the
    component that the expression reads get the value that they had in the evaluation; `A` are those read already. -/
theorem evalP_ok {globs locs : List DExp} {env : Nat → Val} (iid : Nat) (inert : Bool) (old : Locs) {σ : Nat → Val}
    (hσ : σ = fun d => (if inert then old.lookup (iid, d) else none).getD (denD globs env (locs.getD d (.lit [])))) :
    ∀ (e : PExp) (A : List Nat) {ds : DS} {l : Locs}, DOk globs env ds →
    (∀ i d, l.lookup (i, d) = if i = iid ∧ d ∈ A then some (σ d) else old.lookup (i, d)) →
    DOk globs env (evalP globs locs iid inert old e (ds, l)).1.1 ∧
    (∀ i d, (evalP globs locs iid inert old e (ds, l)).1.2.lookup (i, d) =
      if i = iid ∧ d ∈ A ++ e.locs then some (σ d) else old.lookup (i, d)) ∧
    (evalP globs locs iid inert old e (ds, l)).2 = denPW globs env σ e
  | .lit _, A, _, _, h, hA => ⟨h, by simpa [evalP, PExp.locs] using hA, rfl⟩
  | .src v, A, _, _, h, hA => ⟨(readSig_ok h (.src v)).1, by simpa [evalP, PExp.locs] using hA, (readSig_ok h (.src v)).2⟩
  | .der d, A, _, _, h, hA => ⟨(readSig_ok h (.der d)).1, by simpa [evalP, PExp.locs] using hA, (readSig_ok h (.der d)).2⟩
  | .loc d, A, ds, l, h, hA => by
    unfold evalP
    split
    · rename_i v hv
      have hs : σ d = v := by rw [hσ]; dsimp only; rw [hv]; rfl
      refine ⟨h, fun i d' => ?_, hs.symm⟩
      rw [hA i d']
      by_cases e : i = iid ∧ d' = d
      · obtain ⟨rfl, rfl⟩ := e
        have ho : old.lookup (i, d') = some v := by
          split at hv
          · exact hv
          · cases hv
        simp only [PExp.locs, List.mem_append, List.mem_singleton, or_true, and_self, ↓reduceIte, ho, hs, ite_self]
      · have : (i = iid ∧ d' ∈ A ++ (PExp.loc d).locs) ↔ (i = iid ∧ d' ∈ A) := by
          simp only [PExp.locs, List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨a, b | b⟩
            · exact ⟨a, b⟩
            · exact absurd ⟨a, b⟩ e
          · rintro ⟨a, b⟩; exact ⟨a, .inl b⟩
        simp only [this]
    · rename_i hv
      obtain ⟨h1, e1⟩ := evalD_ok (locs.getD d (.lit [])) h
      have hs : σ d = (evalD globs (locs.getD d (.lit [])) ds).2 := by rw [hσ]; dsimp only; rw [hv]; exact e1.symm
      refine ⟨h1, fun i d' => ?_, hs.symm⟩
      simp only [List.lookup_cons]
      by_cases e : i = iid ∧ d' = d
      · obtain ⟨rfl, rfl⟩ := e
        simp [PExp.locs, hs]
      · have hne : ((i, d') == (iid, d)) = false := by simpa using e
        rw [hne]; simp only [hA i d']
        have : (i = iid ∧ d' ∈ A ++ (PExp.loc d).locs) ↔ (i = iid ∧ d' ∈ A) := by
          simp only [PExp.locs, List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨a, b | b⟩
            · exact ⟨a, b⟩
            · exact absurd ⟨a, b⟩ e
          · rintro ⟨a, b⟩; exact ⟨a, .inl b⟩
        simp only [this]
  | .add a b, A, ds, l, h, hA => by
    obtain ⟨h1, l1, e1⟩ := evalP_ok iid inert old hσ a A h hA
    obtain ⟨h2, l2, e2⟩ := evalP_ok iid inert old hσ b (A ++ a.locs) (l := (evalP globs locs iid inert old a (ds, l)).1.2) h1 l1
    refine ⟨h2, fun i d => ?_, ?_⟩
    · rw [show A ++ (PExp.add a b).locs = A ++ a.locs ++ b.locs by simp [PExp.locs]]; exact l2 i d
    · simp only [evalP, denPW]; rw [e1, e2]

end SvelteRender.Pkg13Transitions03
