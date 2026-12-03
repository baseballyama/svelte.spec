/-
  Annex D.6 (SvelteRender), components: the instances whose content is in the document.

  `instPaths σ p t` lists the instances of the template `t` at `p` for the keys `σ`, in the order in
  which their content appears in the document (component.instance.in-place, sec-instantiatefragment:
  the content of an instance replaces its component element, without a wrapper; the content of a
  branch slot is that of its current branch, sec-createbranchslot). The generated tests render a
  marker element at the start of the template of every component, so this is the order of the
  markers in the document after each phase.

  * `instPaths_loc`: the listed instances are exactly those that the template has for the keys
    (`Loc`, so those whose scripts run, `inst_read`).
  * `instPaths_doc`: the list is in document order: an instance before the instances inside it,
    earlier nodes first (component.instance.in-place).
  * `reach_users_dom`: in every state of a run, every user effect of the effect tree belongs to an
    instance whose content is in the document for the current keys: a destroyed branch leaves no
    effect behind (component.instance.destroy).
  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-components).
-/
import SvelteRender.ComponentsLaws

namespace SvelteRender.Comp

set_option linter.unusedSectionVars false

variable {K V : Type} [DecidableEq K]

mutual
/-- The instances of the node `t` at `p` for the keys `σ`, in document order of their content
    (component.instance.in-place, sec-instantiatecomponent): a component instance, then the
    instances of its template; for a branch slot, those of its current branch
    (sec-createbranchslot, sec-updatebranchslot). -/
def instPaths (σ : Nat → Option Nat) : Path → Tmpl K V → List Path
  | p, .comp _ b => p :: instPathsL σ p 0 b
  | p, .slot s alts => selPaths σ p (σ s) 0 alts

/-- `instPaths` of the nodes of a fragment at `p` from position `i`, in order
    (sec-instantiatefragment). -/
def instPathsL (σ : Nat → Option Nat) (p : Path) : Nat → List (Tmpl K V) → List Path
  | _, [] => []
  | i, t :: ts => instPaths σ (p ++ [i]) t ++ instPathsL σ p (i + 1) ts

/-- `instPaths` of the branch of key `key` of a slot at `p` (sec-updatebranchslot step 3): nothing
    for an undefined or null key or a key without alternative (component.dynamic.nullish). -/
def selPaths (σ : Nat → Option Nat) (p : Path) (key : Option Nat) : Nat → List (Tmpl K V) →
    List Path
  | _, [] => []
  | i, t :: ts => if key = some i then instPaths σ (p ++ [i]) t else selPaths σ p key (i + 1) ts
end

section
variable (σ : Nat → Option Nat)

/-! ## The listed instances are those of the template -/

mutual
theorem loc_of_instPaths : ∀ (t : Tmpl K V) (p c : Path), c ∈ instPaths σ p t →
    ∃ A S, Loc σ p t c A S
  | .comp S b, p, c, h => by
    simp only [instPaths, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], S, .here c S b⟩
    · obtain ⟨j, t, A, S', hb, hl⟩ := loc_of_instPathsL b p 0 c h
      rw [Nat.zero_add] at hl
      exact ⟨S :: A, S', .comp p S b j t c A S' hb hl⟩
  | .slot s alts, p, c, h => by
    simp only [instPaths] at h
    obtain ⟨j, t, A, S', hk, ha, hl⟩ := loc_of_selPaths alts p (σ s) 0 c h
    rw [Nat.zero_add] at hk hl
    exact ⟨A, S', .slot p s alts j t c A S' hk ha hl⟩

theorem loc_of_instPathsL : ∀ (b : List (Tmpl K V)) (p : Path) (i : Nat) (c : Path),
    c ∈ instPathsL σ p i b →
      ∃ j t A S, b[j]? = some t ∧ Loc σ (p ++ [i + j]) t c A S
  | [], _, _, _, h => by simp [instPathsL] at h
  | t :: ts, p, i, c, h => by
    simp only [instPathsL, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨A, S, hl⟩ := loc_of_instPaths t (p ++ [i]) c h
      exact ⟨0, t, A, S, rfl, by rw [Nat.add_zero]; exact hl⟩
    · obtain ⟨j, t', A, S, hb, hl⟩ := loc_of_instPathsL ts p (i + 1) c h
      exact ⟨j + 1, t', A, S, by simpa using hb,
        by rw [show i + (j + 1) = i + 1 + j by omega]; exact hl⟩

theorem loc_of_selPaths : ∀ (alts : List (Tmpl K V)) (p : Path) (key : Option Nat) (i : Nat)
    (c : Path), c ∈ selPaths σ p key i alts →
      ∃ j t A S, key = some (i + j) ∧ alts[j]? = some t ∧ Loc σ (p ++ [i + j]) t c A S
  | [], _, _, _, _, h => by simp [selPaths] at h
  | t :: ts, p, key, i, c, h => by
    simp only [selPaths] at h
    split at h
    · rename_i hk
      obtain ⟨A, S, hl⟩ := loc_of_instPaths t (p ++ [i]) c h
      exact ⟨0, t, A, S, by rw [Nat.add_zero]; exact hk, rfl, by rw [Nat.add_zero]; exact hl⟩
    · obtain ⟨j, t', A, S, hk, ha, hl⟩ := loc_of_selPaths ts p key (i + 1) c h
      exact ⟨j + 1, t', A, S, by rw [hk]; congr 1; omega, by simpa using ha,
        by rw [show i + (j + 1) = i + 1 + j by omega]; exact hl⟩
end

theorem mem_instPathsL : ∀ (b : List (Tmpl K V)) (p : Path) (i j : Nat) (t : Tmpl K V) (c : Path),
    b[j]? = some t → c ∈ instPaths σ (p ++ [i + j]) t → c ∈ instPathsL σ p i b
  | [], _, _, _, _, _, hb, _ => by simp at hb
  | t' :: ts, p, i, 0, t, c, hb, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    simp only [instPathsL, List.mem_append]
    exact Or.inl (by simpa using h)
  | t' :: ts, p, i, j + 1, t, c, hb, h => by
    simp only [List.getElem?_cons_succ] at hb
    simp only [instPathsL, List.mem_append]
    exact Or.inr (mem_instPathsL ts p (i + 1) j t c hb
      (by rw [show i + 1 + j = i + (j + 1) by omega]; exact h))

theorem mem_selPaths : ∀ (alts : List (Tmpl K V)) (p : Path) (i j : Nat) (t : Tmpl K V)
    (c : Path), alts[j]? = some t → c ∈ instPaths σ (p ++ [i + j]) t →
      c ∈ selPaths σ p (some (i + j)) i alts
  | [], _, _, _, _, _, ha, _ => by simp at ha
  | t' :: ts, p, i, 0, t, c, ha, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    simp only [selPaths, Nat.add_zero, ↓reduceIte]
    simpa using h
  | t' :: ts, p, i, j + 1, t, c, ha, h => by
    simp only [List.getElem?_cons_succ] at ha
    have hne : ¬ (some (i + (j + 1)) = some i) := by simp
    simp only [selPaths, hne, ↓reduceIte]
    have := mem_selPaths ts p (i + 1) j t c ha
      (by rw [show i + 1 + j = i + (j + 1) by omega]; exact h)
    rwa [show i + 1 + j = i + (j + 1) by omega] at this

theorem instPaths_of_loc {p : Path} {t : Tmpl K V} {c : Path} {A : List (List (Stmt K V))}
    {S : List (Stmt K V)} (h : Loc σ p t c A S) : c ∈ instPaths σ p t := by
  induction h with
  | here p S b => simp [instPaths]
  | comp p S b i t c A S' hb _ ih =>
    simp only [instPaths, List.mem_cons]
    exact Or.inr (mem_instPathsL σ b p 0 i t c hb (by rw [Nat.zero_add]; exact ih))
  | slot p s alts a t c A S' hs ha _ ih =>
    simp only [instPaths, hs]
    have := mem_selPaths σ alts p 0 a t c ha (by rw [Nat.zero_add]; exact ih)
    rwa [Nat.zero_add] at this

/-- component.instance.in-place, sec-instantiatecomponent: the instances whose content is in the
    document for the keys `σ` are exactly the instances that the template has for these keys, the
    ones whose scripts run (`Loc`, `inst_read`). -/
theorem instPaths_loc (p : Path) (t : Tmpl K V) (c : Path) :
    c ∈ instPaths σ p t ↔ ∃ A S, Loc σ p t c A S :=
  ⟨loc_of_instPaths σ t p c, fun ⟨_, _, h⟩ => instPaths_of_loc σ h⟩

/-! ## Document order -/

mutual
theorem instPaths_pre : ∀ (t : Tmpl K V) (p c : Path), c ∈ instPaths σ p t → Pre p c
  | .comp _ b, p, c, h => by
    simp only [instPaths, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], by simp⟩
    · obtain ⟨j, s, _, hs⟩ := instPathsL_pre b p 0 c h; exact ⟨j :: s, hs⟩
  | .slot s alts, p, c, h => by
    simp only [instPaths] at h
    obtain ⟨a, s', _, hs⟩ := selPaths_pre alts p (σ s) 0 c h; exact ⟨a :: s', hs⟩

theorem instPathsL_pre : ∀ (b : List (Tmpl K V)) (p : Path) (i : Nat) (c : Path),
    c ∈ instPathsL σ p i b → ∃ j s, i ≤ j ∧ c = p ++ j :: s
  | [], _, _, _, h => by simp [instPathsL] at h
  | t :: ts, p, i, c, h => by
    simp only [instPathsL, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨s, hs⟩ := instPaths_pre t (p ++ [i]) c h
      exact ⟨i, s, Nat.le_refl _, by rw [hs]; simp⟩
    · obtain ⟨j, s, hj, hs⟩ := instPathsL_pre ts p (i + 1) c h
      exact ⟨j, s, by omega, hs⟩

theorem selPaths_pre : ∀ (alts : List (Tmpl K V)) (p : Path) (key : Option Nat) (i : Nat)
    (c : Path), c ∈ selPaths σ p key i alts → ∃ a s, key = some a ∧ c = p ++ a :: s
  | [], _, _, _, _, h => by simp [selPaths] at h
  | t :: ts, p, key, i, c, h => by
    simp only [selPaths] at h
    split at h
    · rename_i hk
      obtain ⟨s, hs⟩ := instPaths_pre t (p ++ [i]) c h
      exact ⟨i, s, hk, by rw [hs]; simp⟩
    · exact selPaths_pre ts p key (i + 1) c h
end

/-- The document order of the content of two instances: the content of `a` contains that of `b`
    (an instance before the instances inside it), or comes before it (sec-instantiatefragment). -/
def DocOrd (a b : Path) : Prop := SPre a b ∨ DocLT a b

mutual
/-- component.instance.in-place: `instPaths` is in document order. -/
theorem instPaths_doc : ∀ (t : Tmpl K V) (p : Path), (instPaths σ p t).Pairwise DocOrd
  | .comp _ b, p => by
    simp only [instPaths, List.pairwise_cons]
    refine ⟨fun c hc => ?_, instPathsL_doc b p 0⟩
    obtain ⟨j, s, _, hs⟩ := instPathsL_pre σ b p 0 c hc
    exact Or.inl ⟨j :: s, by simp, hs⟩
  | .slot s alts, p => by
    simp only [instPaths]
    exact selPaths_doc alts p (σ s) 0

theorem instPathsL_doc : ∀ (b : List (Tmpl K V)) (p : Path) (i : Nat),
    (instPathsL σ p i b).Pairwise DocOrd
  | [], _, _ => by simp [instPathsL]
  | t :: ts, p, i => by
    simp only [instPathsL]
    rw [List.pairwise_append]
    refine ⟨instPaths_doc t (p ++ [i]), instPathsL_doc ts p (i + 1), fun a ha b hb => ?_⟩
    obtain ⟨s1, h1⟩ := instPaths_pre σ t (p ++ [i]) a ha
    obtain ⟨j, s2, hj, h2⟩ := instPathsL_pre σ ts p (i + 1) b hb
    exact Or.inr ⟨p, i, j, s1, s2, by omega, by rw [h1]; simp, h2⟩

theorem selPaths_doc : ∀ (alts : List (Tmpl K V)) (p : Path) (key : Option Nat) (i : Nat),
    (selPaths σ p key i alts).Pairwise DocOrd
  | [], _, _, _ => by simp [selPaths]
  | t :: ts, p, key, i => by
    simp only [selPaths]
    split
    · exact instPaths_doc t (p ++ [i])
    · exact selPaths_doc ts p key (i + 1)
end

/-! ## The effect tree belongs to the instances in the document -/

mutual
theorem inst_users_dom : ∀ (t : Tmpl K V) (ch : List (Option (CMap K V))) (p : Path),
    ∀ u ∈ usersL (inst σ ch p t).2, u.1 ∈ instPaths σ p t
  | .comp S b, ch, p, u, hu => by
    simp only [inst, usersL_append, List.mem_append] at hu
    simp only [instPaths, List.mem_cons]
    rcases hu with hu | hu
    · exact Or.inr (instL_users_dom b _ p 0 u hu)
    · exact Or.inl (runScript_users p (inherit ch) S 0 none u hu).1
  | .slot s alts, ch, p, u, hu => by
    simp only [inst, usersL, usersE, List.append_nil] at hu
    simp only [instPaths]
    exact instSel_users_dom alts ch p (σ s) 0 u hu

theorem instL_users_dom : ∀ (b : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path)
    (i : Nat), ∀ u ∈ usersL (instL σ ch p i b).2, u.1 ∈ instPathsL σ p i b
  | [], _, _, _, u, hu => by simp [instL, usersL] at hu
  | t :: ts, ch, p, i, u, hu => by
    simp only [instL, usersL_append, List.mem_append] at hu
    simp only [instPathsL, List.mem_append]
    rcases hu with hu | hu
    · exact Or.inl (inst_users_dom t ch (p ++ [i]) u hu)
    · exact Or.inr (instL_users_dom ts ch p (i + 1) u hu)

theorem instSel_users_dom : ∀ (alts : List (Tmpl K V)) (ch : List (Option (CMap K V)))
    (p : Path) (key : Option Nat) (i : Nat),
    ∀ u ∈ usersL (instSel σ ch p key i alts).2, u.1 ∈ selPaths σ p key i alts
  | [], _, _, _, _, u, hu => by simp [instSel, usersL] at hu
  | t :: ts, ch, p, key, i, u, hu => by
    simp only [instSel] at hu
    simp only [selPaths]
    split at hu
    · rename_i hk; simp only [hk, ↓reduceIte]; exact inst_users_dom t ch (p ++ [i]) u hu
    · rename_i hk; simp only [hk, ↓reduceIte]; exact instSel_users_dom ts ch p key (i + 1) u hu
end

end

/-- component.instance.destroy, sec-updatebranchslot step 4: in every state of a run, each user
    effect of the effect tree belongs to an instance whose content is in the document for the
    current keys, so the effects of a destroyed branch are gone. -/
theorem reach_users_dom {caller : List (Option (CMap K V))} {opt : Option (CMap K V)}
    {t : Tmpl K V} {σ : Nat → Option Nat} {effs : List (Eff K V)}
    (h : Reach caller opt t σ effs) : ∀ u ∈ usersL effs, u.1 ∈ instPaths σ [] t := by
  intro u hu
  rw [reach_users h] at hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  exact inst_users_dom σ t _ [] v hv

end SvelteRender.Comp
