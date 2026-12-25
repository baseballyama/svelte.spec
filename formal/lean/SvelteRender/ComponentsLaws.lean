/-
  Annex D.6 (SvelteRender), components: the laws of instantiation, context scoping and lifecycle
  ordering, proved for every template, every assignment of the keys of its branch slots and every
  run of the model (sec-annex-d-render-components).

  * Instantiation is a pre-order (`inst_pre`, component.instance.order): the script of an instance
    runs before the instances of its template, and these in document order.
  * Context scoping (`inst_read`, `mount_read`): what `getContext`, `hasContext` and
    `getAllContexts` give in an instance is the map of the root context with the `setContext` calls
    of the instance's ancestors applied from the outermost, then those of its own script that came
    before (context.get, context.get.nearest, context.set.own-component,
    context.set.no-effect-on-ancestors, context.has, context.all); with the laws of
    `SvelteRender/ComponentsMaps.lean` this gives each requirement. `mount_option_isolation`: with
    the `context` option, nothing of the caller's context is visible (context.mount-option).
  * The user effects of an instance tree are in post-order (`inst_post`): a mount runs the
    `onMount` and `$effect` callbacks children first, siblings in document order, an instance's own
    in registration order (`mount_runs`, lifecycle.onmount.order, lifecycle.onmount.effect,
    component.instance.effects-order), each one once (`step_same`, `flush_once`; this holds by the
    encoding, since the modelled user effects read no signal, so lifecycle.onmount.untracked is a
    modelling assumption here, not a theorem);
    `unmount` removes the DOM first and then runs the teardowns in the same post-order
    (`unmount_spec`, `unmount_order`, lifecycle.ondestroy.order, lifecycle.ondestroy.after-removal).
  * Updates of branch slots: after any run, the effect tree has the shape that instantiation gives
    for the current keys (`reach_shape`); a slot whose key is SameValueZero keeps its branch
    (`slot_same`, `step_same`, component.dynamic.same), a new key creates the new branch and then
    destroys the old one (`slot_switch`, component.dynamic.switch, component.dynamic.nullish).
  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-components).
-/
import SvelteRender.ComponentsScript

namespace SvelteRender.Comp

set_option linter.unusedSectionVars false

variable {K V : Type} [DecidableEq K]

section inst
variable (σ : Nat → Option Nat)

/-! ## Paths -/

mutual
theorem inst_paths : ∀ (t : Tmpl K V) (ch : List (Option (CMap K V))) (p : Path),
    (∀ e ∈ (inst σ ch p t).1, Pre p e.pos.1) ∧ (∀ u ∈ usersL (inst σ ch p t).2, Pre p u.1)
  | .comp S b, ch, p => by
    simp only [inst]
    have hs := runScript_pos p (inherit ch) S 0 none
    have hu := runScript_users p (inherit ch) S 0 none
    have hb := instL_paths b ((runScript p (inherit ch) 0 none S).1 :: ch) p 0
    refine ⟨fun e he => ?_, fun u hu' => ?_⟩
    · rcases List.mem_append.mp he with he | he
      · exact ⟨[], by rw [(hs e he).1]; simp⟩
      · obtain ⟨j, s, _, h⟩ := hb.1 e he; exact ⟨j :: s, h⟩
    · rw [usersL_append] at hu'
      rcases List.mem_append.mp hu' with hu' | hu'
      · obtain ⟨j, s, _, h⟩ := hb.2 u hu'; exact ⟨j :: s, h⟩
      · exact ⟨[], by rw [(hu u hu').1]; simp⟩
  | .slot s alts, ch, p => by
    simp only [inst]
    have h := instSel_paths alts ch p (σ s) 0
    refine ⟨fun e he => ?_, fun u hu => ?_⟩
    · obtain ⟨a, s', _, h'⟩ := h.1 e he; exact ⟨a :: s', h'⟩
    · simp only [usersL, usersE, List.append_nil] at hu
      obtain ⟨a, s', _, h'⟩ := h.2 u hu; exact ⟨a :: s', h'⟩

theorem instL_paths : ∀ (b : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path) (i : Nat),
    (∀ e ∈ (instL σ ch p i b).1, ∃ j s, i ≤ j ∧ e.pos.1 = p ++ j :: s) ∧
    (∀ u ∈ usersL (instL σ ch p i b).2, ∃ j s, i ≤ j ∧ u.1 = p ++ j :: s)
  | [], _, _, _ => by simp [instL, usersL]
  | t :: ts, ch, p, i => by
    simp only [instL]
    have h1 := inst_paths t ch (p ++ [i])
    have h2 := instL_paths ts ch p (i + 1)
    refine ⟨fun e he => ?_, fun u hu => ?_⟩
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨s, hs⟩ := h1.1 e he; exact ⟨i, s, Nat.le_refl _, by rw [hs]; simp⟩
      · obtain ⟨j, s, hj, hs⟩ := h2.1 e he; exact ⟨j, s, by omega, hs⟩
    · rw [usersL_append] at hu
      rcases List.mem_append.mp hu with hu | hu
      · obtain ⟨s, hs⟩ := h1.2 u hu; exact ⟨i, s, Nat.le_refl _, by rw [hs]; simp⟩
      · obtain ⟨j, s, hj, hs⟩ := h2.2 u hu; exact ⟨j, s, by omega, hs⟩

theorem instSel_paths : ∀ (alts : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path)
    (key : Option Nat) (i : Nat),
    (∀ e ∈ (instSel σ ch p key i alts).1, ∃ a s, key = some a ∧ e.pos.1 = p ++ a :: s) ∧
    (∀ u ∈ usersL (instSel σ ch p key i alts).2, ∃ a s, key = some a ∧ u.1 = p ++ a :: s)
  | [], _, _, _, _ => by simp [instSel, usersL]
  | t :: ts, ch, p, key, i => by
    simp only [instSel]
    split
    · rename_i hk
      have h1 := inst_paths t ch (p ++ [i])
      refine ⟨fun e he => ?_, fun u hu => ?_⟩
      · obtain ⟨s, hs⟩ := h1.1 e he; exact ⟨i, s, hk, by rw [hs]; simp⟩
      · obtain ⟨s, hs⟩ := h1.2 u hu; exact ⟨i, s, hk, by rw [hs]; simp⟩
    · exact instSel_paths ts ch p key (i + 1)
end

/-! ## Instantiation is a pre-order -/

mutual
/-- component.instance.order: the events of an instantiation are in pre-order of the instances:
    the statements of an instance in order, the instance before the instances of its template,
    these in document order. -/
theorem inst_pre : ∀ (t : Tmpl K V) (ch : List (Option (CMap K V))) (p : Path),
    (inst σ ch p t).1.Pairwise (fun a b => PreOrd a.pos b.pos)
  | .comp S b, ch, p => by
    simp only [inst]
    rw [List.pairwise_append]
    have hpos := runScript_pos p (inherit ch) S 0 none
    refine ⟨?_, instL_pre b _ p 0, fun a ha b' hb => ?_⟩
    · refine (runScript_pw p (inherit ch) S 0 none).imp_of_mem (fun ha hb h => ?_)
      exact Or.inl ⟨by rw [(hpos _ ha).1, (hpos _ hb).1], h⟩
    · obtain ⟨j, s, _, h⟩ := (instL_paths σ b _ p 0).1 b' hb
      refine Or.inr (Or.inl ⟨j :: s, by simp, ?_⟩)
      rw [h, (hpos a ha).1]
  | .slot s alts, ch, p => by
    simp only [inst]
    exact instSel_pre alts ch p (σ s) 0

theorem instL_pre : ∀ (b : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path) (i : Nat),
    (instL σ ch p i b).1.Pairwise (fun a b => PreOrd a.pos b.pos)
  | [], _, _, _ => by simp [instL]
  | t :: ts, ch, p, i => by
    simp only [instL]
    rw [List.pairwise_append]
    refine ⟨inst_pre t ch (p ++ [i]), instL_pre ts ch p (i + 1), fun a ha b hb => ?_⟩
    obtain ⟨s1, h1⟩ := (inst_paths σ t ch (p ++ [i])).1 a ha
    obtain ⟨j, s2, hj, h2⟩ := (instL_paths σ ts ch p (i + 1)).1 b hb
    exact Or.inr (Or.inr ⟨p, i, j, s1, s2, by omega, by rw [h1]; simp, h2⟩)

theorem instSel_pre : ∀ (alts : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path)
    (key : Option Nat) (i : Nat),
    (instSel σ ch p key i alts).1.Pairwise (fun a b => PreOrd a.pos b.pos)
  | [], _, _, _, _ => by simp [instSel]
  | t :: ts, ch, p, key, i => by
    simp only [instSel]
    split
    · exact inst_pre t ch (p ++ [i])
    · exact instSel_pre ts ch p key (i + 1)
end

/-! ## The user effects of an instantiation are in post-order -/

mutual
/-- The user effects that an instantiation creates are in post-order of the instances
    (sec-instantiatecomponent step 4.c, sec-createusereffect): those of the instances of the
    template of an instance, in document order, before its own, which are in registration order. -/
theorem inst_post : ∀ (t : Tmpl K V) (ch : List (Option (CMap K V))) (p : Path),
    (usersL (inst σ ch p t).2).Pairwise (fun a b => PostOrd (upos a) (upos b))
  | .comp S b, ch, p => by
    simp only [inst]
    rw [usersL_append, List.pairwise_append]
    have hu := runScript_users p (inherit ch) S 0 none
    refine ⟨instL_post b _ p 0, ?_, fun a ha b' hb => ?_⟩
    · refine (runScript_users_pw p (inherit ch) S 0 none).imp_of_mem (fun ha hb h => ?_)
      exact Or.inl ⟨by simp only [upos]; rw [(hu _ ha).1, (hu _ hb).1], h⟩
    · obtain ⟨j, s, _, h⟩ := (instL_paths σ b _ p 0).2 a ha
      refine Or.inr (Or.inl ⟨j :: s, by simp, ?_⟩)
      simp only [upos]; rw [h, (hu b' hb).1]
  | .slot s alts, ch, p => by
    simp only [inst, usersL, usersE, List.append_nil]
    exact instSel_post alts ch p (σ s) 0

theorem instL_post : ∀ (b : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path) (i : Nat),
    (usersL (instL σ ch p i b).2).Pairwise (fun a b => PostOrd (upos a) (upos b))
  | [], _, _, _ => by simp [instL, usersL]
  | t :: ts, ch, p, i => by
    simp only [instL]
    rw [usersL_append, List.pairwise_append]
    refine ⟨inst_post t ch (p ++ [i]), instL_post ts ch p (i + 1), fun a ha b hb => ?_⟩
    obtain ⟨s1, h1⟩ := (inst_paths σ t ch (p ++ [i])).2 a ha
    obtain ⟨j, s2, hj, h2⟩ := (instL_paths σ ts ch p (i + 1)).2 b hb
    exact Or.inr (Or.inr ⟨p, i, j, s1, s2, by omega, by simp only [upos]; rw [h1]; simp, h2⟩)

theorem instSel_post : ∀ (alts : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path)
    (key : Option Nat) (i : Nat),
    (usersL (instSel σ ch p key i alts).2).Pairwise (fun a b => PostOrd (upos a) (upos b))
  | [], _, _, _, _ => by simp [instSel, usersL]
  | t :: ts, ch, p, key, i => by
    simp only [instSel]
    split
    · exact inst_post t ch (p ++ [i])
    · exact instSel_post ts ch p key (i + 1)
end

/-! ## Context scoping -/

mutual
/-- Context scoping (sec-getcontextmap, sec-component-context-record): every value that a
    context-reading statement of an instantiation gives is what the statement gives with the map
    of the contexts `ch` (`inherit ch`) to which the `setContext` calls of the instance scripts of
    the ancestors of its instance are applied, from the outermost, and then those of its own
    script that came before it. -/
theorem inst_read : ∀ (t : Tmpl K V) (ch : List (Option (CMap K V))) (p : Path) (e : Ev K V),
    e ∈ (inst σ ch p t).1 → e.isRead = true →
    ∃ c A S j s, Loc σ p t c A S ∧ S[j]? = some s ∧
      readEv c j (applySets ((A.map setsOf).flatten ++ setsOf (S.take j)) (inherit ch)) s = some e
  | .comp S b, ch, p, e, he, hr => by
    simp only [inst, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨j, s, hj, h⟩ := runScript_read p (inherit ch) S 0 none e he hr
      refine ⟨p, [], S, j, s, .here p S b, hj, ?_⟩
      simpa [ctxMap] using h
    · obtain ⟨k, t, c, A, S', j, s, hk, hloc, hj, h⟩ := instL_read b _ p 0 e he hr
      refine ⟨c, S :: A, S', j, s, .comp p S b k t c A S' hk (by simpa using hloc), hj, ?_⟩
      rw [inherit_cons, runScript_map] at h
      rw [List.map_cons, List.flatten_cons, List.append_assoc, applySets_append]
      exact h
  | .slot s alts, ch, p, e, he, hr => by
    simp only [inst] at he
    obtain ⟨k, t, c, A, S', j, s', hkey, hk, hloc, hj, h⟩ := instSel_read alts ch p (σ s) 0 e he hr
    exact ⟨c, A, S', j, s', .slot p s alts k t c A S' (by simpa using hkey) hk
      (by simpa using hloc), hj, h⟩

theorem instL_read : ∀ (b : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path) (i : Nat)
    (e : Ev K V), e ∈ (instL σ ch p i b).1 → e.isRead = true →
    ∃ k t c A S j s, b[k]? = some t ∧ Loc σ (p ++ [i + k]) t c A S ∧ S[j]? = some s ∧
      readEv c j (applySets ((A.map setsOf).flatten ++ setsOf (S.take j)) (inherit ch)) s = some e
  | [], _, _, _, e, he, _ => by simp [instL] at he
  | t :: ts, ch, p, i, e, he, hr => by
    simp only [instL, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨c, A, S, j, s, hloc, hj, h⟩ := inst_read t ch (p ++ [i]) e he hr
      exact ⟨0, t, c, A, S, j, s, rfl, by simpa using hloc, hj, h⟩
    · obtain ⟨k, t', c, A, S, j, s, hk, hloc, hj, h⟩ := instL_read ts ch p (i + 1) e he hr
      exact ⟨k + 1, t', c, A, S, j, s, by simpa using hk,
        by rw [show i + (k + 1) = i + 1 + k by omega]; exact hloc, hj, h⟩

theorem instSel_read : ∀ (alts : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path)
    (key : Option Nat) (i : Nat) (e : Ev K V), e ∈ (instSel σ ch p key i alts).1 →
    e.isRead = true →
    ∃ k t c A S j s, key = some (i + k) ∧ alts[k]? = some t ∧ Loc σ (p ++ [i + k]) t c A S ∧
      S[j]? = some s ∧
      readEv c j (applySets ((A.map setsOf).flatten ++ setsOf (S.take j)) (inherit ch)) s = some e
  | [], _, _, _, _, e, he, _ => by simp [instSel] at he
  | t :: ts, ch, p, key, i, e, he, hr => by
    simp only [instSel] at he
    split at he
    · rename_i hk
      obtain ⟨c, A, S, j, s, hloc, hj, h⟩ := inst_read t ch (p ++ [i]) e he hr
      exact ⟨0, t, c, A, S, j, s, by simpa using hk, rfl, by simpa using hloc, hj, h⟩
    · obtain ⟨k, t', c, A, S, j, s, hkey, hk, hloc, hj, h⟩ := instSel_read ts ch p key (i + 1) e he hr
      exact ⟨k + 1, t', c, A, S, j, s, by rw [hkey]; congr 1; omega, by simpa using hk,
        by rw [show i + (k + 1) = i + 1 + k by omega]; exact hloc, hj, h⟩
end

/-- `Loc` is a path relation: the instance at a path is contained in the node at the start. -/
theorem loc_pre {p : Path} {t : Tmpl K V} {c : Path} {A : List (List (Stmt K V))}
    {S : List (Stmt K V)} (h : Loc σ p t c A S) : Pre p c := by
  induction h with
  | here p S b => exact ⟨[], by simp⟩
  | comp p S b i t c A S' _ _ ih =>
    obtain ⟨s, hs⟩ := ih; exact ⟨i :: s, by rw [hs]; simp⟩
  | slot p s alts a t c A S' _ _ _ ih =>
    obtain ⟨s', hs⟩ := ih; exact ⟨a :: s', by rw [hs]; simp⟩

/-- An instance has one place in a template: the path determines the scripts of the instance and
    of its ancestors, so that the map of `inst_read` is determined by the event. -/
theorem loc_unique {p : Path} {t : Tmpl K V} {c : Path} {A A' : List (List (Stmt K V))}
    {S S' : List (Stmt K V)} (h : Loc σ p t c A S) (h' : Loc σ p t c A' S') : A = A' ∧ S = S' := by
  induction h generalizing A' S' with
  | here p S b =>
    cases h' with
    | here => exact ⟨rfl, rfl⟩
    | comp _ _ _ i t _ A₂ _ _ hl =>
      obtain ⟨s, hs⟩ := loc_pre σ hl
      have := congrArg List.length hs; simp at this
  | comp p S b i t c A S₁ hb hl ih =>
    cases h' with
    | here =>
      obtain ⟨s, hs⟩ := loc_pre σ hl
      have := congrArg List.length hs; simp at this
    | comp _ _ _ i' t' _ A₂ _ hb' hl' =>
      obtain ⟨s, hs⟩ := loc_pre σ hl
      obtain ⟨s', hs'⟩ := loc_pre σ hl'
      rw [hs, List.append_assoc, List.append_assoc] at hs'
      have hi : i = i' := by
        have := List.append_cancel_left hs'
        simp at this; exact this.1
      subst hi
      rw [hb] at hb'; cases hb'
      obtain ⟨h1, h2⟩ := ih hl'
      exact ⟨by rw [h1], h2⟩
  | slot p s alts a t c A S₁ hs ha hl ih =>
    cases h' with
    | slot _ _ _ a' t' _ _ _ hs' ha' hl' =>
      rw [hs] at hs'; cases hs'
      rw [ha] at ha'; cases ha'
      exact ih hl'

/-! ## The events of an instantiation depend on the contexts only through the inherited map -/

mutual
theorem inst_events_inherit : ∀ (t : Tmpl K V) (ch₁ ch₂ : List (Option (CMap K V))) (p : Path),
    inherit ch₁ = inherit ch₂ → (inst σ ch₁ p t).1 = (inst σ ch₂ p t).1
  | .comp S b, ch₁, ch₂, p, h => by
    have h2 : inherit ((runScript p (inherit ch₁) 0 none S).1 :: ch₁) =
        inherit ((runScript p (inherit ch₁) 0 none S).1 :: ch₂) := by simp only [inherit_cons, h]
    simp only [inst]
    rw [instL_events_inherit b _ _ p 0 h2, h]
  | .slot s alts, ch₁, ch₂, p, h => by
    simp only [inst]
    exact instSel_events_inherit alts ch₁ ch₂ p (σ s) 0 h

theorem instL_events_inherit : ∀ (b : List (Tmpl K V)) (ch₁ ch₂ : List (Option (CMap K V)))
    (p : Path) (i : Nat), inherit ch₁ = inherit ch₂ → (instL σ ch₁ p i b).1 = (instL σ ch₂ p i b).1
  | [], _, _, _, _, _ => rfl
  | t :: ts, ch₁, ch₂, p, i, h => by
    simp only [instL]
    rw [inst_events_inherit t ch₁ ch₂ (p ++ [i]) h, instL_events_inherit ts ch₁ ch₂ p (i + 1) h]

theorem instSel_events_inherit : ∀ (alts : List (Tmpl K V)) (ch₁ ch₂ : List (Option (CMap K V)))
    (p : Path) (key : Option Nat) (i : Nat), inherit ch₁ = inherit ch₂ →
    (instSel σ ch₁ p key i alts).1 = (instSel σ ch₂ p key i alts).1
  | [], _, _, _, _, _, _ => rfl
  | t :: ts, ch₁, ch₂, p, key, i, h => by
    simp only [instSel]
    split
    · exact inst_events_inherit t ch₁ ch₂ (p ++ [i]) h
    · exact instSel_events_inherit ts ch₁ ch₂ p key (i + 1) h
end

/-! ## No user effect runs during an instantiation -/

mutual
/-- component.mount.effects-deferred: an instantiation runs no user effect and no teardown. This is
    definitional (`stepStmt` creates user effects and never runs them): it restates the deferral of
    sec-createusereffect step 3 as the model reads it, for every instance (a modelling assumption,
    see spec defect 2 in sec-annex-d-render-components-simplifications). -/
theorem inst_no_run : ∀ (t : Tmpl K V) (ch : List (Option (CMap K V))) (p : Path),
    ∀ e ∈ (inst σ ch p t).1, (∀ c r, e ≠ .run c r) ∧ (∀ c r, e ≠ .teardown c r)
  | .comp S b, ch, p => by
    simp only [inst]
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact runScript_no_run p (inherit ch) S 0 none e he
    · exact instL_no_run b _ p 0 e he
  | .slot s alts, ch, p => by
    simp only [inst]; exact instSel_no_run alts ch p (σ s) 0

theorem instL_no_run : ∀ (b : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path) (i : Nat),
    ∀ e ∈ (instL σ ch p i b).1, (∀ c r, e ≠ .run c r) ∧ (∀ c r, e ≠ .teardown c r)
  | [], _, _, _ => by simp [instL]
  | t :: ts, ch, p, i => by
    simp only [instL]
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact inst_no_run t ch (p ++ [i]) e he
    · exact instL_no_run ts ch p (i + 1) e he

theorem instSel_no_run : ∀ (alts : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path)
    (key : Option Nat) (i : Nat),
    ∀ e ∈ (instSel σ ch p key i alts).1, (∀ c r, e ≠ .run c r) ∧ (∀ c r, e ≠ .teardown c r)
  | [], _, _, _, _ => by simp [instSel]
  | t :: ts, ch, p, key, i => by
    simp only [instSel]
    split
    · exact inst_no_run t ch (p ++ [i])
    · exact instSel_no_run ts ch p key (i + 1)
end

/-! ## Erasure -/

mutual
theorem inst_erase : ∀ (t : Tmpl K V) (ch : List (Option (CMap K V))) (p : Path),
    eraseL (inst σ ch p t).2 = (inst σ ch p t).2
  | .comp S b, ch, p => by
    simp only [inst]
    rw [eraseL_append, instL_erase, runScript_erase]
  | .slot s alts, ch, p => by
    simp only [inst, eraseL, eraseE]
    rw [instSel_erase]

theorem instL_erase : ∀ (b : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path) (i : Nat),
    eraseL (instL σ ch p i b).2 = (instL σ ch p i b).2
  | [], _, _, _ => rfl
  | t :: ts, ch, p, i => by
    simp only [instL]
    rw [eraseL_append, inst_erase, instL_erase]

theorem instSel_erase : ∀ (alts : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path)
    (key : Option Nat) (i : Nat), eraseL (instSel σ ch p key i alts).2 = (instSel σ ch p key i alts).2
  | [], _, _, _, _ => rfl
  | t :: ts, ch, p, key, i => by
    simp only [instSel]
    split
    · exact inst_erase t ch (p ++ [i])
    · exact instSel_erase ts ch p key (i + 1)
end

end inst

section upd
variable (σ' : Nat → Option Nat)

mutual
theorem updE_erase : ∀ (e : Eff K V), eraseE (updE σ' e).2 = eraseE (updE σ' (eraseE e)).2
  | .user _ _ _ _ => rfl
  | .slot s c ch alts key br => by
    simp only [updE, eraseE]
    split
    · simp only [eraseE]; rw [updL_erase br]
    · rfl

theorem updL_erase : ∀ (es : List (Eff K V)), eraseL (updL σ' es).2 = eraseL (updL σ' (eraseL es)).2
  | [] => rfl
  | e :: es => by
    simp only [updL, eraseL]
    rw [updE_erase e, updL_erase es]
end

mutual
theorem flushE_erase : ∀ (e : Eff K V), eraseE (flushE e).2 = eraseE e
  | .user c r k ran => by cases ran <;> rfl
  | .slot s c ch alts key br => by
    simp only [flushE, eraseE]; rw [flushL_erase br]

theorem flushL_erase : ∀ (es : List (Eff K V)), eraseL (flushL es).2 = eraseL es
  | [] => rfl
  | e :: es => by
    simp only [flushL, eraseL]; rw [flushE_erase e, flushL_erase es]
end

theorem runScript_upd (c : Path) (inh : CMap K V) (S : List (Stmt K V)) :
    ∀ (r : Nat) (own : Option (CMap K V)),
      (updL σ' (runScript c inh r own S).2.2).2 = (runScript c inh r own S).2.2 := by
  induction S with
  | nil => intro r own; rfl
  | cons s ss ih =>
    intro r own
    simp only [runScript]
    rw [updL_append]
    simp only [ih]
    cases s <;> rfl

variable (σ : Nat → Option Nat)

mutual
/-- An update of the effects that an instantiation created, with new keys, has the shape of the
    instantiation with the new keys (sec-updatebranchslot). -/
theorem inst_upd : ∀ (t : Tmpl K V) (ch : List (Option (CMap K V))) (p : Path),
    eraseL (updL σ' (inst σ ch p t).2).2 = (inst σ' ch p t).2
  | .comp S b, ch, p => by
    simp only [inst]
    rw [updL_append, eraseL_append, instL_upd, runScript_upd, runScript_erase]
  | .slot s alts, ch, p => by
    simp only [inst, updL, updE]
    split
    · rename_i h
      simp only [eraseL, eraseE]
      rw [instSel_upd alts ch p (σ s) 0, h]
    · simp only [eraseL, eraseE]
      rw [instSel_erase]

theorem instL_upd : ∀ (b : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path) (i : Nat),
    eraseL (updL σ' (instL σ ch p i b).2).2 = (instL σ' ch p i b).2
  | [], _, _, _ => rfl
  | t :: ts, ch, p, i => by
    simp only [instL]
    rw [updL_append, eraseL_append, inst_upd, instL_upd]

theorem instSel_upd : ∀ (alts : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path)
    (key : Option Nat) (i : Nat),
    eraseL (updL σ' (instSel σ ch p key i alts).2).2 = (instSel σ' ch p key i alts).2
  | [], _, _, _, _ => rfl
  | t :: ts, ch, p, key, i => by
    simp only [instSel]
    split
    · exact inst_upd t ch (p ++ [i])
    · exact instSel_upd ts ch p key (i + 1)
end

end upd

/-! ## Users, flushes and teardowns -/

/-- The run event of a user effect that has not run and whose callback logs (sec-runusereffects). -/
def runEv (u : Path × Nat × UKind × Bool) : Option (Ev K V) :=
  if !u.2.2.2 && u.2.2.1.logsRun then some (.run u.1 u.2.1) else none

/-- The teardown event of a user effect that has run and has a teardown (sec-destroyeffect). -/
def tdEv (u : Path × Nat × UKind × Bool) : Option (Ev K V) :=
  if u.2.2.2 && u.2.2.1.teardown then some (.teardown u.1 u.2.1) else none

mutual
theorem flushE_events : ∀ (e : Eff K V), (flushE e).1 = (usersE e).filterMap runEv
  | .user c r k ran => by
    cases ran <;> cases h : k.logsRun <;> simp [flushE, usersE, runEv, h]
  | .slot s c ch alts key br => by simp only [flushE, usersE]; exact flushL_events br

theorem flushL_events : ∀ (es : List (Eff K V)), (flushL es).1 = (usersL es).filterMap runEv
  | [] => rfl
  | e :: es => by simp only [flushL, usersL, List.filterMap_append, flushE_events e, flushL_events es]
end

/-- A user effect with its run flag set (sec-runeffect: an effect that has run, with its teardown). -/
def setRan (b : Bool) (u : Path × Nat × UKind × Bool) : Path × Nat × UKind × Bool :=
  (u.1, u.2.1, u.2.2.1, b)

mutual
theorem flushE_users : ∀ (e : Eff K V), usersE (flushE e).2 = (usersE e).map (setRan true)
  | .user c r k ran => by cases ran <;> rfl
  | .slot s c ch alts key br => by simp only [flushE, usersE]; exact flushL_users br

theorem flushL_users : ∀ (es : List (Eff K V)), usersL (flushL es).2 = (usersL es).map (setRan true)
  | [] => rfl
  | e :: es => by simp only [flushL, usersL, List.map_append, flushE_users e, flushL_users es]
end

mutual
theorem eraseE_users : ∀ (e : Eff K V), usersE (eraseE e) = (usersE e).map (setRan false)
  | .user c r k ran => rfl
  | .slot s c ch alts key br => by simp only [eraseE, usersE]; exact eraseL_users br

theorem eraseL_users : ∀ (es : List (Eff K V)), usersL (eraseL es) = (usersL es).map (setRan false)
  | [] => rfl
  | e :: es => by simp only [eraseL, usersL, List.map_append, eraseE_users e, eraseL_users es]
end

mutual
theorem tdE_users : ∀ (e : Eff K V), tdE e = (usersE e).filterMap tdEv
  | .user c r k ran => by
    cases ran <;> cases h : k.teardown <;> simp [tdE, usersE, tdEv, h]
  | .slot s c ch alts key br => by simp only [tdE, usersE]; exact tdL_users br

theorem tdL_users : ∀ (es : List (Eff K V)), tdL es = (usersL es).filterMap tdEv
  | [] => rfl
  | e :: es => by simp only [tdL, usersL, List.filterMap_append, tdE_users e, tdL_users es]
end

mutual
theorem flushE_ran : ∀ (e : Eff K V), (∀ u ∈ usersE e, u.2.2.2 = true) → flushE e = ([], e)
  | .user c r k ran, h => by
    have : ran = true := h (c, r, k, ran) (by simp [usersE])
    subst this; rfl
  | .slot s c ch alts key br, h => by
    simp only [flushE]; rw [flushL_ran br (by simpa [usersE] using h)]

theorem flushL_ran : ∀ (es : List (Eff K V)), (∀ u ∈ usersL es, u.2.2.2 = true) → flushL es = ([], es)
  | [], _ => rfl
  | e :: es, h => by
    simp only [usersL, List.mem_append] at h
    simp only [flushL]
    rw [flushE_ran e (fun u hu => h u (Or.inl hu)), flushL_ran es (fun u hu => h u (Or.inr hu))]
    rfl
end

mutual
/-- Whether every slot of an effect tree has the key that `σ` gives (sec-updatebranchslot). -/
def keysOkE (σ : Nat → Option Nat) : Eff K V → Bool
  | .user .. => true
  | .slot s _ _ _ key br => decide (σ s = key) && keysOkL σ br

/-- `keysOkE` of a list of effects (sec-updatebranchslot). -/
def keysOkL (σ : Nat → Option Nat) : List (Eff K V) → Bool
  | [] => true
  | e :: es => keysOkE σ e && keysOkL σ es
end

mutual
theorem updE_ok (σ : Nat → Option Nat) : ∀ (e : Eff K V), keysOkE σ e = true → updE σ e = ([], e)
  | .user .., _ => rfl
  | .slot s c ch alts key br, h => by
    simp only [keysOkE, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [updE, h.1, ↓reduceIte]
    rw [updL_ok σ br h.2]

theorem updL_ok (σ : Nat → Option Nat) : ∀ (es : List (Eff K V)), keysOkL σ es = true →
    updL σ es = ([], es)
  | [], _ => rfl
  | e :: es, h => by
    simp only [keysOkL, Bool.and_eq_true] at h
    simp only [updL]
    rw [updE_ok σ e h.1, updL_ok σ es h.2]
    rfl
end

mutual
theorem keysOkE_erase (σ : Nat → Option Nat) : ∀ (e : Eff K V), keysOkE σ (eraseE e) = keysOkE σ e
  | .user .. => rfl
  | .slot s c ch alts key br => by simp only [eraseE, keysOkE]; rw [keysOkL_erase σ br]

theorem keysOkL_erase (σ : Nat → Option Nat) : ∀ (es : List (Eff K V)),
    keysOkL σ (eraseL es) = keysOkL σ es
  | [] => rfl
  | e :: es => by simp only [eraseL, keysOkL]; rw [keysOkE_erase σ e, keysOkL_erase σ es]
end

theorem runScript_ok (σ : Nat → Option Nat) (c : Path) (inh : CMap K V) (S : List (Stmt K V)) :
    ∀ (r : Nat) (own : Option (CMap K V)), keysOkL σ (runScript c inh r own S).2.2 = true := by
  induction S with
  | nil => intro r own; rfl
  | cons s ss ih =>
    intro r own
    simp only [runScript]
    have hl : ∀ xs ys : List (Eff K V), keysOkL σ (xs ++ ys) = (keysOkL σ xs && keysOkL σ ys) := by
      intro xs ys; induction xs with
      | nil => simp [keysOkL]
      | cons x xs ih' => simp [keysOkL, ih', Bool.and_assoc]
    rw [hl, ih]
    cases s <;> rfl

section ok
variable (σ : Nat → Option Nat)

theorem keysOkL_append (xs ys : List (Eff K V)) :
    keysOkL σ (xs ++ ys) = (keysOkL σ xs && keysOkL σ ys) := by
  induction xs with
  | nil => simp [keysOkL]
  | cons x xs ih => simp [keysOkL, ih, Bool.and_assoc]

mutual
theorem inst_ok : ∀ (t : Tmpl K V) (ch : List (Option (CMap K V))) (p : Path),
    keysOkL σ (inst σ ch p t).2 = true
  | .comp S b, ch, p => by
    simp only [inst]; rw [keysOkL_append, instL_ok, runScript_ok]; rfl
  | .slot s alts, ch, p => by
    simp only [inst, keysOkL, keysOkE, decide_true, Bool.true_and, Bool.and_true]
    exact instSel_ok alts ch p (σ s) 0

theorem instL_ok : ∀ (b : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path) (i : Nat),
    keysOkL σ (instL σ ch p i b).2 = true
  | [], _, _, _ => rfl
  | t :: ts, ch, p, i => by
    simp only [instL]; rw [keysOkL_append, inst_ok, instL_ok]; rfl

theorem instSel_ok : ∀ (alts : List (Tmpl K V)) (ch : List (Option (CMap K V))) (p : Path)
    (key : Option Nat) (i : Nat), keysOkL σ (instSel σ ch p key i alts).2 = true
  | [], _, _, _, _ => rfl
  | t :: ts, ch, p, key, i => by
    simp only [instSel]
    split
    · exact inst_ok t ch (p ++ [i])
    · exact instSel_ok ts ch p key (i + 1)
end
end ok

/-! ## Runs of the model -/

section run
variable {caller : List (Option (CMap K V))} {opt : Option (CMap K V)} {t : Tmpl K V}

/-- After any run, the effect tree has the shape that the instantiation with the current keys
    gives (sec-updatebranchslot, sec-instantiatecomponent): the history of the run does not
    matter, only the current keys. -/
theorem reach_shape {σ : Nat → Option Nat} {effs : List (Eff K V)} (h : Reach caller opt t σ effs) :
    eraseL effs = (mount σ caller opt t).2 := by
  induction h with
  | mount σ =>
    rw [flushL_erase]; exact inst_erase σ t _ []
  | step σ' _ ih =>
    simp only [step]
    rw [flushL_erase, updL_erase, ih]
    exact inst_upd σ' _ t _ []

/-- After any run every user effect has run (sec-flush: a flush runs the user effects that have
    not run). -/
theorem reach_ran {σ : Nat → Option Nat} {effs : List (Eff K V)} (h : Reach caller opt t σ effs) :
    ∀ u ∈ usersL effs, u.2.2.2 = true := by
  cases h with
  | mount σ => intro u hu; rw [flushL_users] at hu; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu; rfl
  | step σ' _ =>
    intro u hu; simp only [step] at hu
    rw [flushL_users] at hu; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu; rfl

theorem users_of_shape {effs : List (Eff K V)} {l : List (Path × Nat × UKind × Bool)}
    (hs : (usersL effs).map (setRan false) = l) (hr : ∀ u ∈ usersL effs, u.2.2.2 = true) :
    usersL effs = l.map (setRan true) := by
  rw [← hs, List.map_map]
  conv => lhs; rw [← List.map_id (usersL effs)]
  apply List.map_congr_left
  intro u hu
  obtain ⟨c, r, k, ran⟩ := u
  have := hr _ hu; simp at this; subst this; rfl

/-- The user effects of a reachable state are those of the instantiation with the current keys,
    all of which have run. -/
theorem reach_users {σ : Nat → Option Nat} {effs : List (Eff K V)} (h : Reach caller opt t σ effs) :
    usersL effs = (usersL (mount σ caller opt t).2).map (setRan true) := by
  apply users_of_shape _ (reach_ran h)
  rw [← eraseL_users, reach_shape h]

/-! ### Mount -/

/-- What a mount and its first flush log: the events of the instantiation (component.instance.order),
    then the callbacks of the user effects in post-order (lifecycle.onmount.timing). -/
theorem mount_runs (σ : Nat → Option Nat) :
    (flushL (mount σ caller opt t).2).1 =
      (usersL (mount σ caller opt t).2).filterMap
        (fun u => if u.2.2.1.logsRun then some (.run u.1 u.2.1) else none) := by
  have hX : usersL (mount σ caller opt t).2 = (usersL (mount σ caller opt t).2).map (setRan false) := by
    rw [← eraseL_users]; simp only [mount]; rw [inst_erase]
  rw [flushL_events]
  conv => lhs; rw [hX]
  conv => rhs; rw [hX]
  rw [List.filterMap_map, List.filterMap_map]
  congr 1

/-- lifecycle.onmount.order, lifecycle.onmount.effect, component.instance.effects-order,
    reactivity.effect.order-mount: the callbacks that the flush after a mount runs are in
    post-order of the instances: an instance's after those of the instances inside it, instances
    in document order, an instance's own in the order of their registration. -/
theorem mount_runs_order (σ : Nat → Option Nat) :
    (flushL (mount σ caller opt t).2).1.Pairwise (fun a b => PostOrd a.pos b.pos) := by
  rw [mount_runs]
  refine List.Pairwise.filterMap _ (fun a a' h b hb b' hb' => ?_) (inst_post σ t _ [])
  split at hb <;> split at hb' <;> simp at hb hb'
  subst hb; subst hb'; exact h

/-- component.instance.order: the events of the instantiation of a mount are in pre-order. -/
theorem mount_init_order (σ : Nat → Option Nat) :
    (mount σ caller opt t).1.Pairwise (fun a b => PreOrd a.pos b.pos) :=
  inst_pre σ t _ []

/-- A second flush runs nothing: each user effect runs once. This holds by the encoding (the
    modelled user effects read no signal and the run flag is never reset), so the Untrack of
    lifecycle.onmount.untracked is a modelling assumption, not proved here (reactivity.effect.no-dependencies). -/
theorem flush_once (effs : List (Eff K V)) : (flushL (flushL effs).2).1 = [] := by
  rw [flushL_ran]
  intro u hu; rw [flushL_users] at hu; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu; rfl

/-! ### Unmount -/

/-- lifecycle.ondestroy, lifecycle.onmount.cleanup, lifecycle.ondestroy.after-removal,
    component.unmount: in any reachable state, `unmount` removes the DOM of the root instance and
    then runs exactly the teardowns of the user effects of the current instances that have one
    (each `onDestroy` callback, each function returned by an `onMount` callback, each `$effect`
    teardown), once, in post-order. -/
theorem unmount_spec {σ : Nat → Option Nat} {effs : List (Eff K V)} (h : Reach caller opt t σ effs) :
    unmount effs = .removed [] :: (usersL (mount σ caller opt t).2).filterMap
      (fun u => if u.2.2.1.teardown then some (.teardown u.1 u.2.1) else none) := by
  simp only [unmount]
  rw [tdL_users, reach_users h, List.filterMap_map]
  congr 1

/-- **`unmount` before the first flush runs no callback** (lifecycle.ondestroy,
    lifecycle.onmount.timing, lifecycle.onmount.untracked): directly after `mount`, no user effect
    has run, so `unmount` removes the DOM and calls no `onDestroy` callback and no teardown. -/
theorem unmount_before_flush (σ : Nat → Option Nat) :
    unmount (mount σ caller opt t).2 = [.removed []] := by
  have hX : usersL (mount σ caller opt t).2 = (usersL (mount σ caller opt t).2).map (setRan false) := by
    rw [← eraseL_users]; simp only [mount]; rw [inst_erase]
  simp only [unmount]
  rw [tdL_users, hX, List.filterMap_map]
  have : (tdEv ∘ setRan false : Path × Nat × UKind × Bool → Option (Ev K V)) = fun _ => none := by
    funext u; simp [tdEv, setRan]
  rw [this]
  simp

/-- lifecycle.ondestroy.order: the teardowns that `unmount` runs are in post-order of the
    instances, and all of them follow the removal of the DOM (lifecycle.ondestroy.after-removal). -/
theorem unmount_order {σ : Nat → Option Nat} {effs : List (Eff K V)} (h : Reach caller opt t σ effs) :
    ∃ tds, unmount effs = .removed [] :: tds ∧ tds.Pairwise (fun a b => PostOrd a.pos b.pos) := by
  refine ⟨_, unmount_spec h, ?_⟩
  refine List.Pairwise.filterMap _ (fun a a' h b hb b' hb' => ?_) (inst_post σ t _ [])
  split at hb <;> split at hb' <;> simp at hb hb'
  subst hb; subst hb'; exact h

/-! ### Updates -/

/-- component.dynamic.same: a step whose keys are the current ones creates, destroys and runs
    nothing, and keeps every effect (that no user effect runs again is by the encoding, see
    `flush_once`). -/
theorem step_same {σ : Nat → Option Nat} {effs : List (Eff K V)} (h : Reach caller opt t σ effs) :
    step σ effs = ([], effs) := by
  have hok : keysOkL σ effs = true := by
    rw [← keysOkL_erase, reach_shape h]; exact inst_ok σ t _ []
  simp only [step]
  rw [updL_ok σ effs hok]
  simp only
  rw [flushL_ran effs (reach_ran h)]
  rfl

/-- The callbacks that a step runs are in post-order (reactivity.effect.order-mount for the
    instances that the step creates), and they are those of the user effects created by the step. -/
theorem step_runs_order {σ : Nat → Option Nat} {effs : List (Eff K V)}
    (h : Reach caller opt t σ effs) (σ' : Nat → Option Nat) :
    (flushL (updL σ' effs).2).1.Pairwise (fun a b => PostOrd a.pos b.pos) := by
  rw [flushL_events]
  have hshape : (usersL (updL σ' effs).2).map (setRan false) = usersL (mount σ' caller opt t).2 := by
    rw [← eraseL_users, updL_erase, reach_shape h]; exact congrArg usersL (inst_upd σ' σ t _ [])
  have hpw := inst_post σ' t (opt :: caller) []
  simp only [mount] at hshape
  rw [← hshape, List.pairwise_map] at hpw
  refine List.Pairwise.filterMap _ (fun a a' hr b hb b' hb' => ?_) hpw
  simp only [runEv] at hb hb'
  split at hb <;> split at hb' <;> simp at hb hb'
  subst hb; subst hb'; exact hr

end run

/-! ## Slots -/

/-- component.dynamic.same, if.update.same (sec-updatebranchslot step 1): a slot whose new key is
    SameValueZero to its key keeps its branch, whose effects are updated in place; no instance of
    the slot is created or destroyed. -/
theorem slot_same (σ' : Nat → Option Nat) (s : Nat) (c : Path) (ch : List (Option (CMap K V)))
    (alts : List (Tmpl K V)) (key : Option Nat) (br : List (Eff K V)) (h : σ' s = key) :
    updE σ' (.slot s c ch alts key br) = ((updL σ' br).1, .slot s c ch alts key (updL σ' br).2) := by
  simp [updE, h]

/-- component.dynamic.switch, component.dynamic.nullish, lifecycle.ondestroy.after-removal
    (sec-updatebranchslot steps 3 and 4, sec-destroyeffect): when the key of a slot changes, the
    instances of the new branch are created first (pre-order, all inside the new branch), then the
    DOM of the old branch is removed, then the teardowns of the instances of the old branch run, in
    post-order. Here the old branch has the shape that the instantiation of its key gives (as in
    every reachable state, `reach_shape`) and all its user effects have run (`reach_ran`). -/
theorem slot_switch (σ σ' : Nat → Option Nat) (s : Nat) (c : Path) (ch : List (Option (CMap K V)))
    (alts : List (Tmpl K V)) (a : Nat) (br : List (Eff K V))
    (hb : eraseL br = (instSel σ ch c (some a) 0 alts).2) (hr : ∀ u ∈ usersL br, u.2.2.2 = true)
    (ha : a < alts.length) (hne : σ' s ≠ some a) :
    ∃ tds, (updE σ' (.slot s c ch alts (some a) br)).1 =
        (instSel σ' ch c (σ' s) 0 alts).1 ++ .removed (c ++ [a]) :: tds ∧
      (instSel σ' ch c (σ' s) 0 alts).1.Pairwise (fun x y => PreOrd x.pos y.pos) ∧
      (∀ e ∈ (instSel σ' ch c (σ' s) 0 alts).1, ∃ a' p', σ' s = some a' ∧ e.pos.1 = c ++ a' :: p') ∧
      tds = (usersL (instSel σ ch c (some a) 0 alts).2).filterMap
        (fun u => if u.2.2.1.teardown then some (.teardown u.1 u.2.1) else none) ∧
      tds.Pairwise (fun x y => PostOrd x.pos y.pos) ∧
      (∀ e ∈ tds, ∃ p', e.pos.1 = c ++ a :: p') := by
  have hu : usersL br = (usersL (instSel σ ch c (some a) 0 alts).2).map (setRan true) := by
    apply users_of_shape _ hr; rw [← eraseL_users, hb]
  have htd : tdL br = (usersL (instSel σ ch c (some a) 0 alts).2).filterMap
      (fun u => if u.2.2.1.teardown then some (.teardown u.1 u.2.1) else none) := by
    rw [tdL_users, hu, List.filterMap_map]; rfl
  refine ⟨tdL br, ?_, instSel_pre σ' alts ch c (σ' s) 0, (instSel_paths σ' alts ch c (σ' s) 0).1,
    htd, ?_, ?_⟩
  · simp [updE, hne, destroyBranch, hasAlt, ha]
  · rw [htd]
    refine List.Pairwise.filterMap _ (fun x x' h y hy y' hy' => ?_) (instSel_post σ alts ch c (some a) 0)
    split at hy <;> split at hy' <;> simp at hy hy'
    subst hy; subst hy'; exact h
  · intro e he
    rw [htd] at he
    obtain ⟨u, hu', he'⟩ := List.mem_filterMap.mp he
    obtain ⟨a', p', ha', hp⟩ := (instSel_paths σ alts ch c (some a) 0).2 u hu'
    cases ha'
    split at he' <;> simp at he'
    subst he'; exact ⟨p', hp⟩

/-! ## mount and the context option -/

/-- Context scoping for a mount (sec-mount, sec-getcontextmap): a context-reading statement of an
    instance of the mounted tree reads the map of the root context (the `context` option, or the
    map inherited from the component that calls `mount`, `inherit (opt :: caller)`) with the
    `setContext` calls of the ancestors of the instance and then those of its own script before it
    applied (context.get, context.get.nearest, context.set.own-component,
    context.set.no-effect-on-ancestors, context.has, context.all). For context.parent.render-tree
    this covers content placed as a slot of the component that renders it: `Tmpl` has no snippets
    and no place where they are declared, so that a snippet passed to a child and rendered there is
    a slot of the child is a modelling assumption of the encoding. -/
theorem mount_read (σ : Nat → Option Nat) (caller : List (Option (CMap K V)))
    (opt : Option (CMap K V)) (t : Tmpl K V) (e : Ev K V) (he : e ∈ (mount σ caller opt t).1)
    (hr : e.isRead = true) :
    ∃ c A S j s, Loc σ [] t c A S ∧ S[j]? = some s ∧
      readEv c j (applySets ((A.map setsOf).flatten ++ setsOf (S.take j))
        (ctxMap (inherit caller) opt)) s = some e := by
  have := inst_read σ t (opt :: caller) [] e he hr
  rwa [inherit_cons] at this

/-- context.mount-option, component.mount.context: with the `context` option, the events of the
    mounted tree do not depend on the component contexts current when `mount` is called. -/
theorem mount_option_isolation (σ : Nat → Option Nat) (caller₁ caller₂ : List (Option (CMap K V)))
    (m : CMap K V) (t : Tmpl K V) :
    (mount σ caller₁ (some m) t).1 = (mount σ caller₂ (some m) t).1 :=
  inst_events_inherit σ t _ _ [] rfl

/-- component.mount.context-parent: without the `context` option, a tree mounted while a component
    context is current sees what that component sees, as if it was rendered by that component. -/
theorem mount_context_parent (σ : Nat → Option Nat) (caller : List (Option (CMap K V)))
    (t : Tmpl K V) : (mount σ caller none t).1 = (inst σ caller [] t).1 :=
  inst_events_inherit σ t _ _ [] rfl

/-! ## A literal reading of GetContextMap -/

/-- GetContextMap step 3 read literally (sec-getcontextmap): "if ctx.[[Contexts]] is empty", with
    a created map that has no entries counted as empty, so that the search goes on past it. -/
def inheritLit : List (Option (CMap K V)) → CMap K V
  | [] => []
  | some m :: ch => if m.isEmpty then inheritLit ch else m
  | none :: ch => inheritLit ch

/-- The literal reading of GetContextMap step 3 contradicts context.mount-option: with
    `mount(App, { context: new Map() })` called by a component that set a key, the literal reading
    makes the key visible to the mounted tree (the empty map of the root context is skipped),
    where the requirement says that the given entries are the only inherited ones. The model, like
    the reference implementation (`get_parent_context` tests `c === null`), takes "empty" to mean
    "not created", which satisfies the requirement (`mount_option_isolation`). -/
theorem getContextMap_literal_leaks :
    inheritLit ([some [], some [((), ())]] : List (Option (CMap Unit Unit))) = [((), ())] ∧
      inherit ([some [], some [((), ())]] : List (Option (CMap Unit Unit))) = [] :=
  ⟨rfl, rfl⟩

end SvelteRender.Comp
