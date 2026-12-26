/-
  Annex D.1, package 06-props-09: the lifetime of `$inspect` (inspect.destroy).

  `Rel s s'` is what every part of a program, every flush and every destruction does to the `$inspect` effects and
  to the effect tree: an effect stays destroyed, its kind and its place stay, a `$inspect` without dependencies
  (`Off`) stays so and is never run again, and when an effect is destroyed, every `$inspect` that was below it
  (`Under`) has no dependencies any more. `Rel` is transitive, so it holds for every history.

  Clause references: sec-evaluateinspect, sec-inspect-rune-client, sec-destroyeffect, sec-destroyeffectchildren,
  sec-runeffect, sec-runteardown, sec-flush.
-/
import SvelteReactivity.Pkg06Props09
import SvelteReactivity.Pkg06Props08Calls

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg06Props09

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg06Props08

variable {P : Type} [DecidableEq P]

/-! ### A `$inspect` without dependencies -/

/-- The `$inspect` effect number `i` has no dependencies and is not dirty (step 3 of sec-destroyeffect). -/
def Off (w : W P) (i : Nat) : Prop := ∃ x : Insp P, w.insps[i]? = some x ∧ x.rcd.deps = [] ∧ x.rcd.stale = false

/-- From `w` to `w'`, no event of a `$inspect` without dependencies is added (sec-isdirty). -/
def Silent (w w' : W P) : Prop :=
  w.insps.length ≤ w'.insps.length ∧ ∃ l, w'.trace = w.trace ++ l ∧ ∀ i, Off w i → Off w' i ∧ ∀ e ∈ l, ¬ e.of i

theorem Silent.refl (w : W P) : Silent w w := ⟨Nat.le_refl _, [], by simp, fun _ h => ⟨h, by simp⟩⟩

theorem Silent.trans {a b c : W P} (h1 : Silent a b) (h2 : Silent b c) : Silent a c := by
  obtain ⟨n1, l1, t1, k1⟩ := h1
  obtain ⟨n2, l2, t2, k2⟩ := h2
  refine ⟨Nat.le_trans n1 n2, l1 ++ l2, by rw [t2, t1, List.append_assoc], fun i hi => ?_⟩
  obtain ⟨a1, a2⟩ := k1 i hi
  obtain ⟨b1, b2⟩ := k2 i a1
  exact ⟨b1, fun e he => (List.mem_append.mp he).elim (a2 e) (b2 e)⟩

/-- A step that touches neither the `$inspect` effects nor the trace. -/
theorem Silent.same {w w' : W P} (hi : w'.insps = w.insps) (ht : w'.trace = w.trace) : Silent w w' :=
  ⟨by rw [hi]; exact Nat.le_refl _, [], by rw [ht, List.append_nil], fun i h => ⟨by unfold Off; rw [hi]; exact h, by simp⟩⟩

/-- A step that adds an event of the program. -/
theorem Silent.event {w w' : W P} (hi : w'.insps = w.insps) (e : Ev P) (he : ¬ e.insp) (ht : w'.trace = w.trace ++ [e]) :
    Silent w w' := by
  refine ⟨by rw [hi]; exact Nat.le_refl _, [e], ht, fun i h => ⟨by unfold Off; rw [hi]; exact h, fun e' h' => ?_⟩⟩
  simp only [List.mem_singleton] at h'; subst h'
  cases e' <;> simp_all [Ev.of, Ev.insp]

theorem Off.lt {w : W P} {i : Nat} (h : Off w i) : i < w.insps.length := by
  obtain ⟨x, hx, _⟩ := h; exact lt_of_some hx

theorem Off.clean {E : Env P} {w : W P} {i : Nat} {x : Insp P} (h : Off w i) (hx : w.insps[i]? = some x) :
    needs E w x.rcd = false := by
  obtain ⟨y, hy, hd, hs⟩ := h
  rw [hx] at hy; cases hy
  simp [needs, hd, hs]

/-- The events of one `$inspect` are not those of another. -/
theorem of_ne {e : Ev P} {i j : Nat} (h : e.of i) (hij : j ≠ i) : ¬ e.of j := by
  intro hj
  cases e <;> simp only [Ev.of] at h hj <;> exact hij (hj.symm.trans h)

theorem runInsp_silent (C : Ctx P) (i : Nat) (x : Insp P) (w : W P) (hx : w.insps[i]? = some x) (hn : ¬ Off w i) :
    Silent w (runInsp C i x w).2 := by
  have hlt := lt_of_some hx
  have hget : ∀ j, (runInsp C i x w).2.insps[j]? = if j = i then some _ else w.insps[j]? := fun j => lset_get _ _ _ _ hlt
  refine ⟨?_, (inspRun C i x.I x.initial (w.enter .eager) w.σ).evs, rfl, fun j hj => ?_⟩
  · refine Nat.le_of_not_lt fun h => ?_
    have h1 := hget (runInsp C i x w).2.insps.length
    rw [List.getElem?_eq_none (Nat.le_refl _)] at h1
    split at h1
    · cases h1
    · rw [List.getElem?_eq_getElem h] at h1; cases h1
  · have hji : j ≠ i := fun h => hn (h ▸ hj)
    refine ⟨?_, fun e he => of_ne ((inspRun_block C i x.I x.initial (w.enter .eager) w.σ).of e he).1 hji⟩
    obtain ⟨y, hy, h2⟩ := hj
    exact ⟨y, by rw [hget, ite_eq_right hji]; exact hy, h2⟩

theorem after_silent {α : Type} (E : Env P) (m : M P α) (w : W P) : Silent w (after E m w) := by
  refine ⟨by simp [after], [], by simp [after], fun i ⟨x, hx, hd, hs⟩ => ⟨⟨_, after_get E m w i x hx, hd, ?_⟩, by simp⟩⟩
  simp [Rec.mark, hd, hs]

theorem evalInspect_silent (C : Ctx P) (I : Inspect P) (w : W P) : Silent w (evalInspect C I w).2 := by
  have h0 : Silent w { w with insps := w.insps ++ [⟨I, true, ⟨[], w.cur, true⟩⟩] } := by
    refine ⟨by simp, [], by simp, fun i h => ⟨?_, by simp⟩⟩
    obtain ⟨x, hx, h2⟩ := h
    exact ⟨x, by simpa [List.getElem?_append_left (lt_of_some hx)] using hx, h2⟩
  have hx : ({ w with insps := w.insps ++ [⟨I, true, ⟨[], w.cur, true⟩⟩] } : W P).insps[w.insps.length]? = some ⟨I, true, ⟨[], w.cur, true⟩⟩ := by simp
  have h1 := h0.trans (runInsp_silent C w.insps.length ⟨I, true, ⟨[], w.cur, true⟩⟩ { w with insps := w.insps ++ [⟨I, true, ⟨[], w.cur, true⟩⟩] } hx
    (fun ⟨x, h2, _, h3⟩ => by rw [hx] at h2; cases h2; cases h3))
  unfold evalInspect
  dsimp only
  split <;> (rename_i heq; rw [heq] at h1; exact h1)

theorem evalInspect_length (C : Ctx P) (I : Inspect P) (w : W P) : w.insps.length < (evalInspect C I w).2.insps.length := by
  have h1 : (evalInspect C I w).2 = (runInsp C w.insps.length ⟨I, true, ⟨[], w.cur, true⟩⟩ { w with insps := w.insps ++ [⟨I, true, ⟨[], w.cur, true⟩⟩] }).2 := by
    unfold evalInspect; dsimp only
    split <;> (rename_i heq; exact (congrArg Prod.snd heq).symm)
  refine Nat.lt_of_not_le fun h => ?_
  have h2 : (evalInspect C I w).2.insps[w.insps.length]? = none := List.getElem?_eq_none h
  rw [h1] at h2
  unfold runInsp at h2
  dsimp only at h2
  rw [lset_get _ _ _ _ (by simp)] at h2
  simp at h2

theorem unlink_silent (k : NK) (w : W P) : Silent w (unlink k w) := by
  unfold unlink
  split
  · rename_i i
    split
    · rename_i x hx
      have hlt := lt_of_some hx
      have hget := fun j => lset_get w.insps i j { x with rcd := noDeps x.rcd } hlt
      refine ⟨?_, [], by simp, fun j ⟨y, hy, h2⟩ => ⟨?_, by simp⟩⟩
      · exact Nat.le_of_not_lt fun h => by
          have h1 := hget (lset w.insps i { x with rcd := noDeps x.rcd }).length
          rw [List.getElem?_eq_none (Nat.le_refl _)] at h1
          split at h1
          · cases h1
          · rw [List.getElem?_eq_getElem h] at h1; cases h1
      · by_cases hj : j = i
        · exact ⟨_, (hget j).trans (ite_eq_left hj), rfl, rfl⟩
        · exact ⟨y, by dsimp only; rw [hget, ite_eq_right hj]; exact hy, h2⟩
    · exact Silent.refl w
  · split
    · exact Silent.same rfl rfl
    · exact Silent.refl w
  · exact Silent.refl w

theorem unlink_off (w : W P) (i : Nat) (h : i < w.insps.length) : Off (unlink (.insp i) w) i := by
  unfold unlink
  dsimp only
  rw [List.getElem?_eq_getElem h]
  exact ⟨_, (lset_get _ _ _ _ h).trans (ite_eq_left rfl), rfl, rfl⟩

theorem srvStep_of {α β : Type} {E : Env P} {i : Nat} (m : M P α) (h : H P) (σ : Nat → SV P) (evs : List (Ev P))
    (f : α → H P → (Nat → SV P) → Except Err β × List (Ev P) × H P × (Nat → SV P))
    (he : ∀ e ∈ evs, e.of i) (hf : ∀ a h σ, ∀ e ∈ (f a h σ).2.1, e.of i) : ∀ e ∈ (srvStep E m h σ evs f).2.1, e.of i := by
  unfold srvStep
  dsimp only
  split
  · intro e hm
    exact (List.mem_append.mp hm).elim (he e) (hf _ _ _ e)
  · exact he

theorem srvInspect_silent (C : Ctx P) (I : Inspect P) (w : W P) : Silent w (srvInspect C I w).2 := by
  have hev : ∃ l, (srvInspect C I w).2.trace = w.trace ++ l ∧ ∀ e ∈ l, e.of w.insps.length := by
    refine ⟨_, rfl, ?_⟩
    split
    · refine srvStep_of _ _ _ _ _ (by simp [Ev.of]) fun fv h σ => srvStep_of _ _ _ _ _ (by simp [Ev.of]) fun vs h σ => ?_
      split
      · simp
      · exact srvStep_of _ _ _ _ _ (by simp [Ev.of]) (by simp)
    · exact srvStep_of _ _ _ _ _ (by simp [Ev.of]) fun vs h σ => srvStep_of _ _ _ _ _ (by simp [Ev.of]) (by simp)
  obtain ⟨l, h1, h2⟩ := hev
  refine ⟨by simp [srvInspect], l, h1, fun i h => ⟨?_, fun e he => of_ne (h2 e he) (Nat.ne_of_lt h.lt)⟩⟩
  obtain ⟨x, hx, h3⟩ := h
  exact ⟨x, by simpa [srvInspect, List.getElem?_append_left (lt_of_some hx)] using hx, h3⟩

/-! ### The effect tree -/

/-- The `$inspect` number `i` is the effect `a` or a descendant of it, through effects that are not destroyed and,
  below `a`, are not roots: the effects that DestroyEffect(a) destroys (sec-destroyeffect, sec-destroyeffectchildren). -/
inductive Under (s : S P) : Nat → Nat → Prop
  | here {a i : Nat} {nd : Node} : s.nodes[a]? = some nd → nd.dead = false → nd.kind = .insp i → i < s.w.insps.length → Under s a i
  | step {a b i : Nat} {na nb : Node} : s.nodes[a]? = some na → na.dead = false → s.nodes[b]? = some nb → nb.dead = false →
      nb.parent = some a → nb.kind ≠ .root → Under s b i → Under s a i

theorem isDead_eq {s : S P} {a : Nat} {nd : Node} (h : s.nodes[a]? = some nd) : s.isDead a = nd.dead := by simp [S.isDead, h]

theorem Under.alive {s : S P} {a i : Nat} (h : Under s a i) : ∃ nd, s.nodes[a]? = some nd ∧ nd.dead = false := by
  cases h with
  | here h1 h2 => exact ⟨_, h1, h2⟩
  | step h1 h2 => exact ⟨_, h1, h2⟩

/-- What becomes of an effect of the tree (sec-reactivity-effect-records): it keeps its kind, it stays destroyed,
  and, unless it is a root, it keeps its parent. -/
def Kept (nd nd' : Node) : Prop :=
  nd'.kind = nd.kind ∧ (nd.dead = true → nd'.dead = true) ∧ (nd.kind ≠ .root → ∀ p, nd.parent = some p → nd'.parent = some p)

theorem Kept.refl (nd : Node) : Kept nd nd := ⟨rfl, id, fun _ _ h => h⟩

theorem Kept.trans {a b c : Node} (h1 : Kept a b) (h2 : Kept b c) : Kept a c :=
  ⟨h2.1.trans h1.1, fun h => h2.2.1 (h1.2.1 h), fun h p hp => h2.2.2 (by rw [h1.1]; exact h) p (h1.2.2 h p hp)⟩

/-- What every part of a program does: see the header. -/
structure Rel (s s' : S P) : Prop where
  silent : Silent s.w s'.w
  nodes : ∀ (a : Nat) (nd : Node), s.nodes[a]? = some nd → ∃ nd', s'.nodes[a]? = some nd' ∧ Kept nd nd'
  die : ∀ a i, Under s a i → s'.isDead a = true → Off s'.w i

theorem Off.mono {s s' : S P} (h : Rel s s') {i : Nat} (hi : Off s.w i) : Off s'.w i := by
  obtain ⟨_, _, _, k⟩ := h.silent; exact (k i hi).1

/-- After any part of a program, a `$inspect` below an effect is still below it, or is destroyed. -/
theorem Under.pass {s s' : S P} (h : Rel s s') {a i : Nat} (hu : Under s a i) : Off s'.w i ∨ Under s' a i := by
  have whole := h.die a i hu
  induction hu with
  | @here a i nd h1 h2 h3 h4 =>
    obtain ⟨nd', k1, k2, _, _⟩ := h.nodes a nd h1
    cases hd : nd'.dead with
    | true => exact Or.inl (whole (by rw [isDead_eq k1, hd]))
    | false => exact Or.inr (.here k1 hd (k2.trans h3) (Nat.lt_of_lt_of_le h4 h.silent.1))
  | @step a b i na nb h1 h2 h3 h4 h5 h6 hb ih =>
    obtain ⟨na', k1, _⟩ := h.nodes a na h1
    obtain ⟨nb', l1, l2, _, l4⟩ := h.nodes b nb h3
    cases hd : na'.dead with
    | true => exact Or.inl (whole (by rw [isDead_eq k1, hd]))
    | false =>
      rcases ih (h.die b i hb) with ho | hu
      · exact Or.inl ho
      · obtain ⟨nd, m1, m2⟩ := hu.alive
        rw [l1] at m1; cases m1
        exact Or.inr (.step k1 hd l1 m2 (l4 h6 a h5) (by rw [l2]; exact h6) hu)

theorem Rel.trans {a b c : S P} (h1 : Rel a b) (h2 : Rel b c) : Rel a c := by
  refine ⟨h1.silent.trans h2.silent, fun x nd hx => ?_, fun x i hu hd => ?_⟩
  · obtain ⟨n1, k1, k2⟩ := h1.nodes x nd hx
    obtain ⟨n2, l1, l2⟩ := h2.nodes x n1 k1
    exact ⟨n2, l1, k2.trans l2⟩
  · rcases hu.pass h1 with ho | hu'
    · exact ho.mono h2
    · exact h2.die x i hu' hd

/-- A step after which every effect that was alive is alive. -/
theorem Rel.alive {s s' : S P} (hs : Silent s.w s'.w) (hn : ∀ (a : Nat) (nd : Node), s.nodes[a]? = some nd →
    ∃ nd', s'.nodes[a]? = some nd' ∧ Kept nd nd' ∧ nd'.dead = nd.dead) : Rel s s' := by
  refine ⟨hs, fun a nd h => ?_, fun a i hu hd => ?_⟩
  · obtain ⟨nd', h1, h2, _⟩ := hn a nd h
    exact ⟨nd', h1, h2⟩
  · obtain ⟨nd, h1, h2⟩ := hu.alive
    obtain ⟨nd', k1, _, k3⟩ := hn a nd h1
    rw [isDead_eq k1, k3, h2] at hd; cases hd

/-- A step that does not change the tree. -/
theorem Rel.same {s s' : S P} (hs : Silent s.w s'.w) (hn : s'.nodes = s.nodes) : Rel s s' :=
  Rel.alive hs fun a nd h => ⟨nd, by rw [hn]; exact h, Kept.refl nd, rfl⟩

theorem Rel.refl (s : S P) : Rel s s := Rel.same (Silent.refl _) rfl

theorem Rel.push {s : S P} {w : W P} (hs : Silent s.w w) (nd : Node) : Rel s (S.push { s with w := w } nd) := by
  refine Rel.alive hs fun a n h => ⟨n, ?_, Kept.refl n, rfl⟩
  simpa [S.push, List.getElem?_append_left (lt_of_some h)] using h

theorem upd_get (s : S P) (n : Nat) (f : Node → Node) (a : Nat) :
    (s.upd n f).nodes[a]? = if a = n then (s.nodes[a]?).map f else s.nodes[a]? := by
  unfold S.upd
  split
  · rename_i nd h
    dsimp only
    rw [lset_get _ _ _ _ (lt_of_some h)]
    by_cases ha : a = n
    · subst ha; simp [h]
    · simp [ha]
  · rename_i h
    by_cases ha : a = n
    · subst ha; simp [h]
    · simp [ha]

theorem upd_w (s : S P) (n : Nat) (f : Node → Node) : (s.upd n f).w = s.w := by unfold S.upd; split <;> rfl

theorem Rel.upd (s : S P) (n : Nat) (f : Node → Node)
    (hf : ∀ nd, s.nodes[n]? = some nd → Kept nd (f nd) ∧ (f nd).dead = nd.dead) : Rel s (s.upd n f) := by
  refine Rel.alive (by rw [upd_w]; exact Silent.refl _) fun a nd h => ?_
  rw [upd_get]
  by_cases ha : a = n
  · subst ha
    exact ⟨f nd, by simp [h], (hf nd h).1, (hf nd h).2⟩
  · exact ⟨nd, by simp [ha, h], Kept.refl nd, rfl⟩

theorem Rel.attach (s : S P) (n : Nat) (p : Option Nat) : Rel s (s.attach n p) := by
  refine Rel.upd s n _ fun nd _ => ?_
  split
  · rename_i h
    refine ⟨⟨rfl, id, fun _ q hq => ?_⟩, rfl⟩
    rw [hq] at h; cases h
  · exact ⟨Kept.refl nd, rfl⟩

theorem Rel.setTd (s : S P) (n : Nat) (t : Option Nat) : Rel s (s.setTd n t) :=
  Rel.upd s n _ fun _ _ => ⟨⟨rfl, id, fun _ _ h => h⟩, rfl⟩

theorem Rel.detach (s : S P) (n : Nat) (h : s.isRoot n = true) : Rel s (s.detach n) := by
  refine Rel.upd s n _ fun nd hn => ⟨⟨rfl, id, fun hk => ?_⟩, rfl⟩
  simp only [S.isRoot, hn, Option.map_some, decide_eq_true_eq, Option.some.injEq] at h
  exact absurd h hk

/-- A step that changes the memory, the reads or the record of a user effect only. -/
theorem Rel.quiet {s s' : S P} (hi : s'.w.insps = s.w.insps) (ht : s'.w.trace = s.w.trace) (hn : s'.nodes = s.nodes) : Rel s s' :=
  Rel.same (Silent.same hi ht) hn

theorem Rel.leave (s0 s : S P) : Rel s (leave s0 s) := Rel.quiet rfl rfl rfl

/-! ### Programs -/

/-- What the theorems need of `flushSync()` and DestroyEffect: they are parts of a program, and an effect that is
  destroyed is destroyed. -/
structure Low.Ok (L : Low P) : Prop where
  flush : ∀ s, Rel s (L.flush s).2
  destroy : ∀ n c s, Rel s (L.destroy n c s).2
  dead : ∀ n c s, (L.destroy n c s).1 = none → n < s.nodes.length → (L.destroy n c s).2.isDead n = true

theorem evalI_rel (E : U P) (c : Cur) (I : Inspect P) (s : S P) : Rel s (evalI E c I s).2 := by
  unfold evalI
  split
  · exact Rel.refl s
  · split
    · exact Rel.same ((srvInspect_silent E.C I s.w).trans (Silent.same rfl rfl)) rfl
    · split
      · exact Rel.refl s
      · dsimp only
        have h := evalInspect_silent E.C I s.w
        split
        · exact Rel.push h _
        · exact Rel.same (h.trans (unlink_silent _ _)) rfl

theorem stopAll_rel {L : Low P} (hL : L.Ok) : ∀ (as : List Nat) (c : Cur) (s : S P), Rel s (stopAll L.destroy as c s).2
  | [], _, s => Rel.refl s
  | a :: as, c, s => by
    unfold stopAll
    have h := hL.destroy a c s
    split
    · rename_i heq; rw [heq] at h; exact h.trans (Rel.leave s _)
    · rename_i heq; rw [heq] at h; exact (h.trans (Rel.leave s _)).trans (stopAll_rel hL as c _)

/-- The runs of eager effects, with what their callbacks destroy, are a part of a program (inspect.destroy). -/
theorem notify_rel (E : U P) {L : Low P} (hL : L.Ok) (td : Bool) : ∀ (is : List Nat) (s : S P), Rel s (notify E L td is s).2
  | [], s => Rel.refl s
  | i :: is, s => by
    unfold notify
    split
    · exact notify_rel E hL td is s
    · rename_i x hx
      split
      · rename_i hneed
        have h1 : Rel s { s with w := (runInsp E.C i x s.w).2 } :=
          Rel.same (runInsp_silent E.C i x s.w hx (fun h => by rw [h.clean hx] at hneed; cases hneed)) rfl
        split
        · exact h1
        · have h2 := h1.trans (stopAll_rel hL (stops E i x s.w (runInsp E.C i x s.w).2.h) ⟨some (s.nodes.findIdx (fun nd => nd.kind = .insp i)), td⟩ _)
          dsimp only
          split
          · exact h2
          · exact h2.trans (notify_rel E hL td is _)
      · exact notify_rel E hL td is s

theorem opS_rel {α : Type} (E : U P) {L : Low P} (hL : L.Ok) (m : M P α) (c : Cur) (s : S P) : Rel s (opS E L m c s).2 := by
  have h1 : Rel s { s with w := after E.C.E m s.w } := Rel.same (after_silent E.C.E m s.w) rfl
  unfold opS
  dsimp only
  split
  · exact h1.trans (Rel.quiet rfl rfl rfl)
  · exact (h1.trans (notify_rel E hL c.td _ _)).trans (Rel.quiet rfl rfl rfl)

theorem runPg_rel (E : U P) {L : Low P} (hL : L.Ok) : ∀ (p : Pg P) (c : Cur) (s : S P), Rel s (runPg E L p c s).2 := by
  intro p
  induction p with
  | done r => exact fun c s => Rel.refl s
  | op m k ih =>
    intro c s
    unfold runPg
    exact (opS_rel E hL m c s).trans (ih _ c _)
  | say vs k ih =>
    intro c s
    unfold runPg
    refine Rel.trans ?_ (ih c _)
    exact Rel.same (Silent.event rfl (.say vs s.w.h) (by simp [Ev.insp]) rfl) rfl
  | inspect I k ih => exact fun c s => (evalI_rel E c I s).trans (ih _ c _)
  | call b k ihb ihk => exact fun c s => (ihb c s).trans (ihk _ c _)
  | traced b l k ihb ihl ihk =>
    intro c s
    have h0 : Rel s s.begin := Rel.quiet rfl rfl rfl
    have hb := h0.trans (ihb c s.begin)
    unfold runPg
    dsimp only
    split
    · refine (hb.trans ?_).trans (ihk _ c _)
      refine Rel.trans ?_ ((ihl c (((((runPg E L b c s.begin).2.log (.body s.calls (isOk (runPg E L b c s.begin).1))).log (.label s.calls)).untr true))).trans ?_)
      · exact Rel.quiet rfl rfl rfl
      · split <;> exact Rel.quiet rfl rfl rfl
    · refine (hb.trans ?_).trans (ihk _ c _)
      exact Rel.quiet rfl rfl rfl
  | untracked b k ihb ihk =>
    intro c s
    have h0 : Rel s (s.untr true) := Rel.quiet rfl rfl rfl
    unfold runPg
    refine ((h0.trans (ihb c _)).trans ?_).trans (ihk _ c _)
    exact Rel.quiet rfl rfl rfl
  | scope root b k ihb ihk =>
    intro c s
    unfold runPg
    split
    · exact ihk _ c s
    · dsimp only
      have h0 : Rel s (s.push ⟨if root then .root else .comp, none, false, none⟩).free :=
        (Rel.push (s := s) (w := s.w) (Silent.refl _) _).trans (Rel.quiet rfl rfl rfl)
      have hb := (h0.trans (ihb ⟨some s.nodes.length, c.td⟩ _)).trans (Rel.leave s _)
      split
      · exact (hb.trans (Rel.attach _ _ _)).trans (ihk _ c _)
      · exact ((hb.trans (hL.destroy _ c _)).trans (Rel.leave s _)).trans (ihk _ c _)
  | unowned b k ihb ihk =>
    intro c s
    have h0 : Rel s s.enterDer := Rel.quiet rfl rfl rfl
    exact ((h0.trans (ihb _ _)).trans (Rel.leave s _)).trans (ihk _ c _)
  | effect b k ih =>
    intro c s
    unfold runPg
    split
    · exact ih _ c s
    · split
      · exact ih _ c s
      · exact (Rel.push (s := s) (w := { s.w with effs := s.w.effs ++ [⟨b, ⟨[], s.w.cur, true⟩⟩] }) (Silent.same rfl rfl) _).trans (ih _ c _)
  | destroy n k ih =>
    intro c s
    unfold runPg
    split
    · exact ih _ c s
    · exact ((hL.destroy n c s).trans (Rel.leave s _)).trans (ih _ c _)
  | flush k ih =>
    intro c s
    unfold runPg
    split
    · exact ih _ c s
    · exact ((hL.flush s).trans (Rel.leave s _)).trans (ih _ c _)
  | later q k _ ihk =>
    intro c s
    unfold runPg
    refine Rel.trans ?_ (ihk c _)
    exact Rel.quiet rfl rfl rfl

/-! ### Destruction -/

theorem tear_rel (E : U P) {L : Low P} (hL : L.Ok) (n : Nat) (c : Cur) (s : S P) : Rel s (tear E L n c s).2 := by
  unfold tear
  split
  · exact Rel.refl s
  · dsimp only
    refine Rel.trans ((Rel.setTd s n none).trans ?_) ((runPg_rel E hL _ _ (s.setTd n none).free).trans (Rel.leave s _))
    exact Rel.quiet rfl rfl rfl

theorem killAll_rel {L : Low P} (hL : L.Ok) : ∀ (as : List Nat) (c : Cur) (s : S P), Rel s (killAll L.destroy as c s).2
  | [], _, s => Rel.refl s
  | a :: as, c, s => by
    unfold killAll
    split
    · rename_i h; exact (Rel.detach s a h).trans (killAll_rel hL as c _)
    · have h := hL.destroy a c s
      split
      · rename_i heq; rw [heq] at h; exact h
      · rename_i heq; rw [heq] at h; exact h.trans (killAll_rel hL as c _)

theorem Rel.stays_dead {s s' : S P} (h : Rel s s') {a : Nat} (hd : s.isDead a = true) : s'.isDead a = true := by
  cases hn : s.nodes[a]? with
  | none => simp [S.isDead, hn] at hd
  | some nd =>
    obtain ⟨nd', h1, _, h2, _⟩ := h.nodes a nd hn
    rw [isDead_eq h1]; exact h2 (by rw [← isDead_eq hn]; exact hd)

theorem Rel.isRoot {s s' : S P} (h : Rel s s') {a : Nat} (ha : a < s.nodes.length) : s'.isRoot a = s.isRoot a := by
  obtain ⟨nd', h1, h2, _⟩ := h.nodes a _ (List.getElem?_eq_getElem ha)
  simp [S.isRoot, h1, h2, List.getElem?_eq_getElem ha]

theorem Rel.length {s s' : S P} (h : Rel s s') : s.nodes.length ≤ s'.nodes.length := by
  refine Nat.le_of_not_lt fun hlt => ?_
  obtain ⟨_, h1, _⟩ := h.nodes _ _ (List.getElem?_eq_getElem hlt)
  exact absurd (lt_of_some h1) (Nat.lt_irrefl _)

/-- If the destruction of the children ends normally, those that are not roots are destroyed. -/
theorem killAll_dead {L : Low P} (hL : L.Ok) : ∀ (as : List Nat) (c : Cur) (s : S P), (killAll L.destroy as c s).1 = none →
    ∀ a ∈ as, a < s.nodes.length → s.isRoot a = false → (killAll L.destroy as c s).2.isDead a = true
  | [], _, _, _, _, h, _, _ => by cases h
  | b :: as, c, s, hn, a, ha, hl, hr => by
    unfold killAll at hn ⊢
    split at hn
    · rename_i hb
      rw [ite_eq_left hb]
      have h1 := Rel.detach s b hb
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hb] at hr; cases hr
      · exact killAll_dead hL as c _ hn a ha (Nat.lt_of_lt_of_le hl h1.length) (by rw [h1.isRoot hl]; exact hr)
    · rename_i hb
      rw [ite_eq_right hb]
      have h1 := hL.destroy b c s
      have h2 := hL.dead b c s
      revert hn
      split
      · intro hn; cases hn
      · rename_i s' heq
        rw [heq] at h1 h2
        intro hn
        rcases List.mem_cons.mp ha with rfl | ha
        · exact (killAll_rel hL as c s').stays_dead (h2 rfl hl)
        · exact killAll_dead hL as c s' hn a ha (Nat.lt_of_lt_of_le hl h1.length) (by rw [h1.isRoot hl]; exact hr)

theorem mem_kids {s : S P} {n b : Nat} {nb : Node} (h : s.nodes[b]? = some nb) (hd : nb.dead = false) (hp : nb.parent = some n) :
    b ∈ s.kids n := by
  unfold S.kids
  rw [List.mem_filter]
  exact ⟨List.mem_range.mpr (lt_of_some h), by simp [h, hd, hp]⟩

/-- What is below an effect is destroyed with its children (sec-destroyeffectchildren). -/
theorem below_off {L : Low P} (hL : L.Ok) (n : Nat) (c : Cur) (s : S P) (hn : (killAll L.destroy (s.kids n) c s).1 = none)
    {b i : Nat} {nb : Node} (h : s.nodes[b]? = some nb) (hd : nb.dead = false) (hp : nb.parent = some n) (hr : nb.kind ≠ .root)
    (hu : Under s b i) : Off (killAll L.destroy (s.kids n) c s).2.w i := by
  refine (killAll_rel hL (s.kids n) c s).die b i hu (killAll_dead hL _ c s hn b (mem_kids h hd hp) (lt_of_some h) ?_)
  simp [S.isRoot, h, hr]

theorem destroyS_all (E : U P) {L : Low P} (hL : L.Ok) (n : Nat) (c : Cur) (s : S P) :
    Rel s (destroyS E L n c s).2 ∧ ((destroyS E L n c s).1 = none → n < s.nodes.length → (destroyS E L n c s).2.isDead n = true) := by
  unfold destroyS
  split
  · rename_i h
    exact ⟨Rel.refl s, fun _ hl => by rw [List.getElem?_eq_getElem hl] at h; cases h⟩
  · rename_i nd hnd
    split
    · rename_i hdead
      exact ⟨Rel.refl s, fun _ _ => by rw [isDead_eq hnd]; exact hdead⟩
    · have hk := killAll_rel hL (s.kids n) c s
      have hbelow := fun {b i : Nat} {nb : Node} => below_off hL n c s (b := b) (i := i) (nb := nb)
      split
      · rename_i heq; rw [heq] at hk
        exact ⟨hk, fun h => by cases h⟩
      · rename_i s1 heq
        rw [heq] at hk
        simp only [heq, forall_const] at hbelow
        have hu : Rel s1 { s1 with w := unlink nd.kind s1.w } := Rel.same (unlink_silent _ _) rfl
        have ht := tear_rel E hL n c { s1 with w := unlink nd.kind s1.w }
        split
        · rename_i heq2; rw [heq2] at ht
          exact ⟨(hk.trans hu).trans ht, fun h => by cases h⟩
        · rename_i s2 heq2
          rw [heq2] at ht
          have h12 := (hk.trans hu).trans ht
          obtain ⟨nd2, hnd2, hkept⟩ := h12.nodes n nd hnd
          have hw : (s2.markDead n).w = s2.w := upd_w _ _ _
          refine ⟨⟨by rw [hw]; exact h12.silent, fun a na ha => ?_, fun a i hun hd => ?_⟩, fun _ _ => ?_⟩
          · obtain ⟨na', k1, k2, k3, k4⟩ := h12.nodes a na ha
            unfold S.markDead
            rw [upd_get]
            by_cases han : a = n
            · exact ⟨{ na' with dead := true }, by rw [ite_eq_left han, k1]; rfl, k2, fun _ => rfl, k4⟩
            · exact ⟨na', by simp [han, k1], k2, k3, k4⟩
          · rw [hw]
            by_cases han : a = n
            · subst han
              cases hun with
              | here h1 h2 h3 h4 =>
                rw [hnd] at h1; cases h1
                have h5 := unlink_off s1.w i (Nat.lt_of_lt_of_le h4 hk.silent.1)
                rw [← h3] at h5
                exact h5.mono (s := { s1 with w := unlink nd.kind s1.w }) ht
              | step h1 h2 h3 h4 h5 h6 h7 => exact ((hbelow h3 h4 h5 h6 h7).mono hu).mono ht
            · refine h12.die a i hun ?_
              have : (s2.markDead n).nodes[a]? = s2.nodes[a]? := by unfold S.markDead; rw [upd_get]; simp [han]
              simpa [S.isDead, this] using hd
          · unfold S.markDead S.isDead
            rw [upd_get]
            simp [hnd2]

/-! ### Flushes -/

/-- What follows the destruction of the children, in RunEffect. -/
theorem runE_after (E : U P) {L : Low P} (hL : L.Ok) (n e : Nat) (x : Pkg06Props08.Eff P) (s : S P) :
    Rel (killAll L.destroy (s.kids n) ⟨some n, false⟩ s).2 (runE E L n e x s).2 := by
  unfold runE
  split
  · rename_i heq; rw [heq]; exact Rel.refl _
  · rename_i s1 heq
    rw [heq]
    have ht := tear_rel E hL n ⟨some n, false⟩ s1
    split
    · rename_i heq2; rw [heq2] at ht; exact ht
    · rename_i s2 heq2
      rw [heq2] at ht
      split
      · exact ht
      · have h1 : Rel s2 (s2.enterEff e x) := Rel.same (Silent.event rfl (.effect e) (by simp [Ev.insp]) rfl) rfl
        have h2 := (ht.trans h1).trans (runPg_rel E hL (E.B x.body) ⟨some n, false⟩ _)
        have hq : ∀ (d : Bool) (s' : S P), Rel s' (commitEff s2 e x d s') := fun _ _ => Rel.quiet rfl rfl rfl
        have h3 := fun (d : Bool) (t : Option Nat) => (h2.trans (hq d _)).trans (Rel.setTd _ n t)
        dsimp only
        split
        · exact (h3 _ _).trans (tear_rel E hL n _ _)
        · exact h3 _ _

theorem runE_rel (E : U P) {L : Low P} (hL : L.Ok) (n e : Nat) (x : Pkg06Props08.Eff P) (s : S P) : Rel s (runE E L n e x s).2 :=
  (killAll_rel hL (s.kids n) ⟨some n, false⟩ s).trans (runE_after E hL n e x s)

theorem pass_rel (E : U P) {L : Low P} (hL : L.Ok) : ∀ (ns : List Nat) (s : S P), Rel s (pass E L ns s).2
  | [], s => Rel.refl s
  | n :: ns, s => by
    unfold pass
    split
    · rename_i e x _
      split
      · have h := runE_rel E hL n e x s
        split
        · rename_i heq; rw [heq] at h; exact h
        · rename_i heq; rw [heq] at h; exact h.trans (pass_rel E hL ns _)
      · exact pass_rel E hL ns s
    · exact pass_rel E hL ns s

theorem flushS_rel (E : U P) {L : Low P} (hL : L.Ok) (s : S P) : Rel s (flushS E L s).2 := by
  unfold flushS
  split
  · have h := pass_rel E hL (List.range s.nodes.length) s
    split
    · rename_i heq; rw [heq] at h; exact h
    · rename_i heq; rw [heq] at h; exact h.trans (hL.flush _)
  · exact Rel.refl s

theorem lowN_ok (E : U P) : ∀ n, (lowN E n).Ok
  | 0 => ⟨fun s => Rel.refl s, fun _ _ s => Rel.refl s, fun _ _ _ h => by cases h⟩
  | n + 1 => ⟨flushS_rel E (lowN_ok E n), fun a c s => (destroyS_all E (lowN_ok E n) a c s).1,
      fun a c s => (destroyS_all E (lowN_ok E n) a c s).2⟩

theorem free_rel (s : S P) : Rel s s.free := Rel.quiet rfl rfl rfl

theorem task_rel (E : U P) (n : Nat) (t : Task P) (s : S P) : Rel s (task E n t s) := by
  unfold task
  split
  · exact (free_rel s).trans (runPg_rel E (lowN_ok E n) _ _ _)
  · split
    · exact Rel.refl s
    · rename_i q qs _
      exact ((Rel.quiet rfl rfl rfl : Rel s { s with micro := qs }).trans (free_rel _)).trans (runPg_rel E (lowN_ok E n) _ _ _)
  · split
    · exact Rel.refl s
    · exact (free_rel s).trans ((lowN_ok E n).flush _)

theorem history_rel (E : U P) (n : Nat) : ∀ (ts : List (Task P)) (s : S P), Rel s (history E n ts s)
  | [], s => Rel.refl s
  | t :: ts, s => (task_rel E n t s).trans (history_rel E n ts _)

end SvelteReactivity.Pkg06Props09
