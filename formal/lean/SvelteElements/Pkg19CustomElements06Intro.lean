/-
  Annex D.12 (SvelteElements), package "19-custom-elements-06": the intro transitions of content that
  a hosted instance creates after its creation (ce.lifecycle.no-intro, second part), on the
  transition machine of `SvelteRender/MotionUnits.lean`.

  `dueL` lists the directives of a template whose intro is played when the template is created by a
  block (sec-maybescheduleintro). `instL_due`: the machine selects exactly these. `later_intros`: a
  flush that shows an `{#if}` block starts an intro run for each of them, for any content.
-/
import SvelteElements.Pkg19CustomElements06Motion

set_option linter.unusedSectionVars false

namespace SvelteElements.Pkg19CustomElements06

open Lean.Grind
open SvelteRender SvelteRender.MotionU

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable (C : UCtx F)

/-- Whether the intro of a directive is played when its element is created while IntrosEnabled is
    true (sec-maybescheduleintro): `in:` and `transition:` directives, if they are global, or if the
    element is not inside a block that is itself being created (`inn` is `some false` there). -/
def played (inn : Option Bool) (d : UDir) : Bool := d.isIn && (d.global || inn.getD true)

/-- The directives, with the template id of their element, whose intro is played when content is
    created (transition.intro.local, transition.intro.global), in document order, for the values `σ`
    of the variables: only for the content that the blocks show. -/
def dueL (σ : Nat → Val) (inn : Option Bool) : List UNode → List (Nat × UDir)
  | [] => []
  | .el id dirs _ _ kids :: rest =>
    (dirs.filter (played inn)).map (id, ·) ++ dueL σ inn kids ++ dueL σ inn rest
  | .ifb _ v kids :: rest => (if truthy (σ v) then dueL σ (some false) kids else []) ++ dueL σ inn rest
  | .keyb _ _ kids :: rest => dueL σ (some false) kids ++ dueL σ inn rest
  | .each _ v body :: rest => (σ v).flatMap (fun _ => dueL σ (some false) body) ++ dueL σ inn rest
  | .dyn id v dirs _ kids :: rest =>
    (if truthy (σ v) then (dirs.filter (played inn)).map (id, ·) ++ dueL σ inn kids else []) ++
      dueL σ inn rest
  | .later _ :: rest => dueL σ inn rest
  | .nested :: rest => dueL σ inn rest

/-- The template id of the element and the directive of the manager `m` (sec-transition-manager). -/
def nameOf (S : UState F) (m : Nat) : Option (Nat × UDir) :=
  (tags S)[m]?.bind fun t => (S.info[t.1]?).map fun x => (x.1, t.2)

theorem prefix_get {A : Type} {l l' : List A} (h : l <+: l') {i : Nat} {a : A} (hi : l[i]? = some a) :
    l'[i]? = some a := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi

theorem nameOf_grow {S S' : UState F} (g : Grow S S') {m : Nat} {x : Nat × UDir}
    (h : nameOf S m = some x) : nameOf S' m = some x := by
  unfold nameOf at h ⊢
  cases h1 : (tags S)[m]? with
  | none => rw [h1] at h; simp at h
  | some t =>
    rw [h1] at h
    simp only [Option.bind_some] at h
    rw [prefix_get g.mgrs h1]
    simp only [Option.bind_some]
    cases h2 : S.info[t.1]? with
    | none => rw [h2] at h; simp at h
    | some y => rw [prefix_get g.info h2]; rw [h2] at h; exact h

theorem var_of_env {A B : UState F} (e : B.env = A.env) : B.var = A.var := by
  funext v; unfold UState.var; rw [e]

/-- The managers `ms` were created between `S` and `S'`, in order, for the directives `l`. -/
structure Sel (S S' : UState F) (ms : List Nat) (l : List (Nat × UDir)) : Prop where
  names : ms.map (nameOf S') = l.map some
  lo : ∀ m ∈ ms, S.mgrs.length ≤ m
  hi : ∀ m ∈ ms, m < S'.mgrs.length
  nodup : ms.Nodup
  grow : Grow S S'
  ie : S'.ie = true
  env : S'.env = S.env

theorem Grow.mlen {S S' : UState F} (g : Grow S S') : S.mgrs.length ≤ S'.mgrs.length := by
  have h := g.mgrs.length_le
  simpa [tags] using h

theorem names_grow {S S' : UState F} (g : Grow S S') {ms : List Nat} {l : List (Nat × UDir)}
    (h : ms.map (nameOf S) = l.map some) : ms.map (nameOf S') = l.map some := by
  induction ms generalizing l with
  | nil => simpa using h
  | cons m ms ih =>
    cases l with
    | nil => simp at h
    | cons a l =>
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      exact ⟨nameOf_grow g h.1, ih h.2⟩

theorem Sel.nil {S : UState F} (h : S.ie = true) : Sel S S [] [] :=
  ⟨rfl, by simp, by simp, List.nodup_nil, .refl S, h, rfl⟩

theorem Sel.append {A B D : UState F} {ms ms' : List Nat} {l l' : List (Nat × UDir)}
    (h1 : Sel A B ms l) (h2 : Sel B D ms' l') : Sel A D (ms ++ ms') (l ++ l') where
  names := by rw [List.map_append, List.map_append, names_grow h2.grow h1.names, h2.names]
  lo := by
    intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact h1.lo m h
    · exact Nat.le_trans h1.grow.mlen (h2.lo m h)
  hi := by
    intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact Nat.lt_of_lt_of_le (h1.hi m h) h2.grow.mlen
    · exact h2.hi m h
  nodup := by
    rw [List.nodup_append]
    refine ⟨h1.nodup, h2.nodup, ?_⟩
    intro a ha b hb he
    have := h1.hi a ha
    have := h2.lo b hb
    omega
  grow := h1.grow.trans h2.grow
  ie := h2.ie
  env := h2.env.trans h1.env

theorem range_filter_map {A : Type} (p : UDir → Bool) (f : UDir → A) : ∀ (ds : List UDir) (g : Nat → Option A),
    (∀ i d, ds[i]? = some d → g i = some (f d)) →
    ((List.range ds.length).filter (fun i => match ds[i]? with | some d => p d | none => false)).map g =
      ((ds.filter p).map f).map some
  | [], _, _ => rfl
  | d :: ds, g, hg => by
    have ih := range_filter_map p f ds (g ∘ Nat.succ) (fun i d h => hg (i + 1) d (by simpa using h))
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map, List.filter_cons]
    have h0 : g 0 = some (f d) := hg 0 d rfl
    simp only [List.getElem?_cons_zero]
    have e : ((List.range ds.length).filter
        ((fun i => match (d :: ds)[i]? with | some d => p d | none => false) ∘ Nat.succ)) =
        (List.range ds.length).filter (fun i => match ds[i]? with | some d => p d | none => false) := by
      apply List.filter_congr
      intro i _
      simp
    split
    · rw [List.map_cons, List.map_map, e, ih, h0]; rfl
    · rw [List.map_map, e, ih]

theorem newMgrs_sel {S : UState F} (h : S.ie = true) (id : Nat) (path : List Nat) (td : Option Nat)
    (dirs : List UDir) (inn : Option Bool) :
    Sel S (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs inn).1
      (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs inn).2.2
      ((dirs.filter (played inn)).map (id, ·)) where
  names := by
    unfold newMgrs
    dsimp only
    rw [List.map_map]
    have hp : dirs.filter (played inn) = dirs.filter (fun d => schedulesIntro S.ie d inn) := by
      rw [h]; exact List.filter_congr fun d _ => by simp [played, schedulesIntro]
    rw [hp]
    refine range_filter_map (fun d => schedulesIntro S.ie d inn) (fun d => (id, d)) dirs _ ?_
    intro i d hi
    have ht : (S.mgrs ++ dirs.map fun d => (⟨S.info.length, d, true, none, none, none⟩ : UMgr))[i +
        S.mgrs.length]? = some ⟨S.info.length, d, true, none, none, none⟩ := by
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel, List.getElem?_map, hi]; rfl
    show nameOf _ (i + S.mgrs.length) = _
    unfold nameOf tags
    simp only [newEl]
    rw [List.getElem?_map, ht]
    simp
  lo := by
    intro m hm
    unfold newMgrs at hm
    simp only [List.mem_map] at hm
    obtain ⟨i, _, rfl⟩ := hm
    show S.mgrs.length ≤ i + S.mgrs.length
    omega
  hi := by
    intro m hm
    unfold newMgrs at hm ⊢
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    show i + S.mgrs.length < (S.mgrs ++ _).length
    rw [List.length_append, List.length_map]; omega
  nodup := by
    unfold newMgrs
    dsimp only
    exact List.Pairwise.map _ (fun a b h he => h (by omega)) (List.Pairwise.filter _ List.nodup_range)
  grow := (Grow.newEl S id path td).trans (.newMgrs _ _ dirs inn)
  ie := h
  env := rfl

/-- The machine selects the directives of `dueL` and no other: for any template, state and place in
    which content is created while IntrosEnabled is true (sec-maybescheduleintro). -/
theorem instL_due : ∀ (t : List UNode) (S : UState F) (inn : Option Bool) (path : List Nat),
    S.ie = true → Sel S (instL C S inn path t).1 (instL C S inn path t).2.2 (dueL S.var inn t)
  | [], S, _, _, h => by unfold MotionU.instL dueL; exact .nil h
  | .el id dirs _ td kids :: rest, S, inn, path, h => by
    simp only [MotionU.instL, dueL]
    have h1 := newMgrs_sel h id path td dirs inn
    have h2 := instL_due kids _ inn path h1.ie
    have h3 := instL_due rest _ inn path h2.ie
    rw [var_of_env h1.env] at h2
    rw [var_of_env (h2.env.trans h1.env)] at h3
    exact (h1.append h2).append h3
  | .ifb _ v kids :: rest, S, inn, path, h => by
    simp only [MotionU.instL, dueL]
    split
    · have h2 := instL_due kids _ (some false) path h
      have h3 := instL_due rest _ inn path h2.ie
      rw [var_of_env h2.env] at h3
      exact h2.append h3
    · exact instL_due rest _ inn path h
  | .keyb _ v kids :: rest, S, inn, path, h => by
    simp only [MotionU.instL, dueL]
    have h2 := instL_due kids _ (some false) (path ++ [(S.var v).headD 0]) h
    have h3 := instL_due rest _ inn path h2.ie
    rw [var_of_env h2.env] at h3
    exact h2.append h3
  | .each _ v body :: rest, S, inn, path, h => by
    simp only [MotionU.instL, dueL]
    have hf : ∀ (l : List Nat) (acc : UState F × List IUnit × List Nat) (d : List (Nat × UDir)),
        Sel S acc.1 acc.2.2 d →
        Sel S (l.foldl (fun (acc : UState F × List IUnit × List Nat) k =>
          ((MotionU.instL C acc.1 (some false) (path ++ [k]) body).1,
            acc.2.1 ++ [IUnit.mk [k] .on none (MotionU.instL C acc.1 (some false) (path ++ [k]) body).2.1],
            acc.2.2 ++ (MotionU.instL C acc.1 (some false) (path ++ [k]) body).2.2)) acc).1
        (l.foldl (fun (acc : UState F × List IUnit × List Nat) k =>
          ((MotionU.instL C acc.1 (some false) (path ++ [k]) body).1,
            acc.2.1 ++ [IUnit.mk [k] .on none (MotionU.instL C acc.1 (some false) (path ++ [k]) body).2.1],
            acc.2.2 ++ (MotionU.instL C acc.1 (some false) (path ++ [k]) body).2.2)) acc).2.2
        (d ++ l.flatMap fun _ => dueL S.var (some false) body) := by
      intro l
      induction l with
      | nil => intro acc d h1; simpa using h1
      | cons k l ih =>
        intro acc d h1
        have h4 := instL_due body acc.1 (some false) (path ++ [k]) h1.ie
        rw [var_of_env h1.env] at h4
        have h5 := ih (_, acc.2.1 ++ [IUnit.mk [k] .on none
          (MotionU.instL C acc.1 (some false) (path ++ [k]) body).2.1], _) _ (h1.append h4)
        rw [List.flatMap_cons, ← List.append_assoc]
        exact h5
    have h2 := hf (S.var v) (S, [], []) [] (.nil h)
    rw [List.nil_append] at h2
    have h3 := instL_due rest _ inn path h2.ie
    rw [var_of_env h2.env] at h3
    exact h2.append h3
  | .dyn id v dirs td kids :: rest, S, inn, path, h => by
    simp only [MotionU.instL, dueL]
    split
    · have h1 := newMgrs_sel h id (path ++ [(S.var v).headD 0]) td dirs inn
      have h2 := instL_due kids _ inn (path ++ [(S.var v).headD 0]) h1.ie
      rw [var_of_env h1.env] at h2
      have h12 := h1.append h2
      have h3 := instL_due rest _ inn path h12.ie
      rw [var_of_env h12.env] at h3
      exact h12.append h3
    · exact instL_due rest _ inn path h
  | .later _ :: rest, S, inn, path, h => by
    simp only [MotionU.instL, dueL]
    exact instL_due rest _ inn path h
  | .nested :: rest, S, inn, path, h => by
    simp only [MotionU.instL, dueL]
    have hi : (if C.restoreAfterNested = true then S.ie else true) = true := by split <;> simp [h]
    have h3 := instL_due rest { S with ie := if C.restoreAfterNested then S.ie else true } inn path hi
    refine ⟨h3.names, h3.lo, h3.hi, h3.nodup, Grow.trans ?_ h3.grow, h3.ie, h3.env⟩
    exact .of_eq rfl rfl rfl (fun h => h) rfl (fun _ => hi)

/-! ## The runs -/

/-- The managers `ms` have an intro run in `S`, on their element (sec-transition-run-record). -/
def Intro (S : UState F) (m : Nat) : Prop := ∃ el d, (tags S)[m]? = some (el, d) ∧ (el, some m, true) ∈ sigs S

theorem Intro.grow {S S' : UState F} (g : Grow S S') {m : Nat} (h : Intro S m) : Intro S' m := by
  obtain ⟨el, d, h1, h2⟩ := h
  exact ⟨el, d, prefix_get g.mgrs h1, g.runs.subset h2⟩

/-- TransitionIn requests an intro run for a manager of an `in:` or `transition:` directive, unless
    the transition function throws (sec-transitionin). -/
theorem transitionIn_run (S : UState F) (m : Nat) {e : Nat} {d : UDir} (hm : (tags S)[m]? = some (e, d))
    (hd : d.isIn = true) (hf : (transitionIn C S m).failed = false) : Intro (transitionIn C S m) m := by
  have hg := Grow.transitionIn C S m
  refine ⟨e, d, prefix_get hg.mgrs hm, ?_⟩
  revert hf
  unfold tags at hm
  rw [List.getElem?_map] at hm
  unfold MotionU.transitionIn
  split
  · rename_i h; intro hf; rw [h] at hf; cases hf
  · cases hx : S.mgr? m with
    | none => unfold UState.mgr? at hx; rw [hx] at hm; simp at hm
    | some x =>
      have hx' := hx
      unfold UState.mgr? at hx'; rw [hx'] at hm
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      dsimp only
      simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · intro hf; cases hf
      · intro _
        refine (Grow.setMgr _ m _ (by intro _; rfl)).runs.subset ?_
        exact (runTransition_sig C _ x.el (some m) _ _ true _ none).2.subset (by simp)

/-- MaybeScheduleIntro step 3 (sec-maybescheduleintro): every selected manager gets its intro run. -/
theorem intros_run : ∀ (ms : List Nat) (S : UState F),
    (∀ m ∈ ms, ∃ e d, (tags S)[m]? = some (e, d) ∧ d.isIn = true) → (intros C S ms).failed = false →
    ∀ m ∈ ms, Intro (intros C S ms) m
  | [], _, _, _ => by simp
  | a :: ms, S, h, hf => by
    have g := Grow.transitionIn C S a
    have g' : Grow (transitionIn C S a) (intros C (transitionIn C S a) ms) := .intros C _ ms
    have hf1 : (transitionIn C S a).failed = false := by
      cases e : (transitionIn C S a).failed with
      | false => rfl
      | true => exact absurd (g'.fl e) (by rw [show (intros C (transitionIn C S a) ms).failed = false from hf]; simp)
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨e, d, h1, h2⟩ := h _ (List.mem_cons_self ..)
      exact (transitionIn_run C S _ h1 h2 hf1).grow g'
    · exact intros_run ms _ (fun k hk => by
        obtain ⟨e, d, h1, h2⟩ := h k (List.mem_cons_of_mem _ hk)
        exact ⟨e, d, prefix_get g.mgrs h1, h2⟩) hf m hm

/-- Every directive of `l` has its own new manager in `S'` (`base` managers existed before), with an
    intro run (transition.intro.local, transition.intro.global). -/
def IntrosRun (base : Nat) (S' : UState F) (l : List (Nat × UDir)) : Prop :=
  ∃ ms : List Nat, ms.map (nameOf S') = l.map some ∧ ms.Nodup ∧
    ∀ m ∈ ms, base ≤ m ∧ Intro S' m

theorem IntrosRun.grow {base : Nat} {S S' : UState F} {l : List (Nat × UDir)} (g : Grow S S')
    (h : IntrosRun base S l) : IntrosRun base S' l := by
  obtain ⟨ms, h1, h2, h3⟩ := h
  exact ⟨ms, names_grow g h1, h2, fun m hm => ⟨(h3 m hm).1, (h3 m hm).2.grow g⟩⟩

theorem due_isIn (σ : Nat → Val) : ∀ (t : List UNode) (inn : Option Bool), ∀ x ∈ dueL σ inn t, x.2.isIn = true := by
  have hp : ∀ (inn : Option Bool) (id : Nat) (dirs : List UDir),
      ∀ x ∈ (dirs.filter (played inn)).map (id, ·), x.2.isIn = true := by
    intro inn id dirs x hx
    simp only [List.mem_map, List.mem_filter, played, Bool.and_eq_true] at hx
    obtain ⟨d, h, rfl⟩ := hx
    exact h.2.1
  intro t inn
  fun_induction dueL σ inn t with
  | case1 => simp
  | case2 inn id dirs _ _ kids rest ih1 ih2 =>
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (h | h) | h
    · exact hp _ _ _ x h
    · exact ih1 x h
    · exact ih2 x h
  | case3 inn _ v kids rest ih1 ih2 =>
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with h | h
    · split at h
      · exact ih1 x h
      · simp at h
    · exact ih2 x h
  | case4 inn _ _ kids rest ih1 ih2 =>
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with h | h
    · exact ih1 x h
    · exact ih2 x h
  | case5 inn _ v body rest ih1 ih2 =>
    intro x hx
    simp only [List.mem_append, List.mem_flatMap] at hx
    rcases hx with ⟨_, _, h⟩ | h
    · exact ih1 x h
    · exact ih2 x h
  | case6 inn id v dirs _ kids rest ih1 ih2 =>
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with h | h
    · split at h
      · simp only [List.mem_append] at h
        rcases h with h | h
        · exact hp _ _ _ x h
        · exact ih1 x h
      · simp at h
    · exact ih2 x h
  | case7 inn _ rest ih => exact ih
  | case8 inn rest ih => exact ih

/-- Content that a block creates while IntrosEnabled is true gets an intro run for every directive of
    `dueL`, for any content (transition.intro.local, transition.intro.global). -/
theorem created_intros (S : UState F) (path : List Nat) (kids : List UNode) (h : S.ie = true)
    (hf : (intros C (instL C S (some true) path kids).1 (instL C S (some true) path kids).2.2).failed = false) :
    IntrosRun S.mgrs.length
      (intros C (instL C S (some true) path kids).1 (instL C S (some true) path kids).2.2)
      (dueL S.var (some true) kids) := by
  have h1 := instL_due C kids S (some true) path h
  have g := Grow.intros C (instL C S (some true) path kids).1 (instL C S (some true) path kids).2.2
  refine ⟨_, names_grow g h1.names, h1.nodup, fun m hm => ⟨h1.lo m hm, intros_run C _ _ ?_ hf m hm⟩⟩
  intro k hk
  have h2 : nameOf (instL C S (some true) path kids).1 k ∈ (dueL S.var (some true) kids).map some := by
    rw [← h1.names]; exact List.mem_map_of_mem hk
  obtain ⟨x, hx, he⟩ := List.mem_map.mp h2
  have h3 := due_isIn S.var kids (some true) x hx
  unfold nameOf at he
  cases h4 : (tags (instL C S (some true) path kids).1)[k]? with
  | none => rw [h4] at he; simp at he
  | some t =>
    rw [h4] at he
    simp only [Option.bind_some] at he
    cases h5 : (instL C S (some true) path kids).1.info[t.1]? with
    | none => rw [h5] at he; simp at he
    | some y =>
      rw [h5] at he
      simp only [Option.map_some, Option.some.injEq] at he
      exact ⟨t.1, t.2, rfl, by rw [he] at h3; exact h3⟩

theorem slotUpd_create (S : UState F) (k : Val) (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode) 
    (hu : ∀ S k, Grow S (upd S k).1) (us : List IUnit) (hk : us.any (fun u => u.key == k) = false) :
    Grow (create S k).1 (slotUpd C S (some k) create upd us).1 := by
  unfold MotionU.slotUpd
  dsimp only
  rw [hk]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Grow.foldP _ (fun p u => ?_) _ ((create S k).1, [])
  split
  · split
    · exact hu _ _
    · exact .refl _
  · split
    · exact .pauseUnit C _ _ _
    · exact .refl _

/-- The template has, as its node number `k`, an `{#if}` block on the variable `v` with the content
    `kids`, and in the content `ns` this block shows nothing and is not removing anything
    (sec-createifblock). -/
def HiddenIf (t : List UNode) (ns : List INode) (k v : Nat) (kids : List UNode) : Prop :=
  (∃ id, t[k]? = some (.ifb id v kids)) ∧ (∃ sc, ns[k]? = some (.slot sc []))

/-- The update of a template updates its first node, then the others in the state after it. -/
theorem updL_cons (S : UState F) (path : List Nat) (t : UNode) (n : INode) :
    ∃ S1, ∀ restT rest, (updL C S path (t :: restT) (n :: rest)).1 = (updL C S1 path restT rest).1 := by
  cases t <;> cases n <;>
    (refine ⟨?_, fun restT rest => ?_⟩
     rotate_left
     · conv => lhs; unfold MotionU.updL)

/-- The update of a template that shows a hidden `{#if}` block among any siblings. -/
theorem updL_intros (path : List Nat) (v : Nat) (kids : List UNode) :
    ∀ (k : Nat) (t : List UNode) (S : UState F) (ns : List INode), HiddenIf t ns k v kids → S.ie = true →
    truthy (S.var v) = true → (updL C S path t ns).1.failed = false →
    IntrosRun S.mgrs.length (updL C S path t ns).1 (dueL S.var (some true) kids)
  | _, [], _, _, h, _, _, _ => by obtain ⟨⟨_, h⟩, _⟩ := h; simp at h
  | _, _ :: _, _, [], h, _, _, _ => by obtain ⟨_, ⟨_, h⟩⟩ := h; simp at h
  | 0, t :: restT, S, n :: rest, h, hie, ht, hf => by
    obtain ⟨⟨id, h1⟩, ⟨sc, h2⟩⟩ := h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2
    revert hf
    simp only [MotionU.updL, ht, ↓reduceIte]
    intro hf
    have g2 := Grow.updL C restT (slotUpd C S (some [1])
      (fun S _ => (intros C (instL C S (some true) path kids).1 (instL C S (some true) path kids).2.2,
        (instL C S (some true) path kids).2.1))
      (fun S ks => updL C S path kids ks) []).1 path rest
    have g1 : Grow (intros C (instL C S (some true) path kids).1 (instL C S (some true) path kids).2.2)
        (slotUpd C S (some [1])
      (fun S _ => (intros C (instL C S (some true) path kids).1 (instL C S (some true) path kids).2.2,
        (instL C S (some true) path kids).2.1))
      (fun S ks => updL C S path kids ks) []).1 :=
      slotUpd_create C S [1] (fun S _ => (intros C (instL C S (some true) path kids).1
        (instL C S (some true) path kids).2.2, (instL C S (some true) path kids).2.1)) _
        (fun S ks => Grow.updL C kids S path ks) [] rfl
    have g := g1.trans g2
    refine (created_intros C S path kids hie ?_).grow g
    cases e : (intros C (instL C S (some true) path kids).1 (instL C S (some true) path kids).2.2).failed with
    | false => rfl
    | true => exact absurd (g.fl e) (by rw [hf]; simp)
  | k + 1, t :: restT, S, n :: rest, h, hie, ht, hf => by
    obtain ⟨⟨id, h1⟩, ⟨sc, h2⟩⟩ := h
    have hh : HiddenIf restT rest k v kids := ⟨⟨id, by simpa using h1⟩, ⟨sc, by simpa using h2⟩⟩
    obtain ⟨S1, g, e⟩ : ∃ S1, Grow S S1 ∧
        (updL C S path (t :: restT) (n :: rest)).1 = (updL C S1 path restT rest).1 := by
      have g := Grow.updL C [t] S path [n]
      refine ⟨(updL C S path [t] [n]).1, g, ?_⟩
      obtain ⟨S2, h⟩ := updL_cons C S path t n
      rw [h restT rest, h [] []]
      rw [show updL C S2 path [] [] = (S2, []) from by unfold MotionU.updL; rfl]
    rw [e] at hf ⊢
    have := updL_intros path v kids k restT S1 rest hh (g.ie hie) (by rw [var_of_env g.env]; exact ht) hf
    rw [var_of_env g.env] at this
    obtain ⟨ms, a, b, c⟩ := this
    exact ⟨ms, a, b, fun m hm => ⟨Nat.le_trans g.mlen (c m hm).1, (c m hm).2⟩⟩

/-- ce.lifecycle.no-intro, second part: when a flush makes the condition of an `{#if}` block of the
    top level true that showed nothing, every directive of the new content whose intro plays as usual
    (`dueL`: local directives of the content itself, global ones at any depth) gets an intro run on
    its new element. It does not depend on the intro option of the `mount` that created the
    instance: `S` is any state. The hypothesis `hf` excludes a transition function that throws, which
    the nearest boundary handles (transition.fn.error). -/
theorem later_intros {S : UState F} (w : List (Nat × Val)) {k v : Nat} {kids : List UNode}
    (h : HiddenIf C.prog S.tree k v kids) (ht : truthy ((begun S w).var v) = true)
    (hf : (MotionU.flush C S w).failed = false) :
    IntrosRun S.mgrs.length (MotionU.flush C S w) (dueL (begun S w).var (some true) kids) := by
  cases h0 : S.failed with
  | true =>
    exfalso
    have : (MotionU.flush C S w).failed = true := by
      unfold MotionU.flush
      dsimp only
      simp only [h0, ↓reduceIte]
    rw [hf] at this; cases this
  | false =>
    rw [flush_eq C h0] at hf ⊢
    have g' := Grow.finTree C (MotionU.updL C (begun S w) [] C.prog S.tree).1
      (MotionU.updL C (begun S w) [] C.prog S.tree).2
    have hf' : (MotionU.updL C (begun S w) [] C.prog S.tree).1.failed = false := by
      cases e : (MotionU.updL C (begun S w) [] C.prog S.tree).1.failed with
      | false => rfl
      | true => exact absurd (g'.fl e) (by rw [hf]; simp)
    exact (updL_intros C [] v kids k C.prog (begun S w) S.tree h rfl ht hf').grow g'

/-- The nodes that `instL` creates correspond to those of the template. -/
theorem instL_hidden (path : List Nat) (v : Nat) (kids : List UNode) : ∀ (k : Nat) (t : List UNode)
    (S : UState F) (inn : Option Bool), (∃ id, t[k]? = some (.ifb id v kids)) → truthy (S.var v) = false →
    HiddenIf t (instL C S inn path t).2.1 k v kids
  | _, [], _, _, h, _ => by obtain ⟨_, h⟩ := h; simp at h
  | 0, t :: rest, S, inn, h, hv => by
    refine ⟨h, true, ?_⟩
    obtain ⟨id, h⟩ := h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [MotionU.instL, hv, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero]
  | k + 1, t :: rest, S, inn, h, hv => by
    refine ⟨h, ?_⟩
    obtain ⟨S1, n, he, e⟩ : ∃ (S1 : UState F) (n : INode), S1.env = S.env ∧
        (instL C S inn path (t :: rest)).2.1 = n :: (instL C S1 inn path rest).2.1 := by
      refine ⟨(instL C S inn path [t]).1, ((instL C S inn path [t]).2.1).headD (.slot true []),
        (Grow.instL C [t] S inn path).env, ?_⟩
      cases t <;> simp only [MotionU.instL, List.headD_cons]
    rw [e]
    have := (instL_hidden path v kids k rest S1 inn (by simpa using h) (by rw [var_of_env he]; exact hv)).2
    simpa using this

/-- ce.lifecycle.no-intro: the creation of a hosted instance, as `mount` with the intro option false,
    plays no intro; the first flush that makes the condition of a block true, that was false at the
    creation, plays the intros of its content. -/
theorem no_intro_then_intros (env0 w : List (Nat × Val)) {id k v : Nat} {kids : List UNode}
    (hn : noNested C.prog = true) (hk : C.prog[k]? = some (.ifb id v kids))
    (h0 : truthy ((start (F := F) env0 false).var v) = false)
    (h1 : truthy ((begun (MotionU.mount C env0 false) w).var v) = true)
    (hf : (MotionU.flush C (MotionU.mount C env0 false) w).failed = false) :
    (MotionU.mount C env0 false).runs = [] ∧ (MotionU.mount C env0 false).log = [] ∧
      IntrosRun (MotionU.mount C env0 false).mgrs.length (MotionU.flush C (MotionU.mount C env0 false) w)
        (dueL (begun (MotionU.mount C env0 false) w).var (some true) kids) := by
  have h := mount_no_intro C env0 hn
  refine ⟨h.1, h.2.1, later_intros C w (k := k) ?_ h1 hf⟩
  rw [mount_quiet C env0 hn]
  exact instL_hidden C [] v kids k C.prog (start env0 false) none ⟨id, hk⟩ h0

end SvelteElements.Pkg19CustomElements06
