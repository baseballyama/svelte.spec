/-
  Annex D.8 (SvelteStyle), work package 17-styling-05: the requirements about unused selectors
  (sec-css-unused-selector) and scoped elements (sec-css-scoped-elements), on `warnings` and `pruneU`:
  css.unused.warning, css.unused.list-entry, css.unused.in-is, css.unused.global,
  css.unused.global-arguments, css.analysis.not (its arguments are never unused),
  css.analysis.nesting-global-parent, css.scope.mark. The other requirements of the package are in
  `Pkg17Styling05Pseudo.lean` and `Pkg17Styling05Ignore.lean`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling05Sound
import SvelteStyle.Pkg17Styling05Entry

namespace SvelteStyle.Pkg17Styling05

open SvelteStyle SvelteStyle.Pkg17Styling08

/-! ## Rules and places -/

theorem rulesIn_occ (env : Env) (rc : RCtx) {sel : List Cx} {block : List Item} : ∀ {items : List Item},
    (sel, block) ∈ rulesIn items → ∀ o, (o ∈ occL env (sel :: rc) [] false sel ∨ o ∈ occItems env (sel :: rc) block) →
      o ∈ occItems env rc items
  | [], h, _, _ => by rw [rulesIn] at h; simp at h
  | .rule sel' block' :: is, h, o, ho => by
    rw [rulesIn, List.mem_cons] at h
    simp only [occItems, List.mem_append]
    rcases h with h | h
    · cases h; exact Or.inl ho
    · exact Or.inr (rulesIn_occ env rc h o ho)
  | .at n p (some b) :: is, h, o, ho => by
    rw [rulesIn, List.mem_append] at h
    simp only [occItems, List.mem_append]
    rcases h with h | h
    · split at h
      · simp at h
      · exact Or.inl (rulesIn_occ env rc h o ho)
    · exact Or.inr (rulesIn_occ env rc h o ho)
  | .at n p none :: is, h, o, ho => by
    simp only [rulesIn] at h
    simp only [occItems]; exact rulesIn_occ env rc h o ho
  | .decl p v :: is, h, o, ho => by
    simp only [rulesIn] at h
    simp only [occItems]; exact rulesIn_occ env rc h o ho

theorem ruleAt_occ (env : Env) {rc rc' : RCtx} {items block : List Item} {sel : List Cx}
    (h : RuleAt rc items rc' sel block) : ∀ o ∈ occL env (sel :: rc') [] false sel, o ∈ occItems env rc items := by
  induction h with
  | here h => intro o ho; exact rulesIn_occ env _ h o (Or.inl ho)
  | nested h _ _ ih => intro o ho; exact rulesIn_occ env _ h o (Or.inr (ih o ho))

/-- What is visited is in the style sheet, and so is the complex selector around it
    (sec-css-unused-selector-warnings). -/
theorem Visits.occ {sheet : List Item} {q : Option Occ} {o : Occ} (h : Visits sheet q o) :
    o ∈ occItems (envOf sheet false) [] sheet ∧
      ∀ o', q = some o' → o' ∈ occItems (envOf sheet false) [] sheet := by
  induction h with
  | rule h hc => exact ⟨ruleAt_occ _ h _ (mem_occL.mpr ⟨_, hc, Or.inl rfl⟩), by simp⟩
  | @arg q o r n a c _ h1 h2 h3 h4 ih =>
    refine ⟨occItems_closed _ sheet [] o ih.1 _ (mem_occR.mpr ⟨r, h1, mem_occS.mpr ⟨_, h2, n, false, a, ?_, ?_⟩⟩), ?_⟩
    · rcases h3 with rfl | rfl <;> rfl
    · exact mem_occL.mpr ⟨c, h4, Or.inl (by rw [Bool.or_false])⟩
    · intro o' heq; cases heq; exact ih.1

/-! ## css.unused.warning -/

section
variable (P : AParams) (sheet : List Item) (t : List Node)

/-- **css.unused.warning.** The compiler reports exactly the visited complex selectors that are not used,
    except the arguments of a pseudo-class whose complex selector is not used. `Visits` skips the content of
    `@keyframes`, the arguments of pseudo-elements and of pseudo-classes other than `:is(...)` and
    `:where(...)`, and the blocks of global block rules. -/
theorem warnings_iff (i : Nat) : i ∈ warnings P sheet t ↔
    ∃ q o, Visits sheet q o ∧ o.c.id = i ∧ o.c.id ∉ (pruneU P sheet t).used ∧
      ∀ o', q = some o' → o'.c.id ∈ (pruneU P sheet t).used :=
  reported_iff _ sheet i

/-- **css.unused.list-entry.** Each complex selector of the selector list of a rule (`q = none`), and of the
    list of a `:is(...)` or `:where(...)` in a used complex selector `q`, is reported exactly when it is not
    used itself: nothing about the other entries of the list, used or not, is asked. -/
theorem entry_reported {q : Option Occ} {o : Occ} (hv : Visits sheet q o)
    (hq : ∀ o', q = some o' → o'.c.id ∈ (pruneU P sheet t).used) :
    o.c.id ∈ warnings P sheet t ↔ o.c.id ∉ (pruneU P sheet t).used := by
  rw [warnings_iff]
  constructor
  · rintro ⟨_, _, _, h, hn, _⟩; rw [← h]; exact hn
  · intro h; exact ⟨q, o, hv, rfl, h, hq⟩

/-- The number of warnings is the number that `css` and `css-full` give (css.unused.warning). -/
theorem warnings_length : (warnings P sheet t).length = warnItems (pruneU P sheet t).used sheet :=
  wItems_length _ sheet

end

mutual

theorem wL_sub (env : Env) (used : List Nat) (rc : RCtx) : ∀ (l : List Cx) (box : Option Bool) (path : List String) (x : Bool),
    (wL used box l).Sublist ((occL env rc path x l).map (·.c.id))
  | [], _, _, _ => by simp [wL]
  | ⟨i, rels⟩ :: cs, box, path, x => by
    have h1 := wR_sub env used rc rels (used.contains i) path x
    have h2 := wL_sub env used rc cs box path x
    simp only [wL, occL, List.map_append, List.cons_append, List.map_cons]
    split
    · exact List.Sublist.cons_cons _ (h1.append h2)
    · exact List.Sublist.cons _ (h1.append h2)

theorem wR_sub (env : Env) (used : List Nat) (rc : RCtx) : ∀ (l : List Rel) (me : Bool) (path : List String) (x : Bool),
    (wR used me l).Sublist ((occR env rc path x l).map (·.c.id))
  | [], _, _, _ => by simp [wR]
  | ⟨i, k, sels⟩ :: rs, me, path, x => by
    have h1 := wS_sub env used rc sels me path (x || isGlobalish env ⟨i, k, sels⟩)
    have h2 := wR_sub env used rc rs me path x
    simp only [wR, occR, List.map_append]
    exact h1.append h2

theorem wS_sub (env : Env) (used : List Nat) (rc : RCtx) : ∀ (l : List Simple) (me : Bool) (path : List String) (x : Bool),
    (wS used me l).Sublist ((occS env rc path x l).map (·.c.id))
  | [], _, _, _ => by simp [wS]
  | .pc n (some a) :: ss, me, path, x => by
    have h1 := wL_sub env used rc a (some me) (n :: path) (x || n == "not")
    have h2 := wS_sub env used rc ss me path x
    simp only [wS, occS, List.map_append]
    split
    · exact h1.append h2
    · exact (List.nil_sublist _).append h2
  | .pe n (some a) :: ss, me, path, x => by
    have h2 := wS_sub env used rc ss me path x
    simp only [wS, occS, List.map_append]
    exact h2.trans (List.sublist_append_right _ _)
  | .pc _ none :: ss, me, path, x | .pe _ none :: ss, me, path, x | .nest :: ss, me, path, x
  | .type .. :: ss, me, path, x | .id _ :: ss, me, path, x | .cls _ :: ss, me, path, x
  | .attr .. :: ss, me, path, x | .nth _ :: ss, me, path, x | .pct _ :: ss, me, path, x
  | .scope :: ss, me, path, x => by
    simp only [wS, occS]; exact wS_sub env used rc ss me path x

end

theorem wItems_sub (env : Env) (used : List Nat) : ∀ (l : List Item) (rc : RCtx),
    (wItems used l).Sublist ((occItems env rc l).map (·.c.id))
  | [], _ => by simp [wItems]
  | .rule sel block :: is, rc => by
    simp only [wItems, occItems, List.map_append]
    refine ((wL_sub env used _ sel none [] false).append ?_).append (wItems_sub env used is rc)
    split
    · exact List.nil_sublist _
    · exact wItems_sub env used block _
  | .at _ _ (some b) :: is, rc => by
    simp only [wItems, occItems, List.map_append]
    refine List.Sublist.append ?_ (wItems_sub env used is rc)
    split
    · exact List.nil_sublist _
    · exact wItems_sub env used b rc
  | .at _ _ none :: is, rc => by simp only [wItems, occItems]; exact wItems_sub env used is rc
  | .decl _ _ :: is, rc => by simp only [wItems, occItems]; exact wItems_sub env used is rc

section
variable {P : AParams} {sheet : List Item} {t : List Node}

/-- **css.unused.warning, one warning for each selector.** The reported selectors are in the order of the
    style sheet, and none is reported twice. -/
theorem warnings_once (P : AParams) (t : List Node) (hd : Distinct sheet) :
    (warnings P sheet t).Sublist ((occItems (envOf sheet false) [] sheet).map (·.c.id)) ∧
      (warnings P sheet t).Nodup :=
  have h := wItems_sub (envOf sheet false) (pruneU P sheet t).used sheet []
  ⟨h, hd.sublist h⟩

/-! ## css.unused.global, css.unused.global-arguments, css.analysis.not -/

theorem not_reported {i : Nat} (h : i ∈ (pruneU P sheet t).used) : i ∉ warnings P sheet t := by
  intro hw
  obtain ⟨_, o, _, rfl, hn, _⟩ := (warnings_iff P sheet t i).mp hw
  exact hn h

theorem step_used {i : Nat} (h : i ∈ stepOne (envOf sheet false) sheet) : i ∈ (pruneU P sheet t).used :=
  List.mem_append_right _ h

/-- **css.unused.global, first half.** A global complex selector, anywhere in the style sheet (in the
    selector list of a rule or in arguments), is used and is not reported, whatever the component. -/
theorem global_not_reported {o : Occ} (ho : o ∈ occItems (envOf sheet false) [] sheet)
    (hg : ∀ r ∈ o.c.rels, r.isGlobal = true ∨ (envOf sheet false).globalLike r = true) :
    o.c.id ∈ (pruneU P sheet t).used ∧ o.c.id ∉ warnings P sheet t := by
  have h : o.c.id ∈ (pruneU P sheet t).used := by
    refine step_used (List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨ho, ?_⟩, rfl⟩)
    rw [Bool.or_eq_true]; right
    rw [List.all_eq_true]
    intro r hr
    exact (Bool.or_eq_true _ _).mpr (hg r hr)
  exact ⟨h, not_reported h⟩

theorem exempt_not_reported {o : Occ} (ho : o ∈ occItems (envOf sheet false) [] sheet) (hx : o.exempt = true) :
    o.c.id ∈ (pruneU P sheet t).used ∧ o.c.id ∉ warnings P sheet t := by
  have h : o.c.id ∈ (pruneU P sheet t).used :=
    step_used (List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨ho, by rw [hx]; rfl⟩, rfl⟩)
  exact ⟨h, not_reported h⟩

/-- **css.unused.global-arguments.** No complex selector in the arguments of a simple selector of a global
    or global-like relative selector `r`, at any depth, is reported, whatever the component. -/
theorem global_arguments {o : Occ} (ho : o ∈ occItems (envOf sheet false) [] sheet) {r : Rel} (hr : r ∈ o.c.rels)
    (hg : r.isGlobal = true ∨ (envOf sheet false).globalLike r = true) :
    ∀ i ∈ usedDeep.usedSels r.sels, i ∈ (pruneU P sheet t).used ∧ i ∉ warnings P sheet t := by
  intro i hi
  have key : ∀ (l : List Simple) (path : List String), i ∈ usedDeep.usedSels l →
      ∃ o' ∈ occS (envOf sheet false) o.rc path true l, o'.c.id = i ∧ o'.exempt = true := by
    intro l
    induction l with
    | nil => intro path h; simp [usedDeep.usedSels] at h
    | cons s ss ih =>
      intro path h
      have hcons : ∀ (n : String) (a : List Cx), argsOf s = some (n, false, a) ∨ argsOf s = some (n, true, a) →
          usedDeep.usedSels (s :: ss) = usedDeep a ++ usedDeep.usedSels ss →
          ∃ o' ∈ occS (envOf sheet false) o.rc path true (s :: ss), o'.c.id = i ∧ o'.exempt = true := by
        intro n a ha heq
        rw [heq, List.mem_append] at h
        rcases h with h | h
        · obtain ⟨o', ho', h1, h2, _⟩ := deep_occ (envOf sheet false) o.rc a (n :: path) (by simp) i h
          refine ⟨o', mem_occS.mpr ⟨s, by simp, ?_⟩, h1, h2⟩
          rcases ha with ha | ha
          · exact ⟨n, false, a, ha, ho'⟩
          · exact ⟨n, true, a, ha, ho'⟩
        · obtain ⟨o', ho', h⟩ := ih path h
          obtain ⟨s', hs', h'⟩ := mem_occS.mp ho'
          exact ⟨o', mem_occS.mpr ⟨s', by simp [hs'], h'⟩, h⟩
      have hskip : usedDeep.usedSels (s :: ss) = usedDeep.usedSels ss →
          ∃ o' ∈ occS (envOf sheet false) o.rc path true (s :: ss), o'.c.id = i ∧ o'.exempt = true := by
        intro heq
        rw [heq] at h
        obtain ⟨o', ho', h⟩ := ih path h
        obtain ⟨s', hs', h'⟩ := mem_occS.mp ho'
        exact ⟨o', mem_occS.mpr ⟨s', by simp [hs'], h'⟩, h⟩
      cases s with
      | pc n a =>
        cases a with
        | none => exact hskip (by simp only [usedDeep.usedSels])
        | some a =>
          refine hcons n a ?_ (by simp only [usedDeep.usedSels])
          cases h' : (n == "not") <;> simp [argsOf, h']
      | pe n a =>
        cases a with
        | none => exact hskip (by simp only [usedDeep.usedSels])
        | some a => exact hcons ("::" ++ n) a (Or.inl rfl) (by simp only [usedDeep.usedSels])
      | _ => exact hskip (by simp only [usedDeep.usedSels])
  obtain ⟨o', ho', rfl, hx⟩ := key r.sels o.path hi
  refine exempt_not_reported (occItems_closed _ sheet [] o ho _ (mem_occR.mpr ⟨r, hr, ?_⟩)) hx
  have : isGlobalish (envOf sheet false) r = true := (Bool.or_eq_true _ _).mpr hg
  rw [this, Bool.or_true]; exact ho'

/-- **css.analysis.not, second half.** No complex selector in the arguments of a `:not(...)`, at any depth,
    is reported: they are used, whatever the component, and whether or not the analysis gets to the
    `:not(...)`. -/
theorem not_arguments {o : Occ} (ho : o ∈ occItems (envOf sheet false) [] sheet) {r : Rel} (hr : r ∈ o.c.rels)
    {a : List Cx} (ha : .pc "not" (some a) ∈ r.sels) :
    ∀ i ∈ usedDeep a, i ∈ (pruneU P sheet t).used ∧ i ∉ warnings P sheet t := by
  intro i hi
  obtain ⟨o', ho', rfl, hx, _⟩ := deep_occ (envOf sheet false) o.rc a ("not" :: o.path) (by simp) i hi
  refine exempt_not_reported (occItems_closed _ sheet [] o ho _ (mem_occR.mpr ⟨r, hr, mem_occS.mpr
    ⟨_, ha, "not", true, a, rfl, ?_⟩⟩)) hx
  rw [Bool.or_true]; exact ho'

/-! ## Selectors that might match nothing -/

/-- The complex selector at `o` is used by step 1 of PruneStyleSheet (sec-prunestylesheet): it is an
    argument of a global or global-like relative selector or of `:not(...)`, or it is global. -/
def StepOne (sheet : List Item) (o : Occ) : Prop :=
  o.exempt = true ∨ ∀ r ∈ o.c.rels, r.isGlobal = true ∨ (envOf sheet false).globalLike r = true

/-- A selector that step 1 does not mark and that has no reason to be used (`Why`) is not used
    (sec-prunestylesheet). -/
theorem unused_of (hS : SibsIn P t) (hd : Distinct sheet) {o : Occ} (ho : o ∈ occItems (envOf sheet false) [] sheet)
    (h1 : ¬ StepOne sheet o) (h2 : ¬ Why P (envOf sheet false) t o) : o.c.id ∉ (pruneU P sheet t).used := by
  intro h
  rcases used_why hS h with h | ⟨o', ho', hid, hw⟩
  · obtain ⟨o', ho', hid⟩ := List.mem_map.mp h
    obtain ⟨ho', hx⟩ := List.mem_filter.mp ho'
    obtain rfl := hd.inj ho' ho hid
    refine h1 (((Bool.or_eq_true _ _).mp hx).imp id fun h r hr => ?_)
    exact (Bool.or_eq_true _ _).mp (List.all_eq_true.mp h r hr)
  · obtain rfl := hd.inj ho' ho hid
    exact h2 hw

/-- **css.unused.in-is.** An argument `o` of `:is(...)` or `:where(...)` in the visited complex selector
    `q` is reported if `q` is used and `o` might match no element of the component. `IsOk` is the meaning of
    "might match" of css.analysis.is-where. The exception `StepOne` is that of css.unused.global,
    css.unused.global-arguments and css.analysis.not. -/
theorem in_is (hS : SibsIn P t) (hd : Distinct sheet) {q o : Occ} (hv : Visits sheet (some q) o)
    (hq : q.c.id ∈ (pruneU P sheet t).used) (h1 : ¬ StepOne sheet o)
    (hm : ∀ e ∈ elements t, ¬ IsOk P (envOf sheet false) o.rc e o.c) : o.c.id ∈ warnings P sheet t := by
  refine (warnings_iff P sheet t _).mpr ⟨some q, o, hv, rfl, unused_of hS hd hv.occ.1 h1 ?_, by rintro _ ⟨⟩; exact hq⟩
  cases hv with
  | arg _ _ _ hn _ =>
    rintro (h | ⟨_, e, he, h⟩ | ⟨h, _⟩)
    · exact h1 (Or.inl h)
    · exact hm e he h
    · rcases hn with rfl | rfl <;> simp at h

theorem glob_of_globalish {env : Env} {rc : RCtx} {r : Rel} (h : r.isGlobal = true ∨ env.globalLike r = true) :
    Glob env rc r := by
  unfold Glob
  rw [Nat.add_comm, globalFM_succ]
  rcases h with h | h <;> simp [h]

theorem glob_comb {env : Env} {rc : RCtx} {r : Rel} {k : Option Comb} (h : Glob env rc ⟨r.id, k, r.sels⟩) :
    Glob env rc r := by
  unfold Glob at h ⊢
  rwa [isGlobalFM_comb] at h

theorem rootHas_plain {env : Env} {r : Rel} (h : r.sels.any (Simple.isPC "root") = false) : rootHas env r = r := by
  unfold rootHas; simp [h]

/-- Truncate keeps every relative selector that is not global (sec-matchingselectors), of one with `:root` only the
    `:has(...)` (`rootHas`). -/
theorem truncate_keeps (env : Env) (i : Nat) {r : Rel} (hk : keeps env r = true) : ∀ l : List Rel, r ∈ l →
    rootHas env r ∈ truncate env ⟨i, l⟩
  | [], h => by simp at h
  | x :: l, h => by
    rw [truncate_step env i]
    rcases List.mem_cons.mp h with rfl | h
    · split
      · simp
      · exact List.mem_cons_self
    · have ih := truncate_keeps env i hk l h
      split
      · rename_i he; rw [he] at ih; simp at ih
      · exact List.mem_cons_of_mem _ ih

/-- MatchingSelectors keeps them too, up to the combinator of the first one (sec-matchingselectors). -/
theorem matching_keeps (env : Env) (rc : RCtx) (c : Cx) {r : Rel} (hr : r ∈ c.rels) (hk : keeps env r = true) :
    ∃ k, (⟨r.id, k, (rootHas env r).sels⟩ : Rel) ∈ matchingSelectors env rc c := by
  have h := truncate_keeps env c.id hk c.rels hr
  have hid : (rootHas env r).id = r.id := by unfold rootHas; split <;> rfl
  have self : (⟨r.id, (rootHas env r).comb, (rootHas env r).sels⟩ : Rel) = rootHas env r := by rw [← hid]; cases rootHas env r; rfl
  unfold matchingSelectors
  simp only
  split
  · split
    · rename_i x xs heq
      rw [show truncate env ⟨c.id, c.rels⟩ = x :: xs from heq] at h
      rcases List.mem_cons.mp h with h | h
      · exact ⟨x.comb.orElse fun _ => some .desc, by rw [h] at hid ⊢; rw [← hid]; simp⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rw [self]; exact h))⟩
    · rename_i heq
      rw [show truncate env ⟨c.id, c.rels⟩ = [] from heq] at h; simp at h
  · exact ⟨_, by rw [self]; exact h⟩

/-- **css.unused.global, second half.** A complex selector `c` of a rule that has a scoped part `r` is reported
    when it might match no element of the component, whatever its other parts are: a `:global(...)` in it does
    not make it used. `r` is a scoped part if it is not global for the matching, and neither is what
    MatchingSelectors keeps of it: `r` itself, or, if it has a `:root`, its `:has(...)` (`rootHas`).
    `isNestedInGlobalParent` is the exception of css.analysis.nesting-global-parent. -/
theorem scoped_part_reported (hS : SibsIn P t) (hd : Distinct sheet) {rc : RCtx} {sel : List Cx} {block : List Item}
    (hat : RuleAt [] sheet rc sel block) {c : Cx} (hc : c ∈ sel)
    {r : Rel} (hr : r ∈ c.rels) (hs : ¬ Glob (envOf sheet false) (sel :: rc) r)
    (hroot : ¬ Glob (envOf sheet false) (sel :: rc) (rootHas (envOf sheet false) r))
    (hn : isNestedInGlobalParent c (sel :: rc) = false)
    (hm : ∀ e ∈ elements t, ∀ dir, ¬ Applies P (envOf sheet false) (sel :: rc)
      (matchingSelectors (envOf sheet false) (sel :: rc) c) e dir) : c.id ∈ warnings P sheet t := by
  have hv : Visits sheet none ⟨sel :: rc, [], false, c⟩ := .rule hat hc
  have hr1 : r.isGlobal = false := by
    cases h : r.isGlobal with
    | false => rfl
    | true => exact absurd (glob_of_globalish (Or.inl h)) hs
  have hr2 : (envOf sheet false).globalLike r = false := by
    cases h : (envOf sheet false).globalLike r with
    | false => rfl
    | true => exact absurd (glob_of_globalish (Or.inr h)) hs
  refine (warnings_iff P sheet t _).mpr ⟨none, _, hv, rfl, unused_of hS hd hv.occ.1 ?_ ?_, by simp⟩
  · rintro (h | h)
    · simp at h
    · rcases h r hr with h | h
      · rw [hr1] at h; simp at h
      · rw [hr2] at h; simp at h
  · rintro (h | h | h | ⟨e, he, dir, h⟩)
    · obtain ⟨k, hk⟩ := matching_keeps (envOf sheet false) (sel :: rc) c hr
        (by simp [keeps, hr1, hr2, startsBlock_false hr1])
      have hid : (rootHas (envOf sheet false) r).id = r.id := by unfold rootHas; split <;> rfl
      exact hroot (glob_comb (by rw [hid]; exact h _ hk))
    · exact hs (h r hr)
    · rw [show isNestedInGlobalParent c (sel :: rc) = true from h] at hn; simp at hn
    · exact hm e he dir h

/-! ## The marks of one entry -/

theorem itemsCost_mem (rc : RCtx) (sel : List Cx) (block : List Item) : ∀ items : List Item, (sel, block) ∈ rulesIn items →
    rCost (sel :: rc) ≤ itemsCost rc items ∧ itemsCost (sel :: rc) block ≤ itemsCost rc items
  | [], h => by rw [rulesIn] at h; simp at h
  | .rule sel' block' :: is, h => by
    rw [rulesIn, List.mem_cons] at h
    simp only [itemsCost]
    rcases h with h | h
    · cases h; omega
    · have := itemsCost_mem rc sel block is h; omega
  | .at n p (some b) :: is, h => by
    rw [rulesIn, List.mem_append] at h
    simp only [itemsCost]
    rcases h with h | h
    · split at h
      · simp at h
      · have := itemsCost_mem rc sel block b h; omega
    · have := itemsCost_mem rc sel block is h; omega
  | .at n p none :: is, h => by simp only [rulesIn] at h; simp only [itemsCost]; exact itemsCost_mem rc sel block is h
  | .decl p v :: is, h => by simp only [rulesIn] at h; simp only [itemsCost]; exact itemsCost_mem rc sel block is h

theorem ruleAt_cost {rc rc' : RCtx} {items block : List Item} {sel : List Cx} (h : RuleAt rc items rc' sel block) :
    rCost (sel :: rc') ≤ itemsCost rc items := by
  induction h with
  | here h => exact (itemsCost_mem _ _ _ _ h).1
  | nested h _ _ ih => exact Nat.le_trans ih (itemsCost_mem _ _ _ _ h).2

theorem els_append (a b : Marks) : (a ++ b).els = a.els ++ b.els := rfl

theorem apply_marks_self (P : AParams) (env : Env) (n : Nat) (l : List Rel) (rc : RCtx) (e : TRef) (hn : 0 < n)
    (h : (applySelectorP P env n l rc e .bwd 0 l.length).1 = true) :
    e.id ∈ (applySelectorP P env n l rc e .bwd 0 l.length).2.els := by
  obtain ⟨n, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [applySelectorP.eq_def] at h ⊢
  by_cases hl : l.length ≤ 0
  · simp only [hl, ↓reduceIte] at h; simp at h
  · simp only [hl, ↓reduceIte] at h ⊢
    simp only [h, ↓reduceIte, els_append, List.mem_append, List.mem_singleton, or_true]

theorem prune_base_here (P : AParams) (env : Env) (fuel : Nat) (els : List TRef) (rc : RCtx)
    (sel : List Cx) (block : List Item) (c : Cx) (hc : c ∈ sel) : ∀ items : List Item, (sel, block) ∈ rulesIn items →
    ((everyIsGlobal env fuel (matchingSelectors env (sel :: rc) c) 0 (matchingSelectors env (sel :: rc) c).length (sel :: rc) = true ∨
        isNestedInGlobalParent c (sel :: rc) = true) → c.id ∈ (pruneItemsP P env fuel els rc items).used) ∧
    ∀ e ∈ els, ∀ i ∈ (applySelectorP P env fuel (matchingSelectors env (sel :: rc) c) (sel :: rc) e .bwd 0
      (matchingSelectors env (sel :: rc) c).length).2.els, i ∈ (pruneItemsP P env fuel els rc items).els
  | [], h => by rw [rulesIn] at h; simp at h
  | .rule sel' block' :: is, h => by
    rw [rulesIn, List.mem_cons] at h
    rw [pruneItemsP]
    rcases h with h | h
    · cases h
      constructor
      · intro hb
        rw [Marks.used_append, Marks.used_append, List.mem_append, List.mem_append]
        left; left
        refine foldl_of Marks.used _ c.id ?_ c ?_ sel hc _
        · intro acc c' hz
          apply foldl_mono Marks.used
          · intro acc' y hz'
            simp only [Marks.used_append, List.mem_append]
            exact Or.inl (Or.inl hz')
          · rw [Marks.used_append, List.mem_append]; exact Or.inl hz
        · intro acc
          apply foldl_mono Marks.used
          · intro acc' y hz'
            simp only [Marks.used_append, List.mem_append]
            exact Or.inl (Or.inl hz')
          · rw [Marks.used_append, List.mem_append]
            right
            rw [← Bool.or_eq_true] at hb
            simp only [hb, ↓reduceIte]
            simp
      · intro e he i hi
        rw [els_append, els_append, List.mem_append, List.mem_append]
        left; left
        refine foldl_of Marks.els _ i ?_ c ?_ sel hc _
        · intro acc c' hz
          apply foldl_mono Marks.els
          · intro acc' y hz'
            simp only [els_append, List.mem_append]
            exact Or.inl (Or.inl hz')
          · rw [els_append, List.mem_append]; exact Or.inl hz
        · intro acc
          refine foldl_of Marks.els _ i ?_ e ?_ els he _
          · intro acc' y hz'
            simp only [els_append, List.mem_append]
            exact Or.inl (Or.inl hz')
          · intro acc'
            simp only [els_append, List.mem_append]
            exact Or.inl (Or.inr hi)
    · have ih := prune_base_here P env fuel els rc sel block c hc is h
      exact ⟨fun hA => List.mem_append_right _ (ih.1 hA), fun e he i hi => List.mem_append_right _ (ih.2 e he i hi)⟩
  | .at n p (some b) :: is, h => by
    rw [rulesIn, List.mem_append] at h
    rw [pruneItemsP]
    rcases h with h | h
    · split at h
      · simp at h
      · have ih := prune_base_here P env fuel els rc sel block c hc b h
        exact ⟨fun hA => List.mem_append_left _ (ih.1 hA), fun e he i hi => List.mem_append_left _ (ih.2 e he i hi)⟩
    · have ih := prune_base_here P env fuel els rc sel block c hc is h
      exact ⟨fun hA => List.mem_append_right _ (ih.1 hA), fun e he i hi => List.mem_append_right _ (ih.2 e he i hi)⟩
  | .at n p none :: is, h => by
    simp only [rulesIn] at h; simp only [pruneItemsP]; exact prune_base_here P env fuel els rc sel block c hc is h
  | .decl p v :: is, h => by
    simp only [rulesIn] at h; simp only [pruneItemsP]; exact prune_base_here P env fuel els rc sel block c hc is h

theorem prune_nested_els (P : AParams) (env : Env) (fuel : Nat) (els : List TRef) (rc : RCtx)
    (sel : List Cx) (block : List Item) (hg : isGlobalBlockRule sel = false) : ∀ items : List Item, (sel, block) ∈ rulesIn items →
    ∀ i ∈ (pruneItemsP P env fuel els (sel :: rc) block).els, i ∈ (pruneItemsP P env fuel els rc items).els
  | [], h => by rw [rulesIn] at h; simp at h
  | .rule sel' block' :: is, h => by
    rw [rulesIn, List.mem_cons] at h
    rw [pruneItemsP]
    rcases h with h | h
    · cases h
      rw [hg]
      exact fun i hi => List.mem_append_left _ (List.mem_append_right _ hi)
    · exact fun i hi => List.mem_append_right _ (prune_nested_els P env fuel els rc sel block hg is h i hi)
  | .at n p (some b) :: is, h => by
    rw [rulesIn, List.mem_append] at h
    rw [pruneItemsP]
    rcases h with h | h
    · split at h
      · simp at h
      · exact fun i hi => List.mem_append_left _ (prune_nested_els P env fuel els rc sel block hg b h i hi)
    · exact fun i hi => List.mem_append_right _ (prune_nested_els P env fuel els rc sel block hg is h i hi)
  | .at n p none :: is, h => by
    simp only [rulesIn] at h; simp only [pruneItemsP]; exact prune_nested_els P env fuel els rc sel block hg is h
  | .decl p v :: is, h => by
    simp only [rulesIn] at h; simp only [pruneItemsP]; exact prune_nested_els P env fuel els rc sel block hg is h

theorem prune_base (P : AParams) (env : Env) (fuel : Nat) (els : List TRef) {rc rc' : RCtx}
    {items : List Item} {sel : List Cx} {block : List Item} (h : RuleAt rc items rc' sel block) (c : Cx) (hc : c ∈ sel) :
    ((everyIsGlobal env fuel (matchingSelectors env (sel :: rc') c) 0 (matchingSelectors env (sel :: rc') c).length (sel :: rc') = true ∨
        isNestedInGlobalParent c (sel :: rc') = true) → c.id ∈ (pruneItemsP P env fuel els rc items).used) ∧
    ∀ e ∈ els, ∀ i ∈ (applySelectorP P env fuel (matchingSelectors env (sel :: rc') c) (sel :: rc') e .bwd 0
      (matchingSelectors env (sel :: rc') c).length).2.els, i ∈ (pruneItemsP P env fuel els rc items).els := by
  induction h with
  | here h => exact prune_base_here P env fuel els _ _ _ c hc _ h
  | nested h hg _ ih =>
    have h1 := ih hc
    exact ⟨fun hb => (prune_nested P env fuel els _ _ _ hg _ h).2 _ (h1.1 hb),
      fun e he i hi => prune_nested_els P env fuel els _ _ _ hg _ h i (h1.2 e he i hi)⟩

/-- What PruneStyleSheet marks for the entry `c` of a rule at any depth, whatever the other entries are
    (step 2.a of sec-prunestylesheet). -/
theorem entry_marks {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block)
    {c : Cx} (hc : c ∈ sel) :
    ((∀ q ∈ matchingSelectors (envOf sheet false) (sel :: rc) c, Glob (envOf sheet false) (sel :: rc) q) →
      c.id ∈ (pruneU P sheet t).used) ∧
    (isNestedInGlobalParent c (sel :: rc) = true → c.id ∈ (pruneU P sheet t).used) ∧
    ∀ e ∈ elements t, Applies P (envOf sheet false) (sel :: rc) (matchingSelectors (envOf sheet false) (sel :: rc) c) e .bwd →
      c.id ∈ (pruneU P sheet t).used ∧ e.id ∈ (pruneU P sheet t).els := by
  have h1 := ruleAt_cost hat
  have h2 := matching_cost (env := envOf sheet false) (rc := rc) hc
  have hb := prune_base P (envOf sheet false) (itemsCost [] sheet) (elements t) hat c hc
  refine ⟨fun h => List.mem_append_left _ (hb.1 (Or.inl ?_)), fun h => List.mem_append_left _ (hb.1 (Or.inr h)), ?_⟩
  · simpa [everyIsGlobal] using (glob_all (n := itemsCost [] sheet) (by simp only [selCost] at h2; omega)).mpr h
  · intro e he h
    have ha : (applySelectorP P (envOf sheet false) (itemsCost [] sheet) (matchingSelectors (envOf sheet false) (sel :: rc) c)
        (sel :: rc) e .bwd 0 (matchingSelectors (envOf sheet false) (sel :: rc) c).length).1 = true := by
      rw [apply_fuel (by omega)]; exact h
    exact ⟨List.mem_append_left _ ((prune_at P _ _ _ hat c hc e he).2 ha), List.mem_append_left _
      (hb.2 e he _ (apply_marks_self P _ _ _ _ e (by simp only [selCost] at h2; omega) ha))⟩

theorem nested_alone (sel : List Cx) (c : Cx) (rc : RCtx) :
    isNestedInGlobalParent c (sel :: rc) = isNestedInGlobalParent c ([c] :: rc) := by cases rc <;> rfl

/-- **css.unused.list-entry.** Whether the entry `c` of the selector list of a rule is reported is decided by
    `c` as if it were the only entry (`[c]` in the place of `sel`): if it is reported, it is not used by step
    1, is not global, and might match no element; and if there is no reason to use it, it is reported. The
    other entries matter only for the global context of a `:has(...)` in `c` (css.analysis.has), which `hg`
    keeps the same. -/
theorem list_entry (hS : SibsIn P t) (hd : Distinct sheet) {rc : RCtx} {sel : List Cx} {block : List Item}
    (hat : RuleAt [] sheet rc sel block) {c : Cx} (hc : c ∈ sel)
    (hg : InGlobalContext (envOf sheet false) (sel :: rc) ↔ InGlobalContext (envOf sheet false) ([c] :: rc)) :
    (c.id ∈ warnings P sheet t → ¬ StepOne sheet ⟨[c] :: rc, [], false, c⟩ ∧
      (¬ ∀ q ∈ matchingSelectors (envOf sheet false) ([c] :: rc) c, Glob (envOf sheet false) ([c] :: rc) q) ∧
      isNestedInGlobalParent c ([c] :: rc) = false ∧
      ∀ e ∈ elements t, ¬ Applies P (envOf sheet false) ([c] :: rc) (matchingSelectors (envOf sheet false) ([c] :: rc) c) e .bwd) ∧
    (¬ StepOne sheet ⟨[c] :: rc, [], false, c⟩ → ¬ Why P (envOf sheet false) t ⟨[c] :: rc, [], false, c⟩ →
      c.id ∈ warnings P sheet t) := by
  have hv : Visits sheet none ⟨sel :: rc, [], false, c⟩ := .rule hat hc
  have hmat : matchingSelectors (envOf sheet false) (sel :: rc) c = matchingSelectors (envOf sheet false) ([c] :: rc) c := rfl
  obtain ⟨m1, m2, m3⟩ := entry_marks (P := P) (t := t) hat hc
  constructor
  · intro hw
    have hu : c.id ∉ (pruneU P sheet t).used := fun h => not_reported h hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (h | h)
      · simp at h
      · exact hu (global_not_reported (P := P) (t := t) hv.occ.1 h).1
    · intro h
      refine hu (m1 ?_)
      rw [hmat]
      exact fun q hq => (glob_alone sel c rc q).mpr (h q hq)
    · cases h : isNestedInGlobalParent c ([c] :: rc) with
      | false => rfl
      | true => exact absurd (m2 (by rw [nested_alone]; exact h)) hu
    · intro e he h
      refine hu (m3 e he ?_).1
      rw [hmat]; exact (applies_alone hg _ e .bwd).mpr h
  · intro h1 h2
    refine (warnings_iff P sheet t _).mpr ⟨none, _, hv, rfl, unused_of hS hd hv.occ.1 h1 ?_, by simp⟩
    rintro (h | h | h | ⟨e, he, dir, h⟩)
    · exact h2 (Or.inl fun q hq => (glob_alone sel c rc q).mp (h q hq))
    · exact h2 (Or.inr (Or.inl fun q hq => (glob_alone sel c rc q).mp (h q hq)))
    · exact h2 (Or.inr (Or.inr (Or.inl (by rw [← nested_alone sel]; exact h))))
    · exact h2 (Or.inr (Or.inr (Or.inr ⟨e, he, dir, (applies_alone hg _ e dir).mp h⟩)))

/-- css.unused.list-entry for the list itself: what is reported for a list is what is reported for its parts,
    in order. -/
theorem list_split (used : List Nat) (box : Option Bool) (a b : List Cx) :
    wL used box (a ++ b) = wL used box a ++ wL used box b := by
  induction a with
  | nil => simp [wL]
  | cons c cs ih => obtain ⟨i, r⟩ := c; simp only [List.cons_append, wL, ih, List.append_assoc]

/-! ## css.analysis.nesting-global-parent -/

/-- The rule with the selector list `sel` and the rule context `rc'` is in the items, and each rule around it is
    kept (it has a used selector) and is not a global block rule (sec-effective-style-sheet). -/
inductive KeptAt (used : List Nat) : RCtx → List Item → RCtx → List Cx → List Item → Prop
  | here {rc items sel block} : (sel, block) ∈ rulesIn items → KeptAt used rc items rc sel block
  | nested {rc items sel block rc' sel' block'} : (sel, block) ∈ rulesIn items → isGlobalBlockRule sel = false →
      (usedOf used sel).isEmpty = false → KeptAt used (sel :: rc) block rc' sel' block' → KeptAt used rc items rc' sel' block'

theorem KeptAt.ruleAt {used : List Nat} {rc rc' : RCtx} {items block : List Item} {sel : List Cx}
    (h : KeptAt used rc items rc' sel block) : RuleAt rc items rc' sel block := by
  induction h with
  | here h => exact .here h
  | nested h hg _ _ ih => exact .nested h hg ih

theorem effItems_sub (env : Env) (m : Marks) (Q : Option (List Cx)) (b : Bool) (sel : List Cx)
    (bl : List Item) (hu : (usedOf m.used sel).isEmpty = false) (hg : isGlobalBlockRule sel = false) (x : FlatRule)
    (hx : x ∈ effItemsU env m (some ((usedOf m.used sel).map (effCx Q (unusedArgs m.used sel) m.rels b)))
      (b || hasLocal env sel) false bl) :
    ∀ (items : List Item), (sel, bl) ∈ rulesIn items → x ∈ effItemsU env m Q b false items
  | [], h => by rw [rulesIn] at h; simp at h
  | .rule sel' block :: is, h => by
    rw [rulesIn, List.mem_cons] at h
    rw [effItemsU]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases h with h | h
    · cases h
      simp only [hu, lone_not_block hg, hg, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)
    · have := effItems_sub env m Q b sel bl hu hg x hx is h
      split
      · exact this
      · split
        · exact List.mem_append_right _ this
        · exact List.mem_append_right _ this
  | .at n p (some bk) :: is, h => by
    rw [rulesIn, List.mem_append] at h
    rw [effItemsU, List.mem_append]
    rcases h with h | h
    · left
      split at h
      · simp at h
      · rename_i hk
        rw [ite_eq_right hk]
        exact effItems_sub env m Q b sel bl hu hg x hx bk h
    · exact Or.inr (effItems_sub env m Q b sel bl hu hg x hx is h)
  | .at n p none :: is, h => by
    simp only [rulesIn] at h
    simp only [effItemsU]; exact effItems_sub env m Q b sel bl hu hg x hx is h
  | .decl p v :: is, h => by
    simp only [rulesIn] at h
    simp only [effItemsU]; exact effItems_sub env m Q b sel bl hu hg x hx is h

theorem KeptAt.effective {env : Env} {m : Marks} {rc rc' : RCtx} {items block : List Item} {sel : List Cx}
    (h : KeptAt m.used rc items rc' sel block) (hu : (usedOf m.used sel).isEmpty = false) (hl : isLoneGlobal sel = false) :
    ∀ (Q : Option (List Cx)) (b : Bool), ∃ Q' b', ⟨(usedOf m.used sel).map (effCx Q' (unusedArgs m.used sel) m.rels b'), propsOf block⟩ ∈
      effItemsU env m Q b false items := by
  induction h with
  | here h => intro Q b; exact ⟨Q, b, mem_effItemsU env m Q b _ _ hu hl _ h⟩
  | nested h hg hk _ ih =>
    intro Q b
    obtain ⟨Q', b', hx⟩ := ih hu hl _ _
    exact ⟨Q', b', effItems_sub env m Q b _ _ hk hg _ hx _ h⟩

/-- A selector list in which IsNestedInGlobalParent finds a parent has a parent rule with a global selector
    (sec-prunestylesheet). -/
theorem nested_parent {c : Cx} {sel parent : List Cx} {rc : RCtx} (h : isNestedInGlobalParent c (sel :: parent :: rc) = true) :
    (∃ i k rest rs, c.rels = ⟨i, k, .nest :: rest⟩ :: rs) ∧ ∃ p ∈ parent, ∃ r, p.rels = [r] ∧ r.isGlobal = true := by
  unfold isNestedInGlobalParent at h
  simp only at h
  split at h
  · rename_i i k rest rs heq
    rw [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨_, p, hp, h⟩ := h
    refine ⟨⟨_, _, _, _, heq⟩, p, hp, ?_⟩
    split at h
    · rename_i r hr; exact ⟨r, hr, h⟩
    · simp at h
  · simp at h

/-- **css.analysis.nesting-global-parent.** A complex selector `c` of a rule nested in a rule `parent` for which
    IsNestedInGlobalParent is true is used and is not reported, whatever the component. It is kept in the
    effective style sheet, when the rules around `parent` are: the effective style sheet has a rule for the
    nested rule, and `c` is one of the selectors of that rule. -/
theorem nested_global_parent {rc : RCtx} {parent sel : List Cx} {pb block : List Item}
    (hp : KeptAt (pruneU P sheet t).used [] sheet rc parent pb) (hpb : isGlobalBlockRule parent = false)
    (hin : (sel, block) ∈ rulesIn pb) {c : Cx} (hc : c ∈ sel) (h : isNestedInGlobalParent c (sel :: parent :: rc) = true) :
    c.id ∈ (pruneU P sheet t).used ∧ c.id ∉ warnings P sheet t ∧
    ∃ Q b l1 l2, ⟨l1 ++ effCx Q (unusedArgs (pruneU P sheet t).used sel) (pruneU P sheet t).rels b c :: l2, propsOf block⟩ ∈
      effectiveU sheet (pruneU P sheet t) := by
  have hat : RuleAt [] sheet (parent :: rc) sel block := by
    have : ∀ {rc0 items rc parent pb}, KeptAt (pruneU P sheet t).used rc0 items rc parent pb →
        isGlobalBlockRule parent = false → (sel, block) ∈ rulesIn pb → RuleAt rc0 items (parent :: rc) sel block := by
      intro rc0 items rc parent pb hk
      induction hk with
      | here h => intro hg hin; exact .nested h hg (.here hin)
      | nested h hg _ _ ih => intro hg' hin; exact .nested h hg (ih hg' hin)
    exact this hp hpb hin
  have hu := (entry_marks (P := P) (t := t) hat hc).2.1 h
  obtain ⟨⟨i, k, rest, rs, hrels⟩, p, hpm, r, hpr, hrg⟩ := nested_parent h
  have hpu : p.id ∈ (pruneU P sheet t).used := by
    have hocc := ruleAt_occ (envOf sheet false) hp.ruleAt _ (mem_occL.mpr ⟨p, hpm, Or.inl rfl⟩)
    refine (global_not_reported (P := P) (t := t) hocc ?_).1
    intro r' hr'
    rw [show (⟨parent :: rc, [], false, p⟩ : Occ).c.rels = [r] from hpr, List.mem_singleton] at hr'
    rw [hr']; exact Or.inl hrg
  have ne : ∀ (l : List Cx) (x : Cx), x ∈ l → x.id ∈ (pruneU P sheet t).used → (usedOf (pruneU P sheet t).used l).isEmpty = false := by
    intro l x hx hxu
    have : x ∈ usedOf (pruneU P sheet t).used l := List.mem_filter.mpr ⟨hx, by simpa using hxu⟩
    cases hl : usedOf (pruneU P sheet t).used l with
    | nil => rw [hl] at this; simp at this
    | cons => rfl
  have hl : isLoneGlobal sel = false := by
    cases hl : isLoneGlobal sel with
    | false => rfl
    | true =>
      obtain ⟨_, _, _, rfl⟩ := lone_head hl
      simp only [List.mem_singleton] at hc
      subst hc
      simp at hrels
  have hk : KeptAt (pruneU P sheet t).used [] sheet (parent :: rc) sel block := by
    have : ∀ {rc0 items rc parent pb}, KeptAt (pruneU P sheet t).used rc0 items rc parent pb →
        isGlobalBlockRule parent = false → (usedOf (pruneU P sheet t).used parent).isEmpty = false →
        (sel, block) ∈ rulesIn pb → KeptAt (pruneU P sheet t).used rc0 items (parent :: rc) sel block := by
      intro rc0 items rc parent pb hk
      induction hk with
      | here h => intro hg hn hin; exact .nested h hg hn (.here hin)
      | nested h hg hn _ ih => intro hg' hn' hin; exact .nested h hg hn (ih hg' hn' hin)
    exact this hp hpb (ne parent p hpm hpu) hin
  obtain ⟨Q, b, hx⟩ := hk.effective (env := envOf sheet) (m := pruneU P sheet t) (ne sel c hc hu) hl none false
  have hcu : c ∈ usedOf (pruneU P sheet t).used sel := List.mem_filter.mpr ⟨hc, by simpa using hu⟩
  obtain ⟨l1, l2, hl12⟩ := List.append_of_mem hcu
  refine ⟨hu, not_reported hu, Q, b, l1.map (effCx Q (unusedArgs (pruneU P sheet t).used sel) (pruneU P sheet t).rels b),
    l2.map (effCx Q (unusedArgs (pruneU P sheet t).used sel) (pruneU P sheet t).rels b), ?_⟩
  rw [hl12, List.map_append, List.map_cons] at hx
  exact hx

end

/-! ## css.scope.mark -/

mutual

theorem mark_pos (m : Marks) : ∀ (T : Tree TRef) (ctx ctx' : List (Frame TRef)) (p : Pos TRef),
    p ∈ treePos ctx (documentOf.mark m T) → ∃ q ∈ treePos ctx' T, p.t = documentOf.mark m q.t
  | .mk i ks, ctx, ctx', p, hp => by
    rw [documentOf.mark, treePos, List.mem_cons] at hp
    rw [treePos]
    rcases hp with rfl | hp
    · exact ⟨_, List.mem_cons_self, by rw [documentOf.mark]⟩
    · obtain ⟨q, hq, h⟩ := mark_kids m ks _ i ctx ctx' [] [] p hp
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

theorem mark_kids (m : Marks) : ∀ (ks : List (Tree TRef)) (i i' : Info TRef) (ctx ctx' : List (Frame TRef))
    (b b' : List (Tree TRef)) (p : Pos TRef), p ∈ kidsPos i ctx b (ks.map (documentOf.mark m)) →
      ∃ q ∈ kidsPos i' ctx' b' ks, p.t = documentOf.mark m q.t
  | [], _, _, _, _, _, _, p, hp => by simp [kidsPos] at hp
  | k :: ks, i, i', ctx, ctx', b, b', p, hp => by
    rw [List.map_cons, kidsPos, List.mem_append] at hp
    rw [kidsPos]
    rcases hp with hp | hp
    · obtain ⟨q, hq, h⟩ := mark_pos m k _ (⟨i', b', ks⟩ :: ctx') p hp
      exact ⟨q, List.mem_append_left _ hq, h⟩
    · obtain ⟨q, hq, h⟩ := mark_kids m ks i i' ctx ctx' _ (k :: b') p hp
      exact ⟨q, List.mem_append_right _ hq, h⟩

end

theorem mark_bears (m : Marks) (T : Tree TRef) : (documentOf.mark m T).info.src = T.info.src ∧
    ((documentOf.mark m T).info.bears = true ↔ ∃ e, T.info.src = some e ∧ e.id ∈ m.els) := by
  obtain ⟨i, ks⟩ := T
  rw [documentOf.mark]
  refine ⟨rfl, ?_⟩
  show ((i.src.map fun (s : TRef) => m.els.contains s.id).getD false) = true ↔ ∃ e, i.src = some e ∧ e.id ∈ m.els
  cases i.src with
  | none => simp
  | some e => simp

/-- **css.scope.mark**, for the document of the executable: an element bears the scope if and only if it is an
    instance of an element that PruneStyleSheet marked. An element that is not an instance of an element of
    the component does not. -/
theorem document_bears (t : List Node) (m : Marks) : ∀ p ∈ treePos [] (documentOf t m),
    (p.t.info.bears = true ↔ ∃ e, p.t.info.src = some e ∧ e.id ∈ m.els) := by
  intro p hp
  have hdoc : documentOf t m = documentOf.mark m (.mk { tag := "html", attrs := [] } [.mk { tag := "body", attrs := [] }
      [.mk { tag := "main", attrs := [] } (renderNode [] (.root t))]]) := by
    simp [documentOf, documentOf.mark]
  rw [hdoc] at hp
  obtain ⟨q, _, h⟩ := mark_pos m _ [] [] p hp
  rw [h, (mark_bears m q.t).1]
  exact (mark_bears m q.t).2

/-- **css.scope.mark**, for every possible render (sec-css-analysis-template): in a document in which the
    elements of a render `F` of the component are children of an element `top` that is not of the component,
    an element is an instance only of elements of the component, and bears the scope if and only if
    PruneStyleSheet marked its element. -/
theorem render_bears (P : AParams) (sheet : List Item) (t : List Node) (O : AttrOracle) (F : List (Tree TRef))
    (hF : RendersC O t F) (top : Info TRef) (htop : top.src = none) (htopb : top.bears = false) :
    ∀ p ∈ treePos [] (documentOf.mark (pruneU P sheet t) (.mk top F)),
      (∀ e, p.t.info.src = some e → e ∈ elements t) ∧
      (p.t.info.bears = true ↔ ∃ e, p.t.info.src = some e ∧ e.id ∈ (pruneU P sheet t).els) := by
  intro p hp
  obtain ⟨q, hq, h⟩ := mark_pos (pruneU P sheet t) (.mk top F) [] [] p hp
  have hgood := good_of_rendersC O t F hF top htop htopb q hq
  rw [h, (mark_bears _ q.t).1]
  refine ⟨?_, (mark_bears _ q.t).2⟩
  intro e he
  obtain ⟨T, ctx⟩ := q
  cases ctx with
  | nil => rw [show T.info.src = none from hgood.1] at he; simp at he
  | cons f rest => exact (hgood.2.2.1 e he).1

/-- The elements of a template have different numbers (sec-css-analysis-template). -/
def DistinctEls (t : List Node) : Prop := ((elements t).map TRef.id).Nodup

instance (t : List Node) : Decidable (DistinctEls t) := inferInstanceAs (Decidable (List.Nodup _))

theorem DistinctEls.inj {t : List Node} (h : DistinctEls t) {a b : TRef} (ha : a ∈ elements t) (hb : b ∈ elements t)
    (hi : a.id = b.id) : a = b := by
  have key : ∀ l : List TRef, (l.map TRef.id).Nodup → a ∈ l → b ∈ l → a = b := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons x xs ih =>
      intro hn h1 h2
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
      rcases List.mem_cons.mp h1 with e1 | e1 <;> rcases List.mem_cons.mp h2 with e2 | e2
      · rw [e1, e2]
      · exact absurd (by rw [← hi, e1]) (hn.1 _ e2)
      · exact absurd (by rw [hi, e2]) (hn.1 _ e1)
      · exact ih hn.2 e1 e2
  exact key _ h ha hb

/-- **css.scope.mark, second sentence.** In every possible render, an element that bears the scope is an instance of
    an element of the component that takes part in a match (`Takes`). So an instance of an element that no
    selector might match does not bear it, whatever the style sheet marks otherwise. -/
theorem render_takes (P : AParams) (sheet : List Item) (t : List Node) (hS : SibsIn P t) (hd : DistinctEls t)
    (O : AttrOracle) (F : List (Tree TRef)) (hF : RendersC O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false) :
    ∀ p ∈ treePos [] (documentOf.mark (pruneU P sheet t) (.mk top F)), p.t.info.bears = true →
      ∃ e ∈ elements t, p.t.info.src = some e ∧
        Takes P (envOf sheet false) (occItems (envOf sheet false) [] sheet) e := by
  intro p hp hb
  obtain ⟨h1, h2⟩ := render_bears P sheet t O F hF top htop htopb p hp
  obtain ⟨e, he, hi⟩ := h2.mp hb
  obtain ⟨e', he', hid, ht⟩ := els_why hS hi
  obtain rfl := hd.inj he' (h1 e he) hid
  exact ⟨e', he', he, ht⟩

end SvelteStyle.Pkg17Styling05
