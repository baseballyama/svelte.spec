/-
  Annex D.5 (SvelteStatic), package 04-state-04: what the scan of CheckDuplicateClassMembers
  (sec-checkduplicateclassmembers, `Es.scanMembers`) rejects, read on the class elements.

  `slot` is the key that the algorithm uses for a class element and `Clash a b` says, by the kinds of
  two elements of which `a` is first, that they cannot have the same slot. `scan_ok_iff`: the scan of
  a class body succeeds if and only if no two elements with the same slot clash. `duplicated_iff`
  adds the state fields: `duplicate_class_field` is reported for a class if and only if two of its
  elements clash and are not both state field declarations, or a state field of the constructor has
  the name of an element other than a class field without an initializer.
-/
import SvelteStatic.Pkg04State04

namespace SvelteStatic.Pkg04State04

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-! ## Slots and clashes -/

/-- What CheckDuplicateClassMembers records for a class element (sec-checkduplicateclassmembers
    steps 2.a and 2.b): its key, prefixed with `@` for a static method, and its kind. Nothing for a
    static class field, a computed element, the constructor and a static block. -/
def entry : Es → Option (String × String)
  | .field false k [] v _ => k.fieldName.map (·, if v.isEmpty then "field" else "assigned")
  | .method mk st k [] _ _ =>
    if mk == .constructor then none else k.fieldName.map (fun n => (if st then "@" ++ n else n, mk.str))
  | _ => none

/-- The kind of a class field. (sec-checkduplicateclassmembers step 2.a.iv) -/
def fieldKind (k : String) : Bool := k == "field" || k == "assigned"

/-- Whether an element of kind `b` cannot follow an element of kind `a` with the same key
    (state.field.duplicate-member-plain): one of them is a class field, they have the same kind, or a
    getter or setter follows a method. -/
def clash (a b : String) : Bool :=
  fieldKind a || fieldKind b || a == b || (a == "method" && (b == "get" || b == "set"))

/-- Two recorded elements, the first one first, do not exclude each other. -/
def Compat (a b : String × String) : Prop := a.1 = b.1 → clash a.2 b.2 = false

/-- One step of the scan on a recorded element (sec-checkduplicateclassmembers steps 2.a, 2.b). -/
def stepE (kinds : Kinds) (e : String × String) : Except Unit Kinds :=
  match kinds.lookup e.1 with
  | none => .ok (kinds ++ [e.map id (fun k => [k])])
  | some l =>
    if fieldKind e.2 then .error ()
    else if l.contains e.2 || l.contains "field" || l.contains "assigned" then .error ()
    else if (e.2 == "get" && l == ["set"]) || (e.2 == "set" && l == ["get"]) || e.2 == "method" then
      .ok (setKinds kinds e.1 (l ++ [e.2]))
    else .error ()

/-- The scan of the recorded elements. -/
def scanE : Kinds → List (String × String) → Except Unit Kinds
  | kinds, [] => .ok kinds
  | kinds, e :: es => match stepE kinds e with
    | .error () => .error ()
    | .ok k => scanE k es

theorem entry_method {mk : MethodKind} {st : Bool} {k : Key} {f : Es} {sp : Span} {n : String}
    (h1 : ¬ (mk == .constructor) = true) (h2 : k.fieldName = some n) :
    entry (.method mk st k [] f sp) = some (if st then "@" ++ n else n, mk.str) := by
  simp only [entry, h2, Option.map_some]
  split
  · exact absurd (by assumption) h1
  · rfl

theorem str_get (mk : MethodKind) : (mk.str == "get") = (mk == .get) := by cases mk <;> decide
theorem str_set (mk : MethodKind) : (mk.str == "set") = (mk == .set) := by cases mk <;> decide
theorem str_method (mk : MethodKind) : (mk.str == "method") = (mk == .method) := by
  cases mk <;> decide

theorem scan_eq (kinds : Kinds) (ms : List Es) :
    scanMembers kinds ms = scanE kinds (ms.filterMap entry) := by
  fun_induction scanMembers kinds ms with
  | case1 => rfl
  | case2 _ _ _ _ _ h ih => simp [entry, h, ih]
  | case3 kinds k v sp ms n h st hc =>
    simp only [Bool.and_eq_true] at hc
    have h1 := hc.2
    unfold checkStateFieldMember at h1
    split at h1
    · rename_i l hl
      simp only [List.filterMap_cons, entry, h, Option.map_some, scanE, stepE, hl]
      cases v <;> simp [fieldKind]
    · cases h1
  | case4 kinds k v sp ms n h st _ hc =>
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hc
    simp only [List.filterMap_cons, entry, h, Option.map_some, scanE, stepE, hl]
    cases v <;> simp [fieldKind]
  | case5 kinds k v sp ms n h st _ hc ih =>
    have hl : kinds.lookup n = none := by
      cases h : kinds.lookup n with
      | none => rfl
      | some l => exact absurd (by rw [h]; rfl) hc
    simp only [List.filterMap_cons, entry, h, Option.map_some, scanE, stepE, hl]
    exact ih
  | case6 _ mk _ _ _ _ _ h ih => simp [entry, h, ih]
  | case7 _ mk _ _ _ _ _ h1 h2 ih => simp [entry, h2, ih]
  | case8 kinds mk st k f sp ms h1 n h2 key hl ih =>
    rw [List.filterMap_cons_some (entry_method h1 h2)]; simp only [scanE, stepE]
    rw [show kinds.lookup (if st = true then "@" ++ n else n) = none from hl]
    exact ih
  | case9 kinds mk st k f sp ms h1 n h2 key l hl hc =>
    rw [List.filterMap_cons_some (entry_method h1 h2)]; simp only [scanE, stepE]
    rw [show kinds.lookup (if st = true then "@" ++ n else n) = some l from hl]
    have e1 : fieldKind mk.str = false := by cases mk <;> rfl
    simp only [Bool.false_eq_true, ite_false, e1, hc, ite_true]
  | case10 kinds mk st k f sp ms h1 n h2 key l hl hc hd ih =>
    rw [List.filterMap_cons_some (entry_method h1 h2)]; simp only [scanE, stepE]
    rw [show kinds.lookup (if st = true then "@" ++ n else n) = some l from hl]
    have e1 : fieldKind mk.str = false := by cases mk <;> rfl
    have e2 : ((mk.str == "get" && l == ["set"]) || (mk.str == "set" && l == ["get"]) ||
        mk.str == "method") = true := by
      rw [str_get, str_set, str_method]; exact hd
    simp only [Bool.false_eq_true, ite_false, e1, hc, e2, ite_true]
    exact ih
  | case11 kinds mk st k f sp ms h1 n h2 key l hl hc hd =>
    rw [List.filterMap_cons_some (entry_method h1 h2)]; simp only [scanE, stepE]
    rw [show kinds.lookup (if st = true then "@" ++ n else n) = some l from hl]
    have e1 : fieldKind mk.str = false := by cases mk <;> rfl
    have e2 : ((mk.str == "get" && l == ["set"]) || (mk.str == "set" && l == ["get"]) ||
        mk.str == "method") = false := by
      rw [str_get, str_set, str_method]; exact Bool.eq_false_iff.mpr hd
    simp only [Bool.false_eq_true, ite_false, e1, hc, e2]
  | case12 _ m _ h1 h2 ih =>
    have : entry m = none := by
      unfold entry
      split
      · exact absurd rfl (h1 _ _ _)
      · exact absurd rfl (h2 _ _ _ _ _)
      · rfl
    simp [this, ih]

/-! ## The scan succeeds if and only if nothing clashes -/

theorem lookup_append_other (kinds : Kinds) (k n : String) (l : List String) (h : n ≠ k) :
    (kinds ++ [(k, l)]).lookup n = kinds.lookup n := by
  induction kinds with
  | nil => simp [List.lookup, beq_eq_false_iff_ne.mpr h]
  | cons p ks ih => simp only [List.cons_append, List.lookup]; split <;> simp_all

theorem lookup_setKinds_other (kinds : Kinds) (k n : String) (l : List String) (h : n ≠ k)
    (hk : (kinds.lookup k).isSome = true) : (setKinds kinds k l).lookup n = kinds.lookup n := by
  simp only [setKinds, hk, ite_true]
  clear hk
  induction kinds with
  | nil => rfl
  | cons p ks ih =>
    obtain ⟨k', l'⟩ := p
    simp only [List.map_cons]
    by_cases e : k' = k
    · subst e
      have : (n == k') = false := beq_eq_false_iff_ne.mpr h
      simp only [beq_self_eq_true, ite_true, List.lookup, this]
      exact ih
    · have : (k' == k) = false := beq_eq_false_iff_ne.mpr e
      simp only [this, Bool.false_eq_true, ite_false, List.lookup]
      split
      · rfl
      · exact ih

/-- The kinds recorded for the key `n` by the elements `es`, in order. -/
def kindsOf (n : String) (es : List (String × String)) : List String :=
  (es.filter (fun e => e.1 == n)).map (·.2)

/-- The map `kinds` of the algorithm records the kinds of the elements `es`. -/
def Records (kinds : Kinds) (es : List (String × String)) : Prop :=
  ∀ n, kinds.lookup n = if kindsOf n es = [] then none else some (kindsOf n es)

/-- The kinds that a class element can have. -/
def IsKind (k : String) : Prop :=
  k = "field" ∨ k = "assigned" ∨ k = "get" ∨ k = "set" ∨ k = "method"

theorem kindsOf_append (n : String) (es : List (String × String)) (e : String × String) :
    kindsOf n (es ++ [e]) = kindsOf n es ++ if e.1 = n then [e.2] else [] := by
  simp only [kindsOf, List.filter_append, List.map_append, List.filter_cons, List.filter_nil]
  by_cases h : e.1 = n <;> simp [h]

theorem mem_kindsOf {n k : String} {es : List (String × String)} :
    k ∈ kindsOf n es ↔ (n, k) ∈ es := by
  simp only [kindsOf, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, h3⟩; simp only at h2 h3; subst h2 h3; exact h1
  · intro h; exact ⟨(n, k), ⟨h, rfl⟩, rfl⟩

/-- A nonempty list of kinds that do not clash with a following accessor is the other accessor. -/
theorem only_other {l : List String} {b o : String} (hb : (b = "get" ∧ o = "set") ∨
    (b = "set" ∧ o = "get")) (hk : ∀ a ∈ l, IsKind a) (hp : l.Pairwise (fun x y => clash x y = false))
    (hne : l ≠ []) (hc : ∀ a ∈ l, clash a b = false) : l = [o] := by
  have h1 : ∀ a ∈ l, a = o := by
    intro a ha
    have h2 := hc a ha
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hk a ha with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (revert h2; decide)
  match l, hne with
  | [a], _ => rw [h1 a (by simp)]
  | a :: c :: t, _ =>
    have h3 := List.rel_of_pairwise_cons hp (a' := c) (by simp)
    rw [h1 a (by simp), h1 c (by simp)] at h3
    simp [clash] at h3

/-- One step: the scan accepts an element if and only if no recorded element with its key clashes
    with it, and then records it. -/
theorem step_ok {kinds : Kinds} {es : List (String × String)} {e : String × String}
    (hr : Records kinds es) (hk : ∀ x ∈ es, IsKind x.2) (he : IsKind e.2)
    (hp : es.Pairwise Compat) :
    (∀ x ∈ es, Compat x e) ∧ (∃ k', stepE kinds e = .ok k' ∧ Records k' (es ++ [e])) ∨
    (¬ ∀ x ∈ es, Compat x e) ∧ stepE kinds e = .error () := by
  obtain ⟨n, b⟩ := e
  have hl := hr n
  have hmem : (∀ x ∈ es, Compat x (n, b)) ↔ ∀ a ∈ kindsOf n es, clash a b = false := by
    constructor
    · exact fun h a ha => h (n, a) (mem_kindsOf.mp ha) rfl
    · rintro h ⟨m, a⟩ hx rfl; exact h a (mem_kindsOf.mpr hx)
  have hks : ∀ a ∈ kindsOf n es, IsKind a := fun a ha => hk _ (mem_kindsOf.mp ha)
  have hpk : (kindsOf n es).Pairwise (fun x y => clash x y = false) := by
    refine List.pairwise_map.mpr ?_
    refine List.Pairwise.imp_of_mem ?_ (hp.filter _)
    intro x y hx hy h
    simp only [List.mem_filter, beq_iff_eq] at hx hy
    exact h (hx.2.trans hy.2.symm)
  by_cases h0 : kindsOf n es = []
  · refine .inl ⟨hmem.mpr (by simp [h0]), _, by simp [stepE, hl, h0]; rfl, ?_⟩
    intro m
    rw [kindsOf_append]
    by_cases hm : n = m
    · subst hm
      rw [lookup_append_fresh _ _ _ (by rw [hl]; simp [h0])]
      simp [h0]
    · rw [lookup_append_other _ _ _ _ (Ne.symm hm), hr m]; simp [hm]
  · rw [ite_eq_right h0] at hl
    generalize hL : kindsOf n es = L at hl hmem hks hpk h0
    by_cases hc : ∀ a ∈ L, clash a b = false
    · refine .inl ⟨hmem.mpr hc, ?_⟩
      have e1 : fieldKind b = false := by
        obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h0
        have := hc a (by simp)
        simp only [clash, Bool.or_eq_false_iff] at this
        exact this.1.1.2
      have e2 : (L.contains b || L.contains "field" || L.contains "assigned") = false := by
        simp only [Bool.or_eq_false_iff]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> (refine Bool.eq_false_iff.mpr fun h => ?_) <;>
          have := hc _ (List.contains_iff_mem.mp h) <;> simp [clash, fieldKind] at this
      have e3 : ((b == "get" && L == ["set"]) || (b == "set" && L == ["get"]) || b == "method")
          = true := by
        rcases he with rfl | rfl | rfl | rfl | rfl
        · simp [fieldKind] at e1
        · simp [fieldKind] at e1
        · rw [only_other (.inl ⟨rfl, rfl⟩) hks hpk h0 hc]; decide
        · rw [only_other (.inr ⟨rfl, rfl⟩) hks hpk h0 hc]; decide
        · simp
      refine ⟨setKinds kinds n (L ++ [b]), by
        simp only [stepE, hl, e1, e2, e3, Bool.false_eq_true, ite_false, ite_true], ?_⟩
      intro m
      rw [kindsOf_append]
      by_cases hm : n = m
      · subst hm
        rw [lookup_setKinds_self _ _ _ (by rw [hl]; rfl)]
        simp [hL]
      · rw [lookup_setKinds_other _ _ _ _ (Ne.symm hm) (by rw [hl]; rfl), hr m]; simp [hm]
    · refine .inr ⟨fun h => hc (hmem.mp h), ?_⟩
      simp only [stepE, hl]
      split
      · rfl
      · split
        · rfl
        · split
          · rename_i h1 h2 h3
            exfalso
            apply hc
            intro a ha
            simp only [Bool.or_eq_true, not_or] at h2
            have hab : a ≠ b := fun h => h2.1.1 (List.contains_iff_mem.mpr (h ▸ ha))
            have haf : a ≠ "field" := fun h => h2.1.2 (List.contains_iff_mem.mpr (h ▸ ha))
            have haa : a ≠ "assigned" := fun h => h2.2 (List.contains_iff_mem.mpr (h ▸ ha))
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h3
            rcases h3 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | rfl
            · simp at ha; subst ha; decide
            · simp at ha; subst ha; decide
            · simp [clash, fieldKind, hab, haf, haa]
          · rfl

theorem scanE_iff : ∀ (es done : List (String × String)) (kinds : Kinds), Records kinds done →
    (∀ x ∈ done, IsKind x.2) → (∀ x ∈ es, IsKind x.2) → done.Pairwise Compat →
    ((done ++ es).Pairwise Compat ∧ ∃ k', scanE kinds es = .ok k' ∧ Records k' (done ++ es)) ∨
    (¬ (done ++ es).Pairwise Compat ∧ scanE kinds es = .error ())
  | [], done, kinds, hr, _, _, hp => .inl ⟨by simpa using hp, kinds, rfl, by simpa using hr⟩
  | e :: es, done, kinds, hr, hd, hk, hp => by
    rcases step_ok hr hd (hk e (by simp)) hp with ⟨h1, k', h2, h3⟩ | ⟨h1, h2⟩
    · have := scanE_iff es (done ++ [e]) k' h3 (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hd x hx
        · rw [List.mem_singleton.mp hx]; exact hk e (by simp))
        (fun x hx => hk x (by simp [hx]))
        (List.pairwise_append.mpr ⟨hp, by simp, by simpa using h1⟩)
      simpa only [scanE, h2, List.append_assoc, List.singleton_append] using this
    · refine .inr ⟨fun h => h1 fun x hx => ?_, by simp only [scanE, h2]⟩
      exact (List.pairwise_append.mp h).2.2 x hx e (by simp)

theorem entry_kind {m : Es} {e : String × String} (h : entry m = some e) : IsKind e.2 := by
  unfold entry at h
  split at h
  · obtain ⟨n, _, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only
    split
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · rename_i mk _ _ _ _
    split at h
    · cases h
    · rename_i hc
      obtain ⟨n, _, rfl⟩ := Option.map_eq_some_iff.mp h
      cases mk <;> first | exact absurd rfl hc | simp [IsKind, MethodKind.str]
  · cases h

/-- **The scan of a class body** (sec-checkduplicateclassmembers step 2): it succeeds if and only if
    no two class elements with the same key clash, whatever comes between them; and then the map has,
    for every key, the kinds of the elements with that key, in source order. -/
theorem scan_ok_iff (ms : List Es) :
    ((ms.filterMap entry).Pairwise Compat ∧
      ∃ k', scanMembers [] ms = .ok k' ∧ Records k' (ms.filterMap entry)) ∨
    (¬ (ms.filterMap entry).Pairwise Compat ∧ scanMembers [] ms = .error ()) := by
  rw [scan_eq]
  refine scanE_iff _ [] [] (fun n => rfl) (by simp) ?_ .nil
  intro x hx
  obtain ⟨m, _, h⟩ := List.mem_filterMap.mp hx
  exact entry_kind h

/-- CheckStateFieldMember (sec-checkduplicateclassmembers) after a successful scan: it throws if and
    only if an element with the name `n` is not a class field without an initializer. -/
theorem checkMember_iff {kinds : Kinds} {es : List (String × String)} (hr : Records kinds es)
    (hp : es.Pairwise Compat) (n : String) :
    checkStateFieldMember kinds n = true ↔ ∃ k, (n, k) ∈ es ∧ k ≠ "field" := by
  have hpk : (kindsOf n es).Pairwise (fun x y => clash x y = false) := by
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ (hp.filter _))
    intro x y hx hy h
    simp only [List.mem_filter, beq_iff_eq] at hx hy
    exact h (hx.2.trans hy.2.symm)
  have hm : (∃ k, (n, k) ∈ es ∧ k ≠ "field") ↔ ∃ k ∈ kindsOf n es, k ≠ "field" := by
    simp only [mem_kindsOf]
  rw [hm]
  unfold checkStateFieldMember
  rw [hr n]
  generalize kindsOf n es = L at hpk
  match L, hpk with
  | [], _ => simp
  | [a], _ => simp
  | a :: b :: t, h =>
    have h1 := List.rel_of_pairwise_cons h (a' := b) (by simp)
    simp only [clash, fieldKind, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h1
    simp only [List.cons_ne_nil, ite_false, bne_iff_ne, ne_eq, List.cons.injEq,
      and_false, not_false_eq_true, true_iff]
    exact ⟨a, by simp, h1.1.1.1.1⟩

/-! ## The state fields declared twice -/

/-- A class element is a state field declaration of the body
    (sec-state-field-declarations item 1). -/
def IsState (p : Prog) (m : Es) : Prop := (bodyDecl p m).isSome = true

theorem bodyDecl_entry {p : Prog} {m : Es} {n : String} {s : Span} (h : bodyDecl p m = some (n, s)) :
    entry m = some (n, "assigned") := by
  unfold bodyDecl at h
  split at h
  · split at h
    · obtain ⟨n', h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      simp [entry, h1]
    · cases h
  · cases h

/-- Two class elements, the first one first, are compatible: they are both state fields (which is
    the business of `state_field_duplicate`), or what CheckDuplicateClassMembers records for them is.
    (state.field.duplicate, sec-checkduplicateclassmembers) -/
def Fine (p : Prog) (a b : Es) : Prop :=
  (IsState p a ∧ IsState p b) ∨ ∀ x y, entry a = some x → entry b = some y → Compat x y

theorem clash_field_left {b : String} : clash "assigned" b = true := by simp [clash, fieldKind]
theorem clash_field_right {a : String} : clash a "assigned" = true := by simp [clash, fieldKind]

theorem firstDecls_sub {p : Prog} : ∀ {ms : List Es} {seen : List String} {m : Es},
    m ∈ firstDecls p seen ms → m ∈ ms
  | [], _, _, h => by cases h
  | x :: ms, seen, m, h => by
    unfold firstDecls at h
    split at h
    · split at h
      · exact List.mem_cons_of_mem _ (firstDecls_sub h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (firstDecls_sub h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (firstDecls_sub h)

/-- An element that `firstDecls` leaves out is a state field, and another one with its name is kept
    or was seen before. -/
theorem firstDecls_cover {p : Prog} : ∀ {ms : List Es} {seen : List String} {m : Es}, m ∈ ms →
    m ∈ firstDecls p seen ms ∨ ∃ n s, bodyDecl p m = some (n, s) ∧
      (n ∈ seen ∨ ∃ m' ∈ firstDecls p seen ms, ∃ s', bodyDecl p m' = some (n, s'))
  | [], _, _, h => by cases h
  | x :: ms, seen, m, h => by
    unfold firstDecls
    split
    · rename_i n s hx
      split
      · rename_i hs
        rcases List.mem_cons.mp h with rfl | h
        · exact .inr ⟨n, s, hx, .inl (List.contains_iff_mem.mp hs)⟩
        · exact firstDecls_cover h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl List.mem_cons_self
        · rcases firstDecls_cover (seen := n :: seen) h with h1 | ⟨n', s', h1, h2⟩
          · exact .inl (List.mem_cons_of_mem _ h1)
          · refine .inr ⟨n', s', h1, ?_⟩
            rcases h2 with h2 | ⟨m', h2, h3⟩
            · rcases List.mem_cons.mp h2 with rfl | h2
              · exact .inr ⟨x, List.mem_cons_self, s, hx⟩
              · exact .inl h2
            · exact .inr ⟨m', List.mem_cons_of_mem _ h2, h3⟩
    · rename_i hx
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl List.mem_cons_self
      · rcases firstDecls_cover (seen := seen) h with h1 | ⟨n', s', h1, h2⟩
        · exact .inl (List.mem_cons_of_mem _ h1)
        · refine .inr ⟨n', s', h1, ?_⟩
          rcases h2 with h2 | ⟨m', h2, h3⟩
          · exact .inl h2
          · exact .inr ⟨m', List.mem_cons_of_mem _ h2, h3⟩

/-- No element of the list has the key of a name of `seen`, or it is a state field. -/
def Apart (p : Prog) (seen : List String) (ms : List Es) : Prop :=
  ∀ n ∈ seen, ∀ m ∈ ms, ∀ k, entry m = some (n, k) → IsState p m

theorem firstDecls_apart {p : Prog} : ∀ {ms : List Es} {seen : List String} {m : Es} {n : String}
    {s : Span}, m ∈ firstDecls p seen ms → bodyDecl p m = some (n, s) → n ∉ seen
  | [], _, _, _, _, h, _ => by cases h
  | x :: ms, seen, m, n, s, h, hd => by
    unfold firstDecls at h
    split at h
    · rename_i n' s' hx
      split at h
      · exact firstDecls_apart h hd
      · rename_i hs
        rcases List.mem_cons.mp h with rfl | h
        · rw [hx] at hd; cases hd; exact fun h => hs (List.contains_iff_mem.mpr h)
        · exact fun h' => firstDecls_apart h hd (List.mem_cons_of_mem _ h')
    · rename_i hx
      rcases List.mem_cons.mp h with rfl | h
      · rw [hx] at hd; cases hd
      · exact firstDecls_apart h hd

theorem pairwise_firstDecls {p : Prog} : ∀ (ms : List Es) (seen : List String), Apart p seen ms →
    ((firstDecls p seen ms).Pairwise (fun a b => ∀ x y, entry a = some x → entry b = some y →
      Compat x y) ↔ ms.Pairwise (Fine p))
  | [], _, _ => by simp [firstDecls]
  | m :: ms, seen, ha => by
    have hat : Apart p seen ms := fun n hn x hx => ha n hn x (List.mem_cons_of_mem _ hx)
    rw [List.pairwise_cons]
    unfold firstDecls
    split
    · rename_i n s hm
      have hme := bodyDecl_entry hm
      have hms : IsState p m := by simp [IsState, hm]
      split
      · rename_i hs
        rw [pairwise_firstDecls ms seen hat]
        refine ⟨fun h => ⟨fun b hb => ?_, h⟩, fun h => h.2⟩
        by_cases hk : ∃ k, entry b = some (n, k)
        · obtain ⟨k, hk⟩ := hk
          exact .inl ⟨hms, ha n (List.contains_iff_mem.mp hs) b (List.mem_cons_of_mem _ hb) k hk⟩
        · refine .inr fun x y hx hy he => ?_
          rw [hme] at hx; cases hx
          exact absurd ⟨y.2, hy.trans (congrArg some (Prod.ext he.symm rfl))⟩ hk
      · rename_i hs
        rw [List.pairwise_cons]
        constructor
        · rintro ⟨h1, h2⟩
          have hn : Apart p (n :: seen) ms := by
            intro n' hn' b hb k hk
            rcases List.mem_cons.mp hn' with rfl | hn'
            · rcases firstDecls_cover (p := p) (seen := n' :: seen) hb with h3 | ⟨_, _, h3, _⟩
              · have h4 := h1 b h3 _ _ hme hk rfl
                simp [clash, fieldKind] at h4
              · simp [IsState, h3]
            · exact hat n' hn' b hb k hk
          refine ⟨fun b hb => ?_, (pairwise_firstDecls ms (n :: seen) hn).mp h2⟩
          by_cases hk : ∃ k, entry b = some (n, k)
          · obtain ⟨k, hk⟩ := hk
            exact .inl ⟨hms, hn n List.mem_cons_self b hb k hk⟩
          · refine .inr fun x y hx hy he => ?_
            rw [hme] at hx; cases hx
            exact absurd ⟨y.2, hy.trans (congrArg some (Prod.ext he.symm rfl))⟩ hk
        · rintro ⟨h1, h2⟩
          have hn : Apart p (n :: seen) ms := by
            intro n' hn' b hb k hk
            rcases List.mem_cons.mp hn' with rfl | hn'
            · rcases h1 b hb with h3 | h3
              · exact h3.2
              · have h4 := h3 _ _ hme hk rfl
                simp [clash, fieldKind] at h4
            · exact hat n' hn' b hb k hk
          refine ⟨fun b hb x y hx hy he => ?_, (pairwise_firstDecls ms (n :: seen) hn).mpr h2⟩
          rw [hme] at hx; cases hx
          obtain ⟨n', k⟩ := y
          simp only at he; subst he
          have h3 := hn n List.mem_cons_self b (firstDecls_sub hb) k hy
          obtain ⟨⟨n', s'⟩, h4⟩ := Option.isSome_iff_exists.mp h3
          have h5 := bodyDecl_entry h4
          rw [hy] at h5; cases h5
          exact absurd List.mem_cons_self (firstDecls_apart hb h4)
    · rename_i hm
      rw [List.pairwise_cons, pairwise_firstDecls ms seen hat]
      refine and_congr_left fun h2 => ?_
      constructor
      · intro h1 b hb
        rcases firstDecls_cover (p := p) (seen := seen) hb with h3 | ⟨n, s, h3, h4⟩
        · exact .inr (h1 b h3)
        · refine .inr fun x y hx hy he => ?_
          rw [bodyDecl_entry h3] at hy; cases hy
          obtain ⟨x1, x2⟩ := x
          simp only at he; subst he
          exfalso
          rcases h4 with h4 | ⟨b', h4, s', h5⟩
          · have := ha x1 h4 m List.mem_cons_self x2 hx
            simp [IsState, hm] at this
          · have := h1 b' h4 _ _ hx (bodyDecl_entry h5) rfl
            simp [clash_field_right] at this
      · intro h1 b hb
        rcases h1 b (firstDecls_sub hb) with h3 | h3
        · exact absurd h3.1 (by simp [IsState, hm])
        · exact h3

/-! ## duplicate_class_field -/

/-- **`duplicate_class_field` for a class**: exactly when two of its elements are not compatible
    (`Fine`), or a state field of its constructor that the body does not also declare has the name of
    an element other than a class field without an initializer. (sec-checkduplicateclassmembers,
    state.field.duplicate-member, state.field.duplicate-member-plain) -/
theorem duplicated_iff (p : Prog) (ms : List Es) :
    duplicated p ms = true ↔ ¬ ms.Pairwise (Fine p) ∨
      ∃ n s, (n, s) ∈ ctorDecls p ms ∧ (∀ s', (n, s') ∉ bodyDecls p ms) ∧
        ∃ m ∈ ms, ∃ k, entry m = some (n, k) ∧ k ≠ "field" := by
  have hpw := pairwise_firstDecls (p := p) ms [] (fun _ h => by cases h)
  have hpw : ((firstDecls p [] ms).filterMap entry).Pairwise Compat ↔ ms.Pairwise (Fine p) := by
    rw [← hpw, List.pairwise_filterMap]
    exact ⟨fun h => h.imp fun h x y hx hy => h x hx y hy,
      fun h => h.imp fun h x hx y hy => h x y hx hy⟩
  unfold duplicated
  rcases scan_ok_iff (firstDecls p [] ms) with ⟨h1, k', h2, h3⟩ | ⟨h1, h2⟩
  · rw [h2]
    have h4 := hpw.mp h1
    simp only [h4, not_true, false_or, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      checkMember_iff h3 h1]
    constructor
    · rintro ⟨⟨n, s⟩, hd, hb, k, hk, hf⟩
      refine ⟨n, s, hd, fun s' hs => ?_, ?_⟩
      · simp only [List.contains_eq_mem, List.mem_map, decide_eq_false_iff_not] at hb
        exact hb ⟨_, hs, rfl⟩
      · obtain ⟨m, hm, he⟩ := List.mem_filterMap.mp hk
        exact ⟨m, firstDecls_sub hm, k, he, hf⟩
    · rintro ⟨n, s, hd, hb, m, hm, k, he, hf⟩
      refine ⟨(n, s), hd, ?_, ?_⟩
      · simp only [List.contains_eq_mem, List.mem_map, decide_eq_false_iff_not]
        rintro ⟨⟨n', s'⟩, h5, rfl⟩
        exact hb s' h5
      · rcases firstDecls_cover (p := p) (seen := []) hm with h5 | ⟨n', s', h5, _⟩
        · exact ⟨k, List.mem_filterMap.mpr ⟨m, h5, he⟩, hf⟩
        · have h6 := bodyDecl_entry h5
          rw [he] at h6; cases h6
          exact absurd (List.mem_filterMap.mpr ⟨m, hm, h5⟩) (hb s')
  · rw [h2]
    simp only [true_iff]
    exact .inl fun h => h1 (hpw.mpr h)

end SvelteStatic.Pkg04State04
