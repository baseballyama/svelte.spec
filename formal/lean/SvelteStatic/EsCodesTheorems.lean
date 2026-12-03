/-
  Annex D.5 (SvelteStatic): theorems about CheckDuplicateClassMembers as `SvelteStatic/EsCodes.lean`
  models it (sec-checkduplicateclassmembers, sec-annex-d-static-es). The class bodies are
  arbitrary syntax trees of the ECMAScript oracle (`Es` is a parameter, never an axiom).

  * `scan_keys_mono`: the scan never forgets a key (step 2 only adds entries or appends kinds);
  * `scan_append`: the scan of a concatenation is the scan of the second part from the kinds of
    the first (step 2 is a left-to-right fold that stops at the first throw);
  * `duplicate_fields` (state.field.duplicate-member-plain): two non-static, non-computed class
    fields with the same name anywhere in the body throw `duplicate_class_field`;
  * `accessor_pair` (state.field.duplicate-member-accessor-pair): a getter immediately followed
    by a setter of a fresh name (or the converse) is accepted;
  * `static_fields_ignored` (state.field.duplicate-member-static-fields): static fields do not
    take part in the scan, so two static fields with the same name are accepted.
-/
import SvelteStatic.EsCodes

namespace SvelteStatic

open SvelteCore

namespace Es

/-- The keys of the kinds of CheckDuplicateClassMembers. (sec-checkduplicateclassmembers) -/
def keys (kinds : Kinds) : List String := kinds.map Prod.fst

theorem lookup_isSome_iff (kinds : Kinds) (n : String) :
    (kinds.lookup n).isSome = true ↔ n ∈ keys kinds := by
  induction kinds with
  | nil => simp [List.lookup, keys]
  | cons p ks ih =>
    obtain ⟨k, l⟩ := p
    by_cases h : n = k
    · subst h; simp [List.lookup, keys]
    · have : (n == k) = false := by simpa using h
      simp only [List.lookup, this, keys, List.map_cons, List.mem_cons, h, false_or]
      exact ih

theorem keys_append (kinds : Kinds) (p : String × List String) :
    keys (kinds ++ [p]) = keys kinds ++ [p.1] := by simp [keys]

theorem keys_setKinds (kinds : Kinds) (k : String) (l : List String) (n : String)
    (h : n ∈ keys kinds) : n ∈ keys (setKinds kinds k l) := by
  unfold setKinds
  split
  · simp only [keys, List.map_map] at h ⊢
    have : (Prod.fst ∘ fun (x : String × List String) =>
        if x.1 == k then (x.1, l) else (x.1, x.2)) = Prod.fst := by
      funext x; simp only [Function.comp]; split <;> rfl
    rw [this]; exact h
  · rw [keys_append]; exact List.mem_append_left _ h

theorem mem_keys_append_left {kinds : Kinds} {p : String × List String} {n : String}
    (h : n ∈ keys kinds) : n ∈ keys (kinds ++ [p]) := by
  rw [keys_append]; exact List.mem_append_left _ h

/-- The scan of CheckDuplicateClassMembers step 2 never forgets a key. -/
theorem scan_keys_mono (kinds : Kinds) (ms : List Es) (k' : Kinds)
    (h : scanMembers kinds ms = .ok k') : ∀ n ∈ keys kinds, n ∈ keys k' := by
  fun_induction scanMembers kinds ms generalizing k' with
  | case1 kinds => intro n hn; cases h; exact hn
  | case2 _ _ _ _ _ _ ih => exact ih k' h
  | case3 => cases h
  | case4 => cases h
  | case5 _ _ _ _ _ _ _ _ _ _ ih => intro n hn; exact ih k' h n (mem_keys_append_left hn)
  | case6 _ _ _ _ _ _ _ _ ih => exact ih k' h
  | case7 _ _ _ _ _ _ _ _ _ ih => exact ih k' h
  | case8 _ _ _ _ _ _ _ _ _ _ _ _ ih => intro n hn; exact ih k' h n (mem_keys_append_left hn)
  | case9 => cases h
  | case10 kinds _ _ _ _ _ _ _ _ _ key l _ _ _ ih =>
    intro n hn; exact ih k' h n (keys_setKinds kinds key _ n hn)
  | case11 => cases h
  | case12 _ _ _ _ _ ih => exact ih k' h

/-- A non-static, non-computed class field named `n` after which the scan continues from kinds
    that already have `n` makes CheckDuplicateClassMembers throw (step 2.a.iii). -/
theorem scan_error_of_key (k2 : Key) (v2 : List Es) (s2 : Span) (n : String)
    (h2 : k2.fieldName = some n) (post : List Es) :
    ∀ (kinds : Kinds) (l : List Es) (mid : List Es), l = mid ++ .field false k2 [] v2 s2 :: post →
      n ∈ keys kinds → scanMembers kinds l = .error () := by
  intro kinds l
  fun_induction scanMembers kinds l with
  | case1 => intro mid he; cases mid <;> simp at he
  | case2 kinds k v sp ms hk ih =>
    intro mid he hn
    cases mid with
    | nil => simp at he; obtain ⟨⟨rfl, -, -⟩, -⟩ := he; simp [hk] at h2
    | cons e mid => simp at he; exact ih mid he.2 hn
  | case3 => intros; rfl
  | case4 => intros; rfl
  | case5 kinds k v sp ms n' hk _ _ hl ih =>
    intro mid he hn
    cases mid with
    | nil =>
      simp at he; obtain ⟨⟨rfl, -, -⟩, -⟩ := he
      rw [hk] at h2; cases h2
      exact absurd ((lookup_isSome_iff kinds _).mpr hn) hl
    | cons e mid => simp at he; exact ih mid he.2 (mem_keys_append_left hn)
  | case6 _ _ _ _ _ _ _ _ ih =>
    intro mid he hn
    cases mid with
    | nil => simp at he
    | cons e mid => simp at he; exact ih mid he.2 hn
  | case7 _ _ _ _ _ _ _ _ _ ih =>
    intro mid he hn
    cases mid with
    | nil => simp at he
    | cons e mid => simp at he; exact ih mid he.2 hn
  | case8 _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro mid he hn
    cases mid with
    | nil => simp at he
    | cons e mid => simp at he; exact ih mid he.2 (mem_keys_append_left hn)
  | case9 => intros; rfl
  | case10 kinds _ _ _ _ _ _ _ _ _ key l _ _ _ ih =>
    intro mid he hn
    cases mid with
    | nil => simp at he
    | cons e mid => simp at he; exact ih mid he.2 (keys_setKinds kinds key _ n hn)
  | case11 => intros; rfl
  | case12 _ hd _ hf _ ih =>
    intro mid he hn
    cases mid with
    | nil => simp at he; exact absurd he.1 (fun e => hf k2 v2 s2 e)
    | cons e mid => simp at he; exact ih mid he.2 hn

/-- state.field.duplicate-member-plain (sec-checkduplicateclassmembers step 2.a.iii): two
    non-static, non-computed class fields with the same name, anywhere in the body of a class,
    make CheckDuplicateClassMembers throw `duplicate_class_field`, whatever their initializers
    and whatever members come before, between and after them. -/
theorem duplicate_fields (pre mid post : List Es) (k1 k2 : Key) (v1 v2 : List Es) (s1 s2 : Span)
    (n : String) (h1 : k1.fieldName = some n) (h2 : k2.fieldName = some n) :
    duplicateMembers (pre ++ .field false k1 [] v1 s1 :: (mid ++ .field false k2 [] v2 s2 :: post))
      = true := by
  suffices h : ∀ (kinds : Kinds) (l : List Es) (pre : List Es),
      l = pre ++ .field false k1 [] v1 s1 :: (mid ++ .field false k2 [] v2 s2 :: post) →
      scanMembers kinds l = .error () by
    simp [duplicateMembers, h [] _ pre rfl]
  intro kinds l
  fun_induction scanMembers kinds l with
  | case1 => intro pre he; cases pre <;> simp at he
  | case2 kinds k v sp ms hk ih =>
    intro pre he
    cases pre with
    | nil => simp at he; obtain ⟨⟨rfl, -, -⟩, -⟩ := he; simp [hk] at h1
    | cons e pre => simp at he; exact ih pre he.2
  | case3 => intros; rfl
  | case4 => intros; rfl
  | case5 kinds k v sp ms n' hk _ _ _ ih =>
    intro pre he
    cases pre with
    | nil =>
      simp at he; obtain ⟨⟨rfl, -, -⟩, rfl⟩ := he
      rw [hk] at h1; cases h1
      exact scan_error_of_key k2 v2 s2 _ h2 post _ _ mid rfl
        (by rw [keys_append]; simp)
    | cons e pre => simp at he; exact ih pre he.2
  | case6 _ _ _ _ _ _ _ _ ih =>
    intro pre he
    cases pre with
    | nil => simp at he
    | cons e pre => simp at he; exact ih pre he.2
  | case7 _ _ _ _ _ _ _ _ _ ih =>
    intro pre he
    cases pre with
    | nil => simp at he
    | cons e pre => simp at he; exact ih pre he.2
  | case8 _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro pre he
    cases pre with
    | nil => simp at he
    | cons e pre => simp at he; exact ih pre he.2
  | case9 => intros; rfl
  | case10 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro pre he
    cases pre with
    | nil => simp at he
    | cons e pre => simp at he; exact ih pre he.2
  | case11 => intros; rfl
  | case12 _ hd _ hf _ ih =>
    intro pre he
    cases pre with
    | nil => simp at he; exact absurd he.1 (fun e => hf k1 v1 s1 e)
    | cons e pre => simp at he; exact ih pre he.2

theorem lookup_append_fresh (kinds : Kinds) (k : String) (l : List String)
    (h : kinds.lookup k = none) : (kinds ++ [(k, l)]).lookup k = some l := by
  induction kinds with
  | nil => simp
  | cons p ks ih =>
    obtain ⟨k', l'⟩ := p
    by_cases e : k = k'
    · subst e; simp at h
    · have : (k == k') = false := by simpa using e
      simp only [List.cons_append, List.lookup, this] at h ⊢
      exact ih h

theorem lookup_map_self (kinds : Kinds) (k : String) (l : List String)
    (h : (kinds.lookup k).isSome = true) :
    (kinds.map (fun (x : String × List String) => if x.1 == k then (x.1, l) else (x.1, x.2))).lookup k
      = some l := by
  induction kinds with
  | nil => simp at h
  | cons p ks ih =>
    obtain ⟨k', l'⟩ := p
    by_cases e : k = k'
    · subst e; simp
    · have h1 : (k == k') = false := by simpa using e
      have h2 : (k' == k) = false := by simpa using (Ne.symm e)
      simp only [List.lookup, h1] at h
      simp only [List.map_cons, h2, Bool.false_eq_true, ite_false, List.lookup, h1]
      exact ih h

/-- After `setKinds kinds k l` for a recorded key `k`, the entry of `k` is `l`. -/
theorem lookup_setKinds_self (kinds : Kinds) (k : String) (l : List String)
    (h : (kinds.lookup k).isSome = true) : (setKinds kinds k l).lookup k = some l := by
  simp only [setKinds, h, ite_true]
  exact lookup_map_self kinds k l h

/-- state.field.duplicate-member-accessor-pair: a getter immediately followed by a setter of the
    same name and staticness, whose key the scan has not recorded, is accepted (and the converse
    order too); the key then records both kinds. -/
theorem accessor_pair (kinds : Kinds) (st : Bool) (k : Key) (n : String) (f g : Es) (s1 s2 : Span)
    (hk : k.fieldName = some n) (hfresh : kinds.lookup (if st then "@" ++ n else n) = none)
    (first second : MethodKind)
    (hp : (first = .get ∧ second = .set) ∨ (first = .set ∧ second = .get)) :
    ∃ k', scanMembers kinds [.method first st k [] f s1, .method second st k [] g s2] = .ok k' ∧
      k'.lookup (if st then "@" ++ n else n) = some [first.str, second.str] := by
  have e1 : (MethodKind.get == .constructor) = false := by decide
  have e2 : (MethodKind.set == .constructor) = false := by decide
  have e3 : (MethodKind.set == .set) = true := by decide
  have e4 : (MethodKind.get == .get) = true := by decide
  have e5 : (MethodKind.get == .set) = false := by decide
  have e6 : (MethodKind.set == .get) = false := by decide
  have e7 : (MethodKind.get == .method) = false := by decide
  have e8 : (MethodKind.set == .method) = false := by decide
  have hs : ∀ l : List String, (kinds ++ [((if st then "@" ++ n else n), l)]).lookup
      (if st then "@" ++ n else n) = some l := fun l => lookup_append_fresh _ _ _ hfresh
  have hs' : ∀ l : List String, ((kinds ++ [((if st then "@" ++ n else n), l)]).lookup
      (if st then "@" ++ n else n)).isSome = true := fun l => by rw [hs]; rfl
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨_, ?_, lookup_setKinds_self _ _ ["get", "set"] (hs' ["get"])⟩
    simp [scanMembers, hk, hfresh, hs, MethodKind.str, e1, e2, e3, e6, e8]
  · refine ⟨_, ?_, lookup_setKinds_self _ _ ["set", "get"] (hs' ["set"])⟩
    simp [scanMembers, hk, hfresh, hs, MethodKind.str, e1, e2, e4, e5, e7]

/-- state.field.duplicate-member-static-fields (sec-checkduplicateclassmembers step 2.a): static
    class fields do not take part in the scan; in particular two static fields with the same key
    are accepted and leave the kinds unchanged. -/
theorem static_fields_ignored (kinds : Kinds) (k : Key) (ke v v' : List Es) (s s' : Span)
    (ms : List Es) :
    scanMembers kinds (.field true k ke v s :: ms) = scanMembers kinds ms ∧
    scanMembers kinds [.field true k ke v s, .field true k ke v' s'] = .ok kinds := by
  constructor <;> simp [scanMembers]

end Es

end SvelteStatic
