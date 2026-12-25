/-
  Annex D.8 (SvelteStyle), work package 17-styling-04: the possible values of attribute expressions
  (Gather and PossibleAttributeValues, sec-possibleattributevalues): `class` values that are arrays or
  objects (css.analysis.class-object-array) and falsy left operands of `&&`
  (css.analysis.attribute-values-falsy), and what class and attribute selectors might match with them.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling04

namespace SvelteStyle.Pkg17Styling04

open SvelteStyle

/-! ## Arrays and objects in a `class` attribute -/

/-- `s` is a possible class string of the expression as an element of an array in a `class` attribute
    (css.analysis.class-object-array, sec-possibleattributevalues): the value of a literal; of a
    conditional expression, `||` and `??`, that of either operand; of `a && b`, only that of `b` (a falsy
    left operand does not contribute); of an array, that of an element; of an object, a key. -/
inductive InArray : GExprJ → String → Prop where
  | lit (v : JsPrim) : InArray (.lit v) v.toStr
  | condL {a b : GExprJ} {s : String} : InArray a s → InArray (.cond a b) s
  | condR {a b : GExprJ} {s : String} : InArray b s → InArray (.cond a b) s
  | and_ {a b : GExprJ} {s : String} : InArray b s → InArray (.and_ a b) s
  | orL {a b : GExprJ} {s : String} : InArray a s → InArray (.or_ a b) s
  | orR {a b : GExprJ} {s : String} : InArray b s → InArray (.or_ a b) s
  | coL {a b : GExprJ} {s : String} : InArray a s → InArray (.coalesce a b) s
  | coR {a b : GExprJ} {s : String} : InArray b s → InArray (.coalesce a b) s
  | arr {xs : List GExprJ} {x : GExprJ} {s : String} : x ∈ xs → InArray x s → InArray (.arr xs) s
  | obj {ks : List String} {k : String} : k ∈ ks → InArray (.obj (some ks)) k

theorem unionJ_some {a b : Option (List JsPrim)} {vs : List JsPrim} (h : unionJ a b = some vs) :
    ∃ la lb, a = some la ∧ b = some lb ∧ ∀ p, p ∈ vs ↔ p ∈ la ∨ p ∈ lb := by
  obtain ⟨la, lb, h1, h2, rfl⟩ := unionJ_mem h
  exact ⟨la, lb, h1, h2, fun p => List.mem_append⟩

theorem foldl_unionJ {α : Type} (f : α → Option (List JsPrim)) : ∀ (xs : List α) (acc : Option (List JsPrim))
    (vs : List JsPrim), xs.foldl (fun acc x => unionJ acc (f x)) acc = some vs →
    ∃ l, acc = some l ∧ (∀ x ∈ xs, ∃ lx, f x = some lx) ∧
      ∀ p, p ∈ vs ↔ p ∈ l ∨ ∃ x ∈ xs, ∃ lx, f x = some lx ∧ p ∈ lx := by
  intro xs
  induction xs with
  | nil => intro acc vs h; exact ⟨vs, h, by simp, by simp⟩
  | cons x xs ih =>
    intro acc vs h
    obtain ⟨l, h1, h2, h3⟩ := ih _ vs h
    obtain ⟨la, lx, rfl, hx, hl⟩ := unionJ_some h1
    refine ⟨la, rfl, ?_, fun p => ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨lx, hx⟩
      · exact h2 y hy
    · rw [h3, hl]
      constructor
      · rintro ((h | h) | ⟨y, hy, ly, h, hp⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, by simp, lx, hx, h⟩
        · exact Or.inr ⟨y, by simp [hy], ly, h, hp⟩
      · rintro (h | ⟨y, hy, ly, h4, hp⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hy with rfl | hy'
          · rw [hx] at h4; cases h4; exact Or.inl (Or.inr hp)
          · exact Or.inr ⟨y, hy', ly, h4, hp⟩

theorem gather_arr (n : Bool) (xs : List GExprJ) (vs : List JsPrim) (h : gatherJ true n (.arr xs) = some vs) :
    (∀ x ∈ xs, ∃ l, gatherJ true true x = some l) ∧
      ∀ p, p ∈ vs ↔ ∃ x ∈ xs, ∃ l, gatherJ true true x = some l ∧ p ∈ l := by
  rw [gatherJ] at h
  simp only [↓reduceIte] at h
  obtain ⟨l, h1, h2, h3⟩ := foldl_unionJ (fun x : { x // x ∈ xs } => gatherJ true true x.1) _ _ _ h
  cases h1
  refine ⟨fun x hx => h2 ⟨x, hx⟩ (List.mem_attach ..), fun p => ?_⟩
  rw [h3]
  constructor
  · rintro (h | ⟨x, _, l, h, hp⟩)
    · simp at h
    · exact ⟨x.1, x.2, l, h, hp⟩
  · rintro ⟨x, hx, l, h, hp⟩
    exact Or.inr ⟨⟨x, hx⟩, List.mem_attach .., l, h, hp⟩

/-- **The possible values inside an array of a `class` attribute** (css.analysis.class-object-array): when
    Gather knows the values of an element of the array, they are exactly the strings of `InArray`; in
    particular the left operand of `&&` contributes nothing. For every expression. -/
theorem gather_inArray : ∀ (g : GExprJ) (vs : List JsPrim), gatherJ true true g = some vs →
    ∀ s, (∃ p ∈ vs, p.toStr = s) ↔ InArray g s
  | .lit v, vs, h, s => by
    simp only [gatherJ, Option.some.injEq] at h
    subst h
    simp only [List.mem_singleton, exists_eq_left]
    exact ⟨fun h => h ▸ .lit v, fun h => by cases h; rfl⟩
  | .cond a b, vs, h, s => by
    simp only [gatherJ] at h
    obtain ⟨la, lb, ha, hb, hm⟩ := unionJ_some h
    simp only [hm, or_and_right, exists_or, gather_inArray a la ha s, gather_inArray b lb hb s]
    exact ⟨fun h => h.elim .condL .condR, fun h => by cases h <;> simp [*]⟩
  | .and_ a b, vs, h, s => by
    simp only [gatherJ, Bool.and_self, ↓reduceIte] at h
    obtain ⟨la, lb, ha, hb, hm⟩ := unionJ_some h
    cases ha
    simp only [hm, List.not_mem_nil, false_or, gather_inArray b lb hb s]
    exact ⟨.and_, fun h => by cases h; assumption⟩
  | .or_ a b, vs, h, s => by
    simp only [gatherJ] at h
    obtain ⟨la, lb, ha, hb, hm⟩ := unionJ_some h
    simp only [hm, or_and_right, exists_or, gather_inArray a la ha s, gather_inArray b lb hb s]
    exact ⟨fun h => h.elim .orL .orR, fun h => by cases h <;> simp [*]⟩
  | .coalesce a b, vs, h, s => by
    simp only [gatherJ] at h
    obtain ⟨la, lb, ha, hb, hm⟩ := unionJ_some h
    simp only [hm, or_and_right, exists_or, gather_inArray a la ha s, gather_inArray b lb hb s]
    exact ⟨fun h => h.elim .coL .coR, fun h => by cases h <;> simp [*]⟩
  | .arr xs, vs, h, s => by
    obtain ⟨h1, h2⟩ := gather_arr true xs vs h
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, hx, l, hl, hpl⟩ := (h2 p).mp hp
      exact .arr hx ((gather_inArray x l hl _).mp ⟨p, hpl, rfl⟩)
    · intro h
      cases h with
      | arr hx hs =>
        rename_i x
        obtain ⟨l, hl⟩ := h1 x hx
        obtain ⟨p, hp, hps⟩ := (gather_inArray x l hl s).mpr hs
        exact ⟨p, (h2 p).mpr ⟨x, hx, l, hl, hp⟩, hps⟩
  | .obj none, vs, h, s => by simp [gatherJ] at h
  | .obj (some ks), vs, h, s => by
    simp only [gatherJ, ↓reduceIte, Option.map_some, Option.some.injEq] at h
    subst h
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      exact .obj hk
    · intro h
      cases h with
      | obj hk => exact ⟨.str s, List.mem_map.mpr ⟨s, hk, rfl⟩, rfl⟩
  | .other, vs, h, s => by simp [gatherJ] at h
  termination_by g => sizeOf g

/-- **`a && b` in an array of a `class` attribute has the possible values of `b`**
    (css.analysis.class-object-array), known or not, whatever `a` is. -/
theorem gather_and_array (a b : GExprJ) : gatherJ true true (.and_ a b) = gatherJ true true b := by
  simp only [gatherJ, Bool.and_self, ↓reduceIte]
  cases gatherJ true true b <;> rfl

/-- **The possible values of an object in a `class` attribute** (css.analysis.class-object-array) are its
    keys, inside an array or not, and unknown if some property is computed or spread. -/
theorem gather_object (n : Bool) (keys : Option (List String)) :
    gatherStr true n (.obj keys) = keys := by
  cases keys <;> simp [gatherStr, gatherJ, JsPrim.toStr, Function.comp_def]

/-- The strings that an element of an array in a `class` attribute gives to the class list when the
    expression is evaluated, as `clsx` joins them (sec-class-attribute-runtime): truthy strings and
    numbers, the elements of arrays, the keys of objects (whether the property is truthy is not modelled),
    and any string for an expression that is not modelled. -/
inductive Joined : GExprJ → String → Prop where
  | str {s : String} : s ≠ "" → Joined (.lit (.str s)) s
  | num {s : String} : (JsPrim.num s).truthy = true → Joined (.lit (.num s)) s
  | condL {a b : GExprJ} {s : String} : Joined a s → Joined (.cond a b) s
  | condR {a b : GExprJ} {s : String} : Joined b s → Joined (.cond a b) s
  | and_ {a b : GExprJ} {s : String} : (∃ v, EvalJ a v ∧ v.truthy = true) → Joined b s → Joined (.and_ a b) s
  | orL {a b : GExprJ} {s : String} : Joined a s → Joined (.or_ a b) s
  | orR {a b : GExprJ} {s : String} : Joined b s → Joined (.or_ a b) s
  | coL {a b : GExprJ} {s : String} : Joined a s → Joined (.coalesce a b) s
  | coR {a b : GExprJ} {s : String} : Joined b s → Joined (.coalesce a b) s
  | arr {xs : List GExprJ} {x : GExprJ} {s : String} : x ∈ xs → Joined x s → Joined (.arr xs) s
  | key {ks : List String} {k : String} : k ∈ ks → Joined (.obj (some ks)) k
  | unknownObj {s : String} : Joined (.obj none) s
  | other {s : String} : Joined .other s

/-- **No class is missed in an array** (css.analysis.class-object-array): every string that an element
    of the array gives at runtime is one of its possible values, if they are known. So leaving out the
    left operand of `&&` is right: a falsy value gives no class. -/
theorem joined_known {g : GExprJ} {s : String} (h : Joined g s) :
    ∀ vs, gatherJ true true g = some vs → ∃ p ∈ vs, p.toStr = s := by
  induction h with
  | str _ => intro vs h; simp only [gatherJ, Option.some.injEq] at h; subst h; simp [JsPrim.toStr]
  | num _ => intro vs h; simp only [gatherJ, Option.some.injEq] at h; subst h; simp [JsPrim.toStr]
  | condL _ ih | orL _ ih | coL _ ih =>
    intro vs h; simp only [gatherJ] at h
    obtain ⟨la, lb, ha, hb, hm⟩ := unionJ_some h
    obtain ⟨p, hp, hs⟩ := ih la ha; exact ⟨p, (hm p).mpr (Or.inl hp), hs⟩
  | condR _ ih | orR _ ih | coR _ ih =>
    intro vs h; simp only [gatherJ] at h
    obtain ⟨la, lb, ha, hb, hm⟩ := unionJ_some h
    obtain ⟨p, hp, hs⟩ := ih lb hb; exact ⟨p, (hm p).mpr (Or.inr hp), hs⟩
  | and_ _ _ ih => intro vs h; rw [gather_and_array] at h; exact ih vs h
  | arr hx _ ih =>
    intro vs h
    obtain ⟨h1, h2⟩ := gather_arr true _ vs h
    obtain ⟨l, hl⟩ := h1 _ hx
    obtain ⟨p, hp, hs⟩ := ih l hl
    exact ⟨p, (h2 p).mpr ⟨_, hx, l, hl, hp⟩, hs⟩
  | key hk =>
    intro vs h
    simp only [gatherJ, ↓reduceIte, Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨.str _, List.mem_map.mpr ⟨_, hk, rfl⟩, rfl⟩
  | unknownObj => intro vs h; simp [gatherJ] at h
  | other => intro vs h; simp [gatherJ] at h

/-! ## A value that is one expression -/

theorem single_run (lits : List (String × JsPrim)) (c : Bool) (g : GExpr) (rt : String) (l : List String)
    (h : gatherStr c false (g.toJWith lits) = some l) :
    possibleValuesFixWith lits c [.expr g rt] =
      (pavStep [] [] l.eraseDups).map fun st => st.1 ++ st.2 := by
  rw [possibleValues_run lits c _ [l.eraseDups] (by simp [chunkValuesFixWith, gatherFixWith, h])]
  congr 1
  rw [pavRun]
  cases pavStep [] [] l.eraseDups <;> rfl

/-- If Gather does not know the values of the expression, the possible values of the attribute are
    unknown (step 2.a of sec-possibleattributevalues). -/
theorem single_unknown (lits : List (String × JsPrim)) (c : Bool) (g : GExpr) (rt : String)
    (h : gatherStr c false (g.toJWith lits) = none) : Unknown lits c (.chunks [.expr g rt]) := by
  simp [Unknown, possibleValuesFixWith, chunkValuesFixWith, gatherFixWith, h]

/-- Each value that Gather computes for the expression is a possible value of an attribute with that
    single expression, unless there are too many of them (step 2.e of sec-possibleattributevalues). -/
theorem single_mem (lits : List (String × JsPrim)) (c : Bool) (g : GExpr) (rt : String) (l : List String)
    (h : gatherStr c false (g.toJWith lits) = some l) (s : String) (hs : s ∈ l) :
    Unknown lits c (.chunks [.expr g rt]) ∨ Value lits c (.chunks [.expr g rt]) s := by
  simp only [Unknown, Value, single_run lits c g rt l h]
  cases hp : pavStep [] [] l.eraseDups with
  | none => exact Or.inl rfl
  | some st =>
    right
    refine ⟨_, rfl, ?_⟩
    have hs' : s ∈ l.eraseDups := List.mem_eraseDups.mpr hs
    unfold pavStep at hp
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hp
    generalize hq : (if (l.eraseDups.filter (!endsWs ·)).length < l.eraseDups.length
      then l.eraseDups.filter (!endsWs ·) ++ [" "] else l.eraseDups.filter (!endsWs ·)) = q at hp
    have hqs : endsWs s = false → s ∈ q := by
      intro he; subst hq; split <;> simp [hs', he]
    split at hp
    · simp at hp
    · simp only [Option.some.injEq] at hp
      subst hp
      cases he : endsWs s
      · exact List.mem_append_right _ (hqs he)
      · exact List.mem_append_left _ (by simp [hs', he])

theorem length_eraseDups_le (l : List String) : l.eraseDups.length ≤ l.length := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.length_cons]
      simp only [List.length_cons] at hn
      have h1 := List.length_filter_le (fun b => !b == a) l
      have := ih _ (by omega) (l.filter fun b => !b == a) rfl
      omega

/-- With at most 20 values, the possible values of the attribute are known, and their words are those
    of the values that Gather computes (sec-possibleattributevalues). -/
theorem single_words (lits : List (String × JsPrim)) (c : Bool) (g : GExpr) (rt : String) (l : List String)
    (h : gatherStr c false (g.toJWith lits) = some l) (hl : l.length ≤ 20) (x : String) (hx : x ≠ "") :
    ¬ Unknown lits c (.chunks [.expr g rt]) ∧
      ((∃ w, Value lits c (.chunks [.expr g rt]) w ∧ Word x w) ↔ ∃ s ∈ l, Word x s) := by
  have hle := length_eraseDups_le l
  have hk : ∃ st, pavStep [] [] l.eraseDups = some st := by
    unfold pavStep
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    have h1 := List.length_filter_le (!endsWs ·) l.eraseDups
    exact ⟨_, ite_eq_right (by split <;> (try simp only [List.length_append, List.length_singleton]) <;> omega)⟩
  obtain ⟨st, hst⟩ := hk
  have hv : possibleValuesFixWith lits c [.expr g rt] = some (st.1 ++ st.2) := by
    rw [single_run lits c g rt l h, hst]; rfl
  refine ⟨by simp [Unknown, hv], ?_⟩
  simp only [Value, hv, Option.some.injEq, exists_eq_left']
  by_cases hnil : l.eraseDups = []
  · have hl0 : l = [] := by
      cases l with
      | nil => rfl
      | cons a l => rw [List.eraseDups_cons] at hnil; simp at hnil
    subst hl0
    have : st = ([], []) := by
      have : pavStep [] [] ([] : List String).eraseDups = some ([], []) := by decide +kernel
      rw [this] at hst; simpa using hst.symm
    subst this; simp
  · have := possible_words lits c [.expr g rt] [l.eraseDups]
      (by simp [chunkValuesFixWith, gatherFixWith, h]) (by simpa using hnil) _ hv x hx
    rw [this]
    simp [concats, List.mem_eraseDups]

/-! ## Class selectors on arrays and objects -/

/-- The possible class strings of an array or object expression in a `class` attribute
    (css.analysis.class-object-array): those of the elements of the array (`InArray`), or the keys of
    the object. Both cases are `InArray`. -/
def isArrayOrObject : GExprJ → Bool
  | .arr _ | .obj _ => true
  | _ => false

theorem gather_top (g : GExprJ) (h : isArrayOrObject g = true) (n : Bool) : gatherJ true n g = gatherJ true true g := by
  cases g <;> simp [isArrayOrObject] at h <;> simp only [gatherJ]

/-- **Array and object classes might match** (css.analysis.class-object-array): for an element with
    `class={g}`, `g` an array or object expression, a class selector `.x` might match if `x` is a class
    of a string of `InArray`: a key of the object, or a possible value of an element of the array.
    Whatever the other attributes, and however many values there are. -/
theorem class_array_might (lits : List (String × JsPrim)) (as : List Attr) (n rt : String) (g : GExpr)
    (hg : isArrayOrObject (g.toJWith lits) = true) (h : .attr n (.chunks [.expr g rt]) ∈ as)
    (hn : ciEq n "class" = true) (x s : String) (hs : InArray (g.toJWith lits) s) (hx : Word x s) :
    ClassMight lits as x := by
  apply class_dynamic lits as x n _ h hn
  cases hk : gatherStr true false (g.toJWith lits) with
  | none => exact Or.inl (single_unknown lits true g rt hk)
  | some l =>
    simp only [gatherStr, Option.map_eq_some_iff] at hk
    obtain ⟨vs, h1, h2⟩ := hk
    have h1' := h1
    rw [gather_top _ hg] at h1'
    obtain ⟨p, hp, hps⟩ := (gather_inArray _ vs h1' s).mpr hs
    have hsl : s ∈ l := by rw [← h2, ← hps]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    rcases single_mem lits true g rt l (by simp [gatherStr, h1, h2]) s hsl with h | h
    · exact Or.inl h
    · exact Or.inr ⟨s, h, hx⟩

/-- **The possible classes of an array or object** (css.analysis.class-object-array): let the only `class`
    attribute of an element be `class={g}`, `g` an array or object expression with at most 20 known
    possible values, and let the element have no spread attribute and no `class:x` directive. Then `.x`
    might match exactly when `x` is a class of a key of the object, or of a possible value of an
    element of the array; a left operand of `&&` in the array gives none (`InArray`). -/
theorem class_array_iff (lits : List (String × JsPrim)) (as : List Attr) (n rt : String) (g : GExpr)
    (hg : isArrayOrObject (g.toJWith lits) = true) (h : .attr n (.chunks [.expr g rt]) ∈ as)
    (hn : ciEq n "class" = true)
    (ho : ∀ n' v, .attr n' v ∈ as → ciEq n' "class" = true → v = .chunks [.expr g rt])
    (hb : NoBind "class" as) (hs : ∀ rt, .spread rt ∉ as) (x : String) (hd : ∀ on, .classDir x on ∉ as)
    (hx : x ≠ "") (l : List String) (hk : gatherStr true false (g.toJWith lits) = some l) (hl : l.length ≤ 20) :
    ClassMight lits as x ↔ ∃ s, InArray (g.toJWith lits) s ∧ Word x s := by
  constructor
  · intro hm
    rcases (class_iff lits as x hb).mp hm with ⟨rt, h⟩ | ⟨on, h⟩ | ⟨n', v, h', hn', hv⟩
    · exact absurd h (hs rt)
    · exact absurd h (hd on)
    · cases ho n' v h' hn'
      obtain ⟨h1, h2⟩ := single_words lits true g rt l hk hl x hx
      rcases hv with hv | hv
      · exact absurd hv h1
      · obtain ⟨s, hsl, hw⟩ := h2.mp hv
        refine ⟨s, ?_, hw⟩
        simp only [gatherStr, Option.map_eq_some_iff] at hk
        obtain ⟨vs, h3, rfl⟩ := hk
        rw [gather_top _ hg] at h3
        obtain ⟨p, hp, hps⟩ := List.mem_map.mp hsl
        exact (gather_inArray _ vs h3 s).mp ⟨p, hp, hps⟩
  · rintro ⟨s, hs, hw⟩
    exact class_array_might lits as n rt g hg h hn x s hs hw

/-! ## Class selectors on values of several chunks -/

/-- If the possible values of one chunk are unknown, those of the attribute are (step 2.a of
    sec-possibleattributevalues). -/
theorem unknown_chunk (lits : List (String × JsPrim)) (c : Bool) (cs : List Chunk) (k : Chunk) (hk : k ∈ cs)
    (h : chunkValuesFixWith lits c k = none) : Unknown lits c (.chunks cs) := by
  have key : ∀ (cs : List Chunk) (st : Option (List String × List String)), (k ∈ cs ∨ st = none) →
      cs.foldl (fun (acc : Option (List String × List String)) k =>
        match acc, chunkValuesFixWith lits c k with
        | some (possible, prev), some cur => pavStep possible prev cur
        | _, _ => none) st = none := by
    intro cs
    induction cs with
    | nil => rintro st (h | h) <;> simp_all
    | cons x cs ih =>
      intro st hx
      rw [List.foldl_cons]
      apply ih
      rcases hx with hx | rfl
      · rcases List.mem_cons.mp hx with rfl | hx
        · right; rw [h]; cases st <;> rfl
        · exact Or.inl hx
      · exact Or.inr rfl
  exact congrArg (Option.map fun st => st.1 ++ st.2) (key cs (some ([], [])) (Or.inl hk))

/-- **Unknown class values** (css.analysis.class-dynamic): if a chunk of the `class` attribute is an
    expression whose values Gather does not know, such as a variable, every class selector might match the
    element, whatever the other chunks and attributes are. -/
theorem class_unknown (lits : List (String × JsPrim)) (as : List Attr) (n : String) (cs : List Chunk)
    (h : .attr n (.chunks cs) ∈ as) (hn : ciEq n "class" = true) (g : GExpr) (rt : String)
    (hk : .expr g rt ∈ cs) (hg : gatherStr true false (g.toJWith lits) = none) (x : String) :
    ClassMight lits as x :=
  class_dynamic lits as x n _ h hn
    (Or.inl (unknown_chunk lits true cs _ hk (by simp [chunkValuesFixWith, gatherFixWith, hg])))

/-- `class_unknown` for an expression that is no literal, conditional, logical, array or object
    expression, such as a variable (step 7 of Gather, css.analysis.class-dynamic). -/
theorem class_variable (lits : List (String × JsPrim)) (as : List Attr) (n : String) (cs : List Chunk)
    (h : .attr n (.chunks cs) ∈ as) (hn : ciEq n "class" = true) (rt : String) (hk : .expr .other rt ∈ cs)
    (x : String) : ClassMight lits as x :=
  class_unknown lits as n cs h hn .other rt hk (by simp [GExpr.toJWith, gatherStr, gatherJ]) x

/-- **No class of a mixed value is missed** (css.analysis.class-dynamic): let `class="..."` consist of
    text and expression chunks, `vals` be the possible values of the chunks, and `s` a string made of one
    of them for each chunk, as at runtime. Then `.x` might match for every class `x` of `s`, whatever the
    other attributes of the element. -/
theorem class_concat_might (lits : List (String × JsPrim)) (as : List Attr) (n : String) (cs : List Chunk)
    (h : .attr n (.chunks cs) ∈ as) (hn : ciEq n "class" = true) (vals : List (List String))
    (hv : cs.map (chunkValuesFixWith lits true) = vals.map some) (hne : ∀ c ∈ vals, c ≠ [])
    (s : String) (hs : s ∈ concats vals) (x : String) (hx : x ≠ "")
    (hw : Word x s) : ClassMight lits as x := by
  apply class_dynamic lits as x n _ h hn
  cases hp : possibleValuesFixWith lits true cs with
  | none => exact Or.inl hp
  | some vs =>
    obtain ⟨w, h1, h2⟩ := (possible_words lits true cs vals hv hne vs hp x hx).mpr ⟨s, hs, hw⟩
    exact Or.inr ⟨w, ⟨vs, hp, h1⟩, h2⟩

/-- **Only classes of a mixed value might match** (css.analysis.class-dynamic, and css.analysis.class-static
    for one text): if the possible values `vs` of the only `class` attribute are known, and the
    element has no spread attribute and no `class:x` directive, then `.x` might match only if `x` is a
    class of a string made of one possible value of each chunk. -/
theorem class_concat_only (lits : List (String × JsPrim)) (as : List Attr) (cs : List Chunk)
    (ho : ∀ n v, .attr n v ∈ as → ciEq n "class" = true → v = .chunks cs)
    (hb : NoBind "class" as) (hsp : ∀ rt, .spread rt ∉ as) (x : String) (hd : ∀ on, .classDir x on ∉ as)
    (vals : List (List String)) (hv : cs.map (chunkValuesFixWith lits true) = vals.map some)
    (hne : ∀ c ∈ vals, c ≠ []) (vs : List String)
    (hp : possibleValuesFixWith lits true cs = some vs) (hx : x ≠ "") (h : ClassMight lits as x) :
    ∃ s ∈ concats vals, Word x s := by
  rcases (class_iff lits as x hb).mp h with ⟨rt, h⟩ | ⟨on, h⟩ | ⟨n, v, h, hn, hv'⟩
  · exact absurd h (hsp rt)
  · exact absurd h (hd on)
  · cases ho n v h hn
    simp only [Unknown, Value, hp, reduceCtorEq, false_or, Option.some.injEq, exists_eq_left'] at hv'
    exact (possible_words lits true cs vals hv hne vs hp x hx).mp hv'

/-! ## Falsy left operands of `&&` -/

/-- `h` is at a value position of the expression `g`, outside an array: `g` itself, a branch of a
    conditional expression, an operand of `||` or `??`, the right operand of `&&`
    (sec-possibleattributevalues). -/
inductive AtValue : GExprJ → GExprJ → Prop where
  | here (g : GExprJ) : AtValue g g
  | condL {a b h : GExprJ} : AtValue a h → AtValue (.cond a b) h
  | condR {a b h : GExprJ} : AtValue b h → AtValue (.cond a b) h
  | andR {a b h : GExprJ} : AtValue b h → AtValue (.and_ a b) h
  | orL {a b h : GExprJ} : AtValue a h → AtValue (.or_ a b) h
  | orR {a b h : GExprJ} : AtValue b h → AtValue (.or_ a b) h
  | coL {a b h : GExprJ} : AtValue a h → AtValue (.coalesce a b) h
  | coR {a b h : GExprJ} : AtValue b h → AtValue (.coalesce a b) h

theorem at_values (c : Bool) {g h : GExprJ} (hat : AtValue g h) : ∀ vs, gatherJ c false g = some vs →
    ∃ ws, gatherJ c false h = some ws ∧ ∀ p ∈ ws, p ∈ vs := by
  induction hat with
  | here g => intro vs h; exact ⟨vs, h, fun _ h => h⟩
  | condL _ ih | orL _ ih | coL _ ih =>
    intro vs h; simp only [gatherJ] at h
    obtain ⟨la, lb, ha, hb, hm⟩ := unionJ_some h
    obtain ⟨ws, h1, h2⟩ := ih la ha; exact ⟨ws, h1, fun p hp => (hm p).mpr (Or.inl (h2 p hp))⟩
  | condR _ ih | orR _ ih | coR _ ih | andR _ ih =>
    intro vs h; simp only [gatherJ] at h
    obtain ⟨la, lb, ha, hb, hm⟩ := unionJ_some h
    obtain ⟨ws, h1, h2⟩ := ih lb hb; exact ⟨ws, h1, fun p hp => (hm p).mpr (Or.inr (h2 p hp))⟩

/-- **The possible values of `a && b` outside an array of a `class` attribute** (step 3 of Gather,
    css.analysis.attribute-values-falsy): those of `b`, each falsy value of `a` that Gather knows and
    that is neither null nor undefined, and the four falsy strings if it does not know the values of `a`.
    No truthy value of `a` is one. For every pair of expressions, in every attribute. -/
theorem and_values (c : Bool) (a b : GExprJ) (vs : List JsPrim) (h : gatherJ c false (.and_ a b) = some vs)
    (p : JsPrim) : p ∈ vs ↔ (∃ lb, gatherJ c false b = some lb ∧ p ∈ lb) ∨
      (∃ la, gatherJ c false a = some la ∧ p ∈ la ∧ p.truthy = false ∧ p.nullish = false) ∨
      (gatherJ c false a = none ∧ p ∈ [.str "", .bool false, .num "NaN", .num "0"]) := by
  simp only [gatherJ, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨la, lb, ha, hb, hm⟩ := unionJ_some h
  rw [hm]
  simp only [Option.some.injEq] at ha
  subst ha
  cases hga : gatherJ c false a with
  | none => simp [hb, unknownFalsy, or_comm]
  | some l => simp [hb, or_comm]

/-- **Falsy left operands are possible values** (css.analysis.attribute-values-falsy): let `a && b` be at
    a value position of the value `g` of an attribute, outside an array. Each value of `a` that Gather
    knows, is falsy and is neither null nor undefined is a possible value of `g`, converted to a string.
    For every expression, for `class` (`c`) and for the other attributes. -/
theorem falsy_possible (c : Bool) (g a b : GExprJ) (hat : AtValue g (.and_ a b)) (l : List String)
    (h : gatherStr c false g = some l) (la : List JsPrim) (ha : gatherJ c false a = some la) (p : JsPrim)
    (hp : p ∈ la) (hf : p.truthy = false) (hn : p.nullish = false) : p.toStr ∈ l := by
  simp only [gatherStr, Option.map_eq_some_iff] at h
  obtain ⟨vs, h1, rfl⟩ := h
  obtain ⟨ws, h2, h3⟩ := at_values c hat vs h1
  exact List.mem_map.mpr ⟨p, h3 p ((and_values c a b ws h2 p).mpr (Or.inr (Or.inl ⟨la, ha, hp, hf, hn⟩))), rfl⟩

/-- **Attribute selectors on falsy left operands** (css.analysis.attribute-values-falsy): for an element
    with `name={g}` and `a && b` at a value position of `g`, a selector on the attribute whose matcher
    holds for a falsy value of `a` as in `falsy_possible` might match: `[title="0"]` for
    `title={0 && 'x'}` (`Examples`). -/
theorem falsy_might (lits : List (String × JsPrim)) (as : List Attr) (name n rt : String) (g : GExpr)
    (h1 : Once name as ∨ shared name = true) (h : .attr n (.chunks [.expr g rt]) ∈ as) (hn : ciEq n name = true)
    (a b : GExprJ) (hat : AtValue (g.toJWith lits) (.and_ a b)) (la : List JsPrim)
    (ha : gatherJ (ciEq name "class") false a = some la) (p : JsPrim) (hp : p ∈ la) (hf : p.truthy = false)
    (hnn : p.nullish = false) (m : Matcher) (e : String) (ci : Bool)
    (hh : Holds m (folded ci e) (folded ci p.toStr)) : amm lits name (some e) (some m) ci as = true := by
  rw [attribute_iff lits as name e m ci h1]
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨n, _, h, hn, ?_⟩)))
  cases hk : gatherStr (ciEq name "class") false (g.toJWith lits) with
  | none => exact Or.inl (single_unknown lits _ g rt hk)
  | some l =>
    have := falsy_possible _ _ a b hat l hk la ha p hp hf hnn
    rcases single_mem lits _ g rt l hk _ this with h | h
    · exact Or.inl h
    · exact Or.inr ⟨_, h, hh⟩

end SvelteStyle.Pkg17Styling04
