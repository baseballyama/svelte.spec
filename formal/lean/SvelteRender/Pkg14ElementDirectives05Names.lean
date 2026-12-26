/-
  Annex D.6 (SvelteRender), work package 14-element-directives-05: the action reference
  (sec-use-directive-static-semantics).

  * use.name.member: `name_member`, with `refExpr_access` and `refOf_dot`;
  * use.name.optional: `refOf_opt`, `chain_ends`;
  * use.name.computed: `name_computed`, `isAsciiName_spec`;
  * `refOf_actionRef`: the reference is the one of `Pkg14ElementDirectives01.actionRef`, so the
    theorems about its scope (use.name.scope) hold for it.
-/
import SvelteRender.Pkg14ElementDirectives05

namespace SvelteRender.Pkg14ElementDirectives05

open SvelteCore
open SvelteStatic (firstSegment segmentChars)
open SvelteRender.Pkg14ElementDirectives01 (splitName followParts splitName_first actionRef follow)

/-! ## The parts of a name -/

/-- Induction over the cases of `splitName`. -/
theorem split_ind {P : List Char → Prop} (nil : P []) (dot : ∀ cs, P cs → P ('.' :: cs))
    (opt : ∀ cs, P cs → P ('?' :: '.' :: cs))
    (other : ∀ c cs, (c = '.' → False) → (∀ t, c = '?' → cs = '.' :: t → False) → P cs → P (c :: cs)) :
    ∀ cs, P cs
  | [] => nil
  | c :: cs => by
    by_cases h1 : c = '.'
    · subst h1; exact dot cs (split_ind nil dot opt other cs)
    · by_cases h2 : ∃ t, c = '?' ∧ cs = '.' :: t
      · obtain ⟨t, rfl, rfl⟩ := h2; exact opt t (split_ind nil dot opt other t)
      · exact other c cs h1 (fun t ha hb => h2 ⟨t, ha, hb⟩) (split_ind nil dot opt other cs)

/-- Splitting at a `.` that does not follow a `?` (sec-use-directive-static-semantics). -/
theorem split_dot : ∀ cs ks : List Char, cs.getLast? ≠ some '?' →
    splitName (cs ++ '.' :: ks) =
      ((splitName cs).1, (splitName cs).2 ++ (false, (splitName ks).1) :: (splitName ks).2) := by
  intro cs
  induction cs using split_ind with
  | nil => intro ks _; simp [splitName]
  | dot cs ih =>
    intro ks h
    have h' : cs.getLast? ≠ some '?' := by
      intro hc; apply h; cases cs with
      | nil => cases hc
      | cons a l => rw [List.getLast?_cons_cons]; exact hc
    simp [splitName, ih ks h']
  | opt cs ih =>
    intro ks h
    have h' : cs.getLast? ≠ some '?' := by
      intro hc; apply h; cases cs with
      | nil => cases hc
      | cons a l => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]; exact hc
    simp [splitName, ih ks h']
  | other c cs h1 h2 ih =>
    intro ks h
    have h' : cs.getLast? ≠ some '?' := by
      intro hc; apply h; cases cs with
      | nil => cases hc
      | cons a l => rw [List.getLast?_cons_cons]; exact hc
    have hc : ∀ t, c = '?' → cs ++ '.' :: ks = '.' :: t → False := by
      intro t hq ht
      cases cs with
      | nil => subst hq; exact h rfl
      | cons a l =>
        injection ht with ha _
        exact h2 l hq (by rw [ha])
    rw [List.cons_append, splitName, ih ks h', splitName]
    · exact h1
    · exact h2
    · exact h1
    · exact hc

/-- Splitting at a `?.` (sec-use-directive-static-semantics). -/
theorem split_opt : ∀ cs ks : List Char,
    splitName (cs ++ '?' :: '.' :: ks) =
      ((splitName cs).1, (splitName cs).2 ++ (true, (splitName ks).1) :: (splitName ks).2) := by
  intro cs
  induction cs using split_ind with
  | nil => intro ks; simp [splitName]
  | dot cs ih => intro ks; simp [splitName, ih ks]
  | opt cs ih => intro ks; simp [splitName, ih ks]
  | other c cs h1 h2 ih =>
    intro ks
    have hc : ∀ t, c = '?' → cs ++ '?' :: '.' :: ks = '.' :: t → False := by
      intro t hq ht
      cases cs with
      | nil => injection ht with ha _; exact absurd ha (by decide)
      | cons a l =>
        injection ht with ha _
        exact h2 l hq (by rw [ha])
    rw [List.cons_append, splitName, ih ks, splitName]
    · exact h1
    · exact h2
    · exact h1
    · exact hc

/-- A text without a `.` is one part. -/
theorem split_plain : ∀ cs : List Char, '.' ∉ cs → splitName cs = (cs, []) := by
  intro cs
  induction cs using split_ind with
  | nil => intro _; rfl
  | dot cs ih => intro h; exact absurd (by simp) h
  | opt cs ih => intro h; exact absurd (by simp) h
  | other c cs h1 h2 ih =>
    intro h
    rw [splitName, ih (fun hc => h (by simp [hc]))]
    · exact h1
    · exact h2

/-- No part of the name after the first is empty, so all of them are in the action reference
    (sec-use-directive-static-semantics: "stopping at the first empty part"). -/
def Complete (name : String) : Prop := ∀ p ∈ (splitName name.toList).2, p.2 ≠ []

/-- A part of a name: not empty and without a `.` (sec-use-directive-static-semantics). -/
def IsPart (k : String) : Prop := k ≠ "" ∧ '.' ∉ k.toList

theorem complete_plain {x : String} (h : '.' ∉ x.toList) : Complete x := by
  intro p hp; rw [split_plain _ h] at hp; cases hp

theorem part_ne {k : String} (hk : IsPart k) : k.toList ≠ [] := by
  intro h; exact hk.1 (by rw [← String.ofList_toList (s := k), h])

/-- The hypotheses of an access after `name`, for `.` (`opt` false) and `?.`. -/
def EndsOK (name : String) (opt : Bool) : Prop := opt = true ∨ name.toList.getLast? ≠ some '?'

/-- The separator (sec-use-directive-static-semantics). -/
def sep (opt : Bool) : String := if opt then "?." else "."

theorem split_access {name k : String} {opt : Bool} (hn : EndsOK name opt) (hk : IsPart k) :
    splitName (name ++ sep opt ++ k).toList =
      ((splitName name.toList).1, (splitName name.toList).2 ++ [(opt, k.toList)]) := by
  cases opt with
  | true =>
    rw [String.toList_append, String.toList_append,
      show (sep true).toList = ['?', '.'] from rfl, List.append_assoc]
    show splitName (name.toList ++ '?' :: '.' :: k.toList) = _
    rw [split_opt, split_plain _ hk.2]
  | false =>
    rw [String.toList_append, String.toList_append,
      show (sep false).toList = ['.'] from rfl, List.append_assoc]
    show splitName (name.toList ++ '.' :: k.toList) = _
    rw [split_dot _ _ (hn.resolve_left (by simp)), split_plain _ hk.2]

theorem complete_access {name k : String} {opt : Bool} (hn : EndsOK name opt) (hk : IsPart k)
    (hc : Complete name) : Complete (name ++ sep opt ++ k) := by
  intro p hp
  rw [split_access hn hk] at hp
  rcases List.mem_append.mp hp with h | h
  · exact hc p h
  · rw [List.mem_singleton.mp h]; exact part_ne hk

theorem takeWhile_all {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.takeWhile_cons_of_pos (h a (by simp)), takeWhile_all (fun x hx => h x (by simp [hx]))]

theorem complete_parts {name : String} (hc : Complete name) :
    followParts name = (splitName name.toList).2.map (fun p => (p.1, String.ofList p.2)) := by
  unfold followParts
  rw [takeWhile_all]
  intro p hp
  have := hc p hp
  cases h : p.2 with
  | nil => exact absurd h this
  | cons => rfl

theorem firstSegment_split (name : String) :
    firstSegment name = String.ofList (splitName name.toList).1 := by
  rw [splitName_first]; rfl

/-- **The action reference part by part** (sec-use-directive-static-semantics, use.name.member,
    use.name.optional, use.name.computed): the name followed by a separator and a part is a property
    access on the reference of the name. -/
theorem refExpr_access {name k : String} {opt : Bool} (hn : EndsOK name opt) (hk : IsPart k)
    (hc : Complete name) : refExpr (name ++ sep opt ++ k) = access (refExpr name) (opt, k) := by
  unfold refExpr
  rw [complete_parts (complete_access hn hk hc), complete_parts hc, firstSegment_split,
    firstSegment_split name, split_access hn hk, List.map_append, List.foldl_append]
  simp

/-- A name without a `.` is an identifier reference (sec-use-directive-static-semantics). -/
theorem refExpr_plain {x : String} (h : '.' ∉ x.toList) : refExpr x = .id x := by
  unfold refExpr
  rw [complete_parts (complete_plain h), firstSegment_split, split_plain _ h]
  simp

/-- The first empty part ends the reference (sec-use-directive-static-semantics): `use:a.` and
    `use:a..b` are `use:a`. -/
theorem refExpr_empty {name : String} (hn : EndsOK name false) (hc : Complete name) (rest : String)
    (hr : rest = "" ∨ ∃ r, rest = "." ++ r) : refExpr (name ++ "." ++ rest) = refExpr name := by
  have hs : ∃ tl, splitName (name ++ "." ++ rest).toList =
      ((splitName name.toList).1, (splitName name.toList).2 ++ (false, []) :: tl) := by
    rw [String.toList_append, String.toList_append, show ".".toList = ['.'] from rfl, List.append_assoc]
    show ∃ tl, splitName (name.toList ++ '.' :: rest.toList) = _
    rw [split_dot _ _ (hn.resolve_left (by simp))]
    rcases hr with rfl | ⟨r, rfl⟩
    · exact ⟨[], rfl⟩
    · refine ⟨(splitName ("." ++ r).toList).2, ?_⟩
      rw [String.toList_append, show ".".toList = ['.'] from rfl]
      simp [splitName]
  obtain ⟨tl, hs⟩ := hs
  have hf : followParts (name ++ "." ++ rest) = followParts name := by
    rw [complete_parts hc]
    unfold followParts
    rw [hs]
    have : ∀ l : List (Bool × List Char), (∀ p ∈ l, p.2 ≠ []) →
        (l ++ (false, []) :: tl).takeWhile (fun p => !p.2.isEmpty) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons q l ih =>
        rw [List.cons_append, List.takeWhile_cons_of_pos, ih (fun p hp => hl p (by simp [hp]))]
        have := hl q (by simp)
        cases h : q.2 with
        | nil => exact absurd h this
        | cons => rfl
    rw [this _ hc]
  unfold refExpr
  rw [hf, firstSegment_split, firstSegment_split name, hs]

/-! ## Evaluation -/

section
variable {V H : Type} (O : JsOracle V H) {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExceptOf V m]
  (h : JsHost m V H)

/-- An identifier reference (sec-use-directive-static-semantics). -/
def readName (x : String) : m V :=
  match h.resolve x with
  | some l => h.read l
  | none => h.readGlobal x

omit [LawfulMonad m] in
/-- `a.b`, `a?.b`, `a["b"]` and `a?.["b"]`: the property with the key of the part, unless the access is
    optional and the object is undefined or null. -/
theorem evalRef_access (e : RefE) (opt : Bool) (k : String) :
    evalRef O h (access e (opt, k)) = (do
      match ← evalRef O h e with
      | none => pure none
      | some (_, v) =>
        if opt && isNullish O v then pure none
        else do
          let w ← O.get h v k
          pure (some (v, w))) := by
  unfold access
  split <;> rfl

/-- The accesses `.k` of a List of keys, starting from the value `v` with the this value `t`: Get
    after Get, with the object of the last one as the this value (ECMA-262 13.3.2, 13.3.6). -/
def getPath : V → V → List String → m (V × V)
  | t, v, [] => pure (t, v)
  | _, v, k :: ks => do
    let w ← O.get h v k
    getPath v w ks

/-- The name `x.k1.k2...` (sec-use-directive-static-semantics). -/
def dotted (x : String) (ks : List String) : String := ks.foldl (fun n k => n ++ "." ++ k) x

/-- A part in which no `?` is before a `.` when it is followed by one. -/
def PlainPart (k : String) : Prop := IsPart k ∧ k.toList.getLast? ≠ some '?'

theorem getLast_append {a b : List Char} (h : b ≠ []) : (a ++ b).getLast? = b.getLast? := by
  rw [List.getLast?_append]
  cases hb : b.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hb) h
  | some c => rfl

theorem evalRef_dotted : ∀ (ks : List String) (n : String), (∀ k ∈ ks, PlainPart k) → Complete n →
    n.toList.getLast? ≠ some '?' → ∀ (src : m (V × V)),
    evalRef O h (refExpr n) = (do let p ← src; pure (some p)) →
    evalRef O h (refExpr (dotted n ks)) = (do let p ← src; let q ← getPath O h p.1 p.2 ks; pure (some q))
  | [], n, _, _, _, src, hs => by simp [dotted, getPath, hs]
  | k :: ks, n, hk, hc, hq, src, hs => by
    have hk1 := hk k (by simp)
    have hn : EndsOK n false := .inr hq
    have hc' : Complete (n ++ "." ++ k) := complete_access (opt := false) hn hk1.1 hc
    have hq' : (n ++ "." ++ k).toList.getLast? ≠ some '?' := by
      rw [String.toList_append, getLast_append (part_ne hk1.1)]; exact hk1.2
    have he : evalRef O h (refExpr (n ++ "." ++ k)) =
        (do let p ← (do let p ← src; let w ← O.get h p.2 k; pure (p.2, w)); pure (some p)) := by
      rw [show n ++ "." ++ k = n ++ sep false ++ k from rfl, refExpr_access hn hk1.1 hc,
        evalRef_access, hs]
      simp
    have := evalRef_dotted ks (n ++ "." ++ k) (fun k' hk' => hk k' (by simp [hk'])) hc' hq' _ he
    rw [show dotted n (k :: ks) = dotted (n ++ "." ++ k) ks from rfl, this]
    simp [getPath]

/-- **use.name.member**: for every name `x.k1.k2...kn`, the action reference is the property `kn` of
    the property ... `k1` of the value of `x`, each read once, from left to right; and the this value
    of the call is the object of the last access: `use:a.b.c` calls the function `a.b.c` as a method
    of `a.b`. -/
theorem name_member {x : String} {ks : List String} (hx : '.' ∉ x.toList)
    (hx' : x.toList.getLast? ≠ some '?') (hk : ∀ k ∈ ks, PlainPart k) :
    refOf O h (dotted x ks) = (do let v ← readName h x; getPath O h O.undefined v ks) := by
  unfold refOf
  rw [evalRef_dotted O h ks x hk (complete_plain hx) hx' (do let v ← readName h x; pure (O.undefined, v))
    (by rw [refExpr_plain hx]; simp only [evalRef, readName]; cases h.resolve x <;> simp)]
  simp

/-- The last access, for every name: a further part `.k` (a name may contain `?.` before it). -/
theorem refOf_dot {name k : String} (hn : EndsOK name false) (hk : IsPart k) (hc : Complete name) :
    refOf O h (name ++ "." ++ k) = (do
      match ← evalRef O h (refExpr name) with
      | none => pure (O.undefined, O.undefined)
      | some (_, v) => do
        let w ← O.get h v k
        pure (v, w)) := by
  unfold refOf
  rw [show name ++ "." ++ k = name ++ sep false ++ k from rfl, refExpr_access hn hk hc, evalRef_access]
  simp only [bind_assoc]
  congr 1; funext r
  cases r with
  | none => simp
  | some p => simp

/-- **use.name.optional**, for every name: a further part `?.k` is the property `k` when the object is
    neither undefined nor null, and otherwise the reference is undefined and the property is not
    read. -/
theorem refOf_opt {name k : String} (hk : IsPart k) (hc : Complete name) :
    refOf O h (name ++ "?." ++ k) = (do
      match ← evalRef O h (refExpr name) with
      | none => pure (O.undefined, O.undefined)
      | some (_, v) =>
        if isNullish O v then pure (O.undefined, O.undefined)
        else do
          let w ← O.get h v k
          pure (v, w)) := by
  unfold refOf
  rw [show name ++ "?." ++ k = name ++ sep true ++ k from rfl, refExpr_access (.inl rfl) hk hc,
    evalRef_access]
  simp only [bind_assoc]
  congr 1; funext r
  cases r with
  | none => simp
  | some p => simp only [Bool.true_and]; split <;> simp

/-- An access after an optional access that ended the chain is not evaluated, whatever its
    separator: with `a` undefined, `use:a?.b.c` reads nothing from `a` (ECMA-262 13.3.9). -/
theorem chain_ends {e : RefE} (he : evalRef O h e = pure none) (opt : Bool) (k : String) :
    evalRef O h (access e (opt, k)) = pure none := by
  rw [evalRef_access, he]; simp

omit [LawfulMonad m] in
/-- **use.name.computed**: a part is accessed with exactly that String as the key; it is a computed
    access (`a["b-c"]`) exactly when it is not an IdentifierName of ASCII letters, digits, `_` and
    `$`, and the value is the same Get in both cases. -/
theorem name_computed {name k : String} {opt : Bool} (hn : EndsOK name opt) (hk : IsPart k)
    (hc : Complete name) :
    (isAsciiName k = false → refExpr (name ++ sep opt ++ k) = .idx (refExpr name) k opt) ∧
    (isAsciiName k = true → refExpr (name ++ sep opt ++ k) = .dot (refExpr name) k opt) ∧
    evalRef O h (.idx (refExpr name) k opt) = evalRef O h (.dot (refExpr name) k opt) := by
  refine ⟨fun hi => ?_, fun hi => ?_, rfl⟩ <;>
    · rw [refExpr_access hn hk hc]; simp [access, hi]

end

/-- What `isAsciiName` decides (sec-use-directive-static-semantics): the text is not empty, all its
    characters are ASCII letters, ASCII digits, `_` or `$`, and the first is not a digit. -/
theorem isAsciiName_spec (k : String) : isAsciiName k = true ↔
    ∃ c cs, k.toList = c :: cs ∧ isAsciiStart c = true ∧
      ∀ d ∈ cs, isAsciiStart d = true ∨ ('0' ≤ d ∧ d ≤ '9') := by
  unfold isAsciiName
  cases h : k.toList with
  | nil => simp
  | cons c cs =>
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.cons.injEq]
    constructor
    · exact fun h => ⟨c, cs, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩; exact h

/-! ## The link to use.name.scope -/

section
variable {V H : Type} (O : JsOracle V H)

theorem fold_same (h : JsHost (OM V H) V H) {r : Except (Err V) (Option (V × V) × H)} {s : H}
    (hr : ∀ (e : RefE) (q : Bool × String), evalRef O h e s = r → evalRef O h (access e q) s = r) :
    ∀ (ps : List (Bool × String)) (e : RefE), evalRef O h e s = r →
      evalRef O h (ps.foldl access e) s = r
  | [], _, h => h
  | q :: ps, _, he => fold_same h hr ps _ (hr _ q he)

theorem follow_evalRef (h : JsHost (OM V H) V H) : ∀ (ps : List (Bool × String)) (e : RefE) (t v : V)
    (s s' : H), evalRef O h e s = .ok (some (t, v), s') →
    (do let r ← evalRef O h (ps.foldl access e); pure (r.getD (O.undefined, O.undefined)) : OM V H (V × V)) s =
      follow O h t v ps s'
  | [], e, t, v, s, s', he => by
    show (evalRef O h e s >>= _) = _
    rw [he]; rfl
  | (opt, k) :: ps, e, t, v, s, s', he => by
    have ha : evalRef O h (access e (opt, k)) s =
        (if opt && isNullish O v then pure none else do
          let w ← O.get h v k
          pure (some (v, w)) : OM V H (Option (V × V))) s' := by
      rw [evalRef_access]; show (evalRef O h e s >>= _) = _; rw [he]; rfl
    rw [List.foldl_cons, follow]
    by_cases hc : (opt && isNullish O v) = true
    · rw [ite_eq_left hc] at ha ⊢
      show (evalRef O h (ps.foldl access (access e (opt, k))) s >>= _) = _
      rw [fold_same O h (r := .ok (none, s')) (fun e q hq => by
        obtain ⟨opt, k⟩ := q
        rw [evalRef_access]; show (evalRef O h e s >>= _) = _; rw [hq]; rfl) ps _ ha]
      rfl
    · rw [ite_eq_right hc] at ha ⊢
      cases hg : (O.get h v k : OM V H V) s' with
      | error x =>
        have ha' : evalRef O h (access e (opt, k)) s = .error x := by
          rw [ha]; show ((O.get h v k : OM V H V) s' >>= _) = _; rw [hg]; rfl
        show (evalRef O h (ps.foldl access (access e (opt, k))) s >>= _) =
          ((O.get h v k : OM V H V) s' >>= _)
        rw [fold_same O h (r := .error x) (fun e q hq => by
          obtain ⟨opt, k⟩ := q
          rw [evalRef_access]; show (evalRef O h e s >>= _) = _; rw [hq]; rfl) ps _ ha', hg]
        rfl
      | ok r =>
        have ha' : evalRef O h (access e (opt, k)) s = .ok (some (v, r.1), r.2) := by
          rw [ha]; show ((O.get h v k : OM V H V) s' >>= _) = _; rw [hg]; rfl
        rw [follow_evalRef h ps _ _ _ _ _ ha']
        show _ = ((O.get h v k : OM V H V) s' >>= _)
        rw [hg]; rfl

/-- **The same reference as in use.name.scope**: the reference that ApplyAction calls here is the one
    of `Pkg14ElementDirectives01.actionRef`, whose first part is resolved in the scope of the host
    element (`action_innermost`), for every name. -/
theorem refOf_actionRef (h : JsHost (OM V H) V H) (name : String) :
    refOf O h name = actionRef O h name := by
  have key : ∀ (src : OM V H V), evalRef O h (.id (firstSegment name)) =
      (src >>= fun v => pure (some (O.undefined, v))) →
      refOf O h name = (src >>= fun v => follow O h O.undefined v (followParts name)) := by
    intro src hs
    funext s
    cases hr : src s with
    | error x =>
      have ha : evalRef O h (.id (firstSegment name)) s = .error x := by
        rw [hs]; show (src s >>= _) = _; rw [hr]; rfl
      show (evalRef O h ((followParts name).foldl access (.id (firstSegment name))) s >>= _) = (src s >>= _)
      rw [fold_same O h (r := .error x) (fun e q hq => by
        obtain ⟨opt, k⟩ := q
        rw [evalRef_access]; show (evalRef O h e s >>= _) = _; rw [hq]; rfl) _ _ ha, hr]
      rfl
    | ok r =>
      have ha : evalRef O h (.id (firstSegment name)) s = .ok (some (O.undefined, r.1), r.2) := by
        rw [hs]; show (src s >>= _) = _; rw [hr]; rfl
      show _ = (src s >>= _)
      rw [hr]
      exact follow_evalRef O h _ _ _ _ _ _ ha
  unfold actionRef
  cases hq : h.resolve (firstSegment name) with
  | some l => exact key (h.read l) (by simp only [evalRef, hq])
  | none => exact key (h.readGlobal (firstSegment name)) (by simp only [evalRef, hq])

end

end SvelteRender.Pkg14ElementDirectives05
