/-
  Annex D.7 (SvelteSSR), work package 00-front-23: the attributes of an element (conformance.runtime.client,
  conformance.profile.hydration).

  `AttrX` is what a start tag can have besides handlers and attachments: attributes, a `class` attribute with arrays and
  objects, spread attributes, and `class:` and `style:` directives. `cook` translates them to one expression for each
  attribute of the machine. `attrVal` says what the attribute is without the translation: the objects are merged
  (sec-element-attribute-spread), and ToClassValue, ToClassAttribute, ClassTokenSet, StyleDeclarations and the rule for
  boolean attributes give the value. `cook_ok`: the translation gives this value, for all attributes and all sources.
-/
import SvelteSSR.Pkg00Front11

namespace SvelteSSR.Pkg00Front23

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11

set_option autoImplicit false

/-! ## The attributes of a start tag -/

/-- An item of the array or the object that a `class` attribute gets: a value, a key of an object with its value, or a nested
    array (sec-toclassvalue). -/
inductive CItem where
  | val (e : Exp)
  | key (k : String) (e : Exp)
  | arr (xs : List CItem)
deriving Repr, Inhabited

/-- The object of a spread attribute: an object literal, or one of two objects (`{...c ? a : b}`). -/
inductive Obj where
  | lit (ps : List (String × Exp))
  | cond (c : Exp) (a b : Obj)
deriving Repr, Inhabited

/-- A part of a start tag. -/
inductive AttrX where
  | attr (name : String) (e : Exp)
  | cls (xs : List CItem)
  | spread (o : Obj)
  | classDir (name : String) (e : Exp)
  | styleDir (name : String) (imp : Bool) (e : Exp)
deriving Repr, Inhabited

/-- Whether an attribute is boolean (sec-attribute-value-evaluation). -/
def boolName (n : String) : Bool := isBooleanAttr n

/-! ## The translation -/

mutual
/-- The classes of an item, each with a space before it, as an expression. -/
def CItem.exp : CItem → Exp
  | .val e => .un .part e
  | .key k e => .un .part (.cond e (.lit (.str k)) (.lit .undef))
  | .arr xs => itemsExp xs

/-- `CItem.exp` of a list. -/
def itemsExp : List CItem → Exp
  | [] => .lit (.str "")
  | x :: xs => .cat x.exp (itemsExp xs)
end

/-- The names of the properties of the object. -/
def Obj.names : Obj → List String
  | .lit ps => ps.map (·.1)
  | .cond _ a b => a.names ++ b.names

/-- The value of the property `n`, or `prev` if the object does not have it. -/
def Obj.get (n : String) (prev : Exp) : Obj → Exp
  | .lit ps => ps.foldl (fun r p => if p.1 = n then p.2 else r) prev
  | .cond c a b => .cond c (a.get n prev) (b.get n prev)

/-- The attributes that a part names. -/
def AttrX.names : AttrX → List String
  | .attr n _ => [n]
  | .cls _ => ["class"]
  | .spread o => o.names
  | .classDir .. => ["class"]
  | .styleDir .. => ["style"]

/-- The attribute `n` after a part, if it was `prev` before it. -/
def AttrX.over (n : String) (prev : Exp) : AttrX → Exp
  | .attr m e => if m = n then e else prev
  | .cls xs => if "class" = n then .un .strip (itemsExp xs) else prev
  | .spread o => o.get n prev
  | .classDir .. | .styleDir .. => prev

/-- The attribute `n` without directives: the last part that has it gives the value (attr.spread.order). -/
def baseExp (as : List AttrX) (n : String) : Exp := as.foldl (AttrX.over n) (.lit .undef)

/-- The `class:` directives. -/
def classDirs (as : List AttrX) : List (String × Exp) := as.filterMap fun
  | .classDir n e => some (n, e)
  | _ => none

/-- The `style:` directives. -/
def styleDirs (as : List AttrX) : List (String × Bool × Exp) := as.filterMap fun
  | .styleDir n i e => some (n, i, e)
  | _ => none

/-- The declarations of the directives with or without `important`. -/
def declsExp (imp : Bool) (ds : List (String × Bool × Exp)) : Exp :=
  ds.foldr (fun d r => if d.2.1 = imp then .cat (.un (.decl d.1 imp) d.2.2) r else r) (.lit (.str ""))

/-- The attribute `n` as an expression. `sp`: the element is a `svelte:element` or has a spread attribute, so that a String makes a
    boolean attribute present. -/
def cookAt (sp : Bool) (as : List AttrX) (n : String) : Exp :=
  let e := baseExp as n
  if n = "class" then
    .un .filled ((classDirs as).foldl (fun r d => .un (.word d.1) (.cat (.cond d.2 (.lit (.str "1")) (.lit (.str "0"))) r)) (.un .cls e))
  else if n = "style" then
    if (styleDirs as).isEmpty then .un .sty e
    else .un .filled (.cat (.un (.kept ((styleDirs as).map (·.1))) e) (.cat (declsExp false (styleDirs as)) (declsExp true (styleDirs as))))
  else if boolName n then .un (if sp then .present else .bool) e
  else e

/-- The start tag has a spread attribute. -/
def hasSpread (as : List AttrX) : Bool := as.any fun
  | .spread _ => true
  | _ => false

/-- The attributes of an element for the machine. `dyn`: it is a `svelte:element`. -/
def cook (dyn : Bool) (as : List AttrX) : List (String × Exp) :=
  (as.flatMap AttrX.names).eraseDups.map fun n => (n, cookAt (dyn || hasSpread as) as n)

/-! ## The meaning -/

section
variable (env : Env) (S : Store)

/-- The value of an expression at a place. -/
abbrev at' (e : Exp) : Val := (e.close env).eval S

mutual
/-- Clsx: the classes of an item that is truthy, in order, those of an array without its empty ones (sec-toclassvalue). -/
def CItem.classes : CItem → List String
  | .val e => if (at' env S e).truthy && (at' env S e).clsx != "" then [(at' env S e).clsx] else []
  | .key k e => if (at' env S e).truthy && k != "" then [k] else []
  | .arr xs => itemsClasses xs

/-- `classes` of a list. -/
def itemsClasses : List CItem → List String
  | [] => []
  | x :: xs => x.classes ++ itemsClasses xs
end

/-- The property `n` of the object, if it has one. -/
def Obj.val (n : String) : Obj → Option Val
  | .lit ps => ((ps.filter (·.1 = n)).getLast?).map fun p => at' env S p.2
  | .cond c a b => if (at' env S c).truthy then a.val n else b.val n

/-- The value that a part gives to the attribute `n`, if it gives one. -/
def AttrX.val (n : String) : AttrX → Option Val
  | .attr m e => if m = n then some (at' env S e) else none
  | .cls xs => if "class" = n then some (.str (" ".intercalate (itemsClasses env S xs))) else none
  | .spread o => o.val env S n
  | .classDir .. | .styleDir .. => none

/-- The attribute `n` without directives: the value of the last part that gives one, or undefined (attr.spread.order). -/
def baseVal (as : List AttrX) (n : String) : Val := ((as.filterMap (AttrX.val env S n)).getLast?).getD .undef

/-- ToClassValue as a String (sec-toclassattribute): the classes of an array, otherwise the value as a String. -/
def Val.classText : Val → String
  | .list xs => (Val.list xs).clsx
  | v => v.text

/-- **The attribute `n` of an element**, or nothing: what the parts of the start tag mean.
    * `class`: ToClassAttribute of the merged value and the directives (sec-toclassattribute, sec-classtokenset);
    * `style`: the text of StyleDeclarations of the merged value and the directives (sec-styledeclarations);
    * a boolean attribute: present if the value is truthy (attr.runtime.boolean), or with a spread attribute if it is a String
      (attr.spread.boolean-string);
    * others: the value as a String, nothing for undefined (attr.runtime.nullish). -/
def attrVal (sp : Bool) (as : List AttrX) (n : String) : Option String :=
  let v := baseVal env S as n
  if n = "class" then
    Pkg14ElementDirectives03.toClass (some (Val.classText v)) none ((classDirs as).map fun d => (d.1, (at' env S d.2).truthy))
  else if n = "style" then
    if (styleDirs as).isEmpty then (if v = .undef then none else some v.text)
    else Pkg14ElementDirectives10.styleText (some v.text) ((styleDirs as).map fun d =>
      (d.1, if (at' env S d.2.2).text = "" then none else some (at' env S d.2.2).text, d.2.1))
  else if boolName n then
    match sp, v with
    | true, .str s => some s
    | _, v => if v.truthy then some "" else none
  else if v = .undef then none else some v.text
end

/-! ## The translation keeps the meaning -/

section
variable {env : Env} {S : Store}

/-- The classes with a space before each one. -/
def spacedAll (cs : List String) : String := String.join (cs.map (" " ++ ·))

theorem text_str (s : String) : (Val.str s).text = s := rfl

theorem spacedAll_append (a b : List String) : spacedAll (a ++ b) = spacedAll a ++ spacedAll b := by
  simp [spacedAll]

mutual
theorem item_ok : ∀ x : CItem, at' env S x.exp = .str (spacedAll (x.classes env S))
  | .val e => by
    simp only [CItem.exp, at', Exp.close, CE.eval, Un.app, spaced, CItem.classes]
    by_cases h : ((e.close env).eval S).truthy = true
    · by_cases h2 : ((e.close env).eval S).clsx = "" <;> simp [h, h2, spacedAll, String.join]
    · simp [h, spacedAll, String.join]
  | .key k e => by
    simp only [CItem.exp, at', Exp.close, CE.eval, Un.app, spaced, CItem.classes]
    by_cases h : ((e.close env).eval S).truthy = true
    · simp only [h, ite_true, Bool.true_and]
      by_cases h2 : k = "" <;> simp [h2, Val.truthy, Val.clsx, spacedAll, String.join]
    · simp only [h, Bool.false_and, Bool.false_eq_true, ite_false]
      simp [Val.truthy, spacedAll, String.join]
  | .arr xs => by simp only [CItem.exp, CItem.classes, items_ok xs]

theorem items_ok : ∀ xs : List CItem, at' env S (itemsExp xs) = .str (spacedAll (itemsClasses env S xs))
  | [] => rfl
  | x :: xs => by
    have h1 := item_ok x
    have h2 := items_ok xs
    simp only [at'] at h1 h2
    simp only [itemsExp, at', Exp.close, CE.eval, h1, h2, itemsClasses, spacedAll_append, Val.text]
end

theorem spaced_inter : ∀ c cs, spacedAll (c :: cs) = " " ++ " ".intercalate (c :: cs)
  | c, [] => by simp [spacedAll, String.join]
  | c, d :: cs => by
    have := spaced_inter d cs
    rw [show c :: d :: cs = [c] ++ (d :: cs) from rfl, spacedAll_append, this]
    simp [spacedAll, String.join, String.intercalate_cons_cons, String.append_assoc]

theorem strip_ok (cs : List String) : Un.strip.app (.str (spacedAll cs)) = if cs = [] then .undef else .str (" ".intercalate cs) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    rw [spaced_inter]
    generalize " ".intercalate (c :: cs) = s
    have : (" " ++ s).toList = ' ' :: s.toList := by rw [String.toList_append]; rfl
    simp only [Un.app, text_str, unspaced, this, String.ofList_toList, reduceCtorEq, ite_false]

theorem lit_ok (n : String) (prev : Exp) : ∀ ps : List (String × Exp),
    at' env S (ps.foldl (fun r p => if p.1 = n then p.2 else r) prev) =
      (((ps.filter (·.1 = n)).getLast?).map fun p => at' env S p.2).getD (at' env S prev)
  | [] => rfl
  | p :: ps => by
    rw [List.foldl_cons, lit_ok n _ ps, List.filter_cons]
    by_cases h : p.1 = n
    · simp only [h, ite_true, decide_true, List.getLast?_cons]
      cases (ps.filter (·.1 = n)).getLast? <;> rfl
    · simp only [h, ite_false, decide_false, Bool.false_eq_true]

theorem obj_ok (n : String) (prev : Exp) : ∀ o : Obj, at' env S (o.get n prev) = (o.val env S n).getD (at' env S prev)
  | .lit ps => lit_ok n prev ps
  | .cond c a b => by
    simp only [Obj.get, Obj.val, at', Exp.close, CE.eval]
    split
    · exact obj_ok n prev a
    · exact obj_ok n prev b

theorem over_ok (n : String) (prev : Exp) (a : AttrX) : at' env S (a.over n prev) = (a.val env S n).getD (at' env S prev) ∨
    ∃ xs, a = .cls xs ∧ "class" = n := by
  cases a with
  | attr m e => left; simp only [AttrX.over, AttrX.val]; split <;> rfl
  | cls xs =>
    by_cases h : "class" = n
    · exact .inr ⟨xs, rfl, h⟩
    · left; simp [AttrX.over, AttrX.val, h]
  | spread o => exact .inl (obj_ok n prev o)
  | classDir => exact .inl rfl
  | styleDir => exact .inl rfl

/-- The expression gives the value, but an array or an object without classes gives undefined and not the empty String. -/
def Close (n : String) (v w : Val) : Prop := v = w ∨ (n = "class" ∧ v = .undef ∧ w = .str "")

theorem base_ok (n : String) : ∀ (as : List AttrX) (prev : Exp) (w : Val), Close n (at' env S prev) w →
    Close n (at' env S (as.foldl (AttrX.over n) prev)) (((as.filterMap (AttrX.val env S n)).getLast?).getD w)
  | [], _, _, h => h
  | a :: as, prev, w, h => by
    rw [List.foldl_cons, List.filterMap_cons]
    rcases over_ok (env := env) (S := S) n prev a with h1 | ⟨xs, rfl, rfl⟩
    · cases hv : a.val env S n with
      | none => exact base_ok n as _ w (by rw [h1, hv]; exact h)
      | some v =>
        have := base_ok n as (a.over n prev) v (.inl (by rw [h1, hv]; rfl))
        simpa [List.getLast?_cons] using this
    · have := base_ok "class" as (AttrX.over "class" prev (.cls xs)) (.str (" ".intercalate (itemsClasses env S xs))) (by
        have hi := items_ok (env := env) (S := S) xs
        simp only [at'] at hi
        simp only [AttrX.over, ite_true, at', Exp.close, CE.eval, hi, strip_ok]
        split
        · rename_i h0; exact .inr ⟨rfl, rfl, by rw [h0]; rfl⟩
        · exact .inl rfl)
      simpa [AttrX.val, List.getLast?_cons] using this

theorem baseExp_ok (as : List AttrX) (n : String) : Close n (at' env S (baseExp as n)) (baseVal env S as n) :=
  base_ok n as _ _ (.inl rfl)

theorem dirs_ok : ∀ (ds : List (String × Exp)) (r : Exp) (s : String), at' env S r = .str s →
    at' env S (ds.foldl (fun r d => .un (.word d.1) (.cat (.cond d.2 (.lit (.str "1")) (.lit (.str "0"))) r)) r) =
      .str (String.ofList ((ds.map fun d => (d.1, (at' env S d.2).truthy)).foldl Pkg14ElementDirectives03.wordStep s.toList))
  | [], r, s, h => by simpa using h
  | d :: ds, r, s, h => by
    rw [List.foldl_cons, dirs_ok ds _ (String.ofList (Pkg14ElementDirectives03.wordStep s.toList (d.1, (at' env S d.2).truthy)))]
    · simp
    · simp only [at'] at h
      simp only [at', Exp.close, CE.eval, h, Un.app, text_str, wordOf]
      by_cases ht : ((d.2.close env).eval S).truthy = true
      · simp [ht, text_str]
      · simp [ht, text_str]

theorem decls_ok (imp : Bool) : ∀ ds : List (String × Bool × Exp), at' env S (declsExp imp ds) =
    .str (String.ofList (Pkg14ElementDirectives10.semis ((Pkg14ElementDirectives04.dirDecls (ds.map fun d =>
      (d.1, if (at' env S d.2.2).text = "" then none else some (at' env S d.2.2).text, d.2.1)) imp).map
        Pkg14ElementDirectives10.dirText)))
  | [] => rfl
  | (n, i, e) :: ds => by
    have ih := decls_ok imp ds
    simp only [at'] at ih
    simp only [declsExp, List.foldr_cons] at ih ⊢
    by_cases hi : i = imp
    · subst hi
      simp only [ite_true, at', Exp.close, CE.eval, ih, Un.app, text_str, declOfDir]
      by_cases h : ((e.close env).eval S).text = ""
      · simp only [h, ite_true, Pkg14ElementDirectives04.dirDecls, List.map_cons, List.filterMap_cons, BEq.rfl, Option.map_none]
        simp
      · simp only [h, ite_false, Pkg14ElementDirectives04.dirDecls, List.map_cons, List.filterMap_cons, BEq.rfl, ite_true,
          Option.map_some, Pkg14ElementDirectives10.semis, List.flatMap_cons, List.flatMap_nil, List.append_nil, String.ofList_append]
    · simp only [hi, ite_false, at', ih]
      simp [Pkg14ElementDirectives04.dirDecls, hi]

/-- The String that the attribute shows, if it is there. -/
def shownV (v : Val) : Option String := if v = .undef then none else some v.text

theorem shown_ofList (l : List Char) : shownV (if String.ofList l = "" then .undef else .str (String.ofList l)) =
    if l.isEmpty then none else some (String.ofList l) := by
  cases l <;> simp [shownV, Val.text]

/-- **The value of an attribute** (attr.spread.order, attr.spread.boolean-string, attr.runtime.boolean, attr.runtime.nullish,
    sec-toclassattribute, sec-styledeclarations): in every scope and for all sources, the expression that the machine evaluates
    for the attribute `n` shows what `attrVal` says. -/
theorem cookAt_ok (sp : Bool) (as : List AttrX) (n : String) : shownV (at' env S (cookAt sp as n)) = attrVal env S sp as n := by
  have hb := baseExp_ok (env := env) (S := S) as n
  unfold cookAt attrVal
  simp only
  by_cases h1 : n = "class"
  · subst h1
    simp only [ite_true]
    have hc : at' env S (.un .cls (baseExp as "class")) = .str (Val.classText (baseVal env S as "class")) := by
      simp only [at', Exp.close, CE.eval]
      rcases hb with h | ⟨-, h, h'⟩
      · simp only [at'] at h
        rw [h]; cases baseVal env S as "class" <;> rfl
      · simp only [at'] at h
        rw [h, h']; rfl
    have := dirs_ok (classDirs as) _ _ hc
    simp only [at'] at this
    simp only [at', Exp.close, CE.eval, this, Un.app, text_str, Pkg14ElementDirectives03.toClass,
      Pkg14ElementDirectives03.withHash, Option.elim]
    exact shown_ofList _
  · have hb : at' env S (baseExp as n) = baseVal env S as n := by
      rcases hb with h | ⟨h, -⟩
      · exact h
      · exact absurd h h1
    simp only [h1, ite_false]
    by_cases h2 : n = "style"
    · subst h2
      simp only [ite_true]
      split
      · simp only [at'] at hb
        simp only [at', Exp.close, CE.eval, hb, shownV]
        cases baseVal env S as "style" <;> simp [Un.app, Val.text]
      · have d1 := decls_ok (env := env) (S := S) false (styleDirs as)
        have d2 := decls_ok (env := env) (S := S) true (styleDirs as)
        simp only [at'] at d1 d2 hb
        simp only [at', Exp.close, CE.eval, d1, d2, hb, Un.app, text_str, keptOf, Pkg14ElementDirectives10.styleText,
          Pkg14ElementDirectives10.dirsOut, Option.getD_some, List.map_map, Function.comp_def, List.map_append]
        generalize Pkg14ElementDirectives10.kept _ _ = k
        generalize List.map Pkg14ElementDirectives10.dirText _ = a
        generalize List.map Pkg14ElementDirectives10.dirText _ = b
        have hs : ∀ x y, Pkg14ElementDirectives10.semis (x ++ y) = Pkg14ElementDirectives10.semis x ++ Pkg14ElementDirectives10.semis y := by
          simp [Pkg14ElementDirectives10.semis]
        rw [← String.ofList_append, ← String.ofList_append, ← hs, ← hs]
        generalize k ++ (a ++ b) = l
        cases l with
        | nil => simp [shownV, Pkg14ElementDirectives10.semis]
        | cons x xs => simp [shownV, Pkg14ElementDirectives10.semis, Val.text]
    · simp only [h2, ite_false]
      split
      · simp only [at'] at hb
        cases sp <;> simp only [at', Exp.close, CE.eval, hb, Bool.false_eq_true, ite_true, ite_false]
        · simp only [Un.app, Val.flag, shownV]; split <;> simp [Val.text]
        · cases baseVal env S as n <;> simp only [Un.app, Val.flag, shownV] <;> first | rfl | (split <;> simp [Val.text])
      · rw [hb]; rfl

theorem cook_names (dyn : Bool) (as : List AttrX) : (cook dyn as).map (·.1) = (as.flatMap AttrX.names).eraseDups := by
  simp [cook, Function.comp_def]
end

end SvelteSSR.Pkg00Front23
