/-
  Annex D.8 (SvelteStyle), work package 17-styling-10: the scope of a component as a function of its compile options,
  its effective style sheet with that scope, and pages with elements of several components
  (css.scope.per-component, css.keyframes.per-component).

  In the other files the scope requirement `.S` is the constructor `Simple.scope` and an element bears the scope of
  *the* component or not (`Info.bears`). Here a component has a scope class name (`Comp.scope`), an element bears the
  scope class name of its own component if it is marked (`scopesOf`), and the page as the style sheet with the scope
  `S` sees it (`view`) has `bears` on every element that bears the name `S`, of whatever component it is.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling07Sheet
import SvelteStyle.FullRuntime

namespace SvelteStyle.Pkg17Styling10

open SvelteStyle SvelteStyle.Pkg17Styling05 SvelteStyle.Pkg17Styling07 SvelteStyle.Pkg17Styling08

/-! ## Equality of selectors -/

mutual

/-- Equality of simple selectors (sec-style-sheet-abstract-syntax). -/
def eqS : Simple → Simple → Bool
  | .nest, .nest | .scope, .scope => true
  | .type a b, .type c d => a == c && b == d
  | .id a, .id b | .cls a, .cls b | .nth a, .nth b | .pct a, .pct b => a == b
  | .attr a b c d, .attr a' b' c' d' => a == a' && decide (b = b') && c == c' && d == d'
  | .pc a none, .pc b none | .pe a none, .pe b none => a == b
  | .pc a (some l), .pc b (some l') | .pe a (some l), .pe b (some l') => a == b && eqL l l'
  | _, _ => false

/-- Equality of selector lists (sec-style-sheet-abstract-syntax). -/
def eqL : List Cx → List Cx → Bool
  | [], [] => true
  | ⟨i, r⟩ :: cs, ⟨j, r'⟩ :: cs' => i == j && eqR r r' && eqL cs cs'
  | _, _ => false

/-- Equality of the relative selectors of two complex selectors (sec-style-sheet-abstract-syntax). -/
def eqR : List Rel → List Rel → Bool
  | [], [] => true
  | ⟨i, k, l⟩ :: rs, ⟨j, k', l'⟩ :: rs' => i == j && decide (k = k') && eqSs l l' && eqR rs rs'
  | _, _ => false

/-- Equality of compound selectors (sec-style-sheet-abstract-syntax). -/
def eqSs : List Simple → List Simple → Bool
  | [], [] => true
  | s :: ss, s' :: ss' => eqS s s' && eqSs ss ss'
  | _, _ => false

end

mutual

theorem eqS_iff : ∀ a b : Simple, eqS a b = true ↔ a = b
  | .pc a (some l), b => by
    cases b with
    | pc b l' => cases l' with
      | none => simp [eqS]
      | some l' => simp [eqS, eqL_iff l l']
    | _ => simp [eqS]
  | .pe a (some l), b => by
    cases b with
    | pe b l' => cases l' with
      | none => simp [eqS]
      | some l' => simp [eqS, eqL_iff l l']
    | _ => simp [eqS]
  | .pc a none, b => by
    cases b with
    | pc b l' => cases l' <;> simp [eqS]
    | _ => simp [eqS]
  | .pe a none, b => by
    cases b with
    | pe b l' => cases l' <;> simp [eqS]
    | _ => simp [eqS]
  | .nest, b | .scope, b | .type _ _, b | .id _, b | .cls _, b | .nth _, b | .pct _, b | .attr .., b => by
    cases b <;> simp [eqS, and_assoc]

theorem eqL_iff : ∀ a b : List Cx, eqL a b = true ↔ a = b
  | [], b => by cases b <;> simp [eqL]
  | ⟨i, r⟩ :: cs, b => by
    cases b with
    | nil => simp [eqL]
    | cons c cs' => obtain ⟨j, r'⟩ := c; simp [eqL, eqR_iff r r', eqL_iff cs cs']

theorem eqR_iff : ∀ a b : List Rel, eqR a b = true ↔ a = b
  | [], b => by cases b <;> simp [eqR]
  | ⟨i, k, l⟩ :: rs, b => by
    cases b with
    | nil => simp [eqR]
    | cons c rs' => obtain ⟨j, k', l'⟩ := c; simp [eqR, eqSs_iff l l', eqR_iff rs rs', and_assoc]

theorem eqSs_iff : ∀ a b : List Simple, eqSs a b = true ↔ a = b
  | [], b => by cases b <;> simp [eqSs]
  | s :: ss, b => by
    cases b with
    | nil => simp [eqSs]
    | cons s' ss' => simp [eqSs, eqS_iff s s', eqSs_iff ss ss']

end

instance : DecidableEq FlatRule := fun a b =>
  decidable_of_iff (eqL a.sel b.sel = true ∧ a.props = b.props) (by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; simp [eqL_iff])

/-! ## The scope of a component -/

/-- A component with the compile options that its style sheet depends on (sec-compile-options-semantics,
    sec-css-output): `filename` (none if it is not given); what the function `cssHash` returns for the component, if the
    option is given; `css: "injected"`; whether it is compiled as a custom element; the text of its style sheet, the
    style sheet, and its template. -/
structure Comp where
  filename : Option String := none
  cssHash : Option String := none
  injected : Bool := false
  customElement : Bool := false
  css : String := ""
  sheet : List Item := []
  template : List Node := []

/-- A hexadecimal digit. -/
def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

/-- The last `n` hexadecimal digits of `k`, the last one first. -/
def hexN : Nat → Nat → List Char
  | 0, _ => []
  | n + 1, k => hexDigit (k % 16) :: hexN n (k / 16)

/-- A text as hexadecimal digits, six for each code point: different texts give different digits (`hexText_inj`). -/
def hexText (s : String) : List Char := s.toList.flatMap fun c => hexN 6 c.toNat

/-- The part of the scope class name that depends on the component, without the option `cssHash`: made from the
    `filename`, or from the text of the style sheet when no `filename` is given (sec-scoped-styles-runtime). How it is made
    is implementation-defined (Annex E): the reference uses a hash of 32 bits, for which different names can
    be equal (`Pkg17Styling10Examples.lean`); the model writes the whole text. -/
def Comp.hash (k : Comp) : String :=
  match k.filename with
  | some f => String.ofList ('f' :: hexText f)
  | none => String.ofList ('c' :: hexText k.css)

/-- **The scope class name** `S` of a component (sec-styling-terms, css.scope.per-component): what `cssHash` returns, or
    `svelte-` with `Comp.hash`. -/
def Comp.scope (k : Comp) : String := k.cssHash.getD ("svelte-" ++ k.hash)

theorem hexDigit_inj : ∀ a < 16, ∀ b < 16, hexDigit a = hexDigit b → a = b := by decide

theorem hexDigit_ne_dash : ∀ a < 16, hexDigit a ≠ '-' := by decide

theorem hexN_length : ∀ n k, (hexN n k).length = n
  | 0, _ => rfl
  | n + 1, k => by simp [hexN, hexN_length n]

theorem hexN_inj : ∀ n a b, a < 16 ^ n → b < 16 ^ n → hexN n a = hexN n b → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
    simp only [hexN, List.cons.injEq] at h
    have h1 := hexDigit_inj _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) h.1
    rw [Nat.pow_succ] at ha hb
    have h2 := hexN_inj n (a / 16) (b / 16) (by omega) (by omega) h.2
    omega

theorem char_small (c : Char) : c.toNat < 16 ^ 6 := by
  have h : c.toNat = c.val.toNat := rfl
  rcases c.valid with h' | h'
  · omega
  · have := h'.2; omega

theorem hexChars_inj : ∀ a b : List Char, (a.flatMap fun c => hexN 6 c.toNat) = (b.flatMap fun c => hexN 6 c.toNat) → a = b
  | [], [], _ => rfl
  | [], c :: b, h => by
    have := congrArg List.length h
    simp [hexN_length] at this
    omega
  | c :: a, [], h => by
    have := congrArg List.length h
    simp [hexN_length] at this
  | c :: a, d :: b, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hexN_length])
    have := hexN_inj 6 _ _ (char_small c) (char_small d) h1
    rw [Char.toNat_inj.mp this, hexChars_inj a b h2]

theorem hexText_inj {a b : String} (h : hexText a = hexText b) : a = b :=
  String.toList_injective (hexChars_inj _ _ h)

theorem hexN_dash : ∀ n k, '-' ∉ hexN n k
  | 0, _ => by simp [hexN]
  | n + 1, k => by
    simp only [hexN, List.mem_cons, not_or]
    exact ⟨fun h => hexDigit_ne_dash _ (Nat.mod_lt _ (by decide)) h.symm, hexN_dash n _⟩

theorem hash_dash (k : Comp) : '-' ∉ k.hash.toList := by
  have h : ∀ s : String, '-' ∉ hexText s := by
    intro s
    simp only [hexText, List.mem_flatMap, not_exists, not_and]
    exact fun c _ => hexN_dash 6 _
  unfold Comp.hash
  split <;> simp [h]

theorem hash_ne {a b : Comp} (h : a.filename ≠ b.filename) : a.hash ≠ b.hash := by
  intro he
  unfold Comp.hash at he
  have he := congrArg String.toList he
  cases hf : a.filename <;> cases hg : b.filename <;> rw [hf, hg] at he h <;> simp only [String.toList_ofList, List.cons.injEq] at he
  · exact h rfl
  · exact absurd he.1 (by decide)
  · exact absurd he.1 (by decide)
  · exact h (by rw [hexText_inj he.2])

/-- **css.scope.per-component**, the names: components compiled with different `filename` options (also when only one of
    them has the option), without the option `cssHash`, have different scope class names, whatever their style sheets are. -/
theorem scope_ne {a b : Comp} (ha : a.cssHash = none) (hb : b.cssHash = none) (h : a.filename ≠ b.filename) :
    a.scope ≠ b.scope := by
  intro he
  simp only [Comp.scope, ha, hb, Option.getD_none] at he
  have he := congrArg String.toList he
  rw [String.toList_append, String.toList_append] at he
  exact hash_ne h (String.toList_injective (List.append_cancel_left he))

/-! ## The effective style sheet of a component -/

/-- The marks of the analysis of the component (sec-prunestylesheet, css.scope.mark). -/
def Comp.marks (k : Comp) : Marks := pruneU (AParams.fixZWith []) k.sheet k.template

/-- The scoped keyframes name (step 2 of sec-css-keyframes-effective): the scope class name before the written name,
    as in the reference. -/
def kfScoped (S p : String) : String := S ++ "-" ++ p

/-- **The effective style sheet of a component**, as the text that a `style` element or the returned CSS holds
    (sec-effective-style-sheet): the name `scope` for which `Simple.scope` stands in its selectors, its rules with nesting
    resolved, the names of its keyframes at-rules, and the values of its `animation` and `animation-name`
    declarations. -/
structure Content where
  scope : String
  rules : List FlatRule
  keyframes : List String
  animations : List String
deriving DecidableEq, Inhabited

/-- The keyframes part of the effective style sheet, as `kfSheet` gives it for the scoped keyframes names of the component
    (sec-css-keyframes-effective). -/
def Comp.keyframes (k : Comp) : List Item := kfSheet (kfScoped k.scope) k.sheet

/-- The effective style sheet of a component (sec-effective-style-sheet), for the marks of its own analysis. -/
def Comp.content (k : Comp) : Content :=
  { scope := k.scope, rules := effectiveG k.sheet k.marks,
    keyframes := (kfRules false k.keyframes).map (·.2), animations := animValues k.keyframes }

theorem kfScoped_eq (k : Comp) (h : k.cssHash = none) (p : String) : kfScoped k.scope p = kfScopedName k.hash p := by
  simp [kfScoped, kfScopedName, Comp.scope, h]

/-- **css.keyframes.per-component.** Let two components be compiled with different `filename` options, without the
    option `cssHash`. A keyframes at-rule with the name `p1` of the one and a keyframes at-rule with the name `p2` of the other,
    both renamed (outside global blocks, without `-global-`), have in the effective style sheets the scoped names of
    these names, which are different, also when `p1 = p2` and when the style sheets are identical, and which differ
    from the names as written. -/
theorem keyframes_per_component {a b : Comp} (ha : a.cssHash = none) (hb : b.cssHash = none) (h : a.filename ≠ b.filename)
    {p1 p2 : String} (hp1 : (false, p1) ∈ kfRules false a.sheet) (hg1 : startsWith' "-global-" (kfName p1) = false)
    (hp2 : (false, p2) ∈ kfRules false b.sheet) (hg2 : startsWith' "-global-" (kfName p2) = false) :
    kfScoped a.scope (kfName p1) ∈ a.content.keyframes ∧ kfScoped b.scope (kfName p2) ∈ b.content.keyframes ∧
      kfScoped a.scope (kfName p1) ≠ kfScoped b.scope (kfName p2) ∧
      kfScoped a.scope (kfName p1) ≠ kfName p1 ∧ kfScoped b.scope (kfName p2) ≠ kfName p2 := by
  have hs : ∀ k : Comp, k.cssHash = none → kfScoped k.scope = kfScopedName k.hash := fun k hk => funext (kfScoped_eq k hk)
  obtain ⟨h1, h2, h3, h4, h5⟩ := kfSheet_per_component a.hash b.hash (hash_dash a) (hash_dash b) (hash_ne h) a.sheet b.sheet
    p1 p2 hp1 hg1 hp2 hg2
  rw [← hs a ha] at h1 h3 h4
  rw [← hs b hb] at h2 h3 h5
  exact ⟨List.mem_map_of_mem h1, List.mem_map_of_mem h2, h3, h4, h5⟩

/-- **css.keyframes.per-component**, for all names of keyframes: no scoped keyframes name of a component is one of a component
    with another `filename`, so a reference in the one never refers to the keyframes of the other. -/
theorem kfScoped_ne {a b : Comp} (ha : a.cssHash = none) (hb : b.cssHash = none) (h : a.filename ≠ b.filename)
    (p q : String) : kfScoped a.scope p ≠ kfScoped b.scope q := by
  rw [kfScoped_eq a ha, kfScoped_eq b hb]
  exact fun he => hash_ne h (kfScopedName_inj _ _ _ _ (hash_dash a) (hash_dash b) he).1

/-! ## Pages with elements of several components -/

/-- What an element instance of a component is on a page (sec-styling-terms): the number of the node, the number of its
    component, and the element of the template of that component. -/
structure Own where
  node : Nat
  comp : Nat
  elem : Nat
deriving DecidableEq, Inhabited, Repr

/-- The compiled form of a component (sec-css-output): what the runtime uses. `content`: its effective style sheet, `els` the
    elements of its template that are marked as scoped, `clientInjects` whether instances run AppendStyles
    (`css: "injected"`, or compiled as a custom element), `serverInjects` whether server rendering adds the style sheet
    to the head (not when compiled as a custom element, ce.server.no-css). -/
structure Compiled where
  content : Content
  els : List Nat
  injected : Bool
  customElement : Bool
deriving Inhabited

/-- Compiling a component (sec-css-output). -/
def compile (k : Comp) : Compiled := ⟨k.content, k.marks.els, k.injected, k.customElement⟩

/-- Instances of the component run AppendStyles on the client (sec-css-output-injected). -/
def Compiled.injects (k : Compiled) : Bool := k.injected || k.customElement

/-- The CSS that the compiler returns beside the module (sec-css-output-external): none for an injected style sheet. -/
def Compiled.returned (k : Compiled) : Option Content := if k.injects then none else some k.content

/-- The scope class names that an element bears (sec-css-scoped-elements, css.scope.mark): that of its component if its
    element of the template is marked as scoped; none for an element that is no element instance. -/
def scopesOf (cs : List Compiled) (src : Option Own) : List String :=
  match src with
  | none => []
  | some o => match cs[o.comp]? with
    | none => []
    | some k => if k.els.contains o.elem then [k.content.scope] else []

/-- A tree with other information at its elements. -/
def mapInfo {α : Type} (f : Info α → Info α) : Tree α → Tree α
  | .mk i ks => .mk (f i) (ks.map (mapInfo f))

/-- **The page as a style sheet with the scope class name `S` sees it**: the selector `.S`, which is `Simple.scope` in the rules
    of the style sheet, matches the elements that bear the name `S`, whatever component they are of
    (sec-scoped-styles). -/
def view (cs : List Compiled) (S : String) : Tree Own → Tree Own :=
  mapInfo fun i => { i with bears := (scopesOf cs i.src).contains S }

/-- The same page on which no element of the component number `b` bears a scope. -/
def without (b : Nat) : Tree Own → Tree Own :=
  mapInfo fun i => { i with bears := i.bears && !(i.src.any fun o => o.comp == b) }

/-- The page on which exactly the marked elements of the component number `a` itself bear a scope: the scope as the
    identity of the component, not as a name (sec-styling-terms). -/
def ownView (cs : List Compiled) (a : Nat) : Tree Own → Tree Own :=
  mapInfo fun i => { i with bears := i.src.any fun o => o.comp == a && ((cs[a]?.map fun k => k.els.contains o.elem).getD false) }

theorem mapInfo_congr {α : Type} {f g : Info α → Info α} (h : ∀ i, f i = g i) (t : Tree α) : mapInfo f t = mapInfo g t := by
  have : f = g := funext h
  rw [this]

mutual
theorem mapInfo_comp {α : Type} (f g : Info α → Info α) : ∀ t : Tree α, mapInfo f (mapInfo g t) = mapInfo (fun i => f (g i)) t
  | .mk i ks => by rw [mapInfo, mapInfo, mapInfo, mapInfos_comp f g ks]
theorem mapInfos_comp {α : Type} (f g : Info α → Info α) : ∀ l : List (Tree α),
    (l.map (mapInfo g)).map (mapInfo f) = l.map (mapInfo fun i => f (g i))
  | [] => rfl
  | t :: l => by simp only [List.map_cons, mapInfo_comp f g t, mapInfos_comp f g l]
end

mutual
theorem treePos_map {α : Type} (f : Info α → Info α) : ∀ (t : Tree α) (ctx : List (Frame α)), ∀ p ∈ treePos ctx (mapInfo f t), ∃ i, p.info = f i
  | .mk i ks, ctx, p, hp => by
    rw [mapInfo, treePos, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨i, rfl⟩
    · exact kidsPos_map f ks _ _ _ p hp
theorem kidsPos_map {α : Type} (f : Info α → Info α) : ∀ (l : List (Tree α)) (i : Info α) (ctx : List (Frame α)) (b : List (Tree α)),
    ∀ p ∈ kidsPos i ctx b (l.map (mapInfo f)), ∃ i, p.info = f i
  | [], _, _, _, p, hp => by simp [kidsPos] at hp
  | t :: l, i, ctx, b, p, hp => by
    rw [List.map_cons, kidsPos, List.mem_append] at hp
    rcases hp with hp | hp
    · exact treePos_map f t _ p hp
    · exact kidsPos_map f l _ _ _ p hp
end

/-- An element of the page bears the scope, for a style sheet with the name `S`, exactly when it bears the name `S`. -/
theorem view_bears (cs : List Compiled) (S : String) (t : Tree Own) : ∀ p ∈ treePos [] (view cs S t),
    p.info.bears = (scopesOf cs p.info.src).contains S := by
  intro p hp
  obtain ⟨i, h⟩ := treePos_map _ t [] p hp
  rw [h]

theorem scopesOf_iff (cs : List Compiled) (S : String) (o : Own) :
    (scopesOf cs (some o)).contains S = true ↔ ∃ k, cs[o.comp]? = some k ∧ o.elem ∈ k.els ∧ k.content.scope = S := by
  simp only [scopesOf]
  split
  · rename_i h; simp [h]
  · rename_i k h
    simp only [h, Option.some.injEq, exists_eq_left']
    split <;> simp_all [eq_comm]

variable {comps : List Comp} {i j : Nat} {a b : Comp}

theorem compiled_get (h : comps[i]? = some a) : (comps.map compile)[i]? = some (compile a) := by simp [h]

/-- The scopes of two components with different `filename` options, on an element of the second. -/
theorem other_free (hj : comps[j]? = some b) (hne : a.scope ≠ b.scope) (o : Own) (ho : o.comp = j) :
    (scopesOf (comps.map compile) (some o)).contains a.scope = false := by
  rw [← Bool.not_eq_true, scopesOf_iff]
  rintro ⟨k, hk, _, hs⟩
  rw [ho, compiled_get hj] at hk
  cases hk
  exact hne hs.symm

/-- **css.scope.per-component.** Let two components of a page be compiled with different `filename` options, without the
    option `cssHash` (their style sheets may be identical). Then

    - their scope class names are different;
    - for the style sheet of the first, the page is the same as the page on which no element of the second bears a scope:
      every selector, of any form, matches the same elements on both, so no element of the second is ever matched, as
      the subject or before a combinator or in a pseudo-class, on account of the scope requirement;
    - a selector whose subject has the scope requirement matches no element of the second;
    - an element of the first that is marked as scoped does bear the scope. -/
theorem scope_per_component (hi : comps[i]? = some a) (hj : comps[j]? = some b) (ha : a.cssHash = none) (hb : b.cssHash = none)
    (h : a.filename ≠ b.filename) :
    a.content.scope ≠ b.content.scope ∧
    (∀ t, view (comps.map compile) a.content.scope t = without j (view (comps.map compile) a.content.scope t)) ∧
    (∀ t (o : Opq Own) (pre : List Rel) (r : Rel) (id : Nat), Simple.scope ∈ r.sels →
      ∀ p ∈ treePos [] (view (comps.map compile) a.content.scope t), matchCx o ⟨id, pre ++ [r]⟩ p = true →
        ∀ w, p.info.src = some w → w.comp ≠ j) ∧
    (∀ t, ∀ p ∈ treePos [] (view (comps.map compile) a.content.scope t), ∀ w, p.info.src = some w → w.comp = i →
      w.elem ∈ a.marks.els → p.info.bears = true) := by
  have hne := scope_ne ha hb h
  refine ⟨hne, fun t => ?_, fun t o pre r id hr p hp hm w hw hj' => ?_, fun t p hp w hw hc he => ?_⟩
  · unfold view without
    rw [mapInfo_comp]
    refine mapInfo_congr (fun x => ?_) t
    obtain ⟨tag, attrs, src, bears⟩ := x
    simp only [Info.mk.injEq, true_and]
    cases src with
    | none => simp
    | some w =>
      by_cases hw : w.comp = j
      · have := other_free (comps := comps) hj hne w hw
        simp only [Comp.content] at *
        rw [this]; rfl
      · simp [hw]
  · have hb' := view_bears _ _ t p hp
    rw [hw, show a.content.scope = a.scope from rfl, other_free (comps := comps) hj hne w hj'] at hb'
    unfold matchCx matchesWith at hm
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hm
    rw [mRels] at hm
    split at hm
    · simp at hm
    · rename_i r' hr'
      simp at hr'
      subst hr'
      simp only [Bool.and_true, Bool.and_eq_true] at hm
      have hall : ∀ l : List Simple, mCmp o p l = true → ∀ s ∈ l, mS o p s = true := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          intro hl s hs
          rw [mCmp, Bool.and_eq_true] at hl
          rcases List.mem_cons.mp hs with rfl | hs
          · exact hl.1
          · exact ih hl.2 s hs
      have := hall _ hm.1 _ hr
      simp [mS, basicMatch, hb'] at this
  · rw [view_bears _ _ t p hp, hw, scopesOf_iff]
    exact ⟨compile a, by rw [hc]; exact compiled_get hi, he, rfl⟩

/-- **css.scope.per-component, for a whole page**: when every other component of the page has another `filename`, the style
    sheet of a component sees the page as if the scope were the component itself: exactly its own marked elements bear
    it. What the other packages prove about the elements of *the* component thereby holds on pages with any other
    components. -/
theorem view_own (hi : comps[i]? = some a) (ha : a.cssHash = none)
    (h : ∀ (j : Nat) b, comps[j]? = some b → j ≠ i → b.cssHash = none ∧ b.filename ≠ a.filename) (t : Tree Own) :
    view (comps.map compile) a.content.scope t = ownView (comps.map compile) i t := by
  refine mapInfo_congr (fun x => ?_) t
  obtain ⟨tag, attrs, src, bears⟩ := x
  simp only [Info.mk.injEq, true_and]
  cases src with
  | none => rfl
  | some w =>
    rw [Bool.eq_iff_iff, scopesOf_iff, compiled_get hi]
    simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq, Option.map_some, Option.getD_some, List.contains_iff_mem]
    constructor
    · rintro ⟨k, hk, he, hs⟩
      rw [List.getElem?_map, Option.map_eq_some_iff] at hk
      obtain ⟨b, hb, rfl⟩ := hk
      by_cases hw : w.comp = i
      · rw [hw, hi] at hb; cases hb
        exact ⟨hw, he⟩
      · obtain ⟨h1, h2⟩ := h _ _ hb hw
        exact absurd hs (scope_ne h1 ha h2)
    · rintro ⟨hw, he⟩
      exact ⟨_, by rw [hw]; exact compiled_get hi, he, rfl⟩

end SvelteStyle.Pkg17Styling10
