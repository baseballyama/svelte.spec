/-
  Annex D.6 (SvelteRender), work package 14-element-directives-03: the class of an element with
  `class:` directives, as a set of tokens and as the content attribute that the client runtime
  writes.

  * `tokenSet` is ClassTokenSet (sec-classtokenset) with the scoping class of step 2. `mem_tokenSet`
    gives the membership of every name (class.truthy, class.precedence, class.set).
  * `ClassEl` is what the runtime keeps of an element: its `class` content attribute (a String or
    none), the class value it wrote last, and the values of the directives at the last run.
    `setClass` is one run of its effect: when the class value changed (or on the first run) the
    attribute is written again from the value, the scoping class and the directives (`toClass`, a
    String algorithm that appends and cuts names); otherwise only the names whose condition changed
    are added to or removed from the class list.
  * `run_tokens`: after any sequence of runs, the tokens of the attribute are ClassTokenSet of the
    current values (class.set, class.update). `mount_attribute`: whether there is an attribute after
    the first run (class.no-attribute). `setClass_ns`: the namespace of the element makes no
    difference (class.svg).

  `Pkg14ElementDirectives03Tree.lean` runs `setClass` on the elements of a template, and
  `Pkg14ElementDirectives03Reqs.lean` states the requirements for them.
-/
import SvelteRender.Attrs

namespace SvelteRender.Pkg14ElementDirectives03

/-! ## Splitting on ASCII white space -/

/-- The maximal runs of characters that are not ASCII white space, as `splitChars` finds them
    (sec-classtokenset step 1). -/
def segs : List Char → List Char → List (List Char)
  | [], cur => [cur.reverse]
  | c :: cs, cur => if isAsciiWs c then cur.reverse :: segs cs [] else segs cs (c :: cur)

theorem segs_cons (c : Char) (cs cur : List Char) :
    segs (c :: cs) cur = if isAsciiWs c then cur.reverse :: segs cs [] else segs cs (c :: cur) := rfl

theorem splitChars_segs : ∀ (cs cur : List Char),
    splitChars isAsciiWs cs cur = (segs cs cur).map String.ofList
  | [], cur => rfl
  | c :: cs, cur => by
    unfold splitChars segs
    split <;> simp [splitChars_segs cs]

theorem mem_dedup : ∀ (l acc : List String) (n : String),
    n ∈ l.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) acc ↔ n ∈ acc ∨ n ∈ l
  | [], acc, n => by simp
  | t :: l, acc, n => by
    rw [List.foldl_cons, mem_dedup l]
    split
    · rename_i h
      have h' : t ∈ acc := by simpa using h
      constructor
      · rintro (h1 | h1)
        · exact .inl h1
        · exact .inr (List.mem_cons_of_mem _ h1)
      · rintro (h1 | h1)
        · exact .inl h1
        · rcases List.mem_cons.mp h1 with rfl | h1
          · exact .inl h'
          · exact .inr h1
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact or_assoc

/-- The tokens of a class String are its non-empty runs (sec-classtokenset step 1). -/
theorem mem_classTokens (s n : String) :
    n ∈ classTokens s ↔ n.toList ≠ [] ∧ n.toList ∈ segs s.toList [] := by
  unfold classTokens
  rw [mem_dedup, splitChars_segs]
  simp only [List.not_mem_nil, false_or, List.mem_filter, List.mem_map, decide_eq_true_eq]
  have he : n ≠ "" ↔ n.toList ≠ [] := by
    constructor
    · intro h h'; apply h; exact String.toList_inj.mp (by simpa using h')
    · rintro h rfl; exact h rfl
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h⟩
    exact ⟨he.mp h, by simpa using hw⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨n.toList, h2, by simp⟩, he.mpr h1⟩

/-- No character of the list is ASCII white space. -/
def NoWs (w : List Char) : Prop := ∀ c ∈ w, isAsciiWs c = false

/-- A class name that `class:` can have: not empty (class.name.missing), without ASCII white space
    (`ClassDirectiveNamePart`, sec-class-directive-syntax). The scoping class is one too. -/
def ValidName (n : String) : Prop := n.toList ≠ [] ∧ NoWs n.toList

theorem segs_noWs : ∀ (w cur : List Char), NoWs w → segs w cur = [cur.reverse ++ w]
  | [], cur, _ => by simp [segs]
  | c :: w, cur, h => by
    have hc : isAsciiWs c = false := h c List.mem_cons_self
    unfold segs
    rw [hc, segs_noWs w (c :: cur) (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

theorem segs_append {c : Char} (hc : isAsciiWs c = true) : ∀ (a cur b : List Char),
    segs (a ++ c :: b) cur = segs a cur ++ segs b []
  | [], cur, b => by simp [segs, hc]
  | d :: a, cur, b => by
    simp only [List.cons_append, segs]
    split <;> simp [segs_append hc a]

/-- Every run is without ASCII white space. -/
theorem noWs_segs : ∀ (cs cur : List Char), NoWs cur → ∀ w ∈ segs cs cur, NoWs w
  | [], cur, h, w, hw => by
    cases List.mem_singleton.mp hw
    intro c hc; exact h c (by simpa using hc)
  | c :: cs, cur, h, w, hw => by
    unfold segs at hw
    split at hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · intro c hc; exact h c (by simpa using hc)
      · exact noWs_segs cs [] (fun _ h => by cases h) w hw
    · rename_i hc
      refine noWs_segs cs (c :: cur) (fun x hx => ?_) w hw
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa using hc
      · exact h x hx

/-- The tokens of a String are class names (sec-classtokenset step 1). -/
theorem valid_of_token {s n : String} (h : n ∈ classTokens s) : ValidName n := by
  obtain ⟨h1, h2⟩ := (mem_classTokens s n).mp h
  exact ⟨h1, noWs_segs _ _ (fun _ h => by cases h) _ h2⟩

/-! ## ClassTokenSet -/

/-- Step 3 of ClassTokenSet for one directive (sec-classtokenset): its class name is appended when
    its value is truthy and removed otherwise. The tokens are an ordered set. -/
def dirStep (t : List String) (d : String × Bool) : List String :=
  if d.2 then (if t.contains d.1 then t else t ++ [d.1]) else t.filter (· != d.1)

/-- ClassTokenSet(base, directives) (sec-classtokenset) of an element whose scoping class is
    `hash`, if it has one: step 1 (`base`), step 2 (`hash`) and step 3 (`dirs`, in source order). -/
def tokenSet (base hash : Option String) (dirs : List (String × Bool)) : List String :=
  dirs.foldl dirStep
    ((base.elim [] classTokens) ++ (hash.toList.filter (fun h => !(base.elim [] classTokens).contains h)))

/-- `classState`, the class that `render` and `update` compute (sec-annex-d-render-core), is
    ClassTokenSet for an element with directives and without a scoping class. -/
theorem classState_tokenSet (base dirBase : Option (Option String)) {dirs : List (String × Bool)}
    (h : dirs ≠ []) : classState base dirBase dirs =
      if (tokenSet dirBase.join none dirs).isEmpty then none else some (tokenSet dirBase.join none dirs) := by
  cases dirs with
  | nil => exact absurd rfl h
  | cons d ds =>
    unfold classState tokenSet
    simp only [Option.toList_none, List.filter_nil, List.append_nil]
    rcases dirBase with _ | _ | b <;> rfl

/-- The condition of the last directive with a class name, if there is one: with distinct names
    (attr.duplicate) the condition of the directive with that name (`lastValue_of_mem`). -/
def lastValue (n : String) : List (String × Bool) → Option Bool
  | [] => none
  | d :: ds => (lastValue n ds).or (if d.1 = n then some d.2 else none)

theorem lastValue_cons (n : String) (d : String × Bool) (ds : List (String × Bool)) :
    lastValue n (d :: ds) = (lastValue n ds).or (if d.1 = n then some d.2 else none) := rfl

theorem mem_dirStep (t : List String) (d : String × Bool) (n : String) :
    n ∈ dirStep t d ↔ if d.1 = n then d.2 = true else n ∈ t := by
  obtain ⟨m, b⟩ := d
  unfold dirStep
  by_cases hm : m = n
  · subst hm
    cases b
    · simp
    · by_cases hc : m ∈ t <;> simp [hc]
  · have hm' : n ≠ m := Ne.symm hm
    cases b
    · simp [hm, hm']
    · by_cases hc : m ∈ t <;> simp [hc, hm, hm']

theorem mem_fold : ∀ (ds : List (String × Bool)) (t : List String) (n : String),
    n ∈ ds.foldl dirStep t ↔ match lastValue n ds with
      | some b => b = true
      | none => n ∈ t
  | [], t, n => by simp [lastValue]
  | d :: ds, t, n => by
    rw [List.foldl_cons, mem_fold ds]
    rw [lastValue_cons]
    cases h : lastValue n ds with
    | some b => simp
    | none =>
      simp only [Option.none_or, mem_dirStep]
      by_cases hd : d.1 = n <;> simp [hd]

/-- **class.set, class.truthy, class.precedence, for ClassTokenSet**: a name that a directive has
    is in the set exactly when the directive is truthy, whatever the base and the scoping class
    are, and any other name exactly when it is a token of the base or the scoping class. -/
theorem mem_tokenSet (base hash : Option String) (ds : List (String × Bool)) (n : String) :
    n ∈ tokenSet base hash ds ↔ match lastValue n ds with
      | some b => b = true
      | none => (∃ s, base = some s ∧ n ∈ classTokens s) ∨ hash = some n := by
  unfold tokenSet
  rw [mem_fold]
  cases lastValue n ds with
  | some b => rfl
  | none =>
    cases base <;> cases hash <;>
      simp only [Option.elim, Option.toList_none, Option.toList_some, List.mem_append, List.mem_filter,
        List.not_mem_nil, List.mem_singleton, false_and, false_or, or_false, reduceCtorEq, exists_false,
        List.filter_nil, List.contains_nil, Bool.not_false, and_true, Option.some.injEq,
        exists_eq_left'] <;> try exact eq_comm
    rename_i s h
    by_cases hn : n ∈ classTokens s
    · simp [hn]
    · simp only [hn, false_or]
      constructor
      · exact fun h' => h'.1.symm
      · rintro rfl; simp [hn]

theorem lastValue_isSome (n : String) : ∀ ds : List (String × Bool),
    (lastValue n ds).isSome ↔ n ∈ ds.map (·.1)
  | [] => by simp [lastValue]
  | d :: ds => by
    rw [lastValue_cons]
    rw [List.map_cons, List.mem_cons, ← lastValue_isSome n ds]
    cases lastValue n ds with
    | some b => simp
    | none =>
    by_cases hd : d.1 = n
    · simp [hd]
    · simp [hd, Ne.symm hd]

/-- With distinct names the last directive with a name is the directive with that name. -/
theorem lastValue_of_mem {n : String} {b : Bool} : ∀ {ds : List (String × Bool)},
    (ds.map (·.1)).Nodup → (n, b) ∈ ds → lastValue n ds = some b
  | [], _, h => by cases h
  | d :: ds, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [lastValue_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have : lastValue n ds = none := by
        cases hl : lastValue n ds with
        | none => rfl
        | some _ => exact absurd ((lastValue_isSome n ds).mp (by simp [hl])) hn.1
      simp [this]
    · rw [lastValue_of_mem hn.2 h]; rfl

theorem lastValue_mem {n : String} {b : Bool} : ∀ {ds : List (String × Bool)},
    lastValue n ds = some b → (n, b) ∈ ds
  | [], h => by cases h
  | d :: ds, h => by
    rw [lastValue_cons] at h
    cases hl : lastValue n ds with
    | some b' =>
      rw [hl] at h; cases h
      exact List.mem_cons_of_mem _ (lastValue_mem hl)
    | none =>
      rw [hl] at h
      by_cases hd : d.1 = n
      · simp only [hd, ite_true, Option.none_or, Option.some.injEq] at h
        obtain ⟨m, b'⟩ := d
        cases hd; cases h
        exact List.mem_cons_self
      · simp [hd] at h

/-! ## The content attribute as a String -/

/-- Append a name to a class String (sec-classtokenset steps 2 and 3.a), after a space unless the
    String is empty. A name that the String already contains is then in it twice, which is
    implementation-defined (Annex E). -/
def addWord (s n : List Char) : List Char := if s.isEmpty then n else s ++ ' ' :: n

/-- Cut every occurrence of a name out of a class String, each with the white space code point
    after it (sec-classtokenset step 3.b); `cur` is the run read so far, reversed. The other white
    space of the String stays, which is implementation-defined (Annex E). -/
def cutWord (n : List Char) : List Char → List Char → List Char
  | [], cur => if cur.reverse = n then [] else cur.reverse
  | c :: cs, cur =>
    if isAsciiWs c then (if cur.reverse = n then cutWord n cs [] else cur.reverse ++ c :: cutWord n cs [])
    else cutWord n cs (c :: cur)

theorem cutWord_cons (n : List Char) (c : Char) (cs cur : List Char) : cutWord n (c :: cs) cur =
    if isAsciiWs c then (if cur.reverse = n then cutWord n cs [] else cur.reverse ++ c :: cutWord n cs [])
    else cutWord n cs (c :: cur) := rfl

/-- The class String for a base with the scoping class (sec-classtokenset steps 1 and 2). -/
def withHash (base hash : Option String) : List Char :=
  match hash with
  | some h => addWord (base.elim [] String.toList) h.toList
  | none => base.elim [] String.toList

/-- Step 3 of ClassTokenSet (sec-classtokenset) on a class String. -/
def wordStep (s : List Char) (d : String × Bool) : List Char :=
  if d.2 then addWord s d.1.toList else cutWord d.1.toList s []

/-- The value of the `class` content attribute that a write computes from the base, the scoping
    class and the directives; none for the empty String (sec-toclassattribute, class.no-attribute). -/
def toClass (base hash : Option String) (dirs : List (String × Bool)) : Option String :=
  let s := dirs.foldl wordStep (withHash base hash)
  if s.isEmpty then none else some (String.ofList s)

/-- The tokens of the `class` content attribute of an element, its class list
    ([DOM](https://dom.spec.whatwg.org/#interface-element); class.truthy: "in the element's class
    list"). -/
def attrTokens (a : Option String) : List String := a.elim [] classTokens

theorem mem_addWord {s n w : List Char} (hn : NoWs n) (hw : w ≠ []) :
    w ∈ segs (addWord s n) [] ↔ w ∈ segs s [] ∨ w = n := by
  unfold addWord
  split
  · rename_i h
    have : s = [] := by simpa using h
    subst this
    rw [segs_noWs n [] hn]
    simp [segs, hw]
  · rw [segs_append (by decide), segs_noWs n [] hn]
    simp

theorem mem_cutWord {n w : List Char} (hw : w ≠ []) : ∀ (cs cur : List Char), NoWs cur →
    (w ∈ segs (cutWord n cs cur) [] ↔ w ∈ segs cs cur ∧ w ≠ n)
  | [], cur, hc => by
    have hr : NoWs cur.reverse := fun c h => hc c (by simpa using h)
    unfold cutWord
    split
    · rename_i h
      simp only [segs, List.reverse_nil, List.mem_singleton, h]
      constructor
      · intro h'; exact absurd h' hw
      · rintro ⟨h1, h2⟩; exact absurd h1 h2
    · rename_i h
      rw [segs_noWs _ _ hr]
      simp only [segs, List.reverse_nil, List.nil_append, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, h⟩
      · exact And.left
  | c :: cs, cur, hc => by
    have hr : NoWs cur.reverse := fun c h => hc c (by simpa using h)
    have h0 : NoWs [] := fun _ h => by cases h
    rw [cutWord_cons, segs_cons]
    by_cases hs : isAsciiWs c = true
    · rw [ite_eq_left hs, ite_eq_left hs]
      split
      · rename_i h
        rw [mem_cutWord hw cs [] h0, List.mem_cons]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨.inr h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (h1.trans h) h2
          · exact ⟨h1, h2⟩
      · rename_i h
        rw [segs_append hs, segs_noWs _ _ hr, List.mem_append, mem_cutWord hw cs [] h0, List.mem_cons]
        simp only [List.reverse_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨.inl rfl, h⟩
          · exact ⟨.inr h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · exact .inl h1
          · exact .inr ⟨h1, h2⟩
    · rw [ite_eq_right hs, ite_eq_right hs]
      refine mem_cutWord hw cs (c :: cur) (fun x hx => ?_)
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa using hs
      · exact hc x hx

theorem toList_inj' {a b : String} : a.toList = b.toList ↔ a = b := String.toList_inj

theorem mem_wordFold : ∀ (ds : List (String × Bool)) (s : List Char) (n : String), n.toList ≠ [] →
    (∀ d ∈ ds, ValidName d.1) →
    (n.toList ∈ segs (ds.foldl wordStep s) [] ↔ match lastValue n ds with
      | some b => b = true
      | none => n.toList ∈ segs s [])
  | [], s, n, _, _ => by simp [lastValue]
  | d :: ds, s, n, h0, hv => by
    rw [List.foldl_cons, mem_wordFold ds _ n h0 (fun e he => hv e (List.mem_cons_of_mem _ he))]
    rw [lastValue_cons]
    cases lastValue n ds with
    | some b => simp
    | none =>
      obtain ⟨m, b⟩ := d
      have hm := (hv (m, b) List.mem_cons_self).2
      simp only [Option.none_or, wordStep]
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        rw [mem_cutWord h0 s [] (fun _ h => by cases h)]
        by_cases hd : m = n
        · subst hd; simp
        · simp only [hd, ite_false]
          exact ⟨And.left, fun h => ⟨h, fun h' => hd (toList_inj'.mp h').symm⟩⟩
      · simp only [ite_true]
        rw [mem_addWord hm h0]
        by_cases hd : m = n
        · subst hd; simp
        · simp only [hd, ite_false]
          exact ⟨fun h => h.resolve_right (fun h' => hd (toList_inj'.mp h').symm), .inl⟩

/-- **The String that a write computes has the tokens of ClassTokenSet** (class.set), for every
    base, scoping class and list of directives with class names. -/
theorem mem_toClass {base hash : Option String} {ds : List (String × Bool)}
    (hv : ∀ d ∈ ds, ValidName d.1) (hh : ∀ h ∈ hash, ValidName h) (n : String) :
    n ∈ attrTokens (toClass base hash ds) ↔ n ∈ tokenSet base hash ds := by
  by_cases h0 : n.toList = []
  · constructor
    · intro h
      unfold attrTokens at h
      cases ht : toClass base hash ds with
      | none => rw [ht] at h; cases h
      | some s => rw [ht] at h; exact absurd h0 (valid_of_token h).1
    · intro h
      rw [mem_tokenSet] at h
      cases hl : lastValue n ds with
      | some b => exact absurd h0 (hv _ (lastValue_mem hl)).1
      | none =>
        rw [hl] at h
        rcases h with ⟨s, -, h⟩ | h
        · exact absurd h0 (valid_of_token h).1
        · exact absurd h0 (hh n h).1
  · have h1 : n ∈ attrTokens (toClass base hash ds) ↔
        n.toList ∈ segs (ds.foldl wordStep (withHash base hash)) [] := by
      unfold toClass attrTokens
      dsimp only
      split
      · rename_i h
        have : ds.foldl wordStep (withHash base hash) = [] := by simpa using h
        rw [this]
        simp only [Option.elim, List.not_mem_nil, segs, List.reverse_nil, List.mem_singleton, false_iff]
        exact h0
      · simp only [Option.elim]
        rw [mem_classTokens]
        simp [h0]
    rw [h1, mem_wordFold ds _ n h0 hv, mem_tokenSet]
    cases lastValue n ds with
    | some b => rfl
    | none =>
      have hb : n.toList ∈ segs (base.elim [] String.toList) [] ↔ ∃ s, base = some s ∧ n ∈ classTokens s := by
        cases base with
        | none => simp [segs, h0]
        | some s => simp [mem_classTokens, h0]
      unfold withHash
      cases hash with
      | none => simp [hb]
      | some h =>
        simp only
        rw [mem_addWord (hh h rfl).2 h0, hb, toList_inj']
        simp [eq_comm]

/-! ## The element and the runs of its effect -/

/-- How a class String is written on an element (attr.class.svg): by an assignment to `className`,
    or by setAttribute. -/
inductive Write where
  | className
  | attribute
deriving DecidableEq, Repr

/-- What a write leaves in the `class` content attribute: `className` reflects it on an element of
    any namespace but SVG, where the property is a read-only SVGAnimatedString
    ([SVG 2](https://www.w3.org/TR/SVG2/types.html#InterfaceSVGElement)) and the assignment
    changes nothing. -/
def written (ns : Ns) (w : Write) (attr : Option String) (s : String) : Option String :=
  match w with
  | .attribute => some s
  | .className => if ns == .svg then attr else some s

/-- The write that the runtime uses: `className` in the HTML namespace, the attribute elsewhere
    (class.svg, attr.class.svg). -/
def writeOf (ns : Ns) : Write := if ns == .html then .className else .attribute

/-- Join tokens with spaces (the serializer of a DOMTokenList,
    [DOM](https://dom.spec.whatwg.org/#concept-ordered-set-serializer)). -/
def joinWords : List (List Char) → List Char
  | [] => []
  | [w] => w
  | w :: v :: ws => w ++ ' ' :: joinWords (v :: ws)

/-- `classList.toggle(n, on)` ([DOM](https://dom.spec.whatwg.org/#dom-domtokenlist-toggle)) on the
    `class` content attribute: nothing changes when the token is already as asked; otherwise the
    attribute is the serialized token set, which may be the empty String. -/
def toggle (attr : Option String) (n : String) (on : Bool) : Option String :=
  let t := attrTokens attr
  if t.contains n = on then attr
  else if on then some (String.ofList (joinWords ((t ++ [n]).map String.toList)))
  else some (String.ofList (joinWords ((t.filter (· != n)).map String.toList)))

/-- What the runtime keeps of an element for its class (sec-class-directive-runtime): the
    namespace, the `class` content attribute, the class value of the last run (none before the
    first), and the values of its directives at the last run. -/
structure ClassEl where
  ns : Ns
  attr : Option String := none
  cache : Option (Option String) := none
  prev : List (String × Bool) := []
deriving Repr, DecidableEq

/-- Add or remove the class of each directive whose condition is not what it was
    (class.update: "the class MUST be added or removed accordingly"). -/
def toggleChanged (prev dirs : List (String × Bool)) (attr : Option String) : Option String :=
  dirs.foldl (fun a d => if (lastValue d.1 prev).getD false = d.2 then a else toggle a d.1 d.2) attr

/-- One run of the effect that applies the class of an element (sec-class-directive-runtime), with
    the class value `value` (ToClassAttribute(ToClassValue(...)), or none), the scoping class
    `hash` and the values `dirs` of the directives: the whole attribute is written when the class
    value is not that of the last run, and otherwise the changed directives are toggled. -/
def setClass (el : ClassEl) (value hash : Option String) (dirs : List (String × Bool)) : ClassEl :=
  if el.cache = some value then { el with attr := toggleChanged el.prev dirs el.attr, prev := dirs }
  else { el with
    attr := match toClass value hash dirs with
      | none => none
      | some s => written el.ns (writeOf el.ns) el.attr s
    cache := some value
    prev := dirs }

/-- The element after a sequence of runs, from its creation in the namespace `ns`
    (sec-class-directive-runtime, class.update). -/
def runs (ns : Ns) (hash : Option String) (us : List (Option String × List (String × Bool))) : ClassEl :=
  us.foldl (fun el u => setClass el u.1 hash u.2) { ns := ns }

/-! ## Correctness -/

theorem writes (ns : Ns) (a : Option String) (s : String) : written ns (writeOf ns) a s = some s := by
  cases ns <;> rfl

theorem mem_joinWords {w : List Char} (hw : w ≠ []) : ∀ ws : List (List Char), (∀ v ∈ ws, NoWs v) →
    (w ∈ segs (joinWords ws) [] ↔ w ∈ ws)
  | [], _ => by simp [joinWords, segs, hw]
  | [v], h => by
    rw [joinWords, segs_noWs v [] (h v List.mem_cons_self)]; simp
  | v :: u :: ws, h => by
    rw [joinWords, segs_append (by decide), segs_noWs v [] (h v List.mem_cons_self), List.mem_append,
      mem_joinWords hw (u :: ws) (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

theorem mem_joined {ts : List String} (h : ∀ t ∈ ts, ValidName t) (n : String) :
    n ∈ classTokens (String.ofList (joinWords (ts.map String.toList))) ↔ n ∈ ts := by
  rw [mem_classTokens, String.toList_ofList]
  have hv : ∀ v ∈ ts.map String.toList, NoWs v := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    exact (h t ht).2
  constructor
  · rintro ⟨h0, h1⟩
    obtain ⟨t, ht, he⟩ := List.mem_map.mp ((mem_joinWords h0 _ hv).mp h1)
    rwa [← toList_inj'.mp he]
  · intro hn
    exact ⟨(h n hn).1, (mem_joinWords (h n hn).1 _ hv).mpr (List.mem_map.mpr ⟨n, hn, rfl⟩)⟩

theorem valid_attrTokens {a : Option String} {n : String} (h : n ∈ attrTokens a) : ValidName n := by
  cases a with
  | none => cases h
  | some s => exact valid_of_token h

/-- Toggling a class changes the membership of that class only. -/
theorem mem_toggle {a : Option String} {m : String} {on : Bool} (hm : ValidName m) (n : String) :
    n ∈ attrTokens (toggle a m on) ↔ if m = n then on = true else n ∈ attrTokens a := by
  unfold toggle
  dsimp only
  split
  · rename_i h
    by_cases hn : m = n
    · subst hn; rw [ite_eq_left rfl, ← h]; simp
    · rw [ite_eq_right hn]
  · split
    · rename_i h h1
      simp only [attrTokens, Option.elim_some]
      rw [mem_joined]
      · subst h1
        by_cases hn : m = n
        · subst hn; simp
        · simp [hn, Ne.symm hn]
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact valid_attrTokens ht
        · cases List.mem_singleton.mp ht; exact hm
    · rename_i h h1
      have h1 : on = false := by simpa using h1
      subst h1
      simp only [attrTokens, Option.elim_some]
      rw [mem_joined]
      · by_cases hn : m = n
        · subst hn; simp
        · simp [hn, Ne.symm hn]
      · intro t ht
        exact valid_attrTokens (List.mem_filter.mp ht).1

theorem mem_toggleChanged (prev : List (String × Bool)) (n : String) :
    ∀ (ds : List (String × Bool)) (a : Option String), (∀ d ∈ ds, ValidName d.1) →
      (∀ b, (lastValue n prev).getD false = b → lastValue n ds ≠ none → (n ∈ attrTokens a ↔ b = true)) →
      (ds.map (·.1)).Nodup →
      (n ∈ attrTokens (toggleChanged prev ds a) ↔ match lastValue n ds with
        | some b => b = true
        | none => n ∈ attrTokens a)
  | [], a, _, _, _ => by simp [toggleChanged, lastValue]
  | (m, on) :: ds, a, hv, ha, hd => by
    rw [List.map_cons, List.nodup_cons] at hd
    have hvm := hv (m, on) List.mem_cons_self
    have hnone : m = n → lastValue n ds = none := by
      rintro rfl
      cases hl : lastValue m ds with
      | none => rfl
      | some _ => exact absurd ((lastValue_isSome m ds).mp (by simp [hl])) hd.1
    have hstep : toggleChanged prev ((m, on) :: ds) a =
        toggleChanged prev ds (if (lastValue m prev).getD false = on then a else toggle a m on) := rfl
    rw [hstep]
    by_cases hmn : m = n
    · subst hmn
      have hl := hnone rfl
      have hall : lastValue m ((m, on) :: ds) = some on := by simp [lastValue, hl]
      have := mem_toggleChanged prev m ds (if (lastValue m prev).getD false = on then a else toggle a m on)
        (fun d h => hv d (List.mem_cons_of_mem _ h)) (fun _ _ h => absurd hl h) hd.2
      rw [this, hl, hall]
      by_cases h : (lastValue m prev).getD false = on
      · rw [ite_eq_left h]
        exact ha on h (by rw [hall]; simp)
      · rw [ite_eq_right h, mem_toggle hvm]; simp
    · have hall : lastValue n ((m, on) :: ds) = lastValue n ds := by
        simp [lastValue, hmn]
      have hsame : n ∈ attrTokens (if (lastValue m prev).getD false = on then a else toggle a m on) ↔
          n ∈ attrTokens a := by
        split
        · exact Iff.rfl
        · rw [mem_toggle hvm]; simp [hmn]
      have := mem_toggleChanged prev n ds (if (lastValue m prev).getD false = on then a else toggle a m on)
        (fun d h => hv d (List.mem_cons_of_mem _ h))
        (fun b h h' => hsame.trans (ha b h (by rw [hall]; exact h'))) hd.2
      rw [this, hall]
      cases lastValue n ds with
      | some b => rfl
      | none => exact hsame

/-- The class of the element is what the class value `value`, the scoping class and the directive
    values `dirs` ask for: the invariant of the runs (class.update). -/
structure Good (el : ClassEl) (value hash : Option String) (dirs : List (String × Bool)) : Prop where
  cache : el.cache = some value
  prev : el.prev = dirs
  tokens : ∀ n, n ∈ attrTokens el.attr ↔ n ∈ tokenSet value hash dirs

/-- One run brings the element to the current values, from its creation or from any earlier values
    of the same directives. -/
theorem setClass_good {el : ClassEl} {value hash : Option String} {dirs : List (String × Bool)}
    (hd : (dirs.map (·.1)).Nodup) (hv : ∀ d ∈ dirs, ValidName d.1) (hh : ∀ h ∈ hash, ValidName h)
    (hp : el.cache = none ∨ ∃ v ds, Good el v hash ds ∧ ds.map (·.1) = dirs.map (·.1)) :
    Good (setClass el value hash dirs) value hash dirs := by
  unfold setClass
  split
  · rename_i hc
    obtain ⟨v, ds, hg, hn⟩ : ∃ v ds, Good el v hash ds ∧ ds.map (·.1) = dirs.map (·.1) := by
      rcases hp with h | h
      · rw [h] at hc; cases hc
      · exact h
    have hvv : v = value := by have := hg.cache; rw [hc] at this; cases this; rfl
    subst hvv
    refine ⟨hc, rfl, fun n => ?_⟩
    have hsome : (lastValue n ds).isSome ↔ (lastValue n dirs).isSome := by
      rw [lastValue_isSome, lastValue_isSome, hn]
    show n ∈ attrTokens (toggleChanged el.prev dirs el.attr) ↔ _
    rw [hg.prev, mem_toggleChanged ds n dirs el.attr hv ?_ hd, mem_tokenSet]
    · cases hl : lastValue n dirs with
      | some b => rfl
      | none =>
        have hl' : lastValue n ds = none := by
          cases h : lastValue n ds with
          | none => rfl
          | some _ => rw [h, hl] at hsome; simp at hsome
        simp only
        rw [hg.tokens, mem_tokenSet, hl']
    · intro b hb hne
      rw [hg.tokens, mem_tokenSet]
      cases h : lastValue n ds with
      | none =>
        rw [h] at hsome
        cases hl : lastValue n dirs with
        | none => exact absurd hl hne
        | some _ => rw [hl] at hsome; simp at hsome
      | some b' => rw [h] at hb; cases hb; rfl
  · refine ⟨rfl, rfl, fun n => ?_⟩
    rw [← mem_toClass hv hh]
    show n ∈ attrTokens (match toClass value hash dirs with
      | none => none
      | some s => written el.ns (writeOf el.ns) el.attr s) ↔ _
    cases toClass value hash dirs with
    | none => rfl
    | some s => simp only [writes]

/-- **class.update, class.set**: after any sequence of runs of the effect, with any changes of the
    class value and of the conditions between them, the tokens of the `class` content attribute are
    those of ClassTokenSet for the current values (`u`), whether the last run wrote the attribute or
    only toggled classes. -/
theorem run_tokens (ns : Ns) {hash : Option String} (hh : ∀ h ∈ hash, ValidName h) {names : List String}
    (hd : names.Nodup) (hv : ∀ n ∈ names, ValidName n)
    (us : List (Option String × List (String × Bool))) (u : Option String × List (String × Bool))
    (hn : ∀ w ∈ us ++ [u], w.2.map (·.1) = names) :
    Good (runs ns hash (us ++ [u])) u.1 hash u.2 := by
  have step : ∀ (el : ClassEl) (w : Option String × List (String × Bool)), w.2.map (·.1) = names →
      (el.cache = none ∨ ∃ v ds, Good el v hash ds ∧ ds.map (·.1) = names) →
      Good (setClass el w.1 hash w.2) w.1 hash w.2 := by
    intro el w hw h
    refine setClass_good (by rw [hw]; exact hd) (fun d hd' => hv d.1 ?_) hh (by rw [hw]; exact h)
    rw [← hw]; exact List.mem_map.mpr ⟨d, hd', rfl⟩
  have : ∀ (us : List (Option String × List (String × Bool))) el, (∀ w ∈ us, w.2.map (·.1) = names) →
      (el.cache = none ∨ ∃ v ds, Good el v hash ds ∧ ds.map (·.1) = names) →
      ((us.foldl (fun el u => setClass el u.1 hash u.2) el).cache = none ∨
        ∃ v ds, Good (us.foldl (fun el u => setClass el u.1 hash u.2) el) v hash ds ∧ ds.map (·.1) = names) := by
    intro us
    induction us with
    | nil => intro el _ h; exact h
    | cons w us ih =>
      intro el hw h
      have h1 := hw w List.mem_cons_self
      exact ih _ (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (.inr ⟨_, _, step el w h1 h, h1⟩)
  unfold runs
  rw [List.foldl_append]
  exact step _ u (hn u (by simp)) (this us _ (fun w hw => hn w (List.mem_append_left _ hw)) (.inl rfl))

/-- **class.svg**: a run changes the `class` content attribute of an element in the same way in
    every namespace, from every state (the class is written through the attribute where `className`
    does not set it). -/
theorem setClass_ns (el : ClassEl) (ns : Ns) (value hash : Option String) (dirs : List (String × Bool)) :
    setClass { el with ns := ns } value hash dirs = { setClass el value hash dirs with ns := ns } := by
  unfold setClass
  dsimp only
  split
  · rfl
  · cases toClass value hash dirs with
    | none => rfl
    | some s => simp only [writes]

/-! ## Whether there is an attribute after mounting -/

/-- Every white space code point of the String follows one that is not white space: no white space at
    the start (`prev`: the code point before is white space, or there is none), and none twice. -/
def tight : Bool → List Char → Bool
  | _, [] => true
  | prev, c :: cs => if isAsciiWs c then !prev && tight true cs else tight false cs

theorem tight_mono : ∀ (cs : List Char), tight true cs = true → tight false cs = true
  | [], _ => rfl
  | c :: cs, h => by
    unfold tight at *
    split at h
    · simp at h
    · rename_i hc; rw [ite_eq_right hc]; exact h

theorem tight_word : ∀ (w cs : List Char) (p : Bool), NoWs w → w ≠ [] →
    tight p (w ++ cs) = tight false cs
  | [], _, _, _, h => absurd rfl h
  | c :: w, cs, p, h, _ => by
    have hc : isAsciiWs c = false := h c List.mem_cons_self
    simp only [List.cons_append, tight, hc, Bool.false_eq_true, ite_false]
    cases w with
    | nil => rfl
    | cons d w => exact tight_word (d :: w) cs false (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by simp)

theorem tight_cut (n : List Char) : ∀ (cs cur : List Char), NoWs cur →
    tight true (cur.reverse ++ cs) = true → tight true (cutWord n cs cur) = true
  | [], cur, _, h => by
    unfold cutWord
    split
    · rfl
    · simpa using h
  | c :: cs, cur, hc, h => by
    have h0 : NoWs [] := fun _ h => by cases h
    unfold cutWord
    by_cases hs : isAsciiWs c = true
    · rw [ite_eq_left hs]
      have hne : cur.reverse ≠ [] := by
        intro h'
        rw [h'] at h
        simp [tight, hs] at h
      have hr : NoWs cur.reverse := fun c h => hc c (by simpa using h)
      rw [tight_word _ _ _ hr hne] at h
      have h' : tight true cs = true := by simpa [tight, hs] using h
      have ih := tight_cut n cs [] h0 (by simpa using h')
      split
      · exact ih
      · rw [tight_word _ _ _ hr hne]
        simpa [tight, hs] using ih
    · rw [ite_eq_right hs]
      refine tight_cut n cs (c :: cur) (fun x hx => ?_) (by simpa using h)
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa using hs
      · exact hc x hx

/-- A String without white space at its start and without tokens is empty. -/
theorem empty_of_tight {s : List Char} (h : tight true s = true) (ht : ∀ w ∈ segs s [], w = []) : s = [] := by
  cases s with
  | nil => rfl
  | cons c cs =>
    exfalso
    unfold tight at h
    split at h
    · simp at h
    · rename_i hc
      unfold segs at ht
      rw [ite_eq_right hc] at ht
      have : ∀ (cs cur : List Char), ∃ w ∈ segs cs cur, ∃ v, w = cur.reverse ++ v := by
        intro cs
        induction cs with
        | nil => intro cur; exact ⟨_, List.mem_singleton.mpr rfl, [], by simp⟩
        | cons d cs ih =>
          intro cur
          unfold segs
          split
          · exact ⟨_, List.mem_cons_self, [], by simp⟩
          · obtain ⟨w, hw, v, hv⟩ := ih (d :: cur)
            exact ⟨w, hw, d :: v, by simp [hv]⟩
      obtain ⟨w, hw, v, hv⟩ := this cs [c]
      have := ht w hw
      rw [this] at hv
      simp at hv

/-- **class.no-attribute, the String**: when the base has no ASCII white space, the String that a
    write computes is empty, so that there is no attribute, exactly when ClassTokenSet is empty. -/
theorem toClass_none {base hash : Option String} {ds : List (String × Bool)}
    (hd : (ds.map (·.1)).Nodup) (hv : ∀ d ∈ ds, ValidName d.1) (hh : ∀ h ∈ hash, ValidName h)
    (hb : ∀ s ∈ base, NoWs s.toList) : toClass base hash ds = none ↔ tokenSet base hash ds = [] := by
  constructor
  · intro h
    rw [List.eq_nil_iff_forall_not_mem]
    intro n hn
    rw [← mem_toClass hv hh, h] at hn
    cases hn
  · intro h
    have hoff : ∀ d ∈ ds, d.2 = false := by
      rintro ⟨n, b⟩ hm
      cases b with
      | false => rfl
      | true =>
        have : n ∈ tokenSet base hash ds := by
          rw [mem_tokenSet, lastValue_of_mem hd hm]
        rw [h] at this; cases this
    have hstart : tight true (withHash base hash) = true := by
      have word : ∀ (w : List Char), NoWs w → tight true w = true := by
        intro w hw
        cases w with
        | nil => rfl
        | cons c w => have := tight_word (c :: w) [] true hw (by simp); simpa [tight] using this
      have hbase : NoWs (base.elim [] String.toList) := by
        cases base with
        | none => exact fun _ h => by cases h
        | some s => exact hb s rfl
      unfold withHash
      cases hash with
      | none => exact word _ hbase
      | some hs =>
        have h' := (hh hs rfl).2
        simp only
        unfold addWord
        split
        · exact word _ h'
        · rename_i hne
          rw [tight_word _ _ _ hbase (by simpa using hne)]
          show (if isAsciiWs ' ' = true then _ else _) = true
          rw [ite_eq_left (by decide)]
          simpa using word _ h'
    have hfold : ∀ (ds : List (String × Bool)) (s : List Char), (∀ d ∈ ds, d.2 = false) →
        tight true s = true → tight true (ds.foldl wordStep s) = true := by
      intro ds
      induction ds with
      | nil => intro s _ h; exact h
      | cons d ds ih =>
        intro s ho hs
        refine ih _ (fun e he => ho e (List.mem_cons_of_mem _ he)) ?_
        unfold wordStep
        rw [ho d List.mem_cons_self]
        exact tight_cut _ s [] (fun _ h => by cases h) (by simpa using hs)
    have he : ds.foldl wordStep (withHash base hash) = [] := by
      refine empty_of_tight (hfold ds _ hoff hstart) (fun w hw => Classical.byContradiction fun h0 => ?_)
      have hn : String.ofList w ∈ tokenSet base hash ds := by
        rw [← mem_toClass hv hh]
        unfold toClass attrTokens
        dsimp only
        split
        · rename_i h'
          have h' : ds.foldl wordStep (withHash base hash) = [] := by simpa using h'
          rw [h'] at hw
          exact absurd (by simpa [segs] using hw) h0
        · simp only [Option.elim]
          rw [mem_classTokens]
          simpa using ⟨h0, hw⟩
      rw [h] at hn; cases hn
    unfold toClass
    rw [he]
    rfl

/-- **class.no-attribute**: after the first run on an element that has just been created, the element
    has no `class` attribute exactly when ClassTokenSet is empty, for a base without ASCII white
    space (with white space it is implementation-defined whether an attribute of white space
    remains; the class list is empty in any case, by `run_tokens`). -/
theorem mount_attribute (ns : Ns) {value hash : Option String} {ds : List (String × Bool)}
    (hd : (ds.map (·.1)).Nodup) (hv : ∀ d ∈ ds, ValidName d.1) (hh : ∀ h ∈ hash, ValidName h)
    (hb : ∀ s ∈ value, NoWs s.toList) :
    (setClass { ns := ns } value hash ds).attr = none ↔ tokenSet value hash ds = [] := by
  rw [← toClass_none hd hv hh hb]
  unfold setClass
  rw [ite_eq_right (by simp)]
  dsimp only
  cases toClass value hash ds with
  | none => simp
  | some s => simp [writes]

end SvelteRender.Pkg14ElementDirectives03
