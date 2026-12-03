/-
  Annex D.8 (SvelteStyle): the possible renders of a template (sec-css-analysis-template,
  sec-styling-terms): the element instances that a component instance can create for its template,
  for every value of its expressions and every choice of its blocks, and the documents they can be
  part of. JavaScript is a parameter (`AttrOracle`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Sheet

namespace SvelteStyle

/-- The JavaScript side of attribute values: the String values that an expression of an attribute
    value can have at runtime. A parameter of the semantics, not an assumption about JavaScript
    (sec-annex-d-core-javascript, sec-attribute-runtime-client). -/
structure AttrOracle where
  val : GExpr → String → Prop

/-- The String value of the chunks of an attribute value: the concatenation of its texts and of
    values of its expressions (sec-attribute-runtime-client). -/
inductive ChunksVal (O : AttrOracle) : List Chunk → String → Prop where
  | nil : ChunksVal O [] ""
  | text {s : String} {cs : List Chunk} {w : String} :
      ChunksVal O cs w → ChunksVal O (.text s :: cs) (s ++ w)
  | expr {g : GExpr} {rt : String} {cs : List Chunk} {v w : String} :
      O.val g v → ChunksVal O cs w → ChunksVal O (.expr g rt :: cs) (v ++ w)

/-- The String value of an attribute: `""` for an attribute without a value (a boolean attribute),
    its text, or a value of its chunks (sec-attribute-runtime-client). -/
def AValOK (O : AttrOracle) : AVal → String → Prop
  | .none, w => w = ""
  | .text s, w => w = s
  | .chunks cs, w => ChunksVal O cs w

/-- The value of the first attribute named `n` (ASCII case-insensitively) of a list
    (sec-attributes, sec-attributemightmatch). -/
def firstAttr (n : String) : List Attr → Option AVal
  | [] => none
  | .attr k v :: as => if ciEq k n then some v else firstAttr n as
  | _ :: as => firstAttr n as

/-- The attributes `d` of an element instance of an element whose attributes are `as`: every
    attribute of the instance has a value of the first attribute of the template with its name
    (sec-attribute-runtime-client, sec-styling-terms). -/
def AttrsOK (O : AttrOracle) (as : List Attr) (d : List (String × String)) : Prop :=
  ∀ n w, ((d.find? fun (k, _) => ciEq k n).map (·.2)) = some w →
    ∃ v, firstAttr n as = some v ∧ AValOK O v w

/-- What a render target is: a node with its context; the nodes `ns` of fragment `fi` of `owner`
    from index `j`; or one or more iterations of the body `b` of the each block `n`
    (sec-css-analysis-template). -/
inductive RTarget where
  | node (c : List TFrame) (m : Node)
  | frag (owner : Node) (fi : Nat) (c : List TFrame) (j : Nat) (ns : List Node)
  | iter (c : List TFrame) (n : Node) (b : List Node)

/-- The possible renders of the template (sec-css-analysis-template): the element trees that a
    node or a fragment can produce at its level. An element produces one element instance, whose
    source is the element with its context, whose attributes are allowed by `AttrsOK`, and which
    may or may not bear the scope; a `svelte:element` produces nothing or an element instance with
    any name; an if, await or key block produces one of its fragments, or nothing if a fragment is
    absent; an each block produces its `{:else}` fragment (or nothing without one) or one or more
    iterations of its body; text produces no element. Components, `{@html ...}` tags and the
    special elements are not part of this semantics (sec-annex-d-style-simplifications). -/
inductive Rend (O : AttrOracle) : RTarget → List (Tree TRef) → Prop where
  | el {c : List TFrame} {id : Nat} {tag : String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts : List (Tree TRef)} (b : Bool) :
      AttrsOK O as d → Rend O (.frag (.el id tag as k) 0 c 0 k) ts →
      Rend O (.node c (.el id tag as k))
        [.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := b } ts]
  | dynNone {c : List TFrame} {id : Nat} {rt : Option String} {as : List Attr} {k : List Node} :
      Rend O (.node c (.dyn id rt as k)) []
  | dyn {c : List TFrame} {id : Nat} {rt : Option String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts : List (Tree TRef)} (tag : String) (b : Bool) :
      AttrsOK O as d → Rend O (.frag (.dyn id rt as k) 0 c 0 k) ts →
      Rend O (.node c (.dyn id rt as k))
        [.mk { tag, attrs := d, src := some ⟨.dyn id rt as k, c⟩, bears := b } ts]
  | condNone {c : List TFrame} {fs : List (Option (List Node))} {pk : Nat} :
      none ∈ fs → Rend O (.node c (.cond fs pk)) []
  | cond {c : List TFrame} {fs : List (Option (List Node))} {pk i : Nat} {f : List Node}
      {ts : List (Tree TRef)} :
      fs[i]? = some (some f) → Rend O (.frag (.cond fs pk) i c 0 f) ts →
      Rend O (.node c (.cond fs pk)) ts
  | eachNone {c : List TFrame} {b : List Node} {pk : Nat} :
      Rend O (.node c (.each b none pk)) []
  | eachAlt {c : List TFrame} {b a : List Node} {pk : Nat} {ts : List (Tree TRef)} :
      Rend O (.frag (.each b (some a) pk) 1 c 0 a) ts → Rend O (.node c (.each b (some a) pk)) ts
  | eachIter {c : List TFrame} {b : List Node} {a : Option (List Node)} {pk : Nat}
      {ts : List (Tree TRef)} :
      Rend O (.iter c (.each b a pk) b) ts → Rend O (.node c (.each b a pk)) ts
  | iterOne {c : List TFrame} {n : Node} {b : List Node} {ts : List (Tree TRef)} :
      Rend O (.frag n 0 c 0 b) ts → Rend O (.iter c n b) ts
  | iterMore {c : List TFrame} {n : Node} {b : List Node} {ts ts' : List (Tree TRef)} :
      Rend O (.frag n 0 c 0 b) ts → Rend O (.iter c n b) ts' → Rend O (.iter c n b) (ts ++ ts')
  | text {c : List TFrame} : Rend O (.node c .text) []
  | nil {o : Node} {fi : Nat} {c : List TFrame} {j : Nat} : Rend O (.frag o fi c j []) []
  | cons {o : Node} {fi : Nat} {c : List TFrame} {j : Nat} {m : Node} {ms : List Node}
      {ts1 ts2 : List (Tree TRef)} :
      Rend O (.node (⟨o, fi, j⟩ :: c) m) ts1 → Rend O (.frag o fi c (j + 1) ms) ts2 →
      Rend O (.frag o fi c j (m :: ms)) (ts1 ++ ts2)

/-- The possible renders of a template: the element trees of its root fragment
    (sec-css-analysis-template, sec-styling-terms). -/
def Renders (O : AttrOracle) (t : List Node) (F : List (Tree TRef)) : Prop :=
  Rend O (.frag (.root t) 0 [] 0 t) F

/-- The possible values of the chunks of every attribute of `as` over-approximate their values
    for every test that AttributeMightMatch performs (sec-possibleattributevalues,
    sec-attributemightmatch step 1.j): if a value of the chunks satisfies a test, so does some
    value of PossibleAttributeValues. This is a property of PossibleAttributeValues and the oracle
    together, not a hypothesis on JavaScript alone, and it is false for some templates under an
    oracle faithful to ECMAScript (`<p class="y {a ? 'x' : 'z'}">` with `[class="y x"]`, and
    `title={0 && "x"}` with `[title="0"]`, sec-annex-d-style-not-proved). `pavSound_single`
    derives it from `GatherSound`, a hypothesis on the oracle, when every value with an expression
    is a single expression. -/
def PAVSound (O : AttrOracle) (as : List Attr) : Prop :=
  ∀ n cs, Attr.attr n (.chunks cs) ∈ as → ∀ w, ChunksVal O cs w →
    ∀ m e ci, testAttribute m e ci w = true →
      match possibleValues (ciEq n "class") cs with
      | none => True
      | some vs => vs.any (testAttribute m e ci) = true

/-- Gather over-approximates the values of the expression `g` (Gather,
    sec-possibleattributevalues): every String value that the oracle gives `g` is one of the
    possible values Gather computes, when they are known. A hypothesis on the oracle, the
    JavaScript parameter of the semantics (sec-annex-d-core-javascript). An oracle faithful to
    ECMAScript satisfies it for literals, conditional expressions, `||`, `??` and expressions that
    Gather does not know, but not for every `a && b`: `0 && "x"` has the value `"0"`, which Gather
    step 3.a omits (sec-annex-d-style-not-proved). -/
def GatherSound (O : AttrOracle) (isClass : Bool) (g : GExpr) : Prop :=
  ∀ vs v, gather isClass false g = some vs → O.val g v → v ∈ vs

/-- PossibleAttributeValues over-approximates the values of an attribute whose value is a single
    expression (sec-possibleattributevalues), when Gather over-approximates the values of the
    expression: `PAVSound` follows from `GatherSound` for such attributes. -/
theorem pavSound_single (O : AttrOracle) (as : List Attr)
    (h : ∀ n cs, Attr.attr n (.chunks cs) ∈ as →
      ∃ g rt, cs = [.expr g rt] ∧ GatherSound O (ciEq n "class") g) :
    PAVSound O as := by
  intro n cs hm w hw m e ci ht
  obtain ⟨g, rt, rfl, hg⟩ := h n cs hm
  cases hw with
  | expr hv hw' =>
    cases hw'
    rename_i v
    simp only [String.append_empty] at ht
    rcases hpv : possibleValues (ciEq n "class") [.expr g rt] with _ | ws
    · trivial
    · simp only [List.any_eq_true]
      refine ⟨v, ?_, ht⟩
      cases hga : gather (ciEq n "class") false g with
      | none => simp [possibleValues, chunkValues, hga] at hpv
      | some vs =>
        have hvs : v ∈ vs.eraseDups := List.mem_eraseDups.mpr (hg vs v hga hv)
        simp only [possibleValues, List.foldl_cons, List.foldl_nil, chunkValues, hga,
          Option.map_some, pavStep, List.isEmpty_nil, Bool.not_true, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, List.nil_append] at hpv
        split at hpv
        all_goals
          simp at hpv
          obtain ⟨a, b, ⟨_, rfl, rfl⟩, rfl⟩ := hpv
          cases hend : endsWs v <;> simp [hvs, hend]

end SvelteStyle
