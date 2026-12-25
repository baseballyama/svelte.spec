/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-03": the hypotheses of the theorems are
  satisfiable, and the conclusions are not empty (sec-annex-d-lean-checking). The examples use the
  configuration of the command, with a `ToString` that the kernel can evaluate.
-/
import SvelteElements.Pkg22CustomRenderers03Command

namespace SvelteElements.Pkg22CustomRenderers03.Examples

open SvelteCore SvelteRender SvelteElements
open SvelteRender.Tiny (TV)
open SvelteElements.Pkg22CustomRenderers03 SvelteElements.Pkg22CustomRenderers03.Cmd

def sp : Span := ⟨0, 1⟩
def js (s : String) : Js := { kind := .expression, span := sp, text := s }

/-- `name={e}`. -/
def aExpr (name e : String) : Attribute := { name, nameSpan := sp, value := .expression (js e) false sp, span := sp }
/-- `name="s"`. -/
def aText (name s : String) : Attribute := { name, nameSpan := sp, value := .chunks .double [.text s s sp], span := sp }
/-- `name`. -/
def aBare (name : String) : Attribute := { name, nameSpan := sp, value := .boolean, span := sp }
/-- `name="s{e}"`. -/
def aMix (name s e : String) : Attribute :=
  { name, nameSpan := sp, value := .chunks .double [.text s s sp, .expression (js e) sp], span := sp }

def el (form : ElementForm) (name : String) (items : List AttrItem) (children : List Node) : Node :=
  .element { form, name, nameSpan := sp, attributes := items, children, ending := .endTag, span := sp }

/-- The items of `<Box Title={v} b="t" c mix="a{v}" style="" {...o}>`. -/
def exItems : List AttrItem :=
  [.attribute (aExpr "Title" "v"), .attribute (aText "b" "t"), .attribute (aBare "c"),
   .attribute (aMix "mix" "a" "v"), .attribute (aText "style" ""), .spread (js "o") sp]

/-- `<Box …><!--k--></Box>{#if v}<my-el></my-el>{/if}<svelte:element this={t}></svelte:element>`. -/
def exNodes : List Node :=
  [el .regular "Box" exItems [.comment ⟨"k", sp⟩],
   .ifBlock { branches := [{ test := js "v", body := [el .regular "my-el" [] []], span := sp }],
              alternate := none, span := sp },
   el (.special .element) "svelte:element" [.attribute (aExpr "this" "t")] []]

/-- The String of the values of the examples in a mixed value; empty for null and undefined. -/
def txt : TV → String
  | .str s => s
  | .bool true => "true"
  | .bool false => "false"
  | .num n => toString n
  | .null | .undef => ""
  | _ => "object"

/-- The configuration of the examples, with and without `preserveComments`. -/
def exWith (pc : Bool) : Cfg TV :=
  { tiny [] pc false with
    C := { Tiny.ctx with string? := fun | .str s => some s | _ => none, text := fun v => .ok (txt v) } }
def exCfg : Cfg TV := exWith true

/-- Three steps: `v` changes and becomes null, the property `Data` becomes null and is gone, `t` changes
    once. -/
def s1 : EScope TV := scOf [("v", .bool false), ("o", .obj [("Data", .arr [.num 1])]), ("t", .str "Foo")]
def s2 : EScope TV := scOf [("v", .num 7), ("o", .obj [("Data", .null)]), ("t", .str "Bar")]
def s3 : EScope TV := scOf [("v", .null), ("o", .obj []), ("t", .str "Bar")]

/-- A successful computation, from a decidable fact about its result. -/
theorem ok_of {α β : Type} {f : α → β} {b : β} {x : R TV α} (h : x.toOption.map f = some b) :
    ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, Option.some.inj h⟩

/-- A creation as text. -/
def showKind : NewKind → String
  | .fragment => "fragment"
  | .element n => "<" ++ n ++ ">"
  | .text s => "text " ++ s
  | .comment d => "comment " ++ d

/-- A call as text. -/
def showCall : Call TV → List String
  | .create true k => ["marker " ++ showKind k]
  | .create false k => [showKind k]
  | .setAttr x k v => ["set " ++ toString x ++ " " ++ k ++ " " ++ txt v]
  | .remAttr x k => ["rem " ++ toString x ++ " " ++ k]
  | .remove x => ["remove " ++ toString x]
  | _ => []

/-- The hypotheses `hst`, `hsc` and `he` hold: the steps of the example have trees, whose creations are
    these; the comment is there because `preserveComments` is true. -/
theorem ex_steps : ∃ t1 t2 t3, Steps exCfg 40 exNodes [s1, s2, s3] [t1, t2, t3] ∧
    (kindsL t1).map showKind = ["<Box>", "comment k", "<Foo>"] ∧
    (kindsL t2).map showKind = ["<Box>", "comment k", "<my-el>", "<Bar>"] := by
  obtain ⟨t1, h1, e1⟩ := ok_of (x := evRoot exCfg 40 exNodes s1) (f := fun t => (kindsL t).map showKind)
    (b := ["<Box>", "comment k", "<Foo>"]) (by decide +kernel)
  obtain ⟨t2, h2, e2⟩ := ok_of (x := evRoot exCfg 40 exNodes s2) (f := fun t => (kindsL t).map showKind)
    (b := ["<Box>", "comment k", "<my-el>", "<Bar>"]) (by decide +kernel)
  obtain ⟨t3, h3, _⟩ := ok_of (x := evRoot exCfg 40 exNodes s3) (f := fun t => (kindsL t).map showKind)
    (b := ["<Box>", "comment k", "<Bar>"]) (by decide +kernel)
  refine ⟨t1, t2, t3, ⟨by simp [h1, h2, h3], ?_⟩, e1, e2⟩
  intro sc hsc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsc
  rcases hsc with rfl | rfl | rfl <;> exact scOf_val _

/-- Without `preserveComments`, the comment is not created. -/
example : ((evRoot (exWith false) 40 exNodes s1).toOption.map fun t => (kindsL t).map showKind) =
    some ["<Box>", "<Foo>"] := by decide +kernel

/-- The calls of the three steps: values that are not Strings are passed as they are (`txt` is only
    their text here), names keep their case; `false` is set, a null property and a null value are
    removed; a changed tag gives a new element. -/
example : (do
    let t1 ← (evRoot exCfg 40 exNodes s1).toOption
    let t2 ← (evRoot exCfg 40 exNodes s2).toOption
    let t3 ← (evRoot exCfg 40 exNodes s3).toOption
    let a := updL exCfg 0 [] t1 1
    let b := updL exCfg 0 a.lay t2 a.len
    let c := updL exCfg 0 b.lay t3 b.len
    pure ((a.calls.flatMap showCall), (b.calls.flatMap showCall), (c.calls.flatMap showCall))) =
  some (["<Box>", "set 1 Title false", "set 1 b t", "set 1 c ", "set 1 mix afalse", "set 1 style ",
      "set 1 Data object", "comment k", "marker comment ", "<Foo>", "marker comment "],
    ["set 1 Title 7", "set 1 mix a7", "rem 1 Data", "<my-el>", "<Bar>", "remove 4"],
    ["rem 1 Title", "set 1 mix a", "remove 6"]) := by decide +kernel

/-- The store with the fragment 0 is a state before a mount (hypotheses `h0`, `hk`, `hl`, `hc`, `hf`). -/
theorem ex_target : Mounted exCfg (Store.empty.alloc 0 .fragment) 0 ⟨.fragment, [], none⟩ [] [] 1 :=
  mounted_target exCfg (r := ⟨.fragment, [], none⟩) (by simp [Store.alloc]) (.inr rfl) (Nat.lt_succ_self 0)
    (by simp) (fun y hy => by simp [Store.alloc, Store.empty, show y ≠ 0 by omega])

/-- A state after a mount of the example is `Mounted` too, with trees. -/
example : ∃ st lay len, Mounted exCfg st 0 ⟨.fragment, [], none⟩ [] lay len ∧ lay ≠ [] := by
  obtain ⟨t1, t2, t3, hs, h1, _⟩ := ex_steps
  have hw : WfL t1 := by
    obtain ⟨sc, h2, h3⟩ := steps_mem exCfg hs List.mem_cons_self
    exact ev_keyed exCfg 40 exNodes sc t1 h2 h3
  obtain ⟨st, _, h⟩ := step_ref exCfg (tiny_same [] true false) ex_target t1 hw
  refine ⟨st, _, _, h, fun he => ?_⟩
  have := erase_updL exCfg t1 0 [] 1
  rw [he] at this
  simp only [eraseL] at this
  rw [← this] at h1; cases h1

/-- The hypotheses of `dyn_fragment` hold for the update from `s1` to `s2`, in which the tag of the
    `svelte:element` changes: it is an `Update`, the root is a `Level`, and `body` has the element. -/
example : ∃ st lay len t2, Update exCfg exNodes st 0 len ⟨.fragment, [], none⟩ [] lay t2 ∧
    Level exCfg lay t2 lay t2 ∧ evFrag exCfg 40 (rootPart exNodes s1) = .ok (eraseL lay) ∧
    evFrag exCfg 40 (rootPart exNodes s2) = .ok t2 ∧
    (∃ e, Node.element e ∈ exNodes ∧ e.form = .special .element ∧
      (dynTag exCfg s1 e.attributes).toOption.map txt = some "Foo" ∧
      (dynTag exCfg s2 e.attributes).toOption.map txt = some "Bar") := by
  obtain ⟨t1, t2, t3, hs, _⟩ := ex_steps
  have h1 : evRoot exCfg 40 exNodes s1 = .ok t1 := (List.cons.inj hs.1).1
  have h2 : evRoot exCfg 40 exNodes s2 = .ok t2 := (List.cons.inj (List.cons.inj hs.1).2).1
  obtain ⟨st, _, h⟩ := step_ref exCfg (tiny_same [] true false) ex_target t1 (ev_keyed exCfg 40 exNodes s1 t1 (scOf_val _) h1)
  have h3 : evRoot exCfg 40 exNodes s1 = .ok (eraseL (updL exCfg 0 [] t1 1).lay) := by rw [erase_updL]; exact h1
  exact ⟨st, _, _, t2, ⟨h, ⟨40, s1, h3⟩, ⟨40, s2, h2⟩⟩, .here _ _, h3, h2, _,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, by decide +kernel, by decide +kernel⟩

/-- `<a><svelte:element this={t}><svelte:element this="x"></svelte:element></svelte:element></a>`: a
    changed tag below an element that is kept gives a new element with new content. -/
example : (do
    let nodes := [el .regular "a" [] [el (.special .element) "svelte:element" [.attribute (aExpr "this" "t")]
      [el (.special .element) "svelte:element" [.attribute (aText "this" "x")] []]]]
    let t1 ← (evRoot exCfg 40 nodes s1).toOption
    let t2 ← (evRoot exCfg 40 nodes s2).toOption
    let a := updL exCfg 0 [] t1 1
    let b := updL exCfg 0 a.lay t2 a.len
    let c := updL exCfg 0 b.lay t2 b.len
    pure ((a.calls.flatMap showCall), (b.calls.flatMap showCall), (c.calls.flatMap showCall))) =
  some (["<a>", "<Foo>", "<x>", "marker comment ", "marker comment "],
    ["<Bar>", "<x>", "marker comment ", "remove 2"], []) := by decide +kernel

/-- The hypotheses of `nullish_removed`, `changed_set` and `changed_is_new` hold for elements of the
    example. -/
example : (do
    let t1 ← (evRoot exCfg 40 exNodes s1).toOption
    let t2 ← (evRoot exCfg 40 exNodes s2).toOption
    let a := updL exCfg 0 [] t1 1
    let b := updL exCfg 0 a.lay t2 a.len
    let es := elsL b.lay
    pure (es.any (fun e => (want exCfg (before a.lay e.x) "Data").isSome && (want exCfg e.items "Data").isNone),
      es.any (fun e => (want exCfg e.items "Title").isSome && match want exCfg (before a.lay e.x) "Title" with
        | some (.bool false) => true
        | _ => false),
      es.any (fun e => e.name == "Bar" && (elsL a.lay).all fun e0 => !keyEq exCfg e0.key e.key || e0.name != e.name),
      a.lay.any fun o => t2.any fun t => compat exCfg o t)) = some (true, true, true, true) := by
  decide +kernel

/-! ## Attributes -/

theorem ex_items : ∃ items, elemItems exCfg false s1 exItems = .ok items ∧
    items.map (·.1) = ["Title", "b", "c", "mix", "style", "Data"] :=
  ok_of (by decide +kernel)

theorem ex_later (l₂ : List AttrItem) (ks : List String) (k : String)
    (h : (rawVals exCfg (spreadMode false exItems) s1 l₂).toOption.map (·.map (·.1)) = some ks) (hk : k ∉ ks) :
    NoLater exCfg false s1 exItems l₂ k := by
  obtain ⟨b, h1, h2⟩ := ok_of h
  intro b' h3
  rw [h1] at h3; cases h3
  rw [h2]; exact hk

/-- `PlainAttr` holds for the attributes `Title`, `b`, `c` and `mix` of the example: an expression, a text,
    no value, and a mixed value. -/
theorem ex_plain (a : Attribute) (l₁ l₂ : List AttrItem) (hi : exItems = l₁ ++ .attribute a :: l₂)
    (ks : List String)
    (h : (rawVals exCfg (spreadMode false exItems) s1 l₂).toOption.map (·.map (·.1)) = some ks)
    (hk : (!ks.contains a.name && a.name != "class" && a.name != "style" && keyOK a.name) = true) :
    PlainAttr exCfg false s1 exItems a := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hk
  exact ⟨⟨l₁, l₂, hi, ex_later l₂ ks a.name h (by simpa using hk.1.1.1)⟩, rfl, hk.1.1.2, hk.1.2,
    fun _ => ⟨hk.2, fun _ => rfl⟩⟩

example : PlainAttr exCfg false s1 exItems (aExpr "Title" "v") ∧ PlainAttr exCfg false s1 exItems (aText "b" "t") ∧
    PlainAttr exCfg false s1 exItems (aBare "c") ∧ PlainAttr exCfg false s1 exItems (aMix "mix" "a" "v") :=
  ⟨ex_plain _ [] _ rfl ["b", "c", "mix", "style", "Data"] (by decide +kernel) (by decide +kernel),
   ex_plain _ (exItems.take 1) _ rfl ["c", "mix", "style", "Data"] (by decide +kernel) (by decide +kernel),
   ex_plain _ (exItems.take 2) _ rfl ["mix", "style", "Data"] (by decide +kernel) (by decide +kernel),
   ex_plain _ (exItems.take 3) _ rfl ["style", "Data"] (by decide +kernel) (by decide +kernel)⟩

/-- The hypotheses of `attr_style_static` and `attr_spread` hold: the empty `style`, and the property `Data`. -/
example : NoLater exCfg false s1 exItems [.spread (js "o") sp] "style" ∧ exItems.any (isDir .style) = false ∧
    NoLater exCfg false s1 exItems [] "Data" ∧ keyOK "Data" = true :=
  ⟨ex_later _ ["Data"] _ (by decide +kernel) (by decide), rfl,
   ex_later _ [] _ (by decide +kernel) (by decide), by decide +kernel⟩

/-- The laws of the configuration hold (`SameOK`, `KeyLaw`, `StrLaw`). -/
example : SameOK exCfg ∧ KeyLaw exCfg ∧ StrLaw exCfg :=
  ⟨tiny_same [] true false, ⟨(tiny_key [] true false).symm, (tiny_key [] true false).trans⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩

end SvelteElements.Pkg22CustomRenderers03.Examples
