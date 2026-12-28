/-
  Annex D.7 (SvelteSSR), work package 00-front-25: the properties of elements (conformance.runtime.client,
  conformance.profile.hydration).

  The effects of a template also write properties that are no attributes: `value`, `checked`, `indeterminate`, `muted`, and `open`,
  which the attribute shows. The machine keeps the last value of such an effect as an attribute with a name that no attribute can
  have, because it starts with a space (`propName`). A tree with such names stands for three things:

  * the properties of each element (`propsL`): the value of the effect; without one what the HTML standard gives for the attributes
    and the content;
  * the nodes on the client (`cliL`), without these names;
  * the nodes that the server renders (`srvL`), where a property is an attribute, the content of a `textarea` or the option that is
    selected (bind.server.value, bind.server.textarea, bind.server.select).

  What the user gave to an element is an override (`Ov`): it holds until the effect gives the property another value (`stampL`).
  A `<title>` in `<svelte:head>` is an element with the name `titleTag`, whose content is the title text.
-/
import SvelteSSR.Pkg00Front25Event

namespace SvelteSSR.Pkg00Front25

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## Names -/

/-- How a property gets its value: from an attribute, from a binding, or from a binding of a `number` or `range` input. -/
inductive Src' where
  | plain | bound | number
deriving DecidableEq, Repr, Inhabited

/-- The character of `Src'`. -/
def Src'.char : Src' → Char
  | .plain => '=' | .bound => '&' | .number => '#'

/-- The name under which the machine keeps a property. -/
def propName (k : Src') (p : String) : String := String.ofList (' ' :: k.char :: p.toList)

/-- The name is one that only the machine has. -/
def hidden (n : Str) : Bool := match n with
  | ' ' :: _ => true
  | _ => false

theorem hidden_prop (k : Src') (p : String) : hidden (propName k p).toList = true := by simp [propName, hidden]

/-- The name of a `<title>` in `<svelte:head>`. -/
def titleTag : String := " title"

/-- The mark of a `<table>` whose only content is an `{@html}` tag. -/
def onlyName : String := " only"

/-- An attribute of an element. -/
def attrOf (as : List (Str × Str)) (n : String) : Option String := (as.find? fun a => a.1 = n.toList).map fun a => String.ofList a.2

/-- The value that an effect has given to a property. -/
def effOf (as : List (Str × Str)) (p : String) : Option String :=
  (as.find? fun a => a.1 = (propName .plain p).toList || a.1 = (propName .bound p).toList || a.1 = (propName .number p).toList).map
    fun a => String.ofList a.2

/-! ## Properties -/

mutual
/-- The text of a node (https://dom.spec.whatwg.org/#dom-node-textcontent). -/
def textN : DNode Unit → String
  | .text d => String.ofList d
  | .element _ _ _ _ cs => textL cs
  | _ => ""

/-- `textN` of each node. -/
def textL : List (DNode Unit) → String
  | [] => ""
  | n :: ns => textN n ++ textL ns
end

mutual
/-- The options of a `select`, each with its value (the `value` attribute, or its text), and whether it has a `selected` attribute. -/
def optsN : DNode Unit → List (String × Bool)
  | .element _ n as _ cs =>
    if n = "option".toList then [((attrOf as "value").getD (textL cs), (attrOf as "selected").isSome)] else optsL cs
  | _ => []

/-- `optsN` of each node. -/
def optsL : List (DNode Unit) → List (String × Bool)
  | [] => []
  | n :: ns => optsN n ++ optsL ns
end

/-- The value of a `select` whose effect gives `v`: `v` if there is such an option, and no option otherwise (bind.select.no-match). Without
    an effect the last option with a `selected` attribute, or the first one
    (https://html.spec.whatwg.org/multipage/form-elements.html#ask-for-a-reset). -/
def selectOf (opts : List (String × Bool)) : Option String → String
  | some v => if (opts.map (·.1)).contains v then v else ""
  | none => ((opts.filter (·.2)).getLast?.or opts.head?).elim "" (·.1)

/-- The items of a list of numbers as text. -/
def commas (s : String) : List String := (s.splitOn ",").filter (· != "")

/-- The property `p` of an element with a name, attributes and content; a Boolean property is the empty String or nothing.
    * `value` of a `select` and of a `textarea` (without an effect: its text), and of other elements (without an effect: the attribute);
    * `checked` of an input of a group: the list of the group contains its value (bind.group.checkbox). -/
def propOf (n : Str) (as : List (Str × Str)) (cs : List (DNode Unit)) (p : String) : Option String :=
  if p = "value" then
    if n = "select".toList then some (selectOf (optsL cs) (effOf as "value"))
    else if n = "textarea".toList then some ((effOf as "value").getD (textL cs))
    else some ((effOf as "value").getD ((attrOf as "value").getD ""))
  else if p = "checked" then
    match effOf as "checked", effOf as "group" with
    | some v, _ => some v
    | none, some g => if (commas g).contains ((attrOf as "value").getD "") then some "" else none
    | none, none => attrOf as "checked"
  else effOf as p

/-- The properties of an element that a test looks at. -/
def watched (n : Str) (as : List (Str × Str)) : List String :=
  if n = "input".toList then
    if ["checkbox", "radio"].contains ((attrOf as "type").getD "") then ["checked", "indeterminate"] else ["value"]
  else if n = "select".toList || n = "textarea".toList then ["value"]
  else if n = "video".toList || n = "audio".toList then ["muted"]
  else []

mutual
/-- The watched properties of each element, in document order. -/
def propsN : DNode Unit → List (List (String × Option String))
  | .element _ n as _ cs => (watched n as).map (fun p => (p, propOf n as cs p)) :: propsL cs
  | _ => []

/-- `propsN` of each node. -/
def propsL : List (DNode Unit) → List (List (String × Option String))
  | [] => []
  | n :: ns => propsN n ++ propsL ns
end

/-! ## What the user does -/

/-- What the user gave to a property: the new value, the value that the effects had given, and the options that a `select` had. -/
structure Ov where
  prop : String
  val : Option String
  base : Option String
  opts : List (String × Bool)
deriving DecidableEq, Repr

/-- The override holds for an element: the effects give the property the same value as when the user changed it, and a `select` has
    the same options (attr.runtime.update, bind.select.options-change). -/
def Ov.holds (n : Str) (as : List (Str × Str)) (cs : List (DNode Unit)) (o : Ov) : Bool :=
  propOf n as cs o.prop == o.base && (n != "select".toList || optsL cs == o.opts)

/-- The property as the effect would have given it. -/
def give (as : List (Str × Str)) (p : String) (v : Option String) : List (Str × Str) :=
  let rest := as.filter fun a => !([Src'.plain, .bound, .number].any fun k => a.1 = (propName k p).toList) &&
    !(p = "checked" && (a.1 = (propName .bound "group").toList || a.1 = "checked".toList))
  match v with
  | some v => ((propName .plain p).toList, v.toList) :: rest
  | none => rest

/-- The attributes of an element with the overrides that hold. -/
def stampAs (n : Str) (cs : List (DNode Unit)) (os : List Ov) (as : List (Str × Str)) : List (Str × Str) :=
  (os.filter (·.holds n as cs)).foldl (fun as o => give as o.prop o.val) as

mutual
/-- The number of elements in a node. -/
def countN : DNode Unit → Nat
  | .element _ _ _ _ cs => countL cs + 1
  | _ => 0

/-- `countN` of a list. -/
def countL : List (DNode Unit) → Nat
  | [] => 0
  | n :: ns => countN n + countL ns
end

mutual
/-- The node with the overrides `f i` of the element number `i`, in document order. -/
def stampN (f : Nat → List Ov) (i : Nat) : DNode Unit → DNode Unit
  | .element ns n as ls cs => .element ns n (stampAs n cs (f i) as) ls (stampL f (i + 1) cs)
  | n => n

/-- `stampN` of each node. -/
def stampL (f : Nat → List Ov) (i : Nat) : List (DNode Unit) → List (DNode Unit)
  | [] => []
  | n :: ns => stampN f i n :: stampL f (i + countN n) ns
end

mutual
/-- Without overrides nothing changes. -/
theorem stamp_noneN (i : Nat) : ∀ n : DNode Unit, stampN (fun _ => []) i n = n
  | .element ns n as ls cs => by simp only [stampN, stampAs, List.filter_nil, List.foldl_nil, stamp_none (i + 1) cs]
  | .text _ | .comment _ | .raw _ => rfl

theorem stamp_none (i : Nat) : ∀ ns : List (DNode Unit), stampL (fun _ => []) i ns = ns
  | [] => rfl
  | n :: ns => by simp only [stampL, stamp_noneN i n, stamp_none _ ns]
end

/-! ## The nodes on the client -/

/-- The attributes that the client shows: `open` is reflected (bind.open). -/
def cliAs (as : List (Str × Str)) : List (Str × Str) :=
  as.filter (fun a => !hidden a.1) ++ match effOf as "open" with
    | some _ => [("open".toList, [])]
    | none => []

/-- The content of a `<table>` as the parser makes it if there is no element around the rows: a `tbody` for them
    (html-tag.only-child, https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-intable). -/
def inTable : List (DNode Unit) → List (DNode Unit)
  | [] => []
  | .element ns n as ls cs :: rest =>
    if n = "tr".toList then
      match inTable rest with
      | .element ns' n' as' ls' cs' :: rest' =>
        if n' = "tbody".toList && as'.isEmpty && (rest.head?.elim false fun r => match r with
            | .element _ m _ _ _ => m = "tr".toList
            | _ => false) then .element ns' n' as' ls' (.element ns n as ls cs :: cs') :: rest'
        else .element ns "tbody".toList [] [] [.element ns n as ls cs] :: .element ns' n' as' ls' cs' :: rest'
      | rest' => .element ns "tbody".toList [] [] [.element ns n as ls cs] :: rest'
    else .element ns n as ls cs :: inTable rest
  | n :: rest => n :: inTable rest

/-- The content with `inTable`, if the element has the mark. -/
def onlyIn (as : List (Str × Str)) (cs : List (DNode Unit)) : List (DNode Unit) :=
  if as.any (fun a => a.1 = onlyName.toList) then inTable cs else cs

mutual
/-- The nodes that a node stands for on the client: `value` and the other properties are no attributes, and a title element of
    `<svelte:head>` has no node (svelte-head.title.client). -/
def cliN : DNode Unit → List (DNode Unit)
  | .element ns n as ls cs => if n = titleTag.toList then [] else [.element ns n (cliAs as) ls (onlyIn as (cliL cs))]
  | n => [n]

/-- `cliN` of each node. -/
def cliL : List (DNode Unit) → List (DNode Unit)
  | [] => []
  | n :: ns => cliN n ++ cliL ns
end

/-! ## The nodes of the server -/

/-- The attributes that the server renders for an element: a property of an `input` is the attribute with its name
    (bind.server.value, bind.server.group), and a binding of `muted` renders nothing (bind.server.omitted); `sel` is the value of the `select` around an option (bind.server.select). -/
def srvAttrs (n : Str) (as : List (Str × Str)) (cs : List (DNode Unit)) (sel : Option String) : List (Str × Str) :=
  as.filter (fun a => !hidden a.1) ++
    (if n = "input".toList then (match effOf as "value" with | some v => [("value".toList, v.toList)] | none => []) ++
        (if ((effOf as "checked").isSome || (effOf as "group").isSome) && (propOf n as cs "checked").isSome then [("checked".toList, [])] else [])
      else []) ++
    (if (attrOf as (propName .plain "muted")).isSome then [("muted".toList, [])] else []) ++
    (if (effOf as "open").isSome then [("open".toList, [])] else []) ++
    (if n = "option".toList && sel == some ((attrOf as "value").getD (textL cs)) then [("selected".toList, [])] else [])

mutual
/-- The nodes that the server renders for a node. A `textarea` has its value as content (bind.server.textarea). -/
def srvN (sel : Option String) : DNode Unit → List (DNode Unit)
  | .element ns n as ls cs =>
    if n = titleTag.toList then []
    else [.element ns n (srvAttrs n as cs sel) ls
      (if n = "textarea".toList && (effOf as "value").isSome then
        (match (effOf as "value").getD "" with | "" => [] | v => [.text v.toList])
      else srvL (if n = "select".toList then effOf as "value" else sel) cs)]
  | n => [n]

/-- `srvN` of each node. -/
def srvL (sel : Option String) : List (DNode Unit) → List (DNode Unit)
  | [] => []
  | n :: ns => srvN sel n ++ srvL sel ns
end

mutual
/-- The title texts of the title elements in a node, in document order. -/
def titlesN : DNode Unit → List String
  | .element _ n _ _ cs => if n = titleTag.toList then [textL cs] else titlesL cs
  | _ => []

/-- `titlesN` of each node. -/
def titlesL : List (DNode Unit) → List String
  | [] => []
  | n :: ns => titlesN n ++ titlesL ns
end

/-! ## What the views keep -/

mutual
/-- The node has no name that only the machine has. -/
def openN : DNode Unit → Bool
  | .element _ n as _ cs => n != titleTag.toList && as.all (fun a => !hidden a.1) && openL cs
  | _ => true

/-- `openN` of each node. -/
def openL : List (DNode Unit) → Bool
  | [] => true
  | n :: ns => openN n && openL ns
end

theorem eff_open {as : List (Str × Str)} (h : as.all (fun a => !hidden a.1) = true) (p : String) : effOf as p = none := by
  unfold effOf
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro a ha
  have := List.all_eq_true.mp h a ha
  simp only [Bool.not_eq_true'] at this
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro e <;> rw [e, hidden_prop] at this <;> cases this

theorem only_open {as : List (Str × Str)} (h : as.all (fun a => !hidden a.1) = true) (cs : List (DNode Unit)) : onlyIn as cs = cs := by
  unfold onlyIn
  split
  · rename_i ha
    obtain ⟨a, ha, he⟩ := List.any_eq_true.mp ha
    have := List.all_eq_true.mp h a ha
    simp only [decide_eq_true_eq] at he
    rw [he] at this
    cases this
  · rfl

mutual
/-- **An element without properties is on the client what it was before**: the view changes nothing. -/
theorem cli_openN : ∀ n : DNode Unit, openN n = true → cliN n = [n]
  | .element ns n as ls cs, h => by
    simp only [openN, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have ha : as.filter (fun a => !hidden a.1) = as := List.filter_eq_self.mpr fun a m => List.all_eq_true.mp h.1.2 a m
    simp only [cliN, h.1.1, ite_false, cliAs, ha, eff_open h.1.2, List.append_nil, only_open h.1.2, cli_open cs h.2]
  | .text _, _ | .comment _, _ | .raw _, _ => rfl

theorem cli_open : ∀ ns : List (DNode Unit), openL ns = true → cliL ns = ns
  | [], _ => rfl
  | n :: ns, h => by
    simp only [openL, Bool.and_eq_true] at h
    simp only [cliL, cli_openN n h.1, cli_open ns h.2, List.singleton_append]
end

theorem cli_append (a b : List (DNode Unit)) : cliL (a ++ b) = cliL a ++ cliL b := by
  induction a with
  | nil => rfl
  | cons n a ih => simp only [List.cons_append, cliL, ih, List.append_assoc]

theorem props_append (a b : List (DNode Unit)) : propsL (a ++ b) = propsL a ++ propsL b := by
  induction a with
  | nil => rfl
  | cons n a ih => simp only [List.cons_append, propsL, ih, List.append_assoc]

/-- An effect gives the property its value. -/
theorem eff_give (as : List (Str × Str)) (p v : String) : effOf (give as p (some v)) p = some v := by
  simp [effOf, give]

/-- **The user's value holds** (attr.runtime.value-property, bind.value.input-event): as long as the effects give what they gave when the user
    changed the property, the property of the element is what the user gave. -/
theorem stamp_holds {n : Str} (hn : n ≠ "select".toList) (as : List (Str × Str)) (cs : List (DNode Unit)) (o : Ov) (v : String)
    (hv : o.val = some v) (hp : o.prop = "value") (hh : o.holds n as cs = true) (cs' : List (DNode Unit)) :
    propOf n (stampAs n cs [o] as) cs' "value" = some v := by
  simp only [stampAs, List.filter_cons, hh, ite_true, List.filter_nil, List.foldl_cons, List.foldl_nil, hv, hp, propOf, hn, ite_false, eff_give]
  split <;> rfl

/-- **An effect that gives another value replaces what the user gave** (attr.runtime.update). -/
theorem stamp_gone (n : Str) (as : List (Str × Str)) (cs : List (DNode Unit)) (os : List Ov)
    (h : ∀ o ∈ os, propOf n as cs o.prop ≠ o.base) : stampAs n cs os as = as := by
  have : os.filter (·.holds n as cs) = [] := List.filter_eq_nil_iff.mpr fun o ho => by simp [Ov.holds, h o ho]
  rw [stampAs, this]; rfl

end SvelteSSR.Pkg00Front25
