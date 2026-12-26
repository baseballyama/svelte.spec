/-
  Annex D.6 (SvelteRender), work package 12-events-06: lowering does not read the quotes of an
  attribute whose name starts with `on` (**event.attr.quoted**, the client and the server).

  `lowerComponent_unquoted`: the template of a component and the template without the quotes
  (`unquote`, SvelteStatic/Pkg12Events06Quoted.lean) have the same lowered form. The client rendering
  model and the server model (SvelteSSR/Exe.lean) read nothing else of a component's template, so
  they give the same DOM, the same listeners and the same HTML for both. `other_case_lower` is the client half of
  **event.attr.case-sensitive**. `event_lower`: an event attribute with a type is lowered to a
  listener of this type with the handler expression, whether the value is `{e}`, quoted or a
  shorthand; `lowerComponent_longhand` is the client and server half of **event.attr.shorthand**.
-/
import SvelteRender.Lower
import SvelteStatic.Pkg12Events06Quoted
import SvelteStatic.Pkg12Events06Shorthand

namespace SvelteRender.Pkg12Events06

open SvelteCore SvelteRender.Lower
open SvelteStatic.Pkg12Events06
open SvelteStatic.Pkg12Events06.Quoted

theorem aval_unquote (v : AttrValue) : avalOf (unquoteValue v) = avalOf v := by
  unfold unquoteValue
  split <;> rfl

/-- What lowering needs of a rewriting of attributes. -/
structure KeepsLower (f : Attribute → Attribute) : Prop extends Keeps f where
  aval : ∀ a, onName a = true → avalOf (f a).value = avalOf a.value

theorem unquote_lower : KeepsLower unquoteAttr :=
  { unquote_keeps with aval := fun a _ => aval_unquote a.value }

section
variable {f : Attribute → Attribute}

theorem item_cases (it : AttrItem) : mapItem f it = it ∨
    ∃ a, onName a = true ∧ it = .attribute a ∧ mapItem f it = .attribute (f a) := by
  cases it with
  | «attribute» a =>
    simp only [mapItem, mapA]
    split
    · rename_i h; exact .inr ⟨a, h, rfl, rfl⟩
    · exact .inl rfl
  | _ => exact .inl rfl

theorem lowerAttrs_map (hk : KeepsLower f) (l : List AttrItem) :
    lowerAttrs (l.map (mapItem f)) = lowerAttrs l := by
  induction l with
  | nil => rfl
  | cons it l ih =>
    rw [List.map_cons]
    unfold lowerAttrs
    rw [ih]
    rcases item_cases (f := f) it with h | ⟨a, ha, rfl, h⟩
    · rw [h]
    · rw [h]
      simp only [hk.name a ha, hk.single a ha, hk.aval a ha, on_ne ha (n := "class") (by decide),
        on_ne ha (n := "style") (by decide), Bool.false_eq_true, ite_false]

theorem lowerTargetAttrs_map (hk : KeepsLower f) (l : List AttrItem) :
    lowerTargetAttrs (l.map (mapItem f)) = lowerTargetAttrs l := by
  induction l with
  | nil => rfl
  | cons it l ih =>
    rw [List.map_cons]
    unfold lowerTargetAttrs
    rw [ih]
    rcases item_cases (f := f) it with h | ⟨a, ha, rfl, h⟩
    · rw [h]
    · rw [h]; simp only [hk.name a ha, hk.single a ha]

theorem staticType_map (hk : KeepsLower f) (l : List AttrItem) :
    staticType (l.map (mapItem f)) = staticType l :=
  findSome_inv (f := f) (item_inv (fun a h => by
    simp only [hk.name a h, on_ne h (n := "type") (by decide), Bool.false_eq_true, ite_false])) l

theorem checkBindings_map (hk : KeepsLower f) (el : String) (l : List AttrItem) :
    checkBindings el (l.map (mapItem f)) = checkBindings el l := by
  unfold checkBindings
  rw [staticType_map hk, List.forM_eq_forM, List.forM_map]
  congr 1
  funext it
  rcases item_cases (f := f) it with h | ⟨a, _, rfl, h⟩ <;> rw [h]

/-! ## White space processing -/

theorem rendersInPlace_map (n : Node) : rendersInPlace (mapNode f n) = rendersInPlace n := by
  cases n with
  | element e => simp only [mapNode, rendersInPlace, form_map]
  | _ => rfl

/-- A text node of white space (sec-cleanfragmentnodes step 3). -/
def wsText : Node → Bool
  | .text t => allWs t.data
  | _ => false

/-- The nodes with the value of a first text node changed by `g` (sec-cleanfragmentnodes step 3). -/
def trimHead (g : String → String) : List Node → List Node
  | .text t :: rest => .text { t with data := g t.data } :: rest
  | l => l

/-- Step 5 of CleanFragmentNodes (sec-cleanfragmentnodes) for the node `i`. -/
def cleanAt (removable : Bool) (arr : Array Node) (i : Nat) : Option Node :=
  match arr[i]! with
  | .text t =>
    let prev := if i = 0 then none else some arr[i - 1]!
    let next := if i + 1 < arr.size then some arr[i + 1]! else none
    let s := t.data
    let s := if !isExprTag prev && startsWs s then
        (match prev with
         | some (.text p) => if endsWs p.data then trimStartWs s else " " ++ trimStartWs s
         | _ => " " ++ trimStartWs s)
      else s
    let s := if !isExprTag next && endsWs s then trimEndWs s ++ " " else s
    if s = "" || (s = " " && removable) then none else some (withText (.text t) s)
  | n => some n

/-- The nodes after step 3 of CleanFragmentNodes (sec-cleanfragmentnodes). -/
def trimmed (ns : List Node) : List Node :=
  (trimHead trimEndWs ((trimHead trimStartWs (ns.dropWhile wsText)).reverse.dropWhile wsText)).reverse

theorem cleanWs_eq (r : Bool) (ns : List Node) : cleanWs r ns =
    (List.range (trimmed ns).toArray.size).filterMap (cleanAt r (trimmed ns).toArray) := rfl

theorem dropWs_map (l : List Node) :
    (l.map (mapNode f)).dropWhile wsText = (l.dropWhile wsText).map (mapNode f) := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    have h : wsText (mapNode f n) = wsText n := by cases n <;> rfl
    simp only [List.map_cons, List.dropWhile_cons, h, ih]
    split <;> rfl

theorem trimHead_map (g : String → String) (l : List Node) :
    trimHead g (l.map (mapNode f)) = (trimHead g l).map (mapNode f) := by
  cases l with
  | nil => rfl
  | cons n l => cases n <;> rfl

theorem trimmed_map (l : List Node) :
    trimmed (l.map (mapNode f)) = (trimmed l).map (mapNode f) := by
  unfold trimmed
  rw [dropWs_map, trimHead_map, ← List.map_reverse, dropWs_map, trimHead_map, ← List.map_reverse]

theorem isExprTag_map (o : Option Node) : isExprTag (o.map (mapNode f)) = isExprTag o := by
  cases o with
  | none => rfl
  | some n => cases n <;> rfl

theorem cleanWs_map (r : Bool) (ns : List Node) :
    cleanWs r (ns.map (mapNode f)) = (cleanWs r ns).map (mapNode f) := by
  rw [cleanWs_eq, cleanWs_eq, trimmed_map]
  generalize trimmed ns = l
  simp only [List.map_filterMap, List.size_toArray, List.length_map]
  have hg : ∀ i, i < l.length → (l.map (mapNode f)).toArray[i]! = mapNode f l.toArray[i]! := by
    intro i hi
    simp [hi]
  refine SvelteStatic.Pkg12Events06.Quoted.filterMap_congr' _ (fun i hi => ?_)
  have hi : i < l.length := List.mem_range.mp hi
  have hp : (if i = 0 then none else some (l.map (mapNode f)).toArray[i - 1]!) =
      (if i = 0 then none else some l.toArray[i - 1]!).map (mapNode f) := by
    split
    · rfl
    · rw [hg _ (by omega)]; rfl
  have hn : (if i + 1 < l.length then some (l.map (mapNode f)).toArray[i + 1]! else none) =
      (if i + 1 < l.length then some l.toArray[i + 1]! else none).map (mapNode f) := by
    split
    · rename_i h; rw [hg _ h]; rfl
    · rfl
  unfold cleanAt
  simp only [List.size_toArray, List.length_map]
  rw [hg i hi, hp, hn]
  generalize l.toArray[i]! = n
  generalize (if i = 0 then none else some l.toArray[i - 1]!) = p
  generalize (if i + 1 < l.length then some l.toArray[i + 1]! else none) = q
  cases n with
  | text t =>
    simp only [mapNode, isExprTag_map]
    have hm : ∀ (A : Text → String) (B : String), (match p.map (mapNode f) with
        | some (Node.text p) => A p | _ => B) = (match p with
        | some (Node.text p) => A p | _ => B) := by
      intro A B
      cases p with
      | none => rfl
      | some n => cases n <;> rfl
    rw [hm]
    rw [apply_ite (Option.map (mapNode f))]
    rfl
  | _ => rfl

/-! ## Fragments -/

theorem snippets_eq {g : Node → Option SnippetBlock}
    (h : ∀ n, g (mapNode f n) = (g n).map (mapSnippet f)) (l : List Node) :
    (l.map (mapNode f)).filterMap g = (l.filterMap g).map (mapSnippet f) := by
  rw [List.filterMap_map, List.map_filterMap]
  congr 1
  funext n
  exact h n

theorem filterMap_eq {β : Type} {g : Node → Option β} (h : ∀ n, g (mapNode f n) = g n)
    (l : List Node) : (l.map (mapNode f)).filterMap g = l.filterMap g := by
  rw [List.filterMap_map]; congr 1; funext n; exact h n

theorem takeWhile_eq {g : Node → Bool} (h : ∀ n, g (mapNode f n) = g n) (l : List Node) :
    (l.map (mapNode f)).takeWhile g = (l.takeWhile g).map (mapNode f) := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [List.map_cons, List.takeWhile_cons, h, ih]
    split <;> rfl

theorem filter_eq {g : Node → Bool} (h : ∀ n, g (mapNode f n) = g n) (l : List Node) :
    (l.map (mapNode f)).filter g = (l.filter g).map (mapNode f) := by
  rw [List.filter_map]; congr 2; funext n; exact h n

theorem filterMapM_eq {β : Type} {g : AttrItem → LM (Option β)} (h : ItemInv f g)
    (l : List AttrItem) : (l.map (mapItem f)).filterMapM g = l.filterMapM g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.filterMapM_cons, h a, ih]

theorem filterItems_eq {g : AttrItem → Bool} (h : ItemInv f g) (l : List AttrItem) :
    (l.map (mapItem f)).filter g = (l.filter g).map (mapItem f) := by
  rw [List.filter_map]; congr 2; funext a; exact h a

theorem isEmpty_eq (l : List Node) : (l.map (mapNode f)).isEmpty = l.isEmpty := by
  cases l <;> rfl

theorem inPlace_map (l : List Node) :
    (l.map (mapNode f)).filter rendersInPlace = (l.filter rendersInPlace).map (mapNode f) := by
  rw [List.filter_map]
  congr 2
  funext n
  exact rendersInPlace_map n

theorem takeWhile_eq' (g : Node → Bool) (h : ∀ n, g (mapNode f n) = g n) (n : Node)
    (l : List Node) (hn : mapNode f n = n) :
    (n :: l.map (mapNode f)).takeWhile g = ((n :: l).takeWhile g).map (mapNode f) := by
  rw [← takeWhile_eq h, List.map_cons, hn]

theorem drop_eq (k : Nat) (n : Node) (l : List Node) (hn : mapNode f n = n) :
    (n :: l.map (mapNode f)).drop k = ((n :: l).drop k).map (mapNode f) := by
  rw [List.map_drop, List.map_cons, hn]

/-- The five functions of lowering, with the bound `n`, do not read what `f` changes. -/
structure Same (f : Attribute → Attribute) (comps : List String)
    (rc : Js → Option (String × List Js × Bool)) (n : Nat) : Prop where
  frag : ∀ ns p r l, lowerFrag comps rc n ns p r (l.map (mapNode f)) = lowerFrag comps rc n ns p r l
  specials : ∀ l, lowerSpecials comps rc n (l.map (mapNode f)) = lowerSpecials comps rc n l
  decls : ∀ ns g l, lowerDecls comps rc n ns g (l.map (mapNode f)) = lowerDecls comps rc n ns g l
  runs : ∀ ns p l, lowerRuns comps rc n ns p (l.map (mapNode f)) = lowerRuns comps rc n ns p l
  node : ∀ ns p nd, lowerNode comps rc n ns p (mapNode f nd) = lowerNode comps rc n ns p nd

theorem runs_node (comps : List String) (rc : Js → Option (String × List Js × Bool)) (n : Nat)
    (ns : Ns) (p : Bool) (nd : Node) (l : List Node)
    (h : ∀ t : Text ⊕ ExpressionTag, ¬ (t.elim (nd = .text ·) (nd = .expressionTag ·))) :
    lowerRuns comps rc (n + 1) ns p (nd :: l) = (do
      let r ← lowerNode comps rc n ns p nd
      let tail ← lowerRuns comps rc n ns p l
      pure (r ++ tail)) := by
  cases nd with
  | text t => exact absurd rfl (h (.inl t))
  | expressionTag t => exact absurd rfl (h (.inr t))
  | _ => simp only [lowerRuns]

theorem same (hk : KeepsLower f) (comps : List String)
    (rc : Js → Option (String × List Js × Bool)) : ∀ n, Same f comps rc n := by
  intro n
  induction n with
  | zero => constructor <;> intros <;> simp only [lowerFrag, lowerSpecials, lowerDecls, lowerRuns, lowerNode]
  | succ n ih =>
    constructor
    · intro ns p r l
      simp only [lowerFrag, inPlace_map, ih.decls, ih.specials]
      rw [snippets_eq (fun n => by cases n <;> rfl)]
      simp only [List.forIn_map, mapSnippet_name, cleanWs_map]
      split <;> simp only [ih.runs]
    · intro l
      cases l with
      | nil => rfl
      | cons nd l =>
        simp only [List.map_cons, lowerSpecials, ih.specials]
        cases nd with
        | element e =>
          simp only [mapNode, form_map, attributes_map, children_map, lowerTargetAttrs_map hk,
            mapNodes_eq, ih.frag]
        | _ => rfl
    · intro ns g l
      cases l with
      | nil => rfl
      | cons nd l =>
        simp only [List.map_cons, lowerDecls, ih.decls]
        cases nd with
        | snippetBlock b =>
          cases b
          simp only [mapNode, mapSnippet, mapNodes_eq, ih.frag]
        | _ => rfl
    · intro ns p l
      cases l with
      | nil => rfl
      | cons nd l =>
        rw [List.map_cons]
        cases nd with
        | text _ | expressionTag _ =>
          simp only [mapNode, lowerRuns]
          rw [takeWhile_eq' _ (fun n => by cases n <;> rfl) _ l rfl, List.length_map,
            drop_eq _ _ l rfl, ih.runs, filterMap_eq (fun n => by cases n <;> rfl)]
        | _ =>
          rw [runs_node comps rc n ns p _ _ (by rintro (t | t) h <;> cases h),
            runs_node comps rc n ns p _ l (by rintro (t | t) h <;> cases h), ih.runs]
          exact congrArg (· >>= _) (ih.node ns p _)
    · intro ns p nd
      cases nd with
      | element e =>
        simp only [mapNode, lowerNode, form_map, attributes_map, children_map, name_map,
          lowerAttrs_map hk, checkBindings_map hk, mapNodes_eq, ih.frag, ih.decls]
        split
        · rfl
        · rw [filterMapM_eq (item_inv (fun a h => by simp only [hk.name a h, hk.aval a h])),
            snippets_eq (fun n => by cases n <;> rfl)]
          rw [filter_eq (fun n => by cases n <;> rfl)]
          rw [inPlace_map]
          rw [filter_eq (fun n => by cases n <;> rfl)]
          simp only [List.forIn_map, mapSnippet_name, isEmpty_eq, ih.frag]
        · rw [findSome_inv (f := f) (item_inv (fun a h => by
              simp only [hk.name a h, on_ne h (n := "this") (by decide), Bool.false_eq_true,
                ite_false])),
            findSome_inv (f := f) (item_inv (fun a h => by
              simp only [hk.name a h, on_ne h (n := "xmlns") (by decide), Bool.false_eq_true,
                ite_false])),
            filterItems_eq (item_inv (fun a h => by simp only [hk.name a h]))]
          simp only [lowerAttrs_map hk]
        · rw [isEmpty_attrs, snippets_eq (fun n => by cases n <;> rfl),
            filter_eq (fun n => by cases n with | snippetBlock b => cases b; rfl | _ => rfl)]
          simp only [List.forIn_map, mapSnippet_name, ih.frag]
        · rfl
      | ifBlock b =>
        obtain ⟨bs, alt, sp⟩ := b
        have h : ∀ (g : List Node → LM (List RNode)) (acc : List RNode),
            (∀ l, g (l.map (mapNode f)) = g l) →
            (bs.map (mapBranch f)).foldrM (fun br acc => do
              let body ← g br.body
              pure [RNode.ifb br.test body acc]) acc =
            bs.foldrM (fun br acc => do
              let body ← g br.body
              pure [RNode.ifb br.test body acc]) acc := by
          intro g acc hg
          rw [List.foldrM_map]
          congr 1
          funext br acc
          cases br
          simp only [mapBranch, mapNodes_eq, hg]
        simp only [mapNode, mapIf, mapBranches_eq, lowerNode, h _ _ (ih.frag ns p false)]
        cases alt with
        | none => rfl
        | some a => simp only [mapOpt, mapNodes_eq, ih.frag]
      | eachBlock b =>
        obtain ⟨expr, ctx, idx, key, body, fb, sp⟩ := b
        simp only [mapNode, mapEach, lowerNode, mapNodes_eq, ih.frag]
        cases fb with
        | none => rfl
        | some a => simp only [mapOpt, mapNodes_eq, ih.frag]
      | awaitBlock b =>
        obtain ⟨expr, pending, th, ca, sp⟩ := b
        have hp : (match mapOpt f pending with
            | some x => lowerFrag comps rc n ns p false x
            | none => pure []) = (match pending with
            | some x => lowerFrag comps rc n ns p false x
            | none => pure []) := by
          cases pending with
          | none => rfl
          | some x => simp only [mapOpt, mapNodes_eq, ih.frag]
        simp only [mapNode, mapAwait, lowerNode]
        rcases th with _ | ⟨_, _, _, _⟩ <;> rcases ca with _ | ⟨_, _, _, _⟩ <;>
          rcases pending with _ | _ <;>
          simp only [mapOpt, mapClause, mapNodes_eq, ih.frag]
      | keyBlock b => cases b; simp only [mapNode, mapKey, lowerNode, mapNodes_eq, ih.frag]
      | snippetBlock b => cases b; rfl
      | _ => rfl

end

/-- **event.attr.quoted, the client and the server**: for every name that starts with `on`, `name="{e}"` and
    `name='{e}'` on any element and any component of a template, at any depth, lower to the core
    language of the rendering model exactly as `name={e}`: to the same listener of an element
    (`RAttr.event`) and the same prop of a component. The rendering models read nothing else of a
    template, so the DOM, the calls of handlers, the updates and the server-rendered HTML are the
    same. -/
theorem lowerComponent_unquoted (comps : List String) (rc : Js → Option (String × List Js × Bool))
    (c : Component) : lowerComponent comps rc (unquote c).fragment =
      lowerComponent comps rc c.fragment := by
  unfold lowerComponent unquote mapOn
  dsimp only
  rw [mapNodes_eq]
  exact (same unquote_lower comps rc _).frag _ _ _ _

/-- **event.attr.case-sensitive, the client**: an attribute whose name starts with `On`, `ON` or `oN`
    is lowered to an ordinary attribute with this name and its value (sec-attribute-runtime), whatever
    the value is, and to no listener. -/
theorem other_case_lower {a : Attribute} {c1 c2 : Char} {t : List Char}
    (hn : a.name.toList = c1 :: c2 :: t)
    (h : (c1, c2) = ('O', 'n') ∨ (c1, c2) = ('O', 'N') ∨ (c1, c2) = ('o', 'N')) (l : List AttrItem) :
    lowerAttrs (.attribute a :: l) = (do
      let tail ← lowerAttrs l
      pure (.attr a.name (avalOf a.value) :: tail)) := by
  have h1 : a.name.startsWith "on" = false := by
    rw [← Bool.not_eq_true, onName_iff]
    exact (other_case hn h).2
  have ne : ∀ n : String, n.toList.head? ≠ some 'O' → n.toList.head? ≠ some 'o' →
      (a.name == n) = false := by
    intro n h2 h3
    rw [beq_eq_false_iff_ne]
    rintro rfl
    rw [hn] at h2 h3
    rcases h with h | h | h <;> cases h
    · exact h2 rfl
    · exact h2 rfl
    · exact h3 rfl
  conv => lhs; unfold lowerAttrs
  simp only [h1, ne "class" (by decide) (by decide), ne "style" (by decide) (by decide),
    Bool.false_and, Bool.false_eq_true, ite_false]

/-- **event.attr.quoted and event.attr.shorthand, the client**: an attribute whose name is `on`
    followed by at least one code point and whose value has the handler expression `ex` (`{ex}`,
    `"{ex}"`, `'{ex}'` or a shorthand) is lowered to a listener for the rest of the name with the
    handler expression `ex`, and to nothing else. -/
theorem event_lower {a : Attribute} {t : List Char} (hn : OnName a.name t) (ht : t ≠ []) {ex : Js}
    (hv : HandlerExpression a.value ex) (l : List AttrItem) :
    lowerAttrs (.attribute a :: l) = (do
      let tail ← lowerAttrs l
      pure (.event (a.name.drop 2).toString ex :: tail)) := by
  have h1 : onName a = true := (onName_iff _).mpr ⟨t, hn⟩
  have h2 : a.name.length > 2 := (onName_length hn).mpr ht
  have h3 : a.value.singleExpression? = some ex := (handler_iff _ _).mpr hv
  conv => lhs; unfold lowerAttrs
  have h4 : a.name.startsWith "on" = true := h1
  simp only [on_ne h1 (n := "class") (by decide), on_ne h1 (n := "style") (by decide), h4, h2, h3,
    Bool.false_eq_true, ite_false, decide_true, Option.isSome_some, Bool.and_self, ite_true]

theorem longhand_lower : KeepsLower longhandAttr :=
  { longhand_keeps with aval := by rintro ⟨n, nsp, v, sp⟩ -; cases v <;> rfl }

/-- **event.attr.shorthand, the client and the server**: a template and the template in which every
    shorthand whose name starts with `on` is written as `name={name}` lower to the same template of
    the core language, on elements and components, at any depth. -/
theorem lowerComponent_longhand (comps : List String) (rc : Js → Option (String × List Js × Bool))
    (c : Component) : lowerComponent comps rc (mapOn longhandAttr c).fragment =
      lowerComponent comps rc c.fragment := by
  unfold lowerComponent mapOn
  dsimp only
  rw [mapNodes_eq]
  exact (same longhand_lower comps rc _).frag _ _ _ _

end SvelteRender.Pkg12Events06
