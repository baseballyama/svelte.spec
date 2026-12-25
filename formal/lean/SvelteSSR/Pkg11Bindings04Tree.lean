/-
  Annex D.7 (SvelteSSR), package 11-bindings-04: theorems on whole templates.

  `mapL f ns` is the template `ns` with every start tag, at any depth, changed by `f`. If `f` changes
  no start tag as far as `startTag` goes (`Harmless`), the server output, the exception and the calls
  of the whole component are the same (`bssr_map`). This gives

  * `server_omitted` (bind.server.omitted): the bindings that sec-bind-targets-table marks "no";
  * `server_file_value` (bind.server.file-value): `bind:value` of a file input;
  * `server_group_no_value` (bind.server.group): `bind:group` without a `value` attribute;
  * `server_setters` (bind.server.function): the setters.

  `server_calls` (bind.server.function) says which functions the rendering of a component calls for its
  bindings, also when it throws, and `startTag_calls` that a start tag calls each getter once.
-/
import SvelteSSR.Pkg11Bindings04Start

namespace SvelteSSR.Pkg11Bindings04

open SvelteCore SvelteRender SvelteSSR
open SvelteRender.BindEventsExt (serverNo)

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Changing the start tags of a template -/

/-- A change of the start tags: it receives the tag name (none for `svelte:element`) and the items. -/
abbrev TagMap := Option String → List BItem → List BItem

mutual
/-- The node with every start tag in it changed. The `bind:this` of a component is changed as a start tag
    that has only that directive. -/
def mapN (f : TagMap) : BNode → BNode
  | .text ps => .text ps
  | .html e => .html e
  | .element ns tag is cs => .element ns tag (f (some tag) is) (mapL f cs)
  | .dynamic ns te is cs => .dynamic ns te (f none is) (mapL f cs)
  | .ifb t c a => .ifb t (mapL f c) (mapL f a)
  | .each e x i b fb => .each e x i (mapL f b) (mapL f fb)
  | .key b => .key (mapL f b)
  | .await e p tp t => .await e (mapL f p) tp (mapL f t)
  | .snippet n s => .snippet n s
  | .constTag p i => .constTag p i
  | .render c as o => .render c as o
  | .comp n ps ss th => .comp n ps ss (th.bind fun b => match f none [.bind "this" b] with
    | .bind _ b' :: _ => some b'
    | _ => none)
  | .boundary fl cs => .boundary fl (mapL f cs)
/-- `mapN` of each node. -/
def mapL (f : TagMap) : List BNode → List BNode
  | [] => []
  | n :: ns => mapN f n :: mapL f ns
end

/-- The program with every start tag of its components and snippets changed. -/
def mapP (f : TagMap) (P : BProg) : BProg :=
  ⟨P.snippets.map fun s => (s.1, { s.2 with body := mapL f s.2.body }),
   P.comps.map fun c => (c.1, { c.2 with body := mapL f c.2.body })⟩

/-- A change that no start tag shows. -/
structure Harmless (S : BCtx V) (f : TagMap) : Prop where
  element : ∀ ns tag is sc, startTag S ns tag false (f (some tag) is) sc = startTag S ns tag false is sc
  dynamic : ∀ ns tag is sc, startTag S ns tag true (f none is) sc = startTag S ns tag true is sc

theorem mapL_isEmpty (f : TagMap) (ns : List BNode) : (mapL f ns).isEmpty = ns.isEmpty := by
  cases ns <;> rfl

theorem mapL_decl (f : TagMap) : ∀ ns : List BNode, (mapL f ns).map declOf = ns.map declOf
  | [] => rfl
  | n :: ns => by
    simp only [mapL, List.map_cons, mapL_decl f ns]
    cases n <;> rfl

theorem scope_map (S : BCtx V) (f : TagMap) (sc : Scope V) (ns : List BNode) :
    bFragScope S sc (mapL f ns) = bFragScope S sc ns := by simp [bFragScope, mapL_decl]

theorem optionVal_map (S : BCtx V) (f : TagMap) (sc : Scope V) (l : List (Entry V)) (cs : List BNode) :
    optionVal S sc l (mapL f cs) = optionVal S sc l cs := by
  match cs with
  | [] => rfl
  | [n] => cases n <;> rfl
  | a :: b :: cs => cases a <;> simp [mapL, mapN, optionVal]

theorem optionOn_map (S : BCtx V) (f : TagMap) (sc : Scope V) (sel : Option (Sel V)) (t : Start V)
    (cs : List BNode) : optionOn S sc sel t (mapL f cs) = optionOn S sc sel t cs := by
  simp only [optionOn, optionVal_map]

theorem lookup_map_val {α β : Type} [BEq α] (g : β → β) : ∀ (l : List (α × β)) (a : α),
    (l.map fun s => (s.1, g s.2)).lookup a = (l.lookup a).map g
  | [], _ => rfl
  | (k, v) :: l, a => by
    simp only [List.map_cons, List.lookup]
    cases a == k
    · exact lookup_map_val g l a
    · rfl

section map
variable (P : BProg) (S : BCtx V) (Mk : Markers) {L : Type} (f : TagMap) (hf : Harmless S f)
  (call call' : Option (Sel V) → Scope V → List BNode → M V (List (DNode L)))
  (hc : ∀ sel sc ns, call' sel sc (mapL f ns) = call sel sc ns)

omit hf hc in
theorem snips_map (sid : Nat) : (mapP f P).snippets.lookup sid =
    (P.snippets.lookup sid).map fun s => { s with body := mapL f s.body } :=
  lookup_map_val (fun s : BSnip => { s with body := mapL f s.body }) P.snippets sid

omit hf hc in
theorem comps_map (n : String) : (mapP f P).comps.lookup n =
    (P.comps.lookup n).map fun s => { s with body := mapL f s.body } :=
  lookup_map_val (fun s : BComp => { s with body := mapL f s.body }) P.comps n

include hf hc

mutual
theorem bNode_map : ∀ (n : BNode) (sel : Option (Sel V)) (sc : Scope V),
    bNode (mapP f P) S Mk call' sel sc (mapN f n) = bNode P S Mk call sel sc n
  | .text ps, _, _ => rfl
  | .html e, _, _ => rfl
  | .element ns tag is cs, sel, sc => by
    simp only [mapN, bNode, hf.element, scope_map, optionOn_map, mapL_isEmpty, bList_map cs]
  | .dynamic ns te is cs, sel, sc => by
    simp only [mapN, bNode, hf.dynamic, scope_map, optionOn_map, mapL_isEmpty, bList_map cs]
  | .ifb t c a, sel, sc => by simp only [mapN, bNode, scope_map, bList_map c, bList_map a]
  | .each e x i b fb, sel, sc => by simp only [mapN, bNode, scope_map, bList_map b, bList_map fb]
  | .key b, sel, sc => by simp only [mapN, bNode, scope_map, bList_map b]
  | .await e p tp t, sel, sc => by simp only [mapN, bNode, scope_map, bList_map p, bList_map t]
  | .snippet n s, _, _ => rfl
  | .constTag p i, _, _ => rfl
  | .render c as o, sel, sc => by
    simp only [mapN, bNode, snips_map P f]
    cases sc.lookup c with
    | none => rfl
    | some x =>
      cases x with
      | val v => rfl
      | snip sid clo => cases hd : P.snippets.lookup sid <;> simp only [hd, Option.map_none, Option.map_some, hc]
  | .comp n ps ss th, sel, sc => by
    simp only [mapN, bNode, comps_map P f]
    cases P.comps.lookup n <;> simp only [Option.map_none, Option.map_some, hc]
  | .boundary fl cs, sel, sc => by
    simp only [mapN, bNode, scope_map, bList_map cs, snips_map P f]
    congr 1
    funext e
    cases fl with
    | none => rfl
    | some sid =>
      cases S.transformError with
      | none => rfl
      | some tf => cases hd : P.snippets.lookup sid <;> simp only [hd, Option.map_none, Option.map_some, hc]
theorem bList_map : ∀ (ns : List BNode) (sel : Option (Sel V)) (sc : Scope V),
    bList (mapP f P) S Mk call' sel sc (mapL f ns) = bList P S Mk call sel sc ns
  | [], _, _ => rfl
  | n :: ns, sel, sc => by simp only [mapL, bList, bNode_map n sel sc, bList_map ns sel sc]
end

end map

theorem bRender_map (P : BProg) (S : BCtx V) (Mk : Markers) {L : Type} (f : TagMap) (hf : Harmless S f) :
    ∀ (n : Nat) (sel : Option (Sel V)) (sc : Scope V) (ns : List BNode),
      bRender (L := L) (mapP f P) S Mk n sel sc (mapL f ns) = bRender P S Mk n sel sc ns
  | 0, _, _, _ => rfl
  | n + 1, sel, sc, ns => by
    simp only [bRender, scope_map]
    congr 1
    funext s
    exact bList_map P S Mk f hf _ _ (bRender_map P S Mk f hf n) ns sel s

/-- **A change that no start tag shows does not show at all**: the same `body` and `head` or exception,
    and the same calls. -/
theorem bssr_map (P : BProg) (S : BCtx V) (Mk : Markers) (f : TagMap) (hf : Harmless S f) (fuel : Nat)
    (sc : Scope V) (ns : List BNode) :
    bssr (mapP f P) S Mk fuel sc (mapL f ns) = bssr P S Mk fuel sc ns := by
  simp only [bssr, bRender_map P S Mk f hf]

/-! ## Bindings that contribute nothing -/

/-- Whether a `bind:` directive of a regular element or `svelte:element` contributes to the server output
    (sec-bind-server-rendering). -/
def contributes (tag name : String) (items : List BItem) : Bool :=
  !(decide (name ∈ serverNo) || (name == "value" && tag == "input" && staticText "type" items == some "file") ||
    (name == "group" && (valueAttr items).isNone))

theorem bindStep_skip (S : BCtx V) (ns : Ns) (tag : String) (items : List BItem) (sc : Scope V)
    (acc : Start V) (name : String) (b : BExpr) (h : contributes tag name items = false) :
    bindStep S ns tag items sc acc name b = pure acc := by
  simp only [contributes, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
    beq_iff_eq, Option.isNone_iff_eq_none] at h
  simp only [bindStep]
  rcases h with (h | ⟨⟨h1, h2⟩, h3⟩) | ⟨h1, h2⟩
  · simp [h]
  · simp [h1, h2, h3]
  · subst h1; simp [h2]

theorem M.pure_bind {α β : Type} (a : α) (f : α → M V β) : (pure a >>= f) = f a := rfl

/-- Remove the bindings that `p` selects. -/
def drop (p : String → Bool) (is : List BItem) : List BItem :=
  is.filter fun i => match i with
    | .bind n _ => !p n
    | _ => true

theorem staticText_drop (p : String → Bool) (nm : String) :
    ∀ is : List BItem, staticText nm (drop p is) = staticText nm is
  | [] => rfl
  | .bind n b :: is => by
    simp only [drop, List.filter_cons]
    split
    · simp only [staticText]; exact staticText_drop p nm is
    · simp only [staticText]; exact staticText_drop p nm is
  | .spread e :: is => by
    simp only [drop, List.filter_cons, ite_true, staticText]; exact staticText_drop p nm is
  | .plain a :: is => by
    simp only [drop, List.filter_cons, ite_true]
    have ih := staticText_drop p nm is
    simp only [drop] at ih
    cases a with
    | attr n v => cases v <;> simp only [staticText, ih]
    | _ => simp only [staticText, ih]

theorem valueAttr_drop (p : String → Bool) :
    ∀ is : List BItem, valueAttr (drop p is) = valueAttr is
  | [] => rfl
  | .bind n b :: is => by
    simp only [drop, List.filter_cons]
    split
    · simp only [valueAttr]; exact valueAttr_drop p is
    · simp only [valueAttr]; exact valueAttr_drop p is
  | .spread e :: is => by
    simp only [drop, List.filter_cons, ite_true, valueAttr]; exact valueAttr_drop p is
  | .plain a :: is => by
    simp only [drop, List.filter_cons, ite_true]
    have ih := valueAttr_drop p is
    simp only [drop] at ih
    cases a <;> simp only [valueAttr, ih]

theorem isSpread_drop (p : String → Bool) (is : List BItem) : (drop p is).any isSpread = is.any isSpread := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [drop] at ih ⊢
    cases i with
    | bind n b => simp only [List.filter_cons]; split <;> simp [ih, isSpread]
    | _ => simp [ih]

/-- The items of the start tag count only through `staticText` and `valueAttr`. -/
theorem steps_items (S : BCtx V) (ns : Ns) (tag : String) (sp : Bool) (items items' : List BItem)
    (sc : Scope V) (h1 : staticText "type" items = staticText "type" items')
    (h2 : valueAttr items = valueAttr items') :
    ∀ (is : List BItem) (acc : Start V),
      steps S ns tag sp items sc is acc = steps S ns tag sp items' sc is acc
  | [], _ => rfl
  | i :: is, acc => by
    simp only [steps]
    have : itemStep S ns tag sp items sc acc i = itemStep S ns tag sp items' sc acc i := by
      match i with
      | .bind n b => simp only [itemStep, bindStep, h1, h2]
      | .spread _ => rfl
      | .plain (.attr _ _) | .plain (.classAttr _ _) | .plain (.styleAttr _) | .plain (.classDir _ _)
      | .plain (.styleDir _ _ _) | .plain (.event _ _) => rfl
    rw [this]
    congr 1
    funext a
    exact steps_items S ns tag sp items items' sc h1 h2 is a

theorem steps_drop (S : BCtx V) (ns : Ns) (tag : String) (sp : Bool) (items : List BItem) (sc : Scope V)
    (p : String → Bool) (hp : ∀ n, p n = true → contributes tag n items = false) :
    ∀ (is : List BItem) (acc : Start V),
      steps S ns tag sp items sc (drop p is) acc = steps S ns tag sp items sc is acc
  | [], _ => rfl
  | .bind n b :: is, acc => by
    have ih := steps_drop S ns tag sp items sc p hp is
    simp only [drop] at ih ⊢
    cases hn : p n with
    | true =>
      simp only [List.filter_cons, hn, Bool.not_true, Bool.false_eq_true, ite_false, steps, itemStep,
        bindStep_skip S ns tag items sc acc n b (hp n hn), M.pure_bind, ih]
    | false => simp only [List.filter_cons, hn, Bool.not_false, ite_true, steps, ih]
  | .plain a :: is, acc => by
    have ih := steps_drop S ns tag sp items sc p hp is
    simp only [drop, List.filter_cons, ite_true, steps] at ih ⊢
    simp only [ih]
  | .spread a :: is, acc => by
    have ih := steps_drop S ns tag sp items sc p hp is
    simp only [drop, List.filter_cons, ite_true, steps] at ih ⊢
    simp only [ih]

theorem startTag_drop (S : BCtx V) (ns : Ns) (tag : String) (dyn : Bool) (is : List BItem) (sc : Scope V)
    (p : String → Bool) (hp : ∀ n, p n = true → contributes tag n is = false) :
    startTag S ns tag dyn (drop p is) sc = startTag S ns tag dyn is sc := by
  simp only [startTag, isSpread_drop]
  rw [steps_items S ns tag _ (drop p is) is sc (staticText_drop p _ is) (valueAttr_drop p is)]
  exact steps_drop S ns tag _ is sc p hp is {}

/-- Whether sec-bind-targets-table says "no" in the column "Server" of a binding (`this` included). -/
def markedNo (name : String) : Bool := bindingTable.lookup name == some false

theorem markedNo_serverNo (name : String) (h : markedNo name = true) : name ∈ serverNo := by
  simp only [markedNo, beq_iff_eq] at h
  have hm : ∀ (l : List (String × Bool)), l.lookup name = some false → (name, false) ∈ l := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons a l ih =>
      obtain ⟨k, v⟩ := a
      simp only [List.lookup]
      cases hk : name == k with
      | true => intro h; cases h; rw [beq_iff_eq] at hk; subst hk; exact List.mem_cons_self
      | false => intro h; exact List.mem_cons_of_mem _ (ih h)
  have key : ∀ p ∈ bindingTable, p.2 = false → p.1 ∈ serverNo := by decide
  exact key _ (hm _ h) rfl

/-- The names that server rendering skips are exactly those that the table marks "no". -/
theorem serverNo_iff (name : String) : name ∈ serverNo ↔ markedNo name = true := by
  constructor
  · intro h
    have key : ∀ n ∈ serverNo, markedNo n = true := by decide
    exact key name h
  · exact markedNo_serverNo name

/-- **Bindings that are not rendered** (bind.server.omitted): a component and the component without the
    bindings that sec-bind-targets-table marks "no" in the column "Server" and without `bind:this`, in
    the template and in every component and snippet that it renders, at any depth and on any element
    (a `select` with `bind:value` included), have the same `body` and `head`, or throw the same exception,
    and make the same calls: not even the expression of such a binding is evaluated. -/
theorem server_omitted (P : BProg) (S : BCtx V) (Mk : Markers) (fuel : Nat) (sc : Scope V)
    (ns : List BNode) :
    bssr (mapP (fun _ => drop markedNo) P) S Mk fuel sc (mapL (fun _ => drop markedNo) ns) =
      bssr P S Mk fuel sc ns := by
  apply bssr_map
  constructor <;> intro ns tag is sc <;> apply startTag_drop <;> intro n hn <;>
    simp [contributes, markedNo_serverNo n hn]

/-- **File inputs** (bind.server.file-value): `bind:value` of every `input` whose static `type` attribute
    is `file`, wherever the attribute is in the start tag, can be removed without any difference: in
    particular it gives no `value` attribute. -/
theorem server_file_value (P : BProg) (S : BCtx V) (Mk : Markers) (fuel : Nat) (sc : Scope V)
    (ns : List BNode) :
    let f : TagMap := fun tag is =>
      if tag = some "input" ∧ staticText "type" is = some "file" then drop (· == "value") is else is
    bssr (mapP f P) S Mk fuel sc (mapL f ns) = bssr P S Mk fuel sc ns := by
  intro f
  apply bssr_map
  constructor
  · intro ns tag is sc
    simp only [f]
    split
    · rename_i h
      apply startTag_drop
      intro n hn
      simp only [Option.some.injEq] at h
      simp only [beq_iff_eq] at hn
      simp [contributes, h, hn]
    · rfl
  · intro ns tag is sc; simp [f]

/-- **Groups without a `value` attribute** (bind.server.group): `bind:group` of every element without a
    `value` attribute can be removed without any difference: nothing is rendered for it. -/
theorem server_group_no_value (P : BProg) (S : BCtx V) (Mk : Markers) (fuel : Nat) (sc : Scope V)
    (ns : List BNode) :
    let f : TagMap := fun _ is => if valueAttr is = none then drop (· == "group") is else is
    bssr (mapP f P) S Mk fuel sc (mapL f ns) = bssr P S Mk fuel sc ns := by
  intro f
  apply bssr_map
  constructor <;> intro ns tag is sc <;> simp only [f] <;> split
  all_goals first
    | rfl
    | (rename_i h
       apply startTag_drop
       intro n hn
       simp only [beq_iff_eq] at hn
       simp [contributes, h, hn])

/-! ## Setters and getters -/

/-- Replace the setter of every function binding. -/
def withSetters (g : String → Js → Js) : List BItem → List BItem :=
  List.map fun i => match i with
    | .bind n (.fn get set) => .bind n (.fn get (g n set))
    | i => i

theorem withSetters_facts (g : String → Js → Js) : ∀ is : List BItem,
    staticText "type" (withSetters g is) = staticText "type" is ∧
      valueAttr (withSetters g is) = valueAttr is ∧ (withSetters g is).any isSpread = is.any isSpread
  | [] => ⟨rfl, rfl, rfl⟩
  | i :: is => by
    obtain ⟨h1, h2, h3⟩ := withSetters_facts g is
    simp only [withSetters] at h1 h2 h3
    match i with
    | .bind n (.fn a b) | .bind n (.place a) | .spread a =>
      simp [withSetters, staticText, valueAttr, h1, h2, h3, isSpread]
    | .plain a =>
      cases a with
      | attr n v => cases v <;> simp [withSetters, staticText, valueAttr, h1, h2, h3]
      | _ => simp [withSetters, staticText, valueAttr, h1, h2, h3]

theorem startTag_setters (S : BCtx V) (ns : Ns) (tag : String) (dyn : Bool) (is : List BItem)
    (sc : Scope V) (g : String → Js → Js) :
    startTag S ns tag dyn (withSetters g is) sc = startTag S ns tag dyn is sc := by
  obtain ⟨h1, h2, h3⟩ := withSetters_facts g is
  simp only [startTag, h3]
  rw [steps_items S ns tag _ _ is sc h1 h2]
  generalize (dyn || is.any isSpread) = sp
  have : ∀ (js : List BItem) (acc : Start V),
      steps S ns tag sp is sc (withSetters g js) acc = steps S ns tag sp is sc js acc := by
    intro js
    induction js with
    | nil => intro acc; rfl
    | cons j js ih =>
      intro acc
      simp only [withSetters, List.map_cons, steps] at ih ⊢
      simp only [ih]
      congr 1
      cases j with
      | bind n b => cases b <;> rfl
      | _ => rfl
  exact this is {}

/-- **The setter is not used** (bind.server.function): a component whose function bindings have any other
    setters, in the template and in every component and snippet that it renders, has the same output or
    exception, and makes the same calls. -/
theorem server_setters (P : BProg) (S : BCtx V) (Mk : Markers) (g : String → Js → Js) (fuel : Nat)
    (sc : Scope V) (ns : List BNode) :
    bssr (mapP (fun _ => withSetters g) P) S Mk fuel sc (mapL (fun _ => withSetters g) ns) =
      bssr P S Mk fuel sc ns := by
  apply bssr_map
  constructor <;> intro ns tag is sc <;> apply startTag_setters

/-- The getters of the function bindings of a start tag that contribute to the output. -/
def tagGetters (tag : String) (items : List BItem) (is : List BItem) : List Js :=
  is.filterMap fun i => match i with
    | .bind n (.fn g _) => if contributes tag n items then some g else none
    | _ => none

/-- **Each getter is called once** (bind.server.function): rendering a start tag calls exactly the
    getters of its function bindings that contribute, in source order, once each and without arguments. -/
theorem startTag_calls {S : BCtx V} {ns : Ns} {tag : String} {dyn : Bool} {items : List BItem}
    {sc : Scope V} {t : Start V} {l l' : Calls V}
    (h : startTag S ns tag dyn items sc l = (.ok t, l')) :
    ∃ fs : List V, l' = l ++ fs.map (·, []) ∧
      fs.map (fun f => (.ok f : R V V)) = (tagGetters tag items items).map (S.srv.eval sc) := by
  have key : ∀ (is : List BItem) (acc : Start V) (l : Calls V),
      steps S ns tag (dyn || items.any isSpread) items sc is acc l = (.ok t, l') →
      ∃ fs : List V, l' = l ++ fs.map (·, []) ∧
        fs.map (fun f => (.ok f : R V V)) = (tagGetters tag items is).map (S.srv.eval sc) := by
    intro is
    induction is with
    | nil => intro acc l h; cases (M.pure_ok h).2; exact ⟨[], by simp, rfl⟩
    | cons i is ih =>
      intro acc l h
      simp only [steps] at h
      obtain ⟨a, l1, h1, h2⟩ := M.bind_ok h
      obtain ⟨fs, e1, e2⟩ := ih a l1 h2
      have step : ∃ gs : List V, l1 = l ++ gs.map (·, []) ∧
          gs.map (fun f => (.ok f : R V V)) = (tagGetters tag items [i]).map (S.srv.eval sc) := by
        match i with
        | .bind n b =>
          cases hc : contributes tag n items with
          | false =>
            simp only [itemStep, bindStep_skip S ns tag items sc acc n b hc] at h1
            cases (M.pure_ok h1).2
            exact ⟨[], by simp, by cases b <;> simp [tagGetters, hc]⟩
          | true =>
            -- the value of the binding is evaluated once, and nothing else makes a call
            have hv : ∃ sv, bindVal S sc b l = (.ok sv, l1) := by
              simp only [contributes, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
                Bool.and_eq_false_iff, beq_eq_false_iff_ne, Option.isNone_eq_false_iff,
                Option.isSome_iff_exists] at hc
              obtain ⟨⟨c1, c2⟩, c3⟩ := hc
              simp only [itemStep, bindStep] at h1
              rw [ite_eq_right c1, ite_eq_right (by
                rintro ⟨e1, e2, e3⟩; rcases c2 with (c2 | c2) | c2
                · exact c2 e1
                · exact c2 e2
                · exact c2 e3)] at h1
              split at h1
              · rename_i hg
                rcases c3 with c3 | ⟨a, c3⟩
                · exact absurd hg c3
                · rw [c3] at h1
                  obtain ⟨sv, m1, h3, h1⟩ := M.bind_ok h1
                  obtain ⟨g, m2, h4, h1⟩ := M.bind_ok h1
                  obtain ⟨on, m3, h5, h1⟩ := M.bind_ok h1
                  cases (M.liftR_ok h4).2; cases (M.liftR_ok h5).2; cases (M.pure_ok h1).2
                  exact ⟨sv, h3⟩
              · obtain ⟨sv, m1, h3, h1⟩ := M.bind_ok h1
                refine ⟨sv, ?_⟩
                split at h1
                · obtain ⟨c, m2, h4, h1⟩ := M.bind_ok h1
                  cases (M.liftR_ok h4).2; cases (M.pure_ok h1).2; exact h3
                · split at h1
                  · split at h1
                    · obtain ⟨c, m2, h4, h1⟩ := M.bind_ok h1
                      cases (M.liftR_ok h4).2; cases (M.pure_ok h1).2; exact h3
                    · cases (M.pure_ok h1).2; exact h3
                  · obtain ⟨c, m2, h4, h1⟩ := M.bind_ok h1
                    cases (M.liftR_ok h4).2; cases (M.pure_ok h1).2; exact h3
            obtain ⟨sv, hv⟩ := hv
            cases b with
            | place e => cases (M.liftR_ok hv).2; exact ⟨[], by simp, by simp [tagGetters]⟩
            | fn g s =>
              obtain ⟨f, m1, h3, h4⟩ := M.bind_ok hv
              obtain ⟨h5, h6⟩ := M.liftR_ok h3
              cases h6
              exact ⟨[f], (M.callFn_ok h4).2, by simp [tagGetters, hc, h5]⟩
        | .spread _ =>
          simp only [itemStep] at h1
          cases (M.liftR_ok h1).2; exact ⟨[], by simp, rfl⟩
        | .plain (.event _ _) =>
          simp only [itemStep] at h1
          cases (M.pure_ok h1).2; exact ⟨[], by simp, rfl⟩
        | .plain (.attr _ _) | .plain (.classAttr _ _) | .plain (.styleAttr _)
        | .plain (.classDir _ _) | .plain (.styleDir _ _ _) =>
          simp only [itemStep] at h1
          cases (M.liftR_ok h1).2; exact ⟨[], by simp, rfl⟩
      obtain ⟨gs, e3, e4⟩ := step
      refine ⟨gs ++ fs, by rw [e1, e3]; simp, ?_⟩
      have : tagGetters tag items (i :: is) = tagGetters tag items [i] ++ tagGetters tag items is := by
        simp only [tagGetters]
        rw [← List.filterMap_append]; rfl
      rw [this, List.map_append, List.map_append, e4, e2]
  exact key items {} l h

mutual
/-- The getters of the function bindings in a node that the server renders, at any depth. -/
def gettersN : BNode → List Js
  | .element _ tag is cs => tagGetters tag is is ++ gettersL cs
  | .dynamic _ _ is cs => tagGetters "" is is ++ gettersL cs
  | .ifb _ c a => gettersL c ++ gettersL a
  | .each _ _ _ b f => gettersL b ++ gettersL f
  | .key b => gettersL b
  | .await _ p _ t => gettersL p ++ gettersL t
  | .boundary _ cs => gettersL cs
  | _ => []
/-- `gettersN` of each node. -/
def gettersL : List BNode → List Js
  | [] => []
  | n :: ns => gettersN n ++ gettersL ns
end

/-- The getters of a program and a template. -/
def getters (P : BProg) (ns : List BNode) : List Js :=
  gettersL ns ++ P.snippets.flatMap (fun s => gettersL s.2.body) ++ P.comps.flatMap (fun c => gettersL c.2.body)

/-- A computation that only adds calls that satisfy `Q`, whatever its result. -/
def Logs {α : Type} (Q : V × List V → Prop) (x : M V α) : Prop :=
  ∀ l, ∃ a, (x l).2 = l ++ a ∧ ∀ c ∈ a, Q c

section logs
variable {Q : V × List V → Prop} {α β : Type}

theorem Logs.pure (a : α) : Logs Q (pure a : M V α) := fun l => ⟨[], by simp [Pure.pure], by simp⟩

theorem Logs.lift (r : R V α) : Logs Q (liftR r) := fun l => ⟨[], by simp [liftR], by simp⟩

theorem Logs.bind {x : M V α} {f : α → M V β} (h1 : Logs Q x) (h2 : ∀ a, Logs Q (f a)) :
    Logs Q (x >>= f) := by
  intro l
  obtain ⟨a, ha, hq⟩ := h1 l
  simp only [Bind.bind]
  split
  · rename_i v l1 e
    obtain ⟨b, hb, hq'⟩ := h2 v l1
    rw [e] at ha
    simp only at ha
    exact ⟨a ++ b, by rw [hb, ha, List.append_assoc], fun c hc =>
      (List.mem_append.mp hc).elim (hq c) (hq' c)⟩
  · rename_i v l1 e
    rw [e] at ha; exact ⟨a, ha, hq⟩

theorem Logs.catchJs {x : M V α} {ok : α → M V α} {h : V → M V α} (h1 : Logs Q x)
    (h2 : ∀ a, Logs Q (ok a)) (h3 : ∀ e, Logs Q (h e)) : Logs Q (catchJs x ok h) := by
  intro l
  obtain ⟨a, ha, hq⟩ := h1 l
  simp only [Pkg11Bindings04.catchJs]
  split <;> rename_i v l1 e <;> rw [e] at ha <;> simp only at ha
  · obtain ⟨b, hb, hq'⟩ := h2 v l1
    exact ⟨a ++ b, by rw [hb, ha, List.append_assoc], fun c hc =>
      (List.mem_append.mp hc).elim (hq c) (hq' c)⟩
  · obtain ⟨b, hb, hq'⟩ := h3 v l1
    exact ⟨a ++ b, by rw [hb, ha, List.append_assoc], fun c hc =>
      (List.mem_append.mp hc).elim (hq c) (hq' c)⟩
  · exact ⟨a, ha, hq⟩

theorem Logs.mapB {f : α → M V β} (h : ∀ a, Logs Q (f a)) : ∀ l : List α, Logs Q (mapB f l)
  | [] => Logs.pure _
  | a :: l => (h a).bind fun _ => (Logs.mapB h l).bind fun _ => Logs.pure _

theorem Logs.ite {c : Prop} [Decidable c] {x y : M V α} (h1 : c → Logs Q x) (h2 : ¬ c → Logs Q y) :
    Logs Q (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

end logs

/-- A call of a getter: the function is the value of an expression of `G`, in some scope, and it is called
    without arguments. -/
def GetterCall (S : BCtx V) (G : List Js) (c : V × List V) : Prop :=
  c.2 = [] ∧ ∃ sc, ∃ g ∈ G, S.srv.eval sc g = .ok c.1

theorem bindVal_logs (S : BCtx V) (sc : Scope V) (G : List Js) (b : BExpr)
    (h : ∀ g s, b = .fn g s → g ∈ G) : Logs (GetterCall S G) (bindVal S sc b) := by
  cases b with
  | place e => exact Logs.lift _
  | fn g s =>
    intro l
    simp only [bindVal, Bind.bind, liftR]
    split
    · rename_i f l1 e
      simp only [Prod.mk.injEq] at e
      obtain ⟨hf, rfl⟩ := e
      exact ⟨[(f, [])], by simp [callFn], by
        intro c hc; rw [List.mem_singleton.mp hc]; exact ⟨rfl, sc, g, h g s rfl, hf⟩⟩
    · rename_i e l1 h1; simp only [Prod.mk.injEq] at h1; exact ⟨[], by simp [h1.2], by simp⟩

theorem bindStep_logs (S : BCtx V) (ns : Ns) (tag : String) (items : List BItem) (sc : Scope V)
    (acc : Start V) (n : String) (b : BExpr) (G : List Js)
    (h : contributes tag n items = true → ∀ g s, b = .fn g s → g ∈ G) :
    Logs (GetterCall S G) (bindStep S ns tag items sc acc n b) := by
  cases hc : contributes tag n items with
  | false => rw [bindStep_skip S ns tag items sc acc n b hc]; exact Logs.pure _
  | true =>
    have hv := bindVal_logs S sc G b (h hc)
    simp only [bindStep]
    refine .ite (fun _ => .pure _) fun _ => .ite (fun _ => .pure _) fun _ => .ite (fun _ => ?_) fun _ => ?_
    · cases valueAttr items with
      | none => exact .pure _
      | some a => exact hv.bind fun _ => (Logs.lift _).bind fun _ => (Logs.lift _).bind fun _ => .pure _
    · refine hv.bind fun _ => .ite (fun _ => (Logs.lift _).bind fun _ => .pure _) fun _ =>
        .ite (fun _ => .ite (fun _ => (Logs.lift _).bind fun _ => .pure _) fun _ => .pure _) fun _ =>
          (Logs.lift _).bind fun _ => .pure _

theorem startTag_logs (S : BCtx V) (ns : Ns) (tag : String) (dyn : Bool) (items : List BItem)
    (sc : Scope V) (G : List Js)
    (h : ∀ n g s, .bind n (.fn g s) ∈ items → contributes tag n items = true → g ∈ G) :
    Logs (GetterCall S G) (startTag S ns tag dyn items sc) := by
  have key : ∀ (is : List BItem) (acc : Start V), (∀ i ∈ is, i ∈ items) →
      Logs (GetterCall S G) (steps S ns tag (dyn || items.any isSpread) items sc is acc) := by
    intro is
    induction is with
    | nil => intro acc _; exact .pure _
    | cons i is ih =>
      intro acc hi
      refine Logs.bind ?_ fun a => ih a fun j hj => hi j (List.mem_cons_of_mem _ hj)
      match i with
      | .bind n b =>
        exact bindStep_logs S ns tag items sc acc n b G fun hc g s hb =>
          h n g s (hb ▸ hi _ List.mem_cons_self) hc
      | .spread _ => exact .lift _
      | .plain (.event _ _) => exact .pure _
      | .plain (.attr _ _) | .plain (.classAttr _ _) | .plain (.styleAttr _)
      | .plain (.classDir _ _) | .plain (.styleDir _ _ _) => exact .lift _
  exact key items {} fun _ h => h

theorem mem_tagGetters {tag n : String} {items is : List BItem} {g s : Js}
    (h : .bind n (.fn g s) ∈ is) (hc : contributes tag n items = true) : g ∈ tagGetters tag items is := by
  simp only [tagGetters, List.mem_filterMap]
  exact ⟨_, h, by simp [hc]⟩

section calls
variable (P : BProg) (S : BCtx V) (Mk : Markers) {L : Type} (G : List Js)
  (call : Option (Sel V) → Scope V → List BNode → M V (List (DNode L)))
  (hc : ∀ sel sc ns, (∀ g ∈ gettersL ns, g ∈ G) → Logs (GetterCall S G) (call sel sc ns))
  (hs : ∀ sid d, P.snippets.lookup sid = some d → ∀ g ∈ gettersL d.body, g ∈ G)
  (hp : ∀ n d, P.comps.lookup n = some d → ∀ g ∈ gettersL d.body, g ∈ G)
include hc hs hp

mutual
theorem bNode_logs : ∀ (n : BNode) (sel : Option (Sel V)) (sc : Scope V), (∀ g ∈ gettersN n, g ∈ G) →
    Logs (GetterCall S G) (bNode P S Mk call sel sc n)
  | .text ps, _, _, _ => by simp only [bNode]; exact .lift _
  | .html e, _, _, _ => by simp only [bNode]; exact .lift _
  | .element ns tag is cs, sel, sc, h => by
    simp only [gettersN, List.mem_append] at h
    simp only [bNode]
    refine (startTag_logs S ns tag false is sc G fun n g s hi hcn =>
      h g (.inl (mem_tagGetters hi hcn))).bind fun t => ?_
    cases contentOf tag cs.isEmpty t with
    | some c => exact (Logs.pure _).bind fun _ => (Logs.lift _).bind fun _ => .pure _
    | none => exact (Logs.lift _).bind fun s =>
        (bList_logs cs _ s fun g hg => h g (.inr hg)).bind fun _ => (Logs.lift _).bind fun _ => .pure _
  | .dynamic ns te is cs, sel, sc, h => by
    simp only [gettersN, List.mem_append] at h
    simp only [bNode]
    refine (Logs.lift _).bind fun v => .ite (fun _ => ?_) fun _ => .pure _
    cases S.srv.string? v with
    | none => exact .lift _
    | some t =>
      refine (startTag_logs S _ _ true is sc G fun n g s hi hcn => h g (.inl ?_)).bind fun st => ?_
      · refine mem_tagGetters hi ?_
        simp only [contributes, Bool.not_eq_true', Bool.or_eq_false_iff] at hcn ⊢
        exact ⟨⟨hcn.1.1, by simp⟩, hcn.2⟩
      · cases contentOf (normTag (creationNs ns t) t) cs.isEmpty st with
        | some c => exact (Logs.pure _).bind fun _ => (Logs.lift _).bind fun _ => .pure _
        | none => exact (Logs.lift _).bind fun s =>
            (bList_logs cs _ s fun g hg => h g (.inr hg)).bind fun _ => (Logs.lift _).bind fun _ => .pure _
  | .ifb t c a, sel, sc, h => by
    simp only [gettersN, List.mem_append] at h
    simp only [bNode]
    exact (Logs.lift _).bind fun _ => .ite
      (fun _ => (Logs.lift _).bind fun s => (bList_logs c sel s fun g hg => h g (.inl hg)).bind fun _ => .pure _)
      (fun _ => (Logs.lift _).bind fun s => (bList_logs a sel s fun g hg => h g (.inr hg)).bind fun _ => .pure _)
  | .each e x i b fb, sel, sc, h => by
    simp only [gettersN, List.mem_append] at h
    simp only [bNode]
    exact (Logs.lift _).bind fun _ => (Logs.lift _).bind fun _ => (Logs.lift _).bind fun _ => .ite
      (fun _ => (Logs.lift _).bind fun s => (bList_logs fb sel s fun g hg => h g (.inr hg)).bind fun _ => .pure _)
      (fun _ => (Logs.mapB (fun s0 => (Logs.lift _).bind fun s =>
        bList_logs b sel s fun g hg => h g (.inl hg)) _).bind fun _ => .pure _)
  | .key b, sel, sc, h => by
    simp only [gettersN] at h
    simp only [bNode]
    exact (Logs.lift _).bind fun s => (bList_logs b sel s h).bind fun _ => .pure _
  | .await e p tp t, sel, sc, h => by
    simp only [gettersN, List.mem_append] at h
    simp only [bNode]
    exact (Logs.lift _).bind fun _ => .ite
      (fun _ => (Logs.lift _).bind fun s => (bList_logs p sel s fun g hg => h g (.inl hg)).bind fun _ => .pure _)
      (fun _ => (Logs.lift _).bind fun _ => (Logs.lift _).bind fun s =>
        (bList_logs t sel s fun g hg => h g (.inr hg)).bind fun _ => .pure _)
  | .snippet _ _, _, _, _ => by simp only [bNode]; exact .pure _
  | .constTag _ _, _, _, _ => by simp only [bNode]; exact .pure _
  | .render c as o, sel, sc, _ => by
    simp only [bNode]
    cases sc.lookup c with
    | none => exact .ite (fun _ => .pure _) fun _ => .lift _
    | some x =>
      cases x with
      | val v => exact .ite (fun _ => .pure _) fun _ => .lift _
      | snip sid clo =>
        refine (Logs.lift _).bind fun _ => ?_
        cases hd : P.snippets.lookup sid with
        | none => exact .lift _
        | some d => exact (Logs.lift _).bind fun s => (hc sel s d.body (hs sid d hd)).bind fun _ => .pure _
  | .comp n ps ss th, sel, sc, _ => by
    simp only [bNode]
    refine (Logs.lift _).bind fun _ => ?_
    cases hd : P.comps.lookup n with
    | none => exact .lift _
    | some d => exact (Logs.lift _).bind fun s => (hc sel s d.body (hp n d hd)).bind fun _ => .pure _
  | .boundary fl cs, sel, sc, h => by
    simp only [gettersN] at h
    simp only [bNode]
    refine .catchJs ((Logs.lift _).bind fun s => bList_logs cs sel s h) (fun _ => .pure _) fun e => ?_
    cases fl with
    | none => exact .lift _
    | some sid =>
      cases S.transformError with
      | none => exact .lift _
      | some tf =>
        cases hd : P.snippets.lookup sid with
        | none => simp only [hd]; exact .lift _
        | some d =>
          simp only [hd]
          exact (Logs.lift _).bind fun _ => (Logs.lift _).bind fun s =>
            (hc sel s d.body (hs sid d hd)).bind fun _ => .pure _
theorem bList_logs : ∀ (ns : List BNode) (sel : Option (Sel V)) (sc : Scope V), (∀ g ∈ gettersL ns, g ∈ G) →
    Logs (GetterCall S G) (bList P S Mk call sel sc ns)
  | [], _, _, _ => by simp only [bList]; exact .pure _
  | n :: ns, sel, sc, h => by
    simp only [gettersL, List.mem_append] at h
    simp only [bList]
    exact (bNode_logs n sel sc fun g hg => h g (.inl hg)).bind fun _ =>
      (bList_logs ns sel sc fun g hg => h g (.inr hg)).bind fun _ => .pure _
end

end calls

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by cases h
  | (k, v) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e; cases h; rw [beq_iff_eq] at e; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- **Only getters are called, without arguments** (bind.server.function): every call that rendering a
    component makes for its bindings, whether it succeeds or throws, is a call without arguments of the
    value of a getter expression of a function binding that contributes to the output. No setter is called
    (and by `server_setters` none is even evaluated), and no getter of a binding that the table marks
    "no". -/
theorem server_calls (P : BProg) (S : BCtx V) (Mk : Markers) (fuel : Nat) (sc : Scope V)
    (ns : List BNode) (l : Calls V) :
    ∃ added, (bssr P S Mk fuel sc ns l).2 = l ++ added ∧ ∀ c ∈ added, GetterCall S (getters P ns) c := by
  have hs : ∀ sid d, P.snippets.lookup sid = some d → ∀ g ∈ gettersL d.body, g ∈ getters P ns := by
    intro sid d hd g hg
    simp only [getters, List.mem_append, List.mem_flatMap]
    exact .inl (.inr ⟨_, mem_of_lookup hd, hg⟩)
  have hp : ∀ n d, P.comps.lookup n = some d → ∀ g ∈ gettersL d.body, g ∈ getters P ns := by
    intro sid d hd g hg
    simp only [getters, List.mem_append, List.mem_flatMap]
    exact .inr ⟨_, mem_of_lookup hd, hg⟩
  have key : ∀ (n : Nat) (sel : Option (Sel V)) (sc : Scope V) (ms : List BNode),
      (∀ g ∈ gettersL ms, g ∈ getters P ns) →
      Logs (GetterCall S (getters P ns)) (bRender (L := Unit) P S Mk n sel sc ms) := by
    intro n
    induction n with
    | zero => intro _ _ _ _; exact .lift _
    | succ n ih =>
      intro sel sc ms hm
      exact (Logs.lift _).bind fun s => bList_logs P S Mk _ _ ih hs hp ms sel s hm
  exact ((key fuel none sc ns fun g hg => by
    simp only [getters, List.mem_append]; exact .inl (.inl hg)).bind fun _ => .pure _) l

end SvelteSSR.Pkg11Bindings04
