/-
  Annex D.7 (SvelteSSR), work package 00-front-25: the template language with element properties, bindings, handlers with an
  event object and the other constructs that packages 00-front-19 and 00-front-23 leave out (conformance.runtime.client,
  conformance.profile.hydration).

  `Yx` is `Sx` with a start tag made of parts (`Part`) and with `<title>` in `<svelte:head>`, a render tag whose snippet is an expression,
  and two snippets that render each other. `Yx.lower` translates it to `Sx`:

  * a property (`value`, `checked`, `muted`) is an attribute with a name of its own (`propName`), and a binding is such a property with a
    listener for the event of the binding (sec-bindproperty): `bind:value={x}` is the function binding
    `bind:value={() => x, (v) => x = v}`. The views of `Pkg00Front25View` read them;
  * the functions of handlers are translated by `encL`;
  * attachment expressions that change, and the `update` of an action, are blocks and effects in the element after its content;
  * a `<title>` is an element with the name `titleTag` and an effect that sets the title (svelte-head.title.client).
-/
import SvelteSSR.Pkg00Front25Run

namespace SvelteSSR.Pkg00Front25

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## The parts of a start tag -/

/-- A property that an attribute sets on the client. -/
inductive PropA where
  | value | checked | muted
deriving DecidableEq, Repr, Inhabited

/-- Its name. -/
def PropA.name : PropA → String
  | .value => "value" | .checked => "checked" | .muted => "muted"

/-- An attribute whose value that is no String is converted by the property with its name: `hidden` (present or not), `translate`
    ("yes" or "no"), and `draggable` and `spellcheck` ("true" or "false"). -/
inductive Conv where
  | hidden | translate | draggable | spellcheck
deriving DecidableEq, Repr, Inhabited

/-- Its name. -/
def Conv.name : Conv → String
  | .hidden => "hidden" | .translate => "translate" | .draggable => "draggable" | .spellcheck => "spellcheck"

/-- What a binding binds: `value` of an input, a textarea or a select, `value` of a number input, `checked`, `group` of a radio button
    with the value `v`, `group` of a checkbox, `open`, `muted`. -/
inductive Bind where
  | value | number | checked | radio (v : Exp) | box | open | muted
deriving Repr, Inhabited

/-- A part of a start tag.
    * `attr`: an attribute, a directive or a spread attribute; `conv`: an attribute with a conversion;
    * `clsVar`, `spreadVar`: `class={xs}` and `{...o}` for a variable whose value is the array or the object number `o` of a table;
    * `prop`: an attribute that sets a property;
    * `bind`: a function binding with a getter and a setter, whose value is a field of the event (`Fld`);
    * `ref`: `bind:this={x}`, where the element is seen as the String `name`;
    * `on`: an event attribute; `spreadOn`: `{...{ on<type>: c ? fn : undefined }}`;
    * `hook`: an attachment or an action without `update`;
    * `updated`: `use:a={e}` with an `update` function that logs `l` with the new value;
    * `attachIf`: `{@attach c ? f : g}`; `attachKey`: `{@attach f(e)}`, where `f` gives one function for each value
      (attach.change, attach.same). -/
inductive Part where
  | attr (a : AttrX)
  | conv (c : Conv) (e : Exp)
  | clsVar (table : List (List CItem)) (o : Exp)
  | spreadVar (table : List (List (String × Exp))) (o : Exp)
  | prop (p : PropA) (e : Exp)
  | bind (b : Bind) (get : Exp) (put : List HA)
  | ref (x : Nat) (name : String)
  | on (type : String) (cap : Bool) (fn : List HA)
  | spreadOn (type : String) (cap : Bool) (c : Exp) (fn : List HA)
  | hook (h : Hook)
  | updated (l : Nat) (e : Exp)
  | attachIf (c : Exp) (a b : Hook)
  | attachKey (e : Exp) (h : Hook)
deriving Repr, Inhabited

/-- The value of an expression is a String: only a String is the same as itself with an empty String after it. -/
def isStr (e : Exp) : Exp := .eq (.cat e (.lit (.str ""))) e

/-- `a` or `b`, `e` itself if it is a String, and nothing for undefined. -/
def words (a b : String) (e : Exp) : Exp :=
  .cond (isStr e) e (.cond (.eq e (.lit .undef)) (.lit .undef) (.cond e (.lit (.str a)) (.lit (.str b))))

/-- The attribute of a conversion as an expression. -/
def Conv.exp (e : Exp) : Conv → Exp
  | .hidden => .un .present e
  | .translate => words "yes" "no" e
  | .draggable | .spellcheck => words "true" "false" e

/-- The attribute of a conversion for a value (attr.runtime.property). -/
def Conv.val (v : Val) : Conv → Val
  | .hidden => match v with
    | .str s => .str s
    | v => if v.truthy then .str "" else .undef
  | .translate => match v with
    | .str s => .str s
    | .undef => .undef
    | v => .str (if v.truthy then "yes" else "no")
  | .draggable | .spellcheck => match v with
    | .str s => .str s
    | .undef => .undef
    | v => .str (if v.truthy then "true" else "false")

/-- The expression number `o` of a table, from the number `i`. -/
def pickExp (o : Exp) : Nat → List Exp → Exp
  | _, [] => .lit .undef
  | i, e :: es => .cond (.eq o (.lit (.num i))) e (pickExp o (i + 1) es)

/-- The object number `o` of a table, from the number `i`. -/
def pickObj (o : Exp) : Nat → List (List (String × Exp)) → Obj
  | _, [] => .lit []
  | i, ps :: rest => .cond (.eq o (.lit (.num i))) (.lit ps) (pickObj o (i + 1) rest)

/-- The name of the property of a binding, its value, and the type of the event that calls the setter (sec-bind-targets). -/
def Bind.parts (get : Exp) : Bind → String × Exp × String
  | .value => (propName .bound "value", get, "input")
  | .number => (propName .number "value", get, "input")
  | .checked => (propName .bound "checked", .un .bool get, "change")
  | .radio v => (propName .bound "checked", .un .bool (.eq get v), "change")
  | .box => (propName .bound "group", get, "change")
  | .open => (propName .bound "open", .un .bool get, "toggle")
  | .muted => (propName .bound "muted", .un .bool get, "volumechange")

/-- The attributes of a part. A boolean property is there or not. -/
def Part.attrs : Part → List AttrX
  | .attr a => [a]
  | .conv c e => [.attr c.name (c.exp e)]
  | .clsVar table o => [.attr "class" (pickExp o 0 (table.map fun xs => .un .strip (itemsExp xs)))]
  | .spreadVar table o => [.spread (pickObj o 0 table)]
  | .prop p e => [.attr (propName .plain p.name) (if p = .value then e else .un .bool e)]
  | .bind b get _ => [.attr (b.parts get).1 (b.parts get).2.1]
  | .spreadOn type cap c _ => [.spread (.lit []), .attr (" ?" ++ type ++ if cap then "capture" else "") (.un .bool c)]
  | _ => []

/-- The listeners of a part. A binding of a `select` listens to `change`. -/
def Part.hnds (tag : String) : Part → List (Hnd (List Act))
  | .bind b get put => [⟨"!" ++ (if tag = "select" then "change" else (b.parts get).2.2), false, encL put⟩]
  | .on type cap fn => [⟨type, cap, encL fn⟩]
  | .spreadOn type cap _ fn => [⟨"?" ++ type, cap, encL fn⟩]
  | _ => []

/-- The part is a binding, whose listeners come before the others (event.attach.after-bindings). -/
def Part.isBind : Part → Bool
  | .bind .. => true
  | _ => false

/-- The attachments and actions of a part. -/
def Part.hooks : Part → List Hook
  | .hook h => [h]
  | .ref x name => [⟨true, updateLabel, [.set x (.lit (.str name))], false⟩]
  | _ => []

/-- Marks the branches of `{@attach e}` with a value that changes. That effect is no block effect: RunEagerBlocks (sec-runeagerblocks) does not
    run it again, and the change waits for the traversal of the next batch. No program has a promise with this number. -/
def managed : Stmt := .state (.lit (.prom 4294967295))

/-- What a part puts after the content of the element. `seenEvs` shows which runs of the effect with `updateLabel` call `update`; the user effect with `startLabel` runs when the action does. -/
def Part.inner : Part → List Sx
  | .updated l e => [.comp [] [.eff .pre updateLabel [.log l e] true, .eff .user startLabel [] false] []]
  | .attachIf c a b => [.ifb c [.comp [] [a.stmt, managed] []] [.comp [] [b.stmt, managed] []]]
  | .attachKey e h => [.key e [.comp [] [h.stmt, managed] []]]
  | _ => []

/-! ## Templates -/

/-- A template node: those of `Sx`, with parts in the start tags, and
    * `title`: `<title>` in `<svelte:head>`;
    * `pick`: `{@render (c ? s : t)(args)}` for the snippets number `i` and `j`;
    * `two`: two snippets with `n` parameters whose bodies can render both; they are one snippet of the scope, and their bodies
      have one more variable, which says which one it is;
    * `renderTwo`: a render tag for the first or the second of them. -/
inductive Yx where
  | text (e : Exp)
  | html (e : Exp)
  | el (tag : String) (parts : List Part) (kids : List Yx)
  | dyn (this : Exp) (parts : List Part) (kids : List Yx)
  | ifb (c : Exp) (a b : List Yx)
  | each (keyed : Bool) (e : Exp) (body : List Yx)
  | key (e : Exp) (body : List Yx)
  | const (e : Exp) (rest : List Yx)
  | snippet (n : Nat) (body : List Yx) (rest : List Yx)
  | srec (n : Nat) (body : List Yx) (rest : List Yx)
  | render (i : Nat) (args : List Exp)
  | boundary (kids : List Yx)
  | comp (props : List (Exp × Bool)) (script : List Stmt) (body : List Yx)
  | title (e : Exp)
  | pick (c : Exp) (i j : Nat) (args : List Exp)
  | two (n : Nat) (a b : List Yx) (rest : List Yx)
  | renderTwo (i : Nat) (first : Bool) (n : Nat) (args : List Exp)
deriving Repr, Inhabited

/-- A component. -/
structure AppY where
  props : List Val
  script : List Stmt
  body : List Yx
  fuel : Nat := 0
deriving Repr, Inhabited

/-- The bindings first, then the other parts. -/
def ordered (ps : List Part) : List Part := ps.filter Part.isBind ++ ps.filter (fun p => !p.isBind)

/-- The attributes of a start tag. `html`: the element has only an `{@html}` tag. -/
def attrsY (tag : String) (html : Bool) (ps : List Part) : List AttrX :=
  ps.flatMap Part.attrs ++ if html && tag == "table" then [.attr onlyName (.lit (.str ""))] else []

/-- The only child is an `{@html}` tag. -/
def onlyHtml : List Yx → Bool
  | [.html _] => true
  | _ => false

mutual
/-- A template node as nodes of `Sx`, in a scope with `m` variables. The namespaces and the order of special elements come from `page`. -/
def Yx.lower (m : Nat) : Yx → List Sx
  | .text e => [.text e]
  | .html e => [.html .html e]
  | .el tag ps kids =>
    [.el tag (attrsY tag (onlyHtml kids) ps) ((ordered ps).flatMap (Part.hnds tag)) (ps.flatMap Part.hooks)
      (lowerY m kids ++ ps.flatMap Part.inner)]
  | .dyn e ps kids =>
    [.dyn .html e (attrsY "" false ps) ((ordered ps).flatMap (Part.hnds "")) (ps.flatMap Part.hooks)
      (lowerY (m + 1) kids ++ ps.flatMap Part.inner)]
  | .ifb c a b => [.ifb c (lowerY m a) (lowerY m b)]
  | .each keyed e body => [.each keyed e (lowerY (m + 1) body)]
  | .key e body => [.key e (lowerY (m + 1) body)]
  | .const e rest => [.const e (lowerY (m + 1) rest)]
  | .snippet n body rest => [.snippet n (lowerY (m + n) body) (lowerY m rest)]
  | .srec n body rest => [.srec n (lowerY (m + n) body) (lowerY m rest)]
  | .render i args => [.render i args]
  | .boundary kids => [.boundary (lowerY m kids)]
  | .comp props script body => [.comp props script (lowerY (m + props.length + decls script) body)]
  | .title e => [.el titleTag [] [] [] [.text e], .comp [] [.eff .user titleLabel [.log titleLabel e] false] []]
  | .pick c i j args => [.ifb c [.render i args] [.render j args]]
  | .two n a b rest => [.srec (n + 1) [.ifb (.var (m + n)) (lowerY (m + n + 1) a) (lowerY (m + n + 1) b)] (lowerY m rest)]
  | .renderTwo i first n args => [.render i ((List.range n).map (fun j => args[j]?.getD (.lit .undef)) ++ [.lit (.bool first)])]

/-- `lower` of a fragment. -/
def lowerY (m : Nat) : List Yx → List Sx
  | [] => []
  | t :: ts => t.lower m ++ lowerY m ts
end

/-- The component for the machine, with its namespaces and its special elements in their places. -/
def AppY.lower (p : AppY) : AppX := page ⟨p.props, p.script, lowerY (p.props.length + decls p.script) p.body, p.fuel⟩

/-! ## What the parts give -/

section
variable {env : Env} {S : Store}

theorem isStr_val (v : Val) : Val.bool (decide (Val.str (v.text ++ (Val.str "").text) = v)) = .bool (match v with | .str _ => true | _ => false) := by
  cases v <;> simp [Val.text]

theorem isStr_ok (e : Exp) : at' env S (isStr e) = .bool (match at' env S e with | .str _ => true | _ => false) := isStr_val _

theorem words_val (a b : String) (v : Val) :
    (if (Val.bool (match v with | .str _ => true | _ => false)).truthy = true then v
      else if (Val.bool (decide (v = .undef))).truthy = true then .undef else if v.truthy = true then .str a else .str b) =
      match v with
      | .str s => .str s
      | .undef => .undef
      | v => .str (if v.truthy then a else b) := by
  cases v with
  | bool b => cases b <;> rfl
  | num n => cases n <;> rfl
  | _ => simp [Val.truthy]

/-- **The attribute of a value that is no String** (attr.runtime.property): the expression that the machine evaluates gives what the property
    makes of the value. -/
theorem conv_ok (c : Conv) (e : Exp) : at' env S (c.exp e) = c.val (at' env S e) := by
  have h := isStr_ok (env := env) (S := S) e
  simp only [at'] at h
  cases c
  · simp only [Conv.exp, at', Exp.close, CE.eval, Conv.val]
    generalize (e.close env).eval S = v
    cases v <;> rfl
  all_goals
    simp only [Conv.exp, words, at', Exp.close, CE.eval, h, Conv.val]
    exact words_val _ _ _

theorem pickExp_ok (o : Exp) (n : Nat) (ho : at' env S o = .num n) : ∀ (es : List Exp) (i : Nat), i ≤ n →
    at' env S (pickExp o i es) = (es[n - i]?.map (at' env S)).getD .undef
  | [], _, _ => rfl
  | e :: es, i, h => by
    simp only [at'] at ho
    simp only [pickExp, at', Exp.close, CE.eval, ho]
    by_cases hi : n = i
    · subst hi; simp [Val.truthy]
    · have := pickExp_ok o n ho es (i + 1) (by omega)
      simp only [at'] at this
      rw [show n - i = (n - (i + 1)) + 1 by omega, List.getElem?_cons_succ]
      simp [Val.truthy, hi, this]

/-- **`class={xs}` for an array or an object in a variable** (sec-toclassvalue): the classes of the current one. -/
theorem clsVar_ok (table : List (List CItem)) (o : Exp) (n : Nat) (xs : List CItem) (ho : at' env S o = .num n) (hn : table[n]? = some xs) :
    at' env S (pickExp o 0 (table.map fun xs => .un .strip (itemsExp xs))) =
      if itemsClasses env S xs = [] then .undef else .str (" ".intercalate (itemsClasses env S xs)) := by
  rw [pickExp_ok o n ho _ 0 (Nat.zero_le _)]
  have hi := items_ok (env := env) (S := S) xs
  simp only [at'] at hi
  simp only [Nat.sub_zero, List.getElem?_map, hn, Option.map_some, Option.getD_some, at', Exp.close, CE.eval, hi, strip_ok]

/-- **`{...o}` for an object in a variable** (attr.spread.order): the properties of the current one. -/
theorem spreadVar_ok (o : Exp) (n : Nat) (ho : at' env S o = .num n) (name : String) : ∀ (table : List (List (String × Exp))) (i : Nat), i ≤ n →
    (pickObj o i table).val env S name = (table[n - i]?).bind fun ps => (Obj.lit ps).val env S name
  | [], _, _ => by simp [pickObj, Obj.val]
  | ps :: rest, i, h => by
    simp only [at'] at ho
    simp only [pickObj, Obj.val, at', Exp.close, CE.eval, ho]
    by_cases hi : n = i
    · subst hi; simp [Val.truthy]
    · have := spreadVar_ok o n ho name rest (i + 1) (by omega)
      rw [show n - i = (n - (i + 1)) + 1 by omega, List.getElem?_cons_succ]
      simp only [hi, decide_false, Val.num.injEq, Val.truthy, Bool.false_eq_true, ite_false, this]
      simp only [Obj.val, at']

theorem dom_cons (f : String → Val) (x : String) (ns : List String) : attrsDom ((x :: ns).map fun x => (x, f x)) =
    (if f x = .undef then [] else [(x.toList, (f x).text.toList)]) ++ attrsDom (ns.map fun x => (x, f x)) := by
  by_cases h : f x = .undef <;> simp [attrsDom, h]

theorem dom_none (q : Str → Bool) (f : String → Val) (n : String) (hv : f n = .undef) : ∀ ns : List String, (∀ x ∈ ns, q x.toList = decide (x = n)) →
    (attrsDom (ns.map fun x => (x, f x))).find? (fun a => q a.1) = none
  | [], _ => rfl
  | x :: ns, hq => by
    have hx := hq x List.mem_cons_self
    have ih := dom_none q f n hv ns fun y hy => hq y (List.mem_cons_of_mem _ hy)
    rw [dom_cons]
    split
    · exact ih
    · rename_i h
      have : x ≠ n := fun e => h (e ▸ hv)
      simp [hx, this, ih]

theorem dom_find (q : Str → Bool) (f : String → Val) (n : String) : ∀ ns : List String, n ∈ ns → (∀ x ∈ ns, q x.toList = decide (x = n)) →
    ((attrsDom (ns.map fun x => (x, f x))).find? fun a => q a.1).map (fun a => String.ofList a.2) = shownV (f n)
  | [], h, _ => by cases h
  | x :: ns, h, hq => by
    have hx := hq x List.mem_cons_self
    by_cases hv : f n = .undef
    · rw [dom_none q f n hv _ hq, shownV, hv]; rfl
    by_cases e : x = n
    · subst e
      rw [dom_cons]
      simp [hv, shownV, hx]
    · have hm : n ∈ ns := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      have ih := dom_find q f n ns hm fun y hy => hq y (List.mem_cons_of_mem _ hy)
      rw [dom_cons]
      split
      · exact ih
      · simp only [List.singleton_append, List.find?_cons, hx, e, decide_false, ih]

/-- The attributes of an element for the sources `S`, as the DOM of the source has them. -/
def shownAs (env : Env) (S : Store) (dyn : Bool) (as : List AttrX) : List (Str × Str) :=
  attrsDom ((cook dyn as).map fun a => (a.1, at' env S a.2))

theorem base_last (as bs : List AttrX) (n : String) (e : Exp) (h : ∀ a ∈ bs, a.val env S n = none) :
    baseVal env S (as ++ .attr n e :: bs) n = at' env S e := by
  have hb : bs.filterMap (AttrX.val env S n) = [] := by
    rw [List.filterMap_eq_nil_iff]; exact h
  simp [baseVal, List.filterMap_append, AttrX.val, hb]

/-- **A property of an element** (attr.runtime.value-property, bind.value.initial, bind.checked.initial): the value that the effects give it is
    that of the expression of its attribute or binding, whatever else is in the start tag, if nothing else gives the element
    this property. -/
theorem prop_value (k : Src') (p : String) (dyn : Bool) (as bs : List AttrX) (e : Exp) (hp : boolName (propName k p) = false)
    (h : ∀ a ∈ as ++ bs, ∀ j : Src', propName j p ∉ a.names) :
    effOf (shownAs env S dyn (as ++ .attr (propName k p) e :: bs)) p = shownV (at' env S e) := by
  have hq : ∀ x ∈ (((as ++ .attr (propName k p) e :: bs).flatMap AttrX.names).eraseDups),
      (decide (x.toList = (propName .plain p).toList) || decide (x.toList = (propName .bound p).toList) ||
        decide (x.toList = (propName .number p).toList)) = decide (x = propName k p) := by
    intro x hx
    have hx := List.mem_eraseDups.mp hx
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
    simp only [String.toList_inj]
    by_cases hxk : x = propName k p
    · subst hxk; cases k <;> simp
    · have ha' : a ∈ as ++ bs := by
        simp only [List.mem_append, List.mem_cons] at ha ⊢
        rcases ha with ha | ha | ha
        · exact .inl ha
        · subst ha; simp only [AttrX.names, List.mem_singleton] at hxa; exact absurd hxa hxk
        · exact .inr ha
      have hn : ∀ j : Src', x ≠ propName j p := fun j hj => h a ha' j (hj ▸ hxa)
      simp [hn]
  have hm : propName k p ∈ (((as ++ .attr (propName k p) e :: bs).flatMap AttrX.names).eraseDups) :=
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨.attr (propName k p) e, by simp, by simp [AttrX.names]⟩)
  have key := dom_find (fun x => decide (x = (propName .plain p).toList) || decide (x = (propName .bound p).toList) ||
    decide (x = (propName .number p).toList)) (fun n => at' env S (cookAt (dyn || hasSpread (as ++ .attr (propName k p) e :: bs))
      (as ++ .attr (propName k p) e :: bs) n)) _ _ hm hq
  unfold effOf shownAs cook
  rw [List.map_map]
  refine Eq.trans key ?_
  rw [cookAt_ok]
  have h1 : propName k p ≠ "class" := fun hh => by
    have := congrArg String.toList hh; cases k <;> simp [propName, Src'.char] at this
  have h2 : propName k p ≠ "style" := fun hh => by
    have := congrArg String.toList hh; cases k <;> simp [propName, Src'.char] at this
  have hb : baseVal env S (as ++ .attr (propName k p) e :: bs) (propName k p) = at' env S e := base_last as bs _ e fun a ha => by
    have := h a (List.mem_append_right _ ha) k
    cases a with
    | attr m e' => simp only [AttrX.names, List.mem_singleton] at this; simp [AttrX.val, Ne.symm this]
    | cls xs => simp only [AttrX.names, List.mem_singleton] at this; simp [AttrX.val, Ne.symm this]
    | spread o =>
      simp only [AttrX.names] at this
      simp only [AttrX.val]
      clear hm key hq h ha
      induction o with
      | lit ps =>
        simp only [Obj.val, Option.map_eq_none_iff, List.getLast?_eq_none_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
        intro q hq hh
        exact this (List.mem_map.mpr ⟨q, hq, hh⟩)
      | cond c a b iha ihb =>
        simp only [Obj.names, List.mem_append, not_or] at this
        simp only [Obj.val]
        split
        · exact iha this.1
        · exact ihb this.2
    | classDir => rfl
    | styleDir => rfl
  simp only [attrVal, h1, h2, hp, hb, ite_false, Bool.false_eq_true, shownV]
end

/-- The names of the properties satisfy the first hypothesis of `prop_value`. -/
theorem prop_names : ∀ p ∈ ["value", "checked", "group", "muted", "open"], ∀ k : Src', boolName (propName k p) = false := by
  intro p hp k
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> cases k <;> decide

/-! ## Any component of the language -/

/-- **Any component after a flush** (conformance.runtime.client): `settled_y` and `page_y` for the template language with parts. In every
    state that a component reaches, a flush that ends gives a document that is the view of what the source means for the current
    values, and a tree whose effects and handlers are those of the source. -/
theorem client_all_y (p : AppY) {s : StY} (h : ReachedY p.lower.lower s) {n : Nd} (hn : s.st.tree = some n) (k : Nat)
    (he : (opY (.flush k) s).2 = true) :
    let s' := (opY (.flush k) s).1.1
    (∃ n', s'.st.tree = some n' ∧ Settled p.lower.lower.tm s'.st.S n') ∧
      s'.body = cliL (stampL s'.ovsAt 0 (liveL true (p.lower.sem (seeA s'.st.S)).dom)) ∧
      s'.props = propsL (stampL s'.ovsAt 0 (liveL true (p.lower.sem (seeA s'.st.S)).dom)) :=
  ⟨settled_y h hn k he, (page_y h hn k he).2.2⟩

/-- **An event on any component** (conformance.runtime.client): in every state that a component reaches, the stations of the event are called
    as `Way` says, the `$state` variables get the values that the statements give that ran, and the DOM does not change before the
    next flush. -/
theorem client_event_y (p : AppY) {s : StY} (h : ReachedY p.lower.lower s) (e : Event) :
    Way (fieldsOf s e) (passiveTypes.contains e.type) (stations e s.rows) ⟨s.st.S, {}, []⟩ (fire s e) ∧
      Acts s.st.S (fire s e).done (logged (runFn none true (fire s e).done s.st.S).evs) (fireSt s e).1.st.S ∧
      (fireSt s e).1.raw = s.raw :=
  ⟨fire_way s e, event_y (reachY_ok h) e, event_dom s e⟩

/-- **A write to any component** (conformance.runtime.client): it changes the variable and nothing else, and the document only after a
    flush. -/
theorem client_write_y (p : AppY) {s : StY} (h : ReachedY p.lower.lower s) (x : Src) (v : Val) :
    ((opY (.write x v) s).1.1.st.S.val (.get x)).v = v ∧
      (∀ y, y ≠ x → (opY (.write x v) s).1.1.st.S.val (.get y) = s.st.S.val (.get y)) ∧
      (opY (.write x v) s).1.1.raw = s.raw ∧ YOk p.lower.lower.tm (opY (.write x v) s).1.1 := by
  refine ⟨(client_write s.st x v).1, (client_write s.st x v).2, ?_, opY_ok (reachY_ok h) _⟩
  simp only [StY.raw, opY, opRun]
  cases s.st.tree with
  | none => rfl
  | some n => simp only [dom_map (same_mark _ _ _)]

end SvelteSSR.Pkg00Front25
