/-
  Annex D.6 (SvelteRender), events on components with the scopes of rendering tracked (chapter 12:
  sec-event-callback-props, event.component.no-listener; chapter 15: sec-component-instantiation,
  component.props.names; chapter 06: sec-props-rune).

  `listener_provenance` (`Rows1112Comp.lean`) says that every listener is the value of an event
  attribute in some scope; it does not say which. Here the scopes that `render` builds are tracked:
  `fragScope` (const tags and snippet blocks), `itemScope` (each items), the bindings of await
  clauses, `snippetScope` (render tags and failed snippets) and `propScope` (the props of a
  component instance). A value `f` is followed through them as a "taint" `T` (the values from which
  `f` is reachable, `T f`), with the names `U` whose bindings may hold tainted values (the props of
  a component that receive `f`).

  The hypotheses on the evaluation of JavaScript (`Local`) say that an expression of the program
  (`Ok`, for instance every expression that does not reference a name of `U`) evaluated in a scope
  whose bindings outside `U` are untainted (`CE`) gives an untainted value, and that the binding of
  patterns, the elements of a collection and the values of a settled promise of untainted values
  are untainted. These are properties of ECMAScript evaluation (an expression reaches only the
  values of its free variables, of the global environment and the values it creates) assumed of the
  oracle `RCtx.eval`, not axioms; the global environment and the script of a component are part of
  the oracle, so `Ok` must exclude the expressions that reach `f` through them.

  Main theorem (`comp_unused_prop_no_listener`, event.component.no-listener): when a component
  instance receives `f` only through props whose names are in `U`, and the component's template
  and the components and snippets it renders evaluate only `Ok` expressions (they do not use those
  props), no element of the forest it renders has a listener from which `f` is reachable, so no
  event dispatched on such an element calls `f` through a listener. `comp_unused_prop_example`
  shows the hypotheses met by a program whose component has an event attribute with a variable
  handler and receives `f` as a declared but unused `onclick` prop.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-1112-events.
-/
import SvelteRender.Rows1112Comp

namespace SvelteRender.Rows1112

open SvelteRender SvelteCore

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type}

/-! ## Scopes whose bindings outside `U` are untainted -/

/-- Every value binding of a name outside `U` is untainted, and every snippet binding closes over
    such a scope (sec-scopes-runtime, snippet.scope.closure). -/
inductive CE (T : V → Prop) (U : List String) : Scope V → Prop
  | nil : CE T U []
  | val {n : String} {v : V} {s : Scope V} : (n ∉ U → ¬ T v) → CE T U s →
      CE T U ((n, .val v) :: s)
  | snip {n : String} {sid : Nat} {clo s : Scope V} : CE T U clo → CE T U s →
      CE T U ((n, .snip sid clo) :: s)

variable {T : V → Prop} {U : List String}

theorem ce_append : ∀ {a b : Scope V}, CE T U a → CE T U b → CE T U (a ++ b)
  | _, _, .nil, hb => hb
  | _, _, .val h ha, hb => .val h (ce_append ha hb)
  | _, _, .snip hc ha, hb => .snip hc (ce_append ha hb)

theorem ce_valBinds : ∀ (bs : List (String × V)), (∀ b ∈ bs, ¬ T b.2) → CE T U (valBinds bs)
  | [], _ => .nil
  | b :: bs, h => .val (fun _ => h b (List.mem_cons_self ..))
      (ce_valBinds bs (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem ce_lookup_snip : ∀ {sc : Scope V} {f : String} {sid : Nat} {clo : Scope V},
    CE T U sc → sc.lookup f = some (.snip sid clo) → CE T U clo
  | [], _, _, _, _, h => by simp at h
  | (n, b) :: s, f, sid, clo, hc, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; cases hc with | snip h1 _ => exact h1
    · cases hc with
      | val _ h2 => exact ce_lookup_snip h2 h
      | snip _ h2 => exact ce_lookup_snip h2 h

/-! ## The hypotheses on the evaluation of JavaScript -/

/-- The hypotheses on the oracle (see the header): `Ok` expressions evaluated in `CE` scopes give
    untainted values (sec-algorithm-runtime-semantics), BindingInitialization of an `Ok` pattern
    with untainted values binds untainted values (each.context-pattern, const.value,
    snippet.params.values), the elements of an untainted collection (sec-eachcollectiontolist) and
    the settled value of an untainted promise (sec-createawaitblock) are untainted, and the values
    that rendering creates (indices, Strings, `true`, `undefined`) are untainted. -/
structure Local (C : RCtx V) (T : V → Prop) (U : List String) (Ok : Js → Prop) : Prop where
  eval : ∀ sc e v, Ok e → CE T U sc → C.eval sc e = .ok v → ¬ T v
  bind : ∀ sc p v bs, Ok p → CE T U sc → ¬ T v → C.bind sc p v = .ok bs → ∀ b ∈ bs, ¬ T b.2
  bindParams : ∀ sc ps vs bs, Ok ps → CE T U sc → (∀ v ∈ vs, ¬ T v) →
    C.bindParams sc ps vs = .ok bs → ∀ b ∈ bs, ¬ T b.2
  list : ∀ v xs, ¬ T v → C.list v = .ok xs → ∀ x ∈ xs, ¬ T x
  await : ∀ v w, ¬ T v → (C.awaitState v = .ok (.value w) ∨ C.awaitState v = .ok (.rejected w)) →
    ¬ T w
  index : ∀ i, ¬ T (C.index i)
  ofString : ∀ s, ¬ T (C.ofString s)
  true_ : ¬ T C.true_
  undefined : ¬ T C.undefined

/-- The expressions of a node whose values reach a scope or a listener are `Ok`: event attributes
    (sec-event-attributes), const tags (sec-const-tag), each collections and context patterns
    (sec-createeachblock), await expressions and patterns (sec-createawaitblock), render tag
    arguments (sec-render-tag) and the expressions of component props
    (sec-component-instantiation); and no boundary has a `failed` snippet (a thrown value is not
    followed). -/
inductive NOk (Ok : Js → Prop) : RNode → Prop
  | text (parts : List TPart) : NOk Ok (.text parts)
  | html (e : Js) : NOk Ok (.html e)
  | element {ns : Ns} {tag : String} {as : List RAttr} {cs : List RNode} :
      (∀ t e, RAttr.event t e ∈ as → Ok e) → (∀ c ∈ cs, NOk Ok c) → NOk Ok (.element ns tag as cs)
  | dynamic {ns : Ns} {te : Js} {as : List RAttr} {cs : List RNode} :
      (∀ t e, RAttr.event t e ∈ as → Ok e) → (∀ c ∈ cs, NOk Ok c) → NOk Ok (.dynamic ns te as cs)
  | ifb {t : Js} {c a : List RNode} : (∀ x ∈ c, NOk Ok x) → (∀ x ∈ a, NOk Ok x) →
      NOk Ok (.ifb t c a)
  | each {coll : Js} {ctx : Option Js} {idx : Option String} {key : Option Js}
      {body fb : List RNode} : Ok coll → (∀ p, ctx = some p → Ok p) →
      (∀ x ∈ body, NOk Ok x) → (∀ x ∈ fb, NOk Ok x) → NOk Ok (.each coll ctx idx key body fb)
  | key {e : Js} {body : List RNode} : (∀ x ∈ body, NOk Ok x) → NOk Ok (.key e body)
  | await {e : Js} {pend tb cb : List RNode} {tp cp : Option Js} {hc : Bool} : Ok e →
      (∀ p, tp = some p → Ok p) → (∀ p, cp = some p → Ok p) → (∀ x ∈ pend, NOk Ok x) →
      (∀ x ∈ tb, NOk Ok x) → (∀ x ∈ cb, NOk Ok x) → NOk Ok (.await e pend tp tb cp cb hc)
  | snippet (n : String) (sid : Nat) : NOk Ok (.snippet n sid)
  | constTag {pat init : Js} : Ok pat → Ok init → NOk Ok (.constTag pat init)
  | render {f : String} {args : List Js} {opt : Bool} : (∀ a ∈ args, Ok a) →
      NOk Ok (.render f args opt)
  | comp {name : String} {props : List (String × AVal)} {snips : List (String × Nat)} :
      (∀ p ∈ props, ∀ e, p.2 = .expr e → Ok e) → NOk Ok (.comp name props snips)
  | boundary {cs : List RNode} : (∀ x ∈ cs, NOk Ok x) → NOk Ok (.boundary none cs)

/-- Every component and snippet of the program has `Ok` expressions, and so do the default values
    of the props of its components and the parameters of its snippets (sec-props-rune,
    sec-snippet-block). -/
structure POk (Ok : Js → Prop) (P : Prog) : Prop where
  comp : ∀ name d, P.comp name = some d → (∀ x ∈ d.body, NOk Ok x) ∧
    ∀ x ∈ d.props, ∀ e, x.2 = some e → Ok e
  snip : ∀ sid d, P.snip sid = some d → (∀ x ∈ d.body, NOk Ok x) ∧ ∀ ps, d.params = some ps → Ok ps

/-- No listener of the forest is tainted. -/
def Clean (T : V → Prop) (ts : List (Tree V)) : Prop := ∀ t ∈ ts, ∀ p, LisIn t p → ¬ T p.2

/-! ## The scopes of rendering -/

section scopes
variable (C : RCtx V) (Ok : Js → Prop) (L : Local C T U Ok)
include L

omit L in
theorem okp_mapM {α β : Type} {f : α → R V β} {Q : β → Prop} :
    ∀ (l : List α), (∀ a ∈ l, OkP (f a) Q) → OkP (l.mapM f) (fun bs => ∀ b ∈ bs, Q b)
  | [], _ => by intro bs hb; simp [List.mapM_nil] at hb; cases hb; simp
  | a :: l, h => by
    rw [List.mapM_cons]
    exact okp_bind (fun b hb => okp_bind (fun bs hbs => okp_pure (by
      intro x hx
      rcases List.mem_cons.mp hx with h1 | hx
      · rw [h1]; exact h a (List.mem_cons_self ..) b hb
      · exact okp_mapM l (fun y hy => h y (List.mem_cons_of_mem _ hy)) bs hbs x hx)))

omit L in
theorem okp_mapR_mem {α β : Type} {f : α → R V β} {Q : β → Prop} :
    ∀ (l : List α), (∀ a ∈ l, OkP (f a) Q) → OkP (mapR f l) (fun bs => ∀ b ∈ bs, Q b)
  | [], _ => okp_pure (by simp)
  | a :: l, h => by
    simp only [mapR]
    exact okp_bind (fun b hb => okp_bind (fun bs hbs => okp_pure (by
      intro x hx
      rcases List.mem_cons.mp hx with h1 | hx
      · rw [h1]; exact h a (List.mem_cons_self ..) b hb
      · exact okp_mapR_mem l (fun y hy => h y (List.mem_cons_of_mem _ hy)) bs hbs x hx)))

omit L in
theorem ce_snippetBinds (sc1 : Scope V) (h : CE T U sc1) :
    ∀ ns : List RNode, CE T U (snippetBinds sc1 ns)
  | [] => .nil
  | n :: ns => by
    cases n with
    | snippet nm sid => exact .snip h (ce_snippetBinds sc1 h ns)
    | _ => exact ce_snippetBinds sc1 h ns

theorem constBinds_ce : ∀ (ns : List RNode) (sc : Scope V), CE T U sc → (∀ x ∈ ns, NOk Ok x) →
    OkP (constBinds C sc ns) (CE T U)
  | [], sc, h, _ => okp_pure h
  | n :: ns, sc, h, hn => by
    have hns : ∀ x ∈ ns, NOk Ok x := fun x hx => hn x (List.mem_cons_of_mem _ hx)
    cases n with
    | constTag pat init =>
      simp only [constBinds]
      have hk := hn _ (List.mem_cons_self ..)
      cases hk with
      | constTag hp hi =>
        refine okp_bind (fun v hv => okp_bind (fun bs hbs => ?_))
        exact constBinds_ce ns _ (ce_append (ce_valBinds bs (L.bind sc pat v bs hp h
          (L.eval sc init v hi h hv) hbs)) h) hns
    | _ => simp only [constBinds]; exact constBinds_ce ns sc h hns

theorem fragScope_ce (sc : Scope V) (ns : List RNode) (h : CE T U sc) (hn : ∀ x ∈ ns, NOk Ok x) :
    OkP (fragScope C sc ns) (CE T U) := by
  simp only [fragScope]
  exact okp_bind (fun sc1 h1 => okp_pure (ce_append (ce_snippetBinds sc1
    (constBinds_ce C Ok L ns sc h hn sc1 h1) ns) (constBinds_ce C Ok L ns sc h hn sc1 h1)))

theorem itemScope_ce (sc : Scope V) (ctx : Option Js) (idx : Option String) (x : V) (i : Nat)
    (h : CE T U sc) (hx : ¬ T x) (hc : ∀ p, ctx = some p → Ok p) :
    OkP (itemScope C sc ctx idx x i) (CE T U) := by
  simp only [itemScope]
  have hib : CE T U (match idx with | none => [] | some n => [(n, Bind.val (C.index i))]) := by
    cases idx with
    | none => exact .nil
    | some n => exact .val (fun _ => L.index i) .nil
  cases ctx with
  | none =>
    exact okp_bind (fun bs hbs => by
      cases hbs
      exact okp_pure (ce_append (ce_append (ce_valBinds [] (by simp)) hib) h))
  | some p =>
    exact okp_bind (fun bs hbs => okp_pure (ce_append (ce_append
      (ce_valBinds bs (L.bind sc p x bs (hc p rfl) h hx hbs)) hib) h))

theorem snippetScope_ce (clo : Scope V) (d : SnipDef) (vs : List V) (h : CE T U clo)
    (hp : ∀ ps, d.params = some ps → Ok ps) (hv : ∀ v ∈ vs, ¬ T v) :
    OkP (snippetScope C clo d vs) (CE T U) := by
  simp only [snippetScope]
  have hg : ∀ (g : List (String × Nat)), CE T U (g.map (fun (n, s) => (n, Bind.snip s clo)) ++ clo) := by
    intro g
    induction g with
    | nil => exact h
    | cons a g ih => exact .snip h ih
  cases hd : d.params with
  | none =>
    exact okp_bind (fun bs hbs => by
      cases hbs
      exact okp_pure (ce_append (ce_valBinds [] (by simp)) (hg _)))
  | some ps =>
    exact okp_bind (fun bs hbs => okp_pure (ce_append
      (ce_valBinds bs (L.bindParams _ ps vs bs (hp ps hd) (hg _) hv hbs)) (hg _)))

/-- The scope of a component instance (sec-component-instantiation, sec-props-rune): a prop whose
    name is outside `U` has an untainted value (the value given, its default, or `undefined`), and
    a snippet prop closes over the parent's scope. -/
theorem propScope_ce (sc : Scope V) (d : CompDef) (vals : List (String × V))
    (snips : List (String × Nat)) (h : CE T U sc) (hdf : ∀ x ∈ d.props, ∀ e, x.2 = some e → Ok e)
    (hv : ∀ x ∈ d.props, x.1 ∉ U → ∀ v, vals.lookup x.1 = some v → ¬ T v) :
    OkP (propScope C sc d vals snips) (CE T U) := by
  simp only [propScope]
  intro r hr
  have hall : ∀ b ∈ r, CE T U [b] := by
    refine okp_mapM _ (fun x hx => ?_) r hr
    obtain ⟨n, dflt⟩ := x
    have hok : ∀ e, dflt = some e → Ok e := fun e he => hdf _ hx e he
    have hvn : n ∉ U → ∀ v, vals.lookup n = some v → ¬ T v := hv _ hx
    clear hx
    have hfb : OkP (match (generalizing := false) dflt with
          | some e => do
            let v ← C.eval [] e
            pure (n, Bind.val v)
          | none => pure (n, Bind.val C.undefined) : R V (String × Bind V))
        (fun b => CE T U [b]) := by
      cases dflt with
      | some e =>
        exact okp_bind (fun v hv' => okp_pure (.val (fun _ => L.eval [] e v (hok e rfl) .nil hv') .nil))
      | none => exact okp_pure (.val (fun _ => L.undefined) .nil)
    dsimp only
    cases hl : vals.lookup n with
    | some v =>
      simp only
      split
      · exact hfb
      · exact okp_pure (.val (fun hu => hvn hu v hl) .nil)
    | none =>
      simp only
      cases hs : snips.lookup n with
      | some sid => exact okp_pure (.snip h .nil)
      | none => exact hfb
  clear hr
  induction r with
  | nil => exact .nil
  | cons b r ih =>
    have hb := hall b (List.mem_cons_self ..)
    have hr := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    cases hb with
    | val h1 _ => exact .val h1 hr
    | snip h1 _ => exact .snip h1 hr

end scopes

/-! ## Rendering keeps the listeners untainted -/

theorem clean_nil : Clean T ([] : List (Tree V)) := by intro t ht; cases ht

theorem clean_append {a b : List (Tree V)} (ha : Clean T a) (hb : Clean T b) : Clean T (a ++ b) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact ha t h
  · exact hb t h

theorem clean_flatten : ∀ (parts : List (List (Tree V))), (∀ x ∈ parts, Clean T x) → Clean T parts.flatten
  | [], _ => clean_nil
  | x :: xs, h => by
    rw [List.flatten_cons]
    exact clean_append (h x (List.mem_cons_self ..))
      (clean_flatten xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem clean_leaf (t : Tree V) (ht : ∀ p, ¬ LisIn t p) : Clean T [t] := by
  intro t' h p hp
  simp only [List.mem_singleton] at h
  subst h
  exact absurd hp (ht p)

theorem clean_elem (C : RCtx V) (Ok : Js → Prop) (L : Local C T U Ok) (ns : Ns) (tag : String)
    (d : EData V) (ks : List (Tree V)) (as : List RAttr) (sc : Scope V) (hsc : CE T U sc)
    (hev : ∀ t e, RAttr.event t e ∈ as → Ok e)
    (hd : ∀ p ∈ d.listeners, ∃ e, RAttr.event p.1 e ∈ as ∧ C.eval sc e = .ok p.2 ∧ C.nullish p.2 = false)
    (hk : Clean T ks) : Clean T [.elem ns tag d ks] := by
  intro t ht p hp
  simp only [List.mem_singleton] at ht
  subst ht
  cases hp with
  | own hp =>
    obtain ⟨e, he, h1, _⟩ := hd p hp
    exact L.eval sc e p.2 (hev p.1 e he) hsc h1
  | kid ht hp => exact hk _ ht p hp

/-- The values of the props of a component element (sec-component-instantiation): an attribute
    value is an evaluated expression, a String or `true`. -/
theorem attrValue_clean (C : RCtx V) (Ok : Js → Prop) (L : Local C T U Ok) (sc : Scope V)
    (hsc : CE T U sc) (a : AVal) (ha : ∀ e, a = .expr e → Ok e) :
    OkP (attrValue C sc a) (fun v => ¬ T v) := by
  cases a with
  | bool => exact okp_pure L.true_
  | text s => exact okp_pure (L.ofString s)
  | expr e => exact fun v hv => L.eval sc e v (ha e rfl) hsc hv
  | concat ps => simp only [attrValue]; exact okp_bind (fun s _ => okp_pure (L.ofString s))

theorem lookup_of_mem {β : Type} : ∀ (l : List (String × β)) (n : String) (v : β),
    l.lookup n = some v → (n, v) ∈ l
  | [], _, _, h => by simp at h
  | (m, w) :: l, n, v, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hm
      cases h
      have : n = m := by simpa using hm
      subst this; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_of_mem l n v h)

theorem propVals_clean (C : RCtx V) (Ok : Js → Prop) (L : Local C T U Ok) (sc : Scope V)
    (hsc : CE T U sc) (props : List (String × AVal)) (hp : ∀ p ∈ props, ∀ e, p.2 = .expr e → Ok e) :
    OkP (props.mapM (fun (x : String × AVal) => do
        let v ← attrValue C sc x.2
        pure (x.1, v)))
      (fun vals => ∀ n v, vals.lookup n = some v → ¬ T v) := by
  intro vals hvals n v hl
  have := okp_mapM (Q := fun b : String × V => ¬ T b.2)
    (f := fun (x : String × AVal) => do
        let v ← attrValue C sc x.2
        pure (x.1, v)) props (fun x hx => by
      intro b hb
      cases hav : attrValue C sc x.2 with
      | error err => rw [hav] at hb; exact nomatch hb
      | ok w =>
        rw [hav] at hb
        cases hb
        exact attrValue_clean C Ok L sc hsc x.2 (hp x hx) w hav) vals hvals
  exact this (n, v) (lookup_of_mem vals n v hl)

section render
variable (P : Prog) (C : RCtx V) (Ok : Js → Prop) (L : Local C T U Ok) (hP : POk Ok P)
  (call : Scope V → List RNode → R V (List (Tree V)))
  (hc : ∀ sc ns, CE T U sc → (∀ x ∈ ns, NOk Ok x) → OkP (call sc ns) (Clean T))
include L hP hc

mutual
theorem rList_clean : ∀ (sc : Scope V) (ns : List RNode), CE T U sc → (∀ x ∈ ns, NOk Ok x) →
    OkP (rList P C call sc ns) (Clean T)
  | _, [], _, _ => okp_pure clean_nil
  | sc, n :: ns, hsc, h => by
    simp only [rList]
    refine okp_bind (fun a ha => okp_bind (fun b hb => okp_pure ?_))
    exact clean_append (rNode_clean sc n hsc (h n (List.mem_cons_self ..)) a ha)
      (rList_clean sc ns hsc (fun x hx => h x (List.mem_cons_of_mem _ hx)) b hb)

theorem rNode_clean : ∀ (sc : Scope V) (n : RNode), CE T U sc → NOk Ok n →
    OkP (rNode P C call sc n) (Clean T)
  | sc, .text parts, _, _ => by
    simp only [rNode]
    exact okp_bind (fun _ _ => okp_pure (clean_leaf _ (fun p hp => nomatch hp)))
  | sc, .html e, _, _ => by
    simp only [rNode]
    exact okp_bind (fun _ _ => okp_bind (fun _ _ => okp_pure (clean_leaf _ (fun p hp => nomatch hp))))
  | sc, .element ns tag as cs, hsc, h => by
    cases h with
    | element hev hcs =>
      simp only [rNode]
      refine okp_bind (fun d hd => okp_bind (fun s hs => okp_bind (fun ks hks => okp_pure ?_)))
      exact clean_elem C Ok L ns tag d ks as sc hsc hev (attrsOf_lis C false sc as d hd)
        (rList_clean s cs (fragScope_ce C Ok L sc cs hsc hcs s hs) hcs ks hks)
  | sc, .dynamic ns te as cs, hsc, h => by
    cases h with
    | dynamic hev hcs =>
      simp only [rNode]
      refine okp_bind (fun v _ => ?_)
      split
      · split
        · refine okp_bind (fun d hd => okp_bind (fun s hs => okp_bind (fun ks hks => okp_pure ?_)))
          exact clean_elem C Ok L _ _ d ks as sc hsc hev (attrsOf_lis C true sc as d hd)
            (rList_clean s cs (fragScope_ce C Ok L sc cs hsc hcs s hs) hcs ks hks)
        · exact okp_throw
      · exact okp_pure clean_nil
  | sc, .ifb t c a, hsc, h => by
    cases h with
    | ifb hc' ha =>
      simp only [rNode]
      refine okp_bind (fun v _ => ?_)
      split
      · exact okp_bind (fun s hs => rList_clean s c (fragScope_ce C Ok L sc c hsc hc' s hs) hc')
      · exact okp_bind (fun s hs => rList_clean s a (fragScope_ce C Ok L sc a hsc ha s hs) ha)
  | sc, .each coll ctx idx key body fb, hsc, h => by
    cases h with
    | each hcoll hctx hbody hfb =>
      simp only [rNode]
      refine okp_bind (fun v hv => okp_bind (fun xs hxs => okp_bind (fun scs hscs =>
        okp_bind (fun keys _ => ?_))))
      have hscs' : ∀ s ∈ scs, CE T U s := by
        refine okp_mapM (Q := CE T U) (indexed xs 0) (fun xi hxi => ?_) scs hscs
        have hmem : ∀ (l : List V) (k : Nat) (y : V × Nat), y ∈ indexed l k → y.1 ∈ l := by
          intro l
          induction l with
          | nil => intro k y hy; simp [indexed] at hy
          | cons a l ih =>
            intro k y hy
            simp only [indexed, List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (ih _ y hy)
        exact itemScope_ce C Ok L sc ctx idx xi.1 xi.2 hsc
          (L.list v xs (L.eval sc coll v hcoll hsc hv) hxs _ (hmem xs 0 xi hxi)) hctx
      split
      · exact okp_throw
      · split
        · exact okp_bind (fun s hs => rList_clean s fb (fragScope_ce C Ok L sc fb hsc hfb s hs) hfb)
        · refine okp_bind (fun parts hparts => okp_pure ?_)
          refine clean_flatten parts (okp_mapR_mem scs (fun s0 hs0 => ?_) parts hparts)
          exact okp_bind (fun s hs => rList_clean s body
            (fragScope_ce C Ok L s0 body (hscs' s0 hs0) hbody s hs) hbody)
  | sc, .key e body, hsc, h => by
    cases h with
    | key hb =>
      simp only [rNode]
      exact okp_bind (fun _ _ => okp_bind (fun s hs => rList_clean s body (fragScope_ce C Ok L sc body hsc hb s hs) hb))
  | sc, .await e pend tp tb cp cb hasCatch, hsc, h => by
    cases h with
    | await he htp hcp hpend htb hcb =>
      simp only [rNode]
      refine okp_bind (fun v hv => okp_bind (fun st hst => ?_))
      have hvc := L.eval sc e v he hsc hv
      cases st with
      | pending =>
        exact okp_bind (fun s hs => rList_clean s pend (fragScope_ce C Ok L sc pend hsc hpend s hs) hpend)
      | value w =>
        have hw := L.await v w hvc (.inl hst)
        cases tp with
        | none =>
          exact okp_bind (fun bs hbs => by
            cases hbs
            exact okp_bind (fun s hs => rList_clean s tb (fragScope_ce C Ok L _ tb
              (ce_append (ce_valBinds [] (by simp)) hsc) htb s hs) htb))
        | some p =>
          exact okp_bind (fun bs hbs => okp_bind (fun s hs => rList_clean s tb
            (fragScope_ce C Ok L _ tb (ce_append (ce_valBinds bs (L.bind sc p w bs (htp p rfl) hsc hw hbs))
              hsc) htb s hs) htb))
      | rejected w =>
        have hw := L.await v w hvc (.inr hst)
        dsimp only
        split
        · cases cp with
          | none =>
            exact okp_bind (fun bs hbs => by
              cases hbs
              exact okp_bind (fun s hs => rList_clean s cb (fragScope_ce C Ok L _ cb
                (ce_append (ce_valBinds [] (by simp)) hsc) hcb s hs) hcb))
          | some p =>
            exact okp_bind (fun bs hbs => okp_bind (fun s hs => rList_clean s cb
              (fragScope_ce C Ok L _ cb (ce_append (ce_valBinds bs (L.bind sc p w bs (hcp p rfl) hsc hw hbs))
                hsc) hcb s hs) hcb))
        · exact okp_throw
  | sc, .snippet _ _, _, _ => okp_pure clean_nil
  | sc, .constTag _ _, _, _ => okp_pure clean_nil
  | sc, .render f args opt, hsc, h => by
    cases h with
    | render ha =>
      simp only [rNode]
      split
      · rename_i sid clo hlk
        refine okp_bind (fun vs hvs => ?_)
        have hvs' : ∀ v ∈ vs, ¬ T v :=
          okp_mapM (Q := fun v => ¬ T v) args (fun a hx v hv => L.eval sc a v (ha a hx) hsc hv) vs hvs
        try dsimp only
        split
        · rename_i d hd
          obtain ⟨hb, hpar⟩ := hP.snip _ d hd
          exact okp_bind (fun s hs => hc s d.body
            (snippetScope_ce C Ok L clo d vs (ce_lookup_snip hsc hlk) hpar hvs' s hs) hb)
        · exact okp_throw
      · split
        · exact okp_pure clean_nil
        · exact okp_throw
      · split
        · exact okp_pure clean_nil
        · exact okp_throw
  | sc, .comp name props snips, hsc, h => by
    cases h with
    | comp hp =>
      simp only [rNode]
      refine okp_bind (fun vals hvals => ?_)
      have hv := propVals_clean C Ok L sc hsc props hp vals hvals
      try dsimp only
      split
      · rename_i d hd
        obtain ⟨hb, hdf⟩ := hP.comp name d hd
        exact okp_bind (fun s hs => hc s d.body
          (propScope_ce C Ok L sc d vals snips hsc hdf (fun x _ _ v hl => hv x.1 v hl) s hs) hb)
      · exact okp_throw
  | sc, .boundary failed cs, hsc, h => by
    cases h with
    | boundary hcs =>
      simp only [rNode]
      have hin : OkP (do let s ← fragScope C sc cs; rList P C call s cs) (Clean T) :=
        okp_bind (fun s hs => rList_clean s cs (fragScope_ce C Ok L sc cs hsc hcs s hs) hcs)
      split
      · rename_i f hf
        exact okp_pure (hin f hf)
      · exact okp_throw
      · exact okp_throw
end

end render

/-- **Rendering keeps listeners untainted** (sec-instantiatefragment, sec-event-attributes): from
    a scope whose bindings outside `U` are untainted, a fragment and a program whose expressions are
    `Ok` render a forest no listener of which is tainted. -/
theorem render_clean (P : Prog) (C : RCtx V) (Ok : Js → Prop) (L : Local C T U Ok) (hP : POk Ok P) :
    ∀ (n : Nat) (sc : Scope V) (ns : List RNode), CE T U sc → (∀ x ∈ ns, NOk Ok x) →
      OkP (render P C n sc ns) (Clean T)
  | 0, _, _, _, _ => okp_throw
  | n + 1, sc, ns, hsc, h => by
    simp only [render]
    exact okp_bind (fun s hs => rList_clean P C Ok L hP (render P C n)
      (fun sc' ns' h1 h2 => render_clean P C Ok L hP n sc' ns' h1 h2) s ns
      (fragScope_ce C Ok L sc ns hsc h s hs) h)

theorem mapM_lookup {β : Type} (g : AVal → R V β) :
    ∀ (props : List (String × AVal)),
      OkP (props.mapM (fun (x : String × AVal) => do
        let v ← g x.2
        pure (x.1, v)))
      (fun vals => ∀ n v, vals.lookup n = some v → ∃ a, props.lookup n = some a ∧ g a = .ok v)
  | [] => by
    rw [List.mapM_nil]
    exact okp_pure (fun n v hl => by simp at hl)
  | (m, a) :: props => by
    rw [List.mapM_cons]
    have h1 : OkP (do
        let v ← g (m, a).2
        pure ((m, a).1, v) : R V (String × β)) (fun x => ∃ w, x = (m, w) ∧ g a = .ok w) :=
      okp_bind (fun w hw => okp_pure ⟨w, rfl, hw⟩)
    intro vals hvals
    cases hx : (do
        let v ← g (m, a).2
        pure ((m, a).1, v) : R V (String × β)) with
    | error err => rw [hx] at hvals; exact nomatch hvals
    | ok x =>
      obtain ⟨w, rfl, hw⟩ := h1 x hx
      rw [hx] at hvals
      cases hr : props.mapM (fun (x : String × AVal) => do
          let v ← g x.2
          pure (x.1, v)) with
      | error err => rw [hr] at hvals; exact nomatch hvals
      | ok rest =>
        rw [hr] at hvals
        cases hvals
        intro n v hl
        have ih := mapM_lookup g props rest hr
        simp only [List.lookup] at hl ⊢
        by_cases hnm : (n == m) = true
        · simp only [hnm] at hl ⊢
          cases hl
          exact ⟨a, rfl, hw⟩
        · simp only [hnm] at hl ⊢
          exact ih n v hl

/-- **A prop that the component does not use adds no listener** (event.component.no-listener,
    sec-event-callback-props, sec-component-instantiation, component.props.names): a component
    instance rendered in a scope whose bindings outside `U` are untainted, whose declared props with
    names outside `U` receive untainted values (attributes with other names are not declared props
    and are dropped, sec-props-rune), and whose template and the components and snippets of the
    program evaluate only `Ok` expressions (none uses the props of `U`), renders a forest in which no
    listener is tainted; in particular `f` (with `T f`) is the listener of no element, so no event
    dispatched on an element that it renders calls `f` through a listener. -/
theorem comp_unused_prop_no_listener (P : Prog) (C : RCtx V) (Ok : Js → Prop) (L : Local C T U Ok)
    (hP : POk Ok P) (k : Nat) (sc : Scope V) (hsc : CE T U sc) (name : String)
    (props : List (String × AVal)) (snips : List (String × Nat)) (d : CompDef)
    (hd : P.comp name = some d)
    (hv : ∀ x ∈ d.props, x.1 ∉ U → ∀ a, props.lookup x.1 = some a → ∀ v, attrValue C sc a = .ok v → ¬ T v)
    {ts : List (Tree V)} (h : render P C k sc [.comp name props snips] = .ok ts) (f : V) (hf : T f) :
    ∀ t ∈ ts, ∀ ty, ¬ LisIn t (ty, f) := by
  have hcl : Clean T ts := by
    cases k with
    | zero => simp [render] at h
    | succ k =>
      have key : OkP (render P C (k + 1) sc [.comp name props snips]) (Clean T) := by
        simp only [render]
        refine okp_bind (fun s hs => ?_)
        have hs' : s = sc := by
          simp [fragScope, constBinds, snippetBinds, pure, Except.pure, bind, Except.bind] at hs
          exact hs.symm
        subst hs'
        obtain ⟨hb, hdf⟩ := hP.comp name d hd
        simp only [rList]
        refine okp_bind (fun a ha => okp_bind (fun b hb' => okp_pure ?_))
        have hb'' : b = [] := by simp [pure, Except.pure] at hb'; exact hb'
        subst hb''
        rw [List.append_nil]
        revert a ha
        simp only [rNode]
        refine okp_bind (fun vals hvals => ?_)
        try dsimp only
        rw [hd]
        refine okp_bind (fun s' hs' => render_clean P C Ok L hP k s' d.body ?_ hb)
        refine propScope_ce C Ok L s d vals snips hsc hdf (fun x hx hu v hl => ?_) _ hs'
        obtain ⟨a, ha, hav⟩ := mapM_lookup (attrValue C s) props vals hvals x.1 v hl
        exact hv x hx hu a ha v hav
      exact key ts h
  intro t ht ty hl
  exact hcl t ht _ hl hf

/-! ## The hypotheses can be met -/

/-- A JavaScript expression with the text `t`. -/
def jsx (t : String) : Js := { kind := .expression, span := default, text := t }

/-- An oracle in which an identifier evaluates to its binding in the scope, and otherwise to `1`
    for the name `f` of the parent's script and to `0` for anything else. -/
def exCtx : RCtx Nat where
  eval sc e := match sc.lookup e.text with
    | some (.val v) => .ok v
    | _ => .ok (if e.text = "f" then 1 else 0)
  text _ := .ok ""
  truthy _ := true
  nullish _ := false
  string? _ := none
  list _ := .ok []
  bind _ p v := .ok [(p.text, v)]
  bindParams _ ps vs := .ok (vs.map (fun v => (ps.text, v)))
  sameValueZero a b := a == b
  strictEq a b := a == b
  isUndefined _ := false
  classOf _ _ := .ok none
  awaitState v := .ok (.value v)
  index _ := 0
  ofString _ := 0
  true_ := 0
  undefined := 0
  duplicateKey := 0
  reset := 0

/-- A component `Child` that declares `onclick` and `label` and renders a button with an event
    attribute whose handler is the variable `handler`. -/
def exProg : Prog where
  snippets := []
  comps := [("Child", ⟨[("onclick", none), ("label", none)],
    [.element .html "button" [.event "click" (jsx "handler")] []]⟩)]

theorem ce_lookup_val : ∀ {sc : Scope Nat} {T : Nat → Prop} {U : List String} {x : String} {v : Nat},
    CE T U sc → x ∉ U → sc.lookup x = some (.val v) → ¬ T v
  | [], _, _, _, _, _, _, h => by simp at h
  | (n, b) :: s, T, U, x, v, hc, hx, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hn
      have : x = n := by simpa using hn
      subst this
      cases h; cases hc with | val h1 _ => exact h1 hx
    · cases hc with
      | val _ h2 => exact ce_lookup_val h2 hx h
      | snip _ h2 => exact ce_lookup_val h2 hx h

/-- **The hypotheses of `comp_unused_prop_no_listener` can be met** with a component that has an
    event attribute with a variable handler and receives `f` (the value `1`) as a declared prop
    `onclick` that it does not use: the forest that `<Child onclick={f} label="go" />` renders has
    the listener `0` and no listener `1`. -/
theorem comp_unused_prop_example :
    render exProg exCtx 3 [] [.comp "Child" [("onclick", .expr (jsx "f")), ("label", .text "go")] []] =
      .ok [.elem .html "button" ⟨[], none, none, [("click", 0)]⟩ []] ∧
    ∀ ts, render exProg exCtx 3 [] [.comp "Child" [("onclick", .expr (jsx "f")), ("label", .text "go")] []] =
      .ok ts → ∀ t ∈ ts, ∀ ty, ¬ LisIn t (ty, (1 : Nat)) := by
  refine ⟨rfl, fun ts h => ?_⟩
  let Ok : Js → Prop := fun e => e.text ≠ "f" ∧ e.text ∉ ["onclick"]
  have L : Local exCtx (fun v : Nat => v = 1) ["onclick"] Ok := by
    refine ⟨fun sc e v he hsc hv => ?_, fun sc p v bs _ _ hv hb => ?_, fun sc ps vs bs _ _ hv hb => ?_,
      fun v xs _ hx => ?_, fun v w hv hw => ?_, fun _ => by simp [exCtx], fun _ => by simp [exCtx],
      by simp [exCtx], by simp [exCtx]⟩
    · simp only [exCtx] at hv
      split at hv
      · rename_i w hw
        cases hv
        exact ce_lookup_val (T := fun v : Nat => v = 1) hsc he.2 hw
      · cases hv; simp [he.1]
    · simp only [exCtx] at hb; cases hb; simpa using hv
    · simp only [exCtx] at hb; cases hb
      intro b hb'
      simp only [List.mem_map] at hb'
      obtain ⟨v', hv', rfl⟩ := hb'
      exact hv v' hv'
    · simp only [exCtx] at hx; cases hx; simp
    · simp only [exCtx] at hw
      rcases hw with hw | hw <;> cases hw; exact hv
  have hP : POk Ok exProg := by
    refine ⟨fun name d hd => ?_, fun sid d hd => by simp [Prog.snip, exProg] at hd⟩
    simp only [Prog.comp, exProg, List.lookup] at hd
    split at hd
    · cases hd
      refine ⟨fun x hx => ?_, fun x hx e he => ?_⟩
      · simp only [List.mem_singleton] at hx; subst hx
        refine .element (fun t e he => ?_) (fun c hc => by cases hc)
        simp only [List.mem_singleton, RAttr.event.injEq] at he
        obtain ⟨_, rfl⟩ := he
        simp [Ok, jsx]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> cases he
    · simp at hd
  refine comp_unused_prop_no_listener exProg exCtx Ok L hP 3 [] .nil "Child" _ [] _ rfl
    (fun x hx hu a ha v hav => ?_) h 1 rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · simp at hu
  · simp only [List.lookup] at ha
    simp at ha
    subst ha
    simp only [attrValue, exCtx, pure, Except.pure] at hav
    cases hav; simp

end SvelteRender.Rows1112
