/-
  Annex D.7 (SvelteSSR): the client's asynchronous work during hydration, `render` of the root
  instance of the core language, and custom element data during hydration
  (sec-annex-d-ssr-int-root).

  * **The client's async work, after its promises have settled.** `async_ssr_hydrate`
    (`FullAsync.lean`) assumes a client that instantiates the fragment in the server's awaited
    context. `hydrateAsync` is `hydrate` in the awaited context of the oracle `oracleOf` built
    from the list of the client's settlements: hydration starts once all of them have settled,
    and no machine processes settlements while hydration runs (hydration that starts while
    promises are pending is not modelled). `hydrateAsync_perm` is a property of that oracle
    construction (`find?` on keys that occur once is invariant under permutation), not an
    invariant of reachable hydration states. `hydrateAsync_resolved` is `ssr_hydrate_all`
    instantiated with `hsame : oracleOf C evs = A`, equality of the whole oracle.
  * **`render` of the root instance.** `FullApi.lean` models RenderComponent with the rendering of
    the root instance as a parameter (`Api.Component`). `coreComponent` is that parameter for a
    fragment of the core language: RenderInstance is `ssrTree`. `core_render_sync` computes the
    result of `render` read synchronously, and `core_render_hydrate` goes from the `body` String
    of the result of `render` to hydration: parsing it and hydrating adopts every node.
    `core_render_hydratables` composes it with SerializeHydratables of `FullHydratable.lean`
    (`hydrOf`): the head of an awaited render of the core language starts with the script of the
    hydratable table.
  * **Custom element data during hydration** (ce.data.hydration), as a separate model.
    `ceHydrate` performs SetCustomElementData (`SvelteElements.CE.Full.setCEData`,
    sec-setcustomelementdata) for every attribute of a custom element with the client's values,
    from a fresh memo, on an attribute list standing for the element claimed from the server;
    `ceMount` is `ceHydrate` on an empty list. It is not connected to `hydrate`: there, and in
    `SvelteRender.mount`, a custom element is an ordinary element, whose attributes hydration
    repairs to the client's Strings (`repairAttrs`), including an attribute whose value
    `ceHydrate` assigns to a property. `ceHydrate_as_client` is `rfl`, `ceHydrate_attr` and
    `ceHydrate_server_attr` are the fold lemma of `ceApply`, and `ceHydrate_prop` reads the first
    step of `setCEData`: they restate the definition.
-/
import SvelteSSR.SsrIntFailed
import SvelteSSR.FullHead
import SvelteSSR.FullHydratable
import SvelteElements.Full.Data

namespace SvelteSSR

open SvelteCore SvelteRender

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## The client's asynchronous work during hydration -/

/-- The asynchronous expressions of the client (sec-async-expressions, async.hydrate.resolved):
    which expressions are async expressions (ECMAScript syntax, an oracle), the key of the promise
    of an async expression evaluated in a scope, and the runtime error `await_invalid`. -/
structure CAsync (V K : Type) where
  isAsync : Js → Bool
  key : Scope V → Js → K
  awaitInvalid : V

/-- The settlements of the client's promises, in the order in which they settle
    (sec-annex-d-ssr-int-root): the key of a promise and its outcome. -/
abbrev Settlements (V K : Type) := List (K × Except V V)

/-- The asynchronous oracle of the client after the settlements `evs` (async.hydrate.resolved):
    an async expression evaluates to the outcome of its promise, if it has settled. -/
def oracleOf {K : Type} [DecidableEq K] (C : CAsync V K) (evs : Settlements V K) : Async.AsyncOracle V :=
  { isAsync := C.isAsync
    settled := fun sc e => (evs.find? (fun x => decide (x.1 = C.key sc e))).map (·.2)
    awaitInvalid := C.awaitInvalid }

/-- Hydration once the client's promises have settled with `evs` (async.hydrate.resolved,
    sec-annex-d-ssr-int-root): the client evaluates each async expression to the value its own
    promise settled with. -/
def hydrateAsync {K : Type} [DecidableEq K] (P : Prog) (S : SCtx V) (M : Markers) (C : CAsync V K)
    (evs : Settlements V K) (g n : Nat) (sc : Scope V) (ns : List RNode)
    (target head : List (DNode (Lis V))) (recover : Bool) : Outcome V :=
  hydrate P (S.awaited (oracleOf C evs)) M g n sc ns target head recover

theorem find_perm {K : Type} [DecidableEq K] {l1 l2 : Settlements V K} (hp : l1.Perm l2)
    (hn : (l1.map (·.1)).Nodup) (k : K) :
    l1.find? (fun x => decide (x.1 = k)) = l2.find? (fun x => decide (x.1 = k)) := by
  have hn2 : (l2.map (·.1)).Nodup := (hp.map _).nodup_iff.mp hn
  have uniq : ∀ (l : Settlements V K), (l.map (·.1)).Nodup → ∀ x y, x ∈ l → y ∈ l → x.1 = y.1 → x = y := by
    intro l hl x y hx hy hxy
    induction l with
    | nil => cases hx
    | cons z l ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl
      rcases List.mem_cons.mp hx with hx1 | hx1 <;> rcases List.mem_cons.mp hy with hy1 | hy1
      · rw [hx1, hy1]
      · subst hx1; exact absurd ⟨y, hy1, hxy.symm⟩ hl.1
      · subst hy1; exact absurd ⟨x, hx1, hxy⟩ hl.1
      · exact ih hl.2 hx1 hy1
  cases h1 : l1.find? (fun x => decide (x.1 = k)) with
  | none =>
    cases h2 : l2.find? (fun x => decide (x.1 = k)) with
    | none => rfl
    | some y =>
      have hy := List.mem_of_find?_eq_some h2
      have hyk := List.find?_some h2
      rw [List.find?_eq_none] at h1
      exact absurd hyk (h1 y (hp.mem_iff.mpr hy))
  | some x =>
    have hx := List.mem_of_find?_eq_some h1
    have hxk : x.1 = k := by simpa using List.find?_some h1
    cases h2 : l2.find? (fun x => decide (x.1 = k)) with
    | none =>
      rw [List.find?_eq_none] at h2
      exact absurd (by simpa using hxk) (h2 x (hp.mem_iff.mp hx))
    | some y =>
      have hy := List.mem_of_find?_eq_some h2
      have hyk : y.1 = k := by simpa using List.find?_some h2
      rw [uniq l2 hn2 x y (hp.mem_iff.mp hx) hy (hxk.trans hyk.symm)]

/-- **The order of the settlements does not change the oracle** (async.hydrate.resolved,
    sec-annex-d-ssr-int-root): two orders of the same settlements, each promise settling once,
    give the same oracle and so the same hydration. Hydration starts after every settlement, so
    this is a property of `oracleOf`, not of interleavings of settlements with hydration. -/
theorem hydrateAsync_perm {K : Type} [DecidableEq K] (P : Prog) (S : SCtx V) (M : Markers)
    (C : CAsync V K) (evs1 evs2 : Settlements V K) (hp : evs1.Perm evs2)
    (hn : (evs1.map (·.1)).Nodup) (g n : Nat) (sc : Scope V) (ns : List RNode)
    (target head : List (DNode (Lis V))) (recover : Bool) :
    hydrateAsync P S M C evs1 g n sc ns target head recover =
      hydrateAsync P S M C evs2 g n sc ns target head recover := by
  have : oracleOf C evs1 = oracleOf C evs2 := by
    simp only [oracleOf]
    congr 1
    funext sc e
    rw [find_perm hp hn]
  simp only [hydrateAsync, this]

/-- **Hydrating once the client's async work has produced the server's values**
    (async.hydrate.resolved, api.hydrate.adopt, hydrate.attribute.repair;
    sec-annex-d-ssr-int-root): `ssr_hydrate_all` in the awaited context `A`, rewritten with
    `hsame : oracleOf C evs = A` (the oracle built from the client's settlements is `A`, as a
    whole). An instantiation, not a new result. -/
theorem hydrateAsync_resolved {K : Type} [DecidableEq K] (P : Prog) (S : SCtx V)
    (A : Async.AsyncOracle V) (M : Markers) (hM : M.OK) (C : CAsync V K) (evs : Settlements V K)
    (hsame : oracleOf C evs = A) (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (out : List (DNode (Lis V))) (before after headBefore headAfter : List (DNode (Lis V)))
    (recover : Bool)
    (h : mount P (S.awaited A).srv g n [] sc ns = .ok is)
    (hs : sRender P (S.awaited A) M n sc ns = .ok out)
    (hh : Inst.healthyL is = true) (hf : noFailedL M out = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL out)) = true) :
    ∃ bodyNodes headNodes ts, ssrTree P (S.awaited A) M n sc ns = .ok (bodyNodes, headNodes) ∧
      render P (S.awaited A).srv n sc ns = .ok ts ∧
      ∃ body head log,
        hydrateAsync P S M C evs g n sc ns (before ++ parseHtml (serList bodyNodes) ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        ARel3 RepairedFrom (stripList body) (stripList (before ++ parseHtml (serList bodyNodes) ++ after))
          (stripList before ++ domOfL (Tree.stripL ts) ++ stripList after) ∧
        log.all HAction.adoptingOrAttr = true := by
  obtain ⟨b, hd, ts, h1, h2, body, head, log, h3, h4, -, h6⟩ :=
    ssr_hydrate_all P (S.awaited A) M hM g n sc ns is out before after headBefore headAfter recover
      h hs hh hf ht hb hhb hwf
  refine ⟨b, hd, ts, h1, h2, body, head, log, ?_, h4, h6⟩
  simp only [hydrateAsync, hsame]
  exact h3

/-! ## `render` of the root instance of the core language -/

section root
variable (P : Prog) (S : SCtx V) (M : Markers) (n : Nat) (sc : Scope V) (ns : List RNode)

/-- RenderInstance of the root instance for a fragment of the core language
    (sec-renderinstance, sec-rendercomponent step 5, sec-annex-d-ssr-int-root): the `body` and
    `head` of `ssrTree` as HTML, no title and no styles (the core language has neither), and the
    hydratable table `hy` that the render filled (the core language has no `hydratable` call, so
    it is given). An exception of user code is a user exception of the API; the core language
    starts no asynchronous work and registers no `onDestroy` callback. -/
def coreComponent {E T : Type} (err : V → E) (hy : T) : Api.Component E T where
  run _ := match ssrTree (L := Lis V) P S M n sc ns with
    | .ok (b, h) => .ok { head := [String.ofList (serList h)], body := [String.ofList (serList b)],
                          title := "", styles := [], hydratables := hy }
    | .error (.js v) => .error (.user (err v))
    | .error (.model m) => .error (.svelte m)
  started _ := false
  callbacks _ := []

/-- **The result of `render` for the core language** (sec-rendercomponent, ssr.output.order,
    sec-annex-d-ssr-int-root): read synchronously, with an empty hydratable table, the result's
    `body` is the HTML of the body of `ssrTree`, its `head` the HTML of the head content, no CSP
    hash, and the only event is the abort of the render's signal. -/
theorem core_render_sync {E T : Type} (H : Api.Hydr T) (o : Api.RenderOpts) (err : V → E) (hy : T)
    (b h : List (DNode (Lis V))) (hr : ssrTree P S M n sc ns = .ok (b, h))
    (hp : (o.idPrefix.map Api.hasDashDash).getD false = false) :
    Api.renderComponent H (coreComponent P S M n sc ns err hy) o .sync =
      (.ok { head := String.ofList (serList h), body := String.ofList (serList b), hashes := [] },
        [.abort]) := by
  simp [Api.renderComponent, hp, Api.completion, coreComponent, hr, Api.finish, Api.firstThrow,
    Api.resultOf, Api.destroyEvents]

/-- **From `render` to `hydrate`** (sec-rendercomponent, ssr.output.body, api.hydrate.adopt,
    sec-annex-d-ssr-int-root): for a fragment of the core language with any attributes, under the
    hypotheses of `ssr_hydrate_all`, the `body` String of the result of `render`, parsed and
    hydrated, adopts every node with attribute repairs only and leaves the client's DOM. The head
    nodes given to hydration are those whose serialization is the `head` String of the result;
    the `head` String itself is not parsed here. -/
theorem core_render_hydrate {E T : Type} (hM : M.OK) (H : Api.Hydr T) (o : Api.RenderOpts)
    (err : V → E) (hy : T) (hp : (o.idPrefix.map Api.hasDashDash).getD false = false)
    (g : Nat) (is : List (Inst V)) (out : List (DNode (Lis V)))
    (before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (hs : sRender P S M n sc ns = .ok out)
    (hh : Inst.healthyL is = true) (hf : noFailedL M out = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL out)) = true) :
    ∃ res, (Api.renderComponent H (coreComponent P S M n sc ns err hy) o .sync).1 = .ok res ∧
      ∃ headNodes ts body head log,
        res.head = String.ofList (serList headNodes) ∧
        render P S.srv n sc ns = .ok ts ∧
        hydrate P S M g n sc ns (before ++ parseHtml res.body.toList ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        ARel3 RepairedFrom (stripList body) (stripList (before ++ parseHtml res.body.toList ++ after))
          (stripList before ++ domOfL (Tree.stripL ts) ++ stripList after) ∧
        log.all HAction.adoptingOrAttr = true := by
  obtain ⟨b, hd, ts, h1, h2, body, head, log, h3, h4, -, h6⟩ :=
    ssr_hydrate_all P S M hM g n sc ns is out before after headBefore headAfter recover
      h hs hh hf ht hb hhb hwf
  refine ⟨_, by rw [core_render_sync P S M n sc ns H o err hy b hd h1 hp], hd, ts, body, head, log,
    rfl, h2, ?_, ?_, h6⟩
  · simp only [String.toList_ofList]; exact h3
  · simp only [String.toList_ofList]; exact h4

/-- **`render` of the core language with hydratable values** (sec-rendercomponent steps 5-7 and
    12-14, api.hydratable.server.script, ssr.output.order, sec-annex-d-ssr-int-root): an awaited
    render of a fragment of the core language, with SerializeHydratables (`hydrOf`) and a table
    that is not empty, that succeeds has the `head` the serialized `script` element of the table
    followed by the HTML of the head content of `ssrTree`, the `body` the HTML of its body, and
    the abort of the render's signal as its only event. -/
theorem core_render_hydratables {E S' : Type} (Z : Hydratable.Ser V S') (nonce : Str) (hash : Bool)
    (sha : String → String) (o : Api.RenderOpts) (err : V → E) (hy : Hydratable.Table V S')
    (b hd : List (DNode (Lis V))) (hr : ssrTree P S M n sc ns = .ok (b, hd))
    (res : Api.RenderResult) (evs : List Api.Event)
    (h : Api.renderComponent (Hydratable.hydrOf Z nonce hash sha)
      (coreComponent P S M n sc ns err hy) o .async = (.ok res, evs))
    (ht : hy ≠ []) :
    res.head = String.ofList (serList [Hydratable.scriptElem (L := Unit) Z nonce hash hy]) ++
      String.ofList (serList hd) ∧
    res.body = String.ofList (serList b) ∧ evs = [.abort] := by
  have hrun : (coreComponent P S M n sc ns err hy).run .async =
      .ok { head := [String.ofList (serList hd)], body := [String.ofList (serList b)],
            title := "", styles := [], hydratables := hy } := by
    simp [coreComponent, hr]
  have hne : hy.isEmpty = false := by cases hy <;> simp_all
  unfold Api.renderComponent at h
  split at h
  · simp at h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · cases hs : (Hydratable.serializeHydratables (L := Unit) Z nonce hash hy).2 with
      | error code =>
        simp [Api.completion, hrun, Hydratable.hydrOf, hs, Api.finish] at h1
      | ok o' =>
        cases o' with
        | none =>
          exfalso
          simp only [Hydratable.serializeHydratables, hne, Bool.false_eq_true, ite_false] at hs
          split at hs <;> simp at hs
        | some el =>
          have hel : el = Hydratable.scriptElem Z nonce hash hy := by
            simp only [Hydratable.serializeHydratables, hne, Bool.false_eq_true, ite_false] at hs
            split at hs
            · simp at hs
            · simp at hs; exact hs.symm
          subst hel
          simp [Api.completion, hr, hs, Hydratable.hydrOf, Api.finish, coreComponent,
            Api.firstThrow, Api.resultOf] at h1
          rw [← h1]
    · cases hs : (Hydratable.serializeHydratables (L := Unit) Z nonce hash hy).2 with
      | error code =>
        simp [Api.completion, hrun, Hydratable.hydrOf, hs, Api.finish] at h1
      | ok o' =>
        cases o' <;>
        simp [Api.completion, hr, Hydratable.hydrOf, hs, Api.finish, coreComponent,
            Api.firstThrow, Api.resultOf] at h1 <;> rw [← h1]
    · rw [← h2]; simp [Api.destroyEvents, coreComponent]

end root

/-! ## Custom element data during hydration -/

section ce
open SvelteElements SvelteElements.CE.Full
variable {W : Type} (D : DOracle W) (key : String) (defined : Bool) (setters : List String)

/-- SetCustomElementData (`setCEData`, sec-setcustomelementdata) for each attribute of a custom
    element, in order (ce.data.hydration): the action for each attribute name and the memo after
    them. -/
def ceRun : DataMemo → List (String × W) → List (String × DataAct W) × DataMemo
  | m, [] => ([], m)
  | m, (n, v) :: rest =>
    let r := setCEData D key defined setters m n v
    let t := ceRun r.2 rest
    ((n, r.1) :: t.1, t.2)

/-- What an action does to the attributes of the element (sec-setcustomelementdata steps 5 to 7):
    `setAttribute`, `removeAttribute`, or nothing to the attributes (a property assignment
    changes a property). -/
def ceApply (attrs : List (String × String)) : String × DataAct W → List (String × String)
  | (n, .setAttr s) => setAttr n s attrs
  | (n, .removeAttr) => remAttr n attrs
  | _ => attrs

/-- The property assignments among the actions, with their values (ce.data.setter). -/
def ceProps : List (String × DataAct W) → List (String × W)
  | [] => []
  | (n, .prop v) :: rest => (n, v) :: ceProps rest
  | _ :: rest => ceProps rest

/-- The data of a custom element during hydration (ce.data.hydration, sec-annex-d-ssr-int-root):
    the element claimed from the server has the server's attributes `sv`; SetCustomElementData is
    performed for every attribute with the client's values `attrs`, from the memo of the document
    (`seen`) with nothing set on this element by the algorithm yet. The result is the element's
    attributes and the property assignments. -/
def ceHydrate (seen : List String) (sv : List (String × String)) (attrs : List (String × W)) :
    List (String × String) × List (String × W) :=
  let acts := (ceRun D key defined setters ⟨seen, []⟩ attrs).1
  (acts.foldl ceApply sv, ceProps acts)

/-- The data of a custom element created by the client (sec-setcustomelementdata): the same, on
    an element without attributes. -/
def ceMount (seen : List String) (attrs : List (String × W)) :
    List (String × String) × List (String × W) :=
  ceHydrate D key defined setters seen [] attrs

/-- **The property assignments of hydration are the client's** (ce.data.hydration,
    ce.data.setter): whatever the server rendered, `ceHydrate` assigns the same properties, with
    the same client values, as `ceMount`. This is `rfl`: it restates the definition. -/
theorem ceHydrate_as_client (seen : List String) (sv : List (String × String))
    (attrs : List (String × W)) :
    (ceHydrate D key defined setters seen sv attrs).2 = (ceMount D key defined setters seen attrs).2 := rfl

theorem getAttr_setAttr_self (n s : String) :
    ∀ (l : List (String × String)), getAttr n (setAttr n s l) = some s
  | [] => by simp [setAttr, getAttr]
  | (k, v) :: l => by
    by_cases hk : k = n
    · subst hk; simp [setAttr, getAttr]
    · simp [setAttr, getAttr, hk, getAttr_setAttr_self n s l]

theorem getAttr_setAttr_other (n m s : String) (h : m ≠ n) :
    ∀ (l : List (String × String)), getAttr m (setAttr n s l) = getAttr m l
  | [] => by simp [setAttr, getAttr, Ne.symm h]
  | (k, v) :: l => by
    by_cases hk : k = n
    · subst hk; simp [setAttr, getAttr, Ne.symm h]
    · simp only [setAttr, hk, ite_false, getAttr]
      split
      · rfl
      · exact getAttr_setAttr_other n m s h l

theorem getAttr_remAttr_self (n : String) :
    ∀ (l : List (String × String)), getAttr n (remAttr n l) = none
  | [] => rfl
  | (k, v) :: l => by
    by_cases hk : k = n
    · subst hk; simp [remAttr, getAttr_remAttr_self k l]
    · simp [remAttr, getAttr, hk, getAttr_remAttr_self n l]

theorem getAttr_remAttr_other (n m : String) (h : m ≠ n) :
    ∀ (l : List (String × String)), getAttr m (remAttr n l) = getAttr m l
  | [] => rfl
  | (k, v) :: l => by
    by_cases hk : k = n
    · subst hk
      simp only [remAttr, ite_true, getAttr, Ne.symm h, ite_false]
      exact getAttr_remAttr_other k m h l
    · simp only [remAttr, hk, ite_false, getAttr]
      split
      · rfl
      · exact getAttr_remAttr_other n m h l

/-- What the actions leave in attribute `n` (ce.data.hydration): the last action on `n` that
    sets or removes the attribute decides it; without one, the attribute is as before. -/
def lastAttrAct (n : String) : List (String × DataAct W) → Option (Option String)
  | [] => none
  | (k, a) :: rest =>
    match lastAttrAct n rest with
    | some r => some r
    | none =>
      if k = n then
        match a with
        | .setAttr s => some (some s)
        | .removeAttr => some none
        | _ => none
      else none

theorem foldl_ceApply (n : String) :
    ∀ (acts : List (String × DataAct W)) (l : List (String × String)),
      getAttr n (acts.foldl ceApply l) =
        match lastAttrAct n acts with
        | some r => r
        | none => getAttr n l
  | [], l => rfl
  | (k, a) :: rest, l => by
    simp only [List.foldl_cons, lastAttrAct]
    rw [foldl_ceApply n rest]
    cases hr : lastAttrAct n rest with
    | some r => rfl
    | none =>
      simp only
      by_cases hk : k = n
      · subst hk
        cases a with
        | setAttr s => simp [ceApply, getAttr_setAttr_self]
        | removeAttr => simp [ceApply, getAttr_remAttr_self]
        | prop v => simp [ceApply]
        | nothing => simp [ceApply]
      · simp only [hk, ite_false]
        cases a with
        | setAttr s => simp [ceApply, getAttr_setAttr_other k n s (Ne.symm hk)]
        | removeAttr => simp [ceApply, getAttr_remAttr_other k n (Ne.symm hk)]
        | prop v => simp [ceApply]
        | nothing => simp [ceApply]

/-- **An attribute set during hydration has the client's String** (ce.data.hydration,
    ce.data.undefined-primitive, ce.data.defined-no-setter): when the last action of
    SetCustomElementData on attribute `n` sets it to `s` (removes it), the hydrated element has
    `n` equal to `s` (no `n`), whatever the server rendered, as after a client mount. -/
theorem ceHydrate_attr (seen : List String) (sv : List (String × String)) (attrs : List (String × W))
    (n : String) (r : Option String)
    (h : lastAttrAct n (ceRun D key defined setters ⟨seen, []⟩ attrs).1 = some r) :
    getAttr n (ceHydrate D key defined setters seen sv attrs).1 = r ∧
      getAttr n (ceMount D key defined setters seen attrs).1 = r := by
  simp [ceMount, ceHydrate, foldl_ceApply, h]

/-- **An attribute that SetCustomElementData does not write keeps the server's value**
    (ce.data.hydration, sec-annex-d-ssr-int-root): when no action sets or removes attribute `n`
    (for example a prop assigned through a setter, ce.data.setter), the hydrated element keeps
    the server's attribute `n`, while a client mount has none. -/
theorem ceHydrate_server_attr (seen : List String) (sv : List (String × String))
    (attrs : List (String × W)) (n : String)
    (h : lastAttrAct n (ceRun D key defined setters ⟨seen, []⟩ attrs).1 = none) :
    getAttr n (ceHydrate D key defined setters seen sv attrs).1 = getAttr n sv ∧
      getAttr n (ceMount D key defined setters seen attrs).1 = none := by
  simp [ceMount, ceHydrate, foldl_ceApply, h, getAttr]

/-- **A setter receives the client's value** (ce.data.hydration, ce.data.setter): on a custom
    element whose key is defined, an attribute named like a setter is assigned to the property
    with the client's value, unchanged, the first action of hydration. -/
theorem ceHydrate_prop (seen : List String) (sv : List (String × String)) (n : String) (v : W)
    (rest : List (String × W)) (hd : defined = true) (hs : setters.contains n = true) :
    ∃ more, (ceHydrate D key defined setters seen sv ((n, v) :: rest)).2 = (n, v) :: more := by
  simp only [ceHydrate, ceRun]
  have : (setCEData D key defined setters ⟨seen, []⟩ n v).1 = .prop v := by
    have hs' : n ∈ setters := by simpa using hs
    simp [setCEData, ceAct, hd, hs']
  rw [this]
  exact ⟨_, rfl⟩

end ce

end SvelteSSR
