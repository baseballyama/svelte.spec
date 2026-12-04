/-
  Annex D.7 (SvelteSSR): the claim of the server's nodes by the hydration cursor, as a program of
  the renderer on the node store (sec-annex-d-ssr-rows1822-store).

  `hydL p S ts` is the part of hydration that claims the server's nodes `S` (laid out under `p`)
  for the client's template `ts` (sec-hydrateroot step 2.b): in document order, a client node
  that the server wrote claims the node at the cursor, which must have its kind and element name,
  and the cursor moves past it; a text of the client that is empty, which the server does not
  write (markup.expression-tag.server), is created as a new empty text and inserted before the
  cursor. No claimed node is moved. A claimed text gets the client's text when it differs
  (hydrate.text.repair). A claimed element gets the client value of each attribute
  (hydrate.attribute.repair) except `src`, `srcset` and the `href` of `link`, on which hydration
  makes no call at all, so that they keep the server's value (attr.runtime.hydration-src); a
  server attribute that the client does not render, other than those, is removed (required for
  an attribute whose client value is nullish, hydrate.attribute.repair; for one that the client
  does not render at all, removal is implementation-defined and the reference keeps it, Annex E,
  sec-hydration-repairs: the client model's attributes, `EData.attrs`, do not tell the two apart).

  Theorems:

  * `hydL_ref`: on the reference store, for a server layout that the client's template claims
    (`ClaimI`), the program runs to its continuation with: every server node at its store node,
    in place, and in document order the nodes of the new layout that the server wrote are exactly
    the server's nodes (`wPosL R = posL S`); every other node an empty text of the client at a new
    store node; the layout equal to the client's template up to `src`, `srcset` and `link href`
    (`KEqL`); those attributes of every server element unchanged (`KeptA`); the registered
    listeners unchanged.
  * `hydL_listenerCalls`, `hydL_attrCalls`: the program makes no listener call, and its
    `setAttribute` and `removeAttribute` calls are on server elements and never on `src`,
    `srcset` or the `href` of `link`.
-/
import SvelteElements.RendererBlocksKeepStore
import SvelteSSR.Hydrate

namespace SvelteSSR.R1822St

open SvelteElements SvelteElements.Ext SvelteElements.Ext.Blk

set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## The attributes that hydration keeps -/

/-- **The attributes whose server value hydration keeps** (attr.runtime.hydration-src,
    hydrate.attribute.repair; sec-annex-d-ssr-rows1822-store): `src`, `srcset`, and `href` of a
    `link` element; the predicate `keepsServerValue` of `SvelteSSR.hydrate`. -/
def keepsK (n j : String) : Bool := SvelteSSR.keepsServerValue n.toList j.toList

/-- The attributes of a claimed element after hydration (hydrate.attribute.repair,
    attr.runtime.hydration-src; sec-annex-d-ssr-rows1822-store): the server's `as0` for the names
    that hydration keeps, the client's `as` for the others. -/
def hA (n : String) (as0 as : List (String × String)) : List (String × String) :=
  as0.filter (fun a => keepsK n a.1) ++ as.filter (fun a => !keepsK n a.1)

/-- **The attribute program of a claimed element** (hydrate.attribute.repair,
    attr.runtime.hydration-src, renderer.attr.nullish; sec-annex-d-ssr-rows1822-store):
    `setAttribute` for each client attribute other than those that hydration keeps, then
    `removeAttribute` for each server attribute that the client does not render and that
    hydration does not keep. -/
def hAttrProg {E : Type} (x : Nat) (n : String) (as0 as : List (String × String)) (next : XProg String E) :
    XProg String E :=
  attrsProg x (as.filter (fun a => !keepsK n a.1))
    ((as0.filter (fun a => !keepsK n a.1 && (getAttr a.1 as).isNone)).foldr
      (fun a acc => .removeAttribute x a.1 acc) next)

/-! ## The claim -/

/-- **The server's template claimed by the client's** (sec-hydrateroot step 2.b, sec-hydrate,
    hydrate.text.repair, hydrate.attribute.repair, markup.expression-tag.server,
    event.server.omitted; sec-annex-d-ssr-rows1822-store): in document order, each client text that
    is not empty has a server text, each client element a server element of the same name, with
    no listeners (the server renders no event attribute), whose children the client's children
    claim; texts and attributes may differ; and a client text that is empty has no server node
    (the server writes no text node for it). The identities of the server's nodes are not used:
    the claim is by position. A text that is empty on one side only, which the reference tells
    apart with its markers, is outside the claim. -/
inductive ClaimI : List INode → List INode → Prop
  | nil : ClaimI [] []
  | text {id0 id : SvelteRender.NodeId} {s0 s : String} {os ts : List INode} :
      s ≠ "" → ClaimI os ts → ClaimI (.text id0 s0 :: os) (.text id s :: ts)
  | elem {id0 id : SvelteRender.NodeId} {n : String} {as0 as : List (String × String)}
      {evs : List (String × Bool × Nat)} {cs0 cs os ts : List INode} :
      ClaimI cs0 cs → ClaimI os ts → ClaimI (.elem id0 n as0 [] cs0 :: os) (.elem id n as evs cs :: ts)
  | empty {id : SvelteRender.NodeId} {os ts : List INode} :
      ClaimI os ts → ClaimI os (.text id "" :: ts)

/-- Whether a client node is an empty text, which the server does not write
    (markup.expression-tag.server; sec-annex-d-ssr-rows1822-store). -/
def isEmptyT : INode → Bool
  | .text _ s => s == ""
  | .elem _ _ _ _ _ => false

/-- Whether the client node `t` claims the server node `o` at the cursor (sec-hydrateroot step
    2.b; sec-annex-d-ssr-rows1822-store): a text claims a text, an element an element of the same
    name. -/
def claims : PN → INode → Bool
  | .text _ _ _, .text _ _ => true
  | .elem _ _ n _ _ _, .elem _ n' _ _ _ => n == n'
  | _, _ => false

section prog
variable {E : Type}

mutual
/-- **The repair of a claimed node** (hydrate.text.repair, hydrate.attribute.repair,
    attr.runtime.hydration-src; sec-annex-d-ssr-rows1822-store): `setText` when the text
    differs; on an element, `hAttrProg` and the claim of its children. -/
def hydN (o : PN) (t : INode) (len : Nat) (k : Nat → XProg String E) : XProg String E :=
  match o, t with
  | .text _ x s0, .text _ s => if s0 = s then k len else .setText x s (k len)
  | .elem _ x n as0 _ cs, .elem _ _ as _ cs' => hAttrProg x n as0 as (hydL x cs cs' len k)
  | _, _ => k len

/-- **The claim of the children of `p`** (sec-hydrateroot step 2.b, api.hydrate.adopt,
    markup.expression-tag.server; sec-annex-d-ssr-rows1822-store): `S` are the server's nodes from
    the cursor on; for each client node in order, an empty text is created and inserted before
    the cursor, any other node claims the node at the cursor and the cursor moves past it. A
    mismatch (sec-hydrate, `hydration_mismatch`) is not modelled: the program stops. -/
def hydL (p : Nat) (S : List PN) (ts : List INode) (len : Nat) (k : Nat → XProg String E) :
    XProg String E :=
  match ts with
  | [] => k len
  | t :: ts =>
    if isEmptyT t then
      .create (.text "") (.insert p len (S.head?.map PN.pos) (hydL p S ts (len + 1) k))
    else
      match S with
      | o :: S' => if claims o t then hydN o t len (fun len' => hydL p S' ts len' k) else .done
      | [] => .done
end

end prog

mutual
/-- The layout after `hydN`, and the number of variables bound
    (sec-annex-d-ssr-rows1822-store): the server's store node with the client's identity, text,
    event attributes and children, and the attributes `hA`. -/
def rN (o : PN) (t : INode) (len : Nat) : PN × Nat :=
  match o, t with
  | .text _ x _, .text id s => (.text id x s, len)
  | .elem _ x n as0 _ cs, .elem id _ as evs cs' =>
    let r := rL cs cs' len
    (.elem id x n (hA n as0 as) evs r.1, r.2)
  | _, _ => (o, len)

/-- The layout after `hydL`, and the number of variables bound (sec-annex-d-ssr-rows1822-store). -/
def rL (S : List PN) (ts : List INode) (len : Nat) : List PN × Nat :=
  match ts with
  | [] => ([], len)
  | t :: ts =>
    if isEmptyT t then
      let b := rL S ts (len + 1)
      (.text t.id len "" :: b.1, b.2)
    else
      match S with
      | o :: S' =>
        if claims o t then
          let a := rN o t len
          let b := rL S' ts a.2
          (a.1 :: b.1, b.2)
        else ([], len)
      | [] => ([], len)
end

/-! ## What the claim leaves -/

mutual
/-- The store nodes of the nodes of a layout that the server writes, in document order: every
    node but the empty texts (markup.expression-tag.server; sec-annex-d-ssr-rows1822-store). -/
def wPos : PN → List Nat
  | .text _ x s => if s = "" then [] else [x]
  | .elem _ x _ _ _ cs => x :: wPosL cs
/-- `wPos` of each node (sec-annex-d-ssr-rows1822-store). -/
def wPosL : List PN → List Nat
  | [] => []
  | t :: ts => wPos t ++ wPosL ts
end

mutual
/-- **Two templates equal up to the attributes that hydration keeps** (attr.runtime.hydration-src;
    sec-annex-d-ssr-rows1822-store): the same identities, texts, element names, event attributes
    and nesting, and for every attribute name other than `src`, `srcset` and the `href` of `link`
    the same value (that of its last occurrence). -/
def KEq : INode → INode → Prop
  | .text id s, .text id' s' => id = id' ∧ s = s'
  | .elem id n as evs cs, .elem id' n' as' evs' cs' =>
    id = id' ∧ n = n' ∧ evs = evs' ∧
      (∀ j, keepsK n j = false → getAttr j as.reverse = getAttr j as'.reverse) ∧ KEqL cs cs'
  | _, _ => False
/-- `KEq` for each node of two lists of the same length (sec-annex-d-ssr-rows1822-store). -/
def KEqL : List INode → List INode → Prop
  | [], [] => True
  | a :: as, b :: bs => KEq a b ∧ KEqL as bs
  | _, _ => False
end

/-- **The attributes that hydration keeps are unchanged** (attr.runtime.hydration-src;
    sec-annex-d-ssr-rows1822-store): for every element among the store nodes of `S`, the value of
    each attribute `src`, `srcset` and `href` of `link` in `st'` is its value in `st`. -/
def KeptA (st st' : Store Nat String) (S : List PN) : Prop :=
  ∀ x ∈ posL S, ∀ (r : Rec Nat String) (n : String) (as : List (String × String)),
    st x = some r → r.kind = .element n as →
    ∃ (r' : Rec Nat String) (as' : List (String × String)), st' x = some r' ∧
      r'.kind = .element n as' ∧ ∀ j, keepsK n j = true → getAttr j as' = getAttr j as

mutual
/-- The store node and the name of each element of a laid-out node and of its descendants
    (sec-annex-d-ssr-rows1822-store). -/
def elemsP : PN → List (Nat × String)
  | .text _ _ _ => []
  | .elem _ x n _ _ cs => (x, n) :: elemsPL cs
/-- `elemsP` of each node (sec-annex-d-ssr-rows1822-store). -/
def elemsPL : List PN → List (Nat × String)
  | [] => []
  | t :: ts => elemsP t ++ elemsPL ts
end

/-- The `setAttribute` and `removeAttribute` calls of a program, as (element variable, name)
    (sec-renderer-objects; sec-annex-d-ssr-rows1822-store), in the straight-line part: it stops at
    the first read, connection, boundary or `raise`, so it lists every call only for programs
    without them, such as `hydL`. -/
def attrCalls {E : Type} : XProg String E → List (Nat × String)
  | .setAttribute x k _ next => (x, k) :: attrCalls next
  | .removeAttribute x k next => (x, k) :: attrCalls next
  | .create _ next => attrCalls next
  | .setText _ _ next => attrCalls next
  | .insert _ _ _ next => attrCalls next
  | .remove _ next => attrCalls next
  | .addListener _ _ _ _ next => attrCalls next
  | .removeListener _ _ _ _ next => attrCalls next
  | _ => []

/-! ## The attribute program on the store -/

theorem getAttr_filterK (f : String → Bool) (j : String) : ∀ (l : List (String × String)),
    getAttr j (l.filter (fun a => f a.1)) = if f j then getAttr j l else none
  | [] => by simp [getAttr]
  | (a, b) :: l => by
    by_cases ha : a = j
    · subst ha
      by_cases hf : f a = true
      · simp [getAttr, hf]
      · have hf' : f a = false := by simpa using hf
        simp [hf', getAttr_filterK f a l]
    · by_cases hf : f a = true
      · simp [getAttr, hf, ha, getAttr_filterK f j l]
      · have hf' : f a = false := by simpa using hf
        simp [getAttr, hf', ha, getAttr_filterK f j l]

theorem getAttr_filterK_rev (f : String → Bool) (j : String) (l : List (String × String)) :
    getAttr j (l.filter (fun a => f a.1)).reverse = if f j then getAttr j l.reverse else none := by
  rw [← List.filter_reverse, getAttr_filterK]

/-- **The value of each attribute after hydration** (hydrate.attribute.repair,
    attr.runtime.hydration-src; sec-annex-d-ssr-rows1822-store): the server's value for `src`,
    `srcset` and the `href` of `link`, the client's for every other name. -/
theorem getAttr_hA (n j : String) (as0 as : List (String × String)) :
    getAttr j (hA n as0 as).reverse = if keepsK n j then getAttr j as0.reverse else getAttr j as.reverse := by
  simp only [hA, List.reverse_append]
  rw [SvelteElements.Ext.getAttr_append, getAttr_filterK_rev (fun s => !keepsK n s),
    getAttr_filterK_rev (fun s => keepsK n s)]
  cases keepsK n j <;> simp

variable {E : Type}

/-- **The attribute program of a claimed element on the store** (hydrate.attribute.repair,
    attr.runtime.hydration-src, renderer.attr.nullish; sec-annex-d-ssr-rows1822-store): when
    element `x` shows the server's attributes `as0` (the value of the last occurrence of each
    name), `hAttrProg` runs to its continuation with `x` showing `hA n as0 as`, and the value of
    each attribute that hydration keeps is the one it had. -/
theorem hAttrProg_ref (x : Nat) (n : String) (as0 as : List (String × String)) (next : XProg String E)
    (B : XRef String) (len : Nat) (τ : List (Out String E)) (r : Rec Nat String)
    (asS : List (String × String)) (hx : B.1 x = some r) (hk : r.kind = .element n asS)
    (hold : ∀ j, getAttr j asS = getAttr j as0.reverse) :
    ∃ as', execRefX (hAttrProg x n as0 as next) B len τ =
        execRefX next (B.1.upd x (fun r => { r with kind := .element n as' }), B.2) len τ ∧
      (∀ j, getAttr j as' = getAttr j (hA n as0 as).reverse) ∧
      (∀ j, keepsK n j = true → getAttr j as' = getAttr j asS) := by
  simp only [hAttrProg]
  obtain ⟨as1, h1, h2⟩ := setAttrs_ref x (as.filter (fun a => !keepsK n a.1)) _ B len τ r n asS hx hk
  have hx1 : (B.1.upd x (fun r => { r with kind := .element n as1 })) x =
      some { r with kind := .element n as1 } := by simp [Store.upd, hx]
  obtain ⟨as2, h3, h4⟩ := remsRef x (as0.filter (fun a => !keepsK n a.1 && (getAttr a.1 as).isNone)) next
    (B.1.upd x (fun r => { r with kind := .element n as1 }), B.2) len τ _ n as1 hx1 rfl
  have hrem : ∀ j, (as0.filter (fun a => !keepsK n a.1 && (getAttr a.1 as).isNone)).any (fun p => p.1 == j) = true ↔
      (keepsK n j = false ∧ getAttr j as = none ∧ ∃ q ∈ as0, q.1 = j) := by
    intro j
    rw [List.any_eq_true]
    constructor
    · rintro ⟨q, hq, he⟩
      rw [List.mem_filter] at hq
      have e : q.1 = j := by simpa using he
      rw [e] at hq
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hq
      exact ⟨hq.2.1, hq.2.2, q, hq.1, e⟩
    · rintro ⟨h1, h2, q, hq, e⟩
      refine ⟨q, List.mem_filter.mpr ⟨hq, ?_⟩, by simp [e]⟩
      rw [e, h1, h2]; rfl
  have hnone : ∀ j, (∀ q ∈ as0, q.1 ≠ j) → getAttr j as0.reverse = none := by
    intro j h
    rw [getAttr_none_iff]; intro q hq; exact h q (List.mem_reverse.mp hq)
  have hgj : ∀ j, getAttr j as2 = getAttr j (hA n as0 as).reverse := by
    intro j
    rw [h4 j, getAttr_hA, h2 j, hold j, getAttr_filterK_rev (fun s => !keepsK n s)]
    cases hK : keepsK n j
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      cases hc : getAttr j as.reverse with
      | some w =>
        have hc' : getAttr j as ≠ none := by
          intro h0
          have := getAttr_isNone_reverse j as
          rw [hc, h0] at this; cases this
        have : (as0.filter (fun a => !keepsK n a.1 && (getAttr a.1 as).isNone)).any (fun p => p.1 == j) ≠ true :=
          fun h => hc' ((hrem j).mp h).2.1
        simp [this]
      | none =>
        have hc' : getAttr j as = none := by
          have := getAttr_isNone_reverse j as
          rw [hc] at this; cases h0 : getAttr j as <;> simp_all
        by_cases hq : ∃ q ∈ as0, q.1 = j
        · have : (as0.filter (fun a => !keepsK n a.1 && (getAttr a.1 as).isNone)).any (fun p => p.1 == j) = true :=
            (hrem j).mpr ⟨hK, hc', hq⟩
          simp [this]
        · have : (as0.filter (fun a => !keepsK n a.1 && (getAttr a.1 as).isNone)).any (fun p => p.1 == j) ≠ true :=
            fun h => hq ((hrem j).mp h).2.2
          simp only [this]
          exact hnone j (fun q hq' e => hq ⟨q, hq', e⟩)
    · have : (as0.filter (fun a => !keepsK n a.1 && (getAttr a.1 as).isNone)).any (fun p => p.1 == j) ≠ true :=
        fun h => by have := ((hrem j).mp h).1; rw [hK] at this; cases this
      simp [this]
  refine ⟨as2, ?_, hgj, ?_⟩
  · rw [h1, h3]
    congr 2
    funext m
    simp only [Store.upd]
    split
    · rename_i hm; subst hm; simp [hx]
    · rfl
  · intro j hK
    have : (as0.filter (fun a => !keepsK n a.1 && (getAttr a.1 as).isNone)).any (fun p => p.1 == j) ≠ true :=
      fun h => by have := ((hrem j).mp h).1; rw [hK] at this; cases this
    rw [h4 j, h2 j, getAttr_filterK_rev (fun s => !keepsK n s)]
    simp [this, hK]

theorem attrsProg_listenerCalls (x : Nat) : ∀ (l : List (String × String)) (next : XProg String E),
    listenerCalls (attrsProg x l next) = listenerCalls next
  | [], _ => rfl
  | (_, _) :: l, next => by simp [attrsProg, listenerCalls, attrsProg_listenerCalls x l next]

theorem rems_listenerCalls (x : Nat) : ∀ (l : List (String × String)) (next : XProg String E),
    listenerCalls (l.foldr (fun a acc => .removeAttribute x a.1 acc) next) = listenerCalls next
  | [], _ => rfl
  | _ :: l, next => by simp [listenerCalls, rems_listenerCalls x l next]

theorem hAttrProg_listenerCalls (x : Nat) (n : String) (as0 as : List (String × String)) (next : XProg String E) :
    listenerCalls (hAttrProg x n as0 as next) = listenerCalls next := by
  simp [hAttrProg, attrsProg_listenerCalls, rems_listenerCalls]

theorem attrsProg_attrCalls (x : Nat) : ∀ (l : List (String × String)) (next : XProg String E),
    attrCalls (attrsProg x l next) = l.map (fun a => (x, a.1)) ++ attrCalls next
  | [], _ => rfl
  | (_, _) :: l, next => by simp [attrsProg, attrCalls, attrsProg_attrCalls x l next]

theorem rems_attrCalls (x : Nat) : ∀ (l : List (String × String)) (next : XProg String E),
    attrCalls (l.foldr (fun a acc => .removeAttribute x a.1 acc) next) = l.map (fun a => (x, a.1)) ++ attrCalls next
  | [], _ => rfl
  | _ :: l, next => by simp [attrCalls, rems_attrCalls x l next]

/-- **The attribute program calls nothing on the attributes that hydration keeps**
    (attr.runtime.hydration-src; sec-annex-d-ssr-rows1822-store). -/
theorem hAttrProg_attrCalls (x : Nat) (n : String) (as0 as : List (String × String)) (next : XProg String E) :
    ∀ c ∈ attrCalls (hAttrProg x n as0 as next), (c.1 = x ∧ keepsK n c.2 = false) ∨ c ∈ attrCalls next := by
  intro c hc
  simp only [hAttrProg, attrsProg_attrCalls, rems_attrCalls, List.mem_append, List.mem_map,
    List.mem_filter] at hc
  rcases hc with ⟨a, ⟨_, ha⟩, rfl⟩ | ⟨a, ⟨_, ha⟩, rfl⟩ | hc
  · left; simpa using ha
  · left; simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha; exact ⟨rfl, ha.1⟩
  · right; exact hc

/-! ## The claim on the store -/

mutual
/-- The identities of the empty texts of a template node and its descendants
    (markup.expression-tag.server; sec-annex-d-ssr-rows1822-store). -/
def emptyI : INode → List SvelteRender.NodeId
  | .text id s => if s = "" then [id] else []
  | .elem _ _ _ _ cs => emptyIL cs
/-- `emptyI` of each node (sec-annex-d-ssr-rows1822-store). -/
def emptyIL : List INode → List SvelteRender.NodeId
  | [] => []
  | t :: ts => emptyI t ++ emptyIL ts
end

theorem insBefore_mid (c a : Nat) (rest : List Nat) : ∀ (A : List Nat), a ∉ A →
    insBefore c (some a) (A ++ a :: rest) = A ++ c :: a :: rest
  | [], _ => by simp [insBefore]
  | y :: A, h => by
    have hy : y ≠ a := fun e => h (e ▸ List.mem_cons_self)
    simp [insBefore, hy, insBefore_mid c a rest A (fun hm => h (List.mem_cons_of_mem _ hm))]

/-- `insert(p, c, a)` for a new node `c` and a child `a` of `p`: `c` is inserted before `a`, and
    no other node changes (sec-renderer-objects). -/
theorem insertX_new_before (st : Store Nat String) (p c a : Nat) (rc rp : Rec Nat String)
    (hc : st c = some rc) (hk : rc.kind.type ≠ .fragment) (hpar : rc.parent = none) (hpc : c ≠ p)
    (hac : a ≠ c) (hp : st p = some rp) (A rest : List Nat) (hch : rp.children = A ++ a :: rest)
    (haA : a ∉ A) (m : Nat) :
    st.insertX p c (some a) m =
      if m = c then some { rc with parent := some p }
      else if m = p then some { rp with children := A ++ c :: a :: rest }
      else st m := by
  unfold Store.insertX
  rw [hc]
  have hdet : st.detach c = st := by
    unfold Store.detach
    rw [hc]
    cases rc with
    | mk kd chs par => simp at hpar; subst hpar; rfl
  have hne : (some a : Option Nat) ≠ some c := by simp [hac]
  cases hkk : rc.kind with
  | fragment => rw [hkk] at hk; exact absurd rfl hk
  | _ =>
    simp only [hkk, hne, ite_false, Store.insert, hdet, Store.upd]
    by_cases h1 : m = c
    · subst h1; simp [hpc, hc, hkk]
    · by_cases h2 : m = p
      · subst h2; simp [h1, hp, hch, insBefore_mid c a rest A haA]
      · simp [h1, h2]

theorem keptA_pre {st0 st st' : Store Nat String} {S : List PN} (h : ∀ y ∈ posL S, st y = st0 y)
    (hk : KeptA st st' S) : KeptA st0 st' S := by
  intro x hx r n as h1 h2
  exact hk x hx r n as (by rw [h x hx]; exact h1) h2

theorem keptA_text (st st' : Store Nat String) (id : SvelteRender.NodeId) (x : Nat) (s0 : String) (S : List PN)
    (r : Rec Nat String) (hx : st x = some r) (hr : r.kind = .text s0) (hS : KeptA st st' S) :
    KeptA st st' (.text id x s0 :: S) := by
  intro y hy r' n as h1 h2
  simp only [posL, posT, List.mem_append, List.mem_singleton] at hy
  rcases hy with rfl | hy
  · rw [hx] at h1; cases h1; rw [hr] at h2; cases h2
  · exact hS y hy r' n as h1 h2

theorem mem_wPos_text {id : SvelteRender.NodeId} {x : Nat} {s : String} (hs : s ≠ "") :
    wPos (.text id x s) = [x] := by simp [wPos, hs]

variable {E : Type}

/-- **The claim of the server's nodes on the store** (sec-hydrateroot step 2.b, api.hydrate.adopt,
    hydrate.text.repair, hydrate.attribute.repair, attr.runtime.hydration-src,
    markup.expression-tag.server, sec-renderer-objects; sec-annex-d-ssr-rows1822-store): when the
    children of `p` are `A` followed by the server's nodes `S` from the cursor on, which the store
    lays out under `p`, and the client's template `ts` claims `S`, the program `hydL p S ts` runs
    to its continuation with: the registered listeners unchanged; the children of `p` being `A`
    and the nodes of the new layout `R`, which the store lays out under `p`; every other node that
    existed and is not in `S` unchanged; in document order, the nodes of `R` that the server
    writes are the store nodes of `S`, in place (adopted); every other node of `R` an empty text
    of `ts` at a store node that did not exist; `R` equal to `ts` up to the attributes that
    hydration keeps; and those attributes of every server element unchanged. -/
theorem hydL_ref {os ts : List INode} (h : ClaimI os ts) :
    ∀ (p : Nat) (S : List PN) (A : List Nat) (len : Nat) (k : Nat → XProg String E) (B : XRef String)
      (τ : List (Out String E)) (rp : Rec Nat String),
    iOfL S = os → B.1 p = some rp → (rp.kind.type = .element ∨ rp.kind.type = .fragment) →
    rp.children = A ++ S.map PN.pos → rp.children.Nodup → (∀ c ∈ rp.children, c < len) →
    LaysPL B.1 p S → (posL S).Nodup → p ∉ posL S → p < len → (∀ y ∈ posL S, y < len) → Fresh B.1 len →
    ∃ B', execRefX (hydL p S ts len k) B len τ = execRefX (k (rL S ts len).2) B' (rL S ts len).2 τ ∧
      B'.2 = B.2 ∧
      B'.1 p = some { rp with children := A ++ (rL S ts len).1.map PN.pos } ∧
      LaysPL B'.1 p (rL S ts len).1 ∧
      (∀ y, y < len → y ≠ p → y ∉ posL S → B'.1 y = B.1 y) ∧
      Fresh B'.1 (rL S ts len).2 ∧ len ≤ (rL S ts len).2 ∧
      (∀ y ∈ posL (rL S ts len).1, y ∈ posL S ∨ (len ≤ y ∧ y < (rL S ts len).2)) ∧
      (posL (rL S ts len).1).Nodup ∧
      wPosL (rL S ts len).1 = posL S ∧
      KEqL (iOfL (rL S ts len).1) ts ∧
      (∀ q ∈ idPosL (rL S ts len).1, q.2 ∉ posL S → q.1 ∈ emptyIL ts ∧ len ≤ q.2) ∧
      KeptA B.1 B'.1 S := by
  induction h with
  | nil =>
    intro p S A len k B τ rp hS hp _ hc _ _ _ _ _ _ _ hf
    cases S with
    | cons o S' => simp [iOfL] at hS
    | nil =>
      have hcA : rp.children = A := by simpa using hc
      refine ⟨B, by simp [hydL, rL], rfl, by rw [hp]; cases rp; simp_all [rL], by simp [rL, LaysPL],
        fun _ _ _ _ => rfl, by simpa [rL] using hf, by simp [rL], by simp [rL, posL], by simp [rL, posL],
        by simp [rL, wPosL, posL], by simp [rL, iOfL, KEqL], by simp [rL, idPosL], ?_⟩
      intro x hx; simp [posL] at hx
  | @empty id os ts hc ih =>
    intro p S A len k B τ rp hS hp hpk hch hnd hcl hL hnp hpn hpl hal hf
    -- the new empty text
    obtain ⟨st1, hS1⟩ : ∃ st1, B.1.alloc len (.text "") = st1 := ⟨_, rfl⟩
    have h1 : st1 len = some ⟨.text "", [], none⟩ := by rw [← hS1]; simp [Store.alloc]
    have hpne : p ≠ len := by omega
    have hp1 : st1 p = some rp := by rw [← hS1]; simp [Store.alloc, hpne, hp]
    have hlen_ch : len ∉ rp.children := fun hm => by have := hcl len hm; omega
    obtain ⟨st2, hS2⟩ : ∃ st2, st1.insertX p len (S.head?.map PN.pos) = st2 := ⟨_, rfl⟩
    have hst2 : ∀ m, st2 m = if m = len then some ⟨.text "", [], some p⟩
        else if m = p then some { rp with children := A ++ len :: S.map PN.pos } else st1 m := by
      intro m
      rw [← hS2]
      cases S with
      | nil =>
        have := insertX_new st1 p len _ h1 (by simp [Kind.type]) rfl (Ne.symm hpne) m
        simp only [List.head?_nil, Option.map_none] at this ⊢
        rw [this, hp1]; simp [hch]
      | cons o S' =>
        have hoA : o.pos ∉ A := by
          intro hm; rw [hch] at hnd
          exact (List.nodup_append.mp hnd).2.2 o.pos hm o.pos (by simp) rfl
        have hol : o.pos ≠ len := by
          have := hal o.pos (mem_posL.mpr ⟨o, by simp, pos_mem_posT o⟩); omega
        have := insertX_new_before st1 p len o.pos _ rp h1 (by simp [Kind.type]) rfl (Ne.symm hpne) hol hp1
          A (S'.map PN.pos) (by simpa using hch) hoA m
        simp only [List.head?_cons, Option.map_some] at this ⊢
        rw [this]; simp
    have hok : st1.okInsertX p len (S.head?.map PN.pos) = true := by
      have htp : st1.hasType p [.element, .fragment] = true := by
        rw [SvelteElements.Ext.hasType_of _ _ _ hp1]; rcases hpk with h | h <;> rw [h] <;> decide
      have htl : st1.hasType len [.fragment, .element, .text, .comment] = true := by
        rw [SvelteElements.Ext.hasType_of _ _ _ h1]; simp [Kind.type]
      have hanc : st1.anchorOK p (S.head?.map PN.pos) = true := by
        cases S with
        | nil => rfl
        | cons o S' => simp [Store.anchorOK, hp1, hch]
      simp [Store.okInsertX, htp, htl, Ne.symm hpne, Store.fragOK, h1, hanc]
    have hfr2 : ∀ y, y ≠ len → y ≠ p → st2 y = B.1 y := by
      intro y h1' h2'; rw [hst2]; simp [h1', h2', ← hS1, Store.alloc]
    have hnd2 : (A ++ [len] ++ S.map PN.pos).Nodup := by
      have : (A ++ [len] ++ S.map PN.pos).Perm (len :: rp.children) := by
        rw [hch]; simp only [List.append_assoc, List.singleton_append]; exact List.perm_middle
      exact this.nodup_iff.mpr (List.nodup_cons.mpr ⟨hlen_ch, hnd⟩)
    have hLS : LaysPL st2 p S := laysPL_frame S hL (fun y hy => by
      have := hal y hy
      exact hfr2 y (by omega) (fun e => hpn (e ▸ hy)))
    obtain ⟨B', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := ih p S (A ++ [len]) (len + 1) k
      (st2, B.2) τ { rp with children := A ++ len :: S.map PN.pos } hS
      (by show st2 p = _; rw [hst2]; simp [hpne]) hpk (by simp) (by simpa using hnd2)
      (by
        intro c hc'
        simp only [List.mem_append, List.mem_cons, List.mem_map] at hc'
        rcases hc' with hc' | rfl | hc'
        · have := hcl c (by rw [hch]; exact List.mem_append_left _ hc'); omega
        · omega
        · obtain ⟨o, ho, rfl⟩ := hc'
          have := hal o.pos (mem_posL.mpr ⟨o, ho, pos_mem_posT o⟩); omega)
      hLS hnp hpn (by omega) (fun y hy => by have := hal y hy; omega)
      (fun j hj => by show st2 j = none; rw [hst2]; simp [show j ≠ len by omega, show j ≠ p by omega, ← hS1, Store.alloc, hf j (by omega)])
    have hres : rL S (.text id "" :: ts) len = (.text id len "" :: (rL S ts (len + 1)).1, (rL S ts (len + 1)).2) := by
      simp [rL, isEmptyT, INode.id]
    rw [hres]
    have hB'len : B'.1 len = some ⟨.text "", [], some p⟩ := by
      rw [g5 len (by omega) (Ne.symm hpne) (fun hm => by have := hal len hm; omega)]; show st2 len = _; rw [hst2]; simp
    refine ⟨B', ?_, g2, ?_, ?_, ?_, g6, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hydL, isEmptyT, beq_self_eq_true, ite_true, execRefX, NewKind.kind, hS1, hok]
      rw [hS2]; exact g1
    · rw [g3]; simp [PN.pos]
    · exact ⟨⟨_, hB'len, rfl, rfl⟩, g4⟩
    · intro y hy hyp hyS
      rw [g5 y (by omega) hyp hyS]; exact hfr2 y (by omega) hyp
    · intro y hy
      simp only [posL, posT, List.mem_append, List.mem_singleton] at hy
      rcases hy with rfl | hy
      · exact .inr ⟨Nat.le_refl _, by omega⟩
      · rcases g8 y hy with h' | h'
        · exact .inl h'
        · exact .inr ⟨by omega, h'.2⟩
    · simp only [posL, posT, List.singleton_append, List.nodup_cons]
      refine ⟨fun hm => ?_, g9⟩
      rcases g8 len hm with h' | h'
      · have := hal len h'; omega
      · omega
    · simp [wPosL, wPos, g10]
    · simp only [iOfL, iOf, KEqL, KEq, true_and]; exact g11
    · intro q hq hqS
      simp only [idPosL, idPosT, List.mem_append, List.mem_singleton] at hq
      rcases hq with rfl | hq
      · simp [emptyIL, emptyI]
      · obtain ⟨e1, e2⟩ := g12 q hq hqS
        exact ⟨by simp [emptyIL, e1], by omega⟩
    · refine keptA_pre (fun y hy => ?_) g13
      have := hal y hy
      exact hfr2 y (by omega) (fun e => hpn (e ▸ hy))
  | @text id0 id s0 s os ts hs hc ih =>
    intro p S A len k B τ rp hS hp hpk hch hnd hcl hL hnp hpn hpl hal hf
    cases S with
    | nil => simp [iOfL] at hS
    | cons o S' =>
      simp only [iOfL, List.cons.injEq] at hS
      obtain ⟨ho, hS'⟩ := hS
      cases o with
      | elem _ _ _ _ _ _ => simp [iOf] at ho
      | text id0' x s0' =>
        simp only [iOf, INode.text.injEq] at ho
        obtain ⟨h1, h2⟩ := ho
        subst id0'; subst s0'
        simp only [LaysPL, LaysP] at hL
        obtain ⟨⟨r, hr1, hr2, hr3⟩, hL'⟩ := hL
        have hxl : x < len := hal x (by simp [posL, posT])
        have hxp : x ≠ p := fun e => hpn (by simp [posL, posT, e])
        have hxS : x ∉ posL S' := by
          simp only [posL, posT, List.singleton_append, List.nodup_cons] at hnp; exact hnp.1
        obtain ⟨st1, hst1, hx1, hfr1⟩ : ∃ st1 : Store Nat String,
            execRefX (hydL p (.text id0 x s0 :: S') (.text id s :: ts) len k) B len τ =
              execRefX (hydL p S' ts len k) (st1, B.2) len τ ∧
            st1 x = some { r with kind := .text s } ∧ ∀ y, y ≠ x → st1 y = B.1 y := by
          have hne : isEmptyT (.text id s) = false := by simp [isEmptyT, hs]
          by_cases he : s0 = s
          · subst he
            refine ⟨B.1, ?_, by rw [hr1]; cases r; simp_all, fun _ _ => rfl⟩
            simp [hydL, hne, claims, hydN]
          · have ht : B.1.hasType x [.text] = true := by rw [SvelteElements.Ext.hasType_of _ _ _ hr1, hr2]; rfl
            refine ⟨B.1.setText x s, ?_, by simp [Store.setText, Store.upd, hr1, hr2, Kind.withText], ?_⟩
            · simp [hydL, hne, claims, hydN, he, execRefX, ht]
            · intro y hy; simp [Store.setText, Store.upd, hy]
        have hnp' : (posL S').Nodup := by
          simp only [posL, posT, List.singleton_append, List.nodup_cons] at hnp; exact hnp.2
        obtain ⟨B', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := ih p S' (A ++ [x]) len k
          (st1, B.2) τ rp hS' (by show st1 p = _; rw [hfr1 p (Ne.symm hxp)]; exact hp) hpk
          (by simpa [PN.pos] using hch) hnd hcl
          (laysPL_frame S' hL' (fun y hy => hfr1 y (fun e => hxS (e ▸ hy))))
          hnp' (fun hm => hpn (by simp [posL, hm])) hpl
          (fun y hy => hal y (by simp [posL, hy]))
          (fun j hj => by show st1 j = none; rw [hfr1 j (by omega)]; exact hf j hj)
        have hres : rL (.text id0 x s0 :: S') (.text id s :: ts) len = (.text id x s :: (rL S' ts len).1, (rL S' ts len).2) := by
          simp [rL, isEmptyT, hs, claims, rN]
        rw [hres]
        refine ⟨B', hst1.trans g1, g2, ?_, ?_, ?_, g6, g7, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [g3]; simp [PN.pos]
        · simp only [LaysPL, LaysP]
          refine ⟨⟨{ r with kind := .text s }, ?_, rfl, hr3⟩, g4⟩
          rw [g5 x hxl hxp hxS]; exact hx1
        · intro y hy hyp hyS
          simp only [posL, posT, List.mem_append, List.mem_singleton, not_or] at hyS
          rw [g5 y hy hyp hyS.2]; exact hfr1 y hyS.1
        · intro y hy
          simp only [posL, posT, List.mem_append, List.mem_singleton] at hy ⊢
          rcases hy with rfl | hy
          · exact .inl (.inl rfl)
          · rcases g8 y hy with h' | h'
            · exact .inl (.inr h')
            · exact .inr h'
        · simp only [posL, posT, List.singleton_append, List.nodup_cons]
          refine ⟨fun hm => ?_, g9⟩
          rcases g8 x hm with h' | h'
          · exact hxS h'
          · omega
        · simp [wPosL, mem_wPos_text hs, g10, posL, posT]
        · simp only [iOfL, iOf, KEqL, KEq, true_and]; exact g11
        · intro q hq hqS
          simp only [idPosL, idPosT, List.mem_append, List.mem_singleton] at hq
          rcases hq with rfl | hq
          · exact absurd (by simp [posL, posT]) hqS
          · obtain ⟨e1, e2⟩ := g12 q hq (fun hm => hqS (by simp [posL, hm]))
            exact ⟨by simp [emptyIL, emptyI, hs, e1], e2⟩
        · refine keptA_text B.1 B'.1 id0 x s0 S' r hr1 hr2 ?_
          refine keptA_pre (fun y hy => hfr1 y (fun e => hxS (e ▸ hy))) g13
  | @elem id0 id n as0 as evs cs0 cs os ts hcc hc ihc ih =>
    intro p S A len k B τ rp hS hp hpk hch hnd hcl hL hnp hpn hpl hal hf
    cases S with
    | nil => simp [iOfL] at hS
    | cons o S' =>
      simp only [iOfL, List.cons.injEq] at hS
      obtain ⟨ho, hS'⟩ := hS
      cases o with
      | text _ _ _ => simp [iOf] at ho
      | elem id0' x n' as0' evs0 csP =>
        simp only [iOf, INode.elem.injEq] at ho
        obtain ⟨h1, h2, h3, h4, hcs⟩ := ho
        subst id0'; subst n'; subst as0'; subst evs0
        simp only [LaysPL, LaysP] at hL
        obtain ⟨⟨r, asS, hr1, hr2, hr3, hr4, hr5, hr6⟩, hL'⟩ := hL
        simp only [posL, posT, List.cons_append, List.nodup_cons, List.nodup_append] at hnp
        obtain ⟨hxn, hndc, hndS', hdisj⟩ := hnp
        have hxl : x < len := hal x (by simp [posL, posT])
        have hxp : x ≠ p := fun e => hpn (by simp [posL, posT, e])
        have hxc : x ∉ posL csP := fun hm => hxn (List.mem_append_left _ hm)
        have hxS : x ∉ posL S' := fun hm => hxn (List.mem_append_right _ hm)
        have hpc : p ∉ posL csP := fun hm => hpn (by simp [posL, posT, hm])
        have hpS : p ∉ posL S' := fun hm => hpn (by simp [posL, posT, hm])
        have hcl' : ∀ y ∈ posL csP, y < len := fun y hy => hal y (by simp [posL, posT, hy])
        have hSl : ∀ y ∈ posL S', y < len := fun y hy => hal y (by simp [posL, posT, hy])
        -- the attributes
        obtain ⟨as', ha1, ha2, ha3⟩ := hAttrProg_ref (E := E) x n as0 as
          (hydL x csP cs len (fun len' => hydL p S' ts len' k)) B len τ r asS hr1 hr2
          (fun j => by rw [hr3 j, getAttr_setAll])
        obtain ⟨st1, hS1⟩ : ∃ st1, B.1.upd x (fun r => { r with kind := .element n as' }) = st1 := ⟨_, rfl⟩
        have hx1 : st1 x = some { r with kind := .element n as' } := by rw [← hS1]; simp [Store.upd, hr1]
        have hfr1 : ∀ y, y ≠ x → st1 y = B.1 y := by intro y hy; rw [← hS1]; simp [Store.upd, hy]
        -- the children
        obtain ⟨B2, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := ihc x csP [] len
          (fun len' => hydL p S' ts len' k) (st1, B.2) τ { r with kind := .element n as' } hcs hx1
          (Or.inl (by simp [Kind.type])) (by simp [hr4])
          (by simpa [hr4] using (map_pos_sublist csP).nodup hndc)
          (by intro c hc'; simp [hr4] at hc'; obtain ⟨t, ht, rfl⟩ := hc'
              exact hcl' _ (mem_posL.mpr ⟨t, ht, pos_mem_posT t⟩))
          (laysPL_frame csP hr6 (fun y hy => hfr1 y (fun e => hxc (e ▸ hy))))
          hndc hxc hxl hcl' (fun j hj => by show st1 j = none; rw [hfr1 j (by omega)]; exact hf j hj)
        -- the rest
        have hp2 : B2.1 p = some rp := by
          rw [c5 p hpl (Ne.symm hxp) hpc]; show st1 p = _; rw [hfr1 p (Ne.symm hxp)]; exact hp
        have hfrS : ∀ y ∈ posL S', B2.1 y = B.1 y := by
          intro y hy
          have hyc : y ∉ posL csP := fun hm => hdisj y hm y hy rfl
          rw [c5 y (hSl y hy) (fun e => hxS (e ▸ hy)) hyc]; exact hfr1 y (fun e => hxS (e ▸ hy))
        obtain ⟨B3, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := ih p S' (A ++ [x])
          (rL csP cs len).2 k B2 τ rp hS' hp2 hpk (by simpa [PN.pos] using hch) hnd
          (fun c hc' => by have := hcl c hc'; omega)
          (laysPL_frame S' hL' hfrS) hndS' hpS (by omega)
          (fun y hy => by have := hSl y hy; omega) c6
        have hres : rL (.elem id0 x n as0 [] csP :: S') (.elem id n as evs cs :: ts) len =
            (.elem id x n (hA n as0 as) evs (rL csP cs len).1 :: (rL S' ts (rL csP cs len).2).1,
              (rL S' ts (rL csP cs len).2).2) := by
          simp [rL, isEmptyT, claims, rN]
        rw [hres]
        have hRc : ∀ y ∈ posL (rL csP cs len).1, y < (rL csP cs len).2 ∧ y ≠ p ∧ y ∉ posL S' := by
          intro y hy
          rcases c8 y hy with h' | h'
          · exact ⟨by have := hcl' y h'; omega, fun e => hpc (e ▸ h'), fun hm => hdisj y h' y hm rfl⟩
          · exact ⟨h'.2, by omega, fun hm => by have := hSl y hm; omega⟩
        refine ⟨B3, ?_, g2.trans c2, ?_, ?_, ?_, g6, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hne : isEmptyT (.elem id n as evs cs) = false := rfl
          simp only [hydL, hne, Bool.false_eq_true, ite_false, claims, beq_self_eq_true, ite_true, hydN]
          rw [ha1, hS1, c1]; exact g1
        · rw [g3]; simp [PN.pos]
        · simp only [LaysPL, LaysP]
          refine ⟨⟨{ r with kind := .element n as', children := (rL csP cs len).1.map PN.pos }, as', ?_, rfl,
            fun j => by rw [ha2 j, getAttr_setAll], rfl, hr5, ?_⟩, g4⟩
          · rw [g5 x (by omega) hxp hxS, c3]; simp
          · exact laysPL_frame _ c4 (fun y hy => by
              obtain ⟨a1, a2, a3⟩ := hRc y hy
              exact g5 y a1 a2 a3)
        · intro y hy hyp hyS
          simp only [posL, posT, List.cons_append, List.mem_cons, List.mem_append, not_or] at hyS
          rw [g5 y (by omega) hyp hyS.2.2, c5 y hy hyS.1 hyS.2.1]; exact hfr1 y hyS.1
        · intro y hy
          simp only [posL, posT, List.cons_append, List.mem_cons, List.mem_append] at hy ⊢
          rcases hy with rfl | hy | hy
          · exact .inl (.inl rfl)
          · rcases c8 y hy with h' | h'
            · exact .inl (.inr (.inl h'))
            · exact .inr ⟨h'.1, by omega⟩
          · rcases g8 y hy with h' | h'
            · exact .inl (.inr (.inr h'))
            · exact .inr ⟨by omega, h'.2⟩
        · simp only [posL, posT, List.cons_append, List.nodup_cons, List.mem_append, not_or]
          refine ⟨⟨fun hm => ?_, fun hm => ?_⟩, List.nodup_append.mpr ⟨c9, g9, ?_⟩⟩
          · rcases c8 x hm with h' | h'
            · exact hxc h'
            · omega
          · rcases g8 x hm with h' | h'
            · exact hxS h'
            · omega
          · intro y hy z hz e; subst e
            obtain ⟨a1, -, a3⟩ := hRc y hy
            rcases g8 y hz with h' | h'
            · exact a3 h'
            · omega
        · simp [wPosL, wPos, c10, g10, posL, posT]
        · simp only [iOfL, iOf, KEqL, KEq, true_and]
          exact ⟨⟨fun j hj => by rw [getAttr_hA, hj]; rfl, c11⟩, g11⟩
        · intro q hq hqS
          simp only [idPosL, idPosT, List.cons_append, List.mem_cons, List.mem_append] at hq
          rcases hq with rfl | hq | hq
          · exact absurd (by simp [posL, posT]) hqS
          · obtain ⟨e1, e2⟩ := c12 q hq (fun hm => hqS (by simp [posL, posT, hm]))
            exact ⟨by simp [emptyIL, emptyI, e1], e2⟩
          · obtain ⟨e1, e2⟩ := g12 q hq (fun hm => hqS (by simp [posL, posT, hm]))
            exact ⟨by simp [emptyIL, e1], by omega⟩
        · intro y hy r0 n0 as0x h1 h2
          simp only [posL, posT, List.cons_append, List.mem_cons, List.mem_append] at hy
          rcases hy with rfl | hy | hy
          · rw [hr1] at h1; cases h1; rw [hr2] at h2; cases h2
            refine ⟨{ r with kind := .element n as', children := (rL csP cs len).1.map PN.pos }, as', ?_, rfl, ha3⟩
            rw [g5 y (by omega) hxp hxS, c3]; simp
          · have hyS : y ∉ posL S' := fun hm => hdisj y hy y hm rfl
            have hyx : y ≠ x := fun e => hxc (e ▸ hy)
            obtain ⟨r', as'', e1, e2, e3⟩ := c13 y hy r0 n0 as0x (by show st1 y = _; rw [hfr1 y hyx]; exact h1) h2
            refine ⟨r', as'', ?_, e2, e3⟩
            obtain ⟨a1, a2, a3⟩ : y < (rL csP cs len).2 ∧ y ≠ p ∧ y ∉ posL S' :=
              ⟨by have := hcl' y hy; omega, fun e => hpc (e ▸ hy), hyS⟩
            rw [g5 y a1 a2 a3]; exact e1
          · exact g13 y hy r0 n0 as0x (by rw [hfrS y hy]; exact h1) h2

/-- **The claim makes no listener call** (api.hydrate.interactive, renderer.event.listener;
    sec-annex-d-ssr-rows1822-store): under a claim, the program `hydL` makes no `addEventListener`
    or `removeEventListener` call before its continuation. -/
theorem hydL_listenerCalls {os ts : List INode} (h : ClaimI os ts) :
    ∀ (p : Nat) (S : List PN) (len : Nat) (k : Nat → XProg String E), iOfL S = os →
      listenerCalls (hydL p S ts len k) = listenerCalls (k (rL S ts len).2) := by
  induction h with
  | nil =>
    intro p S len k hS
    cases S with
    | nil => simp [hydL, rL]
    | cons o S' => simp [iOfL] at hS
  | @empty id os ts hc ih =>
    intro p S len k hS
    simp only [hydL, rL, isEmptyT, beq_self_eq_true, ite_true, listenerCalls]
    exact ih p S (len + 1) k hS
  | @text id0 id s0 s os ts hs hc ih =>
    intro p S len k hS
    cases S with
    | nil => simp [iOfL] at hS
    | cons o S' =>
      simp only [iOfL, List.cons.injEq] at hS
      obtain ⟨ho, hS'⟩ := hS
      cases o with
      | elem _ _ _ _ _ _ => simp [iOf] at ho
      | text id0' x s0' =>
        have hne : isEmptyT (.text id s) = false := by simp [isEmptyT, hs]
        have hres : (rL (.text id0' x s0' :: S') (.text id s :: ts) len).2 = (rL S' ts len).2 := by
          simp [rL, hne, claims, rN]
        rw [hres]
        by_cases he : s0' = s
        · simp only [hydL, hne, Bool.false_eq_true, ite_false, claims, ite_true, hydN, he]
          exact ih p S' len k hS'
        · simp only [hydL, hne, Bool.false_eq_true, ite_false, claims, ite_true, hydN, he, listenerCalls]
          exact ih p S' len k hS'
  | @elem id0 id n as0 as evs cs0 cs os ts hcc hc ihc ih =>
    intro p S len k hS
    cases S with
    | nil => simp [iOfL] at hS
    | cons o S' =>
      simp only [iOfL, List.cons.injEq] at hS
      obtain ⟨ho, hS'⟩ := hS
      cases o with
      | text _ _ _ => simp [iOf] at ho
      | elem id0' x n' as0' evs0 csP =>
        simp only [iOf, INode.elem.injEq] at ho
        obtain ⟨h1, h2, h3, h4, hcs⟩ := ho
        subst id0'; subst n'; subst as0'; subst evs0
        have hne : isEmptyT (.elem id n as evs cs) = false := rfl
        have hres : (rL (.elem id0 x n as0 [] csP :: S') (.elem id n as evs cs :: ts) len).2 =
            (rL S' ts (rL csP cs len).2).2 := by
          simp [rL, hne, claims, rN]
        rw [hres]
        simp only [hydL, hne, Bool.false_eq_true, ite_false, claims, beq_self_eq_true, ite_true, hydN]
        rw [hAttrProg_listenerCalls, ihc x csP len _ hcs]
        exact ih p S' _ k hS'

/-- **The claim calls nothing on the attributes that hydration keeps**
    (attr.runtime.hydration-src, hydrate.attribute.repair; sec-annex-d-ssr-rows1822-store): under
    a claim, every `setAttribute` and `removeAttribute` call of `hydL` before its continuation is
    on a server element, and on a name other than `src`, `srcset` and, for `link`, `href`. -/
theorem hydL_attrCalls {os ts : List INode} (h : ClaimI os ts) :
    ∀ (p : Nat) (S : List PN) (len : Nat) (k : Nat → XProg String E), iOfL S = os →
      ∀ c ∈ attrCalls (hydL p S ts len k),
        (∃ n, (c.1, n) ∈ elemsPL S ∧ keepsK n c.2 = false) ∨ c ∈ attrCalls (k (rL S ts len).2) := by
  induction h with
  | nil =>
    intro p S len k hS c hc
    cases S with
    | nil => right; simpa [hydL, rL] using hc
    | cons o S' => simp [iOfL] at hS
  | @empty id os ts hc ih =>
    intro p S len k hS c hc'
    simp only [hydL, isEmptyT, beq_self_eq_true, ite_true, attrCalls] at hc'
    have hres : (rL S (.text id "" :: ts) len).2 = (rL S ts (len + 1)).2 := by
      simp [rL, isEmptyT]
    rw [hres]
    exact ih p S (len + 1) k hS c hc'
  | @text id0 id s0 s os ts hs hc ih =>
    intro p S len k hS c hc'
    cases S with
    | nil => simp [iOfL] at hS
    | cons o S' =>
      simp only [iOfL, List.cons.injEq] at hS
      obtain ⟨ho, hS'⟩ := hS
      cases o with
      | elem _ _ _ _ _ _ => simp [iOf] at ho
      | text id0' x s0' =>
        have hne : isEmptyT (.text id s) = false := by simp [isEmptyT, hs]
        have hres : (rL (.text id0' x s0' :: S') (.text id s :: ts) len).2 = (rL S' ts len).2 := by
          simp [rL, hne, claims, rN]
        rw [hres]
        have hc2 : c ∈ attrCalls (hydL p S' ts len k) := by
          by_cases he : s0' = s
          · simpa [hydL, hne, claims, hydN, he] using hc'
          · simpa [hydL, hne, claims, hydN, he, attrCalls] using hc'
        rcases ih p S' len k hS' c hc2 with ⟨n, hn1, hn2⟩ | h'
        · left; exact ⟨n, by simp [elemsPL, elemsP, hn1], hn2⟩
        · right; exact h'
  | @elem id0 id n as0 as evs cs0 cs os ts hcc hc ihc ih =>
    intro p S len k hS c hc'
    cases S with
    | nil => simp [iOfL] at hS
    | cons o S' =>
      simp only [iOfL, List.cons.injEq] at hS
      obtain ⟨ho, hS'⟩ := hS
      cases o with
      | text _ _ _ => simp [iOf] at ho
      | elem id0' x n' as0' evs0 csP =>
        simp only [iOf, INode.elem.injEq] at ho
        obtain ⟨h1, h2, h3, h4, hcs⟩ := ho
        subst id0'; subst n'; subst as0'; subst evs0
        have hne : isEmptyT (.elem id n as evs cs) = false := rfl
        have hres : (rL (.elem id0 x n as0 [] csP :: S') (.elem id n as evs cs :: ts) len).2 =
            (rL S' ts (rL csP cs len).2).2 := by
          simp [rL, hne, claims, rN]
        rw [hres]
        simp only [hydL, hne, Bool.false_eq_true, ite_false, claims, beq_self_eq_true, ite_true, hydN] at hc'
        rcases hAttrProg_attrCalls x n as0 as _ c hc' with ⟨e1, e2⟩ | hc2
        · left; exact ⟨n, by simp [elemsPL, elemsP, ← e1], e2⟩
        · rcases ihc x csP len _ hcs c hc2 with ⟨n2, hn1, hn2⟩ | hc3
          · left; exact ⟨n2, by simp [elemsPL, elemsP, hn1], hn2⟩
          · rcases ih p S' _ k hS' c hc3 with ⟨n3, hn1, hn2⟩ | h'
            · left; exact ⟨n3, by simp [elemsPL, elemsP, hn1], hn2⟩
            · right; exact h'

end SvelteSSR.R1822St
