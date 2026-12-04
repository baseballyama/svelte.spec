/-
  Annex D.12 (SvelteElements): what the client model keeps across an update, in the form that
  the update program of `RendererBlocks.lean` needs (sec-annex-d-elements-rblocks).

  * `WT`: the instances of `SvelteRender.WF` whose elements carry the tag that `mount` and
    `update` give them (markup.element.create, svelte-element.tag-same).
  * `MatchL G olds news`: every node of the new template `news` whose identity is in `G` (a node
    of the old instance) has a node of the same identity and kind among the old siblings `olds`,
    and the same holds for its children; every node whose identity is not in `G` has no
    descendant in `G` (sec-custom-renderer-nodes, markup.expression-tag.update, if.update.same-branch,
    key.same, each.keyed.reuse, each.unkeyed.positional).
  * `reach_inv`: along every run of the client model the instances are `WT` and the identities of
    their DOM nodes are distinct (markup.element.create, each.keyed.reuse), when the oracle's
    SameValueZero is symmetric and transitive, as SameValueZero of ECMAScript is.
  * `reach_update_match`: for an update of a reached instance with a greater generation,
    `MatchL (Inst.idsL cur) (iOfInstL cur) (iOfInstL cur')`.
-/
import SvelteElements.RendererBlocksRun

namespace SvelteElements.Ext.Blk

set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## Matching templates -/

mutual
/-- **The new node `t` is matched in the old siblings `olds`** (sec-custom-renderer-nodes;
    sec-annex-d-elements-rblocks): a text node of an identity in `G` has an old text node of that
    identity; an element of an identity in `G` has an old element of that identity and name whose
    children match its children; an element of an identity not in `G` has no descendant with an
    identity in `G`. -/
def MatchT (G : List SvelteRender.NodeId) (olds : List INode) : INode → Prop
  | .text id _ => id ∈ G → ∃ s0, INode.text id s0 ∈ olds
  | .elem id n _ _ cs =>
    (id ∈ G → ∃ as0 evs0 cs0, INode.elem id n as0 evs0 cs0 ∈ olds ∧ MatchL G cs0 cs) ∧
    (id ∉ G → ∀ i ∈ idsIL cs, i ∉ G)
/-- `MatchT` for each node of `news` (sec-annex-d-elements-rblocks). -/
def MatchL (G : List SvelteRender.NodeId) (olds : List INode) : List INode → Prop
  | [] => True
  | t :: ts => MatchT G olds t ∧ MatchL G olds ts
end

theorem matchL_append (G : List SvelteRender.NodeId) (olds : List INode) :
    ∀ (a b : List INode), MatchL G olds (a ++ b) ↔ MatchL G olds a ∧ MatchL G olds b
  | [], b => by simp [MatchL]
  | t :: a, b => by simp [MatchL, matchL_append G olds a b, and_assoc]

theorem matchT_mono {G : List SvelteRender.NodeId} {olds olds' : List INode}
    (hs : ∀ o ∈ olds, o ∈ olds') : ∀ (t : INode), MatchT G olds t → MatchT G olds' t
  | .text id _, h => by
    simp only [MatchT] at h ⊢
    intro hg; obtain ⟨s0, hm⟩ := h hg; exact ⟨s0, hs _ hm⟩
  | .elem id n _ _ cs, h => by
    simp only [MatchT] at h ⊢
    refine ⟨fun hg => ?_, h.2⟩
    obtain ⟨a, e, c, hm, hc⟩ := h.1 hg
    exact ⟨a, e, c, hs _ hm, hc⟩

theorem matchL_mono {G : List SvelteRender.NodeId} {olds olds' : List INode}
    (hs : ∀ o ∈ olds, o ∈ olds') : ∀ (ts : List INode), MatchL G olds ts → MatchL G olds' ts
  | [], _ => trivial
  | t :: ts, h => ⟨matchT_mono hs t h.1, matchL_mono hs ts h.2⟩

/-- Nodes with no identity in `G` are matched (sec-annex-d-elements-rblocks). -/
theorem matchL_fresh {G : List SvelteRender.NodeId} {olds : List INode} :
    ∀ (ts : List INode), (∀ i ∈ idsIL ts, i ∉ G) → MatchL G olds ts
  | [], _ => trivial
  | t :: ts, h => by
    refine ⟨?_, matchL_fresh ts (fun i hi => h i (by simp [idsIL, hi]))⟩
    cases t with
    | text id s =>
      simp only [MatchT]
      intro hg; exact absurd hg (h id (by simp [idsIL, idsI]))
    | elem id n as evs cs =>
      simp only [MatchT]
      refine ⟨fun hg => absurd hg (h id (by simp [idsIL, idsI])), fun _ i hi => h i ?_⟩
      simp [idsIL, idsI, hi]

section inst
variable {W : Type}

theorem mem_iOfInstL_of_mem {o : INode} {x : SvelteRender.Inst W} :
    ∀ {xs : List (SvelteRender.Inst W)}, x ∈ xs → o ∈ iOfInst x → o ∈ iOfInstL xs
  | [], hx, _ => by simp at hx
  | y :: ys, hx, ho => by
    simp only [iOfInstL, List.mem_append]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl ho
    · exact .inr (mem_iOfInstL_of_mem hx ho)

theorem matchL_iOfInstL {G : List SvelteRender.NodeId} {olds : List INode} :
    ∀ (xs : List (SvelteRender.Inst W)), (∀ x ∈ xs, MatchL G olds (iOfInst x)) →
      MatchL G olds (iOfInstL xs)
  | [], _ => trivial
  | x :: xs, h => by
    simp only [iOfInstL]
    exact (matchL_append G olds _ _).mpr ⟨h x (by simp), matchL_iOfInstL xs (fun y hy => h y (by simp [hy]))⟩

mutual
/-- The identities of the template of an instance are a sublist of the identities of its DOM
    nodes (sec-annex-d-render-dom; sec-annex-d-elements-rblocks). -/
theorem idsI_inst_sub : ∀ (x : SvelteRender.Inst W), (idsIL (iOfInst x)).Sublist (SvelteRender.Inst.ids x)
  | .text _ _ => by simp [iOfInst, idsIL, idsI, SvelteRender.Inst.ids]
  | .raw _ _ _ => by simp [iOfInst, idsIL]
  | .elem _ _ _ _ cs => by
    simp only [iOfInst, idsIL, idsI, List.append_nil, SvelteRender.Inst.ids]
    exact (idsI_instL_sub cs).cons_cons _
  | .none => by simp [iOfInst, idsIL]
  | .ifb _ c => by simpa [iOfInst, SvelteRender.Inst.ids] using idsI_instL_sub c
  | .each items _ fb => by
    simp only [iOfInst, idsIL_append, SvelteRender.Inst.ids]
    exact (idsI_instL_sub items).append (idsI_instL_sub fb)
  | .item _ c => by simpa [iOfInst, SvelteRender.Inst.ids] using idsI_instL_sub c
  | .key _ c => by simpa [iOfInst, SvelteRender.Inst.ids] using idsI_instL_sub c
  | .await _ c => by simpa [iOfInst, SvelteRender.Inst.ids] using idsI_instL_sub c
  | .call _ c => by simpa [iOfInst, SvelteRender.Inst.ids] using idsI_instL_sub c
  | .comp c => by simpa [iOfInst, SvelteRender.Inst.ids] using idsI_instL_sub c
  | .dyn _ c => by simpa [iOfInst, SvelteRender.Inst.ids] using idsI_instL_sub c
  | .boundary _ c => by simpa [iOfInst, SvelteRender.Inst.ids] using idsI_instL_sub c
/-- `idsI_inst_sub` for lists (sec-annex-d-elements-rblocks). -/
theorem idsI_instL_sub : ∀ (xs : List (SvelteRender.Inst W)),
    (idsIL (iOfInstL xs)).Sublist (SvelteRender.Inst.idsL xs)
  | [] => by simp [iOfInstL, idsIL, SvelteRender.Inst.idsL]
  | x :: xs => by
    simp only [iOfInstL, idsIL_append, SvelteRender.Inst.idsL]
    exact (idsI_inst_sub x).append (idsI_instL_sub xs)
end

end inst

end SvelteElements.Ext.Blk

namespace SvelteRender.BlkKeep

open SvelteCore SvelteElements.Ext.Blk

set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {V : Type}

/-! ## Instances with their tags -/

mutual
/-- `WF` with the tag of each element (sec-annex-d-render-theorems, markup.element.create,
    svelte-element.tag-same; sec-annex-d-elements-rblocks): an element has the tag of its node,
    and the element of `svelte:element` the tag `normTag` of its current tag. -/
inductive WT (P : Prog) : RNode → Inst V → Prop
  | text {ps : List TPart} {id : NodeId} {s : String} : WT P (.text ps) (.text id s)
  | html {e : Js} {id : NodeId} {v : V} {s : String} : WT P (.html e) (.raw id v s)
  | element {ns : Ns} {tag : String} {as : List RAttr} {cs : List RNode} {id : NodeId}
      {ns' : Ns} {d : EData V} {ci : List (Inst V)} :
      WTs P cs ci → WT P (.element ns tag as cs) (.elem id ns' tag d ci)
  | dynNone {ns : Ns} {te : Js} {as : List RAttr} {cs : List RNode} :
      WT P (.dynamic ns te as cs) (.dyn none [])
  | dynSome {ns : Ns} {te : Js} {as : List RAttr} {cs : List RNode} {t : String} {id : NodeId}
      {ns' : Ns} {d : EData V} {ci : List (Inst V)} :
      WTs P cs ci →
      WT P (.dynamic ns te as cs) (.dyn (some t) [.elem id ns' (normTag (creationNs ns t) t) d ci])
  | ifT {t : Js} {c a : List RNode} {ci : List (Inst V)} :
      WTs P c ci → WT P (.ifb t c a) (.ifb true ci)
  | ifF {t : Js} {c a : List RNode} {ci : List (Inst V)} :
      WTs P a ci → WT P (.ifb t c a) (.ifb false ci)
  | eachFb {coll : Js} {ctx : Option Js} {idx : Option String} {key : Option Js}
      {body fb : List RNode} {items fbI : List (Inst V)} :
      WTItems P body items → WTs P fb fbI →
      WT P (.each coll ctx idx key body fb) (.each items true fbI)
  | each {coll : Js} {ctx : Option Js} {idx : Option String} {key : Option Js}
      {body fb : List RNode} {items fbI : List (Inst V)} :
      WTItems P body items → WT P (.each coll ctx idx key body fb) (.each items false fbI)
  | key {e : Js} {body : List RNode} {k : V} {c : List (Inst V)} :
      WTs P body c → WT P (.key e body) (.key k c)
  | await0 {e : Js} {pend tb cb : List RNode} {tp cp : Option Js} {h : Bool} {c : List (Inst V)} :
      WTs P pend c → WT P (.await e pend tp tb cp cb h) (.await 0 c)
  | await1 {e : Js} {pend tb cb : List RNode} {tp cp : Option Js} {h : Bool} {c : List (Inst V)} :
      WTs P tb c → WT P (.await e pend tp tb cp cb h) (.await 1 c)
  | await2 {e : Js} {pend tb cb : List RNode} {tp cp : Option Js} {h : Bool} {c : List (Inst V)} :
      WTs P cb c → WT P (.await e pend tp tb cp cb h) (.await 2 c)
  | snippet {n : String} {sid : Nat} : WT P (.snippet n sid) .none
  | constTag {pa i : Js} : WT P (.constTag pa i) .none
  | renderNone {f : String} {args : List Js} {o : Bool} : WT P (.render f args o) .none
  | renderCall {f : String} {args : List Js} {o : Bool} {sid : Nat} {c : List (Inst V)} :
      (∀ d, P.snip sid = some d → WTs P d.body c) → WT P (.render f args o) (.call sid c)
  | comp {name : String} {pr : List (String × AVal)} {sn : List (String × Nat)}
      {c : List (Inst V)} :
      (∀ d, P.comp name = some d → WTs P d.body c) → WT P (.comp name pr sn) (.comp c)
  | boundary {f : Option Nat} {cs : List RNode} {c : List (Inst V)} :
      WTs P cs c → WT P (.boundary f cs) (.boundary none c)
  | boundaryFailed {f : Option Nat} {cs : List RNode} {e : V} {c : List (Inst V)} :
      (∀ sid d, f = some sid → P.snip sid = some d → WTs P d.body c) →
      WT P (.boundary f cs) (.boundary (some e) c)

/-- `WT` for each instance, in order (sec-annex-d-elements-rblocks). -/
inductive WTs (P : Prog) : List RNode → List (Inst V) → Prop
  | nil : WTs P [] []
  | cons {n : RNode} {ns : List RNode} {x : Inst V} {xs : List (Inst V)} :
      WT P n x → WTs P ns xs → WTs P (n :: ns) (x :: xs)

/-- `WT` for the items of an each block (sec-annex-d-elements-rblocks). -/
inductive WTItems (P : Prog) : List RNode → List (Inst V) → Prop
  | nil {body : List RNode} : WTItems P body []
  | cons {body : List RNode} {k : V} {c : List (Inst V)} {is : List (Inst V)} :
      WTs P body c → WTItems P body is → WTItems P body (.item k c :: is)
end

/-! ## Paths -/

/-- The path of `id` ends with `p`: the node was created at `p` or below it
    (sec-annex-d-render-dom; sec-annex-d-elements-rblocks). -/
def Under (p : List Nat) (id : NodeId) : Prop := ∃ l, id.2 = l ++ p

/-- The path of `id` ends with `j :: p` for some `j ≥ i` (sec-annex-d-elements-rblocks). -/
def UnderFrom (p : List Nat) (i : Nat) (id : NodeId) : Prop := ∃ l j, i ≤ j ∧ id.2 = l ++ j :: p

theorem app_cons_inj {l1 l2 q : List Nat} {a b : Nat} (h : l1 ++ a :: q = l2 ++ b :: q) : a = b := by
  have hl : l1.length = l2.length := by
    have := congrArg List.length h; simp at this; omega
  have := (List.append_inj h hl).2
  simpa using this

theorem under_from {p : List Nat} {i : Nat} {id : NodeId} (h : Under (i :: p) id) : UnderFrom p i id := by
  obtain ⟨l, hl⟩ := h; exact ⟨l, i, Nat.le_refl _, hl⟩

theorem underFrom_succ {p : List Nat} {i : Nat} {id : NodeId} (h : UnderFrom p (i + 1) id) :
    UnderFrom p i id := by
  obtain ⟨l, j, hj, hl⟩ := h; exact ⟨l, j, by omega, hl⟩

theorem underFrom_under {p : List Nat} {i : Nat} {id : NodeId} (h : UnderFrom p i id) : Under p id := by
  obtain ⟨l, j, _, hl⟩ := h; exact ⟨l ++ [j], by simp [hl]⟩

theorem under_cons {p : List Nat} {a : Nat} {id : NodeId} (h : Under (a :: p) id) : Under p id := by
  obtain ⟨l, hl⟩ := h; exact ⟨l ++ [a], by simp [hl]⟩

theorem under_ne {p : List Nat} {i : Nat} {id : NodeId} (h1 : Under (i :: p) id) (h2 : UnderFrom p (i + 1) id) :
    False := by
  obtain ⟨l1, h1⟩ := h1; obtain ⟨l2, j, hj, h2⟩ := h2
  have := app_cons_inj (h1.symm.trans h2); omega

theorem under_ne' {p : List Nat} {a b : Nat} {id : NodeId} (h1 : Under (a :: p) id) (h2 : Under (b :: p) id)
    (hne : a ≠ b) : False := by
  obtain ⟨l1, h1⟩ := h1; obtain ⟨l2, h2⟩ := h2
  exact hne (app_cons_inj (h1.symm.trans h2))

theorem underFrom_not_self {p : List Nat} {i : Nat} {id : NodeId} (h : UnderFrom p i id) : id.2 ≠ p := by
  obtain ⟨l, j, _, hl⟩ := h
  intro e; rw [e] at hl
  have := congrArg List.length hl; simp at this; omega

/-! ## Lists -/

theorem mapR_get' {α β : Type} (f : α → R V β) :
    ∀ (l : List α) (r : List β), mapR f l = .ok r → ∀ (j : Nat) (b : β), r[j]? = some b →
      ∃ a, l[j]? = some a ∧ f a = .ok b
  | [], r, h, j, b, hj => by cases h; simp at hj
  | x :: l, r, h, j, b, hj => by
    simp only [mapR] at h
    obtain ⟨b0, hb0, h⟩ := E.bind_ok h
    obtain ⟨bs, hbs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    cases j with
    | zero => simp at hj; subst hj; exact ⟨x, rfl, hb0⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj ⊢
      exact mapR_get' f l bs hbs j b hj

theorem indexed_get' {α : Type} : ∀ (l : List α) (i j : Nat) (a : α × Nat), (indexed l i)[j]? = some a →
    a.2 = i + j ∧ l[j]? = some a.1
  | [], _, _, _, h => by simp [indexed] at h
  | x :: l, i, j, a, h => by
    cases j with
    | zero => simp [indexed] at h; subst h; simp
    | succ j =>
      simp only [indexed, List.getElem?_cons_succ] at h
      have := indexed_get' l (i + 1) j a h
      simp only [List.getElem?_cons_succ]
      exact ⟨by omega, this.2⟩

theorem mem_idsL' {xs : List (Inst V)} {id : NodeId} :
    id ∈ Inst.idsL xs ↔ ∃ x ∈ xs, id ∈ Inst.ids x := by
  induction xs with
  | nil => simp [Inst.idsL]
  | cons x xs ih => simp [Inst.idsL, ih]

theorem mem_idsL_get {xs : List (Inst V)} {id : NodeId} :
    id ∈ Inst.idsL xs ↔ ∃ (j : Nat) (x : Inst V), xs[j]? = some x ∧ id ∈ Inst.ids x := by
  rw [mem_idsL']
  constructor
  · rintro ⟨x, hx, hi⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨j, _, by simp [hj], hi⟩
  · rintro ⟨j, x, hj, hi⟩
    exact ⟨x, List.mem_of_getElem? hj, hi⟩

/-- The identities of a list are distinct when those of each element are and those of different
    elements are disjoint (sec-annex-d-elements-rblocks). -/
theorem nodup_idsL_of : ∀ (r : List (Inst V)), (∀ (j : Nat) (y : Inst V), r[j]? = some y → (Inst.ids y).Nodup) →
    (∀ (j1 j2 : Nat) (y1 y2 : Inst V), j1 < j2 → r[j1]? = some y1 → r[j2]? = some y2 → ∀ id ∈ Inst.ids y1, id ∉ Inst.ids y2) →
    (Inst.idsL r).Nodup
  | [], _, _ => by simp [Inst.idsL]
  | y :: r, h1, h2 => by
    simp only [Inst.idsL]
    refine List.nodup_append.mpr ⟨h1 0 y rfl, nodup_idsL_of r (fun j z hz => h1 (j + 1) z (by simpa using hz))
      (fun j1 j2 y1 y2 hj h1' h2' => h2 (j1 + 1) (j2 + 1) y1 y2 (by omega) (by simpa using h1') (by simpa using h2')), ?_⟩
    intro a ha b hb e
    subst e
    obtain ⟨j, z, hz, hb⟩ := mem_idsL_get.mp hb
    exact h2 0 (j + 1) y z (by omega) rfl (by simpa using hz) a ha hb

theorem idsL_disj : ∀ (xs : List (Inst V)), (Inst.idsL xs).Nodup → ∀ (m1 m2 : Nat) (y1 y2 : Inst V), m1 ≠ m2 →
    xs[m1]? = some y1 → xs[m2]? = some y2 → ∀ id ∈ Inst.ids y1, id ∉ Inst.ids y2
  | [], _, m1, _, _, _, _, h1, _ => by simp at h1
  | x :: xs, hn, m1, m2, y1, y2, hne, h1, h2 => by
    simp only [Inst.idsL] at hn
    have hd := List.nodup_append.mp hn
    intro id hi1 hi2
    cases m1 with
    | zero =>
      cases m2 with
      | zero => exact hne rfl
      | succ m2 =>
        simp at h1; subst h1
        simp only [List.getElem?_cons_succ] at h2
        exact hd.2.2 id hi1 id (mem_idsL_get.mpr ⟨m2, y2, h2, hi2⟩) rfl
    | succ m1 =>
      cases m2 with
      | zero =>
        simp at h2; subst h2
        simp only [List.getElem?_cons_succ] at h1
        exact hd.2.2 id hi2 id (mem_idsL_get.mpr ⟨m1, y1, h1, hi1⟩) rfl
      | succ m2 =>
        simp only [List.getElem?_cons_succ] at h1 h2
        exact idsL_disj xs hd.2.1 m1 m2 y1 y2 (by omega) h1 h2 id hi1 hi2

theorem hasDup_false {eq : V → V → Bool} : ∀ (ks : List V), hasDup eq ks = false →
    ∀ (i j : Nat) (a b : V), i < j → ks[i]? = some a → ks[j]? = some b → eq a b = false
  | [], _, i, _, _, _, _, h, _ => by simp at h
  | k :: ks, h, i, j, a, b, hij, ha, hb => by
    simp only [hasDup, Bool.or_eq_false_iff, List.any_eq_false] at h
    cases i with
    | zero =>
      simp at ha; subst ha
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [List.getElem?_cons_succ] at hb
      have := h.1 b (List.mem_of_getElem? hb)
      simpa using this
    | succ i =>
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [List.getElem?_cons_succ] at ha hb
      exact hasDup_false ks h.2 i j a b (by omega) ha hb

theorem lookupKey_pos (eq : V → V → Bool) (k : V) : ∀ (items : List (Inst V)) {k0 : V} {c : List (Inst V)},
    lookupKey eq k items = some (k0, c) → ∃ m : Nat, items[m]? = some (Inst.item k0 c) ∧ eq k0 k = true
  | [], _, _, h => by simp [lookupKey] at h
  | x :: rest, k0, c, h => by
    cases x with
    | item k' c' =>
      simp only [lookupKey] at h
      split at h
      · rename_i he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨0, rfl, he⟩
      · obtain ⟨m, hm, he⟩ := lookupKey_pos eq k rest h
        exact ⟨m + 1, by simpa using hm, he⟩
    | _ =>
      simp only [lookupKey] at h
      obtain ⟨m, hm, he⟩ := lookupKey_pos eq k rest h
      exact ⟨m + 1, by simpa using hm, he⟩

theorem itemAt_pos : ∀ (j : Nat) (items : List (Inst V)) {k0 : V} {c : List (Inst V)},
    itemAt j items = some (k0, c) → items[j]? = some (Inst.item k0 c) := by
  intro j items k0 c h
  simp only [itemAt] at h
  split at h
  · rename_i k' c' hx
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hx
  · cases h

theorem wtItems_get {P : Prog} {body : List RNode} : ∀ {items : List (Inst V)}, WTItems P body items →
    ∀ (m : Nat) (y : Inst V), items[m]? = some y → ∃ k c, y = .item k c ∧ WTs P body c
  | _, .nil, m, y, h => by simp at h
  | _, .cons hc hrest, m, y, h => by
    cases m with
    | zero => simp at h; subst h; exact ⟨_, _, rfl, hc⟩
    | succ m => simp only [List.getElem?_cons_succ] at h; exact wtItems_get hrest m y h

theorem wtItems_of {P : Prog} {body : List RNode} : ∀ (r : List (Inst V)),
    (∀ b ∈ r, ∃ k c, b = .item k c ∧ WTs P body c) → WTItems P body r
  | [], _ => .nil
  | b :: r, h => by
    obtain ⟨k, c, rfl, hc⟩ := h b (by simp)
    exact .cons hc (wtItems_of r (fun b hb => h b (by simp [hb])))

end SvelteRender.BlkKeep
