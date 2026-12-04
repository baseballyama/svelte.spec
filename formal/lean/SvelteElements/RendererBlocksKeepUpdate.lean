/-
  Annex D.12 (SvelteElements): an update of the client model keeps the tags of its elements, keeps
  the identities of its DOM nodes distinct, and matches every node it keeps with the old node of
  the same identity among the same siblings (sec-annex-d-elements-rblocks).
-/
import SvelteElements.RendererBlocksKeepMount

namespace SvelteRender.BlkKeep

open SvelteCore SvelteElements.Ext.Blk

set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {V : Type} (P : Prog) (C : RCtx V)

/-- What an update at path `p` gives (sec-annex-d-elements-rblocks): the new identities are
    distinct, each is an old identity or one of generation `g` with a path below `p`, and the new
    template is matched in the old one. -/
def UOK (g : Nat) (G : List NodeId) (p : List Nat) (old new : List NodeId) (oldI newI : List INode) : Prop :=
  new.Nodup ∧ (∀ id ∈ new, id ∈ old ∨ (id.1 = g ∧ Under p id)) ∧ MatchL G oldI newI

theorem uok_weaken {g : Nat} {G : List NodeId} {p : List Nat} {old old' new : List NodeId}
    {oldI oldI' newI : List INode} (h : UOK g G p old new oldI newI) (h1 : ∀ id ∈ old, id ∈ old')
    (h2 : ∀ o ∈ oldI, o ∈ oldI') : UOK g G p old' new oldI' newI :=
  ⟨h.1, fun i hi => (h.2.1 i hi).imp (h1 i) (fun x => x), matchL_mono h2 _ h.2.2⟩

theorem uok_path {g : Nat} {G : List NodeId} {p p' : List Nat} {old new : List NodeId}
    {oldI newI : List INode} (h : UOK g G p' old new oldI newI) (hp : ∀ id, Under p' id → Under p id) :
    UOK g G p old new oldI newI :=
  ⟨h.1, fun i hi => (h.2.1 i hi).imp (fun x => x) (fun h' => ⟨h'.1, hp i h'.2⟩), h.2.2⟩

theorem uok_fresh {g : Nat} {G : List NodeId} (HG : ∀ id ∈ G, id.1 ≠ g) {p : List Nat}
    {old : List NodeId} {oldI : List INode} {k : List (Inst V)} (hn : (Inst.idsL k).Nodup)
    (hf : ∀ id ∈ Inst.idsL k, id.1 = g ∧ Under p id) : UOK g G p old (Inst.idsL k) oldI (iOfInstL k) :=
  ⟨hn, fun id hid => .inr (hf id hid),
    matchL_fresh _ (fun i hi hG => HG i hG ((hf i ((idsI_instL_sub k).subset hi)).1))⟩

theorem nodup_ids_get {xs : List (Inst V)} (hn : (Inst.idsL xs).Nodup) {m : Nat} {y : Inst V}
    (hm : xs[m]? = some y) : (Inst.ids y).Nodup := by
  induction xs generalizing m with
  | nil => simp at hm
  | cons x xs ih =>
    simp only [Inst.idsL] at hn
    cases m with
    | zero => simp at hm; subst hm; exact (List.nodup_append.mp hn).1
    | succ m => exact ih (List.nodup_append.mp hn).2.1 (by simpa using hm)

theorem ids_sub_get {xs : List (Inst V)} {m : Nat} {y : Inst V} (hm : xs[m]? = some y) :
    ∀ i ∈ Inst.ids y, i ∈ Inst.idsL xs := fun _ hi => mem_idsL_get.mpr ⟨m, y, hm, hi⟩

theorem length_indexed {α : Type} : ∀ (l : List α) (i : Nat), (indexed l i).length = l.length
  | [], _ => rfl
  | _ :: l, i => by simp [indexed, length_indexed l (i + 1)]

section update
variable (g : Nat) (G : List NodeId)
  (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
  (HSV : ∀ a b, C.sameValueZero a b = true → C.sameValueZero b a = true)
  (HTR : ∀ a b c, C.sameValueZero a b = true → C.sameValueZero b c = true → C.sameValueZero a c = true)
  (HG : ∀ id ∈ G, id.1 ≠ g)
  (HM : ∀ p sc ns is, callM p sc ns = .ok is →
    WTs P ns is ∧ (Inst.idsL is).Nodup ∧ ∀ id ∈ Inst.idsL is, id.1 = g ∧ Under p id)
  (HU : ∀ p sc ns is is', WTs P ns is → (Inst.idsL is).Nodup → (∀ id ∈ Inst.idsL is, id ∈ G) →
    callU p sc ns is = .ok is' →
    WTs P ns is' ∧ UOK g G p (Inst.idsL is) (Inst.idsL is') (iOfInstL is) (iOfInstL is'))
include HSV HTR HG HM HU

mutual
/-- **An update keeps tags, distinct identities and siblings** (sec-annex-d-render-semantics,
    markup.expression-tag.update, if.update.same-branch, key.same, each.keyed.reuse,
    each.unkeyed.positional; sec-annex-d-elements-rblocks): `uList` at `p` from position `i`. -/
theorem uList_k : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V)
    (is is' : List (Inst V)), WTs P ns is → (Inst.idsL is).Nodup → (∀ id ∈ Inst.idsL is, id ∈ G) →
    uList P C g callM callU p i sc ns is = .ok is' →
    WTs P ns is' ∧ (Inst.idsL is').Nodup ∧
      (∀ id ∈ Inst.idsL is', id ∈ Inst.idsL is ∨ (id.1 = g ∧ UnderFrom p i id)) ∧
      MatchL G (iOfInstL is) (iOfInstL is')
  | [], _, _, _, _, is', hw, _, _, h => by
    cases hw; simp only [uList] at h; cases E.pure_ok h
    exact ⟨.nil, by simp [Inst.idsL], by simp [Inst.idsL], trivial⟩
  | n :: ns, p, i, sc, _, is', hw, hn, hs, h => by
    cases hw with
    | cons h1 h2 =>
      rename_i x xs
      simp only [uList] at h
      obtain ⟨a, ha, h⟩ := E.bind_ok h
      obtain ⟨b, hb, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [Inst.idsL] at hn hs
      have hnd := List.nodup_append.mp hn
      obtain ⟨wa, na, fa, ma⟩ := uNode_k n (i :: p) sc x a h1 hnd.1 (fun id hid => hs id (by simp [hid])) ha
      obtain ⟨wb, nb, fb, mb⟩ := uList_k ns p (i + 1) sc xs b h2 hnd.2.1
        (fun id hid => hs id (by simp [hid])) hb
      refine ⟨.cons wa wb, ?_, ?_, ?_⟩
      · simp only [Inst.idsL]
        refine List.nodup_append.mpr ⟨na, nb, ?_⟩
        intro y hy z hz e; subst e
        rcases fa y hy with h3 | h3 <;> rcases fb y hz with h4 | h4
        · exact hnd.2.2 y h3 y h4 rfl
        · exact HG y (hs y (by simp [h3])) h4.1
        · exact HG y (hs y (by simp [h4])) h3.1
        · exact under_ne h3.2 h4.2
      · intro id hid
        simp only [Inst.idsL, List.mem_append] at hid ⊢
        rcases hid with hid | hid
        · exact (fa id hid).imp .inl (fun h' => ⟨h'.1, under_from h'.2⟩)
        · exact (fb id hid).imp .inr (fun h' => ⟨h'.1, underFrom_succ h'.2⟩)
      · simp only [iOfInstL]
        refine (matchL_append G _ _ _).mpr ⟨matchL_mono (fun o ho => by simp [ho]) _ ma,
          matchL_mono (fun o ho => by simp [ho]) _ mb⟩

/-- `uList_k` for one node (sec-annex-d-elements-rblocks). -/
theorem uNode_k : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x x' : Inst V),
    WT P n x → (Inst.ids x).Nodup → (∀ id ∈ Inst.ids x, id ∈ G) →
    uNode P C g callM callU p sc n x = .ok x' →
    WT P n x' ∧ UOK g G p (Inst.ids x) (Inst.ids x') (iOfInst x) (iOfInst x')
  | .text _, p, sc, x, x', hw, hn, hs, h => by
    cases hw; simp only [uNode] at h; peel h; cases E.pure_ok h
    refine ⟨.text, by simp [Inst.ids], fun id hid => .inl (by simpa [Inst.ids] using hid), ?_⟩
    simp only [iOfInst, MatchL, MatchT, and_true]
    intro _; exact ⟨_, List.mem_singleton.mpr rfl⟩
  | .html _, p, sc, x, x', hw, hn, hs, h => by
    cases hw; simp only [uNode] at h; peel h; peel h
    split at h
    · cases E.pure_ok h
      exact ⟨.html, by simp [Inst.ids], fun id hid => .inl (by simpa [Inst.ids] using hid), trivial⟩
    · cases E.pure_ok h
      refine ⟨.html, by simp [Inst.ids], fun id hid => ?_, trivial⟩
      simp only [Inst.ids, List.mem_singleton] at hid; subst hid; exact .inr ⟨rfl, self_under g p⟩
  | .element ns tag as cs, p, sc, x, x', hw, hn, hs, h => by
    cases hw with
    | element hc =>
      rename_i id ns' d ci
      simp only [uNode] at h
      peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [Inst.ids, List.nodup_cons] at hn
      obtain ⟨wk, nk, fk, mk⟩ := uList_k cs p 0 s ci k hc hn.2
        (fun i hi => hs i (by simp [Inst.ids, hi])) hk
      have hid : id ∈ G := hs id (by simp [Inst.ids])
      refine ⟨.element wk, ?_, ?_, ?_⟩
      · simp only [Inst.ids, List.nodup_cons]
        refine ⟨fun hm => ?_, nk⟩
        rcases fk id hm with h3 | h3
        · exact hn.1 h3
        · exact HG id hid h3.1
      · intro i hi
        simp only [Inst.ids, List.mem_cons] at hi
        rcases hi with rfl | hi
        · exact .inl (by simp [Inst.ids])
        · exact (fk i hi).imp (fun h' => by simp [Inst.ids, h']) (fun h' => ⟨h'.1, underFrom_under h'.2⟩)
      · simp only [iOfInst, MatchL, MatchT, and_true]
        exact ⟨fun _ => ⟨_, _, _, List.mem_singleton.mpr rfl, mk⟩, fun hn' => absurd hid hn'⟩
  | .dynamic ns te as cs, p, sc, x, x', hw, hn, hs, h => by
    have created : ∀ (t : String) (d : EData V) (s : Scope V) (k : List (Inst V)),
        mList P C g callM (0 :: p) 0 s cs = .ok k →
        WT P (.dynamic ns te as cs) (.dyn (some t) [.elem (g, 0 :: p) (creationNs ns t) (normTag (creationNs ns t) t) d k]) ∧
        UOK g G p (Inst.ids x)
          (Inst.ids (.dyn (some t) [.elem (g, 0 :: p) (creationNs ns t) (normTag (creationNs ns t) t) d k]))
          (iOfInst x)
          (iOfInst (.dyn (some t) [.elem (g, 0 :: p) (creationNs ns t) (normTag (creationNs ns t) t) d k])) := by
      intro t d s k hk
      obtain ⟨wk, nk, fk⟩ := mList_k P C g callM HM cs (0 :: p) 0 s k hk
      have hall : ∀ i ∈ Inst.ids (.dyn (some t) [.elem (g, 0 :: p) (creationNs ns t) (normTag (creationNs ns t) t) d k]),
          i.1 = g ∧ Under p i := by
        intro i hi
        simp only [Inst.ids, Inst.idsL, List.append_nil, List.mem_cons] at hi
        rcases hi with rfl | hi
        · exact ⟨rfl, ⟨[0], rfl⟩⟩
        · exact ⟨(fk i hi).1, under_cons (underFrom_under (fk i hi).2)⟩
      refine ⟨.dynSome wk, ?_, fun i hi => .inr (hall i hi), ?_⟩
      · simp only [Inst.ids, Inst.idsL, List.append_nil, List.nodup_cons]
        exact ⟨fun hm => underFrom_not_self (fk _ hm).2 rfl, nk⟩
      · have hnd : (Inst.idsL [Inst.elem (g, 0 :: p) (creationNs ns t) (normTag (creationNs ns t) t) d k]).Nodup := by
          simp only [Inst.idsL, Inst.ids, List.append_nil, List.nodup_cons]
          exact ⟨fun hm => underFrom_not_self (fk _ hm).2 rfl, nk⟩
        have := uok_fresh (V := V) (g := g) (G := G) HG (p := p) (old := Inst.ids x) (oldI := iOfInst x)
          (k := [.elem (g, 0 :: p) (creationNs ns t) (normTag (creationNs ns t) t) d k]) hnd
          (fun i hi => hall i (by simpa [Inst.ids] using hi))
        simpa [iOfInst] using this.2.2
    cases hw with
    | dynNone =>
      simp only [uNode] at h
      peel h
      split at h
      · split at h
        · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact created _ _ s k hk
        · cases h
      · cases E.pure_ok h
        exact ⟨.dynNone, by simp [Inst.ids, Inst.idsL], by simp [Inst.ids, Inst.idsL], trivial⟩
    | dynSome hc =>
      rename_i t0 id ns' d0 ci
      simp only [uNode] at h
      peel h
      split at h
      · split at h
        · split at h
          · rename_i t ht heq
            subst heq
            peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
            cases E.pure_ok h
            simp only [Inst.ids, Inst.idsL, List.append_nil, List.nodup_cons] at hn
            obtain ⟨wk, nk, fk, mk⟩ := uList_k cs (0 :: p) 0 s ci k hc hn.2
              (fun i hi => hs i (by simp [Inst.ids, Inst.idsL, hi])) hk
            have hid : id ∈ G := hs id (by simp [Inst.ids, Inst.idsL])
            refine ⟨.dynSome wk, ?_, ?_, ?_⟩
            · simp only [Inst.ids, Inst.idsL, List.append_nil, List.nodup_cons]
              refine ⟨fun hm => ?_, nk⟩
              rcases fk id hm with h3 | h3
              · exact hn.1 h3
              · exact HG id hid h3.1
            · intro i hi
              simp only [Inst.ids, Inst.idsL, List.append_nil, List.mem_cons] at hi
              rcases hi with rfl | hi
              · exact .inl (by simp [Inst.ids, Inst.idsL])
              · exact (fk i hi).imp (fun h' => by simp [Inst.ids, Inst.idsL, h'])
                  (fun h' => ⟨h'.1, under_cons (underFrom_under h'.2)⟩)
            · simp only [iOfInst, iOfInstL, List.append_nil, MatchL, MatchT, and_true]
              exact ⟨fun _ => ⟨_, _, _, List.mem_singleton.mpr rfl, mk⟩, fun hn' => absurd hid hn'⟩
          · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact created _ _ s k hk
        · cases h
      · cases E.pure_ok h
        exact ⟨.dynNone, by simp [Inst.ids, Inst.idsL], by simp [Inst.ids, Inst.idsL], trivial⟩
  | .ifb t c a, p, sc, x, x', hw, hn, hs, h => by
    cases hw with
    | ifT hc =>
      simp only [uNode] at h
      peel h
      split at h
      · obtain ⟨s, -, h⟩ := E.bind_ok h
        simp only [ite_true] at h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨wk, nk, fk, mk⟩ := uList_k c p 0 s _ k hc (by simpa [Inst.ids] using hn)
          (fun i hi => hs i (by simpa [Inst.ids] using hi)) hk
        exact ⟨.ifT wk, by simpa [Inst.ids] using nk,
          fun i hi => (fk i (by simpa [Inst.ids] using hi)).imp (by simp [Inst.ids])
            (fun h' => ⟨h'.1, underFrom_under h'.2⟩), by simpa [iOfInst] using mk⟩
      · obtain ⟨s, -, h⟩ := E.bind_ok h
        simp only [ite_true] at h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨wk, nk, fk⟩ := mList_k P C g callM HM a p 0 s k hk
        exact ⟨.ifF wk, by simpa [Inst.ids, iOfInst] using (
          uok_fresh (V := V) HG (p := p) (old := Inst.idsL _) (oldI := iOfInstL _) nk
            (fun i hi => ⟨(fk i hi).1, underFrom_under (fk i hi).2⟩))⟩
    | ifF hc =>
      simp only [uNode] at h
      peel h
      split at h
      · obtain ⟨s, -, h⟩ := E.bind_ok h
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨wk, nk, fk⟩ := mList_k P C g callM HM c p 0 s k hk
        exact ⟨.ifT wk, by simpa [Inst.ids, iOfInst] using (
          uok_fresh (V := V) HG (p := p) (old := Inst.idsL _) (oldI := iOfInstL _) nk
            (fun i hi => ⟨(fk i hi).1, underFrom_under (fk i hi).2⟩))⟩
      · obtain ⟨s, -, h⟩ := E.bind_ok h
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨wk, nk, fk, mk⟩ := uList_k a p 0 s _ k hc (by simpa [Inst.ids] using hn)
          (fun i hi => hs i (by simpa [Inst.ids] using hi)) hk
        exact ⟨.ifF wk, by simpa [Inst.ids] using nk,
          fun i hi => (fk i (by simpa [Inst.ids] using hi)).imp (by simp [Inst.ids])
            (fun h' => ⟨h'.1, underFrom_under h'.2⟩), by simpa [iOfInst] using mk⟩
  | .each coll ctx idx key body fb, p, sc, x, x', hw, hn, hs, h => by
    have items_k : ∀ (items fbI : List (Inst V)) (fbOn : Bool), x = .each items fbOn fbI →
        WTItems P body items →
        ∀ (keys : List V) (scs : List (Scope V)) (r : List (Inst V)),
        (key.isSome = true → keys.length = scs.length) →
        hasDup C.sameValueZero keys = false →
        mapR (fun (x : Scope V × Nat) => do
          let s ← fragScope C x.1 body
          let k := (keys[x.2]?).getD (C.index x.2)
          match reuse C key.isSome items k x.2 with
          | some (k0, c) => do
            let c' ← uList P C g callM callU (x.2 :: 1 :: p) 0 s body c
            pure (Inst.item k0 c')
          | none => do
            let c' ← mList P C g callM (x.2 :: 1 :: p) 0 s body
            pure (Inst.item k c')) (indexed scs 0) = .ok r →
        WT P (.each coll ctx idx key body fb) (.each r false []) ∧
          UOK g G p (Inst.ids x) (Inst.ids (.each r false [])) (iOfInst x) (iOfInst (.each r false [])) := by
      intro items fbI fbOn hx hwi keys scs r hlen hdup hr
      subst hx
      simp only [Inst.ids] at hn hs
      have hni : (Inst.idsL items).Nodup := (List.nodup_append.mp hn).1
      have hrl : r.length = scs.length := by rw [mapR_length _ _ r hr, length_indexed]
      -- the facts of each new item
      have per : ∀ (j : Nat) (b : Inst V), r[j]? = some b → ∃ k c', b = .item k c' ∧ WTs P body c' ∧
          (Inst.idsL c').Nodup ∧ MatchL G (iOfInstL items) (iOfInstL c') ∧
          ∀ id ∈ Inst.idsL c', (id.1 = g ∧ Under (j :: 1 :: p) id) ∨
            ∃ m k0 c, items[m]? = some (.item k0 c) ∧
              (key.isSome = true → C.sameValueZero k0 ((keys[j]?).getD (C.index j)) = true) ∧
              (key.isSome = false → m = j) ∧ id ∈ Inst.idsL c := by
        intro j b hjb
        obtain ⟨a, ha, hfa⟩ := mapR_get' _ _ r hr j b hjb
        have hidx := (indexed_get' _ 0 j a ha).1
        simp only [Nat.zero_add] at hidx
        obtain ⟨s, -, hfa⟩ := E.bind_ok hfa
        simp only at hfa
        rw [hidx] at hfa
        split at hfa
        · rename_i k0 c hre
          obtain ⟨c', hc', hfa⟩ := E.bind_ok hfa
          cases E.pure_ok hfa
          obtain ⟨m, hm, hsrc1, hsrc2⟩ : ∃ m, items[m]? = some (.item k0 c) ∧
              (key.isSome = true → C.sameValueZero k0 ((keys[j]?).getD (C.index j)) = true) ∧
              (key.isSome = false → m = j) := by
            unfold reuse at hre
            cases hk : key.isSome
            · simp only [hk, Bool.false_eq_true, ite_false] at hre
              exact ⟨j, itemAt_pos j items hre, by simp, fun _ => rfl⟩
            · simp only [hk, ite_true] at hre
              obtain ⟨m, hm, he⟩ := lookupKey_pos _ _ items hre
              exact ⟨m, hm, fun _ => he, by simp⟩
          obtain ⟨k1, c1, he, hwc⟩ := wtItems_get hwi m _ hm
          cases he
          have hnc : (Inst.idsL c).Nodup := by simpa [Inst.ids] using nodup_ids_get hni hm
          have hsc : ∀ i ∈ Inst.idsL c, i ∈ G := fun i hi =>
            hs i (List.mem_append_left _ (ids_sub_get hm i (by simpa [Inst.ids] using hi)))
          obtain ⟨wk, nk, fk, mk⟩ := uList_k body (j :: 1 :: p) 0 s c c' hwc hnc hsc hc'
          refine ⟨_, c', rfl, wk, nk, matchL_mono (fun o ho => ?_) _ mk, fun i hi => ?_⟩
          · exact mem_iOfInstL_of_mem (List.mem_of_getElem? hm) (by simpa [iOfInst] using ho)
          · rcases fk i hi with h3 | h3
            · exact .inr ⟨m, k0, c, hm, hsrc1, hsrc2, h3⟩
            · exact .inl ⟨h3.1, underFrom_under h3.2⟩
        · obtain ⟨c', hc', hfa⟩ := E.bind_ok hfa
          cases E.pure_ok hfa
          obtain ⟨wk, nk, fk⟩ := mList_k P C g callM HM body (j :: 1 :: p) 0 s c' hc'
          refine ⟨_, c', rfl, wk, nk, matchL_fresh _ (fun i hi hG => HG i hG
            (fk i ((idsI_instL_sub c').subset hi)).1), fun i hi => .inl ⟨(fk i hi).1, underFrom_under (fk i hi).2⟩⟩
      have hkey : ∀ (j : Nat), j < r.length → key.isSome = true → keys[j]? = some ((keys[j]?).getD (C.index j)) := by
        intro j hj hk
        have : j < keys.length := by rw [hlen hk, ← hrl]; exact hj
        simp [List.getElem?_eq_getElem this]
      refine ⟨.each (wtItems_of r (fun b hbm => ?_)), ?_, ?_, ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbm
        obtain ⟨k, c, he, hw, -⟩ := per j r[j] (List.getElem?_eq_getElem hj)
        exact ⟨k, c, he, hw⟩
      · simp only [Inst.ids, Inst.idsL, List.append_nil]
        refine nodup_idsL_of r (fun j y hy => ?_) (fun j1 j2 y1 y2 hj h1 h2 => ?_)
        · obtain ⟨k, c, rfl, -, hn', -, -⟩ := per j y hy
          simpa [Inst.ids] using hn'
        · obtain ⟨k1, c1, rfl, -, -, -, f1⟩ := per j1 y1 h1
          obtain ⟨k2, c2, rfl, -, -, -, f2⟩ := per j2 y2 h2
          intro id hi1 hi2
          simp only [Inst.ids] at hi1 hi2
          have hgen : ∀ m k0 c, items[m]? = some (Inst.item k0 c) → id ∈ Inst.idsL c → id.1 ≠ g :=
            fun m k0 c hm hi => HG id (hs id (List.mem_append_left _
              (ids_sub_get hm id (by simpa [Inst.ids] using hi))))
          rcases f1 id hi1 with h3 | ⟨m1, k01, c01, hm1, s11, s12, hi3⟩ <;>
            rcases f2 id hi2 with h4 | ⟨m2, k02, c02, hm2, s21, s22, hi4⟩
          · exact under_ne' h3.2 h4.2 (by omega)
          · exact hgen m2 k02 c02 hm2 hi4 h3.1
          · exact hgen m1 k01 c01 hm1 hi3 h4.1
          · by_cases hmm : m1 = m2
            · subst hmm
              rw [hm1] at hm2
              simp only [Option.some.injEq, Inst.item.injEq] at hm2
              obtain ⟨rfl, rfl⟩ := hm2
              cases hk : key.isSome
              · have := s12 hk; have := s22 hk; omega
              · have e1 := HSV _ _ (s11 hk)
                have e2 := HTR _ _ _ e1 (s21 hk)
                have hj2 : j2 < r.length := (List.getElem?_eq_some_iff.mp h2).1
                have := hasDup_false keys hdup j1 j2 _ _ hj (hkey j1 (by omega) hk) (hkey j2 hj2 hk)
                rw [e2] at this; cases this
            · exact idsL_disj items hni m1 m2 _ _ hmm hm1 hm2 id (by simpa [Inst.ids] using hi3)
                (by simpa [Inst.ids] using hi4)
      · intro id hid
        simp only [Inst.ids, Inst.idsL, List.append_nil] at hid
        obtain ⟨j, y, hy, hi⟩ := mem_idsL_get.mp hid
        obtain ⟨k, c, rfl, -, -, -, f⟩ := per j y hy
        simp only [Inst.ids] at hi
        rcases f id hi with h3 | ⟨m, k0, c0, hm, -, -, hi3⟩
        · exact .inr ⟨h3.1, under_cons (under_cons h3.2)⟩
        · exact .inl (by
            simp only [Inst.ids]
            exact List.mem_append_left _ (ids_sub_get hm id (by simpa [Inst.ids] using hi3)))
      · simp only [iOfInst, iOfInstL, List.append_nil]
        refine matchL_iOfInstL r (fun b hb => ?_)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        obtain ⟨k, c, he, -, -, mk, -⟩ := per j r[j] (List.getElem?_eq_getElem hj)
        rw [he]
        simpa [iOfInst] using matchL_mono (fun o ho => List.mem_append_left _ ho) _ mk
    have hlenK : ∀ (scs : List (Scope V)) (keys : List V), eachKeys C key scs = .ok keys →
        key.isSome = true → keys.length = scs.length := by
      intro scs keys hk hs'
      cases key with
      | none => simp at hs'
      | some ke => simp only [eachKeys] at hk; exact mapR_length _ _ _ hk
    cases hw with
    | eachFb hwi hwf =>
      simp only [uNode] at h
      peel h; peel h
      obtain ⟨scs, -, h⟩ := E.bind_ok h
      obtain ⟨keys, hkeys, h⟩ := E.bind_ok h
      split at h
      · cases h
      · rename_i hdup
        split at h
        · obtain ⟨s, -, h⟩ := E.bind_ok h
          simp only [ite_true] at h
          obtain ⟨k, hk, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp only [Inst.ids] at hn hs
          obtain ⟨wk, nk, fk, mk⟩ := uList_k fb (0 :: p) 0 s _ k hwf (List.nodup_append.mp hn).2.1
            (fun i hi => hs i (List.mem_append_right _ hi)) hk
          refine ⟨.eachFb .nil wk, by simpa [Inst.ids, Inst.idsL] using nk, ?_, ?_⟩
          · intro i hi
            simp only [Inst.ids, Inst.idsL, List.nil_append] at hi
            rcases fk i hi with h3 | h3
            · exact .inl (by simp [Inst.ids, h3])
            · exact .inr ⟨h3.1, under_cons (underFrom_under h3.2)⟩
          · simp only [iOfInst, iOfInstL, List.nil_append]
            exact matchL_mono (fun o ho => List.mem_append_right _ ho) _ mk
        · obtain ⟨items', hitems, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact items_k _ _ _ rfl hwi _ _ items' (hlenK _ _ hkeys) (by simpa using hdup) hitems
    | each hwi =>
      simp only [uNode] at h
      peel h; peel h
      obtain ⟨scs, -, h⟩ := E.bind_ok h
      obtain ⟨keys, hkeys, h⟩ := E.bind_ok h
      split at h
      · cases h
      · rename_i hdup
        split at h
        · obtain ⟨s, -, h⟩ := E.bind_ok h
          simp only [Bool.false_eq_true, ite_false] at h
          obtain ⟨k, hk, h⟩ := E.bind_ok h
          cases E.pure_ok h
          obtain ⟨wk, nk, fk⟩ := mList_k P C g callM HM fb (0 :: p) 0 s k hk
          refine ⟨.eachFb .nil wk, ?_⟩
          refine uok_weaken (old := []) (oldI := []) ?_ (by simp) (by simp)
          simpa [Inst.ids, Inst.idsL, iOfInst, iOfInstL] using uok_fresh (V := V) HG (p := p) (old := [])
            (oldI := []) nk (fun i hi => ⟨(fk i hi).1, under_cons (underFrom_under (fk i hi).2)⟩)
        · obtain ⟨items', hitems, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact items_k _ _ _ rfl hwi _ _ items' (hlenK _ _ hkeys) (by simpa using hdup) hitems
  | .key e body, p, sc, x, x', hw, hn, hs, h => by
    cases hw with
    | key hc =>
      simp only [uNode] at h
      peel h; obtain ⟨s, -, h⟩ := E.bind_ok h
      split at h
      · obtain ⟨c, hc', h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨wk, nk, fk, mk⟩ := uList_k body p 0 s _ c hc (by simpa [Inst.ids] using hn)
          (fun i hi => hs i (by simpa [Inst.ids] using hi)) hc'
        exact ⟨.key wk, by simpa [Inst.ids] using nk,
          fun i hi => (fk i (by simpa [Inst.ids] using hi)).imp (by simp [Inst.ids])
            (fun h' => ⟨h'.1, underFrom_under h'.2⟩), by simpa [iOfInst] using mk⟩
      · obtain ⟨c, hc', h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨wk, nk, fk⟩ := mList_k P C g callM HM body p 0 s c hc'
        exact ⟨.key wk, by simpa [Inst.ids, iOfInst] using (
          uok_fresh (V := V) HG (p := p) (old := Inst.idsL _) (oldI := iOfInstL _) nk
            (fun i hi => ⟨(fk i hi).1, underFrom_under (fk i hi).2⟩))⟩
  | .await e pend tp tb cp cb hasCatch, p, sc, x, x', hw, hn, hs, h => by
    have kept : ∀ (b : Nat) (body : List RNode) (c c' : List (Inst V)), x = .await b c →
        (WTs P body c' ∧ (Inst.idsL c').Nodup ∧
          (∀ id ∈ Inst.idsL c', id ∈ Inst.idsL c ∨ (id.1 = g ∧ UnderFrom p 0 id)) ∧
          MatchL G (iOfInstL c) (iOfInstL c')) →
        WTs P body c' ∧ UOK g G p (Inst.ids x) (Inst.ids (.await b c')) (iOfInst x) (iOfInst (.await b c')) := by
      intro b body c c' hx hk
      subst hx
      obtain ⟨wk, nk, fk, mk⟩ := hk
      exact ⟨wk, by simpa [Inst.ids] using nk,
        fun i hi => (fk i (by simpa [Inst.ids] using hi)).imp (by simp [Inst.ids])
          (fun h' => ⟨h'.1, underFrom_under h'.2⟩), by simpa [iOfInst] using mk⟩
    have fresh : ∀ (b : Nat) (body : List RNode) (c' : List (Inst V)) (s : Scope V),
        mList P C g callM p 0 s body = .ok c' →
        WTs P body c' ∧ UOK g G p (Inst.ids x) (Inst.ids (.await b c')) (iOfInst x) (iOfInst (.await b c')) := by
      intro b body c' s hc'
      obtain ⟨wk, nk, fk⟩ := mList_k P C g callM HM body p 0 s c' hc'
      exact ⟨wk, by simpa [Inst.ids, iOfInst] using (
        uok_fresh (V := V) HG (p := p) (old := Inst.ids x) (oldI := iOfInst x) nk
          (fun i hi => ⟨(fk i hi).1, underFrom_under (fk i hi).2⟩))⟩
    have gen : ∀ (b : Nat) (c : List (Inst V)), x = .await b c → (b = 0 → WTs P pend c) →
        (b = 1 → WTs P tb c) → (b = 2 → WTs P cb c) →
        uNode P C g callM callU p sc (.await e pend tp tb cp cb hasCatch) (.await b c) = .ok x' →
        WT P (.await e pend tp tb cp cb hasCatch) x' ∧ UOK g G p (Inst.ids x) (Inst.ids x') (iOfInst x) (iOfInst x') := by
      intro b c hx h0 h1 h2 h
      simp only [uNode] at h
      peel h
      obtain ⟨st, -, h⟩ := E.bind_ok h
      cases st with
      | pending =>
        simp only at h
        obtain ⟨s, -, h⟩ := E.bind_ok h
        split at h
        · rename_i hb
          obtain ⟨c', hc', h⟩ := E.bind_ok h
          cases E.pure_ok h
          obtain ⟨w, u⟩ := kept b pend c c' hx (uList_k pend p 0 s c c' (h0 hb)
            (by subst hx; simpa [Inst.ids] using hn) (fun i hi => hs i (by subst hx; simpa [Inst.ids] using hi)) hc')
          exact ⟨.await0 w, u⟩
        · obtain ⟨c', hc', h⟩ := E.bind_ok h
          cases E.pure_ok h
          obtain ⟨w, u⟩ := fresh 0 pend c' s hc'
          exact ⟨.await0 w, u⟩
      | value w =>
        simp only at h
        cases tp <;>
        · peel h
          obtain ⟨s, -, h⟩ := E.bind_ok h
          split at h
          · rename_i hb
            obtain ⟨c', hc', h⟩ := E.bind_ok h
            cases E.pure_ok h
            obtain ⟨w, u⟩ := kept b tb c c' hx (uList_k tb p 0 s c c' (h1 hb)
            (by subst hx; simpa [Inst.ids] using hn) (fun i hi => hs i (by subst hx; simpa [Inst.ids] using hi)) hc')
            subst hb
            exact ⟨.await1 w, u⟩
          · obtain ⟨c', hc', h⟩ := E.bind_ok h
            cases E.pure_ok h
            obtain ⟨w, u⟩ := fresh 1 tb c' s hc'
            exact ⟨.await1 w, u⟩
      | rejected w =>
        simp only at h
        split at h
        · cases cp <;>
          · peel h
            obtain ⟨s, -, h⟩ := E.bind_ok h
            split at h
            · rename_i hb
              obtain ⟨c', hc', h⟩ := E.bind_ok h
              cases E.pure_ok h
              obtain ⟨w, u⟩ := kept b cb c c' hx (uList_k cb p 0 s c c' (h2 hb)
            (by subst hx; simpa [Inst.ids] using hn) (fun i hi => hs i (by subst hx; simpa [Inst.ids] using hi)) hc')
              subst hb
              exact ⟨.await2 w, u⟩
            · obtain ⟨c', hc', h⟩ := E.bind_ok h
              cases E.pure_ok h
              obtain ⟨w, u⟩ := fresh 2 cb c' s hc'
              exact ⟨.await2 w, u⟩
        · cases h
    cases hw with
    | await0 hc => exact gen 0 _ rfl (fun _ => hc) (by intro h; cases h) (by intro h; cases h) h
    | await1 hc => exact gen 1 _ rfl (by intro h; cases h) (fun _ => hc) (by intro h; cases h) h
    | await2 hc => exact gen 2 _ rfl (by intro h; cases h) (by intro h; cases h) (fun _ => hc) h
  | .snippet _ _, p, sc, x, x', hw, hn, hs, h => by
    cases hw; simp only [uNode] at h; cases E.pure_ok h
    exact ⟨.snippet, by simp [Inst.ids], by simp [Inst.ids], trivial⟩
  | .constTag _ _, p, sc, x, x', hw, hn, hs, h => by
    cases hw; simp only [uNode] at h; cases E.pure_ok h
    exact ⟨.constTag, by simp [Inst.ids], by simp [Inst.ids], trivial⟩
  | .render f args opt, p, sc, x, x', hw, hn, hs, h => by
    have fresh : ∀ (sid : Nat) (d : SnipDef) (c : List (Inst V)) (s : Scope V), P.snip sid = some d →
        callM p s d.body = .ok c →
        WT P (.render f args opt) (.call sid c) ∧
          UOK g G p (Inst.ids x) (Inst.ids (.call sid c)) (iOfInst x) (iOfInst (.call sid c)) := by
      intro sid d c s hd hc
      obtain ⟨wk, nk, fk⟩ := HM _ _ _ c hc
      refine ⟨.renderCall (fun d' hd' => ?_), by simpa [Inst.ids, iOfInst] using (
        uok_fresh (V := V) HG (p := p) (old := Inst.ids x) (oldI := iOfInst x) nk fk)⟩
      rw [hd] at hd'; cases hd'; exact wk
    simp only [uNode] at h
    split at h
    · peel h
      split at h
      · rename_i d hd
        obtain ⟨s, -, h⟩ := E.bind_ok h
        cases hw with
        | renderNone =>
          simp only at h
          obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact fresh _ d c s hd hc
        | renderCall hc0 =>
          simp only at h
          split at h
          · rename_i hsid
            subst hsid
            obtain ⟨c, hc, h⟩ := E.bind_ok h
            cases E.pure_ok h
            obtain ⟨wk, u⟩ := HU _ _ _ _ c (hc0 d hd) (by simpa [Inst.ids] using hn)
              (fun i hi => hs i (by simpa [Inst.ids] using hi)) hc
            refine ⟨.renderCall (fun d' hd' => ?_), by simpa [Inst.ids, iOfInst] using u⟩
            rw [hd] at hd'; cases hd'; exact wk
          · obtain ⟨c, hc, h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact fresh _ d c s hd hc
      · cases h
    · split at h
      · cases E.pure_ok h; exact ⟨.renderNone, by simp [Inst.ids], by simp [Inst.ids], trivial⟩
      · cases h
    · split at h
      · cases E.pure_ok h; exact ⟨.renderNone, by simp [Inst.ids], by simp [Inst.ids], trivial⟩
      · cases h
  | .comp name props snips, p, sc, x, x', hw, hn, hs, h => by
    cases hw with
    | comp hc0 =>
      simp only [uNode] at h
      peel h
      split at h
      · rename_i d hd
        obtain ⟨s, -, h⟩ := E.bind_ok h
        obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨wk, u⟩ := HU _ _ _ _ c (hc0 d hd) (by simpa [Inst.ids] using hn)
          (fun i hi => hs i (by simpa [Inst.ids] using hi)) hc
        refine ⟨.comp (fun d' hd' => ?_), by simpa [Inst.ids, iOfInst] using u⟩
        rw [hd] at hd'; cases hd'; exact wk
      · cases h
  | .boundary failed cs, p, sc, x, x', hw, hn, hs, h => by
    have fresh : ∀ (e : V) (sid : Nat) (d : SnipDef) (c : List (Inst V)) (s : Scope V), failed = some sid →
        P.snip sid = some d → callM (1 :: p) s d.body = .ok c →
        WT P (.boundary failed cs) (.boundary (some e) c) ∧
          UOK g G p (Inst.ids x) (Inst.ids (.boundary (some e) c)) (iOfInst x) (iOfInst (.boundary (some e) c)) := by
      intro e sid d c s hf hd hc
      obtain ⟨wk, nk, fk⟩ := HM _ _ _ c hc
      refine ⟨.boundaryFailed (fun sid' d' hs' hd' => ?_), by simpa [Inst.ids, iOfInst] using (
        uok_fresh (V := V) HG (p := p) (old := Inst.ids x) (oldI := iOfInst x) nk
          (fun i hi => ⟨(fk i hi).1, under_cons (fk i hi).2⟩))⟩
      rw [hf] at hs'; cases hs'; rw [hd] at hd'; cases hd'; exact wk
    cases hw with
    | boundary hc0 =>
      simp only [uNode] at h
      split at h
      · rename_i c hin
        cases E.pure_ok h
        obtain ⟨s, -, hin⟩ := E.bind_ok hin
        obtain ⟨wk, nk, fk, mk⟩ := uList_k cs p 0 s _ c hc0 (by simpa [Inst.ids] using hn)
          (fun i hi => hs i (by simpa [Inst.ids] using hi)) hin
        exact ⟨.boundary wk, by simpa [Inst.ids] using nk,
          fun i hi => (fk i (by simpa [Inst.ids] using hi)).imp (by simp [Inst.ids])
            (fun h' => ⟨h'.1, underFrom_under h'.2⟩), by simpa [iOfInst] using mk⟩
      · split at h
        · rename_i sid
          split at h
          · rename_i d hd
            obtain ⟨s, -, h⟩ := E.bind_ok h
            obtain ⟨c, hc, h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact fresh _ sid d c s rfl hd hc
          · cases h
        · cases h
      · cases h
    | boundaryFailed hc0 =>
      simp only [uNode] at h
      split at h
      · rename_i sid
        split at h
        · rename_i d hd
          obtain ⟨s, -, h⟩ := E.bind_ok h
          split at h
          · rename_i c hc
            cases E.pure_ok h
            obtain ⟨wk, u⟩ := HU _ _ _ _ c (hc0 sid d rfl hd) (by simpa [Inst.ids] using hn)
              (fun i hi => hs i (by simpa [Inst.ids] using hi)) hc
            refine ⟨.boundaryFailed (fun sid' d' hs' hd' => ?_), by
              simpa [Inst.ids, iOfInst] using uok_path u (fun _ h' => under_cons h')⟩
            cases hs'; rw [hd] at hd'; cases hd'; exact wk
          · obtain ⟨s', -, h⟩ := E.bind_ok h
            obtain ⟨c, hc, h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact fresh _ sid d c s' rfl hd hc
          · cases h
        · cases h
      · cases h
end

end update

/-- **`update` keeps tags, distinct identities and siblings** (sec-annex-d-render-semantics;
    sec-annex-d-elements-rblocks): `uList_k` for `update` of generation `g`, with `mount` and
    `update` for the bodies of components and snippets. -/
theorem update_k (g : Nat) (G : List NodeId)
    (HSV : ∀ a b, C.sameValueZero a b = true → C.sameValueZero b a = true)
    (HTR : ∀ a b c, C.sameValueZero a b = true → C.sameValueZero b c = true → C.sameValueZero a c = true)
    (HG : ∀ id ∈ G, id.1 ≠ g) : ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode)
    (is is' : List (Inst V)), WTs P ns is → (Inst.idsL is).Nodup → (∀ id ∈ Inst.idsL is, id ∈ G) →
    update P C g n p sc ns is = .ok is' →
    WTs P ns is' ∧ UOK g G p (Inst.idsL is) (Inst.idsL is') (iOfInstL is) (iOfInstL is')
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | n + 1, p, sc, ns, is, is', hw, hn, hs, h => by
    simp only [update] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    obtain ⟨w, nk, fk, mk⟩ := uList_k P C g G (mount P C g n) (update P C g n) HSV HTR HG
      (mount_k P C g n) (update_k g G HSV HTR HG n) ns p 0 s is is' hw hn hs h
    exact ⟨w, nk, fun i hi => (fk i hi).imp id (fun h' => ⟨h'.1, underFrom_under h'.2⟩), mk⟩

/-- **Along a run, instances keep their tags and their DOM nodes distinct identities**
    (markup.element.create, each.keyed.reuse, each.key.duplicate; sec-annex-d-elements-rblocks):
    when the oracle's SameValueZero is symmetric and transitive (as SameValueZero of ECMAScript
    is), every instance that a run of the client model reaches is `WT`, and the identities of its
    DOM nodes are distinct. -/
theorem reach_inv
    (HSV : ∀ a b, C.sameValueZero a b = true → C.sameValueZero b a = true)
    (HTR : ∀ a b c, C.sameValueZero a b = true → C.sameValueZero b c = true → C.sameValueZero a c = true)
    {n : Nat} {p : List Nat} {ns : List RNode} {g : Nat} {is : List (Inst V)}
    (h : Reach P C n p ns g is) : WTs P ns is ∧ (Inst.idsL is).Nodup := by
  induction h with
  | mount hm =>
    obtain ⟨w, nd, -⟩ := mount_k P C _ _ _ _ _ _ hm
    exact ⟨w, nd⟩
  | update hr hlt hu ih =>
    obtain ⟨w, u⟩ := update_k P C _ _ HSV HTR
      (fun id hid => by have := reach_gen P C hr id hid; omega) _ _ _ _ _ _ ih.1 ih.2 (fun _ h => h) hu
    exact ⟨w, u.1⟩

/-- **An update of a run matches the nodes it keeps** (sec-custom-renderer-nodes,
    markup.expression-tag.update, attr.runtime.update, if.update.same-branch, key.same,
    each.keyed.reuse, each.keyed.move, each.unkeyed.positional, svelte-element.tag-same,
    component.props.live; sec-annex-d-elements-rblocks): for an instance reached by a run and an
    update of a greater generation, the template of the new instance is matched in that of the old
    one with `G` the identities of the old DOM nodes: every node that the update keeps (its identity
    is an old one) is an old node of the same kind and tag among the same siblings, and every node it
    creates has no kept descendant. The identities of both instances are distinct. -/
theorem reach_update_match
    (HSV : ∀ a b, C.sameValueZero a b = true → C.sameValueZero b a = true)
    (HTR : ∀ a b c, C.sameValueZero a b = true → C.sameValueZero b c = true → C.sameValueZero a c = true)
    {n : Nat} {p : List Nat} {ns : List RNode} {g g' : Nat} {cur cur' : List (Inst V)}
    (h : Reach P C n p ns g cur) (hlt : g < g') {sc : Scope V}
    (hu : update P C g' n p sc ns cur = .ok cur') :
    MatchL (Inst.idsL cur) (iOfInstL cur) (iOfInstL cur') ∧ (Inst.idsL cur).Nodup ∧ (Inst.idsL cur').Nodup := by
  obtain ⟨w, nd⟩ := reach_inv P C HSV HTR h
  obtain ⟨_, u⟩ := update_k P C _ _ HSV HTR
    (fun id hid => by have := reach_gen P C h id hid; omega) _ _ _ _ _ _ w nd (fun _ h => h) hu
  exact ⟨u.2.2, nd, u.1⟩

end SvelteRender.BlkKeep
