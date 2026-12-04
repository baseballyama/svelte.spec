/-
  Annex D.12 (SvelteElements): instantiation in the client model creates instances with their
  tags (`WT`) whose DOM nodes have distinct identities, all of the generation of the mount and
  with paths below the path of the mount (sec-annex-d-elements-rblocks).
-/
import SvelteElements.RendererBlocksKeep

namespace SvelteRender.BlkKeep

open SvelteCore SvelteElements.Ext.Blk

set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {V : Type} (P : Prog) (C : RCtx V)

theorem self_under (g : Nat) (p : List Nat) : Under p (g, p) := ⟨[], rfl⟩

section mount
variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (HM : ∀ p sc ns is, callM p sc ns = .ok is →
    WTs P ns is ∧ (Inst.idsL is).Nodup ∧ ∀ id ∈ Inst.idsL is, id.1 = g ∧ Under p id)
include HM

mutual
/-- **Instantiation creates distinct new nodes** (markup.element.create,
    sec-instantiatefragment; sec-annex-d-elements-rblocks): the instances of `mList` at `p` from
    position `i` are `WT`, the identities of their DOM nodes are distinct, of generation `g`, and
    their paths end with `j :: p` for some `j ≥ i`. -/
theorem mList_k : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V) (is : List (Inst V)),
    mList P C g callM p i sc ns = .ok is →
    WTs P ns is ∧ (Inst.idsL is).Nodup ∧ ∀ id ∈ Inst.idsL is, id.1 = g ∧ UnderFrom p i id
  | [], _, _, _, is, h => by
    cases h; exact ⟨.nil, by simp [Inst.idsL], by simp [Inst.idsL]⟩
  | n :: ns, p, i, sc, is, h => by
    simp only [mList] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    cases E.pure_ok h
    obtain ⟨wa, na, fa⟩ := mNode_k n (i :: p) sc a ha
    obtain ⟨wb, nb, fb⟩ := mList_k ns p (i + 1) sc b hb
    refine ⟨.cons wa wb, ?_, ?_⟩
    · simp only [Inst.idsL]
      refine List.nodup_append.mpr ⟨na, nb, ?_⟩
      intro x hx y hy e; subst e
      exact under_ne (fa x hx).2 (fb x hy).2
    · intro id hid
      simp only [Inst.idsL, List.mem_append] at hid
      rcases hid with hid | hid
      · exact ⟨(fa id hid).1, under_from (fa id hid).2⟩
      · exact ⟨(fb id hid).1, underFrom_succ (fb id hid).2⟩

/-- `mList_k` for one node: the paths end with `p` (sec-annex-d-elements-rblocks). -/
theorem mNode_k : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x : Inst V),
    mNode P C g callM p sc n = .ok x →
    WT P n x ∧ (Inst.ids x).Nodup ∧ ∀ id ∈ Inst.ids x, id.1 = g ∧ Under p id
  | .text _, p, sc, x, h => by
    simp only [mNode] at h; peel h; cases E.pure_ok h
    refine ⟨.text, by simp [Inst.ids], ?_⟩
    intro id hid; simp only [Inst.ids, List.mem_singleton] at hid; subst hid; exact ⟨rfl, self_under g p⟩
  | .html _, p, sc, x, h => by
    simp only [mNode] at h; peel h; peel h; cases E.pure_ok h
    refine ⟨.html, by simp [Inst.ids], ?_⟩
    intro id hid; simp only [Inst.ids, List.mem_singleton] at hid; subst hid; exact ⟨rfl, self_under g p⟩
  | .element ns tag as cs, p, sc, x, h => by
    simp only [mNode] at h
    peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    obtain ⟨wk, nk, fk⟩ := mList_k cs p 0 s k hk
    refine ⟨.element wk, ?_, ?_⟩
    · simp only [Inst.ids, List.nodup_cons]
      exact ⟨fun hm => underFrom_not_self (fk _ hm).2 rfl, nk⟩
    · intro id hid
      simp only [Inst.ids, List.mem_cons] at hid
      rcases hid with rfl | hid
      · exact ⟨rfl, self_under g p⟩
      · exact ⟨(fk id hid).1, underFrom_under (fk id hid).2⟩
  | .dynamic ns te as cs, p, sc, x, h => by
    simp only [mNode] at h
    peel h
    split at h
    · split at h
      · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨wk, nk, fk⟩ := mList_k cs (0 :: p) 0 s k hk
        refine ⟨.dynSome wk, ?_, ?_⟩
        · simp only [Inst.ids, Inst.idsL, List.append_nil, List.nodup_cons]
          exact ⟨fun hm => underFrom_not_self (fk _ hm).2 rfl, nk⟩
        · intro id hid
          simp only [Inst.ids, Inst.idsL, List.append_nil, List.mem_cons] at hid
          rcases hid with rfl | hid
          · exact ⟨rfl, ⟨[0], rfl⟩⟩
          · exact ⟨(fk id hid).1, under_cons (underFrom_under (fk id hid).2)⟩
      · cases h
    · cases E.pure_ok h
      exact ⟨.dynNone, by simp [Inst.ids, Inst.idsL], by simp [Inst.ids, Inst.idsL]⟩
  | .ifb t c a, p, sc, x, h => by
    simp only [mNode] at h
    peel h
    split at h
    · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨wk, nk, fk⟩ := mList_k c p 0 s k hk
      exact ⟨.ifT wk, by simpa [Inst.ids] using nk,
        fun id hid => ⟨(fk id hid).1, underFrom_under (fk id hid).2⟩⟩
    · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨wk, nk, fk⟩ := mList_k a p 0 s k hk
      exact ⟨.ifF wk, by simpa [Inst.ids] using nk,
        fun id hid => ⟨(fk id hid).1, underFrom_under (fk id hid).2⟩⟩
  | .each coll ctx idx key body fb, p, sc, x, h => by
    simp only [mNode] at h
    peel h; peel h; peel h
    rename_i scs _
    obtain ⟨keys, -, h⟩ := E.bind_ok h
    split at h
    · cases h
    · split at h
      · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨wk, nk, fk⟩ := mList_k fb (0 :: p) 0 s k hk
        refine ⟨.eachFb .nil wk, by simpa [Inst.ids, Inst.idsL] using nk, ?_⟩
        intro id hid
        simp only [Inst.ids, Inst.idsL, List.nil_append] at hid
        exact ⟨(fk id hid).1, under_cons (underFrom_under (fk id hid).2)⟩
      · obtain ⟨items, hitems, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have hb : ∀ (j : Nat) (b : Inst V), items[j]? = some b → ∃ k c, b = .item k c ∧ WTs P body c ∧
            (Inst.idsL c).Nodup ∧ ∀ id ∈ Inst.idsL c, id.1 = g ∧ Under (j :: 1 :: p) id := by
          intro j b hjb
          obtain ⟨a, ha, hfa⟩ := mapR_get' _ _ items hitems j b hjb
          have hidx := (indexed_get' _ 0 j a ha).1
          simp only [Nat.zero_add] at hidx
          obtain ⟨s, -, hfa⟩ := E.bind_ok hfa
          obtain ⟨c, hc, hfa⟩ := E.bind_ok hfa
          cases E.pure_ok hfa
          rw [hidx] at hc
          obtain ⟨wc, nc, fc⟩ := mList_k body (j :: 1 :: p) 0 s c hc
          exact ⟨_, c, rfl, wc, nc, fun id hid => ⟨(fc id hid).1, underFrom_under (fc id hid).2⟩⟩
        refine ⟨.each (wtItems_of items (fun b hbm => ?_)), ?_, ?_⟩
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbm
          obtain ⟨k, c, he, hw, -⟩ := hb j items[j] (List.getElem?_eq_getElem hj)
          exact ⟨k, c, he, hw⟩
        · simp only [Inst.ids, Inst.idsL, List.append_nil]
          refine nodup_idsL_of items (fun j y hy => ?_) (fun j1 j2 y1 y2 hj h1 h2 => ?_)
          · obtain ⟨k, c, rfl, -, hn, -⟩ := hb j y hy
            simpa [Inst.ids] using hn
          · obtain ⟨k1, c1, rfl, -, -, f1⟩ := hb j1 y1 h1
            obtain ⟨k2, c2, rfl, -, -, f2⟩ := hb j2 y2 h2
            intro id hi1 hi2
            simp only [Inst.ids] at hi1 hi2
            exact under_ne' (f1 id hi1).2 (f2 id hi2).2 (by omega)
        · intro id hid
          simp only [Inst.ids, Inst.idsL, List.append_nil] at hid
          obtain ⟨j, y, hy, hi⟩ := mem_idsL_get.mp hid
          obtain ⟨k, c, rfl, -, -, fc⟩ := hb j y hy
          simp only [Inst.ids] at hi
          exact ⟨(fc id hi).1, under_cons (under_cons (fc id hi).2)⟩
  | .key e body, p, sc, x, h => by
    simp only [mNode] at h
    peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
    cases E.pure_ok h
    obtain ⟨wk, nk, fk⟩ := mList_k body p 0 s c hc
    exact ⟨.key wk, by simpa [Inst.ids] using nk,
      fun id hid => ⟨(fk id hid).1, underFrom_under (fk id hid).2⟩⟩
  | .await e pend tp tb cp cb hasCatch, p, sc, x, h => by
    simp only [mNode] at h
    peel h
    obtain ⟨st, -, h⟩ := E.bind_ok h
    cases st with
    | pending =>
      simp only at h
      obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨wk, nk, fk⟩ := mList_k pend p 0 s c hc
      exact ⟨.await0 wk, by simpa [Inst.ids] using nk,
        fun id hid => ⟨(fk id hid).1, underFrom_under (fk id hid).2⟩⟩
    | value w =>
      simp only at h
      cases tp <;>
      · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨wk, nk, fk⟩ := mList_k tb p 0 s c hc
        exact ⟨.await1 wk, by simpa [Inst.ids] using nk,
          fun id hid => ⟨(fk id hid).1, underFrom_under (fk id hid).2⟩⟩
    | rejected w =>
      simp only at h
      split at h
      · cases cp <;>
        · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          obtain ⟨wk, nk, fk⟩ := mList_k cb p 0 s c hc
          exact ⟨.await2 wk, by simpa [Inst.ids] using nk,
            fun id hid => ⟨(fk id hid).1, underFrom_under (fk id hid).2⟩⟩
      · cases h
  | .snippet _ _, p, sc, x, h => by
    simp only [mNode] at h; cases E.pure_ok h
    exact ⟨.snippet, by simp [Inst.ids], by simp [Inst.ids]⟩
  | .constTag _ _, p, sc, x, h => by
    simp only [mNode] at h; cases E.pure_ok h
    exact ⟨.constTag, by simp [Inst.ids], by simp [Inst.ids]⟩
  | .render f args opt, p, sc, x, h => by
    simp only [mNode] at h
    split at h
    · peel h
      split at h
      · rename_i d hd
        obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨wk, nk, fk⟩ := HM _ _ _ c hc
        refine ⟨.renderCall (fun d' hd' => ?_), by simpa [Inst.ids] using nk, by simpa [Inst.ids] using fk⟩
        rw [hd] at hd'; cases hd'; exact wk
      · cases h
    · split at h
      · cases E.pure_ok h; exact ⟨.renderNone, by simp [Inst.ids], by simp [Inst.ids]⟩
      · cases h
    · split at h
      · cases E.pure_ok h; exact ⟨.renderNone, by simp [Inst.ids], by simp [Inst.ids]⟩
      · cases h
  | .comp name props snips, p, sc, x, h => by
    simp only [mNode] at h
    peel h
    split at h
    · rename_i d hd
      obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨wk, nk, fk⟩ := HM _ _ _ c hc
      refine ⟨.comp (fun d' hd' => ?_), by simpa [Inst.ids] using nk, by simpa [Inst.ids] using fk⟩
      rw [hd] at hd'; cases hd'; exact wk
    · cases h
  | .boundary failed cs, p, sc, x, h => by
    simp only [mNode] at h
    split at h
    · rename_i c hin
      cases E.pure_ok h
      obtain ⟨s, -, hin⟩ := E.bind_ok hin
      obtain ⟨wk, nk, fk⟩ := mList_k cs p 0 s c hin
      exact ⟨.boundary wk, by simpa [Inst.ids] using nk,
        fun id hid => ⟨(fk id hid).1, underFrom_under (fk id hid).2⟩⟩
    · split at h
      · rename_i sid
        split at h
        · rename_i d hd
          obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          obtain ⟨wk, nk, fk⟩ := HM _ _ _ c hc
          refine ⟨.boundaryFailed (fun sid' d' hs hd' => ?_), by simpa [Inst.ids] using nk,
            fun id hid => ⟨(fk id hid).1, under_cons (fk id hid).2⟩⟩
          cases hs; rw [hd] at hd'; cases hd'; exact wk
        · cases h
      · cases h
    · cases h
end

end mount

/-- **`mount` creates distinct new nodes** (markup.element.create, sec-instantiatefragment;
    sec-annex-d-elements-rblocks): the instances that `mount` of generation `g` at path `p`
    returns are `WT`, and the identities of their DOM nodes are distinct, of generation `g`, with
    paths ending with `p`. -/
theorem mount_k (g : Nat) : ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode)
    (is : List (Inst V)), mount P C g n p sc ns = .ok is →
    WTs P ns is ∧ (Inst.idsL is).Nodup ∧ ∀ id ∈ Inst.idsL is, id.1 = g ∧ Under p id
  | 0, _, _, _, _, h => by cases h
  | n + 1, p, sc, ns, is, h => by
    simp only [mount] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    obtain ⟨w, nd, f⟩ := mList_k P C g (mount P C g n) (mount_k g n) ns p 0 s is h
    exact ⟨w, nd, fun id hid => ⟨(f id hid).1, underFrom_under (f id hid).2⟩⟩

end SvelteRender.BlkKeep
