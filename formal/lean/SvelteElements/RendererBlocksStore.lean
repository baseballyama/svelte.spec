/-
  Annex D.12 (SvelteElements): lemmas on laid-out templates and on the store for
  `RendererBlocks.lean` (sec-annex-d-elements-rblocks): the layout of a mount (`pnOf`), the
  frame of `LaysP`, `insert` of a child of the parent at the end and `remove` of a child, and the
  mount program with the parents of its nodes (`mountP_ref`, `mountPL_ref`).
-/
import SvelteElements.RendererBlocks

namespace SvelteElements.Ext.Blk

open SvelteElements SvelteElements.Ext

set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## Layouts of a mount -/

theorem pos_mem_posT : ∀ (t : PN), t.pos ∈ posT t
  | .text _ _ _ => by simp [PN.pos, posT]
  | .elem _ _ _ _ _ _ => by simp [PN.pos, posT]

theorem posL_append (a b : List PN) : posL (a ++ b) = posL a ++ posL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [posL, ih]

theorem idPosL_append (a b : List PN) : idPosL (a ++ b) = idPosL a ++ idPosL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [idPosL, ih]

theorem mem_posL {y : Nat} : ∀ {ts : List PN}, y ∈ posL ts ↔ ∃ t ∈ ts, y ∈ posT t
  | [] => by simp [posL]
  | t :: ts => by simp [posL, mem_posL (ts := ts)]

theorem map_pos_sub : ∀ (ts : List PN), ∀ y ∈ ts.map PN.pos, y ∈ posL ts := by
  intro ts y hy
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  exact mem_posL.mpr ⟨t, ht, pos_mem_posT t⟩

theorem pnOf_pos : ∀ (t : INode) (len : Nat), (pnOf t len).pos = len
  | .text _ _, _ => rfl
  | .elem _ _ _ _ _, _ => rfl

theorem sizeT_pos : ∀ (t : INode), 0 < sizeT (strip t)
  | .text _ _ => by simp [strip, sizeT]
  | .elem _ _ _ _ _ => by simp [strip, sizeT]; omega

mutual
theorem iOf_pnOf : ∀ (t : INode) (len : Nat), iOf (pnOf t len) = t
  | .text _ _, _ => rfl
  | .elem _ _ _ _ cs, len => by simp [pnOf, iOf, iOfL_pnOfL cs (len + 1)]
theorem iOfL_pnOfL : ∀ (ts : List INode) (len : Nat), iOfL (pnOfL ts len) = ts
  | [], _ => rfl
  | t :: ts, len => by simp [pnOfL, iOfL, iOf_pnOf t len, iOfL_pnOfL ts]
end

theorem map_pos_pnOfL : ∀ (ts : List INode) (len : Nat),
    (pnOfL ts len).map PN.pos = topsL (stripL ts) len
  | [], _ => rfl
  | t :: ts, len => by simp [pnOfL, stripL, topsL, pnOf_pos, map_pos_pnOfL ts]

mutual
theorem posT_pnOf : ∀ (t : INode) (len : Nat), ∀ y ∈ posT (pnOf t len), len ≤ y ∧ y < len + sizeT (strip t)
  | .text _ _, len, y, hy => by simp [pnOf, posT] at hy; simp [hy, strip, sizeT]
  | .elem _ _ _ _ cs, len, y, hy => by
    simp only [pnOf, posT, List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp [strip, sizeT]; omega
    · have := posL_pnOfL cs (len + 1) y hy
      simp [strip, sizeT]; omega
theorem posL_pnOfL : ∀ (ts : List INode) (len : Nat), ∀ y ∈ posL (pnOfL ts len), len ≤ y ∧ y < len + sizeL (stripL ts)
  | [], _, y, hy => by simp [pnOfL, posL] at hy
  | t :: ts, len, y, hy => by
    simp only [pnOfL, posL, List.mem_append] at hy
    rcases hy with hy | hy
    · have := posT_pnOf t len y hy; simp [stripL, sizeL]; omega
    · have := posL_pnOfL ts _ y hy; simp [stripL, sizeL]; omega
end

mutual
theorem nodup_posT_pnOf : ∀ (t : INode) (len : Nat), (posT (pnOf t len)).Nodup
  | .text _ _, _ => by simp [pnOf, posT]
  | .elem _ _ _ _ cs, len => by
    simp only [pnOf, posT, List.nodup_cons]
    refine ⟨fun h => ?_, nodup_posL_pnOfL cs (len + 1)⟩
    have := posL_pnOfL cs (len + 1) len h; omega
theorem nodup_posL_pnOfL : ∀ (ts : List INode) (len : Nat), (posL (pnOfL ts len)).Nodup
  | [], _ => by simp [pnOfL, posL]
  | t :: ts, len => by
    simp only [pnOfL, posL]
    refine List.nodup_append.mpr ⟨nodup_posT_pnOf t len, nodup_posL_pnOfL ts _, ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 := posT_pnOf t len a ha
    have h2 := posL_pnOfL ts _ a hb
    omega
end

mutual
theorem idPosT_pnOf : ∀ (t : INode) (len : Nat), ∀ q ∈ idPosT (pnOf t len), q.2 ∈ posT (pnOf t len)
  | .text _ _, len, q, hq => by simp [pnOf, idPosT] at hq; subst hq; simp [pnOf, posT]
  | .elem _ _ _ _ cs, len, q, hq => by
    simp only [pnOf, idPosT, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp [pnOf, posT]
    · simp only [pnOf, posT, List.mem_cons]; exact .inr (idPosL_pnOfL cs (len + 1) q hq)
theorem idPosL_pnOfL : ∀ (ts : List INode) (len : Nat), ∀ q ∈ idPosL (pnOfL ts len), q.2 ∈ posL (pnOfL ts len)
  | [], _, q, hq => by simp [pnOfL, idPosL] at hq
  | t :: ts, len, q, hq => by
    simp only [pnOfL, idPosL, List.mem_append] at hq
    simp only [pnOfL, posL, List.mem_append]
    rcases hq with hq | hq
    · exact .inl (idPosT_pnOf t len q hq)
    · exact .inr (idPosL_pnOfL ts _ q hq)
end

/-! ## Frames -/

mutual
theorem laysP_frame {st st' : Store Nat String} {par : Nat} : ∀ (t : PN), LaysP st par t →
    (∀ y ∈ posT t, st' y = st y) → LaysP st' par t
  | .text _ x s, h, heq => by
    simp only [LaysP] at h ⊢
    obtain ⟨r, h1, h2, h3⟩ := h
    exact ⟨r, by rw [heq x (by simp [posT])]; exact h1, h2, h3⟩
  | .elem _ x n as evs cs, h, heq => by
    simp only [LaysP] at h ⊢
    obtain ⟨r, as0, h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨r, as0, by rw [heq x (by simp [posT])]; exact h1, h2, h3, h4, h5, ?_⟩
    exact laysPL_frame cs h6 (fun y hy => heq y (by simp [posT, hy]))
theorem laysPL_frame {st st' : Store Nat String} {par : Nat} : ∀ (ts : List PN), LaysPL st par ts →
    (∀ y ∈ posL ts, st' y = st y) → LaysPL st' par ts
  | [], _, _ => by simp [LaysPL]
  | t :: ts, h, heq => by
    simp only [LaysPL] at h ⊢
    exact ⟨laysP_frame t h.1 (fun y hy => heq y (by simp [posL, hy])),
      laysPL_frame ts h.2 (fun y hy => heq y (by simp [posL, hy]))⟩
end

theorem laysPL_mem {st : Store Nat String} {par : Nat} : ∀ {ts : List PN} {t : PN}, LaysPL st par ts →
    t ∈ ts → LaysP st par t
  | [], _, _, h => by simp at h
  | u :: us, t, hL, hm => by
    simp only [LaysPL] at hL
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hL.1
    · exact laysPL_mem hL.2 hm

theorem laysPL_append {st : Store Nat String} {par : Nat} : ∀ (a b : List PN),
    LaysPL st par (a ++ b) ↔ LaysPL st par a ∧ LaysPL st par b
  | [], b => by simp [LaysPL]
  | t :: a, b => by simp [LaysPL, laysPL_append a b, and_assoc]

/-- The record of a laid-out node: its parent and kind (sec-annex-d-elements-rblocks). -/
theorem laysP_rec {st : Store Nat String} {par : Nat} : ∀ (t : PN), LaysP st par t →
    ∃ r, st t.pos = some r ∧ r.parent = some par ∧ r.kind.type ≠ .fragment
  | .text _ x s, h => by
    obtain ⟨r, h1, h2, h3⟩ := h
    exact ⟨r, h1, h3, by rw [h2]; simp [Kind.type]⟩
  | .elem _ x n as _ cs, h => by
    obtain ⟨r, as0, h1, h2, _, _, h5, _⟩ := h
    exact ⟨r, h1, h5, by rw [h2]; simp [Kind.type]⟩

/-! ## `insert` at the end and `remove` of a child -/

theorem eraseN_append_not_mem (x : Nat) : ∀ (a b : List Nat), x ∉ a → eraseN x (a ++ b) = a ++ eraseN x b
  | [], b, _ => rfl
  | y :: a, b, h => by
    have hy : y ≠ x := fun e => h (e ▸ List.mem_cons_self)
    simp [eraseN, hy, eraseN_append_not_mem x a b (fun hm => h (List.mem_cons_of_mem _ hm))]

theorem eraseN_cons_self (x : Nat) (b : List Nat) : eraseN x (x :: b) = b := by simp [eraseN]

theorem insBefore_none (c : Nat) : ∀ (l : List Nat), insBefore c none l = l ++ [c]
  | [] => rfl
  | x :: xs => by simp [insBefore, insBefore_none c xs]

/-- `insert(p, x, null)` for a child `x` of `p` that is not a fragment: `x` is moved to the end of
    the children of `p`, and no other node changes (sec-renderer-objects). -/
theorem insertX_child (st : Store Nat String) (p x : Nat) (rx rp : Rec Nat String) (hx : st x = some rx)
    (hk : rx.kind.type ≠ .fragment) (hpar : rx.parent = some p) (hp : st p = some rp) (hpx : x ≠ p)
    (m : Nat) :
    st.insertX p x none m =
      if m = x then some rx
      else if m = p then some { rp with children := eraseN x rp.children ++ [x] }
      else st m := by
  have hpx' : p ≠ x := Ne.symm hpx
  have hnot : (none : Option Nat) ≠ some x := by simp
  have hdet : st.detach x = (st.upd p fun r => { r with children := eraseN x r.children }).upd x
      fun r => { r with parent := none } := by
    unfold Store.detach; rw [hx]; cases rx with
    | mk kd chs par => simp at hpar; subst hpar; rfl
  have hins : st.insertX p x none = st.insert p x none := by
    unfold Store.insertX
    rw [hx]
    cases hkk : rx.kind with
    | fragment => rw [hkk] at hk; exact absurd rfl hk
    | _ => simp only [hkk]; simp [hnot]
  rw [hins]
  simp only [Store.insert, hdet, Store.upd]
  by_cases h1 : m = x
  · subst h1; simp [hpx, hx]; cases rx; simp_all
  · by_cases h2 : m = p
    · subst h2; simp [h1, hp, insBefore_none]
    · simp [h1, h2]

/-- `remove(x)` for a child `x` of `p`: `x` is detached and leaves the children of `p`, and no
    other node changes (sec-renderer-objects). -/
theorem remove_child (st : Store Nat String) (p x : Nat) (rx rp : Rec Nat String) (hx : st x = some rx)
    (hpar : rx.parent = some p) (hp : st p = some rp) (hpx : x ≠ p) (m : Nat) :
    st.remove x m =
      if m = x then some { rx with parent := none }
      else if m = p then some { rp with children := eraseN x rp.children }
      else st m := by
  unfold Store.remove Store.detach
  rw [hx]
  cases rx with
  | mk kd chs par =>
    simp at hpar; subst hpar
    simp only [Store.upd]
    by_cases h1 : m = x
    · subst h1; simp [hpx, hx]
    · by_cases h2 : m = p
      · subst h2; simp [h1, hp]
      · simp [h1, h2]

theorem okInsertX_child (st : Store Nat String) (p x : Nat) (rx rp : Rec Nat String) (hx : st x = some rx)
    (hk : rx.kind.type ≠ .fragment) (hp : st p = some rp)
    (hpk : rp.kind.type = .element ∨ rp.kind.type = .fragment) (hpx : x ≠ p) :
    st.okInsertX p x none = true := by
  have htp : st.hasType p [.element, .fragment] = true := by
    rw [hasType_of _ _ _ hp]; rcases hpk with h | h <;> rw [h] <;> decide
  have htl : st.hasType x [.fragment, .element, .text, .comment] = true := by
    rw [hasType_of _ _ _ hx]; cases h : rx.kind.type <;> simp_all
  have hfr : st.fragOK p x none = true := by
    simp only [Store.fragOK, hx]
    cases h : rx.kind with
    | fragment => rw [h] at hk; exact absurd rfl hk
    | _ => rfl
  simp [Store.okInsertX, htp, htl, hpx, hfr, Store.anchorOK]

/-! ## The mount program, with parents -/

variable {E : Type}

mutual
/-- **Mounting a template node, with parents** (sec-custom-renderer-nodes, renderer.mount.target,
    sec-renderer-objects; sec-annex-d-elements-rblocks): `mountNode_ref` with the layout `pnOf`,
    which also records the parent of every node it creates. -/
theorem mountP_ref (p : Nat) : ∀ (t : INode) (len : Nat) (k : Nat → XProg String E) (B : XRef String)
    (τ : List (Out String E)) (r : Rec Nat String),
    B.1 p = some r → r.kind.type = .element ∨ r.kind.type = .fragment → p < len → Fresh B.1 len →
    ∃ B', execRefX (mountNode p (strip t) len k) B len (List.replicate (evNT (strip t)) .ok ++ τ) =
        execRefX (k (len + sizeT (strip t))) B' (len + sizeT (strip t)) τ ∧
      B'.1 p = some { r with children := r.children ++ [len] } ∧
      (∀ y, y < len → y ≠ p → B'.1 y = B.1 y) ∧ Fresh B'.1 (len + sizeT (strip t)) ∧
      LaysP B'.1 p (pnOf t len)
  | .text id s, len, k, B, τ, r, hp, hpk, hpl, hf => by
    obtain ⟨st1, hS1⟩ : ∃ st1, B.1.alloc len (.text s) = st1 := ⟨_, rfl⟩
    have h1 : st1 len = some ⟨.text s, [], none⟩ := by rw [← hS1]; simp [Store.alloc]
    have hpne : p ≠ len := by omega
    have hp1 : st1 p = some r := by rw [← hS1]; simp [Store.alloc, hpne, hp]
    have hok : st1.okInsertX p len none = true := by
      have htp : st1.hasType p [.element, .fragment] = true := by
        rw [hasType_of _ _ _ hp1]; rcases hpk with h | h <;> rw [h] <;> decide
      have htl : st1.hasType len [.fragment, .element, .text, .comment] = true := by
        rw [hasType_of _ _ _ h1]; simp [Kind.type]
      simp [Store.okInsertX, htp, htl, h1, hpne.symm, Store.fragOK, Store.anchorOK]
    have hst2 := insertX_new st1 p len _ h1 (by simp [Kind.type]) rfl (Ne.symm hpne)
    refine ⟨(st1.insertX p len none, B.2), ?_, ?_, ?_, ?_, ?_⟩
    · simp only [strip, mountNode, evNT, List.replicate_zero, List.nil_append, execRefX, NewKind.kind, hS1]
      simp [hok, sizeT]
    · simp only; rw [hst2]; simp [hpne, hp1]
    · intro y hy hyp
      simp only
      rw [hst2]
      have : y ≠ len := by omega
      simp [this, hyp, ← hS1, Store.alloc]
    · intro j hj
      simp only
      rw [hst2]
      have h1' : j ≠ len := by simp [strip, sizeT] at hj; omega
      have h2' : j ≠ p := by simp [strip, sizeT] at hj; omega
      simp [h1', h2', ← hS1, Store.alloc, hf j (by simp [strip, sizeT] at hj; omega)]
    · simp only [pnOf, LaysP]
      exact ⟨{ kind := .text s, children := [], parent := some p }, by rw [hst2]; simp, rfl, rfl⟩
  | .elem id name as evs cs, len, k, B, τ, r, hp, hpk, hpl, hf => by
    obtain ⟨st1, hS1⟩ : ∃ st1, B.1.alloc len (.element name []) = st1 := ⟨_, rfl⟩
    have h1 : st1 len = some ⟨.element name [], [], none⟩ := by rw [← hS1]; simp [Store.alloc]
    have hpne : p ≠ len := by omega
    obtain ⟨st2, ha1, ha2, ha3⟩ := attrsProg_ref (E := E) len as
      (evsProg len evs (mountList len (stripL cs) (len + 1) (fun len' => .insert p len none (k len'))))
      (st1, B.2) (len + 1) _ name [] [] none h1
    have ht2 : st2.hasType len [.element] = true := by simp [Store.hasType, ha2, Kind.type]
    obtain ⟨regs, hev⟩ := evsProg_ref (E := E) len evs
      (mountList len (stripL cs) (len + 1) (fun len' => .insert p len none (k len'))) (st2, B.2) (len + 1)
      (List.replicate (evNT.evNL (stripL cs)) .ok ++ τ) ht2
    have hf2 : Fresh st2 (len + 1) := by
      intro j hj
      rw [ha3 j (by omega)]
      simp [← hS1, Store.alloc, show j ≠ len by omega, hf j (by omega)]
    obtain ⟨B3, hm3, hpar3, hoth3, hfr3, hL3⟩ := mountPL_ref len cs (len + 1)
      (fun len' => .insert p len none (k len')) (st2, regs) τ _ ha2 (Or.inl rfl) (by omega) hf2
    have hlen3 : B3.1 len = some ⟨.element name (setAll as), (pnOfL cs (len + 1)).map PN.pos, none⟩ := by
      simpa [setAll] using hpar3
    have hp3 : B3.1 p = some r := by
      rw [hoth3 p (by omega) hpne]; simp only; rw [ha3 p hpne]; simp only
      rw [← hS1]; simp [Store.alloc, hpne, hp]
    have hok : B3.1.okInsertX p len none = true := by
      have htp : B3.1.hasType p [.element, .fragment] = true := by
        rw [hasType_of _ _ _ hp3]; rcases hpk with h | h <;> rw [h] <;> decide
      have htl : B3.1.hasType len [.fragment, .element, .text, .comment] = true := by
        rw [hasType_of _ _ _ hlen3]; simp [Kind.type]
      simp [Store.okInsertX, htp, htl, hlen3, hpne.symm, Store.fragOK, Store.anchorOK]
    have hst4 := insertX_new B3.1 p len _ hlen3 (by simp [Kind.type]) rfl (Ne.symm hpne)
    have hsz : len + sizeT (strip (INode.elem id name as evs cs)) = len + 1 + sizeL (stripL cs) := by
      simp [strip, sizeT]; omega
    refine ⟨(B3.1.insertX p len none, B3.2), ?_, ?_, ?_, ?_, ?_⟩
    · simp only [strip, mountNode, evNT, execRefX, NewKind.kind, hS1]
      rw [rep_add, List.append_assoc, ha1, hev, hm3]
      simp only [execRefX, hok, ite_true]
      have : len + sizeT (TNode.elem name as evs (stripL cs)) = len + 1 + sizeL (stripL cs) := by
        simp [sizeT]; omega
      rw [this]
    · simp only; rw [hst4]; simp [hpne, hp3]
    · intro y hy hyp
      simp only
      rw [hst4]
      have hyl : y ≠ len := by omega
      simp only [hyl, hyp, ite_false]
      rw [hoth3 y (by omega) hyl]; simp only; rw [ha3 y hyl]; simp only
      simp [← hS1, Store.alloc, hyl]
    · rw [hsz]
      intro j hj
      simp only
      rw [hst4]
      simp only [show j ≠ len by omega, show j ≠ p by omega, ite_false]
      exact hfr3 j hj
    · have hl4 : (B3.1.insertX p len none) len =
          some ⟨.element name (setAll as), (pnOfL cs (len + 1)).map PN.pos, some p⟩ := by
        rw [hst4]; simp
      simp only [pnOf, LaysP]
      refine ⟨_, setAll as, hl4, rfl, fun _ => rfl, rfl, rfl, ?_⟩
      refine laysPL_frame (pnOfL cs (len + 1)) hL3 (fun y hy => ?_)
      have := posL_pnOfL cs (len + 1) y hy
      rw [hst4]
      simp [show y ≠ len by omega, show y ≠ p by omega]

/-- `mountP_ref` for a list (sec-annex-d-elements-rblocks). -/
theorem mountPL_ref (p : Nat) : ∀ (ts : List INode) (len : Nat) (k : Nat → XProg String E)
    (B : XRef String) (τ : List (Out String E)) (r : Rec Nat String),
    B.1 p = some r → r.kind.type = .element ∨ r.kind.type = .fragment → p < len → Fresh B.1 len →
    ∃ B', execRefX (mountList p (stripL ts) len k) B len
        (List.replicate (evNT.evNL (stripL ts)) .ok ++ τ) =
        execRefX (k (len + sizeL (stripL ts))) B' (len + sizeL (stripL ts)) τ ∧
      B'.1 p = some { r with children := r.children ++ (pnOfL ts len).map PN.pos } ∧
      (∀ y, y < len → y ≠ p → B'.1 y = B.1 y) ∧ Fresh B'.1 (len + sizeL (stripL ts)) ∧
      LaysPL B'.1 p (pnOfL ts len)
  | [], len, k, B, τ, r, hp, _, _, hf => by
    refine ⟨B, by simp [stripL, mountList, evNT.evNL, sizeL], by simp [pnOfL, hp], fun _ _ _ => rfl,
      by simpa [stripL, sizeL] using hf, by simp [pnOfL, LaysPL]⟩
  | t :: ts, len, k, B, τ, r, hp, hpk, hpl, hf => by
    obtain ⟨B1, h1, hp1, ho1, hf1, hL1⟩ := mountP_ref p t len (fun len' => mountList p (stripL ts) len' k) B
      (List.replicate (evNT.evNL (stripL ts)) .ok ++ τ) r hp hpk hpl hf
    have hs := sizeT_pos t
    obtain ⟨B2, h2, hp2, ho2, hf2, hL2⟩ := mountPL_ref p ts (len + sizeT (strip t)) k B1 τ
      { r with children := r.children ++ [len] } hp1 hpk (by omega) hf1
    refine ⟨B2, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [stripL, mountList, evNT.evNL]
      rw [rep_add, List.append_assoc, h1, h2]
      simp [sizeL, Nat.add_assoc]
    · rw [hp2]; simp [pnOfL, pnOf_pos]
    · intro y hy hyp
      rw [ho2 y (by omega) hyp, ho1 y hy hyp]
    · simpa [stripL, sizeL, Nat.add_assoc] using hf2
    · simp only [pnOfL, LaysPL]
      refine ⟨laysP_frame (pnOf t len) hL1 (fun y hy => ?_), hL2⟩
      have := posT_pnOf t len y hy
      exact ho2 y (by omega) (by omega)
end

end SvelteElements.Ext.Blk
