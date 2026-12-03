/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: the concrete render of
  `svelte-model css-named` is a possible render of `RendN` (sec-annex-d-style-executable,
  legacy.slot.named, legacy.slot.default). For every template whose blocks pick a fragment that
  exists or may be absent (`picksOKFrag`), whose attributes have concrete values allowed by the
  oracle, and every layout of the child component that renders each slot at most once (`layOK`),
  the elements that `documentN` renders below `main` are a render of `RendN`, with the element
  instances of the scoped elements bearing the scope (`documentN_rendersN`). So
  `prune_sound_named` and `prune_sound_lead_named` apply to the documents whose computed styles
  the generated tests `90-formal-style-named` check (`cssNamed_sound`, `cssNamed_sound_lead`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17NamedCommand
import SvelteStyle.R17Global

namespace SvelteStyle.Integ

open SvelteStyle

/-! ## The markup of the child component as pieces -/

mutual

/-- The pieces that a markup of the child component renders, in order (legacy.slot.default,
    legacy.slot.named): the default slot content `dk` for `dflt`, and each tree of `nm n` as a
    piece of its own for `named n`. -/
def layPieces (dk : List (Tree TRef)) (nm : String → List (Tree TRef)) :
    List LItem → List (List (Tree TRef))
  | [] => []
  | i :: is => layPiecesI dk nm i ++ layPieces dk nm is

/-- `layPieces` for one markup item (legacy.slot.default, legacy.slot.named). -/
def layPiecesI (dk : List (Tree TRef)) (nm : String → List (Tree TRef)) :
    LItem → List (List (Tree TRef))
  | .dflt => [dk]
  | .named n => (nm n).map (fun t => [t])
  | .wrap _ ks => layPieces dk nm ks
  | .leaf _ => []

end

theorem lay_append {us1 us2 : List (List (Tree TRef))} {G1 G2 : List (Tree TRef)}
    (h1 : Lay us1 G1) (h2 : Lay us2 G2) : Lay (us1 ++ us2) (G1 ++ G2) := by
  induction h1 with
  | nil => simpa using h2
  | foreign hf _ ih => exact Lay.foreign hf ih
  | piece _ ih => simpa [List.append_assoc] using Lay.piece ih
  | wrap hws hwb ha _ _ ih2 => simpa [List.append_assoc] using Lay.wrap hws hwb ha ih2

theorem lay_singles (L : List (Tree TRef)) : Lay (L.map (fun t => [t])) L := by
  induction L with
  | nil => exact Lay.nil
  | cons t L ih => simpa using Lay.piece (p := [t]) ih

mutual

/-- **The trees of a markup of the child component are a layout `Lay` of its pieces**
    (legacy.slot.default, legacy.slot.named, css.analysis.child-component). -/
theorem lay_items (dk : List (Tree TRef)) (nm : String → List (Tree TRef)) :
    ∀ lay : List LItem, Lay (layPieces dk nm lay) (layItems dk nm lay)
  | [] => by rw [layPieces, layItems]; exact Lay.nil
  | i :: is => by
    rw [layPieces, layItems]
    exact lay_append (lay_item dk nm i) (lay_items dk nm is)

/-- `lay_items` for one markup item (legacy.slot.default, legacy.slot.named). -/
theorem lay_item (dk : List (Tree TRef)) (nm : String → List (Tree TRef)) :
    ∀ i : LItem, Lay (layPiecesI dk nm i) (layItem dk nm i)
  | .dflt => by rw [layPiecesI, layItem]; simpa using Lay.piece (p := dk) Lay.nil
  | .named n => by rw [layPiecesI, layItem]; exact lay_singles (nm n)
  | .wrap tag ks => by
    rw [layPiecesI, layItem]
    simpa using Lay.wrap (w := { tag, attrs := [], src := none, bears := false }) rfl rfl
      (lay_items dk nm ks) Lay.nil
  | .leaf tag => by rw [layPiecesI, layItem]; exact Lay.foreign (foreign_leaf' tag) Lay.nil

end

/-! ## The pieces are a permutation of a selection of the slot contents -/

theorem perm_swap_mid {α : Type} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left a ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right d

theorem perm_front {α : Type} (a b c : List α) : (a ++ (b ++ c)).Perm (b ++ (a ++ c)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right c

mutual

theorem layPieces_perm (dk : List (Tree TRef)) (nm : String → List (Tree TRef)) :
    ∀ lay : List LItem, (layPieces dk nm lay).Perm
      (List.replicate (layDflt lay) dk ++ (layNames lay).flatMap (fun n => (nm n).map (fun t => [t])))
  | [] => by simp [layPieces, layDflt, layNames]
  | i :: is => by
    rw [layPieces, layDflt, layNames, ← List.replicate_append_replicate, List.flatMap_append]
    exact ((layPiecesI_perm dk nm i).append (layPieces_perm dk nm is)).trans
      (perm_swap_mid _ _ _ _)

theorem layPiecesI_perm (dk : List (Tree TRef)) (nm : String → List (Tree TRef)) :
    ∀ i : LItem, (layPiecesI dk nm i).Perm
      (List.replicate (layDfltI i) dk ++ (layNamesI i).flatMap (fun n => (nm n).map (fun t => [t])))
  | .dflt => by simp [layPiecesI, layDfltI, layNamesI]
  | .named n => by simp [layPiecesI, layDfltI, layNamesI]
  | .wrap _ ks => by rw [layPiecesI, layDfltI, layNamesI]; exact layPieces_perm dk nm ks
  | .leaf _ => by simp [layPiecesI, layDfltI, layNamesI]

end

theorem flatMap_ite_notin {β γ : Type} [DecidableEq β] (a : β) (b : γ) (g : β → List γ) :
    ∀ N : List β, a ∉ N → N.flatMap (fun n => (if a = n then [b] else []) ++ g n) = N.flatMap g
  | [], _ => rfl
  | n :: N, h => by
    simp only [List.mem_cons, not_or] at h
    simp [List.flatMap_cons, h.1, flatMap_ite_notin a b g N h.2]

theorem flatMap_ite_perm {β γ : Type} [DecidableEq β] (a : β) (b : γ) (g : β → List γ) :
    ∀ N : List β, N.Nodup →
      (N.flatMap (fun n => (if a = n then [b] else []) ++ g n)).Perm
        ((if a ∈ N then [b] else []) ++ N.flatMap g)
  | [], _ => by simp
  | n :: N, hN => by
    rw [List.nodup_cons] at hN
    by_cases han : a = n
    · subst han
      rw [List.flatMap_cons, List.flatMap_cons, flatMap_ite_notin a b g N hN.1]
      simp
    · have ih := flatMap_ite_perm a b g N hN.2
      rw [List.flatMap_cons, List.flatMap_cons]
      simp only [han, ↓reduceIte, List.nil_append, List.mem_cons, false_or]
      exact (ih.append_left (g n)).trans (perm_front _ _ _)

theorem flatMap_filter_perm {β γ δ : Type} [DecidableEq β] (key : δ → β) (f : δ → γ)
    (N : List β) (hN : N.Nodup) :
    ∀ X : List δ, (N.flatMap (fun n => (X.filter (fun x => decide (key x = n))).map f)).Perm
      ((X.filter (fun x => decide (key x ∈ N))).map f)
  | [] => by simp
  | x :: X => by
    have ih := flatMap_filter_perm key f N hN X
    have h1 : N.flatMap (fun n => ((x :: X).filter (fun y => decide (key y = n))).map f)
        = N.flatMap (fun n => (if key x = n then [f x] else []) ++
            (X.filter (fun y => decide (key y = n))).map f) := by
      congr 1
      funext n
      by_cases h : key x = n <;> simp [h]
    rw [h1]
    refine (flatMap_ite_perm (key x) (f x) _ N hN).trans ?_
    by_cases h : key x ∈ N
    · simp only [h, ↓reduceIte, List.filter_cons, decide_true, List.map_cons, List.singleton_append]
      exact ih.cons _
    · simp only [h, ↓reduceIte, List.filter_cons, decide_false, List.nil_append]
      exact ih

/-! ## The named slot contents of the concrete render -/

/-- The children with a textual `slot` attribute of the component `o` from index `j`, with their
    element instances (legacy.slot.attribute, legacy.slot.named). -/
def namedInst (lay : List LItem) (html : List String) (o : Node) (c : List TFrame) :
    Nat → List Node → List (String × Tree TRef)
  | _, [] => []
  | j, .el id tag as kk :: ms =>
    (match slotName as with
     | some s => [(s, Tree.mk { tag, attrs := concreteAttrs as, src := some ⟨.el id tag as kk, ⟨o, 0, j⟩ :: c⟩ }
          (renderFragN lay html (.el id tag as kk) 0 (⟨o, 0, j⟩ :: c) 0 kk))]
     | none => []) ++ namedInst lay html o c (j + 1) ms
  | j, _ :: ms => namedInst lay html o c (j + 1) ms

theorem namedOf_eq (lay : List LItem) (html : List String) (o : Node) (c : List TFrame) (name : String) :
    ∀ (ms : List Node) (j : Nat), namedOf lay html o c j ms name =
      ((namedInst lay html o c j ms).filter (fun x => decide (x.1 = name))).map Prod.snd
  | [], j => by simp [namedOf, namedInst]
  | m :: ms, j => by
    have ih := namedOf_eq lay html o c name ms (j + 1)
    cases m with
    | el id tag as kk =>
      rw [namedOf, namedInst, ih]
      cases hs : slotName as with
      | none => simp
      | some s => by_cases h : s = name <;> simp [h]
    | _ => simp [namedOf, namedInst, ih]

theorem slotName_has {as : List Attr} {s : String} (h : slotName as = some s) : hasSlotAttr as = true := by
  unfold slotName at h
  unfold hasSlotAttr
  obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some h
  refine List.any_eq_true.mpr ⟨a, ha, ?_⟩
  cases a with
  | attr n v =>
    cases v with
    | text t =>
      simp only at hfa
      split at hfa
      · assumption
      · cases hfa
    | _ => simp at hfa
  | _ => simp at hfa

/-! ## The concrete render is a render of `RendN` -/

theorem renderPickN_eq (lay : List LItem) (html : List String) (n : Node) (c : List TFrame)
    (pick : Nat) : ∀ (fs : List (Option (List Node))) (i : Nat), i ≤ pick →
      renderPickN lay html n c i pick fs =
        match fs[pick - i]? with
        | some (some f) => renderFragN lay html n pick c 0 f
        | _ => [] := by
  intro fs
  induction fs with
  | nil => intro i _; simp [renderPickN]
  | cons f fs ih =>
    intro i hi
    rw [renderPickN]
    by_cases h : i = pick
    · subst h
      simp only [↓reduceIte, Nat.sub_self, List.getElem?_cons_zero]
      cases f <;> simp [renderOptN]
    · simp only [h, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      have : pick - i = (pick - (i + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]

theorem rendN_iter_range {O : AttrOracle} {c : List TFrame} {n : Node} {b : List Node}
    {R : List (Tree TRef)} (h : RendN O (.frag n 0 c 0 b) R) :
    ∀ k, RendN O (.iter c n b) ((List.range (k + 1)).flatMap fun _ => R) := by
  intro k
  induction k with
  | zero => simpa using RendN.iterOne h
  | succ k ih =>
    rw [flatMap_range_succ]
    exact RendN.iterMore h ih

mutual

/-- **The concrete render of `css-named` of a node is a render of `RendN`**
    (sec-annex-d-style-executable, legacy.slot.named, legacy.slot.default): every element
    instance with `bears = false`, a component as `compNamed` with the pieces of `layout`. -/
theorem renderN_node (O : AttrOracle) (lay : List LItem) (hlay : layOK lay = true) (html : List String) :
    ∀ (n : Node) (c : List TFrame), picksOK n = true → ConcreteOK O (.node c n) →
      RendN O (.node c n) (renderN lay html c n)
  | .el id tag as k, c, hw, hA => by
    have hk : RendN O (.frag (.el id tag as k) 0 c 0 k) (renderFragN lay html (.el id tag as k) 0 c 0 k) :=
      renderN_frag O lay hlay html k (.el id tag as k) 0 c 0 (by simpa [picksOK] using hw)
        (fun x hx => hA x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inr hx))
    have hAs : AttrsOK O as (concreteAttrs as) := by
      simpa [Node.attrs] using hA ⟨.el id tag as k, c⟩ (by simp [elemsOf, nodeElems])
    rw [renderN]
    cases hs : slotSkip c as
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact RendN.el false hs hAs hk
    · simp only [↓reduceIte]
      exact RendN.slotNone hs
  | .dyn id (some tag) as k, c, hw, hA => by
    have hk := renderN_frag O lay hlay html k (.dyn id (some tag) as k) 0 c 0 (by simpa [picksOK] using hw)
      (fun x hx => hA x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inr hx))
    have hAs : AttrsOK O as (concreteAttrs as) := by
      simpa [Node.attrs] using hA ⟨.dyn id (some tag) as k, c⟩ (by simp [elemsOf, nodeElems])
    rw [renderN]
    exact RendN.dyn tag false hAs hk
  | .dyn id none as k, c, _, _ => by
    rw [renderN]
    exact RendN.dynNone
  | .cond fs pick, c, hw, hA => by
    simp only [picksOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hw
    obtain ⟨hpick, hfs⟩ := hw
    rw [renderN, renderPickN_eq lay html _ c pick fs 0 (Nat.zero_le _), Nat.sub_zero]
    cases hg : fs[pick]? with
    | none =>
      have hn : none ∈ fs := by
        rcases hpick with h | ⟨x, hx, hxn⟩
        · exact absurd hg (by simp [h])
        · cases x with
          | none => exact hx
          | some _ => simp at hxn
      exact RendN.condNone hn
    | some o =>
      cases o with
      | none => exact RendN.condNone (List.mem_of_getElem? hg)
      | some f =>
        have := renderN_frags O lay hlay html fs (.cond fs pick) c 0 hfs
          (fun x hx => hA x (by simpa [elemsOf, nodeElems] using hx)) pick f (by simpa using hg)
        simp only [Nat.zero_add] at this
        exact RendN.cond hg this
  | .each b a count, c, hw, hA => by
    simp only [picksOK, Bool.and_eq_true] at hw
    rw [renderN]
    by_cases h0 : count = 0
    · subst h0
      simp only [↓reduceIte]
      cases a with
      | none => simp only [renderOptN]; exact RendN.eachNone
      | some f =>
        simp only [renderOptN]
        exact RendN.eachAlt (renderN_frag O lay hlay html f _ 1 c 0 (by simpa [picksOKOpt] using hw.2)
          (fun x hx => hA x (by simp [elemsOf, nodeElems, optElems] at hx ⊢; exact Or.inr hx)))
    · simp only [h0, ↓reduceIte]
      have hb := renderN_frag O lay hlay html b (.each b a count) 0 c 0 hw.1
        (fun x hx => hA x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inl hx))
      obtain ⟨k, rfl⟩ : ∃ k, count = k + 1 := ⟨count - 1, by omega⟩
      exact RendN.eachIter (rendN_iter_range hb k)
  | .comp k, c, hw, hA => by
    have hk := renderN_frag O lay hlay html k (.comp k) 0 c 0 (by simpa [picksOK] using hw)
      (fun x hx => hA x (by simpa [elemsOf, nodeElems] using hx))
    have hN := namedInst_named O lay hlay html (.comp k) c k 0 (by simpa [picksOK] using hw)
      (fun x hx => hA x (by simpa [elemsOf, nodeElems] using hx))
    simp only [layOK, Bool.and_eq_true, decide_eq_true_eq] at hlay
    rw [renderN]
    let dk := renderFragN lay html (.comp k) 0 c 0 k
    let X := namedInst lay html (.comp k) c 0 k
    let N := layNames lay
    let f : String × Tree TRef → List (Tree TRef) := fun x => [x.2]
    have hnm : ∀ n, (namedOf lay html (.comp k) c 0 k n).map (fun t => [t]) =
        (X.filter (fun x => decide (x.1 = n))).map f := by
      intro n
      rw [namedOf_eq, List.map_map]
      rfl
    have hP := layPieces_perm dk (namedOf lay html (.comp k) c 0 k) lay
    simp only [hnm] at hP
    have hP2 := hP.trans ((flatMap_filter_perm Prod.fst f N hlay.1 X).append_left _)
    refine RendN.compNamed (D := dk) hk hN ?_ hP2 (lay_items dk _ lay)
    have hsub : ((X.filter (fun x => decide (x.1 ∈ N))).map f).Sublist (X.map f) :=
      (List.filter_sublist).map f
    rcases (show layDflt lay = 0 ∨ layDflt lay = 1 by omega) with h | h
    · rw [h]
      simpa using hsub.cons dk
    · rw [h]
      simpa using hsub.cons_cons dk
  | .html, c, _, _ => by
    rw [renderN]
    exact RendN.html fun t ht => by obtain ⟨tag, -, rfl⟩ := List.mem_map.mp ht; exact foreign_leaf' tag
  | .text, c, _, _ => by
    exact RendN.text
  | .root _, _, hw, _ => by simp [picksOK] at hw
  termination_by structural n => n

/-- The concrete render of `css-named` of the nodes of a fragment is a render of `RendN`
    (sec-annex-d-style-executable). -/
theorem renderN_frag (O : AttrOracle) (lay : List LItem) (hlay : layOK lay = true) (html : List String) :
    ∀ (ns : List Node) (owner : Node) (fi : Nat) (c : List TFrame) (j : Nat), picksOKFrag ns = true →
      ConcreteOK O (.frag owner fi c j ns) →
      RendN O (.frag owner fi c j ns) (renderFragN lay html owner fi c j ns)
  | [], owner, fi, c, j, _, _ => by
    rw [renderFragN]
    exact RendN.nil
  | m :: ms, owner, fi, c, j, hw, hA => by
    simp only [picksOKFrag, Bool.and_eq_true] at hw
    rw [renderFragN]
    exact RendN.cons
      (renderN_node O lay hlay html m _ hw.1
        (fun x hx => hA x (by simp only [elemsOf, fragElems, List.mem_append]; exact Or.inl hx)))
      (renderN_frag O lay hlay html ms owner fi c (j + 1) hw.2
        (fun x hx => hA x (by simp only [elemsOf, fragElems, List.mem_append]; exact Or.inr hx)))
  termination_by structural ns => ns

/-- The concrete render of `css-named` of the fragment at index `idx` of the fragments `fs` of
    `n` is a render of `RendN` (sec-annex-d-style-executable). -/
theorem renderN_frags (O : AttrOracle) (lay : List LItem) (hlay : layOK lay = true) (html : List String) :
    ∀ (fs : List (Option (List Node))) (n : Node) (c : List TFrame) (i : Nat), picksOKFrags fs = true →
      (∀ x ∈ fragsElems n c i fs, AttrsOK O x.node.attrs (concreteAttrs x.node.attrs)) →
      ∀ (idx : Nat) (f : List Node), fs[idx]? = some (some f) →
        RendN O (.frag n (i + idx) c 0 f) (renderFragN lay html n (i + idx) c 0 f)
  | [], _, _, _, _, _, idx, f, hg => by simp at hg
  | none :: fs, n, c, i, hw, hA, idx, f, hg => by
    simp only [picksOKFrags, picksOKOpt, Bool.true_and] at hw
    cases idx with
    | zero => simp at hg
    | succ idx =>
      have := renderN_frags O lay hlay html fs n c (i + 1) hw
        (fun x hx => hA x (by simp [fragsElems, optElems, hx])) idx f (by simpa using hg)
      rwa [show i + 1 + idx = i + (idx + 1) by omega] at this
  | some g :: fs, n, c, i, hw, hA, idx, f, hg => by
    simp only [picksOKFrags, picksOKOpt, Bool.and_eq_true] at hw
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
      subst hg
      exact renderN_frag O lay hlay html g n (i + 0) c 0 hw.1
        (fun x hx => hA x (by simp [fragsElems, optElems] at hx ⊢; exact Or.inl hx))
    | succ idx =>
      have := renderN_frags O lay hlay html fs n c (i + 1) hw.2
        (fun x hx => hA x (by simp [fragsElems, optElems, hx])) idx f (by simpa using hg)
      rwa [show i + 1 + idx = i + (idx + 1) by omega] at this
  termination_by structural fs => fs

/-- **The named slot contents of the concrete render are those of `NamedN`** (legacy.slot.named,
    legacy.slot.attribute): one piece for each child with a textual `slot` attribute. -/
theorem namedInst_named (O : AttrOracle) (lay : List LItem) (hlay : layOK lay = true) (html : List String)
    (o : Node) (c : List TFrame) :
    ∀ (ms : List Node) (j : Nat), picksOKFrag ms = true →
      (∀ x ∈ fragElems o 0 c j ms, AttrsOK O x.node.attrs (concreteAttrs x.node.attrs)) →
      NamedN O o c j ms ((namedInst lay html o c j ms).map (fun x => [x.2]))
  | [], j, _, _ => by rw [namedInst]; exact NamedN.nil
  | .el id tag as kk :: ms, j, hw, hA => by
    simp only [picksOKFrag, Bool.and_eq_true] at hw
    have hrest := namedInst_named O lay hlay html o c ms (j + 1) hw.2
      (fun x hx => hA x (by simp only [fragElems, List.mem_append]; exact Or.inr hx))
    rw [namedInst]
    cases hs : slotName as with
    | none => simpa using NamedN.skip hrest
    | some s =>
      have hk := renderN_frag O lay hlay html kk (.el id tag as kk) 0 (⟨o, 0, j⟩ :: c) 0
        (by simpa [picksOK] using hw.1)
        (fun x hx => hA x (by
          simp only [elemsOf, fragElems, nodeElems, List.mem_append, List.mem_cons] at hx ⊢
          exact Or.inl (Or.inr hx)))
      have hAs : AttrsOK O as (concreteAttrs as) := by
        simpa [Node.attrs] using hA ⟨.el id tag as kk, ⟨o, 0, j⟩ :: c⟩ (by simp [fragElems, nodeElems])
      simpa using NamedN.inst false (slotName_has hs) hAs hk hrest
  | .dyn id rt as kk :: ms, j, hw, hA => by
    simp only [picksOKFrag, Bool.and_eq_true] at hw
    exact NamedN.skip (namedInst_named O lay hlay html o c ms (j + 1) hw.2
      (fun x hx => hA x (by simp only [fragElems, List.mem_append]; exact Or.inr hx)))
  | .cond fs pick :: ms, j, hw, hA => by
    simp only [picksOKFrag, Bool.and_eq_true] at hw
    exact NamedN.skip (namedInst_named O lay hlay html o c ms (j + 1) hw.2
      (fun x hx => hA x (by simp only [fragElems, List.mem_append]; exact Or.inr hx)))
  | .each b a n :: ms, j, hw, hA => by
    simp only [picksOKFrag, Bool.and_eq_true] at hw
    exact NamedN.skip (namedInst_named O lay hlay html o c ms (j + 1) hw.2
      (fun x hx => hA x (by simp only [fragElems, List.mem_append]; exact Or.inr hx)))
  | .comp k :: ms, j, hw, hA => by
    simp only [picksOKFrag, Bool.and_eq_true] at hw
    exact NamedN.skip (namedInst_named O lay hlay html o c ms (j + 1) hw.2
      (fun x hx => hA x (by simp only [fragElems, List.mem_append]; exact Or.inr hx)))
  | .html :: ms, j, hw, hA => by
    simp only [picksOKFrag, Bool.and_eq_true] at hw
    exact NamedN.skip (namedInst_named O lay hlay html o c ms (j + 1) hw.2
      (fun x hx => hA x (by simp only [fragElems, List.mem_append]; exact Or.inr hx)))
  | .text :: ms, j, hw, hA => by
    simp only [picksOKFrag, Bool.and_eq_true] at hw
    exact NamedN.skip (namedInst_named O lay hlay html o c ms (j + 1) hw.2
      (fun x hx => hA x (by simp only [fragElems, List.mem_append]; exact Or.inr hx)))
  | .root k :: ms, j, hw, hA => by
    simp only [picksOKFrag, Bool.and_eq_true] at hw
    exact NamedN.skip (namedInst_named O lay hlay html o c ms (j + 1) hw.2
      (fun x hx => hA x (by simp only [fragElems, List.mem_append]; exact Or.inr hx)))
  termination_by structural ms => ms

end

/-! ## Marking the scope -/

theorem markN_info (m : Marks) (i : Info TRef) (ks : List (Tree TRef)) :
    documentN.mark m (.mk i ks) =
      .mk { i with bears := (i.src.map fun (s : TRef) => m.els.contains s.id).getD false }
        (ks.map (documentN.mark m)) := by
  rw [documentN.mark]

theorem markN_foreign (m : Marks) {t : Tree TRef} (h : Foreign t) : Foreign (documentN.mark m t) := by
  induction h with
  | @mk i kids hs hb _ ih =>
    rw [markN_info]
    refine Foreign.mk hs (by simp [hs]) (fun k hk => ?_)
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk
    exact ih k' hk'

theorem markN_around (m : Marks) {ts G : List (Tree TRef)} (h : Around ts G) :
    Around (ts.map (documentN.mark m)) (G.map (documentN.mark m)) := by
  induction h with
  | here => exact Around.here
  | @pad G P Q hP hQ _ ih =>
    simp only [List.map_append]
    refine Around.pad (fun t ht => ?_) (fun t ht => ?_) ih
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht; exact markN_foreign m (hP t' ht')
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht; exact markN_foreign m (hQ t' ht')
  | @wrap G w hs hb _ ih =>
    simp only [List.map_cons, List.map_nil]
    rw [markN_info]
    exact Around.wrap _ hs (by simp [hs]) ih

theorem markN_lay (m : Marks) {us : List (List (Tree TRef))} {G : List (Tree TRef)} (h : Lay us G) :
    Lay (us.map (·.map (documentN.mark m))) (G.map (documentN.mark m)) := by
  induction h with
  | nil => exact Lay.nil
  | foreign hf _ ih => exact Lay.foreign (markN_foreign m hf) ih
  | piece _ ih => simpa using Lay.piece ih
  | @wrap us1 us2 w G1 G2 hws hwb _ _ ih1 ih2 =>
    simp only [List.map_append, List.map_cons]
    rw [markN_info]
    exact Lay.wrap hws (by simp [hws]) ih1 ih2

mutual

/-- **Marking the element instances of a scoped element keeps a render of `RendN` a render of
    `RendN`** (css.scope.mark, sec-css-scoped-elements): `RendN` lets every element instance bear
    the scope or not, and elements that are not element instances never bear it. -/
theorem mark_rendN (O : AttrOracle) (m : Marks) : ∀ {tgt : RTarget} {ts : List (Tree TRef)},
    RendN O tgt ts → RendN O tgt (ts.map (documentN.mark m))
  | _, _, .el b hs hA h => by
    simp only [List.map_cons, List.map_nil]
    rw [markN_info]
    exact RendN.el _ hs hA (mark_rendN O m h)
  | _, _, .slotNone hs => RendN.slotNone hs
  | _, _, .slotIn b w hs hws hwb hA h hG => by
    simp only [List.map_cons, List.map_nil]
    rw [markN_info]
    have hG' := markN_around m hG
    simp only [List.map_cons, List.map_nil] at hG'
    rw [markN_info] at hG'
    exact RendN.slotIn _ _ hs hws (by simp [hws]) hA (mark_rendN O m h) hG'
  | _, _, .dynNone => RendN.dynNone
  | _, _, .dyn tag b hA h => by
    simp only [List.map_cons, List.map_nil]
    rw [markN_info]
    exact RendN.dyn tag _ hA (mark_rendN O m h)
  | _, _, .condNone h => RendN.condNone h
  | _, _, .cond hi h => RendN.cond hi (mark_rendN O m h)
  | _, _, .eachNone => RendN.eachNone
  | _, _, .eachAlt h => RendN.eachAlt (mark_rendN O m h)
  | _, _, .eachIter h => RendN.eachIter (mark_rendN O m h)
  | _, _, .compOwn hG => RendN.compOwn fun t ht => by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht; exact markN_foreign m (hG t' ht')
  | _, _, .comp h hG => RendN.comp (mark_rendN O m h) (markN_around m hG)
  | _, _, .compNamed hD hN hs hp hl =>
    RendN.compNamed (mark_rendN O m hD) (mark_namedN O m hN) (hs.map _) (hp.map _) (markN_lay m hl)
  | _, _, .html hG => RendN.html fun t ht => by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht; exact markN_foreign m (hG t' ht')
  | _, _, .iterOne h => RendN.iterOne (mark_rendN O m h)
  | _, _, .iterMore h1 h2 => by simpa using RendN.iterMore (mark_rendN O m h1) (mark_rendN O m h2)
  | _, _, .text => RendN.text
  | _, _, .nil => RendN.nil
  | _, _, .cons h1 h2 => by simpa using RendN.cons (mark_rendN O m h1) (mark_rendN O m h2)

/-- Marking keeps the named slot contents of `NamedN` (css.scope.mark, legacy.slot.named). -/
theorem mark_namedN (O : AttrOracle) (m : Marks) : ∀ {o : Node} {c : List TFrame} {j : Nat}
    {ms : List Node} {ps : List (List (Tree TRef))},
    NamedN O o c j ms ps → NamedN O o c j ms (ps.map (·.map (documentN.mark m)))
  | _, _, _, _, _, .nil => NamedN.nil
  | _, _, _, _, _, .skip h => NamedN.skip (mark_namedN O m h)
  | _, _, _, _, _, .inst b hs hA h hn => by
    simp only [List.map_cons, List.map_nil]
    rw [markN_info]
    exact NamedN.inst _ hs hA (mark_rendN O m h) (mark_namedN O m hn)

end

/-! ## The document of `css-named` -/

/-- **Theorem (the document of `css-named` is a possible render of `RendN`,
    sec-annex-d-style-executable, legacy.slot.named, legacy.slot.default).** For every template
    whose blocks pick a fragment that exists or may be absent, whose attributes have concrete
    values that the oracle allows, and every layout of the child component that renders each slot
    at most once (`layOK`), the elements that `documentN` renders below `main` are a render `F` of
    `RendN`, with the element instances of the scoped elements of `m` bearing the scope. -/
theorem documentN_rendersN (O : AttrOracle) (lay : List LItem) (hlay : layOK lay = true)
    (html : List String) (t : List Node) (m : Marks) (hw : picksOKFrag t = true)
    (hA : ∀ x ∈ elements t, AttrsOK O x.node.attrs (concreteAttrs x.node.attrs)) :
    ∃ F, RendersN O t F ∧
      documentN lay html t m =
        .mk { tag := "html", attrs := [] } [.mk { tag := "body", attrs := [] } [.mk mainI F]] := by
  refine ⟨(renderN lay html [] (.root t)).map (documentN.mark m), ?_, rfl⟩
  have hR := renderN_frag O lay hlay html t (.root t) 0 [] 0 hw
    (fun x hx => hA x (by simpa [elemsOf, elements, nodeElems] using hx))
  have := mark_rendN O m hR
  rw [renderN]
  exact this

/-- **Corollary (the selectors that match the document of `css-named` are kept,
    sec-prunestylesheet, sec-possibleelementsiblings, legacy.slot.named).** Under the hypotheses
    of `documentN_rendersN`, every complex selector of the extended fragment that matches an
    element below `main` of the document `css-named` renders, with each relative selector matched
    by an element instance and no relative selector on a side of `+` or `~` matched by the
    instance of an element with a `slot` attribute in the children of a component, is kept by
    `pruneSlot` (`prune_sound_named`). -/
theorem cssNamed_sound (O : AttrOracle) (o : Opq TRef) (lay : List LItem) (hlay : layOK lay = true)
    (html : List String) (t : List Node) (m : Marks) (hw : picksOKFrag t = true)
    (hA : ∀ x ∈ elements t, AttrsOK O x.node.attrs (concreteAttrs x.node.attrs))
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (hgood : ∀ i r, c.rels[i]? = some r → SideSib c.rels i → ∀ q, req r q = true → ∀ e,
      q.info.src = some e → slotSkip e.ctx e.node.attrs = false)
    (fuel : Nat) (sx : Bool) :
    ∃ F, documentN lay html t m =
        .mk { tag := "html", attrs := [] } [.mk { tag := "body", attrs := [] } [.mk mainI F]] ∧
      ∀ p ∈ treePos [] (.mk mainI F), matchesWith o req c p = true →
        c.id ∈ (pruneSlot sheet t fuel sx).used := by
  obtain ⟨F, hF, hdoc⟩ := documentN_rendersN O lay hlay html t m hw hA
  exact ⟨F, hdoc, fun p hp hm =>
    prune_sound_named O o t sheet sel block hrule c hc hne hok hab hT F hF mainI rfl rfl req hreq
      hgood p hp hm fuel sx⟩

/-- **Corollary (selectors with leading global or global-like relative selectors on the document
    of `css-named`, sec-prunestylesheet, sec-applycombinator step 3.d, css.global.root,
    css.global.fn).** Under the hypotheses of `documentN_rendersN`, a complex selector `G ++ R`
    with `G` global or global-like (`leadGlobal`) is kept by `pruneSlot` as soon as `R` matches
    an element below `main` of the document `css-named` renders (`prune_sound_lead_named`). -/
theorem cssNamed_sound_lead (O : AttrOracle) (o : Opq TRef) (lay : List LItem)
    (hlay : layOK lay = true) (html : List String) (t : List Node) (m : Marks)
    (hw : picksOKFrag t = true)
    (hA : ∀ x ∈ elements t, AttrsOK O x.node.attrs (concreteAttrs x.node.attrs))
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (G R : List Rel) (hcr : c.rels = G ++ R) (hRne : R ≠ [])
    (hG : ∀ r ∈ G, leadGlobal r = true) (hok : OkFrom c.rels G.length)
    (hab : ∀ r ∈ R, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ R, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (hgood : ∀ i r, R[i]? = some r → SideSib R i → ∀ q, req r q = true → ∀ e,
      q.info.src = some e → slotSkip e.ctx e.node.attrs = false)
    (fuel : Nat) (sx : Bool) :
    ∃ F, documentN lay html t m =
        .mk { tag := "html", attrs := [] } [.mk { tag := "body", attrs := [] } [.mk mainI F]] ∧
      ∀ p ∈ treePos [] (.mk mainI F), matchesWith o req ⟨c.id, R⟩ p = true →
        c.id ∈ (pruneSlot sheet t fuel sx).used := by
  obtain ⟨F, hF, hdoc⟩ := documentN_rendersN O lay hlay html t m hw hA
  exact ⟨F, hdoc, fun p hp hm =>
    prune_sound_lead_named O o t sheet sel block hrule c hc G R hcr hRne hG hok hab hT F hF mainI
      rfl rfl req hreq hgood p hp hm fuel sx⟩

end SvelteStyle.Integ
