/-
  Annex D.7 (SvelteSSR), package 11-bindings-04: where the elements of the server output come from.

  `Reached` says which nodes of a component, of the snippets and of the child components are rendered,
  in which scope, and which `select` their options read. `bRender_elements`: every element of the output,
  at any depth, is what `bNode` gives for such a node of the source. `element_alone`: an element is
  rendered in its place as in a component that consists of it, so that the theorems of
  `Pkg11Bindings04Elements.lean` hold for the elements of every component.
-/
import SvelteSSR.Pkg11Bindings04Elements

namespace SvelteSSR.Pkg11Bindings04

open SvelteCore SvelteRender SvelteSSR

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## The nodes that are rendered -/

/-- The fragments that rendering a node renders: `Renders m sel sc n m' sel' sc' ns` says that the node `n`,
    in the scope `sc`, with the recursion bound `m`, and reading the select value `sel`, renders the nodes
    `ns` in the scope `sc'` with `m'` and `sel'`. -/
inductive Renders (P : BProg) (S : BCtx V) (Mk : Markers) : Nat → Option (Sel V) → Scope V → BNode →
    Nat → Option (Sel V) → Scope V → List BNode → Prop where
  | element {m sel sc ns tag is cs t l l' s} : startTag S ns tag false is sc l = (.ok t, l') →
      contentOf tag cs.isEmpty t = none → bFragScope S sc cs = .ok s →
      Renders P S Mk m sel sc (.element ns tag is cs) m (childSel S tag t sel) s cs
  | dynamic {m sel sc ns te is cs v tag t l l' s} : S.srv.eval sc te = .ok v → S.srv.truthy v = true →
      S.srv.string? v = some tag →
      startTag S (creationNs ns tag) (normTag (creationNs ns tag) tag) true is sc l = (.ok t, l') →
      contentOf (normTag (creationNs ns tag) tag) cs.isEmpty t = none → bFragScope S sc cs = .ok s →
      Renders P S Mk m sel sc (.dynamic ns te is cs) m sel s cs
  | ifT {m sel sc e c a v s} : S.srv.eval sc e = .ok v → S.srv.truthy v = true → bFragScope S sc c = .ok s →
      Renders P S Mk m sel sc (.ifb e c a) m sel s c
  | ifF {m sel sc e c a v s} : S.srv.eval sc e = .ok v → S.srv.truthy v = false → bFragScope S sc a = .ok s →
      Renders P S Mk m sel sc (.ifb e c a) m sel s a
  | item {m sel sc e x i b fb v xs scs s0 s} : S.srv.eval sc e = .ok v → S.srv.list v = .ok xs →
      (indexed xs 0).mapM (fun (y, k) => itemScope S.srv sc x i y k) = .ok scs → s0 ∈ scs →
      bFragScope S s0 b = .ok s → Renders P S Mk m sel sc (.each e x i b fb) m sel s b
  | fallback {m sel sc e x i b fb v xs s} : S.srv.eval sc e = .ok v → S.srv.list v = .ok xs →
      xs.isEmpty = true → bFragScope S sc fb = .ok s → Renders P S Mk m sel sc (.each e x i b fb) m sel s fb
  | key {m sel sc b s} : bFragScope S sc b = .ok s → Renders P S Mk m sel sc (.key b) m sel s b
  | pending {m sel sc e p tp t v s} : S.srv.eval sc e = .ok v → S.isThenable v = true →
      bFragScope S sc p = .ok s → Renders P S Mk m sel sc (.await e p tp t) m sel s p
  | value {m sel sc e p tp t v bs s} : S.srv.eval sc e = .ok v → S.isThenable v = false →
      (match tp with | none => pure [] | some q => S.srv.bind sc q v : R V (List (String × V))) = .ok bs →
      bFragScope S (valBinds bs ++ sc) t = .ok s → Renders P S Mk m sel sc (.await e p tp t) m sel s t
  | render {m sel sc f as o sid clo vs d s s'} : sc.lookup f = some (.snip sid clo) →
      as.mapM (S.srv.eval sc) = .ok vs → P.snippets.lookup sid = some d →
      snippetScope S.srv clo ⟨d.params, [], d.group⟩ vs = .ok s → bFragScope S s d.body = .ok s' →
      Renders P S Mk (m + 1) sel sc (.render f as o) m sel s' d.body
  | comp {m sel sc n ps ss th vs d s s'} :
      (ps.mapM (fun (k, a) => do let v ← attrValue S.srv sc a; pure (k, v)) : R V (List (String × V))) = .ok vs →
      P.comps.lookup n = some d → propScope S.srv sc ⟨d.props, []⟩ vs ss = .ok s →
      bFragScope S s d.body = .ok s' → Renders P S Mk (m + 1) sel sc (.comp n ps ss th) m sel s' d.body
  | boundary {m sel sc fl cs s} : bFragScope S sc cs = .ok s →
      Renders P S Mk m sel sc (.boundary fl cs) m sel s cs
  | failed {m sel sc sid cs e e' tf d s s' l l'} :
      (do let s ← liftR (bFragScope S sc cs)
          bList (L := Unit) P S Mk (bRender P S Mk (m + 1)) sel s cs) l = (.error (.js e), l') →
      S.transformError = some tf → tf e = .ok e' → P.snippets.lookup sid = some d →
      snippetScope S.srv sc ⟨d.params, [], d.group⟩ [e', S.noop] = .ok s → bFragScope S s d.body = .ok s' →
      Renders P S Mk (m + 1) sel sc (.boundary (some sid) cs) m sel s' d.body

/-- The nodes that rendering the nodes `ns0` in the scope `s0` renders, at any depth. -/
inductive Reached (P : BProg) (S : BCtx V) (Mk : Markers) (m0 : Nat) (sel0 : Option (Sel V)) (s0 : Scope V)
    (ns0 : List BNode) : Nat → Option (Sel V) → Scope V → BNode → Prop where
  | here {n} : n ∈ ns0 → Reached P S Mk m0 sel0 s0 ns0 m0 sel0 s0 n
  | step {m sel sc n m' sel' sc' ns n'} : Reached P S Mk m0 sel0 s0 ns0 m sel sc n →
      Renders P S Mk m sel sc n m' sel' sc' ns → n' ∈ ns → Reached P S Mk m0 sel0 s0 ns0 m' sel' sc' n'

/-! ## The elements of the output -/

mutual
/-- Every element in a node satisfies `Q b`, where `b` says whether it is in a `select` in that node. -/
def elsN (Q : Bool → DNode Unit → Prop) (b : Bool) : DNode Unit → Prop
  | .element ns n as ls cs => Q b (.element ns n as ls cs) ∧ elsL Q (b || n == "select".toList) cs
  | _ => True
/-- `elsN` for each node. -/
def elsL (Q : Bool → DNode Unit → Prop) (b : Bool) : List (DNode Unit) → Prop
  | [] => True
  | n :: ns => elsN Q b n ∧ elsL Q b ns
end

section els
variable {Q : Bool → DNode Unit → Prop} {b : Bool}

theorem elsL_append : ∀ {xs ys : List (DNode Unit)}, elsL Q b xs → elsL Q b ys → elsL Q b (xs ++ ys)
  | [], _, _, h => h
  | _ :: _, _, h, h' => ⟨h.1, elsL_append h.2 h'⟩

theorem elsL_blk (Mk : Markers) (br : Branch) {xs : List (DNode Unit)} (h : elsL Q b xs) :
    elsL Q b (blk1 Mk br xs) :=
  ⟨trivial, elsL_append h ⟨trivial, trivial, trivial⟩⟩

theorem elsL_items (Mk : Markers) : ∀ {ps : List (List (DNode Unit))}, (∀ p ∈ ps, elsL Q b p) →
    elsL Q b (itemsOut Mk ps)
  | [], _ => trivial
  | _ :: _, h => elsL_append (h _ List.mem_cons_self)
      ⟨trivial, elsL_items Mk fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

theorem elsL_content (c : String × Bool) : elsL Q b (contentNodes c) := by
  simp only [contentNodes]
  split
  · trivial
  · split <;> exact ⟨trivial, trivial⟩

end els

/-- **Where an element comes from**: it is what `bNode` gives for an element or a `svelte:element` that is
    among the nodes `R`, in the scope of that node. If it is not in a `select` of the output (`b`), its
    options read `sel0`. -/
def Origin (P : BProg) (S : BCtx V) (Mk : Markers) (R : Nat → Option (Sel V) → Scope V → BNode → Prop)
    (sel0 : Option (Sel V)) (b : Bool) (x : DNode Unit) : Prop :=
  ∃ m sel sc n l l', R m sel sc n ∧ (b = false → sel = sel0) ∧
    (((∃ ns tag is cs, n = .element ns tag is cs) ∧ bNode P S Mk (bRender P S Mk m) sel sc n l = (.ok [x], l')) ∨
      ((∃ ns te is cs, n = .dynamic ns te is cs) ∧
        bNode P S Mk (bRender P S Mk m) sel sc n l = (.ok (blk1 Mk .dynSome [x]), l')))

section tree
variable (P : BProg) (S : BCtx V) (Mk : Markers) (R : Nat → Option (Sel V) → Scope V → BNode → Prop)
  (sel0 : Option (Sel V)) (m0 : Nat)
  (hR : ∀ m sel sc n m' sel' sc' ns n', R m sel sc n → Renders P S Mk m sel sc n m' sel' sc' ns → n' ∈ ns →
    R m' sel' sc' n')
  (hc : ∀ k, m0 = k + 1 → ∀ b sel s s' ns l out l', (b = false → sel = sel0) → bFragScope S s ns = .ok s' →
    (∀ n ∈ ns, R k sel s' n) → bRender P S Mk m0 sel s ns l = (.ok out, l') →
    elsL (Origin P S Mk R sel0) b out)
include hR hc

/-- A successful call: it has a smaller recursion bound, and the scope of the fragment. -/
theorem call_ok {sel : Option (Sel V)} {s : Scope V} {ns : List BNode} {l l' : Calls V} {out : List (DNode Unit)}
    (h : bRender P S Mk m0 sel s ns l = (.ok out, l')) :
    ∃ k s', m0 = k + 1 ∧ bFragScope S s ns = .ok s' := by
  cases m0 with
  | zero => simp only [bRender] at h; cases (M.liftR_ok h).1
  | succ k =>
    simp only [bRender] at h
    obtain ⟨s', _, h1, _⟩ := M.bind_ok h
    exact ⟨k, s', rfl, (M.liftR_ok h1).1⟩

mutual
theorem bNode_els : ∀ (n : BNode) (b : Bool) (sel : Option (Sel V)) (sc : Scope V) (l l' : Calls V)
    (out : List (DNode Unit)), (b = false → sel = sel0) → R m0 sel sc n →
    bNode P S Mk (bRender P S Mk m0) sel sc n l = (.ok out, l') → elsL (Origin P S Mk R sel0) b out
  | .text ps, b, sel, sc, l, l', out, hb, hn, h => by
    simp only [bNode] at h
    obtain ⟨s, _, h⟩ := E.bind_ok (M.liftR_ok h).1
    rw [← E.pure_ok h]; split <;> simp [elsL, elsN]
  | .html e, b, sel, sc, l, l', out, hb, hn, h => by
    simp only [bNode] at h
    obtain ⟨v, _, h⟩ := E.bind_ok (M.liftR_ok h).1
    obtain ⟨s, _, h⟩ := E.bind_ok h
    rw [← E.pure_ok h]; apply elsL_blk; split <;> simp [elsL, elsN]
  | .element ns tag is cs, b, sel, sc, l, l', out, hb, hn, h => by
    have h0 := h
    simp only [bNode] at h
    obtain ⟨t, l1, h1, h⟩ := M.bind_ok h
    have fin : ∀ ks m, elsL (Origin P S Mk R sel0) (b || tag.toList == "select".toList) ks → (do
        let on ← liftR (if tag = "option" then optionOn S sc sel t cs else pure false)
        pure [DNode.element ns tag.toList (dAttrs (addSelected on (dataOf tag t))) [] ks] :
          M V (List (DNode Unit))) m = (.ok out, l') → elsL (Origin P S Mk R sel0) b out := by
      intro ks m hk k
      obtain ⟨on, m1, k1, k2⟩ := M.bind_ok k
      have k2 := (M.pure_ok k2).1
      rw [← k2] at h0 ⊢
      exact ⟨⟨⟨m0, sel, sc, _, l, l', hn, hb, .inl ⟨⟨_, _, _, _, rfl⟩, h0⟩⟩, hk⟩, trivial⟩
    cases hco : contentOf tag cs.isEmpty t with
    | some c =>
      rw [hco] at h
      obtain ⟨ks, m, k1, k2⟩ := M.bind_ok h
      exact fin ks m (by rw [← (M.pure_ok k1).1]; exact elsL_content c) k2
    | none =>
      rw [hco] at h
      obtain ⟨s1, m, k1, k2⟩ := M.bind_ok h
      obtain ⟨ks, m1, k3, k4⟩ := M.bind_ok k2
      refine fin ks m1 (bList_els cs _ _ _ _ _ _ ?_ ?_ k3) k4
      · intro hh
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hh
        have : tag ≠ "select" := fun e => hh.2 (by rw [e])
        rw [childSel, ite_eq_right this]; exact hb hh.1
      · exact fun n' hn' => hR _ _ _ _ _ _ _ _ _ hn (.element h1 hco (M.liftR_ok k1).1) hn'
  | .dynamic ns te is cs, b, sel, sc, l, l', out, hb, hn, h => by
    have h0 := h
    simp only [bNode] at h
    obtain ⟨v, l1, h2, h⟩ := M.bind_ok h
    have h2 := (M.liftR_ok h2).1
    split at h
    · rename_i htr
      cases ht : S.srv.string? v with
      | none => rw [ht] at h; cases (M.liftR_ok h).1
      | some t =>
        rw [ht] at h
        obtain ⟨st, l2, h1, h⟩ := M.bind_ok h
        have fin : ∀ (as : List (Str × Str)) (ks : List (DNode Unit)),
            elsL (Origin P S Mk R sel0) (b || (normTag (creationNs ns t) t).toList == "select".toList) ks →
            blk1 Mk .dynSome [.element (creationNs ns t) (normTag (creationNs ns t) t).toList as [] ks] = out →
            elsL (Origin P S Mk R sel0) b out := by
          intro as ks hk ho
          rw [← ho] at h0 ⊢
          exact elsL_blk Mk _ ⟨⟨⟨m0, sel, sc, _, l, l', hn, hb, .inr ⟨⟨_, _, _, _, rfl⟩, h0⟩⟩, hk⟩, trivial⟩
        cases hco : contentOf (normTag (creationNs ns t) t) cs.isEmpty st with
        | some c =>
          simp only [hco] at h
          obtain ⟨ks, m, k1, k2⟩ := M.bind_ok h
          obtain ⟨on, _, _, k2⟩ := M.bind_ok k2
          exact fin _ ks (by rw [← (M.pure_ok k1).1]; exact elsL_content c) (M.pure_ok k2).1
        | none =>
          simp only [hco] at h
          obtain ⟨s1, m, k1, k2⟩ := M.bind_ok h
          obtain ⟨ks, m1, k3, k4⟩ := M.bind_ok k2
          obtain ⟨on, _, _, k4⟩ := M.bind_ok k4
          refine fin _ ks (bList_els cs _ _ _ _ _ _ ?_ ?_ k3) (M.pure_ok k4).1
          · intro hh; simp only [Bool.or_eq_false_iff] at hh; exact hb hh.1
          · exact fun n' hn' => hR _ _ _ _ _ _ _ _ _ hn (.dynamic h2 htr ht h1 hco (M.liftR_ok k1).1) hn'
    · rw [← (M.pure_ok h).1]; exact elsL_blk Mk _ trivial
  | .ifb t c a, b, sel, sc, l, l', out, hb, hn, h => by
    simp only [bNode] at h
    obtain ⟨v, l1, h2, h⟩ := M.bind_ok h
    have h2 := (M.liftR_ok h2).1
    split at h
    · rename_i htr
      obtain ⟨s, l2, k1, h⟩ := M.bind_ok h
      obtain ⟨k, l3, h1, h⟩ := M.bind_ok h
      rw [← (M.pure_ok h).1]
      exact elsL_blk Mk _ (bList_els c _ _ _ _ _ _ hb
        (fun n' hn' => hR _ _ _ _ _ _ _ _ _ hn (.ifT h2 htr (M.liftR_ok k1).1) hn') h1)
    · rename_i htr
      obtain ⟨s, l2, k1, h⟩ := M.bind_ok h
      obtain ⟨k, l3, h1, h⟩ := M.bind_ok h
      rw [← (M.pure_ok h).1]
      exact elsL_blk Mk _ (bList_els a _ _ _ _ _ _ hb
        (fun n' hn' => hR _ _ _ _ _ _ _ _ _ hn (.ifF h2 (by simpa using htr) (M.liftR_ok k1).1) hn') h1)
  | .each e x i bd fb, b, sel, sc, l, l', out, hb, hn, h => by
    simp only [bNode] at h
    obtain ⟨v, l1, e1, h⟩ := M.bind_ok h
    obtain ⟨xs, l2, e2, h⟩ := M.bind_ok h
    obtain ⟨scs, l3, e3, h⟩ := M.bind_ok h
    have e1 := (M.liftR_ok e1).1
    have e2 := (M.liftR_ok e2).1
    have e3 := (M.liftR_ok e3).1
    split at h
    · rename_i he
      obtain ⟨s, l2, k1, h⟩ := M.bind_ok h
      obtain ⟨k, l3, h1, h⟩ := M.bind_ok h
      rw [← (M.pure_ok h).1]
      exact elsL_blk Mk _ (bList_els fb _ _ _ _ _ _ hb
        (fun n' hn' => hR _ _ _ _ _ _ _ _ _ hn (.fallback e1 e2 he (M.liftR_ok k1).1) hn') h1)
    · obtain ⟨ps, l4, h1, h⟩ := M.bind_ok h
      rw [← (M.pure_ok h).1]
      refine ⟨trivial, elsL_append (elsL_items Mk ?_) ⟨trivial, trivial⟩⟩
      have key : ∀ (scs' : List (Scope V)) (l l' : Calls V) (ps : List (List (DNode Unit))),
          (∀ s ∈ scs', s ∈ scs) →
          mapB (fun s0 => do
            let s ← liftR (bFragScope S s0 bd)
            bList P S Mk (bRender P S Mk m0) sel s bd) scs' l = (.ok ps, l') →
          ∀ p ∈ ps, elsL (Origin P S Mk R sel0) b p := by
        intro scs'
        induction scs' with
        | nil => intro l l' ps _ h p hp; simp only [mapB] at h; rw [← (M.pure_ok h).1] at hp; cases hp
        | cons s0 scs' ih =>
          intro l l' ps hs h p hp
          simp only [mapB] at h
          obtain ⟨q, m1, h1, h⟩ := M.bind_ok h
          obtain ⟨qs, m2, h2, h⟩ := M.bind_ok h
          rw [← (M.pure_ok h).1] at hp
          rcases List.mem_cons.mp hp with rfl | hp
          · obtain ⟨s, m3, k1, h1⟩ := M.bind_ok h1
            exact bList_els bd _ _ _ _ _ _ hb (fun n' hn' => hR _ _ _ _ _ _ _ _ _ hn
              (.item e1 e2 e3 (hs _ List.mem_cons_self) (M.liftR_ok k1).1) hn') h1
          · exact ih _ _ _ (fun s hs' => hs s (List.mem_cons_of_mem _ hs')) h2 p hp
      exact key _ _ _ _ (fun _ hs => hs) h1
  | .key bd, b, sel, sc, l, l', out, hb, hn, h => by
    simp only [bNode] at h
    obtain ⟨s, l2, k1, h⟩ := M.bind_ok h
    obtain ⟨k, l3, h1, h⟩ := M.bind_ok h
    rw [← (M.pure_ok h).1]
    exact elsL_blk Mk _ (bList_els bd _ _ _ _ _ _ hb
      (fun n' hn' => hR _ _ _ _ _ _ _ _ _ hn (.key (M.liftR_ok k1).1) hn') h1)
  | .await e p tp t, b, sel, sc, l, l', out, hb, hn, h => by
    simp only [bNode] at h
    obtain ⟨v, l1, e1, h⟩ := M.bind_ok h
    have e1 := (M.liftR_ok e1).1
    split at h
    · rename_i ht
      obtain ⟨s, l2, k1, h⟩ := M.bind_ok h
      obtain ⟨k, l3, h1, h⟩ := M.bind_ok h
      rw [← (M.pure_ok h).1]
      exact elsL_blk Mk _ (bList_els p _ _ _ _ _ _ hb
        (fun n' hn' => hR _ _ _ _ _ _ _ _ _ hn (.pending e1 ht (M.liftR_ok k1).1) hn') h1)
    · rename_i ht
      obtain ⟨bs, l2, e2, h⟩ := M.bind_ok h
      obtain ⟨s, l3, k1, h⟩ := M.bind_ok h
      obtain ⟨k, l4, h1, h⟩ := M.bind_ok h
      rw [← (M.pure_ok h).1]
      exact elsL_blk Mk _ (bList_els t _ _ _ _ _ _ hb
        (fun n' hn' => hR _ _ _ _ _ _ _ _ _ hn
          (.value e1 (by simpa using ht) (M.liftR_ok e2).1 (M.liftR_ok k1).1) hn') h1)
  | .snippet _ _, b, sel, sc, l, l', out, hb, hn, h => by
    simp only [bNode] at h; rw [← (M.pure_ok h).1]; trivial
  | .constTag _ _, b, sel, sc, l, l', out, hb, hn, h => by
    simp only [bNode] at h; rw [← (M.pure_ok h).1]; trivial
  | .render c as o, b, sel, sc, l, l', out, hb, hn, h => by
    simp only [bNode] at h
    cases hl : sc.lookup c with
    | none =>
      simp only [hl] at h
      split at h
      · rw [← (M.pure_ok h).1]; trivial
      · cases (M.liftR_ok h).1
    | some x =>
      cases x with
      | val v =>
        simp only [hl] at h
        split at h
        · rw [← (M.pure_ok h).1]; trivial
        · cases (M.liftR_ok h).1
      | snip sid clo =>
        simp only [hl] at h
        obtain ⟨vs, l1, e1, h⟩ := M.bind_ok h
        cases hd : P.snippets.lookup sid with
        | none => rw [hd] at h; cases (M.liftR_ok h).1
        | some d =>
          rw [hd] at h
          obtain ⟨s, l2, e2, h⟩ := M.bind_ok h
          obtain ⟨k, l3, h1, h⟩ := M.bind_ok h
          rw [← (M.pure_ok h).1]
          obtain ⟨j, s', hj, hs'⟩ := call_ok P S Mk R sel0 m0 hR hc h1
          exact elsL_blk Mk _ (hc j hj b sel s s' _ _ _ _ hb hs' (fun n' hn' =>
            hR _ _ _ _ _ _ _ _ _ (hj ▸ hn) (.render hl (M.liftR_ok e1).1 hd (M.liftR_ok e2).1 hs') hn') h1)
  | .comp n ps ss th, b, sel, sc, l, l', out, hb, hn, h => by
    simp only [bNode] at h
    obtain ⟨vs, l1, e1, h⟩ := M.bind_ok h
    cases hd : P.comps.lookup n with
    | none => rw [hd] at h; cases (M.liftR_ok h).1
    | some d =>
      rw [hd] at h
      obtain ⟨s, l2, e2, h⟩ := M.bind_ok h
      obtain ⟨k, l3, h1, h⟩ := M.bind_ok h
      rw [← (M.pure_ok h).1]
      obtain ⟨j, s', hj, hs'⟩ := call_ok P S Mk R sel0 m0 hR hc h1
      exact elsL_blk Mk _ (hc j hj b sel s s' _ _ _ _ hb hs' (fun n' hn' =>
        hR _ _ _ _ _ _ _ _ _ (hj ▸ hn) (.comp (M.liftR_ok e1).1 hd (M.liftR_ok e2).1 hs') hn') h1)
  | .boundary fl cs, b, sel, sc, l, l', out, hb, hn, h => by
    simp only [bNode, catchJs] at h
    split at h
    · rename_i k l1 h1
      obtain ⟨s, l2, k1, h1⟩ := M.bind_ok h1
      rw [← (M.pure_ok h).1]
      exact elsL_blk Mk _ (bList_els cs _ _ _ _ _ _ hb
        (fun n' hn' => hR _ _ _ _ _ _ _ _ _ hn (.boundary (M.liftR_ok k1).1) hn') h1)
    · rename_i e l1 h0
      cases fl with
      | none => cases (M.liftR_ok h).1
      | some sid =>
        cases htf : S.transformError with
        | none => simp only [htf] at h; cases (M.liftR_ok h).1
        | some tf =>
          simp only [htf] at h
          cases hd : P.snippets.lookup sid with
          | none => rw [hd] at h; cases (M.liftR_ok h).1
          | some d =>
            rw [hd] at h
            obtain ⟨e', l2, e1, h⟩ := M.bind_ok h
            obtain ⟨s, l3, e2, h⟩ := M.bind_ok h
            obtain ⟨k, l4, h1, h⟩ := M.bind_ok h
            rw [← (M.pure_ok h).1]
            obtain ⟨j, s', hj, hs'⟩ := call_ok P S Mk R sel0 m0 hR hc h1
            refine elsL_blk Mk _ (hc j hj b sel s s' _ _ _ _ hb hs' (fun n' hn' => ?_) h1)
            subst hj
            exact hR _ _ _ _ _ _ _ _ _ hn (.failed h0 htf (M.liftR_ok e1).1 hd (M.liftR_ok e2).1 hs') hn'
    · cases h
theorem bList_els : ∀ (ns : List BNode) (b : Bool) (sel : Option (Sel V)) (sc : Scope V) (l l' : Calls V)
    (out : List (DNode Unit)), (b = false → sel = sel0) → (∀ n ∈ ns, R m0 sel sc n) →
    bList P S Mk (bRender P S Mk m0) sel sc ns l = (.ok out, l') → elsL (Origin P S Mk R sel0) b out
  | [], b, sel, sc, l, l', out, hb, hn, h => by
    simp only [bList] at h; rw [← (M.pure_ok h).1]; trivial
  | n :: ns, b, sel, sc, l, l', out, hb, hn, h => by
    simp only [bList] at h
    obtain ⟨a, l1, h1, h⟩ := M.bind_ok h
    obtain ⟨c, l2, h2, h⟩ := M.bind_ok h
    rw [← (M.pure_ok h).1]
    exact elsL_append (bNode_els n _ _ _ _ _ _ hb (hn n List.mem_cons_self) h1)
      (bList_els ns _ _ _ _ _ _ hb (fun n' hn' => hn n' (List.mem_cons_of_mem _ hn')) h2)
end

end tree

theorem bRender_els (P : BProg) (S : BCtx V) (Mk : Markers)
    (R : Nat → Option (Sel V) → Scope V → BNode → Prop) (sel0 : Option (Sel V))
    (hR : ∀ m sel sc n m' sel' sc' ns n', R m sel sc n → Renders P S Mk m sel sc n m' sel' sc' ns → n' ∈ ns →
      R m' sel' sc' n') :
    ∀ m k, m = k + 1 → ∀ b sel s s' ns l out l', (b = false → sel = sel0) → bFragScope S s ns = .ok s' →
      (∀ n ∈ ns, R k sel s' n) → bRender P S Mk m sel s ns l = (.ok out, l') →
      elsL (Origin P S Mk R sel0) b out
  | 0, _, hk, _, _, _, _, _, _, _, _, _, _, _, _ => by cases hk
  | m + 1, k, hk, b, sel, s, s', ns, l, out, l', hb, hs, hn, h => by
    cases hk
    simp only [bRender] at h
    obtain ⟨s1, l1, h1, h⟩ := M.bind_ok h
    have h1 := (M.liftR_ok h1).1
    rw [hs] at h1; cases h1
    exact bList_els P S Mk R sel0 m hR (bRender_els P S Mk R sel0 hR m) ns b sel s' _ _ _ hb hn h

/-- **The elements of a fragment**: every element of the output of the nodes `ns`, at any depth and also
    from blocks, snippets and child components, is what a rendered node of the source gives. -/
theorem bList_elements {P : BProg} {S : BCtx V} {Mk : Markers} {n : Nat} {sel : Option (Sel V)} {sc : Scope V}
    {ns : List BNode} {l l' : Calls V} {out : List (DNode Unit)}
    (h : bList P S Mk (bRender P S Mk n) sel sc ns l = (.ok out, l')) :
    elsL (Origin P S Mk (Reached P S Mk n sel sc ns) sel) false out :=
  bList_els P S Mk _ sel n (fun _ _ _ _ _ _ _ _ _ h1 h2 h3 => .step h1 h2 h3)
    (bRender_els P S Mk _ sel (fun _ _ _ _ _ _ _ _ _ h1 h2 h3 => .step h1 h2 h3) n) ns false sel sc l l' out
    (fun _ => rfl) (fun _ h => .here h) h

/-- **The elements of a component**: `bList_elements` for the output `out` that `bssr` serializes. -/
theorem bssr_elements {P : BProg} {S : BCtx V} {Mk : Markers} {n : Nat} {sc : Scope V} {ns : List BNode}
    {l l' : Calls V} {body head : Str} (h : bssr P S Mk (n + 1) sc ns l = (.ok (body, head), l')) :
    ∃ s out, bFragScope S sc ns = .ok s ∧ body = serList (rootOut Mk .root (dStripL out)) ∧
      elsL (Origin P S Mk (Reached P S Mk n none s ns) none) false out := by
  simp only [bssr] at h
  obtain ⟨out, l1, h1, h2⟩ := M.bind_ok h
  have h2 := (M.pure_ok h2).1
  simp only [bRender] at h1
  obtain ⟨s, l2, h3, h4⟩ := M.bind_ok h1
  simp only [Prod.mk.injEq] at h2
  exact ⟨s, out, (M.liftR_ok h3).1, h2.1.symm, bList_elements h4⟩

/-- **An element is rendered in its place as alone**: if a node of a component is rendered in the scope `sc`
    to the element `x` (`Origin`), the component that consists of that node has in this scope the `body` with
    `x`. So the theorems on such components (`server_value`, `server_default_value`, `server_group`,
    `server_textarea`, `server_content`, `server_flag`, `server_select`) hold for the element wherever it is.
    The node is not in a `select`, or it has no children, as an `input`. -/
theorem element_alone {P : BProg} {S : BCtx V} {Mk : Markers} {n : Nat} {sel : Option (Sel V)} {sc : Scope V}
    {ns : Ns} {tag : String} {is : List BItem} {cs : List BNode} {x : DNode Unit} {l l' : Calls V}
    (ho : tag ≠ "option") (hs : sel = none ∨ cs = [])
    (h : bNode P S Mk (bRender P S Mk n) sel sc (.element ns tag is cs) l = (.ok [x], l')) :
    bssr P S Mk (n + 1) sc [.element ns tag is cs] l =
      (.ok (serList (rootOut Mk .root (dStripL [x])), serList (dHeadL Mk [x])), l') := by
  have h' : bNode P S Mk (bRender P S Mk n) none sc (.element ns tag is cs) l = (.ok [x], l') := by
    rcases hs with rfl | rfl
    · exact h
    · rw [← h]; simp only [bNode, ho, ite_false, bList]
  have hf : bFragScope S sc [.element ns tag is cs] = .ok sc := rfl
  simp only [bssr, bRender, bList, hf]
  simp only [bind, liftR, h', pure, List.append_nil]

end SvelteSSR.Pkg11Bindings04
