/-
  Annex D.4 (SvelteSyntax), work package 00-front-16: **the ends of the nodes of the template**
  (notation.tests.whitespace-insignificant, sec-component-syntax). The span of a node is the range of
  its match, and no `_` or `__` is at the end of a node of the top level of a component.
-/
import SvelteSyntax.Pkg00Front16Component

namespace SvelteSyntax.Pkg00Front16

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build Pkg00Front03

/-- The span of a node (sec-grammar-notation-abstract-syntax). -/
def spanN : Node → Span
  | .text t => t.span
  | .comment cm => cm.span
  | .expressionTag t => t.span
  | .element e => e.span
  | .ifBlock b => b.span
  | .eachBlock b => b.span
  | .awaitBlock b => b.span
  | .keyBlock b => b.span
  | .snippetBlock b => b.span
  | .htmlTag t => t.span
  | .renderTag t => t.span
  | .constTag t => t.span
  | .debugTag t => t.span
  | .declarationTag t => t.span

/-- A match of the expression is a match of one nonterminal (sec-fragments-syntax). -/
def oneRef : Expr → Bool
  | .ref n => n != NT.OptionalWhiteSpace && n != NT.RequiredWhiteSpace
  | .choice a b => oneRef a && oneRef b
  | .seq (.and _) c | .seq (.not _) c => oneRef c
  | _ => false

section
variable {S : Array Nat} {X : Ext}

theorem one_sound : ∀ {e : Expr} {i j : Nat} {Γ Δ : Env} {ts : Forest}, oneRef e = true →
    MatchT visible S X e i Γ (some (j, Δ, ts)) → ∃ n cs, ts = [.node n i j cs] ∧ isRun (.node n i j cs) = false
  | .ref n, i, j, Γ, Δ, ts, he, h => by
    obtain ⟨b, Δ', cs, -, rfl, -, -⟩ := visible_ref h
    refine ⟨n, cs, rfl, ?_⟩
    simpa [oneRef, isRun] using he
  | .choice a b, i, j, Γ, Δ, ts, he, h => by
    simp only [oneRef, Bool.and_eq_true] at he
    rcases choice_inv h with h | ⟨-, h⟩
    · exact one_sound he.1 h
    · exact one_sound he.2 h
  | .seq (.and e) c, i, j, Γ, Δ, ts, he, h => by
    obtain ⟨k, Γ₁, u, v, h1, h2, rfl⟩ := seq_inv h
    obtain ⟨rfl, rfl, rfl, -⟩ := and_inv h1
    exact one_sound (e := c) (by simpa [oneRef] using he) h2
  | .seq (.not e) c, i, j, Γ, Δ, ts, he, h => by
    obtain ⟨k, Γ₁, u, v, h1, h2, rfl⟩ := seq_inv h
    obtain ⟨rfl, rfl, rfl, -⟩ := not_inv h1
    exact one_sound (e := c) (by simpa [oneRef] using he) h2

/-- The constructs that are one of several others (sec-fragments-syntax, sec-elements-syntax). -/
def oneNts : List Nat := [NT.Node, NT.Element, NT.Block, NT.SpecialTag, NT.SpecialElement, NT.SvelteHead,
  NT.SvelteWindow, NT.SvelteDocument, NT.SvelteBody, NT.SvelteElement, NT.SvelteBoundary, NT.SvelteComponent,
  NT.SvelteSelf, NT.SvelteFragment, NT.SpecialElementUnknown]

theorem one_table : ∀ n ∈ oneNts, oneRef (bodyOf n) = true := by decide +kernel

/-- `t` is the visible part of a tree of a match (sec-grammar-notation-goal). -/
def Vis (S : Array Nat) (X : Ext) (t : PNode) : Prop := ∃ v, t = hid v ∧ DerT S X v

theorem Vis.child {n i j : Nat} {cs : Forest} (h : Vis S X (.node n i j cs)) (hn : n ∈ oneNts) {c : PNode}
    (hc : c ∈ cs) : c.start = i ∧ c.stop = j ∧ Vis S X c := by
  obtain ⟨v, hv, D⟩ := h
  cases v with
  | ext => cases hv
  | node n' i' j' cs' =>
    simp only [hid, PNode.node.injEq] at hv
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
    obtain ⟨⟨-, -, b, Γ, Δ, hb, hm⟩, D'⟩ := D
    have hb' : bodyOf n = b := by
      simp only [bodyOf, show grammar.rules[n]? = some b from hb, Option.getD_some]
    obtain ⟨m, ds, rfl, hr⟩ := one_sound (hb' ▸ one_table n hn) hm
    rw [hideL_filter D'] at hc
    simp only [List.filter_cons, hr, Bool.not_false, ite_true, List.filter_nil, List.map_cons, List.map_nil,
      List.mem_singleton] at hc
    subst hc
    exact ⟨rfl, rfl, _, rfl, D'.1⟩

variable (C : Ctx)

theorem specialTag_span (t : PNode) (h : Ok t) : spanN (specialTag C t h) = ⟨t.start, t.stop⟩ := by
  cases t with
  | ext => rfl
  | node n i j cs =>
    unfold specialTag
    dsimp only
    repeat' first | split | (dsimp only; split)
    all_goals rfl

theorem tagged_span (t : PNode) (h : Ok t) (f : ElementForm) :
    (tagged C t h f).span = ⟨t.start, t.stop⟩ := by
  cases t with
  | ext => rw [tagged]; rfl
  | node n i j cs =>
    rw [tagged]
    repeat' first | split | (dsimp only; split)
    all_goals rfl

theorem awaitRest_span (e : Js) (i j : Nat) (t : PNode) (h : Ok t) : spanN (awaitRest C e i j t h) = ⟨i, j⟩ := by
  cases t with
  | ext => rw [awaitRest]; rfl
  | node n a b cs =>
    rw [awaitRest]
    repeat' first | split | (dsimp only; split)
    all_goals rfl

theorem block_span (t : PNode) (h : Ok t) : spanN (block C t h) = ⟨t.start, t.stop⟩ := by
  cases t with
  | ext => rw [block]; rfl
  | node n i j cs =>
    rw [block]
    repeat' first | split | (dsimp only; split)
    all_goals first | rfl | exact awaitRest_span C _ _ _ _ _

theorem element_span (t : PNode) (h : Ok t) (hv : Vis S X t) : (element C t h).span = ⟨t.start, t.stop⟩ := by
  cases t with
  | ext => rw [element]; rfl
  | node n i j cs =>
    rw [element]
    split
    · rfl
    split
    · rename_i hn
      subst hn
      dsimp only
      generalize need h specialAlts _ = r
      obtain ⟨r, u, l⟩ := r
      obtain ⟨rfl, rfl, hr⟩ := hv.child (by decide) u
      cases r with
      | ext => rfl
      | node kn ki kj kcs =>
        dsimp only
        split
        · rename_i hkn
          generalize need (child_ok h u) [.nt NT.SpecialElementTag] _ = r
          obtain ⟨r, u', l'⟩ := r
          have hk : kn ∈ oneNts := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hkn
            rcases hkn with h | h | h | h | h | h | h | h | h | h <;> (subst h; decide)
          obtain ⟨h1, h2, -⟩ := hr.child hk u'
          dsimp only
          rw [tagged_span, h1, h2]; rfl
        · rfl
    split
    · exact tagged_span C _ _ _
    split
    · rfl
    · exact tagged_span C _ _ _

theorem inner_span (t : PNode) (h : Ok t) (hv : Vis S X t) : spanN (inner C t h) = ⟨t.start, t.stop⟩ := by
  cases t with
  | ext => rw [inner]; rfl
  | node n i j cs =>
    rw [inner]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    split
    · rename_i hn; subst hn
      dsimp only
      generalize need h (elementAlts.take 4) _ = r
      obtain ⟨r, u, l⟩ := r
      obtain ⟨rfl, rfl, hr⟩ := hv.child (by decide) u
      exact element_span C _ _ hr
    split
    · rename_i hn; subst hn
      dsimp only
      generalize need h specialTagAlts _ = r
      obtain ⟨r, u, l⟩ := r
      obtain ⟨rfl, rfl, hr⟩ := hv.child (by decide) u
      exact specialTag_span C _ _
    split
    · rename_i hn; subst hn
      dsimp only
      generalize need h blockAlts _ = r
      obtain ⟨r, u, l⟩ := r
      obtain ⟨rfl, rfl, hr⟩ := hv.child (by decide) u
      exact block_span C _ _
    · rfl

/-- **The span of a node is the range of its match** (sec-grammar-notation-abstract-syntax). -/
theorem node_span (t : PNode) (h : Ok t) (hv : Vis S X t) : spanN (node C t h) = ⟨t.start, t.stop⟩ := by
  cases t with
  | ext => rw [node]; rfl
  | node n i j cs =>
    rw [node]
    split
    · rename_i hn; subst hn
      dsimp only
      generalize need h nodeAlts _ = r
      obtain ⟨r, u, l⟩ := r
      obtain ⟨rfl, rfl, hr⟩ := hv.child (by decide) u
      exact inner_span C _ _ hr
    · exact element_span C _ _ hv

end

/-! ## The nodes of the top level -/

/-- No run is after the position (sec-white-space-syntax). -/
def Stop (F : List Tk) (p : Nat) : Prop := eed F (cst F p) = est F (cst F p)

theorem est_end : ∀ a : List Tk, est a (cst a (len a)) = len a
  | [] => rfl
  | none :: a => by simp only [len, Nat.add_comm 1 (len a), cst, Nat.add_comm 1 (cst a _), est, est_end a]
  | some b :: a => by simp only [len, cst, Nat.add_sub_cancel_left, est, est_end a]

theorem stop_of {a z : List Tk} (ha : Last a) (hz : First (z ++ [none])) : Stop (a ++ z) (len a) := by
  have he : eed (a ++ z) (cst (a ++ z) (len a)) = len a :=
    EAt.eq ⟨a, a, z, z, rfl, rfl, rfl, rfl, rfl, ha, ha⟩
  show _ = _
  rw [he]
  cases z with
  | nil => rw [List.append_nil]; exact (est_end a).symm
  | cons x z =>
    have hz : First (x :: z) := hz
    exact (SAt.eq ⟨a, a, x :: z, x :: z, rfl, rfl, rfl, rfl, rfl, hz, hz⟩).symm

theorem goal_table : (aft (.nt NT.Node) (fun b => b) (bodyOf goal) true && lc (occ (.nt NT.Node)) false &&
    fc (bodyOf goal) true) = true := by decide +kernel

/-- **No white space of the grammar is after a node of the top level** (sec-component-syntax). -/
theorem top_stop {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {cs : Forest}
    (D : DerT S X (.node goal 0 S.size cs)) {t : PNode} (ht : t ∈ hideL cs) (hl : t.label = .nt NT.Node) :
    Stop (flatL 0 S.size cs) t.stop ∧ Vis S X t := by
  have T := der_tiled hX D
  obtain ⟨⟨-, -, b, Γ, Δ, hb, hm⟩, D'⟩ := D
  have hb' : bodyOf goal = b := by
    simp only [bodyOf, show grammar.rules[goal]? = some b from hb, Option.getD_some]
  rw [hideL_filter D'] at ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem (List.mem_filter.mp hv).1
  have d : DerT S X v := D'.mem _ (by simp)
  have g := goal_table
  simp only [Bool.and_eq_true] at g
  rw [hid_label] at hl
  obtain ⟨b', h1, h2⟩ := aft_sound hX hm rfl (b := true) (u := [none]) (hb' ▸ g.1.1) (fun _ => rfl) rfl hl
  have hz := h2 h1
  have ha : Last (flatL 0 v.start xs ++ flatT v) := lc_tree hX d (b := false) (hl ▸ g.1.2) (by simp)
  have hq := tiled_split T
  refine ⟨?_, v, rfl, d⟩
  rw [flatL_split T, ← List.append_assoc, hid_stop]
  have hlen : len (flatL 0 v.start xs ++ flatT v) = v.stop := by
    rw [len_append, len_flatL hX (DerL_left D') hq.1, len_flatT hX d]; have := hq.2.1; omega
  have := stop_of ha hz
  rwa [hlen] at this

/-- The tokens of a component do not begin with a run (sec-component-syntax). -/
theorem top_first {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {cs : Forest}
    (D : DerT S X (.node goal 0 S.size cs)) : flatL 0 S.size cs = [] ∨ First (flatL 0 S.size cs) := by
  obtain ⟨⟨-, -, b, Γ, Δ, hb, hm⟩, D'⟩ := D
  have hb' : bodyOf goal = b := by
    simp only [bodyOf, show grammar.rules[goal]? = some b from hb, Option.getD_some]
  have g := goal_table
  simp only [Bool.and_eq_true] at g
  have := fc_sound hX hm rfl (b := true) (u := [none]) (hb' ▸ g.2) (fun _ => rfl)
  cases h : flatL 0 S.size cs with
  | nil => exact .inl rfl
  | cons x z => rw [h] at this; exact .inr this

end SvelteSyntax.Pkg00Front16
