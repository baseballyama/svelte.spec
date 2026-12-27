/-
  Annex D.6 (SvelteRender), package 02-markup-13: the namespace of a fragment (sec-inferfragmentnamespace), from the
  elements and texts of the source text.

  `reachL l` are the nodes that the walk of step 2.b reaches in the fragment `l`, in document order: it goes into `if`,
  `each`, `await` and `key` blocks and into nothing else. The lowering computes the walk with a bound (`leavesNL`);
  `leaves_eq` proves that the bound does not matter for a template of at most `limit` nodes, and `compile` rejects larger
  ones, so that every program that the command `namespaces` runs has the exact walk.

  `fragNs_block` and `fragNs_root` give the namespace that the lowering uses for a block branch and for a component root,
  component content or snippet body, for all fragments: which elements are there, and what the walk reaches.

  Clause references: sec-inferfragmentnamespace, sec-childnamespace, sec-svelteelementnamespace.
-/
import SvelteRender.Pkg02Markup13

namespace SvelteRender.Pkg02Markup13

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt
open SvelteRender.Pkg02Markup12 (Child Below headCtx dynNs childNodes boundaryNodes)
open Markup (Leaf WSt walkLeaf)

/-! ## The walk -/

mutual
/-- The nodes that the walk of step 2.b of InferFragmentNamespace reaches in a fragment, in document order
    (sec-inferfragmentnamespace; the fragments of an await block in the order pending, then, catch). -/
def reachL : List Node → List Node
  | [] => []
  | n :: ns => reachN n ++ reachL ns

/-- `reachL` for one node: a block is replaced by what is reached in its fragments (sec-inferfragmentnamespace). -/
def reachN : Node → List Node
  | .ifBlock ⟨brs, alt, _⟩ => reachB brs ++ reachO alt
  | .eachBlock ⟨_, _, _, _, b, f, _⟩ => reachL b ++ reachO f
  | .awaitBlock ⟨_, p, t, c, _⟩ => reachO p ++ reachC t ++ reachC c
  | .keyBlock ⟨_, b, _⟩ => reachL b
  | n => [n]

/-- `reachL` for the branches of an if block (sec-if-block-syntax). -/
def reachB : List IfBranch → List Node
  | [] => []
  | ⟨_, b, _⟩ :: rest => reachL b ++ reachB rest

/-- `reachL` for an optional fragment (sec-fragments-syntax). -/
def reachO : Option (List Node) → List Node
  | none => []
  | some b => reachL b

/-- `reachL` for a clause of an await block (sec-await-block-syntax). -/
def reachC : Option AwaitClause → List Node
  | none => []
  | some ⟨_, b, _, _⟩ => reachL b
end

mutual
/-- A bound for the recursion over a fragment (sec-annex-d-render-core): its number of nodes and fragments, at any
    depth. -/
def sizeL : List Node → Nat
  | [] => 1
  | n :: ns => 1 + sizeN n + sizeL ns

/-- `sizeL` for one node (sec-annex-d-render-core). -/
def sizeN : Node → Nat
  | .element ⟨_, _, _, _, kids, _, _⟩ => 1 + sizeL kids
  | .ifBlock ⟨brs, alt, _⟩ => 1 + sizeB brs + sizeO alt
  | .eachBlock ⟨_, _, _, _, b, f, _⟩ => 1 + sizeL b + sizeO f
  | .awaitBlock ⟨_, p, t, c, _⟩ => 1 + sizeO p + sizeC t + sizeC c
  | .keyBlock ⟨_, b, _⟩ => 1 + sizeL b
  | .snippetBlock ⟨_, _, _, b, _⟩ => 1 + sizeL b
  | _ => 1

/-- `sizeL` for the branches of an if block (sec-if-block-syntax). -/
def sizeB : List IfBranch → Nat
  | [] => 1
  | ⟨_, b, _⟩ :: rest => 1 + sizeL b + sizeB rest

/-- `sizeL` for an optional fragment (sec-fragments-syntax). -/
def sizeO : Option (List Node) → Nat
  | none => 1
  | some b => sizeL b

/-- `sizeL` for a clause of an await block (sec-await-block-syntax). -/
def sizeC : Option AwaitClause → Nat
  | none => 1
  | some ⟨_, b, _, _⟩ => sizeL b
end

theorem sizeL_pos (l : List Node) : 0 < sizeL l := by cases l <;> simp only [sizeL] <;> omega

theorem sizeN_pos (x : Node) : 0 < sizeN x := by
  cases x <;> first | (simp only [sizeN]; omega) | (rename_i b; cases b; simp only [sizeN]; omega)

/-- What the walk reads of a node that it reaches (sec-inferfragmentnamespace): the classification of a regular element, the
    static namespace of a `svelte:element`, or a text. -/
def leafOf (c : ClsCtx) : Node → Leaf
  | .text t => .text t.data.toList
  | .element e => match e.form with
    | .regular => .elem (clsU c e.name e.children)
    | .special .element => .elem (seClsOf c e)
    | _ => .other
  | _ => .other

theorem leavesNL_nil (c : ClsCtx) (n : Nat) : leavesNL c n [] = [] := by cases n <;> rfl

theorem reachB_flat : ∀ brs : List IfBranch, reachB brs = brs.flatMap (fun br => reachL br.body)
  | [] => rfl
  | ⟨_, b, _⟩ :: rest => by simp only [reachB, reachB_flat rest, List.flatMap_cons]

theorem sizeB_mem {br : IfBranch} : ∀ {brs : List IfBranch}, br ∈ brs → sizeL br.body < sizeB brs
  | ⟨_, b, _⟩ :: rest, h => by
    simp only [sizeB]
    rcases List.mem_cons.mp h with rfl | h
    · simp only; omega
    · have := sizeB_mem h; omega

/-- **The bound of the walk does not matter** (sec-inferfragmentnamespace): with a bound of at least the size of the fragment,
    the walk of the lowering reads exactly the nodes of `reachL`. -/
theorem leaves_eq (c : ClsCtx) : ∀ n, (∀ x, sizeN x ≤ n → leavesN c n x = (reachN x).map (leafOf c)) ∧
    ∀ l, sizeL l ≤ n → leavesNL c n l = (reachL l).map (leafOf c)
  | 0 => by
    refine ⟨fun x h => ?_, fun l h => ?_⟩
    · have := sizeN_pos x; omega
    · have := sizeL_pos l; omega
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := leaves_eq c n
    have opt : ∀ o : Option (List Node), sizeO o ≤ n → leavesNL c n (o.getD []) = (reachO o).map (leafOf c) := by
      intro o h
      cases o with
      | none => simp only [Option.getD_none, leavesNL_nil, reachO, List.map_nil]
      | some l => exact ih2 l h
    have cls : ∀ o : Option AwaitClause, sizeC o ≤ n →
        leavesNL c n ((o.map (·.body)).getD []) = (reachC o).map (leafOf c) := by
      intro o h
      cases o with
      | none => simp only [Option.map_none, Option.getD_none, leavesNL_nil, reachC, List.map_nil]
      | some l => obtain ⟨_, b, _, _⟩ := l; exact ih2 b h
    refine ⟨fun x h => ?_, fun l h => ?_⟩
    · cases x with
      | element e =>
        obtain ⟨form, name, sp, attrs, kids, ending, span⟩ := e
        simp only [leavesN, reachN, List.map_cons, List.map_nil, leafOf]
        cases form with
        | special k => cases k <;> rfl
        | _ => rfl
      | ifBlock b =>
        obtain ⟨brs, alt, span⟩ := b
        simp only [sizeN] at h
        simp only [leavesN, reachN, List.map_append, reachB_flat, List.map_flatMap]
        rw [opt alt (by omega)]
        congr 1
        have : ∀ br ∈ brs, leavesNL c n br.body = (reachL br.body).map (leafOf c) := fun br hb =>
          ih2 _ (by have := sizeB_mem hb; omega)
        clear h
        induction brs with
        | nil => rfl
        | cons br rest ih =>
          simp only [List.flatMap_cons]
          rw [this br (List.mem_cons_self ..), ih (fun b hb => this b (List.mem_cons_of_mem _ hb))]
      | eachBlock b =>
        obtain ⟨_, _, _, _, b, f, _⟩ := b
        simp only [sizeN] at h
        simp only [leavesN, reachN, List.map_append]
        rw [opt f (by omega), ih2 b (by omega)]
      | awaitBlock b =>
        obtain ⟨_, p, t, k, _⟩ := b
        simp only [sizeN] at h
        simp only [leavesN, reachN, List.map_append]
        rw [opt p (by omega), cls t (by omega), cls k (by omega)]
      | keyBlock b =>
        obtain ⟨_, b, _⟩ := b
        simp only [sizeN] at h
        simp only [leavesN, reachN]
        exact ih2 b (by omega)
      | _ => rfl
    · cases l with
      | nil => rfl
      | cons x xs =>
        simp only [sizeL] at h
        simp only [leavesNL, reachL, List.map_append]
        rw [ih1 x (by omega), ih2 xs (by omega)]

/-- The largest template for which the walk of the lowering has enough steps (sec-annex-d-render-core). -/
def limit : Nat := 100000

theorem leavesOf_nnode (c : ClsCtx) {n : Nat} (x : Node) (h : sizeN x ≤ n) :
    Markup.leavesOf (nnodeOf c n x) = (reachN x).map (leafOf c) := by
  cases x with
  | element e =>
    obtain ⟨form, name, sp, attrs, kids, ending, span⟩ := e
    simp only [nnodeOf, reachN, List.map_cons, List.map_nil, leafOf]
    cases form with
    | special k => cases k <;> rfl
    | _ => rfl
  | ifBlock b => exact (leaves_eq c n).1 _ h
  | eachBlock b => exact (leaves_eq c n).1 _ h
  | awaitBlock b => exact (leaves_eq c n).1 _ h
  | keyBlock b => exact (leaves_eq c n).1 _ h
  | _ => rfl

theorem walk_eq (c : ClsCtx) : ∀ l : List Node, sizeL l ≤ limit →
    Markup.walk (l.map (nnodeOf c limit)) = ((reachL l).map (leafOf c)).foldl walkLeaf .keep := by
  intro l h
  have key : ∀ l : List Node, sizeL l ≤ limit →
      (l.map (nnodeOf c limit)).flatMap Markup.leavesOf = (reachL l).map (leafOf c) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro h
      simp only [sizeL] at h
      simp only [List.map_cons, List.flatMap_cons, reachL, List.map_append]
      rw [leavesOf_nnode c x (by omega), ih (by omega)]
  unfold Markup.walk; rw [key l h]

/-! ## What the walk decides -/

/-- A text with a code point that is not white space (sec-inferfragmentnamespace step 2.b.iii). -/
def Solid : Leaf → Prop
  | .text t => t.any (fun c => !Markup.isEsWs c) = true
  | _ => False

/-- The first element that the walk reaches (sec-inferfragmentnamespace step 2.b.ii). -/
def firstElem : List Leaf → Option Markup.Cls
  | [] => none
  | .elem c :: _ => some c
  | _ :: ls => firstElem ls

/-- The namespace of a classification (sec-childnamespace steps 2 to 4). -/
def nsOfCls : Markup.Cls → Markup.Ns
  | .svg => .svg
  | .mathml => .mathml
  | .html => .html

theorem fold_html {ls : List Leaf} (h : Leaf.elem .html ∈ ls) (s : WSt) : ls.foldl walkLeaf s = .ns .html := by
  induction ls generalizing s with
  | nil => cases h
  | cons l ls ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have : walkLeaf s (.elem .html) = .ns .html := by cases s with
        | ns n => cases n <;> rfl
        | _ => rfl
      rw [this]; exact Markup.foldl_html ls
    · exact ih h _

/-- The states of the walk before it finds an element that is neither SVG nor MathML (sec-inferfragmentnamespace). -/
theorem fold_other {ls : List Leaf} (h : Leaf.elem .html ∉ ls) :
    (∀ s, s ≠ .ns .html → (∃ l ∈ ls, Solid l) → ls.foldl walkLeaf s = .maybeHtml) ∧
    ((∀ l ∈ ls, ¬ Solid l) → ls.foldl walkLeaf .maybeHtml = .maybeHtml ∧
      (∀ n, n ≠ .html → ls.foldl walkLeaf (.ns n) = .ns n) ∧
      ls.foldl walkLeaf .keep = (match firstElem ls with | none => .keep | some c => .ns (nsOfCls c))) := by
  induction ls with
  | nil => exact ⟨fun _ _ ⟨_, h, _⟩ => (by cases h), fun _ => ⟨rfl, fun _ _ => rfl, rfl⟩⟩
  | cons l ls ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun h' => h (List.mem_cons_of_mem _ h'))
    constructor
    · intro s hs hx
      rw [List.foldl_cons]
      by_cases ht : ∃ l ∈ ls, Solid l
      · refine ih1 _ ?_ ht
        cases l with
        | elem c =>
          cases c with
          | html => exact absurd (List.mem_cons_self ..) h
          | svg => cases s with
            | ns n => cases n <;> first | exact absurd rfl hs | simp [walkLeaf]
            | _ => simp [walkLeaf]
          | mathml => cases s with
            | ns n => cases n <;> first | exact absurd rfl hs | simp [walkLeaf]
            | _ => simp [walkLeaf]
        | text t =>
          cases s with
          | ns n => cases n <;> first | exact absurd rfl hs | (simp only [walkLeaf]; split <;> simp)
          | _ => simp only [walkLeaf]; split <;> simp
        | other => cases s with
          | ns n => cases n <;> first | exact absurd rfl hs | simp [walkLeaf]
          | _ => simp [walkLeaf]
      · obtain ⟨l', hm, hl⟩ := hx
        rcases List.mem_cons.mp hm with rfl | hm
        · cases l' with
          | text t =>
            have : walkLeaf s (.text t) = .maybeHtml := by
              have hl : t.any (fun c => !Markup.isEsWs c) = true := hl
              cases s with
              | ns n => cases n <;> first | exact absurd rfl hs | simp only [walkLeaf, hl, ite_true]
              | _ => simp only [walkLeaf, hl, ite_true]
            rw [this]
            exact (ih2 (fun l hl h => ht ⟨l, hl, h⟩)).1
          | _ => exact hl.elim
        · exact absurd ⟨l', hm, hl⟩ ht
    · intro hn
      obtain ⟨h1, h2, h3⟩ := ih2 (fun l hl => hn l (List.mem_cons_of_mem _ hl))
      have hl := hn l (List.mem_cons_self ..)
      simp only [List.foldl_cons]
      cases l with
      | elem c =>
        cases c with
        | html => exact absurd (List.mem_cons_self ..) h
        | svg =>
          refine ⟨h1, fun n hn => ?_, h2 .svg (by decide)⟩
          cases n <;> first | exact absurd rfl hn | exact h2 _ hn
        | mathml =>
          refine ⟨h1, fun n hn => ?_, h2 .mathml (by decide)⟩
          cases n <;> first | exact absurd rfl hn | exact h2 _ hn
      | text t =>
        have ht : t.any (fun c => !Markup.isEsWs c) = false := by
          cases e : t.any (fun c => !Markup.isEsWs c)
          · rfl
          · exact absurd e hl
        refine ⟨by simp only [walkLeaf, ht]; exact h1, fun n hn => ?_, by simp only [walkLeaf, ht]; exact h3⟩
        cases n <;> first | exact absurd rfl hn | (simp only [walkLeaf, ht]; exact h2 _ hn)
      | other =>
        refine ⟨h1, fun n hn => ?_, h3⟩
        cases n <;> first | exact absurd rfl hn | exact h2 _ hn

/-! ## Steps 3 to 5 -/

/-- The classifications of the regular elements that are nodes of a fragment (sec-inferfragmentnamespace step 4). -/
def classes (c : ClsCtx) (l : List Node) : List Markup.Cls :=
  l.filterMap fun n => match n with
    | .element e => if e.form == .regular then some (clsU c e.name e.children) else none
    | _ => none

/-- Steps 3 to 5 of InferFragmentNamespace (sec-inferfragmentnamespace) for the classifications `cs` of the regular elements
    that are nodes of the fragment: the inherited namespace when there is none, their common namespace, else HTML. -/
inductive Top (inh : Markup.Ns) (cs : List Markup.Cls) : Markup.Ns → Prop
  | none : cs = [] → Top inh cs inh
  | all {k : Markup.Cls} : cs ≠ [] → (∀ c ∈ cs, c = k) → Top inh cs (nsOfCls k)
  | mixed {a b : Markup.Cls} : a ∈ cs → b ∈ cs → a ≠ b → Top inh cs .html

theorem inferTop_some (inh : Markup.Ns) (c : ClsCtx) (n : Nat) : ∀ (l : List Node) (r : Markup.Ns),
    Markup.inferTop inh (some r) (l.map (nnodeOf c n)) =
      if ∀ k ∈ classes c l, nsOfCls k = r then r else .html
  | [], r => by simp [Markup.inferTop, classes]
  | x :: l, r => by
    have skip : classes c (x :: l) = classes c l → Markup.inferTop inh (some r) ((x :: l).map (nnodeOf c n)) =
        Markup.inferTop inh (some r) (l.map (nnodeOf c n)) →
        Markup.inferTop inh (some r) ((x :: l).map (nnodeOf c n)) =
          if ∀ k ∈ classes c (x :: l), nsOfCls k = r then r else .html := by
      intro h1 h2; rw [h1, h2]; exact inferTop_some inh c n l r
    cases x with
    | element e =>
      by_cases he : e.form = .regular
      · have h1 : classes c (.element e :: l) = clsU c e.name e.children :: classes c l := by
          simp only [classes, List.filterMap_cons, form_regular.mpr he, ite_true]
        have h2 : nnodeOf c n (.element e) = .elem e.name (clsU c e.name e.children) := by simp only [nnodeOf, he]
        rw [h1, List.map_cons, h2]
        have ih := inferTop_some inh c n l
        cases hk : clsU c e.name e.children with
        | html =>
          simp only [Markup.inferTop, List.forall_mem_cons, nsOfCls]
          split
          · rename_i h; exact h.1
          · rfl
        | svg =>
          have hc : nsOfCls .svg = .svg := rfl
          simp only [Markup.inferTop, List.forall_mem_cons]
          by_cases hr : r = .svg
          · subst hr; simpa [hc] using ih .svg
          · have h3 : ((some r == none) || (some r == some Markup.Ns.svg)) = false := by
              cases r <;> first | rfl | exact absurd rfl hr
            rw [h3, ite_eq_right (by simp), ih .html]
            refine Eq.trans ?_ (ite_eq_right (fun h => hr h.1.symm)).symm
            split <;> rfl
        | mathml =>
          have hc : nsOfCls .mathml = .mathml := rfl
          simp only [Markup.inferTop, List.forall_mem_cons]
          by_cases hr : r = .mathml
          · subst hr; simpa [hc] using ih .mathml
          · have h3 : ((some r == none) || (some r == some Markup.Ns.mathml)) = false := by
              cases r <;> first | rfl | exact absurd rfl hr
            rw [h3, ite_eq_right (by simp), ih .html]
            refine Eq.trans ?_ (ite_eq_right (fun h => hr h.1.symm)).symm
            split <;> rfl
      · have h0 : (e.form == .regular) = false := by
          cases h : e.form == .regular
          · rfl
          · exact absurd (form_regular.mp h) he
        refine skip (by simp only [classes, List.filterMap_cons, h0]; rfl) ?_
        simp only [List.map_cons, nnodeOf]
        split
        · exact absurd ‹_› he
        · rfl
        · rfl
    | _ => exact skip rfl rfl

/-- **Steps 3 to 5 of InferFragmentNamespace** (ns.root-inferred, ns.option), for every fragment. -/
theorem inferTop_top (inh : Markup.Ns) (c : ClsCtx) (n : Nat) : ∀ l : List Node,
    Top inh (classes c l) (Markup.inferTop inh none (l.map (nnodeOf c n)))
  | [] => .none rfl
  | x :: l => by
    have skip : classes c (x :: l) = classes c l → Markup.inferTop inh none ((x :: l).map (nnodeOf c n)) =
        Markup.inferTop inh none (l.map (nnodeOf c n)) →
        Top inh (classes c (x :: l)) (Markup.inferTop inh none ((x :: l).map (nnodeOf c n))) := by
      intro h1 h2; rw [h1, h2]; exact inferTop_top inh c n l
    have one : ∀ k : Markup.Cls, k ≠ .html → Top inh (k :: classes c l)
        (Markup.inferTop inh (some (nsOfCls k)) (l.map (nnodeOf c n))) := by
      intro k _
      rw [inferTop_some]
      split
      · rename_i h
        refine .all (by simp) (fun b hb => ?_)
        rcases List.mem_cons.mp hb with rfl | hb
        · rfl
        · have := h b hb
          cases b <;> cases k <;> first | rfl | cases this
      · rename_i h
        obtain ⟨b, hb, hne⟩ : ∃ b ∈ classes c l, nsOfCls b ≠ nsOfCls k :=
          Classical.byContradiction fun hx => h fun b hb => Classical.byContradiction fun hc => hx ⟨b, hb, hc⟩
        exact .mixed (List.mem_cons_self ..) (List.mem_cons_of_mem _ hb) (fun he => hne (by rw [he]))
    cases x with
    | element e =>
      by_cases he : e.form = .regular
      · have h1 : classes c (.element e :: l) = clsU c e.name e.children :: classes c l := by
          simp only [classes, List.filterMap_cons, form_regular.mpr he, ite_true]
        have h2 : nnodeOf c n (.element e) = .elem e.name (clsU c e.name e.children) := by simp only [nnodeOf, he]
        rw [h1, List.map_cons, h2]
        cases hk : clsU c e.name e.children with
        | html =>
          simp only [Markup.inferTop]
          by_cases ha : ∀ b ∈ classes c l, b = .html
          · refine .all (k := .html) (by simp) (fun b hb => ?_)
            rcases List.mem_cons.mp hb with rfl | hb
            · rfl
            · exact ha b hb
          · obtain ⟨b, hb, hne⟩ : ∃ b ∈ classes c l, b ≠ .html :=
              Classical.byContradiction fun hx => ha fun b hb => Classical.byContradiction fun hc => hx ⟨b, hb, hc⟩
            exact .mixed (List.mem_cons_self ..) (List.mem_cons_of_mem _ hb) (Ne.symm hne)
        | svg => exact one .svg (by decide)
        | mathml => exact one .mathml (by decide)
      · have h0 : (e.form == .regular) = false := by
          cases h : e.form == .regular
          · rfl
          · exact absurd (form_regular.mp h) he
        refine skip (by simp only [classes, List.filterMap_cons, h0]; rfl) ?_
        simp only [List.map_cons, nnodeOf]
        split
        · exact absurd ‹_› he
        · rfl
        · rfl
    | _ => exact skip rfl rfl

end SvelteRender.Pkg02Markup13
