/-
  Annex D.12 (SvelteElements), package "01-source-text-12": the option `fragments` (options.fragments).

  * `mkTree_plain`: the DOM calls of `fragments: "tree"` create exactly the template; `skel_plain`: every
    template of the model is one that these calls can create, so `render_tree` needs no hypothesis;
  * `mkHtml_ok`: parsing the serialization gives exactly the template, when the HTML parser keeps it as it
    is written (`tplOK`); this is `SvelteSSR.parse_serialize`;
  * `fragments_same_render`, `fragments_same_run`: a component whose templates the parser keeps renders the
    same trees with both values, and a mount with any updates makes the same calls on the same nodes.
-/
import SvelteElements.Pkg01SourceText12

namespace SvelteElements.Pkg01SourceText12

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt SvelteRender.Rows
open SvelteElements.Pkg22CustomRenderers03
open SvelteSSR (Str DNode serList parseHtml wfList wfNode lowerS Frame addKid parse_serialize)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## The creators -/

mutual
/-- A node without listeners and without the markup of an HTML tag. -/
def plainN : DN → Bool
  | .text _ | .comment _ => true
  | .element _ _ _ ls cs => ls.isEmpty && plainL cs
  | .raw _ => false
/-- `plainN` for a list. -/
def plainL : List DN → Bool
  | [] => true
  | t :: ts => plainN t && plainL ts
end

theorem exec_attrs (as : List (Str × Str)) : ∀ (fr : Frame Unit) (st : List (Frame Unit)),
    (as.map (fun a => DomOp.attr a.1 a.2)).foldl execOp (fr :: st) =
      { fr with attrs := fr.attrs ++ as } :: st := by
  induction as with
  | nil => intro fr st; simp
  | cons a as ih => intro fr st; simp [execOp, ih]

mutual
theorem exec_node : ∀ (t : DN) (fr : Frame Unit) (st : List (Frame Unit)), plainN t = true →
    (domOps t).foldl execOp (fr :: st) = { fr with kids := t :: fr.kids } :: st
  | .text d, fr, st, _ => by simp [domOps, execOp, addKid]
  | .comment d, fr, st, _ => by simp [domOps, execOp, addKid]
  | .raw _, _, _, h => by simp [plainN] at h
  | .element ns n as ls cs, fr, st, h => by
    simp only [plainN, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, h⟩ := h
    simp only [domOps, List.foldl_cons, List.foldl_append, List.foldl_nil]
    rw [show execOp (fr :: st) (.open_ ns n) = ⟨ns, n, [], []⟩ :: fr :: st from rfl, exec_attrs,
      exec_list cs _ _ h]
    simp [execOp, addKid, Frame.close]
theorem exec_list : ∀ (ts : List DN) (fr : Frame Unit) (st : List (Frame Unit)), plainL ts = true →
    (domOpsL ts).foldl execOp (fr :: st) = { fr with kids := ts.reverse ++ fr.kids } :: st
  | [], fr, st, _ => by simp [domOpsL]
  | t :: ts, fr, st, h => by
    simp only [plainL, Bool.and_eq_true] at h
    simp only [domOpsL, List.foldl_append]
    rw [exec_node t _ _ h.1, exec_list ts _ _ h.2]
    simp
end

/-- **The calls of `fragments: "tree"` create the template** (options.fragments). -/
theorem mkTree_plain (ns : Ns) (sk : List DN) (h : plainL sk = true) : mkTree ns sk = some sk := by
  unfold mkTree
  rw [exec_list sk _ _ h]
  simp

/-- **Parsing the serialized template gives the template** (options.fragments), when the parser keeps it as
    it is written. -/
theorem mkHtml_ok (ns : Ns) (sk : List DN) (h : tplOK ns sk = true) : mkHtml ns sk = some sk := by
  cases ns <;> simp only [tplOK] at h <;> simp only [mkHtml, parse_serialize _ h]

variable {V : Type} (cfg : Cfg V) (co : CompileRun)

theorem skel_plain : ∀ (n : Nat) (f : FCtx) (fns : Ns) (ns : List Node),
    plainL (skel cfg n f fns ns) = true
  | 0, _, _, _ => by simp [skel, plainL]
  | n + 1, f, fns, ns => by
    cases ns with
    | nil => simp [skel, plainL]
    | cons nd rest =>
      simp only [skel]
      split
      · simp [plainL, plainN, skel_plain n]
      · simp only [plainL, skel_plain n, Bool.and_true]
        split
        · rfl
        · split
          · simp [plainN, skel_plain n]
          · rfl
        · rfl

/-! ## The evaluation does not depend on the creator -/

/-- A creator that gives every template which `mk` gives. -/
def Extends (mk mk' : Creator) : Prop :=
  ∀ ns sk r, plainL sk = true → mk ns sk = some r → mk' ns sk = some r

/-- A step that keeps its results, followed by a continuation that keeps its results. -/
theorem mb {α β : Type} {x x' : R V α} {f f' : α → R V β} {b : β} (he : (x >>= f) = .ok b)
    (h1 : ∀ a, x = .ok a → x' = .ok a) (h2 : ∀ a, f a = .ok b → f' a = .ok b) : (x' >>= f') = .ok b := by
  obtain ⟨a, h, he⟩ := E.bind_ok he
  rw [h1 a h]; exact h2 a he

theorem parts_mono {ev ev' : Part V → R V (List (T V Unit))} (h : ∀ q t, ev q = .ok t → ev' q = .ok t) :
    ∀ (ps : List (Part V)) (ts : List (T V Unit)), evParts ev ps = .ok ts → evParts ev' ps = .ok ts
  | [], _, he => he
  | q :: qs, _, he =>
    mb he (h q) fun _ he => mb he (parts_mono h qs) fun _ he => he

theorem ev_mono {mk mk' : Creator} (hm : Extends mk mk') : ∀ n : Nat,
    (∀ (q : Part V) (ts : List (T V Unit)), evF cfg co mk n q = .ok ts → evF cfg co mk' n q = .ok ts) ∧
    (∀ (f : FCtx) (fns : Ns) (sc : EScope V) (i : Nat) (ns : List Node) (ms : List DN) (ts : List (T V Unit)),
      fill cfg co mk n f fns sc i ns ms = .ok ts → fill cfg co mk' n f fns sc i ns ms = .ok ts) ∧
    ∀ (f : FCtx) (fns : Ns) (sc : EScope V) (nd : Node) (m : DN) (ts : List (T V Unit)),
      fillNode cfg co mk n f fns sc nd m = .ok ts → fillNode cfg co mk' n f fns sc nd m = .ok ts
  | 0 => ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ h => (by cases h)⟩
  | n + 1 => by
    obtain ⟨ihF, ihR, ihN⟩ := ev_mono hm n
    refine ⟨fun q ts he => ?_, fun f fns sc i ns ms ts he => ?_, fun f fns sc nd m ts he => ?_⟩
    · simp only [evF] at he ⊢
      refine mb he (fun _ h => h) fun sc he => ?_
      split at he
      · cases he
      · rename_i made h2
        rw [hm _ _ _ (skel_plain cfg _ _ _ _) h2]
        exact ihR _ _ _ _ _ _ _ he
    · cases ns with
      | nil => cases ms <;> first | exact he | cases he
      | cons nd rest =>
        cases ms with
        | nil => cases he
        | cons m ms =>
          simp only [fill] at he ⊢
          split at he
          · rename_i hr
            rw [ite_eq_left hr]
            split at he
            · exact mb he (fun _ h => h) fun _ he => mb he (ihR _ _ _ _ _ _) fun _ he => he
            · cases he
          · rename_i hr
            rw [ite_eq_right hr]
            exact mb he (ihN _ _ _ _ _) fun _ he => mb he (ihR _ _ _ _ _ _) fun _ he => he
    · have hparts : ∀ (nd : Node) (ts : List (T V Unit)),
          (do let ps ← planO cfg co f fns sc nd
              let ts ← evParts (evF cfg co mk n) ps
              pure (ts ++ [marker cfg]) : R V _) = .ok ts →
          (do let ps ← planO cfg co f fns sc nd
              let ts ← evParts (evF cfg co mk' n) ps
              pure (ts ++ [marker cfg]) : R V _) = .ok ts :=
        fun nd ts he => mb he (fun _ h => h) fun _ he => mb he (parts_mono ihF _) fun _ he => he
      cases nd with
      | comment c => cases m <;> exact he
      | element e =>
        simp only [fillNode] at he ⊢
        split at he
        · split at he
          · exact mb he (fun _ h => h) fun _ he => mb he (fun _ h => h) fun _ he =>
              mb he (ihR _ _ _ _ _ _) fun _ he => he
          · cases he
        · split at he
          · cases he
          · rename_i hx
            rw [ite_eq_right hx]
            refine mb he (fun _ h => h) fun v he => ?_
            split at he
            · rename_i hv
              rw [ite_eq_left hv]
              split at he
              · cases he
              · exact mb he (fun _ h => h) fun _ he => mb he (ihF _) fun _ he => he
            · rename_i hv
              rw [ite_eq_right hv]; exact he
        · exact hparts _ _ he
      | htmlTag t =>
        cases m with
        | comment d => exact he
        | _ => exact hparts _ _ he
      | _ => cases m <;> exact hparts _ _ he

theorem html_extends : Extends mkChk mkHtml := by
  intro ns sk r _ h
  unfold mkChk at h
  split at h
  · rename_i hk; cases h; exact mkHtml_ok ns sk hk
  · cases h

theorem tree_extends : Extends mkChk mkTree := by
  intro ns sk r hp h
  unfold mkChk at h
  split at h
  · cases h; exact mkTree_plain ns sk hp
  · cases h

theorem id_tree : Extends mkId mkTree := by
  intro ns sk r hp h
  cases h; exact mkTree_plain ns sk hp

theorem tree_id : Extends mkTree mkId := by
  intro ns sk r hp h
  rw [mkTree_plain ns sk hp] at h; exact h

/-- **With `fragments: "tree"` the templates are created as they are written**, for every component. -/
theorem render_tree {n : Nat} {src : List Node} {sc : EScope V} {ts : List (T V Unit)} :
    render cfg co mkTree n src sc = .ok ts ↔ render cfg co mkId n src sc = .ok ts :=
  ⟨(ev_mono cfg co tree_id n).1 _ _, (ev_mono cfg co id_tree n).1 _ _⟩

/-- **The value of `fragments` does not change what a component renders** (options.fragments): when the HTML
    parser keeps the templates that the component uses (`mkChk` succeeds), both values give the same
    tree: the same nodes, namespaces, attributes and listeners. -/
theorem fragments_same_render {n : Nat} {src : List Node} {sc : EScope V} {ts : List (T V Unit)}
    (h : render cfg co mkChk n src sc = .ok ts) :
    render cfg co mkHtml n src sc = .ok ts ∧ render cfg co mkTree n src sc = .ok ts :=
  ⟨(ev_mono cfg co html_extends n).1 _ _ h, (ev_mono cfg co tree_extends n).1 _ _ h⟩

theorem renders_mono {mk mk' : Creator} (hm : Extends mk mk') (n : Nat) (src : List Node) :
    ∀ (scs : List (EScope V)) (tss : List (List (T V Unit))),
      renders cfg co mk n src scs = .ok tss → renders cfg co mk' n src scs = .ok tss
  | [], _, h => h
  | sc :: scs, tss, he => by
    exact mb he ((ev_mono cfg co hm n).1 _) fun _ he => mb he (renders_mono hm n src scs) fun _ he => he

/-- **The value of `fragments` does not change a run** (options.fragments): a mount followed by any number of
    updates makes the same calls in the same order on the same nodes (creations, texts, attributes and
    listeners, insertions, removals) and leaves the same mounted tree, with the same identities. -/
theorem fragments_same_run {n : Nat} {src : List Node} {scs : List (EScope V)} {p len : Nat}
    {r : Res V (List (T V Nat))} (h : runO cfg co mkChk n src scs p len = .ok r) :
    runO cfg co mkHtml n src scs p len = .ok r ∧ runO cfg co mkTree n src scs p len = .ok r := by
  unfold runO at h ⊢
  exact ⟨mb h (renders_mono cfg co html_extends n src scs) fun _ he => he,
    mb h (renders_mono cfg co tree_extends n src scs) fun _ he => he⟩

/-! ## Exceptions -/

/-- The result `x'` is the result `x`, unless `x` is a failure of the model (`Err.model`). -/
def Le {α : Type} (x x' : R V α) : Prop := x' = x ∨ ∃ m, x = .error (.model m)

theorem Le.rfl {α : Type} {x : R V α} : Le x x := .inl (Eq.refl _)

theorem Le.model {α : Type} {m : String} {x : R V α} : Le (throw (.model m)) x := .inr ⟨m, Eq.refl _⟩

theorem Le.bind {α β : Type} {x x' : R V α} {f f' : α → R V β} (h1 : Le x x')
    (h2 : ∀ a, Le (f a) (f' a)) : Le (x >>= f) (x' >>= f') := by
  rcases h1 with rfl | ⟨m, rfl⟩
  · cases x' with
    | ok a => exact h2 a
    | error e => exact .inl (Eq.refl _)
  · exact .inr ⟨m, Eq.refl _⟩

theorem parts_le {ev ev' : Part V → R V (List (T V Unit))} (h : ∀ q, Le (ev q) (ev' q)) :
    ∀ ps : List (Part V), Le (evParts ev ps) (evParts ev' ps)
  | [] => .rfl
  | q :: qs => (h q).bind fun _ => (parts_le h qs).bind fun _ => .rfl

theorem ev_le {mk mk' : Creator} (hm : Extends mk mk') : ∀ n : Nat,
    (∀ q : Part V, Le (evF cfg co mk n q) (evF cfg co mk' n q)) ∧
    (∀ (f : FCtx) (fns : Ns) (sc : EScope V) (i : Nat) (ns : List Node) (ms : List DN),
      Le (fill cfg co mk n f fns sc i ns ms) (fill cfg co mk' n f fns sc i ns ms)) ∧
    ∀ (f : FCtx) (fns : Ns) (sc : EScope V) (nd : Node) (m : DN),
      Le (fillNode cfg co mk n f fns sc nd m) (fillNode cfg co mk' n f fns sc nd m)
  | 0 => ⟨fun _ => .model, fun _ _ _ _ _ _ => .model, fun _ _ _ _ _ => .model⟩
  | n + 1 => by
    obtain ⟨ihF, ihR, ihN⟩ := ev_le hm n
    refine ⟨fun q => ?_, fun f fns sc i ns ms => ?_, fun f fns sc nd m => ?_⟩
    · simp only [evF]
      refine Le.rfl.bind fun sc => ?_
      cases h : mk (partNs q) (skel cfg n (q.f.below (partNs q)) (partNs q) (partNodes cfg q)) with
      | none => exact .model
      | some made =>
        rw [hm _ _ _ (skel_plain cfg _ _ _ _) h]
        exact ihR _ _ _ _ _ _
    · cases ns with
      | nil => cases ms <;> exact .rfl
      | cons nd rest =>
        cases ms with
        | nil => exact .rfl
        | cons m ms =>
          simp only [fill]
          by_cases hr : isRun nd = true
          · simp only [hr, ite_true]
            cases m <;> first
              | exact .rfl
              | exact Le.rfl.bind fun _ => (ihR _ _ _ _ _ _).bind fun _ => .rfl
          · simp only [hr, Bool.false_eq_true, ite_false]
            exact (ihN _ _ _ _ _).bind fun _ => (ihR _ _ _ _ _ _).bind fun _ => .rfl
    · have hparts : ∀ nd : Node,
          Le (do let ps ← planO cfg co f fns sc nd
                 let ts ← evParts (evF cfg co mk n) ps
                 pure (ts ++ [marker cfg]) : R V _)
             (do let ps ← planO cfg co f fns sc nd
                 let ts ← evParts (evF cfg co mk' n) ps
                 pure (ts ++ [marker cfg]) : R V _) :=
        fun nd => Le.rfl.bind fun _ => (parts_le ihF _).bind fun _ => .rfl
      cases nd with
      | comment c => cases m <;> exact .rfl
      | element e =>
        simp only [fillNode]
        cases hf : e.form with
        | regular =>
          cases m <;> first
            | exact .rfl
            | exact Le.rfl.bind fun _ => Le.rfl.bind fun _ => (ihR _ _ _ _ _ _).bind fun _ => .rfl
        | special k =>
          cases k <;> first
            | exact hparts _
            | (by_cases hx : hasXmlns e.attributes = true
               · simp only [hx, ite_true]; exact .rfl
               · simp only [hx, Bool.false_eq_true, ite_false]
                 refine Le.rfl.bind fun v => ?_
                 by_cases hv : cfg.C.truthy v = true
                 · simp only [hv, ite_true]
                   cases cfg.C.string? v with
                   | none => exact .rfl
                   | some t => exact Le.rfl.bind fun _ => (ihF _).bind fun _ => .rfl
                 · simp only [hv, Bool.false_eq_true, ite_false]; exact .rfl)
        | _ => exact hparts _
      | htmlTag t =>
        cases m <;> first | exact .rfl | exact hparts _
      | _ => cases m <;> exact hparts _

theorem renders_le {mk mk' : Creator} (hm : Extends mk mk') (n : Nat) (src : List Node) :
    ∀ scs : List (EScope V), Le (renders cfg co mk n src scs) (renders cfg co mk' n src scs)
  | [] => .rfl
  | _ :: scs => ((ev_le cfg co hm n).1 _).bind fun _ => (renders_le hm n src scs).bind fun _ => .rfl

/-! ## Any HTML parser

The hypothesis `mkChk` of the theorems above speaks about the model of the HTML parser, which covers some of
the elements of HTML. The theorems below have the HTML parser as a parameter: with the algorithm of the HTML
standard they cover every template that it gives back, for example with `p`, tables and `select`. -/

/-- `fragments: "html"` with the HTML parser `P`: from a String to the nodes of a `template` element. -/
def mkParse (P : Str → List DN) : Creator := fun ns sk =>
  match ns with
  | .html => some (P (serList sk))
  | .svg => match P (serList [DNode.element .svg SvelteSSR.svgName [] [] sk]) with
    | [.element _ _ _ _ kids] => some kids
    | _ => none
  | .mathml => match P (serList [DNode.element .mathml SvelteSSR.mathName [] [] sk]) with
    | [.element _ _ _ _ kids] => some kids
    | _ => none

theorem mkParse_model : mkParse parseHtml = mkHtml := by
  funext ns sk; cases ns <;> rfl

open Classical in
/-- The creator that gives the template itself, and nothing when the parser `P` changes it. -/
noncomputable def mkKeeps (P : Str → List DN) : Creator := fun ns sk =>
  if mkParse P ns sk = some sk then some sk else none

theorem keeps_html (P : Str → List DN) : Extends (mkKeeps P) (mkParse P) := by
  intro ns sk r _ h
  unfold mkKeeps at h
  split at h
  · rename_i hk; cases h; exact hk
  · cases h

theorem keeps_tree (P : Str → List DN) : Extends (mkKeeps P) mkTree := by
  intro ns sk r hp h
  unfold mkKeeps at h
  split at h
  · cases h; exact mkTree_plain ns sk hp
  · cases h

/-- The hypothesis about the model of the parser is a case of the one about any parser. -/
theorem chk_keeps : Extends mkChk (mkKeeps parseHtml) := by
  intro ns sk r hp h
  have h1 := html_extends ns sk r hp h
  have h2 := tree_extends ns sk r hp h
  rw [mkTree_plain ns sk hp] at h2; cases h2
  unfold mkKeeps
  rw [mkParse_model, ite_eq_left h1]

/-- **The hypothesis is necessary** (options.fragments): for any template, also of elements with directives, both
    values of `fragments` create the same nodes exactly when the HTML parser gives the template back. -/
theorem creators_agree (P : Str → List DN) (ns : Ns) {sk : List DN} (h : plainL sk = true) :
    mkParse P ns sk = mkTree ns sk ↔ mkParse P ns sk = some sk := by
  rw [mkTree_plain ns sk h]

/-- **The value of `fragments` does not change a run, for any HTML parser** (options.fragments): when the parser gives
    back the templates that the run uses, a mount with any updates has the same result for both values: the same
    calls on the same nodes and the same tree, or the same exception of the evaluation. -/
theorem fragments_any_parser (P : Str → List DN) {n : Nat} {src : List Node} {scs : List (EScope V)} {p len : Nat}
    {x : R V (Res V (List (T V Nat)))} (h : runO cfg co (mkKeeps P) n src scs p len = x)
    (hx : ∀ m, x ≠ .error (.model m)) :
    runO cfg co (mkParse P) n src scs p len = x ∧ runO cfg co mkTree n src scs p len = x := by
  have go : ∀ mk, Extends (mkKeeps P) mk → runO cfg co mk n src scs p len = x := by
    intro mk hm
    have : Le (runO cfg co (mkKeeps P) n src scs p len) (runO cfg co mk n src scs p len) :=
      (renders_le cfg co hm n src scs).bind fun _ => .rfl
    rcases this with h1 | ⟨m, h1⟩
    · exact h1.trans h
    · exact absurd (h.symm.trans h1) (hx m)
  exact ⟨go _ (keeps_html P), go _ (keeps_tree P)⟩

end SvelteElements.Pkg01SourceText12
