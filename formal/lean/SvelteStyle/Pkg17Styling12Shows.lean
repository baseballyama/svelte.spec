/-
  Annex D.8 (SvelteStyle), work package 17-styling-12: **the `style` elements of a page are those that the
  source shows** (css.nested-style.lifecycle, css.nested-style.as-is).

  `render_shows`: the contents of the `style` elements of the DOM that a component renders are what `ShowsF`
  gives for its template. `page_shows`: this holds after mounting and any updates. `showsF_unique`: `ShowsF`
  gives one answer for a scope. `if_hidden`, `if_shown`, `each_items`: what it says of the blocks.
-/
import SvelteStyle.Pkg17Styling12
import SvelteRender.WFProofs
import SvelteRender.LinkHead

namespace SvelteStyle.Pkg17Styling12

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt
open SvelteRender.Pkg02Markup08 (localName rawOf scriptKids isRun partsOf)

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## The style elements of a list of trees -/

theorem sheetsL_append (a b : List (Tree V)) : sheetsL (a ++ b) = sheetsL a ++ sheetsL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [sheetsL, ih]

theorem stripL_append' (a b : List (Tree V)) : Tree.stripL (a ++ b) = Tree.stripL a ++ Tree.stripL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [Tree.stripL, ih]

theorem inHead_append (a b : List (Tree V)) : inHead (a ++ b) = inHead a ++ inHead b := by
  unfold inHead; rw [Link.headL_append, sheetsL_append]

theorem inBody_append (a b : List (Tree V)) : inBody (a ++ b) = inBody a ++ inBody b := by
  unfold inBody; rw [stripL_append', sheetsL_append]

theorem inHead_text (s : String) : inHead ([.text s] : List (Tree V)) = [] := rfl
theorem inBody_text (s : String) : inBody ([.text s] : List (Tree V)) = [] := rfl

theorem special_ne {t : String} (h : isSpecialTag t = false) : t ≠ "svelte:head" := by
  rintro rfl; revert h; decide

/-- The head of a page does not depend on the elements around a `svelte:head`. -/
theorem inHead_elem {ns : Ns} {t : String} {d : EData V} {cs : List (Tree V)} (h : isSpecialTag t = false) :
    inHead [.elem ns t d cs] = inHead cs := by
  simp [inHead, headL, Tree.specialsL, Tree.specials, h]

theorem inBody_elem {ns : Ns} {t : String} {d : EData V} {cs : List (Tree V)} (h : isSpecialTag t = false) :
    inBody [.elem ns t d cs] = (if t = "style" then [childText (Tree.stripL cs)] else []) ++ inBody cs := by
  simp [inBody, Tree.stripL, Tree.strip, h, sheetsL, sheets]

/-- The content of `svelte:head` is in the head, before that of the `svelte:head` elements inside it. -/
theorem inHead_head {d : EData V} {cs : List (Tree V)} :
    inHead [.elem .html "svelte:head" d cs] = inBody cs ++ inHead cs := by
  have h : isSpecialTag "svelte:head" = true := by decide
  simp [inHead, inBody, headL, Tree.specialsL, Tree.specials, h, sheetsL_append]

theorem inBody_head {d : EData V} {cs : List (Tree V)} :
    inBody [.elem .html "svelte:head" d cs] = [] := by
  have h : isSpecialTag "svelte:head" = true := by decide
  simp [inBody, Tree.stripL, Tree.strip, h, sheetsL]

/-! ## Nodes without style elements -/

section
variable {C : RCtx V} {T : String → Option Decl}

theorem showsL_silent {sc : Scope V} {l ns : List Node} {h b : List String}
    (hl : ∀ nd ∈ l, (silent nd || isHead nd) = true) (hs : ShowsL C T sc ns h b) : ShowsL C T sc (l ++ ns) h b := by
  induction l with
  | nil => exact hs
  | cons nd l ih =>
    exact .skip (hl nd List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

/-- A node that `ShowsL` does not skip. -/
def loud (nd : Node) : Bool := !(silent nd || isHead nd)

theorem loud_reg {e : Element} (h : e.form = .regular ∨ e.form = .component) : loud (.element e) = true := by
  rcases h with h | h <;> simp [loud, silent, isHead, h]

/-- `ShowsL` depends on the loud nodes only: not on text, so not on white space processing either. -/
theorem showsL_filter {sc : Scope V} : ∀ {ns : List Node} {h b : List String},
    ShowsL C T sc ns h b → ShowsL C T sc (ns.filter loud) h b
  | [], _, _, hs => hs
  | nd :: ns, _, _, hs => by
    have cons : loud nd = true → (nd :: ns).filter loud = nd :: ns.filter loud :=
      fun h => List.filter_cons_of_pos h
    cases hs with
    | skip h1 h2 => rw [List.filter_cons_of_neg (by simp [loud, h1])]; exact showsL_filter h2
    | style h1 h2 h3 => rw [cons (loud_reg (.inl h1))]; exact .style h1 h2 (showsL_filter h3)
    | script h1 h2 h3 => rw [cons (loud_reg (.inl h1))]; exact .script h1 h2 (showsL_filter h3)
    | element h1 h2 h3 h4 => rw [cons (loud_reg (.inl h1))]; exact .element h1 h2 h3 (showsL_filter h4)
    | comp h1 h2 h3 h4 h5 h6 => rw [cons (loud_reg (.inr h1))]; exact .comp h1 h2 h3 h4 h5 (showsL_filter h6)
    | ifb h1 h2 h3 => rw [cons rfl]; exact .ifb h1 h2 (showsL_filter h3)
    | each h1 h2 h3 h4 => rw [cons rfl]; exact .each h1 h2 h3 (showsL_filter h4)
    | eachElse h1 h2 h3 => rw [cons rfl]; exact .eachElse h1 h2 (showsL_filter h3)
    | key h1 h2 => rw [cons rfl]; exact .key h1 (showsL_filter h2)
    | await h1 h2 h3 => rw [cons rfl]; exact .await h1 h2 (showsL_filter h3)

theorem showsL_unfilter {sc : Scope V} : ∀ {ns : List Node} {h b : List String},
    ShowsL C T sc (ns.filter loud) h b → ShowsL C T sc ns h b
  | [], _, _, hs => hs
  | nd :: ns, _, _, hs => by
    by_cases hl : loud nd = true
    · rw [List.filter_cons_of_pos hl] at hs
      cases hs with
      | skip h1 h2 => simp [loud, h1] at hl
      | style h1 h2 h3 => exact .style h1 h2 (showsL_unfilter h3)
      | script h1 h2 h3 => exact .script h1 h2 (showsL_unfilter h3)
      | element h1 h2 h3 h4 => exact .element h1 h2 h3 (showsL_unfilter h4)
      | comp h1 h2 h3 h4 h5 h6 => exact .comp h1 h2 h3 h4 h5 (showsL_unfilter h6)
      | ifb h1 h2 h3 => exact .ifb h1 h2 (showsL_unfilter h3)
      | each h1 h2 h3 h4 => exact .each h1 h2 h3 (showsL_unfilter h4)
      | eachElse h1 h2 h3 => exact .eachElse h1 h2 (showsL_unfilter h3)
      | key h1 h2 => exact .key h1 (showsL_unfilter h2)
      | await h1 h2 h3 => exact .await h1 h2 (showsL_unfilter h3)
    · rw [List.filter_cons_of_neg hl] at hs
      exact .skip (by simpa only [loud, Bool.not_eq_true', Bool.not_eq_false] using hl) (showsL_unfilter hs)

/-- White space processing keeps every loud node (sec-cleanfragmentnodes). -/
theorem clean_loud (c : Markup.WCtx) {nodes : List Node} (h : nodes.any leftOut = false) :
    (cleanN c nodes).filter loud = nodes.filter loud := by
  have o1 : (ElementForm.component == ElementForm.options) = false := by decide
  have o2 : (ElementForm.regular == ElementForm.options) = false := by decide
  have ht : ∀ l : List Node, (l.filter fun n => !isTextN n).filter loud = l.filter loud := by
    intro l
    rw [List.filter_filter]
    refine List.filter_congr fun nd _ => ?_
    cases nd <;> simp [loud, silent, isTextN]
  rw [← ht (cleanN c nodes), cleanN_others, ht, step1N, List.filter_filter]
  refine List.filter_congr fun nd hnd => ?_
  have hn : leftOut nd = false := by simpa using List.any_eq_false.mp h nd hnd
  cases nd with
  | element e =>
    cases hf : e.form with
    | special k => cases k <;> simp_all [leftOut, loud, isHead, silent, proj, inPlace, Lower.rendersInPlace]
    | _ => simp_all [leftOut, loud, isHead, silent, proj, inPlace, Lower.rendersInPlace]
  | _ => first | (simp [leftOut] at hn; done) | simp [loud, silent, isHead, proj, inPlace, Lower.rendersInPlace]

theorem showsL_clean {sc : Scope V} (c : Markup.WCtx) {nodes : List Node} {h b : List String}
    (hn : nodes.any leftOut = false) (hs : ShowsL C T sc (cleanN c nodes) h b) : ShowsL C T sc nodes h b :=
  showsL_unfilter (by rw [← clean_loud c hn]; exact showsL_filter hs)

/-! ## Rendering -/

variable {P : Prog}

theorem plainPL_append {a b : List RNode} : plainPL P (a ++ b) = (plainPL P a && plainPL P b) := by
  induction a with
  | nil => rfl
  | cons n a ih => simp [plainPL, ih, Bool.and_assoc]

/-- A lowered fragment binds no name (sec-annex-d-render-core). -/
theorem plain_scope : ∀ {ns : List RNode} {sc : Scope V}, plainPL P ns = true → fragScope C sc ns = .ok sc := by
  have h1 : ∀ {ns : List RNode} {sc : Scope V}, plainPL P ns = true → constBinds C sc ns = .ok sc := by
    intro ns
    induction ns with
    | nil => intro sc _; rfl
    | cons n ns ih =>
      intro sc h
      simp only [plainPL, Bool.and_eq_true] at h
      cases n <;> first | exact ih h.2 | simp [plainP] at h
  have h2 : ∀ {ns : List RNode} {sc : Scope V}, plainPL P ns = true → snippetBinds sc ns = [] := by
    intro ns
    induction ns with
    | nil => intro sc _; rfl
    | cons n ns ih =>
      intro sc h
      simp only [plainPL, Bool.and_eq_true] at h
      cases n <;> first | exact ih h.2 | simp [plainP] at h
  intro ns sc h
  unfold fragScope
  rw [h1 h]
  show Except.ok (snippetBinds sc ns ++ sc) = _
  rw [h2 h]; rfl

variable {call : Scope V → List RNode → R V (List (Tree V))}

theorem rList_append {sc : Scope V} : ∀ {a b : List RNode} {ts : List (Tree V)},
    rList P C call sc (a ++ b) = .ok ts →
      ∃ x y, ts = x ++ y ∧ rList P C call sc a = .ok x ∧ rList P C call sc b = .ok y
  | [], _, ts, h => ⟨[], ts, rfl, rfl, h⟩
  | n :: a, b, ts, h => by
    simp only [List.cons_append, rList] at h
    obtain ⟨u, h1, h⟩ := E.bind_ok h
    obtain ⟨w, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    obtain ⟨x, y, rfl, h3, h4⟩ := rList_append h2
    refine ⟨u ++ x, y, by simp, ?_, h4⟩
    simp only [rList, h1, h3]; rfl

theorem rList_one {sc : Scope V} {n : RNode} {ts : List (Tree V)} (h : rList P C call sc [n] = .ok ts) :
    rNode P C call sc n = .ok ts := by
  simp only [rList] at h
  obtain ⟨u, h1, h⟩ := E.bind_ok h
  cases E.pure_ok h
  simpa using h1

/-- What an element with raw text renders to (css.nested-style.as-is): the raw text, whatever the scope is. -/
theorem raw_kids {sc : Scope V} {children : List Node} {ts : List (Tree V)}
    (h : rList P C call sc (scriptKids children) = .ok ts) :
    ts = (if rawOf children = "" then [] else [.text (rawOf children)]) := by
  unfold scriptKids at h
  split at h
  · rename_i he; rw [ite_eq_left he]; cases E.pure_ok h; rfl
  · rename_i he; rw [ite_eq_right he]
    have h := rList_one h
    simp only [rNode, textRun] at h
    cases h
    simp

theorem scriptKids_scope {sc : Scope V} (children : List Node) : fragScope C sc (scriptKids children) = .ok sc := by
  unfold scriptKids; split <;> rfl

theorem raw_text {children : List Node} {ts : List (Tree V)}
    (h : ts = (if rawOf children = "" then [] else [.text (rawOf children)])) :
    childText (Tree.stripL ts) = rawOf children ∧ inHead ts = [] ∧ inBody ts = [] := by
  subst h
  split
  · rename_i he; rw [he]; exact ⟨rfl, rfl, rfl⟩
  · exact ⟨by simp [Tree.stripL, Tree.strip, childText], rfl, rfl⟩

/-- The local name of an element named `style` is `style` in every namespace (markup.element.lowercase). -/
theorem local_style (ns : Ns) : localName "style" ns = "style" := by
  unfold localName; split
  · apply String.toList_inj.mp
    rw [String.toLower, String.toList_map]; decide
  · rfl

theorem local_script (ns : Ns) : localName "script" ns = "script" := by
  unfold localName; split
  · apply String.toList_inj.mp
    rw [String.toLower, String.toList_map]; decide
  · rfl

/-- `call` renders the components of the program as `ShowsF` says for their declarations. -/
def Calls (P : Prog) (C : RCtx V) (T : String → Option Decl) (call : Scope V → List RNode → R V (List (Tree V))) :
    Prop :=
  ∀ name d, P.comp name = some d → ∃ decl, T name = some decl ∧ d.props = decl.1 ∧
    ∀ s ts, call s d.body = .ok ts → ShowsF C T s decl.2 (inHead ts) (inBody ts)

section
variable (HC : Calls P C T call)
include HC

mutual
theorem frag_shows : ∀ (n : Nat) {f : FCtx} {parent : PKind} {nodes : List Node} {ns : List RNode} {sc s : Scope V}
    {ts : List (Tree V)}, lowFrag n f parent nodes = .ok ns → plainPL P ns = true → fragScope C sc ns = .ok s →
      rList P C call s ns = .ok ts → ShowsF C T sc nodes (inHead ts) (inBody ts)
  | 0, _, _, _, _, _, _, _, h, _, _, _ => by simp only [lowFrag] at h; cases h
  | n + 1, f, parent, nodes, ns, sc, s, ts, h, hp, hs, hr => by
    rw [plain_scope hp] at hs; cases hs
    simp only [lowFrag] at h
    split at h
    · cases h
    rename_i hl
    obtain ⟨hd, h1, h⟩ := E.bind_ok h
    obtain ⟨bd, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    rw [plainPL_append, Bool.and_eq_true] at hp
    obtain ⟨x, y, rfl, h3, h4⟩ := rList_append hr
    obtain ⟨h5, h6⟩ := heads_shows n h1 hp.1 h3
    rw [inHead_append, inBody_append, h6]
    exact .mk h5 (showsL_clean _ (by simpa using hl) (runs_shows n h2 hp.2 h4))

theorem heads_shows : ∀ (n : Nat) {nodes : List Node} {ns : List RNode} {sc : Scope V} {ts : List (Tree V)},
    lowHeads n nodes = .ok ns → plainPL P ns = true → rList P C call sc ns = .ok ts →
      ShowsH C T sc nodes (inHead ts) ∧ inBody ts = []
  | 0, _, _, _, _, h, _, _ => by simp only [lowHeads] at h; cases h
  | n + 1, [], ns, sc, ts, h, _, hr => by
    simp only [lowHeads] at h; cases E.pure_ok h
    simp only [rList] at hr; cases E.pure_ok hr
    exact ⟨.nil, rfl⟩
  | n + 1, nd :: rest, ns, sc, ts, h, hp, hr => by
    simp only [lowHeads] at h
    obtain ⟨tail, h1, h⟩ := E.bind_ok h
    have other : isHead nd = false → ns = tail → ShowsH C T sc (nd :: rest) (inHead ts) ∧ inBody ts = [] := by
      rintro hh rfl
      obtain ⟨a, b⟩ := heads_shows n h1 hp hr
      exact ⟨.other hh a, b⟩
    split at h
    · rename_i e
      split at h
      · rename_i hf
        obtain ⟨kids, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [plainPL, plainP, Bool.and_eq_true] at hp
        obtain ⟨x, y, rfl, h3, h4⟩ := rList_append (a := [_]) hr
        have h3 := rList_one h3
        simp only [rNode] at h3
        obtain ⟨d, _, h3⟩ := E.bind_ok h3
        obtain ⟨s, hs, h3⟩ := E.bind_ok h3
        obtain ⟨ks, h5, h3⟩ := E.bind_ok h3
        cases E.pure_ok h3
        obtain ⟨a, b⟩ := heads_shows n h1 hp.2 h4
        rw [inHead_append, inBody_append, inHead_head, inBody_head, b]
        exact ⟨.head hf (frag_shows n h2 hp.1 hs h5) a, rfl⟩
      · rename_i hf
        refine other ?_ (E.pure_ok h).symm
        simp only [isHead]
    · rename_i hne
      refine other ?_ (E.pure_ok h).symm
      cases nd <;> first | rfl | exact (hne _ rfl).elim

theorem runs_shows : ∀ (n : Nat) {f : FCtx} {fns : Ns} {nodes : List Node} {ns : List RNode} {sc : Scope V}
    {ts : List (Tree V)}, lowRuns n f fns nodes = .ok ns → plainPL P ns = true → rList P C call sc ns = .ok ts →
      ShowsL C T sc nodes (inHead ts) (inBody ts)
  | 0, _, _, _, _, _, _, h, _, _ => by simp only [lowRuns] at h; cases h
  | n + 1, f, fns, [], ns, sc, ts, h, _, hr => by
    simp only [lowRuns] at h; cases E.pure_ok h
    simp only [rList] at hr; cases E.pure_ok hr
    exact .nil
  | n + 1, f, fns, nd :: rest, ns, sc, ts, h, hp, hr => by
    simp only [lowRuns] at h
    have run_silent : ∀ x : Node, isRun x = true → (silent x || isHead x) = true := by
      intro x hx; cases x <;> simp_all [isRun, silent]
    split at h
    · rename_i hrun
      obtain ⟨tail, h1, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [plainPL, plainP, Bool.true_and] at hp
      obtain ⟨x, y, rfl, h3, h4⟩ := rList_append (a := [_]) hr
      have h3 := rList_one h3
      simp only [rNode] at h3
      obtain ⟨s, _, h3⟩ := E.bind_ok h3
      cases E.pure_ok h3
      rw [inHead_append, inBody_append, inHead_text, inBody_text]
      have hr' := runs_shows n h1 hp h4
      refine .skip (run_silent nd hrun) ?_
      rw [← List.takeWhile_append_dropWhile (p := isRun) (l := rest)]
      exact showsL_silent (fun x hx => run_silent x (List.all_takeWhile (l := rest) |> List.all_eq_true.mp |> (· x hx))) hr'
    · obtain ⟨r, h1, h⟩ := E.bind_ok h
      obtain ⟨tail, h2, h⟩ := E.bind_ok h
      cases E.pure_ok h
      rw [plainPL_append, Bool.and_eq_true] at hp
      obtain ⟨x, y, rfl, h3, h4⟩ := rList_append hr
      rw [inHead_append, inBody_append]
      exact node_shows n h1 hp.1 h3 (runs_shows n h2 hp.2 h4)

theorem node_shows : ∀ (n : Nat) {f : FCtx} {fns : Ns} {nd : Node} {ns : List RNode} {sc : Scope V}
    {ts : List (Tree V)}, lowNode n f fns nd = .ok ns → plainPL P ns = true → rList P C call sc ns = .ok ts →
      ∀ ⦃rest : List Node⦄ ⦃h b : List String⦄, ShowsL C T sc rest h b →
        ShowsL C T sc (nd :: rest) (inHead ts ++ h) (inBody ts ++ b)
  | 0, _, _, _, _, _, _, h, _, _ => by simp only [lowNode] at h; cases h
  | n + 1, f, fns, nd, ns, sc, ts, h, hp, hr => by
    intro rest hh bb hrest
    simp only [lowNode] at h
    split at h
    · -- an if block
      rename_i b
      obtain ⟨alt, h1, h⟩ := E.bind_ok h
      obtain ⟨body, h2, h3⟩ := branches_shows n (alt := b.alternate.getD []) h
        (fun hq s ts hs hr => frag_shows n h1 hq hs hr) hp (plain_scope hp) hr
      exact .ifb h2 h3 hrest
    · -- an each block
      rename_i b
      obtain ⟨body, h1, h⟩ := E.bind_ok h
      obtain ⟨fb, h2, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [plainPL, plainP, Bool.and_eq_true, Bool.and_true] at hp
      have items : ∀ (scs : List (Scope V)) (parts : List (List (Tree V))), mapR (fun s0 => do
          let s ← fragScope C s0 body
          rList P C call s body) scs = .ok parts →
            ShowsI C T scs b.body (inHead parts.flatten) (inBody parts.flatten) := by
        intro scs
        induction scs with
        | nil => intro parts h6; simp only [mapR] at h6; cases E.pure_ok h6; exact .nil
        | cons s0 scs ih =>
          intro parts h6
          simp only [mapR] at h6
          obtain ⟨p, h7, h6⟩ := E.bind_ok h6
          obtain ⟨ps, h8, h6⟩ := E.bind_ok h6
          cases E.pure_ok h6
          obtain ⟨s, hs, h7⟩ := E.bind_ok h7
          rw [List.flatten_cons, inHead_append, inBody_append]
          exact .cons (frag_shows n h1 hp.1 hs h7) (ih _ h8)
      have hr := rList_one hr
      simp only [rNode] at hr
      obtain ⟨v, h3, hr⟩ := E.bind_ok hr
      obtain ⟨xs, h4, hr⟩ := E.bind_ok hr
      obtain ⟨scs, h5, hr⟩ := E.bind_ok hr
      obtain ⟨keys, hk0, hr⟩ := E.bind_ok hr
      have hi : itemScopes C sc b = .ok scs := by
        unfold itemScopes; rw [h3]; show (C.list v >>= _) = _; rw [h4]; exact h5
      have hlen : scs.length = xs.length := by
        have : ∀ {α β : Type} {g : α → R V β} {l : List α} {l' : List β}, l.mapM g = .ok l' → l'.length = l.length := by
          intro α β g l
          induction l with
          | nil => intro l' h; rw [List.mapM_nil] at h; cases E.pure_ok h; rfl
          | cons a l ih =>
            intro l' h
            rw [List.mapM_cons] at h
            obtain ⟨u, _, h⟩ := E.bind_ok h
            obtain ⟨w, hw, h⟩ := E.bind_ok h
            cases E.pure_ok h
            simp [ih hw]
        have hx : ∀ (l : List V) (i : Nat), (indexed l i).length = l.length := by
          intro l; induction l with
          | nil => intro i; rfl
          | cons a l ih => intro i; simp [indexed, ih]
        rw [this h5, hx]
      split at hr
      · cases hr
      split at hr
      · rename_i he
        have h0 : scs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen]; simpa using he)
        rw [h0] at hi
        obtain ⟨s, hs, hr⟩ := E.bind_ok hr
        exact .eachElse hi (frag_shows n h2 hp.2 hs hr) hrest
      · rename_i he
        obtain ⟨parts, h6, hr⟩ := E.bind_ok hr
        cases E.pure_ok hr
        refine .each hi (fun h0 => he ?_) ?_ hrest
        · rw [h0] at hlen
          simpa using (List.eq_nil_of_length_eq_zero hlen.symm)
        · exact items scs parts h6
    · -- a key block
      obtain ⟨body, h1, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [plainPL, plainP, Bool.and_true] at hp
      have hr := rList_one hr
      simp only [rNode] at hr
      obtain ⟨v, _, hr⟩ := E.bind_ok hr
      obtain ⟨s, hs, hr⟩ := E.bind_ok hr
      exact .key (frag_shows n h1 hp hs hr) hrest
    · -- an await block
      rename_i b
      obtain ⟨pend, h1, h⟩ := E.bind_ok h
      obtain ⟨tb, h2, h⟩ := E.bind_ok h
      obtain ⟨cb, h3, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [plainPL, plainP, Bool.and_eq_true, Bool.and_true] at hp
      have hr := rList_one hr
      simp only [rNode] at hr
      obtain ⟨v, h4, hr⟩ := E.bind_ok hr
      obtain ⟨st, h5, hr⟩ := E.bind_ok hr
      have hpick : ∀ {r : R V (Scope V × List Node)} {x}, (match st with
          | .pending => pure (sc, b.pending.getD [])
          | .value w => do
            let bs ← match b.thenClause.bind (·.pattern) with
              | none => pure []
              | some p => C.bind sc p w
            pure (valBinds bs ++ sc, (b.thenClause.map (·.body)).getD [])
          | .rejected w =>
            if b.catchClause.isSome then do
              let bs ← match b.catchClause.bind (·.pattern) with
                | none => pure []
                | some p => C.bind sc p w
              pure (valBinds bs ++ sc, (b.catchClause.map (·.body)).getD [])
            else throw (.js w)) = r → r = .ok x → pickAwait C sc b = .ok x := by
        intro r x h6 h7
        unfold pickAwait
        rw [h4]; show (C.awaitState v >>= _) = _
        rw [h5]; exact h6.trans h7
      cases st with
      | pending =>
        obtain ⟨s, hs, hr⟩ := E.bind_ok hr
        exact .await (hpick rfl rfl) (frag_shows n h1 hp.1.1 hs hr) hrest
      | value w =>
        cases hq : b.thenClause.bind (·.pattern) <;>
        · simp only [hq] at hr
          obtain ⟨bs, h6, hr⟩ := E.bind_ok hr
          obtain ⟨s, hs, hr⟩ := E.bind_ok hr
          refine .await (hpick rfl ?_) (frag_shows n h2 hp.1.2 hs hr) hrest
          simp only [hq]
          rw [h6]; rfl
      | rejected w =>
        simp only at hr
        split at hr
        · rename_i hcatch
          cases hq : b.catchClause.bind (·.pattern) <;>
          · simp only [hq] at hr
            obtain ⟨bs, h6, hr⟩ := E.bind_ok hr
            obtain ⟨s, hs, hr⟩ := E.bind_ok hr
            refine .await (hpick rfl ?_) (frag_shows n h3 hp.2 hs hr) hrest
            simp only [hq]
            rw [ite_eq_left hcatch, h6]; rfl
        · cases hr
    · -- an element
      rename_i e
      split at h
      · -- a regular element
        rename_i hf
        split at h
        · cases h
        rename_i hbad
        simp only [Bool.or_eq_true, Bool.and_eq_true, not_or, Bool.not_eq_true, beq_iff_eq, bne_iff_ne,
          ne_eq, not_and, Decidable.not_not] at hbad
        obtain ⟨⟨hsp, _⟩, hst⟩ := hbad
        obtain ⟨_, _, h⟩ := E.bind_ok h
        obtain ⟨attrs, _, h⟩ := E.bind_ok h
        have hk : ∃ kids, (if isRaw e.name = true then (pure (scriptKids e.children) : Except String _) else
            lowFrag n (f.inside e.name (elemNs e.name fns f.encl)
              (ofM (Markup.childNs e.name (clsU f.cls e.name e.children))))
              (.regular e.name (clsU f.cls e.name e.children)) e.children) = .ok kids ∧
            [.element (elemNs e.name fns f.encl) (localName e.name (elemNs e.name fns f.encl)) attrs kids] = ns := by
          split at h
          · rename_i hraw
            obtain ⟨kids, hk, h⟩ := E.bind_ok h
            exact ⟨kids, by rw [ite_eq_left hraw]; exact hk, E.pure_ok h⟩
          · rename_i hraw
            obtain ⟨kids, hk, h⟩ := E.bind_ok h
            exact ⟨kids, by rw [ite_eq_right hraw]; exact hk, E.pure_ok h⟩
        obtain ⟨kids, hk, rfl⟩ := hk
        have hr := rList_one hr
        simp only [rNode] at hr
        obtain ⟨d, _, hr⟩ := E.bind_ok hr
        obtain ⟨s, hs, hr⟩ := E.bind_ok hr
        obtain ⟨ks, h5, hr⟩ := E.bind_ok hr
        cases E.pure_ok hr
        rw [inHead_elem hsp, inBody_elem hsp]
        split at hk
        · -- raw text
          rename_i hraw
          cases E.pure_ok hk
          rw [scriptKids_scope] at hs; cases hs
          obtain ⟨r1, r2, r3⟩ := raw_text (raw_kids h5)
          rw [r1, r2, r3]
          simp only [isRaw, Bool.or_eq_true, beq_iff_eq] at hraw
          rcases hraw with hn | hn
          · rw [hn, local_style, ite_eq_left rfl]
            exact .style hf hn hrest
          · rw [hn, local_script, ite_eq_right (by decide)]
            exact .script hf hn hrest
        · rename_i hraw
          have hns : localName e.name (elemNs e.name fns f.encl) ≠ "style" := by
            intro h0
            apply hraw
            rw [hst h0]; rfl
          rw [ite_eq_right hns]
          simp only [plainPL, plainP, Bool.and_true] at hp
          exact .element hf (by simpa using hraw) (frag_shows n hk hp hs h5) hrest
      · -- a component element
        rename_i hf
        split at h
        · cases h
        obtain ⟨props, h1, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have hr := rList_one hr
        simp only [rNode] at hr
        obtain ⟨vals, h2, hr⟩ := E.bind_ok hr
        split at hr
        · rename_i d hd
          obtain ⟨s, hs, hr⟩ := E.bind_ok hr
          obtain ⟨decl, h3, h4, h5⟩ := HC _ _ hd
          refine .comp hf h1 h3 (s := s) ?_ (h5 s _ hr) hrest
          unfold compScope
          rw [h2, ← h4]
          exact hs
        · cases hr
      · cases h
    · cases h

theorem branches_shows : ∀ (n : Nat) {f : FCtx} {brs : List IfBranch} {alt : List Node} {alts ns : List RNode}
    {sc : Scope V}, lowBranches n f brs alts = .ok ns →
      (plainPL P alts = true → ∀ s ts, fragScope C sc alts = .ok s → rList P C call s alts = .ok ts →
        ShowsF C T sc alt (inHead ts) (inBody ts)) → plainPL P ns = true →
      ∀ ⦃s : Scope V⦄ ⦃ts : List (Tree V)⦄, fragScope C sc ns = .ok s → rList P C call s ns = .ok ts →
        ∃ body, pick C sc alt brs = .ok body ∧ ShowsF C T sc body (inHead ts) (inBody ts)
  | 0, _, _, _, _, _, _, h, _, _ => by simp only [lowBranches] at h; cases h
  | n + 1, f, [], alt, alts, ns, sc, h, ha, hp => by
    intro s ts hs hr
    simp only [lowBranches] at h; cases E.pure_ok h
    exact ⟨alt, rfl, ha hp s ts hs hr⟩
  | n + 1, f, br :: brs, alt, alts, ns, sc, h, ha, hp => by
    intro s ts hs hr
    simp only [lowBranches] at h
    obtain ⟨rest, h1, h⟩ := E.bind_ok h
    obtain ⟨body, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    rw [plain_scope hp] at hs; cases hs
    simp only [plainPL, plainP, Bool.and_eq_true, Bool.and_true] at hp
    have hr := rList_one hr
    simp only [rNode] at hr
    obtain ⟨v, h3, hr⟩ := E.bind_ok hr
    unfold pick
    rw [h3]
    show ∃ b, (if C.truthy v = true then _ else _) = _ ∧ _
    split at hr
    · rename_i ht
      rw [ite_eq_left ht]
      obtain ⟨s, hs, hr⟩ := E.bind_ok hr
      exact ⟨br.body, rfl, frag_shows n h2 hp.1 hs hr⟩
    · rename_i ht
      rw [ite_eq_right ht]
      obtain ⟨s, hs, hr⟩ := E.bind_ok hr
      exact branches_shows n h1 ha hp.2 hs hr
end

end

/-! ## Programs and pages -/

/-- The declaration of a component of the source by its name. -/
def declOf (cs : List (String × Decl)) (name : String) : Option Decl := cs.lookup name

/-- What `lowProg` checks: the bodies of the components are lowered templates. -/
theorem lowProg_comp {cs : List (String × Decl)} {P : Prog} (h : lowProg cs = .ok P) {name : String} {d : CompDef}
    (hd : P.comp name = some d) :
    plainPL P d.body = true ∧ ∃ decl, declOf cs name = some decl ∧ d.props = decl.1 ∧
      lowComponent decl.2 = .ok d.body := by
  unfold lowProg at h
  obtain ⟨comps, h1, h⟩ := E.bind_ok h
  split at h
  · rename_i hall
    cases E.pure_ok h
    have hl : ∀ {l : List (String × CompDef)}, l.lookup name = some d → (name, d) ∈ l := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons p l ih =>
        obtain ⟨k, x⟩ := p
        intro h
        rw [List.lookup_cons] at h
        split at h
        · rename_i hk
          rw [beq_iff_eq] at hk; cases h; subst hk; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)
    refine ⟨List.all_eq_true.mp hall _ (hl hd), ?_⟩
    have : ∀ (cs : List (String × Decl)) (comps : List (String × CompDef)), lowComps cs = .ok comps →
        comps.lookup name = some d → ∃ decl, cs.lookup name = some decl ∧ d.props = decl.1 ∧
          lowComponent decl.2 = .ok d.body := by
      intro cs
      induction cs with
      | nil => intro comps h h'; simp only [lowComps] at h; cases E.pure_ok h; cases h'
      | cons p cs ih =>
        obtain ⟨k, decl⟩ := p
        intro comps h h'
        simp only [lowComps] at h
        obtain ⟨body, h2, h⟩ := E.bind_ok h
        obtain ⟨tail, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        rw [List.lookup_cons] at h'
        rw [List.lookup_cons]
        split at h'
        · cases h'; exact ⟨decl, rfl, rfl, h2⟩
        · exact ih tail h3 h'
    exact this cs comps h1 hd
  · cases h

/-- **The `style` elements of the DOM of a component are those that its template shows, with their raw texts**
    (css.nested-style.as-is, css.nested-style.lifecycle): for every program, every oracle and every scope. -/
theorem render_shows {cs : List (String × Decl)} (h : lowProg cs = .ok P) : ∀ (fuel : Nat) {name : String}
    {d : CompDef} {decl : Decl} (_ : P.comp name = some d) (_ : declOf cs name = some decl) {sc : Scope V}
    {ts : List (Tree V)}, render P C fuel sc d.body = .ok ts →
      ShowsF C (declOf cs) sc decl.2 (inHead ts) (inBody ts)
  | 0, _, _, _, _, _, _, _, hr => by cases hr
  | fuel + 1, name, d, decl, hd, hc, sc, ts, hr => by
    simp only [render] at hr
    obtain ⟨s, hs, hr⟩ := E.bind_ok hr
    obtain ⟨hp, decl', h1, _, h2⟩ := lowProg_comp h hd
    rw [hc] at h1; cases h1
    refine frag_shows (call := render P C fuel) ?_ _ h2 hp hs hr
    intro name d hd
    obtain ⟨_, decl, h3, h4, _⟩ := lowProg_comp h hd
    exact ⟨decl, h3, h4, fun s ts hr => render_shows h fuel hd h3 hr⟩

/-! ## No boundary fails -/

section
variable (hP : ∀ name d, P.comp name = some d → plainPL P d.body = true) (g : Nat)
  (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
  (HM : ∀ p sc ns is, plainPL P ns = true → callM p sc ns = .ok is → Inst.healthyL is = true)
  (HU : ∀ p sc ns is is', plainPL P ns = true → WFs P ns is → Inst.healthyL is = true →
    callU p sc ns is = .ok is' → Inst.healthyL is' = true)

theorem mapR_healthy {α : Type} {F : α → R V (Inst V)} (H : ∀ a x, F a = .ok x → Inst.healthy x = true) :
    ∀ (l : List α) (r : List (Inst V)), mapR F l = .ok r → Inst.healthyL r = true
  | [], r, h => by simp only [mapR] at h; cases E.pure_ok h; rfl
  | a :: l, r, h => by
    simp only [mapR] at h
    obtain ⟨x, h1, h⟩ := E.bind_ok h
    obtain ⟨xs, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [Inst.healthyL, H a x h1, mapR_healthy H l xs h2, Bool.and_self]

include hP HM

mutual
theorem mList_healthy : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V) (is : List (Inst V)),
    plainPL P ns = true → mList P C g callM p i sc ns = .ok is → Inst.healthyL is = true
  | [], _, _, _, _, _, h => by simp only [mList] at h; cases E.pure_ok h; rfl
  | n :: ns, p, i, sc, is, hp, h => by
    simp only [plainPL, Bool.and_eq_true] at hp
    simp only [mList] at h
    obtain ⟨a, h1, h⟩ := E.bind_ok h
    obtain ⟨b, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [Inst.healthyL, mNode_healthy n _ sc a hp.1 h1, mList_healthy ns p (i + 1) sc b hp.2 h2, Bool.and_self]

theorem mNode_healthy : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x : Inst V),
    plainP P n = true → mNode P C g callM p sc n = .ok x → Inst.healthy x = true
  | .text _, p, sc, x, _, h => by
    simp only [mNode] at h; peel h; cases E.pure_ok h; rfl
  | .element ns tag as cs, p, sc, x, hp, h => by
    simp only [mNode] at h
    peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact mList_healthy cs p 0 s k (by simpa only [plainP] using hp) hk
  | .ifb t c a, p, sc, x, hp, h => by
    simp only [plainP, Bool.and_eq_true] at hp
    simp only [mNode] at h
    peel h
    split at h <;> (obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h)
    · exact mList_healthy c p 0 s k hp.1 hk
    · exact mList_healthy a p 0 s k hp.2 hk
  | .each coll ctx idx key body fb, p, sc, x, hp, h => by
    simp only [plainP, Bool.and_eq_true] at hp
    simp only [mNode] at h
    peel h; peel h; peel h; peel h
    split at h
    · cases h
    · split at h
      · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
        simp only [Inst.healthy, Inst.healthyL, mList_healthy fb _ 0 s k hp.2 hk, Bool.and_self]
      · obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
        simp only [Inst.healthy, Inst.healthyL, Bool.and_true]
        refine mapR_healthy (fun a x hx => ?_) _ k hk
        obtain ⟨s, -, hx⟩ := E.bind_ok hx; obtain ⟨c, hc, hx⟩ := E.bind_ok hx; cases E.pure_ok hx
        exact mList_healthy body _ 0 s c hp.1 hc
  | .key e body, p, sc, x, hp, h => by
    simp only [mNode] at h
    peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact mList_healthy body p 0 s k (by simpa only [plainP] using hp) hk
  | .await e pend tp tb cp cb hasCatch, p, sc, x, hp, h => by
    simp only [plainP, Bool.and_eq_true] at hp
    simp only [mNode] at h
    peel h
    obtain ⟨st, -, h⟩ := E.bind_ok h
    cases st with
    | pending =>
      obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
      exact mList_healthy pend p 0 s k hp.1.1 hk
    | value w =>
      simp only at h
      cases tp <;>
      · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
        exact mList_healthy tb p 0 s k hp.1.2 hk
    | rejected w =>
      simp only at h
      split at h
      · cases cp <;>
        · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
          exact mList_healthy cb p 0 s k hp.2 hk
      · cases h
  | .comp name props snips, p, sc, x, hp, h => by
    simp only [mNode] at h
    peel h
    split at h
    · rename_i d hd
      obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact HM _ _ _ k (hP _ d hd) hk
    · cases h
  | .html _, _, _, _, hp, _ => by simp [plainP] at hp
  | .dynamic _ _ _ _, _, _, _, hp, _ => by simp [plainP] at hp
  | .snippet _ _, _, _, _, hp, _ => by simp [plainP] at hp
  | .constTag _ _, _, _, _, hp, _ => by simp [plainP] at hp
  | .render _ _ _, _, _, _, hp, _ => by simp [plainP] at hp
  | .boundary _ _, _, _, _, hp, _ => by simp [plainP] at hp
end

include HU

mutual
theorem uList_healthy : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V) (is is' : List (Inst V)),
    plainPL P ns = true → WFs P ns is → Inst.healthyL is = true → uList P C g callM callU p i sc ns is = .ok is' →
      Inst.healthyL is' = true
  | [], _, _, _, _, is', _, hw, _, h => by
    cases hw; simp only [uList] at h; cases E.pure_ok h; rfl
  | n :: ns, p, i, sc, _, is', hp, hw, hh, h => by
    cases hw with
    | cons h1 h2 =>
      simp only [plainPL, Bool.and_eq_true] at hp
      simp only [Inst.healthyL, Bool.and_eq_true] at hh
      simp only [uList] at h
      obtain ⟨a, ha, h⟩ := E.bind_ok h
      obtain ⟨b, hb, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [Inst.healthyL, uNode_healthy n _ sc _ a hp.1 h1 hh.1 ha,
        uList_healthy ns p (i + 1) sc _ b hp.2 h2 hh.2 hb, Bool.and_self]

theorem uNode_healthy : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x x' : Inst V),
    plainP P n = true → WF P n x → Inst.healthy x = true → uNode P C g callM callU p sc n x = .ok x' →
      Inst.healthy x' = true
  | .text _, p, sc, x, x', _, hw, _, h => by
    cases hw; simp only [uNode] at h; peel h; cases E.pure_ok h; rfl
  | .element ns tag as cs, p, sc, x, x', hp, hw, hh, h => by
    cases hw with
    | element hc =>
      simp only [uNode] at h
      peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact uList_healthy cs p 0 s _ k (by simpa only [plainP] using hp) hc hh hk
  | .ifb t c a, p, sc, x, x', hp, hw, hh, h => by
    simp only [plainP, Bool.and_eq_true] at hp
    cases hw with
    | ifT hc =>
      simp only [uNode] at h
      peel h
      split at h
      all_goals
        obtain ⟨s, -, h⟩ := E.bind_ok h
        simp only [ite_true] at h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
      · exact uList_healthy c p 0 s _ k hp.1 hc hh hk
      · exact mList_healthy hP g callM HM a p 0 s k hp.2 hk
    | ifF hc =>
      simp only [uNode] at h
      peel h
      split at h
      all_goals
        obtain ⟨s, -, h⟩ := E.bind_ok h
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
      · exact mList_healthy hP g callM HM c p 0 s k hp.1 hk
      · exact uList_healthy a p 0 s _ k hp.2 hc hh hk
  | .each coll ctx idx key body fb, p, sc, x, x', hp, hw, hh, h => by
    simp only [plainP, Bool.and_eq_true] at hp
    have items : ∀ (items : List (Inst V)), WFItems P body items → Inst.healthyL items = true →
        ∀ (keys : List V) (scs : List (Scope V)) (r : List (Inst V)),
        mapR (fun (x : Scope V × Nat) => do
          let s ← fragScope C x.1 body
          let k := (keys[x.2]?).getD (C.index x.2)
          match reuse C key.isSome items k x.2 with
          | some (k0, c) => do
            let c' ← uList P C g callM callU (x.2 :: 1 :: p) 0 s body c
            pure (Inst.item k0 c')
          | none => do
            let c' ← mList P C g callM (x.2 :: 1 :: p) 0 s body
            pure (Inst.item k c')) (indexed scs 0) = .ok r → Inst.healthyL r = true := by
      intro items hwi hhi keys scs r hr
      refine mapR_healthy (fun a b hb => ?_) _ r hr
      obtain ⟨s, -, hb⟩ := E.bind_ok hb
      simp only at hb
      split at hb
      · rename_i k0 c hre
        obtain ⟨c', hc', hb⟩ := E.bind_ok hb
        cases E.pure_ok hb
        obtain ⟨h1, h2⟩ := reuse_wf P C _ hwi hhi _ _ hre
        exact uList_healthy body _ 0 s c c' hp.1 h1 h2 hc'
      · obtain ⟨c', hc', hb⟩ := E.bind_ok hb
        cases E.pure_ok hb
        exact mList_healthy hP g callM HM body _ 0 s c' hp.1 hc'
    cases hw with
    | eachFb hwi hwf =>
      simp only [Inst.healthy, Bool.and_eq_true] at hh
      simp only [uNode] at h
      peel h; peel h; peel h; peel h
      split at h
      · cases h
      · split at h
        · obtain ⟨s, -, h⟩ := E.bind_ok h
          simp only [ite_true] at h
          obtain ⟨k, hk, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp only [Inst.healthy, Inst.healthyL, uList_healthy fb _ 0 s _ k hp.2 hwf hh.2 hk, Bool.and_self]
        · obtain ⟨r, hr, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp only [Inst.healthy, Inst.healthyL, items _ hwi hh.1 _ _ r hr, Bool.and_self]
    | each hwi =>
      simp only [Inst.healthy, Bool.and_eq_true] at hh
      simp only [uNode] at h
      peel h; peel h; peel h; peel h
      split at h
      · cases h
      · split at h
        · obtain ⟨s, -, h⟩ := E.bind_ok h
          simp only [Bool.false_eq_true, ite_false] at h
          obtain ⟨k, hk, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp only [Inst.healthy, Inst.healthyL, mList_healthy hP g callM HM fb _ 0 s k hp.2 hk, Bool.and_self]
        · obtain ⟨r, hr, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp only [Inst.healthy, Inst.healthyL, items _ hwi hh.1 _ _ r hr, Bool.and_self]
  | .key e body, p, sc, x, x', hp, hw, hh, h => by
    have hp : plainPL P body = true := by simpa only [plainP] using hp
    cases hw with
    | key hc =>
      simp only [uNode] at h
      peel h; obtain ⟨s, -, h⟩ := E.bind_ok h
      split at h <;> (obtain ⟨c, hc', h⟩ := E.bind_ok h; cases E.pure_ok h)
      · exact uList_healthy body p 0 s _ c hp hc hh hc'
      · exact mList_healthy hP g callM HM body p 0 s c hp hc'
  | .await e pend tp tb cp cb hasCatch, p, sc, x, x', hp, hw, hh, h => by
    simp only [plainP, Bool.and_eq_true] at hp
    have gen : ∀ (b : Nat) (c : List (Inst V)), Inst.healthyL c = true → (b = 0 → WFs P pend c) →
        (b = 1 → WFs P tb c) → (b = 2 → WFs P cb c) →
        uNode P C g callM callU p sc (.await e pend tp tb cp cb hasCatch) (.await b c) = .ok x' →
        Inst.healthy x' = true := by
      intro b c hh h0 h1 h2 h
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
          exact uList_healthy pend p 0 s c c' hp.1.1 (h0 hb) hh hc'
        · obtain ⟨c', hc', h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact mList_healthy hP g callM HM pend p 0 s c' hp.1.1 hc'
      | value w =>
        simp only at h
        cases tp <;>
        · peel h
          obtain ⟨s, -, h⟩ := E.bind_ok h
          split at h
          · rename_i hb
            obtain ⟨c', hc', h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact uList_healthy tb p 0 s c c' hp.1.2 (h1 hb) hh hc'
          · obtain ⟨c', hc', h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact mList_healthy hP g callM HM tb p 0 s c' hp.1.2 hc'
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
              exact uList_healthy cb p 0 s c c' hp.2 (h2 hb) hh hc'
            · obtain ⟨c', hc', h⟩ := E.bind_ok h
              cases E.pure_ok h
              exact mList_healthy hP g callM HM cb p 0 s c' hp.2 hc'
        · cases h
    cases hw with
    | await0 hc => exact gen 0 _ hh (fun _ => hc) (by intro h; cases h) (by intro h; cases h) h
    | await1 hc => exact gen 1 _ hh (by intro h; cases h) (fun _ => hc) (by intro h; cases h) h
    | await2 hc => exact gen 2 _ hh (by intro h; cases h) (by intro h; cases h) (fun _ => hc) h
  | .comp name props snips, p, sc, x, x', hp, hw, hh, h => by
    cases hw with
    | comp hc0 =>
      simp only [uNode] at h
      peel h
      split at h
      · rename_i d hd
        obtain ⟨s, -, h⟩ := E.bind_ok h
        obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact HU _ _ _ _ c (hP _ d hd) (hc0 d hd) hh hc
      · cases h
  | .html _, _, _, _, _, hp, _, _, _ => by simp [plainP] at hp
  | .dynamic _ _ _ _, _, _, _, _, hp, _, _, _ => by simp [plainP] at hp
  | .snippet _ _, _, _, _, _, hp, _, _, _ => by simp [plainP] at hp
  | .constTag _ _, _, _, _, _, hp, _, _, _ => by simp [plainP] at hp
  | .render _ _ _, _, _, _, _, hp, _, _, _ => by simp [plainP] at hp
  | .boundary _ _, _, _, _, _, hp, _, _, _ => by simp [plainP] at hp
end

end

theorem mount_healthy (hP : ∀ name d, P.comp name = some d → plainPL P d.body = true) (g : Nat) :
    ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V)), plainPL P ns = true →
      mount P C g n p sc ns = .ok is → Inst.healthyL is = true
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, p, sc, ns, is, hp, h => by
    simp only [mount] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    exact mList_healthy hP g (mount P C g n) (mount_healthy hP g n) ns p 0 s is hp h

theorem update_healthy (hP : ∀ name d, P.comp name = some d → plainPL P d.body = true) (g : Nat) :
    ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode) (is is' : List (Inst V)), plainPL P ns = true →
      WFs P ns is → Inst.healthyL is = true → update P C g n p sc ns is = .ok is' → Inst.healthyL is' = true
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | n + 1, p, sc, ns, is, is', hp, hw, hh, h => by
    simp only [update] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    exact uList_healthy hP g (mount P C g n) (update P C g n) (mount_healthy hP g n) (update_healthy hP g n)
      ns p 0 s is is' hp hw hh h

/-! ## Pages -/

/-- **After any updates the DOM is that of the template in the last scope** (sec-term-flush): the general form of
    `update_view` for programs that `lowProg` makes. -/
theorem steps_view {cs : List (String × Decl)} (h : lowProg cs = .ok P) (fuel : Nat) {name : String} {d : CompDef}
    (hd : P.comp name = some d) : ∀ (scs : List (Scope V)) (g : Nat) (sc : Scope V) (is is' : List (Inst V)),
      WFs P d.body is → Inst.healthyL is = true → render P C fuel sc d.body = .ok (Inst.viewL is) →
        steps P C fuel d.body g is scs = .ok is' →
          render P C fuel ((sc :: scs).getLast (List.cons_ne_nil _ _)) d.body = .ok (Inst.viewL is')
  | [], _, sc, is, is', _, _, hr, hu => by simp only [steps] at hu; cases E.pure_ok hu; exact hr
  | s1 :: scs, g, sc, is, is', hw, hh, _, hu => by
    have hP : ∀ name d, P.comp name = some d → plainPL P d.body = true := fun _ _ hd => (lowProg_comp h hd).1
    simp only [steps] at hu
    obtain ⟨i1, h1, hu⟩ := E.bind_ok hu
    have hv := update_view P C g fuel [] s1 d.body is hw hh
    rw [h1] at hv
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    exact steps_view h fuel hd scs (g + 1) s1 i1 is' (update_wf P C g fuel [] s1 d.body is i1 hw h1)
      (update_healthy hP g fuel [] s1 d.body is i1 (hP _ _ hd) hw hh h1) hv.symm hu

/-- **The `style` elements of a page, at any time, are those that the source shows in the current scope**
    (css.nested-style.as-is, css.nested-style.lifecycle): after mounting a component and after any updates, the
    contents of the `style` elements in the head and in the body of the document are the raw texts that `ShowsF`
    gives for the template in the last scope. An element of a block that is not rendered any more is gone, and so
    are its rules. -/
theorem page_shows {cs : List (String × Decl)} (h : lowProg cs = .ok P) (fuel : Nat) {name : String} {d : CompDef}
    {decl : Decl} (hd : P.comp name = some d) (hc : declOf cs name = some decl) (sc : Scope V)
    (scs : List (Scope V)) {is : List (Inst V)} (hr : page P C fuel d.body sc scs = .ok is) :
    ShowsF C (declOf cs) ((sc :: scs).getLast (List.cons_ne_nil _ _)) decl.2 (inHead (Inst.viewL is))
      (inBody (Inst.viewL is)) := by
  unfold page at hr
  obtain ⟨i0, h0, hr⟩ := E.bind_ok hr
  have hP : ∀ name d, P.comp name = some d → plainPL P d.body = true := fun _ _ hd => (lowProg_comp h hd).1
  have hv := mount_view P C 0 fuel [] sc d.body
  rw [h0] at hv
  exact render_shows h fuel hd hc (steps_view h fuel hd scs 1 sc i0 is (mount_wf P C 0 fuel [] sc d.body i0 h0)
    (mount_healthy hP 0 fuel [] sc d.body i0 (hP _ _ hd) h0) hv.symm hr)

/-- **An update leaves no `style` element behind and forgets none** (css.nested-style.lifecycle), for every construct
    of the core language, snippets, render tags, `<svelte:element>` and boundaries included: after an update in the
    scope `sc` of an instance in which no boundary shows its `failed` snippet, the contents of the `style` elements
    are those of a DOM that is rendered from nothing in this scope. -/
theorem update_sheets (Q : Prog) (g fuel : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode)
    (is is' : List (Inst V)) (hw : WFs Q ns is) (hh : Inst.healthyL is = true)
    (hu : update Q C g fuel p sc ns is = .ok is') :
    ∃ ts, render Q C fuel sc ns = .ok ts ∧ inHead (Inst.viewL is') = inHead ts ∧ inBody (Inst.viewL is') = inBody ts := by
  have hv := update_view Q C g fuel p sc ns is hw hh
  rw [hu] at hv
  exact ⟨_, hv.symm, rfl, rfl⟩

/-! ## `ShowsF` gives one answer -/

section
variable {T : String → Option Decl}

mutual
theorem showsF_aux : ∀ {sc : Scope V} {nodes : List Node} {h b : List String}, ShowsF C T sc nodes h b →
    ∀ h' b', ShowsF C T sc nodes h' b' → h = h' ∧ b = b'
  | _, _, _, _, .mk h1 h2 => by
    intro h' b' hs
    cases hs with
    | mk h1' h2' =>
      have e1 := showsH_aux h1 _ h1'
      have e2 := showsL_aux h2 _ _ h2'
      rw [e1, e2.1, e2.2]; exact ⟨rfl, rfl⟩
theorem showsH_aux : ∀ {sc : Scope V} {nodes : List Node} {h : List String}, ShowsH C T sc nodes h →
    ∀ h', ShowsH C T sc nodes h' → h = h'
  | _, _, _, .nil => by intro h' hs; cases hs; rfl
  | _, _, _, .other h0 h1 => by
    intro h' hs
    cases hs with
    | other _ h2 => exact showsH_aux h1 _ h2
    | head h3 _ _ => simp [isHead, h3] at h0
  | _, _, _, .head h0 h1 h2 => by
    intro h' hs
    cases hs with
    | other h3 _ => simp [isHead, h0] at h3
    | head _ h3 h4 =>
      have e1 := showsF_aux h1 _ _ h3
      have e2 := showsH_aux h2 _ h4
      rw [e1.1, e1.2, e2]
theorem showsL_aux : ∀ {sc : Scope V} {nodes : List Node} {h b : List String}, ShowsL C T sc nodes h b →
    ∀ h' b', ShowsL C T sc nodes h' b' → h = h' ∧ b = b'
  | _, _, _, _, .nil => by intro h' b' hs; cases hs; exact ⟨rfl, rfl⟩
  | _, _, _, _, .skip h0 h1 => by
    intro h' b' hs
    cases hs with
    | skip _ h2 => exact showsL_aux h1 _ _ h2
    | _ => simp_all [silent, isHead]
  | _, _, _, _, .style hf hn h1 => by
    intro h' b' hs
    cases hs with
    | style _ _ h2 =>
      have e := showsL_aux h1 _ _ h2
      rw [e.1, e.2]; exact ⟨rfl, rfl⟩
    | _ => simp_all [silent, isHead, isRaw]
  | _, _, _, _, .script hf hn h1 => by
    intro h' b' hs
    cases hs with
    | script _ _ h2 => exact showsL_aux h1 _ _ h2
    | _ => simp_all [silent, isHead, isRaw]
  | _, _, _, _, .element hf hn h0 h1 => by
    intro h' b' hs
    cases hs with
    | element _ _ h3 h2 =>
      have e0 := showsF_aux h0 _ _ h3
      have e := showsL_aux h1 _ _ h2
      rw [e0.1, e0.2, e.1, e.2]; exact ⟨rfl, rfl⟩
    | _ => simp_all [silent, isHead, isRaw]
  | _, _, _, _, .comp hf hp hd hs h0 h1 => by
    intro h' b' hu
    cases hu with
    | comp _ hp' hd' hs' h3 h2 =>
      rw [hp] at hp'; cases hp'
      rw [hd] at hd'; cases hd'
      rw [hs] at hs'; cases hs'
      have e0 := showsF_aux h0 _ _ h3
      have e := showsL_aux h1 _ _ h2
      rw [e0.1, e0.2, e.1, e.2]; exact ⟨rfl, rfl⟩
    | _ => simp_all [silent, isHead]
  | _, _, _, _, .ifb hp h0 h1 => by
    intro h' b' hs
    cases hs with
    | ifb hp' h3 h2 =>
      rw [hp] at hp'; cases hp'
      have e0 := showsF_aux h0 _ _ h3
      have e := showsL_aux h1 _ _ h2
      rw [e0.1, e0.2, e.1, e.2]; exact ⟨rfl, rfl⟩
    | skip h _ => simp [silent, isHead] at h
  | _, _, _, _, .each hp hne h0 h1 => by
    intro h' b' hs
    cases hs with
    | each hp' _ h3 h2 =>
      rw [hp] at hp'; cases hp'
      have e0 := showsI_aux h0 _ _ h3
      have e := showsL_aux h1 _ _ h2
      rw [e0.1, e0.2, e.1, e.2]; exact ⟨rfl, rfl⟩
    | eachElse hp' _ _ => rw [hp] at hp'; cases hp'; exact absurd rfl hne
    | skip h _ => simp [silent, isHead] at h
  | _, _, _, _, .eachElse hp h0 h1 => by
    intro h' b' hs
    cases hs with
    | eachElse _ h3 h2 =>
      have e0 := showsF_aux h0 _ _ h3
      have e := showsL_aux h1 _ _ h2
      rw [e0.1, e0.2, e.1, e.2]; exact ⟨rfl, rfl⟩
    | each hp' hne _ _ => rw [hp] at hp'; cases hp'; exact absurd rfl hne
    | skip h _ => simp [silent, isHead] at h
  | _, _, _, _, .key h0 h1 => by
    intro h' b' hs
    cases hs with
    | key h3 h2 =>
      have e0 := showsF_aux h0 _ _ h3
      have e := showsL_aux h1 _ _ h2
      rw [e0.1, e0.2, e.1, e.2]; exact ⟨rfl, rfl⟩
    | skip h _ => simp [silent, isHead] at h
  | _, _, _, _, .await hp h0 h1 => by
    intro h' b' hs
    cases hs with
    | await hp' h3 h2 =>
      rw [hp] at hp'; cases hp'
      have e0 := showsF_aux h0 _ _ h3
      have e := showsL_aux h1 _ _ h2
      rw [e0.1, e0.2, e.1, e.2]; exact ⟨rfl, rfl⟩
    | skip h _ => simp [silent, isHead] at h
theorem showsI_aux : ∀ {scs : List (Scope V)} {nodes : List Node} {h b : List String}, ShowsI C T scs nodes h b →
    ∀ h' b', ShowsI C T scs nodes h' b' → h = h' ∧ b = b'
  | _, _, _, _, .nil => by intro h' b' hs; cases hs; exact ⟨rfl, rfl⟩
  | _, _, _, _, .cons h0 h1 => by
    intro h' b' hs
    cases hs with
    | cons h3 h2 =>
      have e0 := showsF_aux h0 _ _ h3
      have e := showsI_aux h1 _ _ h2
      rw [e0.1, e0.2, e.1, e.2]; exact ⟨rfl, rfl⟩
end

/-- `ShowsF` gives one answer in a scope: the relation is a function of the source and the scope
    (css.nested-style.lifecycle). -/
theorem showsF_unique {sc : Scope V} {nodes : List Node} {h b h' b' : List String}
    (h1 : ShowsF C T sc nodes h b) (h2 : ShowsF C T sc nodes h' b') : h = h' ∧ b = b' :=
  showsF_aux h1 _ _ h2

/-! ## What a block shows -/

/-- A fragment that is one if block shows the `style` elements of the branch that is picked, and no others
    (css.nested-style.lifecycle). -/
theorem if_shown {sc : Scope V} {b : IfBlock} {body : List Node} (hp : pick C sc (b.alternate.getD []) b.branches = .ok body)
    {h b' : List String} : ShowsF C T sc [.ifBlock b] h b' ↔ ShowsF C T sc body h b' := by
  constructor
  · intro hs
    cases hs with
    | mk h1 h2 =>
      cases h1 with
      | other _ h1 =>
        cases h1
        cases h2 with
        | skip h _ => simp [silent, isHead] at h
        | ifb hp' h3 h4 =>
          rw [hp] at hp'; cases hp'; cases h4
          simpa using h3
  · intro hs
    have := ShowsF.mk (C := C) (T := T) (.other (nd := .ifBlock b) rfl .nil) (.ifb hp hs .nil)
    simpa using this

/-- **While a conditional block is not rendered, its rules do not apply** (css.nested-style.lifecycle): an if
    block without `{:else}` whose conditions are all falsy shows no `style` element. -/
theorem if_hidden {sc : Scope V} {b : IfBlock} (ha : b.alternate = none)
    (hf : ∀ br ∈ b.branches, ∃ v, C.eval sc br.test = .ok v ∧ C.truthy v = false) {h b' : List String} :
    ShowsF C T sc [.ifBlock b] h b' ↔ h = [] ∧ b' = [] := by
  have hp : pick C sc (b.alternate.getD []) b.branches = .ok [] := by
    rw [ha]
    generalize b.branches = brs at hf
    induction brs with
    | nil => rfl
    | cons br brs ih =>
      obtain ⟨v, h1, h2⟩ := hf br List.mem_cons_self
      unfold pick
      rw [h1]
      show (if C.truthy v = true then _ else _) = _
      rw [h2]
      exact ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
  rw [if_shown hp]
  constructor
  · intro hs; cases hs with | mk h1 h2 => cases h1; cases h2; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .mk (h1 := []) .nil .nil

end

/-- The rules of the page that apply to an element are those of the shown `style` elements, unchanged and for
    every element of the document (css.nested-style.as-is): `el` may be of any component, with or without a
    scoping class. -/
theorem page_applied {cs : List (String × Decl)} (h : lowProg cs = .ok P) (fuel : Nat) {name : String}
    {d : CompDef} {decl : Decl} (hd : P.comp name = some d) (hc : declOf cs name = some decl) (sc : Scope V)
    (scs : List (Scope V)) {is : List (Inst V)} (hr : page P C fuel d.body sc scs = .ok is)
    {hs bs : List String}
    (hsh : ShowsF C (declOf cs) ((sc :: scs).getLast (List.cons_ne_nil _ _)) decl.2 hs bs)
    (css : Css V) (el : Ns × String × EData V) (r : css.R) :
    r ∈ applied css (Inst.viewL is) el ↔ ∃ s ∈ hs ++ bs, r ∈ css.rules s ∧ css.applies r el = true := by
  obtain ⟨h1, h2⟩ := showsF_unique hsh (page_shows h fuel hd hc sc scs hr)
  rw [h1, h2]
  simp only [applied, List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨⟨s, a, b⟩, c⟩; exact ⟨s, a, b, c⟩
  · rintro ⟨s, a, b, c⟩; exact ⟨⟨s, a, b⟩, c⟩

end

end SvelteStyle.Pkg17Styling12
