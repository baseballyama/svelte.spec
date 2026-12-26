/-
  Annex D.8 (SvelteStyle), work package 17-styling-06: the documents that a page with the component can
  show (sec-css-analysis-template, sec-styling-terms): `Rend`, with blocks, snippets at their render
  sites, the markup of other components around and between what the component gives them, the content of
  `{@html ...}` tags, and several instances of the component; and what the searches of the analysis have
  to do with them: `rend_sem`, `pos_of_page`. The element instances around an element instance are
  ancestors that AncestorElements finds, and those before and after it are siblings that
  PossibleElementSiblings finds (css.analysis.descendant, css.analysis.sibling).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling06Analysis

namespace SvelteStyle.Pkg17Styling06

open SvelteStyle

/-! ## Possible renders -/

/-- What is rendered (sec-css-analysis-template): a node; the nodes `ms` of the fragment `fi` of `o` from
    the index `j`; one or more iterations of an each block; what a component, a `svelte:boundary`, a
    render tag, an `{@html ...}` tag or the page around the component shows at one place (`lay`); a part of
    it whose elements at the top are not element instances (`deco`); and what it shows of the component's
    own (`grp`). -/
inductive RTg where
  | node (c : List Fr) (n : Node)
  | list (o : Node) (fi : Nat) (c : List Fr) (j : Nat) (ms : List Node)
  | iter (c : List Fr) (n : Node) (b : List Node)
  | lay (c : List Fr) (n : Node)
  | deco (c : List Fr) (n : Node)
  | grp (c : List Fr) (n : Node)

/-- **The possible renders** (sec-css-analysis-template, sec-styling-terms) of a template `t`. The values
    of the attributes come from `O`; the element instance of `e` bears the scope if `mk e`; the elements that
    are not element instances satisfy `fr`.

    - An element renders an element instance with its children; an element that is passed to a slot renders
      nothing at its place, or an element instance inside an element of the other component.
    - A `svelte:element` renders nothing or an element instance with any name.
    - A block renders one of its fragments, or nothing if one is absent; an each block one or more
      iterations of its body, or its `{:else}` fragment.
    - A snippet block, `svelte:head` and text render no element at their place.
    - A component, `slot` element, `svelte:boundary`, render tag or `{@html ...}` tag renders any elements that
      are not element instances, with, at most once among the children of one element, its own children or
      the body of a snippet that it may render (`mayRender`).
    - The page is `Rend ... (.deco [] (.root t)) [D]`: elements that are not element instances, with any number
      of instances of the component among them, no two of them side by side. -/
inductive Rend (t : List Node) (O : AttrOracle) (mk : At → Bool) (fr : Info At → Prop) : RTg → List (Tree At) → Prop where
  | el {c : List Fr} {id : Nat} {tag : String} {as : List Attr} {k : List Node} {d : List (String × String)}
      {ts : List (Tree At)} : passedAt c as = false → AttrsOK O as d →
      Rend t O mk fr (.list (.el id tag as k) 0 c 0 k) ts →
      Rend t O mk fr (.node c (.el id tag as k))
        [.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := mk ⟨.el id tag as k, c⟩ } ts]
  | slotNone {c : List Fr} {id : Nat} {tag : String} {as : List Attr} {k : List Node} : passedAt c as = true →
      Rend t O mk fr (.node c (.el id tag as k)) []
  | slotIn {c : List Fr} {id : Nat} {tag : String} {as : List Attr} {k : List Node} {d : List (String × String)}
      {ts P Q : List (Tree At)} {w : Info At} : passedAt c as = true → AttrsOK O as d → fr w →
      Rend t O mk fr (.list (.el id tag as k) 0 c 0 k) ts →
      Rend t O mk fr (.deco [] .text) P → Rend t O mk fr (.deco [] .text) Q →
      Rend t O mk fr (.node c (.el id tag as k)) [.mk w (P ++
        .mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := mk ⟨.el id tag as k, c⟩ } ts :: Q)]
  | dynNone {c : List Fr} {id : Nat} {as : List Attr} {k : List Node} : Rend t O mk fr (.node c (.dyn id as k)) []
  | dyn {c : List Fr} {id : Nat} {as : List Attr} {k : List Node} {d : List (String × String)} {ts : List (Tree At)}
      (tag : String) : AttrsOK O as d → Rend t O mk fr (.list (.dyn id as k) 0 c 0 k) ts →
      Rend t O mk fr (.node c (.dyn id as k))
        [.mk { tag, attrs := d, src := some ⟨.dyn id as k, c⟩, bears := mk ⟨.dyn id as k, c⟩ } ts]
  | condNone {c : List Fr} {i : Nat} {fs : List (Option (List Node))} : none ∈ fs ∨ fs = [] →
      Rend t O mk fr (.node c (.cond i fs)) []
  | cond {c : List Fr} {id i : Nat} {fs : List (Option (List Node))} {f : List Node} {ts : List (Tree At)} :
      fs[i]? = some (some f) → Rend t O mk fr (.list (.cond id fs) i c 0 f) ts → Rend t O mk fr (.node c (.cond id fs)) ts
  | eachNone {c : List Fr} {i : Nat} {b : List Node} : Rend t O mk fr (.node c (.each i b none)) []
  | eachAlt {c : List Fr} {i : Nat} {b a : List Node} {ts : List (Tree At)} :
      Rend t O mk fr (.list (.each i b (some a)) 1 c 0 a) ts → Rend t O mk fr (.node c (.each i b (some a))) ts
  | eachIter {c : List Fr} {i : Nat} {b : List Node} {a : Option (List Node)} {ts : List (Tree At)} :
      Rend t O mk fr (.iter c (.each i b a) b) ts → Rend t O mk fr (.node c (.each i b a)) ts
  | wrap {c : List Fr} {i : Nat} {k : WKind} {ks : List Node} {r : List Callee} {ts : List (Tree At)} :
      Rend t O mk fr (.lay c (.wrap i k ks r)) ts → Rend t O mk fr (.node c (.wrap i k ks r)) ts
  | snippet {c : List Fr} {i : Nat} {nm : String} {k : List Node} : Rend t O mk fr (.node c (.snippet i nm k)) []
  | head {c : List Fr} {k : List Node} : Rend t O mk fr (.node c (.head k)) []
  | text {c : List Fr} : Rend t O mk fr (.node c .text) []
  | nil {o : Node} {fi : Nat} {c : List Fr} {j : Nat} : Rend t O mk fr (.list o fi c j []) []
  | cons {o : Node} {fi : Nat} {c : List Fr} {j : Nat} {m : Node} {ms : List Node} {ts1 ts2 : List (Tree At)} :
      Rend t O mk fr (.node (⟨o, fi, j⟩ :: c) m) ts1 → Rend t O mk fr (.list o fi c (j + 1) ms) ts2 →
      Rend t O mk fr (.list o fi c j (m :: ms)) (ts1 ++ ts2)
  | iterOne {c : List Fr} {n : Node} {b : List Node} {ts : List (Tree At)} :
      Rend t O mk fr (.list n 0 c 0 b) ts → Rend t O mk fr (.iter c n b) ts
  | iterMore {c : List Fr} {n : Node} {b : List Node} {ts ts' : List (Tree At)} :
      Rend t O mk fr (.list n 0 c 0 b) ts → Rend t O mk fr (.iter c n b) ts' → Rend t O mk fr (.iter c n b) (ts ++ ts')
  | layDeco {c : List Fr} {n : Node} {P : List (Tree At)} : Rend t O mk fr (.deco c n) P → Rend t O mk fr (.lay c n) P
  | layGrp {c : List Fr} {n : Node} {P ts Q : List (Tree At)} : Rend t O mk fr (.deco c n) P → Rend t O mk fr (.grp c n) ts →
      Rend t O mk fr (.deco c n) Q → Rend t O mk fr (.lay c n) (P ++ (ts ++ Q))
  | decoNil {c : List Fr} {n : Node} : Rend t O mk fr (.deco c n) []
  | decoCons {c : List Fr} {n : Node} {w : Info At} {ts ds : List (Tree At)} : fr w → Rend t O mk fr (.lay c n) ts →
      Rend t O mk fr (.deco c n) ds → Rend t O mk fr (.deco c n) (.mk w ts :: ds)
  | grpKids {c : List Fr} {i : Nat} {k : WKind} {ks : List Node} {r : List Callee} {ts : List (Tree At)} :
      Rend t O mk fr (.list (.wrap i k ks r) 0 c 0 ks) ts → Rend t O mk fr (.grp c (.wrap i k ks r)) ts
  | grpSnip {c : List Fr} {i : Nat} {k : WKind} {ks : List Node} {r : List Callee} {s : Nat} {a : At} {ts : List (Tree At)} :
      s ∈ mayRender t (.wrap i k ks r) → a ∈ decls t s → Rend t O mk fr (.list a.node 0 a.ctx 0 (a.node.frag 0)) ts →
      Rend t O mk fr (.grp c (.wrap i k ks r)) ts
  | grpRoot {ts : List (Tree At)} : Rend t O mk fr (.list (.root t) 0 [] 0 t) ts → Rend t O mk fr (.grp [] (.root t)) ts

/-! ## First and last trees -/

/-- `x` is among the trees, and if `adj` it is the first one
    (sec-normative-references-dom). -/
def First (adj : Bool) (F : List (Tree At)) (x : Tree At) : Prop := x ∈ F ∧ (adj = true → F.head? = some x)

/-- `x` is among the trees, and if `adj` it is the last one
    (sec-normative-references-dom). -/
def Last (adj : Bool) (F : List (Tree At)) (x : Tree At) : Prop := x ∈ F ∧ (adj = true → F.getLast? = some x)

theorem first_append {adj : Bool} {F G : List (Tree At)} {x : Tree At} (h : First adj (F ++ G) x) :
    First adj F x ∨ (First adj G x ∧ (adj = true → F = [])) := by
  obtain ⟨h1, h2⟩ := h
  cases F with
  | nil => exact .inr ⟨⟨h1, h2⟩, fun _ => rfl⟩
  | cons y F =>
    cases adj with
    | true =>
      have := h2 rfl
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at this
      subst this; exact .inl ⟨List.mem_cons_self, fun _ => rfl⟩
    | false =>
      rcases List.mem_append.mp h1 with h | h
      · exact .inl ⟨h, by simp⟩
      · exact .inr ⟨⟨h, by simp⟩, by simp⟩

theorem last_append {adj : Bool} {F G : List (Tree At)} {x : Tree At} (h : Last adj (F ++ G) x) :
    (Last adj F x ∧ (adj = true → G = [])) ∨ Last adj G x := by
  obtain ⟨h1, h2⟩ := h
  cases adj with
  | true =>
    have := h2 rfl
    rw [List.getLast?_append] at this
    cases hg : G.getLast? with
    | none =>
      have hG : G = [] := by simpa using hg
      subst hG
      exact .inl ⟨⟨by simpa using h1, fun _ => by simpa using this⟩, fun _ => rfl⟩
    | some y =>
      rw [hg] at this
      simp only [Option.some_or, Option.some.injEq] at this
      subst this; exact .inr ⟨List.mem_of_getLast? hg, fun _ => hg⟩
  | false =>
    rcases List.mem_append.mp h1 with h | h
    · exact .inl ⟨⟨h, by simp⟩, by simp⟩
    · exact .inr ⟨h, by simp⟩

/-- The element instance `y` comes after the element instance `x` among the children of one element, and
    immediately after it if `adj`: each is a sibling that PossibleElementSiblings has to find for the other
    (sec-possibleelementsiblings). -/
def SibsOK (t : List Node) (adj : Bool) (x y : Tree At) : Prop :=
  ∀ e e', x.info.src = some e → y.info.src = some e' →
    Beyond t .fwd adj e.ctx (some e') ∧ Beyond t .bwd adj e'.ctx (some e)

/-- `SibsOK` for every two trees of a list of siblings
    (sec-possibleelementsiblings). -/
def Row (t : List Node) : List (Tree At) → Prop
  | [] => True
  | x :: F => (∀ adj y, First adj F y → SibsOK t adj x y) ∧ Row t F

theorem row_append {t : List Node} : ∀ {F G : List (Tree At)}, Row t F → Row t G →
    (∀ adj x y, Last adj F x → First adj G y → SibsOK t adj x y) → Row t (F ++ G)
  | [], _, _, h, _ => h
  | z :: F, G, h1, h2, h => by
    refine ⟨fun adj y hy => ?_, row_append h1.2 h2 fun adj x y hx hy => h adj x y ⟨List.mem_cons_of_mem _ hx.1, fun ha => ?_⟩ hy⟩
    · rcases first_append hy with hy | ⟨hy, he⟩
      · exact h1.1 adj y hy
      · refine h adj z y ⟨List.mem_cons_self, fun ha => ?_⟩ hy
        rw [he ha]; rfl
    · have := hx.2 ha
      cases F with
      | nil => simp at this
      | cons a F => rw [List.getLast?_cons_cons]; exact this

/-- Trees at whose top there is no element instance
    (sec-styling-terms). -/
def NoSrc (F : List (Tree At)) : Prop := ∀ x ∈ F, x.info.src = none

theorem row_noSrc {t : List Node} : ∀ {F : List (Tree At)}, NoSrc F → Row t F
  | [], _ => trivial
  | x :: _, h => ⟨fun _ _ _ e e' he => by rw [h x List.mem_cons_self] at he; simp at he,
      row_noSrc fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-! ## The searches at the ends of what is rendered -/

/-- The node is a component, a `slot` element, a `svelte:boundary`, a render tag or an `{@html ...}` tag
    (sec-css-analysis-template). -/
def Wr (n : Node) : Prop := ∃ i k ks r, n = .wrap i k ks r

/-- What is found outside a fragment, when no node of the fragment ends the search (steps 2.b to 2.f of
    sec-possibleelementsiblings). -/
def Exit (t : List Node) (d : Dir) (adj : Bool) (o : Node) (fi : Nat) (c : List Fr) (x : Option At) : Prop :=
  ((o.isBlock = true ∨ Wr o) ∧ Beyond t d adj c x) ∨
  (fi = 0 ∧ (∃ i b a, o = .each i b a) ∧ Found t d adj (.node c o) x) ∨
  ∃ s nm k a, o = .snippet s nm k ∧ a ∈ sites t s ∧ Beyond t d adj a.ctx x

theorem beyond_of_exit {t : List Node} {d : Dir} {adj : Bool} {o : Node} {fi j : Nat} {c : List Fr} {x : Option At}
    (hp : Passes d adj ⟨o, fi, j⟩ c) (h : Exit t d adj o fi c x) : Beyond t d adj (⟨o, fi, j⟩ :: c) x := by
  rcases h with ⟨h1, h2⟩ | ⟨h0, ⟨i, b, a, ho⟩, h2⟩ | ⟨s, nm, k, a, ho, ha, h2⟩
  · exact .out hp h1 h2
  · exact .again hp ho h0 h2
  · exact .site hp ho ha h2

theorem exit_of_beyond {t : List Node} {d : Dir} {adj : Bool} {o : Node} {fi j : Nat} {c : List Fr} {x : Option At}
    (h : Beyond t d adj (⟨o, fi, j⟩ :: c) x) : Found t d adj (besideTg d ⟨o, fi, j⟩ c) x ∨
      (Passes d adj ⟨o, fi, j⟩ c ∧ Exit t d adj o fi c x) := by
  generalize hc : (⟨o, fi, j⟩ :: c : List Fr) = c' at h
  cases h with
  | beside h => simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact .inl h
  | out hp ho h => simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact .inr ⟨hp, .inl ⟨ho, h⟩⟩
  | again hp ho h0 h =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact .inr ⟨hp, .inr (.inl ⟨h0, ⟨_, _, _, ho⟩, h⟩)⟩
  | site hp ho ha h =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact .inr ⟨hp, .inr (.inr ⟨_, _, _, _, ho, ha, h⟩)⟩

theorem ends_hide (o : Node) (fi j : Nat) (c : List Fr) (m : Node) : ends (⟨o, fi, j⟩ :: c) (hide o m) = ends (⟨o, fi, j⟩ :: c) m := by
  cases m with
  | el i tg as k =>
    simp only [hide]
    split
    · rename_i h; simp [ends, passedAt, h]
    · rfl
  | _ => rfl

theorem endsList_hide (o : Node) (fi : Nat) (c : List Fr) : ∀ (ms : List Node) (j : Nat),
    endsList o fi c j (ms.map (hide o)) = endsList o fi c j ms
  | [], _ => rfl
  | m :: ms, j => by rw [List.map_cons, endsList, endsList, ends_hide, endsList_hide o fi c ms]

theorem endsList_append (o : Node) (fi : Nat) (c : List Fr) (m : Node) : ∀ (l : List Node) (i : Nat),
    endsList o fi c i (l ++ [m]) = (endsList o fi c i l || ends (⟨o, fi, i + l.length⟩ :: c) m)
  | [], i => by simp [endsList]
  | a :: l, i => by
    rw [List.cons_append, endsList, endsList, endsList_append o fi c m l (i + 1), Bool.or_assoc]
    rw [show i + 1 + l.length = i + (a :: l).length by simp; omega]

/-- One more node after the nodes looked at backwards, if it does not end the search. -/
theorem found_append {t : List Node} {adj : Bool} {o : Node} {fi : Nat} {c : List Fr} {m : Node} {x : Option At} :
    ∀ (l : List Node) (i : Nat), (adj = true → ends (⟨o, fi, i + l.length⟩ :: c) m = false) →
      Found t .bwd adj (.list o fi c i l) x → Found t .bwd adj (.list o fi c i (l ++ [m])) x
  | [], _, _, h => by cases h
  | a :: l, i, hm, h => by
    have hm' : adj = true → ends (⟨o, fi, i + 1 + l.length⟩ :: c) m = false := fun ha => by
      rw [show i + 1 + l.length = i + (a :: l).length by simp; omega]; exact hm ha
    cases h with
    | first h1 h2 => exact .first (fun hd ha => by
        show endsList o fi c (i + 1) (l ++ [m]) = false
        rw [endsList_append, h1 hd ha, hm' ha]; rfl) h2
    | rest h1 h2 => exact .rest (fun hd => by simp at hd) (found_append l (i + 1) hm' h2)

/-- The last node looked at backwards. -/
theorem found_last {t : List Node} {adj : Bool} {o : Node} {fi : Nat} {c : List Fr} {m : Node} {x : Option At} :
    ∀ (l : List Node) (i : Nat), Found t .bwd adj (.node (⟨o, fi, i + l.length⟩ :: c) m) x →
      Found t .bwd adj (.list o fi c i (l ++ [m])) x
  | [], _, h => .first (fun _ _ => rfl) h
  | a :: l, i, h => .rest (fun hd => by simp at hd) (found_last l (i + 1) (by
      rwa [show i + 1 + l.length = i + (a :: l).length by simp; omega]))

/-- Nodes that are passed to a slot are left out beside the start only. -/
theorem found_unhide {t : List Node} {d : Dir} {adj : Bool} {o : Node} {fi : Nat} {c : List Fr} {x : Option At} :
    ∀ (ms : List Node) (j : Nat), Found t d adj (.list o fi c j (ms.map (hide o))) x → Found t d adj (.list o fi c j ms) x
  | [], _, h => by cases h
  | m :: ms, j, h => by
    rw [List.map_cons] at h
    cases h with
    | first h1 h2 =>
      refine .first (fun hd ha => by rw [← endsList_hide]; exact h1 hd ha) ?_
      cases m with
      | el i tg as k =>
        simp only [hide] at h2
        split at h2
        · cases h2 with
          | el h => simp [Node.isElement] at h
          | frag h => simp [Node.isBlock] at h
        · exact h2
      | _ => exact h2
    | rest h1 h2 => exact .rest (fun hd ha => by rw [← ends_hide o]; exact h1 hd ha) (found_unhide ms (j + 1) h2)

theorem frag_take {o : Node} {fi j : Nat} {ns ms : List Node} {m : Node} (h : o.frags[fi]? = some (some ns))
    (hd : ns.drop j = m :: ms) : (o.frag fi).take (j + 1) = (o.frag fi).take j ++ [m] ∧ ((o.frag fi).take j).length = j ∧
      (o.frag fi).drop (j + 1) = ms := by
  rw [frag_of h]
  have hj : j < ns.length := by
    apply Classical.byContradiction; intro hn
    rw [List.drop_eq_nil_of_le (by omega)] at hd; simp at hd
  rw [List.drop_eq_getElem_cons hj] at hd
  simp only [List.cons.injEq] at hd
  exact ⟨by rw [List.take_add_one, List.getElem?_eq_getElem hj, hd.1]; rfl, by rw [List.length_take]; omega, hd.2⟩

/-- Backwards, what is found around a node is found around the next one, if the node does not end the
    search. -/
theorem beyond_next {t : List Node} {adj : Bool} {o : Node} {fi j : Nat} {c : List Fr} {ns ms : List Node} {m : Node}
    {x : Option At} (h : o.frags[fi]? = some (some ns)) (hd : ns.drop j = m :: ms)
    (hm : adj = true → ends (⟨o, fi, j⟩ :: c) m = false) (hb : Beyond t .bwd adj (⟨o, fi, j⟩ :: c) x) :
    Beyond t .bwd adj (⟨o, fi, j + 1⟩ :: c) x := by
  obtain ⟨h1, h2, _⟩ := frag_take h hd
  have hlen : (((o.frag fi).take j).map (hide o)).length = j := by rw [List.length_map, h2]
  have hm' : adj = true → ends (⟨o, fi, 0 + (((o.frag fi).take j).map (hide o)).length⟩ :: c) (hide o m) = false := fun ha => by
    rw [hlen, Nat.zero_add, ends_hide]; exact hm ha
  rcases exit_of_beyond hb with hb | ⟨hp, hb⟩
  · refine .beside ?_
    unfold besideTg beside at hb ⊢
    simp only at hb ⊢
    rw [h1, List.map_append]
    exact found_append _ _ hm' hb
  · refine beyond_of_exit ?_ hb
    unfold Passes beside at hp ⊢
    simp only at hp ⊢
    rw [h1, List.map_append, List.map_cons, List.map_nil, endsList_append]
    cases adj with
    | true => simp only [Bool.true_and] at hp ⊢; rw [hp, hm' rfl]; rfl
    | false => rfl

/-! ## What is known about a document -/

/-- What an element of a document has to do with its source (sec-styling-terms). -/
structure Own (t : List Node) (O : AttrOracle) (mk : At → Bool) (i : Info At) (e : At) : Prop where
  inT : InT t e
  isEl : e.node.isElement = true
  bears : i.bears = mk e
  attrs : AttrsOK O e.node.attrs i.attrs
  tag : (∃ id as k, e.node = .el id i.tag as k) ∨ e.isDyn = true

/-- What is known about an element of a document: it is an element instance, or it satisfies `fr`
    (sec-styling-terms). -/
def Loc (t : List Node) (O : AttrOracle) (mk : At → Bool) (fr : Info At → Prop) (i : Info At) : Prop :=
  (∀ e, i.src = some e → Own t O mk i e) ∧ (i.src = none → fr i)

/-- The elements of the template that stand for the element instances around a child of `i`: the nearest
    element (`adj`), if it is an element instance, or any (sec-ancestorelements). -/
def around1 (i : Info At) (P : Bool → At → Prop) (adj : Bool) (p : At) : Prop := i.src = some p ∨ (adj = false ∧ P false p)

/-- A tree of a document inside elements that stand for `P`: AncestorElements finds them for its element
    instances, and PossibleElementSiblings finds the siblings among the children of each element
    (sec-ancestorelements, sec-possibleelementsiblings). -/
inductive Hang (t : List Node) (O : AttrOracle) (mk : At → Bool) (fr : Info At → Prop) : (Bool → At → Prop) → Tree At → Prop where
  | mk {P : Bool → At → Prop} {i : Info At} {ks : List (Tree At)} : Loc t O mk fr i →
      (∀ e, i.src = some e → ∀ adj p, P adj p → Up t adj e.ctx p) → Row t ks →
      (∀ k ∈ ks, Hang t O mk fr (around1 i P) k) → Hang t O mk fr P (.mk i ks)

/-- The place is one of the template (sec-css-analysis-template). -/
def RTg.WF (t : List Node) : RTg → Prop
  | .node c n => InT t ⟨n, c⟩
  | .list o fi c j ms => InT t ⟨o, c⟩ ∧ ∃ ns, o.frags[fi]? = some (some ns) ∧ ns.drop j = ms
  | .iter c n b => InT t ⟨n, c⟩ ∧ ∃ i a, n = .each i b a
  | .lay c n | .deco c n | .grp c n => Wr n → InT t ⟨n, c⟩

/-- The ancestors that AncestorElements finds from the place (sec-ancestorelements). -/
def RTg.Up (t : List Node) (adj : Bool) (p : At) : RTg → Prop
  | .node c _ => Pkg17Styling06.Up t adj c p
  | .list o fi c _ _ => Pkg17Styling06.Up t adj (⟨o, fi, 0⟩ :: c) p
  | .iter c n _ => Pkg17Styling06.Up t adj (⟨n, 0, 0⟩ :: c) p
  | .lay c n | .deco c n | .grp c n => n ≠ .text → Pkg17Styling06.Up t adj c p

/-- What PossibleElementSiblings finds before the place (sec-possibleelementsiblings). -/
def RTg.Before (t : List Node) (adj : Bool) (x : Option At) : RTg → Prop
  | .node c _ => Beyond t .bwd adj c x
  | .list o fi c j _ => Beyond t .bwd adj (⟨o, fi, j⟩ :: c) x
  | .iter c n _ => Exit t .bwd adj n 0 c x
  | .lay c n | .deco c n | .grp c n => Wr n ∧ Beyond t .bwd adj c x

/-- What PossibleElementSiblings finds after the place (sec-possibleelementsiblings). -/
def RTg.After (t : List Node) (adj : Bool) (x : Option At) : RTg → Prop
  | .node c _ => Beyond t .fwd adj c x
  | .list o fi c _ _ => Exit t .fwd adj o fi c x
  | .iter c n _ => Exit t .fwd adj n 0 c x
  | .lay c n | .deco c n | .grp c n => Wr n ∧ Beyond t .fwd adj c x

/-- What NestedSiblings finds at the place (sec-possibleelementsiblings). -/
def RTg.Has (t : List Node) (d : Dir) (adj : Bool) (x : Option At) : RTg → Prop
  | .node c n => Found t d adj (.node c n) x
  | .list o fi c j ms => Found t d adj (.list o fi c j (ms.map (hide o))) x
  | .iter c n _ => Found t d adj (.node c n) x
  | .lay c n | .deco c n | .grp c n => Wr n → Found t d adj (.node c n) x

/-- The place ends a search with adjacentOnly (sec-possibleelementsiblings). -/
def RTg.Ends : RTg → Prop
  | .node c n => ends c n = true
  | .list o fi c j ms => endsList o fi c j ms = true
  | .iter c n b => endsList n 0 c 0 b = true
  | .lay .. | .deco .. | .grp .. => False

theorem up_idx {t : List Node} {adj : Bool} {o : Node} {fi j : Nat} {c : List Fr} {p : At} (h : Up t adj (⟨o, fi, j⟩ :: c) p) (j' : Nat) :
    Up t adj (⟨o, fi, j'⟩ :: c) p := by
  generalize hc : (⟨o, fi, j⟩ :: c : List Fr) = c' at h
  cases h with
  | here h => simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact Up.here (f := ⟨o, fi, j'⟩) h
  | past h h' h'' => simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact Up.past (f := ⟨o, fi, j'⟩) h h' h''
  | through h h' => simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact Up.through (f := ⟨o, fi, j'⟩) h h'
  | site h h' h'' => simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact Up.site (f := ⟨o, fi, j'⟩) h h' h''

/-- What the searches have to do with what is rendered at a place (`rend_sem`)
    (sec-css-analysis-template). -/
structure Sem (t : List Node) (O : AttrOracle) (mk : At → Bool) (fr : Info At → Prop) (g : RTg) (F : List (Tree At)) : Prop where
  hang : ∀ P : Bool → At → Prop, (∀ adj p, P adj p → g.Up t adj p) → ∀ x ∈ F, Hang t O mk fr P x
  row : Row t F
  before : ∀ adj x e, First adj F x → x.info.src = some e → ∀ y, g.Before t adj y → Beyond t .bwd adj e.ctx y
  after : ∀ adj x e, Last adj F x → x.info.src = some e → ∀ y, g.After t adj y → Beyond t .fwd adj e.ctx y
  hasF : ∀ adj x e, First adj F x → x.info.src = some e → g.Has t .fwd adj (some e)
  hasB : ∀ adj x e, Last adj F x → x.info.src = some e → g.Has t .bwd adj (some e)
  ne : g.Ends → F ≠ []
  shown : ∀ x ∈ F, x.info.src.isSome = true → ∀ c n, g = .node c n → ∀ f rest, c = f :: rest → hide f.owner n = n
  deco : ∀ c n, g = .deco c n → NoSrc F

theorem sem_nil {t : List Node} {O : AttrOracle} {mk : At → Bool} {fr : Info At → Prop} {g : RTg} (h : ¬ g.Ends) :
    Sem t O mk fr g [] :=
  ⟨by simp, trivial, fun _ _ _ h => by simp [First] at h, fun _ _ _ h => by simp [Last] at h,
    fun _ _ _ h => by simp [First] at h, fun _ _ _ h => by simp [Last] at h, fun h' => absurd h' h, by simp,
    fun _ _ _ => by simp [NoSrc]⟩

theorem first_src {adj : Bool} {P ts Q : List (Tree At)} {x : Tree At} {e : At} (hP : NoSrc P) (hQ : NoSrc Q)
    (h : First adj (P ++ (ts ++ Q)) x) (he : x.info.src = some e) : First adj ts x := by
  rcases first_append h with h | ⟨h, _⟩
  · rw [hP x h.1] at he; simp at he
  · rcases first_append h with h | ⟨h, _⟩
    · exact h
    · rw [hQ x h.1] at he; simp at he

theorem last_src {adj : Bool} {P ts Q : List (Tree At)} {x : Tree At} {e : At} (hP : NoSrc P) (hQ : NoSrc Q)
    (h : Last adj (P ++ (ts ++ Q)) x) (he : x.info.src = some e) : Last adj ts x := by
  rcases last_append h with ⟨h, _⟩ | h
  · rw [hP x h.1] at he; simp at he
  · rcases last_append h with ⟨h, _⟩ | h
    · exact h
    · rw [hQ x h.1] at he; simp at he

theorem row_mid {t : List Node} {P ts Q : List (Tree At)} (hP : NoSrc P) (hQ : NoSrc Q) (h : Row t ts) :
    Row t (P ++ (ts ++ Q)) :=
  row_append (row_noSrc hP) (row_append h (row_noSrc hQ) fun _ _ y _ hy _ _ _ h2 => by rw [hQ y hy.1] at h2; simp at h2)
    fun _ x _ hx _ _ _ h1 => by rw [hP x hx.1] at h1; simp at h1

/-- An element instance with its children. -/
theorem inst_sem {t : List Node} {O : AttrOracle} {mk : At → Bool} {fr : Info At → Prop} {n : Node} {c : List Fr} {i : Info At}
    {ts : List (Tree At)} (hs : i.src = some ⟨n, c⟩) (ho : Own t O mk i ⟨n, c⟩) (hc : passedAt c n.attrs = false ∨ (∃ id as k, n = .dyn id as k))
    (ih : Sem t O mk fr (.list n 0 c 0 (n.frag 0)) ts) : Sem t O mk fr (.node c n) [.mk i ts] := by
  have hx : ∀ {x : Tree At} {e : At}, x ∈ [Tree.mk i ts] → x.info.src = some e → e = ⟨n, c⟩ := fun h1 h2 => by
    rw [List.mem_singleton] at h1; subst h1
    simp only [Tree.info, hs, Option.some.injEq] at h2; exact h2.symm
  refine ⟨fun P hP x hx => ?_, ⟨fun _ _ h => by simp [First] at h, trivial⟩, fun _ _ _ h1 h2 y hy => ?_, fun _ _ _ h1 h2 y hy => ?_,
    fun _ _ _ h1 h2 => ?_, fun _ _ _ h1 h2 => ?_, fun _ => by simp, fun x h1 _ c' n' hg f rest hf => ?_, fun _ _ h => by simp at h⟩
  · rw [List.mem_singleton] at hx; subst hx
    refine .mk ⟨fun e he => ?_, fun h => by rw [hs] at h; simp at h⟩ (fun e he adj p hp => ?_) ih.row (ih.hang _ fun adj p hp => ?_)
    · rw [hs] at he; cases he; exact ho
    · rw [hs] at he; cases he; exact hP adj p hp
    · rcases hp with hp | ⟨rfl, hp⟩
      · rw [hs] at hp; cases hp; exact .here ho.isEl
      · exact .past ho.isEl rfl (hP false p hp)
  · cases hx h1.1 h2; exact hy
  · cases hx h1.1 h2; exact hy
  · cases hx h1.1 h2; exact .el ho.isEl
  · cases hx h1.1 h2; exact .el ho.isEl
  · simp only [RTg.node.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    subst hf
    cases n with
    | el _ _ as _ =>
      rcases hc with hc | hc
      · simp only [passedAt, Node.attrs] at hc; simp [hide, hc]
      · obtain ⟨_, _, _, h⟩ := hc; simp at h
    | _ => rfl

theorem passes_first {t : List Node} {adj : Bool} {o : Node} {fi : Nat} {c : List Fr} {x : Option At}
    (h : Exit t .bwd adj o fi c x) : Beyond t .bwd adj (⟨o, fi, 0⟩ :: c) x :=
  beyond_of_exit (by simp [Passes, beside, endsList]) h

/-- A block that renders one of its fragments. -/
theorem block_sem {t : List Node} {O : AttrOracle} {mk : At → Bool} {fr : Info At → Prop} {n : Node} {c : List Fr} {i : Nat}
    {f : List Node} {ts : List (Tree At)} (hb : n.isBlock = true) (hi : n.frags[i]? = some (some f))
    (ih : Sem t O mk fr (.list n i c 0 f) ts) (he : ends c n = true → endsList n i c 0 f = true) :
    Sem t O mk fr (.node c n) ts := by
  have hthr : n.through = true := by cases n <;> simp [Node.isBlock] at hb <;> rfl
  refine ⟨fun P hP => ih.hang P fun adj p hp => .through (f := ⟨n, i, 0⟩) hthr (hP adj p hp), ih.row,
    fun adj x e h1 h2 y hy => ih.before adj x e h1 h2 y (passes_first (.inl ⟨.inl hb, hy⟩)),
    fun adj x e h1 h2 y hy => ih.after adj x e h1 h2 y (.inl ⟨.inl hb, hy⟩),
    fun adj x e h1 h2 => .frag hb hi (found_unhide _ _ (ih.hasF adj x e h1 h2)),
    fun adj x e h1 h2 => .frag hb hi (found_unhide _ _ (ih.hasB adj x e h1 h2)), fun h => ih.ne (he h), fun _ _ _ _ _ hg _ _ _ => ?_,
    fun _ _ h => by simp at h⟩
  simp only [RTg.node.injEq] at hg; obtain ⟨_, rfl⟩ := hg
  cases n <;> simp [Node.isBlock] at hb <;> rfl

/-- One iteration of an each block. -/
theorem iter_sem {t : List Node} {O : AttrOracle} {mk : At → Bool} {fr : Info At → Prop} {i : Nat} {b : List Node}
    {a : Option (List Node)} {c : List Fr} {ts : List (Tree At)} (_hw : InT t ⟨.each i b a, c⟩)
    (ih : Sem t O mk fr (.list (.each i b a) 0 c 0 b) ts) : Sem t O mk fr (.iter c (.each i b a) b) ts :=
  ⟨ih.hang, ih.row, fun adj x e h1 h2 y hy => ih.before adj x e h1 h2 y (passes_first hy), ih.after,
    fun adj x e h1 h2 => .frag rfl rfl (found_unhide _ _ (ih.hasF adj x e h1 h2)),
    fun adj x e h1 h2 => .frag rfl rfl (found_unhide _ _ (ih.hasB adj x e h1 h2)), ih.ne, fun _ _ _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩

/-- **What is rendered agrees with the searches** (sec-ancestorelements, sec-possibleelementsiblings): for
    every possible render of a place of the template. -/
theorem rend_sem {t : List Node} {O : AttrOracle} {mk : At → Bool} {fr : Info At → Prop} (hfr : ∀ i, fr i → i.src = none)
    {g : RTg} {F : List (Tree At)} (h : Rend t O mk fr g F) : g.WF t → Sem t O mk fr g F := by
  induction h with
  | @el c id tag as k d ts hp hA _ ih =>
    intro hw
    exact inst_sem rfl ⟨hw, rfl, rfl, hA, .inl ⟨_, _, _, rfl⟩⟩ (.inl hp) (ih ⟨hw, _, rfl, rfl⟩)
  | slotNone hp => intro _; exact sem_nil (by simp [RTg.Ends, ends, hp])
  | @slotIn c id tag as k d ts P Q w hp hA hw' _ _ _ ih ihP ihQ =>
    intro hw
    have hP := ihP (fun h => by obtain ⟨_, _, _, _, h⟩ := h; simp at h)
    have hQ := ihQ (fun h => by obtain ⟨_, _, _, _, h⟩ := h; simp at h)
    have nP := hP.deco _ _ rfl
    have nQ := hQ.deco _ _ rfl
    have hi := inst_sem (t := t) (O := O) (mk := mk) (fr := fr) (n := .el id tag as k) (c := c)
      (i := { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := mk ⟨.el id tag as k, c⟩ }) (ts := ts) rfl
      ⟨hw, rfl, rfl, hA, .inl ⟨_, _, _, rfl⟩⟩
    have hsrc : ∀ {x : Tree At} {e : At}, x ∈ [Tree.mk w (P ++ .mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := mk ⟨.el id tag as k, c⟩ } ts :: Q)] →
        x.info.src = some e → False := fun h1 h2 => by
      rw [List.mem_singleton] at h1; subst h1
      simp only [Tree.info, hfr w hw'] at h2; simp at h2
    have hts := ih ⟨hw, _, rfl, rfl⟩
    refine ⟨fun P0 hP0 x hx => ?_, ⟨fun _ _ h => by simp [First] at h, trivial⟩, fun _ _ _ h1 h2 => (hsrc h1.1 h2).elim,
      fun _ _ _ h1 h2 => (hsrc h1.1 h2).elim, fun _ _ _ h1 h2 => (hsrc h1.1 h2).elim, fun _ _ _ h1 h2 => (hsrc h1.1 h2).elim,
      fun _ => by simp, fun x h1 h2 => ?_, fun _ _ h => by simp at h⟩
    · rw [List.mem_singleton] at hx; subst hx
      refine .mk ⟨fun e he => by rw [hfr w hw'] at he; simp at he, fun _ => hw'⟩ (fun e he => by rw [hfr w hw'] at he; simp at he)
        (row_mid (ts := [_]) nP nQ ⟨fun _ _ h => by simp [First] at h, trivial⟩) fun x hx => ?_
      rcases List.mem_append.mp hx with hx | hx
      · exact hP.hang _ (fun _ _ _ h => absurd rfl h) x hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · refine .mk ⟨fun e he => ?_, fun h => by simp at h⟩ (fun e he adj p hp => ?_) hts.row (hts.hang _ fun adj p hp => ?_)
          · cases he; exact ⟨hw, rfl, rfl, hA, .inl ⟨_, _, _, rfl⟩⟩
          · cases he
            rcases hp with hp | ⟨rfl, hp⟩
            · rw [hfr w hw'] at hp; simp at hp
            · exact hP0 false p hp
          · rcases hp with hp | ⟨rfl, hp⟩
            · cases hp; exact .here (f := ⟨_, 0, 0⟩) rfl
            · rcases hp with hp | ⟨_, hp⟩
              · rw [hfr w hw'] at hp; simp at hp
              · exact .past (f := ⟨_, 0, 0⟩) rfl rfl (hP0 false p hp)
        · exact hQ.hang _ (fun _ _ _ h => absurd rfl h) x hx
    · rcases hx : x.info.src with _ | e
      · rw [hx] at h2; simp at h2
      · exact (hsrc h1 hx).elim
  | dynNone => intro _; exact sem_nil (by simp [RTg.Ends, ends])
  | @dyn c id as k d ts tag hA _ ih =>
    intro hw
    exact inst_sem rfl ⟨hw, rfl, rfl, hA, .inr rfl⟩ (.inr ⟨_, _, _, rfl⟩) (ih ⟨hw, _, rfl, rfl⟩)
  | @condNone c i fs h =>
    intro _
    refine sem_nil ?_
    have key : ∀ (n : Node) (l : List (Option (List Node))) (j : Nat), none ∈ l → endsFrags n c j l = false := by
      intro n l
      induction l with
      | nil => intro _ h; simp at h
      | cons a l ih =>
        intro j h
        rw [endsFrags]
        rcases List.mem_cons.mp h with rfl | h
        · rfl
        · rw [ih _ h, Bool.and_false]
    rcases h with h | rfl
    · simp [RTg.Ends, ends, key _ _ _ h]
    · simp [RTg.Ends, ends]
  | @cond c id i fs f ts hi _ ih =>
    intro hw
    exact block_sem rfl hi (ih ⟨hw, _, hi, rfl⟩) (fun h => by
      simp only [ends, Bool.and_eq_true] at h
      have key : ∀ (l : List (Option (List Node))) (j k : Nat), endsFrags (.cond id fs) c j l = true → l[k]? = some (some f) →
          endsList (.cond id fs) (j + k) c 0 f = true := by
        intro l
        induction l with
        | nil => intro _ _ _ h; simp at h
        | cons a l ih =>
          intro j k h1 h2
          rw [endsFrags, Bool.and_eq_true] at h1
          cases k with
          | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h2; subst h2; exact h1.1
          | succ k => rw [show j + (k + 1) = j + 1 + k by omega]; exact ih _ _ h1.2 (by simpa using h2)
      simpa using key fs 0 i h.2 hi)
  | eachNone => intro _; exact sem_nil (by simp [RTg.Ends, ends, endsOpt])
  | @eachAlt c i b a ts _ ih =>
    intro hw
    exact block_sem (n := .each i b (some a)) (i := 1) rfl rfl (ih ⟨hw, _, rfl, rfl⟩) (fun h => by
      simp only [ends, endsOpt, Bool.and_eq_true] at h; exact h.2)
  | @eachIter c i b a ts _ ih =>
    intro hw
    have ih := ih ⟨hw, _, _, rfl⟩
    refine ⟨fun P hP => ih.hang P fun adj p hp => .through (f := ⟨_, 0, 0⟩) rfl (hP adj p hp), ih.row,
      fun adj x e h1 h2 y hy => ih.before adj x e h1 h2 y (.inl ⟨.inl rfl, hy⟩),
      fun adj x e h1 h2 y hy => ih.after adj x e h1 h2 y (.inl ⟨.inl rfl, hy⟩), ih.hasF, ih.hasB,
      fun h => ih.ne (by simp only [RTg.Ends, ends, Bool.and_eq_true] at h; exact h.1), fun _ _ _ _ _ hg _ _ _ => ?_, fun _ _ h => by simp at h⟩
    simp only [RTg.node.injEq] at hg; obtain ⟨_, rfl⟩ := hg; rfl
  | @wrap c i k ks r ts _ ih =>
    intro hw
    have hr : Wr (.wrap i k ks r) := ⟨_, _, _, _, rfl⟩
    have ih := ih fun _ => hw
    refine ⟨fun P hP => ih.hang P fun adj p hp _ => hP adj p hp, ih.row, fun adj x e h1 h2 y hy => ih.before adj x e h1 h2 y ⟨hr, hy⟩,
      fun adj x e h1 h2 y hy => ih.after adj x e h1 h2 y ⟨hr, hy⟩, fun adj x e h1 h2 => ih.hasF adj x e h1 h2 hr,
      fun adj x e h1 h2 => ih.hasB adj x e h1 h2 hr, fun h => by simp [RTg.Ends, ends] at h, fun _ _ _ _ _ hg _ _ _ => ?_, fun _ _ h => by simp at h⟩
    simp only [RTg.node.injEq] at hg; obtain ⟨_, rfl⟩ := hg; rfl
  | snippet => intro _; exact sem_nil (by simp [RTg.Ends, ends])
  | head => intro _; exact sem_nil (by simp [RTg.Ends, ends])
  | text => intro _; exact sem_nil (by simp [RTg.Ends, ends])
  | nil => intro _; exact sem_nil (by simp [RTg.Ends, endsList])
  | @cons o fi c j m ms ts1 ts2 _ _ ih1 ih2 =>
    rintro ⟨hw, ns, hf, hd⟩
    obtain ⟨f1, f2, f3⟩ := frag_take hf hd
    have hm : ns[j]? = some m := by
      have := congrArg List.head? hd
      rwa [List.head?_drop] at this
    have ih1 := ih1 (.kid hw hf hm)
    have ih2 := ih2 ⟨hw, ns, hf, by rw [← f3, frag_of hf]⟩
    have hhide : ∀ x ∈ ts1, x.info.src.isSome = true → hide o m = m := fun x hx hs => ih1.shown x hx hs _ _ rfl _ _ rfl
    refine ⟨fun P hP x hx => ?_, row_append ih1.row ih2.row fun adj x y hx hy e e' he he' => ⟨?_, ?_⟩, fun adj x e hx he y hy => ?_,
      fun adj x e hx he y hy => ?_, fun adj x e hx he => ?_, fun adj x e hx he => ?_, fun h => ?_, fun _ _ _ _ _ h => by simp at h,
      fun _ _ h => by simp at h⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact ih1.hang P (fun adj p hp => up_idx (hP adj p hp) j) x hx
      · exact ih2.hang P hP x hx
    · refine ih1.after adj x e hx he _ (.beside ?_)
      have := ih2.hasF adj y e' hy he'
      simpa only [besideTg, beside, f3, RTg.Has] using this
    · refine ih2.before adj y e' hy he' _ (.beside ?_)
      have h1 := ih1.hasB adj x e hx he
      simp only [besideTg, beside]
      rw [f1, List.map_append, List.map_cons, List.map_nil, hhide x hx.1 (by rw [he]; rfl)]
      exact found_last _ _ (by rw [List.length_map, f2, Nat.zero_add]; exact h1)
    · rcases first_append hx with hx | ⟨hx, h0⟩
      · exact ih1.before adj x e hx he y hy
      · refine ih2.before adj x e hx he y (beyond_next hf hd (fun ha => ?_) hy)
        exact Bool.eq_false_iff.mpr fun h => ih1.ne h (h0 ha)
    · rcases last_append hx with ⟨hx, h0⟩ | hx
      · refine ih1.after adj x e hx he y (beyond_of_exit ?_ hy)
        simp only [Passes, beside, f3, endsList_hide]
        cases adj with
        | true =>
          have : endsList o fi c (j + 1) ms = false := Bool.eq_false_iff.mpr fun h => ih2.ne h (h0 rfl)
          simp [this]
        | false => rfl
      · exact ih2.after adj x e hx he y hy
    · simp only [RTg.Has, List.map_cons]
      rcases first_append hx with hx | ⟨hx, h0⟩
      · rw [hhide x hx.1 (by rw [he]; rfl)]; exact .first (fun h => by simp at h) (ih1.hasF adj x e hx he)
      · refine .rest (fun _ ha => ?_) (ih2.hasF adj x e hx he)
        rw [ends_hide]; exact Bool.eq_false_iff.mpr fun h => ih1.ne h (h0 ha)
    · simp only [RTg.Has, List.map_cons]
      rcases last_append hx with ⟨hx, h0⟩ | hx
      · rw [hhide x hx.1 (by rw [he]; rfl)]
        refine .first (fun _ ha => ?_) (ih1.hasB adj x e hx he)
        rw [endsList_hide]; exact Bool.eq_false_iff.mpr fun h => ih2.ne h (h0 ha)
      · exact .rest (fun h => by simp at h) (ih2.hasB adj x e hx he)
    · simp only [RTg.Ends, endsList, Bool.or_eq_true] at h
      intro h0
      rw [List.append_eq_nil_iff] at h0
      exact h.elim (fun h => ih1.ne h h0.1) (fun h => ih2.ne h h0.2)
  | @iterOne c n b ts _ ih =>
    rintro ⟨hw, i, a, rfl⟩
    have ih := ih ⟨hw, _, rfl, rfl⟩
    exact iter_sem hw ih
  | @iterMore c n b ts ts' _ _ ih1 ih2 =>
    rintro ⟨hw, i, a, rfl⟩
    have ih1 := iter_sem hw (ih1 ⟨hw, _, rfl, rfl⟩)
    have ih2 := ih2 ⟨hw, _, _, rfl⟩
    refine ⟨fun P hP x hx => ?_, row_append ih1.row ih2.row fun adj x y hx hy e e' he he' => ⟨?_, ?_⟩, fun adj x e hx he y hy => ?_,
      fun adj x e hx he y hy => ?_, fun adj x e hx he => ?_, fun adj x e hx he => ?_, fun h h0 => ?_, fun _ _ _ _ _ h => by simp at h,
      fun _ _ h => by simp at h⟩
    · exact (List.mem_append.mp hx).elim (ih1.hang P hP x) (ih2.hang P hP x)
    · exact ih1.after adj x e hx he _ (.inr (.inl ⟨rfl, ⟨_, _, _, rfl⟩, ih2.hasF adj y e' hy he'⟩))
    · exact ih2.before adj y e' hy he' _ (.inr (.inl ⟨rfl, ⟨_, _, _, rfl⟩, ih1.hasB adj x e hx he⟩))
    · rcases first_append hx with hx | ⟨hx, _⟩
      · exact ih1.before adj x e hx he y hy
      · exact ih2.before adj x e hx he y hy
    · rcases last_append hx with ⟨hx, _⟩ | hx
      · exact ih1.after adj x e hx he y hy
      · exact ih2.after adj x e hx he y hy
    · rcases first_append hx with hx | ⟨hx, _⟩
      · exact ih1.hasF adj x e hx he
      · exact ih2.hasF adj x e hx he
    · rcases last_append hx with ⟨hx, _⟩ | hx
      · exact ih1.hasB adj x e hx he
      · exact ih2.hasB adj x e hx he
    · rw [List.append_eq_nil_iff] at h0; exact ih1.ne h h0.1
  | @layDeco c n P _ ih =>
    intro hw
    have ih := ih hw
    exact ⟨ih.hang, ih.row, ih.before, ih.after, ih.hasF, ih.hasB, fun h => h.elim, fun _ _ _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  | @layGrp c n P ts Q _ _ _ ihP ih ihQ =>
    intro hw
    have hP := ihP hw
    have ih := ih hw
    have hQ := ihQ hw
    have nP := hP.deco _ _ rfl
    have nQ := hQ.deco _ _ rfl
    refine ⟨fun P hP' x hx => ?_, row_mid nP nQ ih.row, fun adj x e h1 h2 => ih.before adj x e (first_src nP nQ h1 h2) h2,
      fun adj x e h1 h2 => ih.after adj x e (last_src nP nQ h1 h2) h2, fun adj x e h1 h2 => ih.hasF adj x e (first_src nP nQ h1 h2) h2,
      fun adj x e h1 h2 => ih.hasB adj x e (last_src nP nQ h1 h2) h2, fun h => h.elim, fun _ _ _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hP.hang P hP' x hx
    · exact (List.mem_append.mp hx).elim (ih.hang P hP' x) (hQ.hang P hP' x)
  | decoNil => intro _; exact sem_nil (fun h => h)
  | @decoCons c n w ts ds hw' _ _ ih1 ih2 =>
    intro hw
    have ih1 := ih1 hw
    have ih2 := ih2 hw
    have hn : NoSrc (.mk w ts :: ds) := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hfr w hw'
      · exact ih2.deco _ _ rfl x hx
    have no : ∀ {x : Tree At} {e : At}, x ∈ Tree.mk w ts :: ds → x.info.src = some e → False := fun h1 h2 => by rw [hn _ h1] at h2; simp at h2
    refine ⟨fun P hP x hx => ?_, row_noSrc hn, fun _ _ _ h1 h2 => (no h1.1 h2).elim, fun _ _ _ h1 h2 => (no h1.1 h2).elim,
      fun _ _ _ h1 h2 => (no h1.1 h2).elim, fun _ _ _ h1 h2 => (no h1.1 h2).elim, fun h => h.elim, fun _ _ _ _ _ h => by simp at h, fun _ _ _ => hn⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · refine .mk ⟨fun e he => by rw [hfr w hw'] at he; simp at he, fun _ => hw'⟩ (fun e he => by rw [hfr w hw'] at he; simp at he) ih1.row
        (ih1.hang _ fun adj p hp => ?_)
      rcases hp with hp | ⟨rfl, hp⟩
      · rw [hfr w hw'] at hp; simp at hp
      · exact hP false p hp
    · exact ih2.hang P hP x hx
  | @grpKids c i k ks r ts _ ih =>
    intro hw
    have hr : Wr (.wrap i k ks r) := ⟨_, _, _, _, rfl⟩
    have ih := ih ⟨hw hr, _, rfl, rfl⟩
    refine ⟨fun P hP => ih.hang P fun adj p hp => .through (f := ⟨_, 0, 0⟩) rfl (hP adj p hp (by simp)), ih.row,
      fun adj x e h1 h2 y hy => ih.before adj x e h1 h2 y (passes_first (.inl ⟨.inr hr, hy.2⟩)),
      fun adj x e h1 h2 y hy => ih.after adj x e h1 h2 y (.inl ⟨.inr hr, hy.2⟩),
      fun adj x e h1 h2 _ => .kids (found_unhide _ _ (ih.hasF adj x e h1 h2)),
      fun adj x e h1 h2 _ => .kids (found_unhide _ _ (ih.hasB adj x e h1 h2)), fun h => h.elim, fun _ _ _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  | @grpSnip c i k ks r s a ts hs ha _ ih =>
    intro hw
    have hr : Wr (.wrap i k ks r) := ⟨_, _, _, _, rfl⟩
    obtain ⟨hin, nm, kk, hk⟩ := (mem_decls t s a).mp ha
    obtain ⟨an, ac⟩ := a
    simp only at hk; subst hk
    have hsite : (⟨.wrap i k ks r, c⟩ : At) ∈ sites t s := (mem_sites t s _).mpr ⟨hw hr, hs⟩
    have ih := ih ⟨hin, _, rfl, rfl⟩
    refine ⟨fun P hP => ih.hang P fun adj p hp => .site (f := ⟨_, 0, 0⟩) rfl hsite (hP adj p hp (by simp)), ih.row,
      fun adj x e h1 h2 y hy => ih.before adj x e h1 h2 y (passes_first (.inr (.inr ⟨_, _, _, _, rfl, hsite, hy.2⟩))),
      fun adj x e h1 h2 y hy => ih.after adj x e h1 h2 y (.inr (.inr ⟨_, _, _, _, rfl, hsite, hy.2⟩)),
      fun adj x e h1 h2 _ => .snip hs ha (found_unhide _ _ (ih.hasF adj x e h1 h2)),
      fun adj x e h1 h2 _ => .snip hs ha (found_unhide _ _ (ih.hasB adj x e h1 h2)), fun h => h.elim, fun _ _ _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  | @grpRoot ts _ ih =>
    intro _
    have ih := ih ⟨.self, _, rfl, rfl⟩
    have hr : ¬ Wr (.root t) := by rintro ⟨_, _, _, _, h⟩; simp at h
    exact ⟨fun P hP => ih.hang P fun adj p hp => .through (f := ⟨_, 0, 0⟩) rfl (hP adj p hp (by simp)), ih.row,
      fun _ _ _ _ _ _ hy => absurd hy.1 hr, fun _ _ _ _ _ _ hy => absurd hy.1 hr, fun _ _ _ _ _ h => absurd h hr,
      fun _ _ _ _ _ h => absurd h hr, fun h => h.elim, fun _ _ _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩

end SvelteStyle.Pkg17Styling06
