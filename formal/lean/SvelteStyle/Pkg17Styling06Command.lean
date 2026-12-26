/-
  Annex D.8 (SvelteStyle), work package 17-styling-06: the subcommand `css-structure` of `svelte-model`
  (sec-annex-d-style-executable). It reads a style sheet from its source text, analyzes it against a template
  with components, `{@html ...}` tags, snippets and `svelte:head` (`prune`, `warnings`), renders a page with the
  component (`pageOf`) and applies the effective rules to every element of the page. `page_ok`: every page that
  it renders is a possible page (`Page`), so the theorems of `Pkg17Styling06*.lean` are about it; a page with
  instances of the component side by side is rendered by `anyPageOf`, and `any_page_ok` says that it is one of
  `AnyPage`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling06Any

namespace SvelteStyle.Pkg17Styling06

open SvelteStyle SvelteCore SvelteSyntax SvelteStyle.Pkg17Styling01
open Lean (Json ToJson FromJson toJson fromJson?)

/-- What a component, a render tag, an `{@html ...}` tag or the page shows at a place: an element of its own, the
    children that the template gives it (for the page: an instance of the component), or a snippet of the
    component (sec-css-analysis-template). -/
inductive Lay where
  | own (tag : String) (cls : String) (kids : List Lay)
  | kids
  | snip (s : Nat)
deriving Repr, Inhabited, FromJson

/-- The choices of a concrete page (sec-css-analysis-template), by the numbers of the nodes: the fragment that a
    block shows, the iterations of an each block (0 for its `{:else}` fragment), the name of a
    `svelte:element` (nothing without one), what a component or tag shows, and the page around the component. -/
structure World where
  pick : List (Nat × Nat) := []
  count : List (Nat × Nat) := []
  names : List (Nat × String) := []
  lays : List (Nat × List Lay) := []
  page : List Lay := [.kids]
deriving FromJson

/-- What is to be rendered (sec-css-analysis-template). -/
inductive ETg where
  | node (c : List Fr) (n : Node)
  | list (o : Node) (fi : Nat) (c : List Fr) (j : Nat) (ms : List Node)
  | iter (c : List Fr) (n : Node) (b : List Node) (k : Nat)
  | lay (c : List Fr) (n : Node) (ls : List Lay)
  | grp (c : List Fr) (n : Node) (l : Lay)
  | page (ls : List Lay)
  | inst

/-- The place of `Rend` (sec-css-analysis-template). -/
def ETg.tg (t : List Node) : ETg → RTg
  | .node c n => .node c n
  | .list o fi c j ms => .list o fi c j ms
  | .iter c n b _ => .iter c n b
  | .lay c n _ => .lay c n
  | .grp c n _ => .grp c n
  | .page _ => .lay [] (.root t)
  | .inst => .grp [] (.root t)

/-- An element of the other component or of the page
    (sec-css-analysis-template). -/
def Lay.isOwn : Lay → Bool
  | .own .. => true
  | _ => false

/-- The attributes of an element whose attributes are all texts (sec-attribute-runtime-client). -/
def texts : List Attr → Option (List (String × String))
  | [] => some []
  | .attr n (.text s) :: as => (texts as).map ((n, s) :: ·)
  | _ :: _ => none

/-- An element that is not an element instance
    (sec-styling-terms). -/
def ownInfo (tag cls : String) : Info At := { tag, attrs := if cls.isEmpty then [] else [("class", cls)] }

/-- The render of a place with the choices `W` (`Rend`, sec-css-analysis-template): nothing if a choice is not
    possible, if an attribute is not a text or if the fuel ends. -/
def render (W : World) (t : List Node) (mk : At → Bool) : Nat → ETg → Option (List (Tree At))
  | 0, _ => none
  | fuel + 1, g =>
    match g with
    | .node c n =>
      match n with
      | .el id tag as k =>
        if passedAt c as then some []
        else do
          let d ← texts as
          let ts ← render W t mk fuel (.list (.el id tag as k) 0 c 0 k)
          some [.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := mk ⟨.el id tag as k, c⟩ } ts]
      | .dyn id as k =>
        match W.names.lookup id with
        | none => some []
        | some tag => do
          let d ← texts as
          let ts ← render W t mk fuel (.list (.dyn id as k) 0 c 0 k)
          some [.mk { tag, attrs := d, src := some ⟨.dyn id as k, c⟩, bears := mk ⟨.dyn id as k, c⟩ } ts]
      | .cond id fs =>
        let k := (W.pick.lookup id).getD fs.length
        match fs[k]? with
        | some (some f) => render W t mk fuel (.list (.cond id fs) k c 0 f)
        | _ => if fs.any Option.isNone || fs.isEmpty then some [] else none
      | .each id b a =>
        match (W.count.lookup id).getD 0, a with
        | 0, none => some []
        | 0, some a => render W t mk fuel (.list (.each id b (some a)) 1 c 0 a)
        | k + 1, a => render W t mk fuel (.iter c (.each id b a) b k)
      | .wrap i k ks r => render W t mk fuel (.lay c (.wrap i k ks r) ((W.lays.lookup i).getD []))
      | .snippet .. | .head _ | .text => some []
      | .root _ => none
    | .list _ _ _ _ [] => some []
    | .list o fi c j (m :: ms) => do
      let ts ← render W t mk fuel (.node (⟨o, fi, j⟩ :: c) m)
      let ts' ← render W t mk fuel (.list o fi c (j + 1) ms)
      some (ts ++ ts')
    | .iter c n b 0 => render W t mk fuel (.list n 0 c 0 b)
    | .iter c n b (k + 1) => do
      let ts ← render W t mk fuel (.list n 0 c 0 b)
      let ts' ← render W t mk fuel (.iter c n b k)
      some (ts ++ ts')
    | .lay _ _ [] | .page [] => some []
    | .lay c n (.own tag cls ks :: ls) => do
      let ts ← render W t mk fuel (.lay c n ks)
      let ds ← render W t mk fuel (.lay c n ls)
      some (.mk (ownInfo tag cls) ts :: ds)
    | .page (.own tag cls ks :: ls) => do
      let ts ← render W t mk fuel (.page ks)
      let ds ← render W t mk fuel (.page ls)
      some (.mk (ownInfo tag cls) ts :: ds)
    | .lay c n (l :: ls) =>
      if ls.all Lay.isOwn then do
        let ts ← render W t mk fuel (.grp c n l)
        let ds ← render W t mk fuel (.lay c n ls)
        some (ts ++ ds)
      else none
    | .page (_ :: ls) =>
      if ls.all Lay.isOwn then do
        let ts ← render W t mk fuel .inst
        let ds ← render W t mk fuel (.page ls)
        some (ts ++ ds)
      else none
    | .grp c n l =>
      match n, l with
      | .wrap i k ks r, .kids => render W t mk fuel (.list (.wrap i k ks r) 0 c 0 ks)
      | .wrap i k ks r, .snip s =>
        if (mayRender t (.wrap i k ks r)).contains s then
          match decls t s with
          | a :: _ => render W t mk fuel (.list a.node 0 a.ctx 0 (a.node.frag 0))
          | [] => none
        else none
      | _, _ => none
    | .inst => render W t mk fuel (.list (.root t) 0 [] 0 t)

/-- The elements of the other components and of the page: they are not element instances and do not bear the
    scope of the component (css.scope.per-component). -/
def Other (i : Info At) : Prop := i.src = none ∧ i.bears = false

theorem texts_ok (O : AttrOracle) : ∀ (as : List Attr) (d : List (String × String)), texts as = some d → AttrsOK O as d
  | [], d, h => by
    simp only [texts, Option.some.injEq] at h; subst h
    intro n w hw; simp at hw
  | a :: as, d, h => by
    cases a with
    | attr n v =>
      cases v with
      | text s =>
        simp only [texts, Option.map_eq_some_iff] at h
        obtain ⟨d', h1, rfl⟩ := h
        have ih := texts_ok O as d' h1
        intro n' w hw
        by_cases hn : ciEq n n' = true
        · simp only [List.find?_cons, hn, Option.map_some, Option.some.injEq] at hw
          exact ⟨.text s, by simp [firstAttr, hn], by simp [AValOK, hw]⟩
        · simp only [List.find?_cons, hn] at hw
          obtain ⟨v, h2, h3⟩ := ih n' w hw
          exact ⟨v, by simp [firstAttr, hn, h2], h3⟩
      | _ => simp [texts] at h
    | _ => simp [texts] at h

variable {W : World} {t : List Node} {O : AttrOracle} {mk : At → Bool}

theorem lay_push {c : List Fr} {n : Node} {w : Info At} {ts F : List (Tree At)} (hw : Other w) (h1 : Rend t O mk Other (.lay c n) ts)
    (h2 : Rend t O mk Other (.lay c n) F) : Rend t O mk Other (.lay c n) (.mk w ts :: F) := by
  cases h2 with
  | layDeco h => exact .layDeco (.decoCons hw h1 h)
  | layGrp hP h hQ => exact .layGrp (.decoCons hw h1 hP) h hQ

/-- **What is rendered is a possible render** (sec-css-analysis-template). -/
theorem render_ok : ∀ (fuel : Nat) (g : ETg) (F : List (Tree At)), render W t mk fuel g = some F → Rend t O mk Other (g.tg t) F ∧
    (∀ c n ls, g = .lay c n ls → ls.all Lay.isOwn = true → Rend t O mk Other (.deco c n) F) ∧
    ∀ ls, g = .page ls → ls.all Lay.isOwn = true → Rend t O mk Other (.deco [] (.root t)) F := by
  intro fuel
  induction fuel with
  | zero => intro g F h; simp [render] at h
  | succ fuel ih =>
    intro g F h
    have rec1 : ∀ {g F}, render W t mk fuel g = some F → Rend t O mk Other (g.tg t) F := fun h => (ih _ _ h).1
    cases g with
    | node c n =>
      refine ⟨?_, fun _ _ _ h => by simp at h, fun _ h => by simp at h⟩
      cases n with
      | el id tag as k =>
        simp only [render] at h
        split at h
        · rename_i hp; cases h; exact .slotNone hp
        · rename_i hp
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨d, h1, ts, h2, rfl⟩ := h
          exact .el (by simpa using hp) (texts_ok O _ _ h1) (rec1 h2)
      | dyn id as k =>
        simp only [render] at h
        split at h
        · cases h; exact .dynNone
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨d, h1, ts, h2, rfl⟩ := h
          exact .dyn _ (texts_ok O _ _ h1) (rec1 h2)
      | cond id fs =>
        simp only [render] at h
        split at h
        · rename_i f hf; exact .cond hf (rec1 h)
        · split at h
          · rename_i hn
            cases h
            refine .condNone ?_
            simp only [Bool.or_eq_true, List.any_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hn
            exact hn.imp (fun ⟨x, h1, h2⟩ => h2 ▸ h1) (fun h => h)
          · simp at h
      | each id b a =>
        simp only [render] at h
        split at h
        · cases h; exact .eachNone
        · exact .eachAlt (rec1 h)
        · exact .eachIter (rec1 h)
      | wrap i k ks r => simp only [render] at h; exact .wrap (rec1 h)
      | snippet => simp only [render, Option.some.injEq] at h; subst h; exact .snippet
      | head => simp only [render, Option.some.injEq] at h; subst h; exact .head
      | text => simp only [render, Option.some.injEq] at h; subst h; exact .text
      | root => simp [render] at h
    | list o fi c j ms =>
      refine ⟨?_, fun _ _ _ h => by simp at h, fun _ h => by simp at h⟩
      cases ms with
      | nil => simp only [render, Option.some.injEq] at h; subst h; exact .nil
      | cons m ms =>
        simp only [render, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨ts, h1, ts', h2, rfl⟩ := h
        exact .cons (rec1 h1) (rec1 h2)
    | iter c n b k =>
      refine ⟨?_, fun _ _ _ h => by simp at h, fun _ h => by simp at h⟩
      cases k with
      | zero => simp only [render] at h; exact .iterOne (rec1 h)
      | succ k =>
        simp only [render, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨ts, h1, ts', h2, rfl⟩ := h
        exact .iterMore (rec1 h1) (rec1 h2)
    | lay c n ls =>
      cases ls with
      | nil =>
        simp only [render, Option.some.injEq] at h; subst h
        exact ⟨.layDeco .decoNil, fun _ _ _ h _ => by cases h; exact .decoNil, fun _ h => by simp at h⟩
      | cons l ls =>
        by_cases hl : l.isOwn = true
        · obtain ⟨tag, cls, ks, rfl⟩ : ∃ tag cls ks, l = .own tag cls ks := by
            cases l <;> simp [Lay.isOwn] at hl
            exact ⟨_, _, _, rfl⟩
          simp only [render, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨ts, h1, ds, h2, rfl⟩ := h
          refine ⟨lay_push ⟨rfl, rfl⟩ (rec1 h1) (rec1 h2), fun c' n' ls' he hall => ?_, fun _ h => by simp at h⟩
          simp only [ETg.lay.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          simp only [List.all_cons, Bool.and_eq_true] at hall
          exact .decoCons ⟨rfl, rfl⟩ (rec1 h1) ((ih _ _ h2).2.1 _ _ _ rfl hall.2)
        · have hr : render W t mk (fuel + 1) (.lay c n (l :: ls)) = if ls.all Lay.isOwn then do
              let ts ← render W t mk fuel (.grp c n l)
              let ds ← render W t mk fuel (.lay c n ls)
              some (ts ++ ds)
            else none := by
            cases l with
            | own => simp [Lay.isOwn] at hl
            | _ => rw [render.eq_def]
          rw [hr] at h
          split at h
          · rename_i hall
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨ts, h1, ds, h2, rfl⟩ := h
            refine ⟨.layGrp (P := []) .decoNil (rec1 h1) ((ih _ _ h2).2.1 _ _ _ rfl hall), fun c' n' ls' he hall => ?_, fun _ h => by simp at h⟩
            simp only [ETg.lay.injEq] at he
            obtain ⟨rfl, rfl, rfl⟩ := he
            simp [hl] at hall
          · simp at h
    | page ls =>
      cases ls with
      | nil =>
        simp only [render, Option.some.injEq] at h; subst h
        exact ⟨.layDeco .decoNil, fun _ _ _ h => by simp at h, fun _ h _ => by cases h; exact .decoNil⟩
      | cons l ls =>
        by_cases hl : l.isOwn = true
        · obtain ⟨tag, cls, ks, rfl⟩ : ∃ tag cls ks, l = .own tag cls ks := by
            cases l <;> simp [Lay.isOwn] at hl
            exact ⟨_, _, _, rfl⟩
          simp only [render, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨ts, h1, ds, h2, rfl⟩ := h
          refine ⟨lay_push ⟨rfl, rfl⟩ (rec1 h1) (rec1 h2), fun _ _ _ h => by simp at h, fun ls' he hall => ?_⟩
          simp only [ETg.page.injEq] at he
          subst he
          simp only [List.all_cons, Bool.and_eq_true] at hall
          exact .decoCons ⟨rfl, rfl⟩ (rec1 h1) ((ih _ _ h2).2.2 _ rfl hall.2)
        · have hr : render W t mk (fuel + 1) (.page (l :: ls)) = if ls.all Lay.isOwn then do
              let ts ← render W t mk fuel .inst
              let ds ← render W t mk fuel (.page ls)
              some (ts ++ ds)
            else none := by
            cases l with
            | own => simp [Lay.isOwn] at hl
            | _ => rw [render.eq_def]
          rw [hr] at h
          split at h
          · rename_i hall
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨ts, h1, ds, h2, rfl⟩ := h
            refine ⟨.layGrp (P := []) .decoNil (rec1 h1) ((ih _ _ h2).2.2 _ rfl hall), fun _ _ _ h => by simp at h, fun ls' he hall => ?_⟩
            simp only [ETg.page.injEq] at he
            subst he
            simp [hl] at hall
          · simp at h
    | grp c n l =>
      refine ⟨?_, fun _ _ _ h => by simp at h, fun _ h => by simp at h⟩
      simp only [render] at h
      split at h
      · exact .grpKids (rec1 h)
      · split at h
        · rename_i hs
          split at h
          · rename_i a _ hd
            exact .grpSnip (List.contains_iff_mem.mp hs) (by rw [hd]; simp) (rec1 h)
          · simp at h
        · simp at h
      · simp at h
    | inst =>
      refine ⟨?_, fun _ _ _ h => by simp at h, fun _ h => by simp at h⟩
      simp only [render] at h
      exact .grpRoot (rec1 h)

/-- The page of the choices `W` (`Page`, sec-annex-d-style-executable), in the body of a document. -/
def pageOf (W : World) (t : List Node) (mk : At → Bool) : Option (Tree At) :=
  (render W t mk 1000 (.page W.page)).map (.mk (ownInfo "body" "") ·)

/-- **Every page that the command renders is a possible page** (sec-css-analysis-template): the theorems about
    `Page` hold for it, with `Other` for the elements that are not element instances. -/
theorem page_ok {D : Tree At} (h : pageOf W t mk = some D) : Page t O mk Other D := by
  unfold pageOf at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨F, h1, rfl⟩ := h
  exact .decoCons ⟨rfl, rfl⟩ (render_ok _ _ _ h1).1 .decoNil

mutual

/-- What one place of the page shows (`Shows`, sec-annex-d-style-executable); `inst` is one instance of the
    component. -/
def anyLay (inst : Option (List (Tree At))) : Lay → Option (List (Tree At))
  | .own tag cls ks => (anyLays inst ks).map fun ts => [.mk (ownInfo tag cls) ts]
  | .kids => inst
  | .snip _ => none

/-- What the page shows, with any number of instances of the component at one place (`Shows`,
    sec-annex-d-style-executable). -/
def anyLays (inst : Option (List (Tree At))) : List Lay → Option (List (Tree At))
  | [] => some []
  | l :: ls => do
    let ts ← anyLay inst l
    let ds ← anyLays inst ls
    some (ts ++ ds)

end

/-- The page of the choices `W` with instances of the component at any places (`AnyPage`,
    sec-annex-d-style-executable), in the body of a document. -/
def anyPageOf (W : World) (t : List Node) (mk : At → Bool) : Option (Tree At) :=
  (anyLays (render W t mk 1000 .inst) W.page).map (.mk (ownInfo "body" "") ·)

theorem anyLays_ok {inst : Option (List (Tree At))} (hi : ∀ F, inst = some F → Shows t mk Other (.grp [] (.root t)) F) :
    ∀ (ls : List Lay) (F : List (Tree At)), anyLays inst ls = some F → Shows t mk Other (.lay [] (.root t)) F
  | [], F, h => by simp only [anyLays, Option.some.injEq] at h; subst h; exact .layNil
  | l :: ls, F, h => by
    simp only [anyLays, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ts, h1, ds, h2, rfl⟩ := h
    have hd := anyLays_ok hi ls ds h2
    cases l with
    | own tag cls ks =>
      simp only [anyLay, Option.map_eq_some_iff] at h1
      obtain ⟨ts, h1, rfl⟩ := h1
      exact .layOwn ⟨rfl, rfl⟩ (anyLays_ok hi ks ts h1) hd
    | kids => exact .layGrp (hi ts h1) hd
    | snip => simp [anyLay] at h1

/-- **Every page of `anyPageOf` is one of `AnyPage`** (sec-css-analysis-template): `any_page_bears`,
    `any_page_only_own` and `any_page_own` hold for it. -/
theorem any_page_ok {D : Tree At} (h : anyPageOf W t mk = some D) : AnyPage t mk Other D := by
  unfold anyPageOf at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨F, h1, rfl⟩ := h
  refine .layOwn ⟨rfl, rfl⟩ (anyLays_ok (fun F hF => ?_) _ _ h1) .layNil
  have := (render_ok (O := ⟨fun _ _ => False⟩) _ _ _ hF).1
  exact rend_shows this trivial

/-- The input of `css-structure` (sec-annex-d-style-executable): the content of the `style` element, the template,
    and the choices of the page. -/
structure StructInput where
  content : String
  template : List Node := []
  world : World := {}
deriving FromJson

/-- The output of `css-structure` for one input (sec-annex-d-style-executable): whether the source has a syntax
    error; the hypotheses `distinct` (`Distinct`, `DistinctEls`) of the theorems; the codes of the early errors of
    the style sheet; the positions in the content of the complex selectors that are reported; the effective
    selectors; for each element of the template whether it is marked and whether it is inside `svelte:head`; and
    for each element of the page, in document order, its name, whether it bears the scope, and the properties
    that the effective rules give it. -/
def structRun (inp : StructInput) : Json :=
  let source := SvelteSyntax.Pkg17Styling01.styleSource (stringToCps inp.content)
  let start := "<style>".length
  let C : Build.Ctx := { S := source.toArray, ts := false, refs := {}, topLevel := fun _ => [] }
  match (Full.constructFull C SvelteSyntax.Pkg17Styling01.noExt).bind (·.styles.head?) with
  | none => Json.mkObj [("syntaxError", toJson true)]
  | some s =>
    let sheet := ofSheet s.sheet
    let t := inp.template
    let m := prune sheet t
    let rules := Pkg17Styling08.effectiveU sheet m
    let page : Json := match (pageOf inp.world t (marked sheet t)).or (anyPageOf inp.world t (marked sheet t)) with
      | none => Json.null
      | some D => toJson (((treePos [] D).drop 1).map fun p => Json.mkObj [("tag", toJson p.info.tag), ("scoped", toJson p.info.bears),
          ("props", toJson ((rules.filter fun r => r.sel.any fun c => matchCx Opq.none c p).flatMap (·.props)).eraseDups)])
    Json.mkObj [("syntaxError", toJson false), ("distinct", toJson (decide (Pkg17Styling05.Distinct sheet) && decide (DistinctEls t))),
      ("errors", toJson (sheetErrors sheet)), ("warnings", toJson ((warnings sheet t).map (· - start))),
      ("effective", toJson (rules.map fun r => listText "S" r.sel)),
      ("elements", toJson ((elements t).map fun e => Json.mkObj [("id", toJson e.id), ("head", toJson (inHead e.ctx)), ("scoped", toJson (marked sheet t e))])),
      ("page", page)]

/-- The subcommand `css-structure`: an array of `StructInput`, the outputs of `structRun`
    (sec-annex-d-style-executable). -/
def structCommand : SvelteCore.Command where
  name := "css-structure"
  summary := "the unused selectors, the scoped elements and a page of a component with components, {@html} tags, snippets and svelte:head (sec-css-analysis-template, sec-scoped-styles); input [{content, template, world}]"
  run j := do
    let xs ← j.getArr?
    let outs ← xs.mapM fun x => do
      let inp ← (fromJson? x : Except String StructInput)
      pure (structRun inp)
    pure (Json.arr outs)

end SvelteStyle.Pkg17Styling06
