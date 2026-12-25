/-
  Annex D.3 (SvelteStatic), work package 13-transitions-02: `check` on a component whose template
  is one element with transition and animate directives (transition.syntax, animate.syntax).
  See Pkg13Transitions02Quiet and spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg13Transitions02Quiet

namespace SvelteStatic.Pkg13Transitions02

open SvelteCore Pkg15Components02
open Pkg13Transitions01 (IsMotion IsTransition Reported NotSingleChunk Has Twice invalidValue_iff)
open Pkg91AnnexBLegacy01 (PlainName PlainExpr flatMap_nil filterMap_nil filter_nil
  kind_beq ThisAttr form_eq form_title form_slot attrFrags_js NoEvents)

/-- An expression that no rule outside the element rejects (`PlainExpr`), whose references are
    reads: it assigns no variable. -/
structure PlainRead (syn : JsSyntax) (st : JsStatic) (f : Js) : Prop extends PlainExpr syn st f where
  reads : ∀ r ∈ syn.references f, r.role = .read

/-- An element without content whose start tag has only attributes and `transition:`, `in:`,
    `out:` and `animate:` directives, with plain expressions, distinct attribute names and
    function references whose first name is plain. Nothing is assumed about the number, the
    order, the modifiers, the emptiness of the names or the form of the values of the
    directives. -/
structure PlainElement (syn : JsSyntax) (st : JsStatic) (e : Element) : Prop where
  form : RegularLike e
  children : e.children = []
  items : ∀ i ∈ e.attributes, (∃ a, i = .attribute a) ∨ ∃ d, i = .directive d ∧ IsMotion d.kind
  exprs : ∀ i ∈ e.attributes, ∀ f ∈ attrFrags [] [] i, PlainRead syn st f.js
  names : ∀ d, .directive d ∈ e.attributes → IsMotion d.kind → PlainName (firstSegment d.name)
  attrs : Ctx.laterDuplicates (e.attributes.filterMap Ctx.attrKey) = []

/-- Where the element stands: at the top level of the component, or as the content of a keyed each
    block `{#each expr as ctx (key)}` (animate.placement). -/
inductive Site where
  | top
  | inEach (expr ctx key : Js) (block : Span)

/-- The template with the element `e` at the site. -/
def Site.fragment : Site → Element → List Node
  | .top, e => [.element e]
  | .inEach x p k s, e => [.eachBlock ⟨x, some p, none, some k, [.element e], none, s⟩]

/-- The component without scripts, styles and `<svelte:options>` whose template is the element `e`
    at the site (sec-component-structure). -/
def Site.component (p : Site) (src : String) (ts : Bool) (e : Element) : Component :=
  { source := src, ts, scripts := [], styles := [], options := [], fragment := p.fragment e }

/-- The ancestors of the element at the site. -/
def Site.ancestors : Site → List Anc
  | .top => []
  | .inEach .. => [.block .each]

/-- The kind of the fragment of the element at the site: in the each block, the block is keyed and
    the element is its one significant node. -/
def Site.kind : Site → FragKind
  | .top => .root
  | .inEach .. => .eachBody true 1

/-- The expressions of the block of the site are plain, its context declares no name twice and no
    name that starts with `$`, and no white space follows the `{` of the block
    (each.opening-whitespace). -/
def Site.Plain (syn : JsSyntax) (st : JsStatic) (src : String) : Site → Prop
  | .top => True
  | .inEach x p k s => PlainRead syn st x ∧ PlainRead syn st p ∧ PlainRead syn st k ∧
      (∀ i ∈ st.boundNames p, i.name.startsWith "$" = false) ∧
      Ctx.frameDuplicates ⟨.each, identBindings .eachItem .each (st.boundNames p)⟩ = [] ∧
      (charAt src (s.start + 1)).any isJsWhitespace = false

section
variable {syn : JsSyntax} {st : JsStatic} (o : CheckOptions) {p : Site} {src : String} {ts : Bool}
  {e : Element}

theorem dup_eq {f g : Frame} (h : f.bindings = g.bindings) :
    Ctx.frameDuplicates f = Ctx.frameDuplicates g := by
  unfold Ctx.frameDuplicates; rw [h]

/-- What a fragment of the component is: the fragment of the element, the content of the element,
    or the root fragment with the block. -/
inductive SiteVisit (st : JsStatic) (p : Site) (e : Element) : FragVisit → Prop where
  | element {v : FragVisit} : v.kind = p.kind → v.nodes = [.element e] →
      v.ancestors = p.ancestors →
      (∀ fr, v.env.head? = some fr → fr.bindings = [] ∨ ∃ x q k s, p = .inEach x q k s ∧
        fr.bindings = identBindings .eachItem .each (st.boundNames q)) → SiteVisit st p e v
  | content {v : FragVisit} : v.nodes = [] →
      (∀ fr, v.env.head? = some fr → fr = contentFrame st e.form e.attributes []) →
      v.kind = .children e.form e.name (hasSlotAttr e.attributes) → SiteVisit st p e v
  | block {v : FragVisit} {x q k : Js} {s : Span} : p = .inEach x q k s → v.kind = .root →
      v.nodes = [.eachBlock ⟨x, some q, none, some k, [.element e], none, s⟩] →
      (∀ fr, v.env.head? = some fr → fr.bindings = []) → v.ancestors = [] → SiteVisit st p e v

theorem site_visit (hch : e.children = []) {v : FragVisit}
    (hv : v ∈ fragVisits st (p.component src ts e)) : SiteVisit st p e v := by
  obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
  cases hch
  cases p with
  | top =>
    have : fragVisits st (Site.top.component src ts ⟨form, name, nsp, attrs, [], ending, sp⟩) =
        [_, _] := rfl
    rw [this] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .element rfl rfl rfl (fun fr h => by cases h; exact .inl rfl)
    · cases List.mem_singleton.mp hv
      exact .content rfl (fun fr h => by cases h; rfl) rfl
  | inEach x q k s =>
    have : fragVisits st ((Site.inEach x q k s).component src ts
        ⟨form, name, nsp, attrs, [], ending, sp⟩) = [_, _, _] := rfl
    rw [this] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .block rfl rfl rfl (fun fr h => by cases h; rfl) rfl
    · rcases List.mem_cons.mp hv with rfl | hv
      · refine .element rfl rfl rfl (fun fr h => ?_)
        cases h
        refine .inr ⟨x, q, k, s, rfl, ?_⟩
        simp [eachFrame, fragDecls, nodeDecls]
      · cases List.mem_singleton.mp hv
        exact .content rfl (fun fr h => by cases h; rfl) rfl

theorem site_frag (he : PlainElement syn st e) (hp : p.Plain syn st src) {f : FragOcc}
    (hocc : f ∈ fragOccs st (p.component src ts e)) :
    PlainRead syn st f.js ∧ f.role ≠ .declaration ∧ f.place ≠ .moduleScript := by
  have h0 : fragOccs st (p.component src ts e) = (fragVisits st (p.component src ts e)).flatMap
      (fun v => v.nodes.flatMap (nodeFrags st v.env v.ancestors)) := rfl
  obtain ⟨v, hv, hf⟩ := List.mem_flatMap.mp (h0 ▸ hocc)
  clear h0
  cases site_visit he.children hv with
  | element _ hn _ _ =>
    rw [hn, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hf
    obtain ⟨i, hi, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨⟨g, hg, hj⟩, _, hrole⟩ := attrFrags_js hf
    refine ⟨hj ▸ he.exprs i hi g hg, hrole, ?_⟩
    rcases he.items i hi with ⟨a, rfl⟩ | ⟨d, rfl, _⟩
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
      intro h; cases h
    · unfold attrFrags at hf
      dsimp only at hf
      split at hf
      · cases hf
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
        intro h; cases h
  | content hn => rw [hn] at hf; cases hf
  | block hs _ hn _ =>
    subst hs
    rw [hn] at hf
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, nodeFrags, Option.toList_some,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨hp.1, (by intro h; cases h), by intro h; cases h⟩
    · exact ⟨hp.2.1, (by intro h; cases h), by intro h; cases h⟩
    · exact ⟨hp.2.2.1, (by intro h; cases h), by intro h; cases h⟩

theorem site_ref (he : PlainElement syn st e) (hp : p.Plain syn st src) {r : RefOcc}
    (hr : r ∈ refOccs syn st (p.component src ts e)) : PlainName r.name ∧ r.ref.role = .read := by
  unfold refOccs at hr
  dsimp only at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨f, hf, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨h1, _, h4⟩ := site_frag he hp hf
    have : ¬ (f.place == .moduleScript) = true := by
      intro h; apply h4; revert h; cases f.place <;> intro h <;> first | rfl | cases h
    rw [ite_eq_right this] at hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact ⟨h1.names x hx, h1.reads x hx⟩
  · obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp hr
    cases site_visit he.children hv with
    | content hn => rw [nameRefs, hn] at hr; cases hr
    | block _ _ hn => rw [nameRefs, hn] at hr; cases hr
    | element _ hn _ _ =>
      rw [nameRefs, hn] at hr
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hr
      rcases hr with hr | hr
      · split at hr
        · rename_i hc
          have := (Pkg15Components02.form_beq _ _).mp hc
          rcases he.form with h | h <;> rw [h] at this <;> cases this
        · cases hr
      · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
        rcases he.items i hi with ⟨a, rfl⟩ | ⟨d, rfl, hk⟩
        · cases hr
        · have := he.names d hi hk
          rcases hk with (hk | hk | hk) | hk <;> simp only [hk] at hr <;>
            (cases List.mem_singleton.mp hr; exact ⟨this, rfl⟩)

theorem content_nil (he : PlainElement syn st e) :
    Ctx.frameDuplicates (contentFrame st e.form e.attributes []) = [] := by
  have hl : letBindings st .fragment e.attributes = [] := by
    refine flatMap_nil fun i hi => ?_
    rcases he.items i hi with ⟨a, rfl⟩ | ⟨d, rfl, hk⟩
    · rfl
    · dsimp only
      rw [motion_ne hk (by decide)]; rfl
  have hl' : ∀ s, letBindings st s e.attributes = [] := by
    intro s
    refine flatMap_nil fun i hi => ?_
    rcases he.items i hi with ⟨a, rfl⟩ | ⟨d, rfl, hk⟩
    · rfl
    · dsimp only
      rw [motion_ne hk (by decide)]; rfl
  refine (dup_eq (g := ⟨.fragment, []⟩) ?_).trans rfl
  unfold contentFrame
  simp only [hl', plainFrame, fragDecls]
  split <;> rfl

/-- A component whose template is one plain element is quiet. -/
theorem site_quiet (he : PlainElement syn st e) (hp : p.Plain syn st src) :
    Quiet syn st (p.component src ts e) where
  scripts := rfl
  styles := rfl
  options := rfl
  names r hr := (site_ref he hp hr).1
  assigned r hr h := absurd (site_ref he hp hr).2 h
  declared f hf := (site_frag he hp hf).1.declared
  once f hf := (site_frag he hp hf).1.once
  await f hf := (site_frag he hp hf).1.await
  classes f hf := (site_frag he hp hf).1.classes
  labels f hf := (site_frag he hp hf).1.labels
  roles f hf := (site_frag he hp hf).2.1
  root := by cases p <;> (intro b hb; cases hb)
  binds v hv e' hn d hd := by
    cases site_visit he.children hv with
    | content h => rw [h] at hn; cases hn
    | block _ _ h => rw [h] at hn; cases List.mem_singleton.mp hn
    | element _ h =>
      rw [h] at hn; cases List.mem_singleton.mp hn
      rcases he.items _ hd with ⟨a, h⟩ | ⟨d', h, hk⟩
      · cases h
      · cases h; exact not_motion_bind hk
  frames v hv fr hfr := by
    cases site_visit he.children hv with
    | content _ h => rw [h fr hfr]; exact content_nil he
    | block _ _ _ h => unfold Ctx.frameDuplicates; rw [h fr hfr]; rfl
    | element _ _ _ h =>
      rcases h fr hfr with h' | ⟨x, q, k, s, rfl, h'⟩
      · unfold Ctx.frameDuplicates; rw [h']; rfl
      · exact (dup_eq h').trans hp.2.2.2.2.1
  contexts v hv b hn ctx hc := by
    cases site_visit he.children hv with
    | content h => rw [h] at hn; cases hn
    | block hs _ h =>
      subst hs
      rw [h] at hn; cases List.mem_singleton.mp hn
      cases hc
      exact hp.2.2.2.1
    | element _ h => rw [h] at hn; cases List.mem_singleton.mp hn
  renders v hv t hn := by
    cases site_visit he.children hv with
    | content h => rw [h] at hn; cases hn
    | block _ _ h => rw [h] at hn; cases List.mem_singleton.mp hn
    | element _ h => rw [h] at hn; cases List.mem_singleton.mp hn
  attributes v hv e' hn := by
    cases site_visit he.children hv with
    | content h => rw [h] at hn; cases hn
    | block _ _ h => rw [h] at hn; cases List.mem_singleton.mp hn
    | element _ h => rw [h] at hn; cases List.mem_singleton.mp hn; exact he.attrs

end

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) {p : Site} {src : String} {ts : Bool}
  {e : Element}

/-- The rules of the whole template report nothing for one element without event attributes. -/
theorem site_wide (hch : e.children = []) (hev : NoEvents e.attributes) (hr : RegularLike e) :
    (mkCtx syn st o (p.component src ts e)).checkComponentWide = [] := by
  have hopt : e.form ≠ .options := by rcases hr with h | h <;> rw [h] <;> intro h <;> cases h
  have hel : ∀ f : Node → Option Element, (f (.element e) = some e) →
      (∀ b, f (.eachBlock b) = none) →
      (mkCtx syn st o (p.component src ts e)).visits.flatMap (fun v => v.nodes.filterMap f) = [e] := by
    intro f h1 h2
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    cases hch
    cases p with
    | top =>
      change ([[.element _], []] : List (List Node)).flatMap (fun l => l.filterMap f) = _
      simp [h1]
    | inEach x q k s =>
      change ([[.eachBlock _], [.element _], []] : List (List Node)).flatMap (fun l => l.filterMap f) = _
      simp [h1, h2]
  have hdrop : ∀ q : Element → Bool, ([e].filter q).drop 1 = [] := by
    intro q; cases h : q e <;> simp [h]
  unfold Ctx.checkComponentWide
  dsimp only
  rw [hel _ rfl (fun _ => rfl)]
  have ho : (mkCtx syn st o (p.component src ts e)).c.options = [] := rfl
  have hany : ∀ f : AttrItem → Bool, (∀ a, f (.attribute a) = Ctx.isEventAttribute a) →
      (∀ i, (∀ a, i ≠ .attribute a) → f i = false) →
      ([e].filter Ctx.isRegularLike).any (fun e => e.attributes.any f) = false := by
    intro f h1 h2
    rw [List.any_eq_false]
    intro e' he'
    cases List.mem_singleton.mp (List.mem_filter.mp he').1
    rw [Bool.not_eq_true, List.any_eq_false]
    intro i hi
    rw [Bool.not_eq_true]
    cases i with
    | «attribute» a => rw [h1]; exact hev a hi
    | _ => exact h2 _ (by intro a h; cases h)
  rw [hany _ (fun _ => rfl) (fun i hi => by cases i <;> first | rfl | exact absurd rfl (hi _))]
  simp only [ho, hdrop, List.nil_append, List.map_nil, List.filterMap_nil]
  rfl

/-- The rules of a fragment with one element are those of the element. -/
theorem fragment_one (x : Ctx) (v : FragVisit) (hv : v.nodes = [.element e]) (D : Diagnostic) :
    D ∈ x.fragmentDiags v ↔ D ∈ x.elementDiags v (Ctx.nodeIgnores x v 0) e := by
  unfold Ctx.fragmentDiags
  dsimp only
  rw [hv]
  cases v.kind.isClause <;> simp [List.zipIdx]

/-- Every diagnostic of `check` on a component whose template is one plain element is reported by
    the rules of that element. -/
theorem site_diag (he : PlainElement syn st e) (hp : p.Plain syn st src)
    (hev : NoEvents e.attributes) {D : Diagnostic}
    (h : D ∈ check syn st o (p.component src ts e)) :
    ∃ v ign, v.kind = p.kind ∧ v.ancestors = p.ancestors ∧
      D ∈ (mkCtx syn st o (p.component src ts e)).elementDiags v ign e := by
  rcases quiet_template o (site_quiet he hp) h with ⟨v, hv, h⟩ | h
  · cases site_visit he.children hv with
    | element h1 h2 h3 => exact ⟨v, _, h1, h3, (fragment_one _ v h2 D).mp h⟩
    | content h1 _ h3 =>
      unfold Ctx.fragmentDiags at h
      dsimp only at h
      rw [h1, h3] at h
      cases h
    | @block x q k s h1 h2 h3 =>
      unfold Ctx.fragmentDiags at h
      dsimp only at h
      rw [h2, h3] at h
      simp only [List.zipIdx, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        FragKind.isClause] at h
      subst h1
      have : Ctx.spaceAfterBrace (mkCtx syn st o ((Site.inEach x q k s).component src ts e)) s = false :=
        hp.2.2.2.2.2
      simp only [this, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        List.append_nil] at h
      cases h
  · rw [site_wide syn st o he.children hev he.form] at h; cases h

theorem visit_exists (hch : e.children = []) : ∃ v ∈ fragVisits st (p.component src ts e),
    v.kind = p.kind ∧ v.ancestors = p.ancestors ∧ v.nodes = [.element e] := by
  obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
  cases hch
  cases p with
  | top => exact ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩
  | inEach x q k s => exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, rfl⟩

/-- Every error of the rules of the element at its site is an error of `check`. -/
theorem site_error {D : Diagnostic} (hs : D.severity = .error)
    {v : FragVisit} (hv : v ∈ fragVisits st (p.component src ts e)) (hn : v.nodes = [.element e])
    (h : D ∈ (mkCtx syn st o (p.component src ts e)).elementDiags v
      (Ctx.nodeIgnores (mkCtx syn st o (p.component src ts e)) v 0) e) :
    D ∈ check syn st o (p.component src ts e) := by
  have hf := (fragment_one (mkCtx syn st o (p.component src ts e)) v hn D).mpr h
  have hb : D ∈ (mkCtx syn st o (p.component src ts e)).base := by
    have : D ∈ (mkCtx syn st o (p.component src ts e)).checkTemplate :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, hf⟩)
    simp only [Ctx.base, List.mem_append, this, true_or, or_true]
  unfold check
  exact List.mem_filter.mpr ⟨List.mem_append_left _ hb, by simp [suppressed_error _ D hs]⟩

/-- The rules of the element `e` at the site report no error, whatever the mode, the scopes and
    the ignored codes are: the element is accepted by the clauses about its attributes. -/
def Accepted (p : Site) (e : Element) : Prop :=
  ∀ (x : Ctx) (v : FragVisit) (ign : List String), v.kind = p.kind → v.ancestors = p.ancestors →
    ∀ D ∈ x.elementDiags v ign e, D.severity ≠ .error

theorem title_site (p : Site) (e : Element) : Ctx.isTitleElement p.ancestors e = false := by
  cases p <;> simp [Ctx.isTitleElement, Ctx.enclosing, Site.ancestors]

theorem reported_error {k : FragKind} {D : Diagnostic} (h : Reported k e D) :
    D.severity = .error := by cases h <;> rfl

/-- **transition.syntax and animate.syntax, for the whole of `check`**: take a component whose
    template is a regular element (not a slot element) or `svelte:element`, at the top level or in
    a keyed each block, with any number of transition and animate directives at any places among
    its attributes. If the element without them is accepted, the errors of `check` are the early
    errors of the two sections (`Reported`) and nothing else; in every mode, for all names,
    modifiers and values of the directives. -/
theorem motion_check (he : PlainElement syn st e) (hp : p.Plain syn st src)
    (hslot : e.form = .regular → e.name ≠ "slot") (hb : Accepted p (strip e))
    (hev : NoEvents e.attributes) {D : Diagnostic} (hs : D.severity = .error) :
    D ∈ check syn st o (p.component src ts e) ↔ Reported p.kind e D := by
  have hsl : ∀ anc, Ctx.isSlotElement anc e = false := by
    intro anc
    unfold Ctx.isSlotElement
    rcases he.form with h | h
    · simp [hslot h]
    · rw [h]; rfl
  constructor
  · intro h
    obtain ⟨v, ign, h1, h2, h⟩ := site_diag syn st o he hp hev h
    rcases (motion_strip _ v ign e he.form (h2 ▸ title_site p e) (hsl _) D).mp h with h | h
    · exact absurd hs (hb _ v ign h1 h2 D h)
    · exact h1 ▸ h
  · intro h
    obtain ⟨v, hv, h1, h2, h3⟩ := visit_exists (st := st) (p := p) (src := src) (ts := ts) he.children
    exact site_error syn st o hs hv h3
      ((motion_strip _ v _ e he.form (h2 ▸ title_site p e) (hsl _) D).mpr (.inr (h1 ▸ h)))

/-- The early errors of the two sections for an element at the site, as conditions on its
    directives (transition.name.missing, transition.value.invalid, transition.duplicate,
    transition.conflict, animate.placement, animate.duplicate). -/
def Early (p : Site) (e : Element) : Prop :=
  (∃ d, .directive d ∈ e.attributes ∧ d.name = "") ∨
  (∃ d v, .directive d ∈ e.attributes ∧ d.value = some v ∧ NotSingleChunk v) ∨
  (∃ t, IsMotion t ∧ Twice e t) ∨
  (Has e .transition ∧ (Has e .in_ ∨ Has e .out)) ∨
  (p = .top ∧ Has e .animate)

/-- **transition.syntax and animate.syntax, acceptance**: the component of `motion_check` has no
    compile error exactly when no early error of the two sections applies. In particular the
    modifiers, the notation of the value and the place of a directive among the attributes are
    never the reason of an error. -/
theorem motion_accepted_check (he : PlainElement syn st e) (hp : p.Plain syn st src)
    (hslot : e.form = .regular → e.name ≠ "slot") (hb : Accepted p (strip e))
    (hev : NoEvents e.attributes) :
    errors (check syn st o (p.component src ts e)) = [] ↔ ¬ Early p e := by
  have key : errors (check syn st o (p.component src ts e)) = [] ↔ ∀ D, ¬ Reported p.kind e D := by
    unfold errors
    rw [List.filter_eq_nil_iff]
    constructor
    · intro h D hD
      have hs := reported_error hD
      exact h D ((motion_check syn st o he hp hslot hb hev hs).mpr hD) (by simp [hs])
    · intro h D hD hs
      have hs := by simpa using hs
      exact h D ((motion_check syn st o he hp hslot hb hev hs).mp hD)
  have motion : ∀ d, .directive d ∈ e.attributes → IsMotion d.kind := by
    intro d hd
    rcases he.items _ hd with ⟨a, h⟩ | ⟨d', h, hk⟩
    · cases h
    · cases h; exact hk
  rw [key]
  constructor
  · rintro h (⟨d, h1, h2⟩ | ⟨d, v, h1, h2, h3⟩ | ⟨t, h1 | h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, h2⟩)
    · exact h _ (.name h1 h2)
    · exact h _ (.value h1 ((invalidValue_iff d (motion d h1)).mpr ⟨v, h2, h3⟩))
    · exact h _ (.duplicate he.form h1 h2)
    · subst h1; exact h _ (.animateTwice he.form h2)
    · exact h _ (.conflict he.form h1 h2)
    · exact h _ (.misplaced he.form h2 (fun b n => ⟨(by intro h; cases h), (by intro h; cases h)⟩))
  · intro h D hD
    apply h
    cases hD with
    | name h1 h2 => exact .inl ⟨_, h1, h2⟩
    | value h1 h2 =>
      obtain ⟨v, h2, h3⟩ := (invalidValue_iff _ (motion _ h1)).mp h2
      exact .inr (.inl ⟨_, v, h1, h2, h3⟩)
    | duplicate _ h1 h2 => exact .inr (.inr (.inl ⟨_, .inl h1, h2⟩))
    | conflict _ h1 h2 => exact .inr (.inr (.inr (.inl ⟨h1, h2⟩)))
    | missingKey _ _ h2 => cases p <;> rcases h2 with h2 | h2 <;> cases h2
    | crowded _ _ h2 h3 => cases p <;> rcases h2 with h2 | h2 <;> cases h2 <;> omega
    | misplaced _ h1 h2 =>
      cases p with
      | top => exact .inr (.inr (.inr (.inr ⟨rfl, h1⟩)))
      | inEach x q k s => exact absurd rfl (h2 true 1).1
    | animateTwice _ h1 => exact .inr (.inr (.inl ⟨_, .inr rfl, h1⟩))

/-! ## Without a hypothesis about the element -/

/-- A regular element without attributes other than the directives, or `svelte:element` with its
    `this` attribute. -/
inductive Bare (e : Element) : Prop where
  | regular : e.form = .regular → e.name ≠ "slot" → (strip e).attributes = [] → e.children = [] →
      Bare e
  | element {a : Attribute} : e.form = .special .element → (strip e).attributes = [.attribute a] →
      ThisAttr a → e.children = [] → Bare e

theorem bare_accepted (hb : Bare e) (p : Site) : Accepted p (strip e) := by
  intro x v ign hk ha D hD
  have htitle : Ctx.isTitleElement v.ancestors (strip e) = false := by rw [ha]; exact title_site _ _
  revert hD
  cases hb with
  | regular h1 h2 h3 h4 =>
    have h1' : (strip e).form = .regular := h1
    have h2' : (strip e).name ≠ "slot" := h2
    have h4' : (strip e).children = [] := h4
    revert h1' h2' h3 h4' htitle
    generalize strip e = e'
    intro htitle h3 h1 h2 h4 hD
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e'
    simp only at h1 h2 h3 h4; subst h1 h3 h4
    unfold Ctx.elementDiags at hD
    dsimp only at hD
    rw [htitle] at hD
    simp [Ctx.isComponentLike, Ctx.isRegularLike, Ctx.directiveDiags, Ctx.legacyElementDiags,
      Ctx.attrValueOf, Ctx.isComponentForm, Ctx.isSlotElement, form_eq, bne, h2] at hD
  | element h1 h2 h3 h4 =>
    have h1' : (strip e).form = .special .element := h1
    have h4' : (strip e).children = [] := h4
    revert h1' h2 h4' htitle
    generalize strip e = e'
    intro htitle h2 h1 h4 hD
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e'
    simp only at h1 h2 h4; subst h1 h2 h4
    unfold Ctx.elementDiags at hD
    dsimp only at hD
    rw [htitle] at hD
    obtain ⟨h3, f, s, h5⟩ := h3
    simp [Ctx.isComponentLike, Ctx.isRegularLike, Ctx.directiveDiags, Ctx.legacyElementDiags,
      Ctx.attrValueOf, Ctx.isComponentForm, Ctx.isSlotElement, form_eq, bne, h3, h5, AttrValue.singleExpression?,
      Ctx.thisAttribute?, Ctx.isEventAttribute] at hD

/-- **transition.syntax and animate.syntax on every element that the clauses name**: a regular
    element, or `svelte:element` with `this={expression}`, whose other items are transition and
    animate directives with plain expressions, at the top level or in a keyed each block, is
    accepted by `check` exactly when no early error of the two sections applies. -/
theorem motion_listed (hb : Bare e) (hp : p.Plain syn st src)
    (hx : ∀ i ∈ e.attributes, ∀ f ∈ attrFrags [] [] i, PlainRead syn st f.js)
    (hn : ∀ d, .directive d ∈ e.attributes → IsMotion d.kind → PlainName (firstSegment d.name)) :
    errors (check syn st o (p.component src ts e)) = [] ↔ ¬ Early p e := by
  have hr : RegularLike e := by cases hb with | regular h => exact .inl h | element h => exact .inr h
  have hch : e.children = [] := by cases hb <;> assumption
  have hother : ∀ i ∈ e.attributes, isMotion i = false → ∃ a, i = .attribute a ∧ ThisAttr a ∧
      (strip e).attributes = [.attribute a] := by
    intro i hi hm
    have hi' : i ∈ (strip e).attributes := List.mem_filter.mpr ⟨hi, by simp [hm]⟩
    cases hb with
    | regular _ _ h => rw [h] at hi'; cases hi'
    | @element a _ h h3 =>
      have h0 := h
      rw [h] at hi'; exact ⟨a, List.mem_singleton.mp hi', h3, h0⟩
  have he : PlainElement syn st e := {
    form := hr
    children := hch
    items := fun i hi => by
      cases hm : isMotion i with
      | true => exact .inr ((isMotion_iff i).mp hm)
      | false => obtain ⟨a, h, _⟩ := hother i hi hm; exact .inl ⟨a, h⟩
    exprs := hx
    names := hn
    attrs := by
      have h0 : e.attributes.filterMap Ctx.attrKey = [] := by
        refine filterMap_nil fun i hi => ?_
        cases hm : isMotion i with
        | true =>
          obtain ⟨d, rfl, hd⟩ := (isMotion_iff i).mp hm
          rcases hd with (h | h | h) | h <;> simp [Ctx.attrKey, h]
        | false =>
          obtain ⟨a, rfl, h, _⟩ := hother i hi hm
          simp [Ctx.attrKey, h.1]
      rw [h0]; rfl }
  refine motion_accepted_check syn st o he hp ?_ (bare_accepted hb p) ?_
  · intro h
    cases hb with
    | regular _ h => exact h
    | element h' => rw [h'] at h; cases h
  · intro a ha
    obtain ⟨a', h, ⟨h1, f, s, h2⟩, _⟩ := hother _ ha rfl
    cases h
    simp [Ctx.isEventAttribute, h1]

end

end SvelteStatic.Pkg13Transitions02
