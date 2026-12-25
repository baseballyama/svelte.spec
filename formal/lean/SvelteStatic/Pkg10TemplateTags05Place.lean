/-
  Annex D.5 (SvelteStatic), package 10-template-tags-05: decl.placement.

  * `placement_errors`, `placement_accepted`: declaration tags are accepted in every fragment in which
    tags are allowed, at any depth
  * `title_rejects`: a declaration tag in the content of a `title` element in `svelte:head`
  * `textarea_content`, `textarea_error`: a `textarea` contains no declaration tag, and the text of
    one there is the error `js_parse_error`
-/
import SvelteStatic.Pkg10TemplateTags05Calm
import SvelteSyntax.Pkg02Markup03Syntax
import SvelteSyntax.Pkg02Markup01Ends
import SvelteSyntax.Pkg10TemplateTags01Decl

namespace SvelteStatic.Pkg10TemplateTags05

open SvelteCore
open SvelteStatic.Pkg91AnnexBLegacy01 (flatMap_nil filterMap_nil)
open SvelteStatic.Pkg14ElementDirectives01 (SingleExpression)
open SvelteStatic.Pkg16SpecialElements02 (TitleElement isTitleElement_iff special_errors SpecialError
  not_warn Placed DistinctPlaces title_content_at_iff title_content_iff TitleNode)

/-! ## The rules of the elements -/

theorem severity_warn {ign : List String} {code : Code} {sp : Span} {D : Diagnostic}
    (hc : code.severity = .warning) (h : D ∈ Ctx.warn ign code sp) : D.severity ≠ .error :=
  fun hs => not_warn hs hc h

theorem attr_nil (n : String) : Ctx.attrValueOf [] n = none := rfl

theorem attr_none {l : List AttrItem} {n : String} (h : ∀ a, .attribute a ∈ l → a.name ≠ n) :
    Ctx.attrValueOf l n = none := by
  unfold Ctx.attrValueOf
  refine List.findSome?_eq_none_iff.mpr fun i hi => ?_
  cases i with
  | «attribute» a => simp [h a hi]
  | _ => rfl

/-- The rules of an element that contains a fragment report no error, whatever the fragment
    contains besides the snippets and slots of `Container`: in particular the declaration tags among
    its children cause none (decl.placement). -/
theorem container_errors (x : Ctx) (v : FragVisit) (ign : List String) {e : Element}
    (h : Container v e) {D : Diagnostic} (hd : D ∈ x.elementDiags v ign e) :
    D.severity ≠ .error := by
  cases h with
  | regular hf ha ht =>
    have ht' : Ctx.isTitleElement v.ancestors e = false :=
      Bool.eq_false_iff.mpr fun h => ht ((isTitleElement_iff _ _).mp h)
    simp only [Ctx.elementDiags, Ctx.legacyElementDiags, Ctx.directiveDiags, ht', ha,
      Ctx.isComponentLike, Ctx.isComponentForm, Ctx.isRegularLike, hf, attr_nil] at hd
    simp (decide := true) at hd
    exact severity_warn rfl hd.2.2
  | component hf ha hs hsl =>
    have ht' : Ctx.isTitleElement v.ancestors e = false := by simp only [Ctx.isTitleElement, hf]; rfl
    have h1 : ∀ anc, e.children.filterMap (Ctx.childSlotText anc) = [] := by
      refine fun anc => List.filterMap_eq_nil_iff.mpr fun n hn => ?_
      cases n with
      | element e' =>
        simp only [Ctx.childSlotText, attr_none (hsl e' hn)]
        exact ite_self none
      | _ => rfl
    simp only [Ctx.elementDiags, Ctx.legacyElementDiags, Ctx.directiveDiags, ht', ha, h1,
      Ctx.isComponentLike, Ctx.isComponentForm, Ctx.isRegularLike, hf, attr_nil,
      Ctx.isSlotElement] at hd
    simp (decide := true) [Ctx.legacyElementDiags.dups] at hd
    obtain ⟨⟨⟨n, hn, h⟩, _⟩, _⟩ := hd
    cases n with
    | snippetBlock b => exact absurd (by simpa using h) (hs b hn)
    | _ => cases h
  | @svelteComponent a hf ha hn hv hs hsl =>
    have ht' : Ctx.isTitleElement v.ancestors e = false := by simp only [Ctx.isTitleElement, hf]; rfl
    have h1 : ∀ anc, e.children.filterMap (Ctx.childSlotText anc) = [] := by
      refine fun anc => List.filterMap_eq_nil_iff.mpr fun n hn => ?_
      cases n with
      | element e' =>
        simp only [Ctx.childSlotText, attr_none (hsl e' hn)]
        exact ite_self none
      | _ => rfl
    have hsl : Ctx.attrValueOf [.attribute a] "slot" = none :=
      attr_none fun b hb => by simp at hb; subst hb; rw [hn]; decide
    have hth : Ctx.attrValueOf [.attribute a] "this" = some a.value := by
      simp [Ctx.attrValueOf, hn]
    have hthis : Ctx.thisAttribute? e = some a := by
      simp [Ctx.thisAttribute?, hf, ha, hn]; decide
    obtain ⟨ex, sp, hv⟩ := hv
    have hse : a.value.singleExpression? = some ex := by
      cases hc : a.value <;> rw [hc] at hv <;> simp_all [AttrValue.chunkList, AttrValue.singleExpression?]
    simp only [Ctx.elementDiags, Ctx.legacyElementDiags, Ctx.directiveDiags, ht', ha, h1, hthis,
      Ctx.isComponentLike, Ctx.isComponentForm, Ctx.isRegularLike, hf, hsl, hth,
      Ctx.isSlotElement] at hd
    simp (decide := true) [Ctx.legacyElementDiags.dups, hn, hse] at hd
    rcases hd with ⟨_, hd⟩ | ⟨_, b, ⟨n, hn, h⟩, hb, _⟩
    · exact severity_warn rfl hd
    · cases n <;> cases h
      exact absurd hb (hs _ hn)
  | self hf ha hsf hs hsl =>
    have ht' : Ctx.isTitleElement v.ancestors e = false := by simp only [Ctx.isTitleElement, hf]; rfl
    have h1 : ∀ anc, e.children.filterMap (Ctx.childSlotText anc) = [] := by
      refine fun anc => List.filterMap_eq_nil_iff.mpr fun n hn => ?_
      cases n with
      | element e' =>
        simp only [Ctx.childSlotText, attr_none (hsl e' hn)]
        exact ite_self none
      | _ => rfl
    unfold selfAllowed at hsf
    simp only [Ctx.elementDiags, Ctx.legacyElementDiags, Ctx.directiveDiags, ht', ha, h1,
      Ctx.isComponentLike, Ctx.isComponentForm, Ctx.isRegularLike, hf, attr_nil,
      Ctx.isSlotElement] at hd
    simp (decide := true) [Ctx.legacyElementDiags.dups] at hd
    rcases hd with ⟨_, hd⟩ | ⟨_, b, ⟨n, hn, h⟩, hb, _⟩ | ⟨hd, _⟩
    · exact severity_warn rfl hd
    · cases n <;> cases h
      exact absurd hb (hs _ hn)
    · obtain ⟨y, hy, h⟩ := List.any_eq_true.mp hsf
      have h2 := hd y hy
      cases y <;> exact absurd h (by simpa [Ctx.isComponentForm] using h2)
  | @dynamic a hf ha hn hv =>
    have ht' : Ctx.isTitleElement v.ancestors e = false := by simp only [Ctx.isTitleElement, hf]; rfl
    have hsl : Ctx.attrValueOf [.attribute a] "slot" = none :=
      attr_none fun b hb => by simp at hb; subst hb; rw [hn]; decide
    have hthis : Ctx.thisAttribute? e = some a := by
      simp [Ctx.thisAttribute?, hf, ha, hn]; decide
    have hsw : a.name.startsWith "on" = false := by rw [hn]; decide +kernel
    have hev : Ctx.isEventAttribute a = false := by
      simp [Ctx.isEventAttribute, hsw]
    obtain ⟨ex, sp, hv⟩ := hv
    have hse : a.value.singleExpression? = some ex := by
      cases hc : a.value <;> rw [hc] at hv <;> simp_all [AttrValue.chunkList, AttrValue.singleExpression?]
    have hnb : a.value ≠ .boolean := by intro h; rw [h] at hv; cases hv
    simp only [Ctx.elementDiags, Ctx.legacyElementDiags, Ctx.directiveDiags, ht', ha, hthis,
      Ctx.isComponentLike, Ctx.isComponentForm, Ctx.isRegularLike, hf, hsl,
      Ctx.isSlotElement] at hd
    simp (decide := true) [hn] at hd
    split at hd
    · rename_i h _; rw [hev] at h; cases h
    · simp [hse] at hd
  | boundary hf ha =>
    intro hs
    cases (special_errors x v ign e (.inr hf) hs).mp hd with
    | illegal h | content h | placement h => rcases h with h | h | h <;> rw [hf] at h <;> cases h
    | foreign _ h =>
      rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> rw [ha] at h <;> cases h
    | value _ h => obtain ⟨a, h, _⟩ := h; rw [ha] at h; cases h
    | directiveName h | directiveValue h | styleModifier h => rw [ha] at h; cases h
    | letPlacement h => rcases h with h | h | h <;> rw [hf] at h <;> cases h
  | head hf ha hk =>
    have ht' : Ctx.isTitleElement v.ancestors e = false := by simp only [Ctx.isTitleElement, hf]; rfl
    simp only [Ctx.elementDiags, Ctx.legacyElementDiags, Ctx.directiveDiags, ht', ha,
      Ctx.isComponentLike, Ctx.isComponentForm, Ctx.isRegularLike, hf, Ctx.isSlotElement, hk] at hd
    simp (decide := true) at hd

/-! ## The rules of the fragments and of the whole template -/

section
variable {syn : JsSyntax} {st : JsStatic} (o : CheckOptions) {c : Component} (q : Tagged syn st c)
include q

omit q in
theorem space_none {sp : Span} (h : NoSpace c sp) :
    (mkCtx syn st o c).spaceAfterBrace sp = false := h

/-- The rules of a fragment whose nodes are allowed report no error: `block_empty` is a warning. -/
theorem fragment_errors {v : FragVisit} (hv : v ∈ fragVisits st c) {D : Diagnostic}
    (hd : D ∈ (mkCtx syn st o c).fragmentDiags v) : D.severity ≠ .error := by
  unfold Ctx.fragmentDiags at hd
  dsimp only at hd
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨⟨n, i⟩, hn, hd⟩ := List.mem_flatMap.mp hd
    have hmem : n ∈ v.nodes := by
      have := List.mem_zipIdx hn
      obtain ⟨_, _, h⟩ := this
      rw [h]; exact List.getElem_mem _
    cases q.nodes v hv n hmem with
    | text | expression | declaration => cases hd
    | element h => exact container_errors _ _ _ h hd
    | @ifBlock b h =>
      have : b.branches.any (fun br => (mkCtx syn st o c).spaceAfterBrace br.span) = false := by
        rw [List.any_eq_false]; intro br hbr; rw [space_none o (h br hbr)]; simp
      simp [this] at hd
    | @each b h hk _ =>
      have h2 : (isKeyedEachBlock syn b.key b.index && b.context.isNone) = false := by
        cases hc : b.context with
        | some p => simp
        | none => rw [hk hc]; rfl
      dsimp only at hd
      rw [space_none o h, show (mkCtx syn st o c).syn = syn from rfl, h2] at hd
      cases hd
    | @await b h ht hc =>
      dsimp only at hd
      split at hd
      · rename_i h1
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h1
        obtain ⟨_, h1 | ⟨cl, hcl, h1⟩⟩ := h1
        · rw [space_none o h] at h1; cases h1
        · cases cl with
          | none => cases h1
          | some cl =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
            have : NoSpace c cl.span := by
              rcases hcl with h | h
              · exact ht cl h.symm
              · exact hc cl h.symm
            simp [space_none o this] at h1
      · cases hd
    | key h => dsimp only at hd; rw [space_none o h] at hd; simp at hd
    | snippet h => dsimp only at hd; rw [space_none o h] at hd; simp at hd
  · split at hd
    · split at hd
      · exact severity_warn rfl hd
      · cases hd
    · cases hd

/-- The rules of the whole template report nothing. -/
theorem wide_nil : (mkCtx syn st o c).checkComponentWide = [] := by
  have hopt : c.options = [] := q.options
  have hform : ∀ e, e ∈ elements st c →
      (∃ v, Container v e) ∧ (∀ d, .directive d ∉ e.attributes) := by
    intro e he
    obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp he
    obtain ⟨n, hn, he⟩ := List.mem_filterMap.mp he
    cases n <;> cases he
    refine ⟨?_, fun d hd => ?_⟩
    · cases q.nodes v hv _ hn with | element h => exact ⟨v, h⟩
    · rcases q.items hv hn with h | ⟨a, _, h, _⟩ <;> rw [h] at hd <;> simp at hd
  have hnone : ∀ k : ElementForm, k ≠ .regular → k ≠ .component → k ≠ .special .element →
      k ≠ .special .boundary → k ≠ .special .head → k ≠ .special .component → k ≠ .special .self →
      (elements st c).filter (·.form == k) = [] := by
    intro k h1 h2 h3 h4 h5 h6 h7
    refine List.filter_eq_nil_iff.mpr fun e he => ?_
    obtain ⟨⟨v, h⟩, _⟩ := hform e he
    intro hk
    have hk := (SvelteStatic.Pkg15Components02.form_beq _ _).mp hk
    cases h with
    | regular h => exact h1 (hk ▸ h)
    | component h => exact h2 (hk ▸ h)
    | dynamic h => exact h3 (hk ▸ h)
    | svelteComponent h => exact h6 (hk ▸ h)
    | self h => exact h7 (hk ▸ h)
    | boundary h => exact h4 (hk ▸ h)
    | head h => exact h5 (hk ▸ h)
  have hhead : ((elements st c).filter (·.form == .special .head)).drop 1 = [] :=
    List.drop_eq_nil_iff.mpr q.head
  unfold Ctx.checkComponentWide
  dsimp only
  rw [show (mkCtx syn st o c).c.options = [] from hopt,
    show (mkCtx syn st o c).visits = fragVisits st c from rfl]
  have key : ∀ f : Node → Option Element, (∀ e, f (.element e) = some e) →
      (∀ n, (∀ e, n ≠ .element e) → f n = none) →
      (fragVisits st c).flatMap (fun v => v.nodes.filterMap f) = elements st c := by
    intro f h1 h2
    unfold elements
    congr 1; funext v
    congr 1; funext n
    cases n <;> first | exact h1 _ | exact h2 _ (by intro e h; cases h)
  rw [key _ (fun _ => rfl) (fun n h => by cases n <;> first | rfl | exact absurd rfl (h _))]
  rw [hnone (.special .window) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
    hnone (.special .document) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
    hnone (.special .body) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
    hnone .options (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hhead]
  simp only [List.nil_append, List.append_nil, List.drop_nil, List.map_nil, List.filterMap_nil]
  split
  · refine List.map_eq_nil_iff.mpr (List.take_eq_nil_iff.mpr (.inr (flatMap_nil fun e he => ?_)))
    refine filterMap_nil fun i hi => ?_
    cases i with
    | directive d => exact absurd hi ((hform e (List.mem_filter.mp he).1).2 d)
    | _ => rfl
  · rfl

/-- **decl.placement**: a declaration tag is accepted in every fragment in which tags are allowed. In
    a component whose fragments (the root fragment, the contents of regular elements, components,
    `svelte:component`, `svelte:self`, `svelte:element`, `svelte:boundary` and `svelte:head`, and every
    branch of an if, each, await, key or snippet block, `fragVisits`) contain any number of declaration tags, next to and inside other
    allowed nodes and at any depth (`Tagged`), the only error is that of decl.legacy, in a marked
    component in legacy mode. -/
theorem placement_errors {D : Diagnostic} (h : D ∈ check syn st o c) (hs : D.severity = .error) :
    (mkCtx syn st o c).runes = false ∧ isUnmarked syn st o c = false ∧
      D.code = .declaration_tag_no_legacy_mode := by
  rcases tagged_template o q h with h | ⟨v, hv, h⟩ | h
  · exact h
  · exact absurd hs (fragment_errors o q hv h)
  · rw [wide_nil o q] at h; cases h

/-- **decl.placement**, "MUST be accepted": without any error in runes mode and in a component that is
    not marked. -/
theorem placement_accepted (hm : (mkCtx syn st o c).runes = true ∨ isUnmarked syn st o c = true)
    {D : Diagnostic} (h : D ∈ check syn st o c) : D.severity ≠ .error := by
  intro hs
  obtain ⟨h1, h2, _⟩ := placement_errors o q h hs
  rcases hm with hm | hm
  · rw [h1] at hm; cases hm
  · rw [h2] at hm; cases hm

end

/-! ## Deciding the condition -/

/-- The conditions of `Container` on the children of a component element, decided (decl.placement). -/
def plainChildren (e : Element) : Bool :=
  e.children.all (fun
    | .snippetBlock b => b.name.name != "children"
    | .element e' => e'.attributes.all (fun | .attribute a => a.name != "slot" | _ => true)
    | _ => true)

theorem plainChildren_sound {e : Element} (h : plainChildren e = true) :
    (∀ b, .snippetBlock b ∈ e.children → b.name.name ≠ "children") ∧
      ∀ e', .element e' ∈ e.children → ∀ a, .attribute a ∈ e'.attributes → a.name ≠ "slot" := by
  unfold plainChildren at h
  rw [List.all_eq_true] at h
  refine ⟨fun b hb => by simpa using h _ hb, fun e' he' a ha' => ?_⟩
  have := List.all_eq_true.mp (h _ he') _ ha'
  simpa using this

/-- The value of `this` is one expression, decided (decl.placement). -/
def thisB (a : Attribute) : Bool :=
  a.name == "this" && (match a.value.chunkList with | [.expression _ _] => true | _ => false)

theorem thisB_sound {a : Attribute} (h : thisB a = true) :
    a.name = "this" ∧ SingleExpression a.value := by
  unfold thisB at h
  rw [Bool.and_eq_true] at h
  refine ⟨by simpa using h.1, ?_⟩
  have h2 := h.2
  split at h2
  · rename_i hc; exact ⟨_, _, hc⟩
  · cases h2

/-- `Container`, decided (decl.placement). -/
def containerB (v : FragVisit) (e : Element) : Bool :=
  match e.form, e.attributes with
  | .regular, [] => !Ctx.isTitleElement v.ancestors e
  | .component, [] => plainChildren e
  | .special .component, [.attribute a] => thisB a && plainChildren e
  | .special .self, [] => selfAllowed v.ancestors && plainChildren e
  | .special .element, [.attribute a] => thisB a
  | .special .boundary, [] => true
  | .special .head, [] => v.kind == .root
  | _, _ => false

theorem containerB_sound {v : FragVisit} {e : Element} (h : containerB v e = true) :
    Container v e := by
  unfold containerB at h
  split at h
  · rename_i hf ha
    exact .regular hf ha fun ht => by rw [(isTitleElement_iff _ _).mpr ht] at h; cases h
  · rename_i hf ha
    exact .component hf ha (plainChildren_sound h).1 (plainChildren_sound h).2
  · rename_i a hf ha
    rw [Bool.and_eq_true] at h
    exact .svelteComponent hf ha (thisB_sound h.1).1 (thisB_sound h.1).2 (plainChildren_sound h.2).1
      (plainChildren_sound h.2).2
  · rename_i hf ha
    rw [Bool.and_eq_true] at h
    exact .self hf ha h.1 (plainChildren_sound h.2).1 (plainChildren_sound h.2).2
  · rename_i a hf ha
    exact .dynamic hf ha (thisB_sound h).1 (thisB_sound h).2
  · rename_i hf ha; exact .boundary hf ha
  · rename_i hf ha
    refine .head hf ha ?_
    revert h; cases v.kind <;> intro h <;> first | rfl | cases h
  · cases h

/-- `NoSpace`, decided (if.opening-whitespace). -/
def noSpaceB (c : Component) (sp : Span) : Bool :=
  !(charAt c.source (sp.start + 1)).any isJsWhitespace

theorem noSpaceB_sound {c : Component} {sp : Span} (h : noSpaceB c sp = true) : NoSpace c sp := by
  simpa [noSpaceB, NoSpace] using h

/-- `Allowed`, decided (decl.placement). -/
def allowedB (st : JsStatic) (c : Component) (v : FragVisit) : Node → Bool
  | .text _ | .expressionTag _ | .declarationTag _ => true
  | .element e => containerB v e
  | .ifBlock b => b.branches.all (fun br => noSpaceB c br.span)
  | .eachBlock b => noSpaceB c b.span && (b.context.isSome || b.key.isNone) &&
      (b.context.elim true (fun p => (st.boundNames p).all (fun i => !i.name.startsWith "$")))
  | .awaitBlock b => noSpaceB c b.span && b.thenClause.elim true (fun cl => noSpaceB c cl.span) &&
      b.catchClause.elim true (fun cl => noSpaceB c cl.span)
  | .keyBlock b => noSpaceB c b.span
  | .snippetBlock b => noSpaceB c b.span
  | _ => false

theorem allowedB_sound {st : JsStatic} {c : Component} {v : FragVisit} {n : Node}
    (h : allowedB st c v n = true) : Allowed st c v n := by
  cases n with
  | text => exact .text _
  | expressionTag => exact .expression _
  | declarationTag => exact .declaration _
  | element e => exact .element (containerB_sound h)
  | ifBlock b => exact .ifBlock fun br hbr => noSpaceB_sound (List.all_eq_true.mp h br hbr)
  | eachBlock b =>
    simp only [allowedB, Bool.and_eq_true] at h
    refine .each (noSpaceB_sound h.1.1) (fun hc => ?_) (fun p hp i hi => ?_)
    · have := h.1.2; rw [hc] at this; simpa using this
    · have := h.2
      rw [hp] at this
      simpa using List.all_eq_true.mp this i hi
  | awaitBlock b =>
    simp only [allowedB, Bool.and_eq_true] at h
    refine .await (noSpaceB_sound h.1.1) (fun cl hc => ?_) (fun cl hc => ?_)
    · have := h.1.2; rw [hc] at this; exact noSpaceB_sound this
    · have := h.2; rw [hc] at this; exact noSpaceB_sound this
  | keyBlock b => exact .key (noSpaceB_sound h)
  | snippetBlock b => exact .snippet (noSpaceB_sound h)
  | _ => cases h

/-- `Tagged`, decided: the subcommand `pkg-10-template-tags-05` evaluates it (decl.placement). -/
def taggedB (syn : JsSyntax) (st : JsStatic) (c : Component) : Bool :=
  let refs := refOccs syn st c
  let occs := fragOccs st c
  let visits := fragVisits st c
  c.scripts.isEmpty && c.styles.isEmpty && c.options.isEmpty &&
  refs.all (fun r => !r.name.startsWith "$" && r.name != "arguments") &&
  refs.all (fun r => decide (r.ref.role = .read) || r.binding.isNone) &&
  occs.all (fun f => (syn.declarations f.js).all (fun b => !b.name.startsWith "$")) &&
  occs.all (fun f => (Ctx.scopeDuplicates st.declScope
    ((syn.declarations f.js).filter (fun b => b.depth > 0 && b.form != .var_))).isEmpty) &&
  occs.all (fun f => !syn.topLevelAwait f.js) &&
  occs.all (fun f => (st.classNames f.js).all (fun i => !i.name.startsWith "$")) &&
  occs.all (fun f => (st.dollarLabels f.js).isEmpty) &&
  visits.all (fun v => v.env.head?.elim true (fun fr => (Ctx.frameDuplicates fr).isEmpty)) &&
  decide ((heads st c).length ≤ 1) &&
  visits.all (fun v => v.nodes.all (allowedB st c v))

theorem taggedB_sound {syn : JsSyntax} {st : JsStatic} {c : Component}
    (h : taggedB syn st c = true) : Tagged syn st c := by
  simp only [taggedB, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff, decide_eq_true_eq,
    Bool.not_eq_true', bne_iff_ne, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  exact ⟨h1, h2, h3, h4, fun r hr hn => (h5 r hr).resolve_left hn, h6, h7, h8, h9, h10,
    fun v hv fr hfr => by have := h11 v hv; rw [hfr] at this; simpa using this, h12,
    fun v hv n hn => allowedB_sound (h13 v hv n hn)⟩

/-! ## `title` -/

/-- **decl.placement**, "This does not apply to the content of `title`": a declaration tag that is a
    child of a `title` element in `svelte:head` (svelte-head.title.content) causes
    `title_invalid_content` at the element. -/
theorem title_rejects (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) {c : Component}
    (hd : DistinctPlaces c) {e : Element} {a : List Anc} (hp : Placed c e a) (ht : TitleElement a e)
    {t : DeclarationTag} (hc : .declarationTag t ∈ e.children) :
    diag .title_invalid_content e.span ∈ check syn st o c :=
  (title_content_at_iff syn st o c hd hp).mpr ⟨ht, _, hc, by simp [TitleNode]⟩

/-- The same without the condition about the positions of the elements: the component is rejected. -/
theorem title_rejects_any (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) {c : Component}
    {e : Element} {a : List Anc} (hp : Placed c e a) (ht : TitleElement a e)
    {t : DeclarationTag} (hc : .declarationTag t ∈ e.children) :
    ∃ d ∈ check syn st o c, d.code = .title_invalid_content :=
  (title_content_iff syn st o c).mpr ⟨e, a, hp, ht, _, hc, by simp [TitleNode]⟩

/-! ## `textarea` -/

section
open SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full SvelteSyntax.RowsFail
  SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg02Markup01 SvelteSyntax.Pkg02Markup02
  SvelteSyntax.Pkg02Markup03 SvelteSyntax.Pkg10TemplateTags01

/-- **decl.placement**, "nor to the content of `textarea`, which contains only text and expression
    tags": no `textarea` element that the parser constructs, at any place of the component, contains
    a declaration tag. -/
theorem textarea_content {C : SvelteSyntax.Build.Ctx} {X : Ext} {c : Component}
    {md : SvelteSyntax.Pkg02Markup02.Mode} {e : Element}
    (h : SvelteSyntax.Build.construct C X = some c) (ho : Occurs c md (.element e)) (hr : e.form = .regular)
    (hn : e.name = "textarea") (hc : e.ending ≠ .selfClosing) (t : DeclarationTag) :
    .declarationTag t ∉ e.children := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := textarea_element h ho hr hn hc
  intro ht
  rcases h _ ht with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- **decl.placement**, "so that `{const x = 1}` there is read as an expression tag and rejected with
    `js_parse_error`": let the content of a `textarea` begin at `j`, let its text and expression tags
    from `j` to `t` match, and let the text from `t` be a declaration tag (`DeclTagAt`) whose
    declaration begins at `k`. If no expression can be parsed at `k`, and the source text stops there
    (the first error is there), its code is `js_parse_error`. -/
theorem textarea_error {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X)
    (XTs : Option Ext) {D : DeclOracle} {P : Parser} {s j t k d m Δ Δ'}
    (h : Reaches S X s (.ref NT.RegularElementTextareaContent) j Δ)
    (hm : Match grammar S X rule32 j Δ (some (t, Δ'))) (ht : DeclTagAt S X P t k d m)
    (he : X .expression k = none) (hs : StopsAt S X k) (ho : OneError S X D k 4) :
    syntaxCode S X XTs D = some "js_parse_error" := by
  refine expression_error hX XTs
    (atExpression_value ((h.call rule_textarea).starEnd hm).left ht.1 ht.2.1) ?_ he hs ho
  rw [Pkg02Markup01.wsAt_iff]
  rcases word_head ht.2.2.1 with h | h | h <;> rw [cpAt_some h] <;> decide

end

end SvelteStatic.Pkg10TemplateTags05
