/-
  Annex D.5 (SvelteStatic), package 10-template-tags-05: the warning `state_referenced_locally` for
  the bindings of declaration tags (decl.warn.referenced-locally), on the ECMAScript syntax trees of
  the component.

  The rule is that of packages 04-state-03 (state variables) and 05-derived-effects-01 (deriveds).
  There the place of a read is described by scopes (`TagRead`). Here it is described by the template:
  a **place** is the root fragment or a fragment that a node contains (`fragPlaces`), and
  `referenced_locally_iff` says that a read of a binding of a declaration tag warns exactly when it is
  in a declaration tag of the same place, or in the initializer of a const tag when the place is the
  root fragment.

  `checkLocal`, which the subcommand `pkg-10-template-tags-05` runs, also tests that the fragments of
  the template have different scopes; they are named by the positions of the nodes in the source.
-/
import SvelteStatic.Pkg04State03Warn

namespace SvelteStatic.Pkg10TemplateTags05

open SvelteCore SvelteStatic.Es
open SvelteStatic.Unified hiding mem_nodes_iff
open SvelteStatic.Pkg05DerivedEffects01 hiding check ok_of_check
open SvelteStatic.Pkg04State03 (Source TFrag Place3 inner NodeAt visits mem_visits rootPlace nodeT
  componentSource mem_template IsStateCall Referenceable StateVar stateInit_iff nameIdents)

/-! ## The fragments of a template -/

/-- The fragments of the nodes in the place `p` and of their contents (sec-fragments): `p` itself, and
    every fragment that a node in it contains. -/
def fragPlaces (p : Place3) : List Place3 :=
  p :: (visits p.1 p.2.1 p.2.2).flatMap (fun v => inner v.1 v.2.1 v.2.2)

theorem mem_fragPlaces {p q : Place3} : q ∈ fragPlaces p ↔
    q = p ∨ ∃ bl ch n, NodeAt p bl ch n ∧ q ∈ inner bl ch n := by
  simp only [fragPlaces, List.mem_cons, List.mem_flatMap]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨⟨bl, ch, n⟩, h, hq⟩; exact ⟨bl, ch, n, mem_visits.mp h, hq⟩
  · rintro ⟨bl, ch, n, h, hq⟩; exact ⟨(bl, ch, n), mem_visits.mpr h, hq⟩

/-- A node occurs in a template exactly when it is a direct child of one of its fragments. -/
theorem nodeAt_iff {p : Place3} {bl : Bool} {ch : List ScopeId} {n : Node} :
    NodeAt p bl ch n ↔ ∃ ns, (bl, ch, ns) ∈ fragPlaces p ∧ n ∈ ns := by
  constructor
  · intro h
    induction h with
    | here h => exact ⟨_, mem_fragPlaces.mpr (.inl rfl), h⟩
    | @inside b b' ch ch' ns m n q hm hq _ ih =>
      obtain ⟨ns', h1, h2⟩ := ih
      refine ⟨ns', mem_fragPlaces.mpr (.inr ?_), h2⟩
      rcases mem_fragPlaces.mp h1 with h | ⟨b1, c1, n1, h3, h4⟩
      · subst h; exact ⟨_, _, m, .here hm, hq⟩
      · exact ⟨b1, c1, n1, .inside hm hq h3, h4⟩
  · rintro ⟨ns, h, hn⟩
    rcases mem_fragPlaces.mp h with rfl | ⟨b1, c1, n1, h3, h4⟩
    · exact .here hn
    · have key : ∀ {p : Place3} {b : Bool} {c : List ScopeId} {m : Node}, NodeAt p b c m →
          (bl, ch, ns) ∈ inner b c m → NodeAt p bl ch n := by
        intro p b c m h
        induction h with
        | here h => exact fun hq => .inside h hq (.here hn)
        | inside h1 h2 _ ih => exact fun hq => .inside h1 h2 (ih hq)
      exact key h3 h4

/-- The scopes of the fragments of a template are different: they are named by the positions of the
    nodes that contain the fragments (sec-scope-tree, sec-source-positions). -/
def okPlaces (c : Component) : Bool :=
  decide ((fragPlaces (rootPlace c)).map (fun q => headScope q.2.1)).Nodup

/-- **The check of `state_referenced_locally`** (decl.warn.referenced-locally): the warnings of
    packages 04-state-03 and 05-derived-effects-01 for a component whose trees have the shape of
    parsed trees and whose fragments have different scopes. -/
def checkLocal (tree : Js → List Es) (opt : Option Bool) (c : Component) :
    Except String (List UDiag) :=
  let u := componentSource tree opt c
  if u.ok && okPlaces c then .ok (u.localDiags ++ u.prog.warnDiags)
  else .error "the trees do not have the shape of parsed trees"

/-! ## The fragments of the tags -/

section
variable {tree : Js → List Es} {opt : Option Bool} {c : Component}

theorem jsFrags_role {r : Pkg05DerivedEffects01.Role} {ch : List ScopeId} {j : Js} {f : Frag}
    (h : f ∈ jsFrags tree r ch j) : f.role = r := by
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp h; rfl

theorem optFrags_role {r : Pkg05DerivedEffects01.Role} {ch : List ScopeId} {j : Option Js} {f : Frag}
    (h : f ∈ optFrags tree r ch j) : f.role = r := by
  cases j with
  | none => cases h
  | some j => exact jsFrags_role h

theorem valueFrags_role {ch : List ScopeId} {v : AttrValue} {f : Frag}
    (h : f ∈ valueFrags tree ch v) : f.role = .expr := by
  obtain ⟨x, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · exact jsFrags_role h
  · cases h

/-- The template expressions that are neither a declaration tag nor the initializer of a const tag. -/
def Other (f : Frag) : Prop := f.role ≠ .declTag ∧ f.role ≠ .constInit

theorem other_of {f : Frag} {r : Pkg05DerivedEffects01.Role} (h : f.role = r) (h1 : r ≠ .declTag) (h2 : r ≠ .constInit) :
    Other f := ⟨h ▸ h1, h ▸ h2⟩

theorem itemFrags_other {ch : List ScopeId} {i : AttrItem} {f : Frag}
    (h : f ∈ itemFrags tree ch i) : Other f := by
  unfold itemFrags at h
  split at h
  · exact other_of (valueFrags_role h) (by simp) (by simp)
  · exact other_of (jsFrags_role h) (by simp) (by simp)
  · exact other_of (jsFrags_role h) (by simp) (by simp)
  · split at h
    · unfold bindFrags at h
      split at h
      · cases List.mem_singleton.mp h; exact ⟨by simp, by simp⟩
      · split at h
        · exact other_of (jsFrags_role h) (by simp) (by simp)
        · cases h
    · cases h
    · split at h
      · exact other_of (valueFrags_role h) (by simp) (by simp)
      · cases h

theorem letFrags_other {ch : List ScopeId} {i : AttrItem} {f : Frag}
    (h : f ∈ letFrags tree ch i) : Other f := by
  unfold letFrags at h
  split at h
  · split at h
    · cases List.mem_singleton.mp h; exact ⟨by simp, by simp⟩
    · split at h
      · exact other_of (jsFrags_role h) (by simp) (by simp)
      · cases h
    · cases h
  · cases h

/-- Which fragments of a node are a declaration tag or the initializer of a const tag. -/
theorem ownFrags_tag {ch : List ScopeId} {n : Node} {f : Frag} (h : f ∈ ownFrags tree ch n) :
    Other f ∨ (∃ t, n = .declarationTag t ∧ f ∈ jsFrags tree .declTag ch t.declaration) ∨
      ∃ t, n = .constTag t ∧ f ∈ jsFrags tree .constInit ch t.init := by
  cases n with
  | text | comment => cases h
  | expressionTag | htmlTag | renderTag | keyBlock =>
    exact .inl (other_of (jsFrags_role h) (by simp) (by simp))
  | debugTag => exact .inl (other_of (optFrags_role h) (by simp) (by simp))
  | constTag t =>
    rcases List.mem_append.mp h with h | h
    · exact .inl (other_of (jsFrags_role h) (by simp) (by simp))
    · exact .inr (.inr ⟨t, rfl, h⟩)
  | declarationTag t => exact .inr (.inl ⟨t, rfl, h⟩)
  | element e =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h; exact .inl (itemFrags_other h)
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h; exact .inl (letFrags_other h)
  | ifBlock b =>
    obtain ⟨br, _, h⟩ := List.mem_flatMap.mp h
    exact .inl (other_of (jsFrags_role h) (by simp) (by simp))
  | eachBlock b =>
    refine .inl ?_
    simp only [ownFrags, List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · exact other_of (jsFrags_role h) (by simp) (by simp)
    · exact other_of (optFrags_role h) (by simp) (by simp)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h; exact ⟨by simp [nameFrag], by simp [nameFrag]⟩
    · exact other_of (optFrags_role h) (by simp) (by simp)
  | awaitBlock b =>
    refine .inl ?_
    simp only [ownFrags, List.mem_append] at h
    rcases h with (h | h) | h
    · exact other_of (jsFrags_role h) (by simp) (by simp)
    · exact other_of (optFrags_role h) (by simp) (by simp)
    · exact other_of (optFrags_role h) (by simp) (by simp)
  | snippetBlock b =>
    refine .inl ?_
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨by simp [nameFrag], by simp [nameFrag]⟩
    · exact other_of (jsFrags_role h) (by simp) (by simp)

/-- The fragment `f` is the declaration of a declaration tag that is a direct child of the
    fragment `q` of the template (decl.warn.referenced-locally). -/
def InTagOf (tree : Js → List Es) (q : Place3) (f : Frag) : Prop :=
  ∃ t, .declarationTag t ∈ q.2.2 ∧ f ∈ jsFrags tree .declTag q.2.1 t.declaration

/-- The fragment `f` is the initializer of a const tag, anywhere in the template
    (decl.warn.referenced-locally). -/
def InConstInit (tree : Js → List Es) (c : Component) (f : Frag) : Prop :=
  ∃ q ∈ fragPlaces (rootPlace c), ∃ t, .constTag t ∈ q.2.2 ∧
    f ∈ jsFrags tree .constInit q.2.1 t.init

/-- The program of a component has the fragments of the scripts and those of the nodes of the
    template. -/
theorem mem_frags {f : Frag} : f ∈ (componentSource tree opt c).prog.frags ↔
    (f ∈ moduleFrags tree c ∨ f ∈ instanceFrags tree c) ∨
      ∃ bl ch n t, NodeAt (rootPlace c) bl ch n ∧ t ∈ nodeT tree bl ch n ∧ t.frag = f := by
  simp only [Source.prog, List.mem_append, List.mem_map]
  refine or_congr ?_ ?_
  · simp only [componentSource, List.mem_append]
  · constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨bl, ch, n, h1, h2⟩ := mem_template.mp ht
      exact ⟨bl, ch, n, t, h1, h2, rfl⟩
    · rintro ⟨bl, ch, n, t, h1, h2, rfl⟩; exact ⟨t, mem_template.mpr ⟨bl, ch, n, h1, h2⟩, rfl⟩

theorem moduleFrags_shape {f : Frag} (h : f ∈ moduleFrags tree c) :
    f.role = .stmt ∧ f.place = .moduleScript ∧ f.ctx.encl = [moduleTop] := by
  unfold moduleFrags at h
  split at h
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h; exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem instanceFrags_shape {f : Frag} (h : f ∈ instanceFrags tree c) :
    f.role = .stmt ∧ f.place = .instanceScript ∧ f.ctx.encl = [instanceTop] := by
  unfold instanceFrags at h
  split at h
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h; exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem nodeT_tag {bl : Bool} {ch : List ScopeId} {n : Node} {t : TFrag}
    (h : t ∈ nodeT tree bl ch n) :
    Other t.frag ∨ (∃ d, n = .declarationTag d ∧ t.frag ∈ jsFrags tree .declTag ch d.declaration) ∨
      ∃ d, n = .constTag d ∧ t.frag ∈ jsFrags tree .constInit ch d.init := by
  cases n with
  | element e =>
    simp only [nodeT, List.mem_append, List.mem_flatMap, List.mem_map] at h
    rcases h with (⟨it, _, f, h2, rfl⟩ | ⟨f, ⟨i, _, h2⟩, rfl⟩) | ⟨q, _, rfl⟩
    · exact .inl (itemFrags_other h2)
    · exact .inl (letFrags_other h2)
    · exact .inl ⟨by simp, by simp⟩
  | _ =>
    simp only [nodeT, List.mem_map] at h
    obtain ⟨f, h, rfl⟩ := h
    exact ownFrags_tag h

/-- A fragment with the role of a declaration tag is one, in a fragment of the template. -/
theorem declTag_iff {f : Frag} (h : f ∈ (componentSource tree opt c).prog.frags) :
    f.role = .declTag ↔ ∃ q ∈ fragPlaces (rootPlace c), InTagOf tree q f := by
  constructor
  · intro hr
    rcases mem_frags.mp h with (h | h) | ⟨bl, ch, n, t, h1, h2, rfl⟩
    · rw [(moduleFrags_shape h).1] at hr; cases hr
    · rw [(instanceFrags_shape h).1] at hr; cases hr
    · obtain ⟨ns, h3, h4⟩ := nodeAt_iff.mp h1
      rcases nodeT_tag h2 with h5 | ⟨d, rfl, h5⟩ | ⟨d, rfl, h5⟩
      · exact absurd hr h5.1
      · exact ⟨_, h3, d, h4, h5⟩
      · rw [jsFrags_role h5] at hr; cases hr
  · rintro ⟨q, _, t, _, h⟩; exact jsFrags_role h

/-- A fragment with the role of the initializer of a const tag is one. -/
theorem constInit_iff {f : Frag} (h : f ∈ (componentSource tree opt c).prog.frags) :
    f.role = .constInit ↔ InConstInit tree c f := by
  constructor
  · intro hr
    rcases mem_frags.mp h with (h | h) | ⟨bl, ch, n, t, h1, h2, rfl⟩
    · rw [(moduleFrags_shape h).1] at hr; cases hr
    · rw [(instanceFrags_shape h).1] at hr; cases hr
    · obtain ⟨ns, h3, h4⟩ := nodeAt_iff.mp h1
      rcases nodeT_tag h2 with h5 | ⟨d, rfl, h5⟩ | ⟨d, rfl, h5⟩
      · exact absurd hr h5.2
      · rw [jsFrags_role h5] at hr; cases hr
      · exact ⟨_, h3, d, h4, h5⟩
  · rintro ⟨q, _, t, _, h⟩; exact jsFrags_role h

theorem jsFrags_shape {r : Pkg05DerivedEffects01.Role} {ch : List ScopeId} {j : Js} {f : Frag}
    (h : f ∈ jsFrags tree r ch j) : f.place = .template ∧ f.ctx = ctxOf templateTop ch := by
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp h; exact ⟨rfl, rfl⟩

/-- The fragments of a declaration tag of the template are fragments of the program. -/
theorem InTagOf.mem {q : Place3} (hq : q ∈ fragPlaces (rootPlace c)) {f : Frag}
    (h : InTagOf tree q f) : f ∈ (componentSource tree opt c).prog.frags := by
  obtain ⟨t, h1, h2⟩ := h
  refine mem_frags.mpr (.inr ⟨q.1, q.2.1, .declarationTag t, ⟨f, false, false⟩,
    nodeAt_iff.mpr ⟨q.2.2, hq, h1⟩, ?_, rfl⟩)
  exact List.mem_map.mpr ⟨f, h2, rfl⟩

/-- The place and the function of a template expression. -/
def Shape (f : Frag) : Prop := f.place = .template ∧ f.ctx.encl = [templateTop]

theorem nodeT_shape {bl : Bool} {ch : List ScopeId} {x : Node} {tf : TFrag}
    (h : tf ∈ nodeT tree bl ch x) :
    Shape tf.frag := by
  have hj : ∀ {r ch j f}, f ∈ jsFrags tree r ch j → Shape f :=
    fun h => ⟨(jsFrags_shape h).1, by rw [(jsFrags_shape h).2]; rfl⟩
  have hop : ∀ {r ch j f}, f ∈ optFrags tree r ch j → Shape f := by
    intro r ch j f h
    cases j with
    | none => cases h
    | some j => exact hj h
  have hv : ∀ {ch v f}, f ∈ valueFrags tree ch v → Shape f := by
    intro ch v f h
    obtain ⟨x, _, h⟩ := List.mem_flatMap.mp h
    split at h
    · exact hj h
    · cases h
  have hi : ∀ {ch i f}, f ∈ itemFrags tree ch i → Shape f := by
    intro ch i f h
    unfold itemFrags at h
    split at h
    · exact hv h
    · exact hj h
    · exact hj h
    · split at h
      · unfold bindFrags at h
        split at h
        · cases List.mem_singleton.mp h; exact ⟨rfl, rfl⟩
        · split at h
          · exact hj h
          · cases h
      · cases h
      · split at h
        · exact hv h
        · cases h
  have hl : ∀ {ch i f}, f ∈ letFrags tree ch i → Shape f := by
    intro ch i f h
    unfold letFrags at h
    split at h
    · split at h
      · cases List.mem_singleton.mp h; exact ⟨rfl, rfl⟩
      · split at h
        · exact hj h
        · cases h
      · cases h
    · cases h
  cases x with
  | element e =>
    simp only [nodeT, List.mem_append, List.mem_flatMap, List.mem_map] at h
    rcases h with (⟨it, _, f, h2, rfl⟩ | ⟨f, ⟨i, _, h2⟩, rfl⟩) | ⟨q, _, rfl⟩
    · exact hi h2
    · exact hl h2
    · exact ⟨rfl, rfl⟩
  | _ =>
    simp only [nodeT, List.mem_map] at h
    obtain ⟨f, h, rfl⟩ := h
    simp only [ownFrags, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil] at h <;>
    first
      | exact hj h
      | exact hop h
      | (rcases h with h | h <;> exact hj h)
      | (obtain ⟨_, _, h⟩ := h; exact hj h)
      | (rcases h with ((h | h) | ⟨_, _, rfl⟩) | h <;> first | exact ⟨rfl, rfl⟩ | exact hj h | exact hop h)
      | (rcases h with (h | h) | h <;> first | exact hj h | exact hop h)
      | (rcases h with rfl | h <;> first | exact ⟨rfl, rfl⟩ | exact hj h)
      | exact h.elim

/-! ## The bindings of a declaration tag -/

variable {pl : Place3} {t : DeclarationTag} {k : VarKind} {i : List Es} {m : String} {b : Span}

/-- `m`, declared at the span `b`, is a **binding declared by the declaration tag** `t`, which is a
    direct child of the fragment `pl` of the template (decl.warn.referenced-locally): the pattern of
    a declarator of its declaration, with the initializer `i`, binds it. The declaration is a `let`
    or `const` declaration (sec-declaration-tag-syntax). -/
structure TagBinding (tree : Js → List Es) (c : Component) (pl : Place3) (t : DeclarationTag)
    (i : List Es) (m : String) (b : Span) : Prop where
  place : pl ∈ fragPlaces (rootPlace c)
  child : .declarationTag t ∈ pl.2.2
  binds : ∃ k decls vsp pat dsp, .varDecl k decls vsp ∈ tree t.declaration ∧ k ≠ .var_ ∧
    .declarator pat i dsp ∈ decls ∧ (m, b) ∈ boundIds pat

/-- **Locally referenceable** (sec-declaration-tag-warnings): declared with `$derived` or
    `$derived.by`, with `$state.raw`, or with `$state` when the binding is reassigned or the argument
    is statically non-proxyable (state.warn.referenced-locally,
    state.warn.referenced-locally-object). -/
def LocallyReferenceable (u : Source) (i : List Es) (b : Span) : Prop :=
  IsDerivedCall u.prog i ∨ ∃ raw args, IsStateCall u raw args i ∧ Referenceable u raw args b

theorem not_both {u : Source} {raw : Bool} {args : List Es} (h : IsStateCall u raw args i) :
    ¬ IsDerivedCall u.prog i := by
  obtain ⟨s, callee, o, cs, rfl, h, _⟩ := h
  rintro ⟨r, s', callee', args', o', cs', hr, he, hc, _⟩
  cases he
  rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hr with rfl | rfl <;> simp [RuneCallee] at hc

theorem TagBinding.declared (h : TagBinding tree c pl t i m b) :
    ∃ g k decls vsp, g ∈ (componentSource tree opt c).prog.frags ∧ g.place = .template ∧
      g.ctx = ctxOf templateTop pl.2.1 ∧
      DeclaredVar (componentSource tree opt c).prog g m b k i [.varDecl k decls vsp] ∧
      ∃ d ∈ (componentSource tree opt c).prog.decls, d.sp = b ∧ d.scope = headScope pl.2.1 := by
  obtain ⟨hp, hc, k, decls, vsp, pat, dsp, hx, hk, hd, hb⟩ := h
  have hg : (⟨.varDecl k decls vsp, .declTag, .template, ctxOf templateTop pl.2.1⟩ : Frag) ∈
      jsFrags tree .declTag pl.2.1 t.declaration := List.mem_map.mpr ⟨_, hx, rfl⟩
  have hm := InTagOf.mem (opt := opt) hp ⟨t, hc, hg⟩
  refine ⟨_, k, decls, vsp, hm, rfl, rfl, ⟨pat, dsp, decls, vsp, [], rfl, ⟨hm, ?_⟩, hb⟩, ?_⟩
  · exact .kid (show _ ∈ Es.children (.varDecl k decls vsp) from hd) (.refl _ _)
  · obtain ⟨c', h1, h2, _⟩ := walk_bound pat (Es.varForm k) i (ctxOf templateTop pl.2.1) m b hb
    refine ⟨⟨m, b, Es.varForm k, c', i⟩, ?_, rfl, ?_⟩
    · refine List.mem_filterMap.mpr ⟨.decl m b (Es.varForm k) c' i, List.mem_flatMap.mpr ⟨_, hm, ?_⟩, rfl⟩
      simp only [Frag.items, Pkg05DerivedEffects01.Role.wmode, walk]
      have : ∀ {ds : List Es}, .declarator pat i dsp ∈ ds →
          walk (.decl (Es.varForm k) i) (ctxOf templateTop pl.2.1) pat ⊆
            walkDecls k (ctxOf templateTop pl.2.1) ds := by
        intro ds
        induction ds with
        | nil => intro h; cases h
        | cons e es ih =>
          intro h x hx
          rcases List.mem_cons.mp h with rfl | h2
          · simp only [walkDecls, List.mem_append]; exact .inl (.inl hx)
          · have h3 := ih h2 hx
            clear h
            cases e <;> first | exact h3 | (simp only [walkDecls, List.mem_append]; exact .inr h3)
      exact this hd h1
    · simp only [Decl.scope, declScopeOf]
      rw [ite_eq_right (by cases k <;> first | exact absurd rfl hk | decide), h2]
      rfl

/-! ## The requirement -/

theorem okPlaces_eq (h : okPlaces c = true) {q q' : Place3} (hq : q ∈ fragPlaces (rootPlace c))
    (hq' : q' ∈ fragPlaces (rootPlace c)) (he : headScope q.2.1 = headScope q'.2.1) : q = q' :=
  eq_of_nodup_map (of_decide_eq_true h) hq hq' he

theorem ok_of_checkLocal {ds : List UDiag} (h : checkLocal tree opt c = .ok ds) :
    (componentSource tree opt c).ok = true ∧ okPlaces c = true ∧
      ds = (componentSource tree opt c).localDiags ++ (componentSource tree opt c).prog.warnDiags := by
  unfold checkLocal at h
  dsimp only at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true] at h1
    exact ⟨h1.1, h1.2, by cases h; rfl⟩
  · cases h

/-- The tag of a read, by the scope of the binding, is the tag by the template. -/
theorem tagRead_iff (ho : okPlaces c = true) (hw : (componentSource tree opt c).prog.ok = true)
    (h : TagBinding tree c pl t i m b) {f : Frag}
    (hf : f ∈ (componentSource tree opt c).prog.frags) :
    TagRead (componentSource tree opt c).prog f b ↔
      InTagOf tree pl f ∨ (InConstInit tree c f ∧ pl = rootPlace c) := by
  obtain ⟨_, _, _, _, _, _, _, _, d, hd, hs, hsc⟩ := h.declared (opt := opt)
  have hroot : (componentSource tree opt c).prog.rootScope = headScope (rootPlace c).2.1 := rfl
  have h1 : TagRead (componentSource tree opt c).prog f b ↔
      (f.role = .declTag ∧ headScope pl.2.1 = headScope f.ctx.chain) ∨
      (f.role = .constInit ∧ headScope pl.2.1 = headScope (rootPlace c).2.1) := by
    unfold TagRead
    rw [← hroot, ← hsc]
    constructor
    · rintro ⟨d', hd', hs', h⟩
      obtain rfl := decl_unique hw hd' hd (by rw [hs, hs'])
      exact h
    · exact fun h => ⟨d, hd, hs, h⟩
  rw [h1, declTag_iff hf, constInit_iff hf]
  refine or_congr ⟨?_, fun h2 => ⟨⟨pl, h.place, h2⟩, ?_⟩⟩ (and_congr_right fun _ => ⟨fun he => ?_, fun he => by rw [he]⟩)
  · rintro ⟨⟨q, hq, h2⟩, he⟩
    have hc : f.ctx = ctxOf templateTop q.2.1 := (jsFrags_shape h2.choose_spec.2).2
    rw [hc] at he
    obtain rfl := okPlaces_eq ho h.place hq he
    exact h2
  · rw [(jsFrags_shape h2.choose_spec.2).2]; rfl
  · exact okPlaces_eq ho h.place (mem_fragPlaces.mpr (.inl rfl)) he

/-- The place of a read outside every function, and the function of the declaration. -/
theorem place_iff (ho : okPlaces c = true) (hw : (componentSource tree opt c).prog.ok = true)
    (h : TagBinding tree c pl t i m b) {f g : Frag}
    (hf : f ∈ (componentSource tree opt c).prog.frags) (hg : g.ctx = ctxOf templateTop pl.2.1)
    {anc : List Es} {decls : List Es} {vsp : Span} :
    (SameFunction f anc g [.varDecl k decls vsp] ∧
      (f.place = .template → (∃ F ∈ anc, isFunc F = true) ∨
        TagRead (componentSource tree opt c).prog f b)) ↔
    (∀ F ∈ anc, isFunc F = false) ∧
      (InTagOf tree pl f ∨ (InConstInit tree c f ∧ pl = rootPlace c)) := by
  rw [tagRead_iff ho hw h hf]
  have hanc : ([.varDecl k decls vsp] : List Es).filter isFunc = [] := rfl
  have hfun : (∀ F ∈ anc, isFunc F = false) ↔ anc.filter isFunc = [] := by
    rw [List.filter_eq_nil_iff]
    exact forall_congr' fun F => forall_congr' fun _ => by rw [Bool.not_eq_true]
  have htag : ∀ {f}, InTagOf tree pl f ∨ (InConstInit tree c f ∧ pl = rootPlace c) →
      f.place = .template ∧ f.ctx.encl = [templateTop] := by
    rintro f (h | ⟨⟨q, _, h⟩, _⟩)
    · have := jsFrags_shape h.choose_spec.2; exact ⟨this.1, by rw [this.2]; rfl⟩
    · have := jsFrags_shape h.choose_spec.2; exact ⟨this.1, by rw [this.2]; rfl⟩
  unfold SameFunction
  rw [hanc, hfun]
  cases hx : anc.filter isFunc with
  | cons F fs => simp
  | nil =>
    simp only [List.head?_nil, true_and]
    have hno : ¬ ∃ F ∈ anc, isFunc F = true := by
      rintro ⟨F, h1, h2⟩
      have := List.mem_filter.mpr ⟨h1, h2⟩
      rw [hx] at this; cases this
    constructor
    · rintro ⟨h1, h2⟩
      have hpl : f.place = .template := by
        rw [hg, show (ctxOf templateTop pl.2.1).encl = [templateTop] from rfl] at h1
        rcases mem_frags.mp hf with (h3 | h3) | ⟨bl, ch, n, tf, h3, h4, rfl⟩
        · rw [(moduleFrags_shape h3).2.2] at h1; exact absurd h1 (by decide)
        · rw [(instanceFrags_shape h3).2.2] at h1; exact absurd h1 (by decide)
        · exact (nodeT_shape h4).1
      exact (h2 hpl).resolve_left hno
    · intro h1
      exact ⟨by rw [(htag h1).2, hg]; rfl, fun _ => .inr h1⟩

/-- **decl.warn.referenced-locally.** Let `m`, declared at `b`, be a binding of a declaration tag `t`
    that is a direct child of the fragment `pl` of the template. For every reference `n` at `s`,
    anywhere in the component, that denotes it: the warning `state_referenced_locally` is emitted at
    the reference if and only if
    * the binding is locally referenceable,
    * the reference reads it: it is not the whole left operand of an assignment nor the operand of
      an update expression,
    * it is not inside a function,
    * it is not inside an argument of a rune call `$derived(...)` or `$inspect(...)`, nor inside a
      fallback of the pattern of a `$props()` declaration, and
    * it is in a declaration tag that is a direct child of the same fragment, or in the initializer
      of a const tag anywhere in the component when `t` is a direct child of the root fragment. -/
theorem referenced_locally_iff {ds : List UDiag} (hok : checkLocal tree opt c = .ok ds)
    (h : TagBinding tree c pl t i m b) {f : Frag} {n : String} {s : Span} {anc : List Es}
    (ho : Occ (componentSource tree opt c).prog f (.ident n s) anc) (hn : NotSpec anc)
    (hb : ¬ BindPos (f.role.isPattern = true) (.ident n s) anc)
    (hd : Denotes (componentSource tree opt c).prog s b) :
    ⟨.es .state_referenced_locally, s⟩ ∈ ds ↔
      LocallyReferenceable (componentSource tree opt c) i b ∧
      ¬ Written (componentSource tree opt c).prog s ∧ (∀ F ∈ anc, isFunc F = false) ∧
      ¬ InTrackedArgument (componentSource tree opt c).prog s ∧
      ¬ InPropsFallback (componentSource tree opt c).prog s ∧
      (InTagOf tree pl f ∨ (InConstInit tree c f ∧ pl = rootPlace c)) := by
  obtain ⟨hu, hpl, rfl⟩ := ok_of_checkLocal hok
  have hw := Pkg04State03.Source.ok.prog hu
  obtain ⟨g, k, decls, vsp, hg, hgp, hgc, hv, _⟩ := h.declared (opt := opt)
  have hplace := place_iff (k := k) (anc := anc) (decls := decls) (vsp := vsp) hpl hw h ho.1 hgc
  obtain ⟨r, d, hr, hrs, hres, _, _, _, _, hdi, _⟩ := hd.decl hw hv
  -- what the rules of the two packages say about a binding with the initializer `i`
  have hstate : ⟨.es .state_referenced_locally, s⟩ ∈ (componentSource tree opt c).localDiags →
      ∃ raw args, IsStateCall (componentSource tree opt c) raw args i := by
    intro hm
    obtain ⟨_, f', hf', r', hr', hs', hwn⟩ := Pkg04State03.mem_localDiags.mp hm
    obtain rfl := site_unique hw (mem_sites.mpr ⟨f', hf', hr'⟩) hr (by rw [hrs, hs'])
    unfold Source.warns at hwn
    rw [hres] at hwn
    dsimp only at hwn
    split at hwn
    · cases hwn
    · rename_i raw args hi
      exact ⟨raw, args, hdi ▸ stateInit_iff.mp hi⟩
  have hder : ⟨.es .state_referenced_locally, s⟩ ∈ (componentSource tree opt c).prog.warnDiags →
      IsDerivedCall (componentSource tree opt c).prog i := by
    intro hm
    obtain ⟨_, f', hf', r', hr', hs', hwn⟩ := mem_warnDiags.mp hm
    obtain rfl := site_unique hw (mem_sites.mpr ⟨f', hf', hr'⟩) hr (by rw [hrs, hs'])
    unfold Prog.warns at hwn
    rw [hres] at hwn
    simp only [Bool.and_eq_true] at hwn
    exact isDerivedInit_iff.mp (hdi ▸ hwn.1.1.1.1.1)
  have hS : ∀ raw args, IsStateCall (componentSource tree opt c) raw args i →
      (⟨.es .state_referenced_locally, s⟩ ∈ (componentSource tree opt c).localDiags ↔
        Referenceable (componentSource tree opt c) raw args b ∧ ¬ Written (componentSource tree opt c).prog s ∧
        ¬ InTrackedArgument (componentSource tree opt c).prog s ∧
        ¬ InPropsFallback (componentSource tree opt c).prog s ∧
        SameFunction f anc g [.varDecl k decls vsp] ∧
        (f.place = .template → (∃ F ∈ anc, isFunc F = true) ∨
          TagRead (componentSource tree opt c).prog f b)) := by
    intro raw args hi
    have h1 := Pkg04State03.referenced_locally_iff (u := componentSource tree opt c)
      (ds := (componentSource tree opt c).diags) (by simp [Pkg04State03.check, hu]) ho hn hb
      ⟨i, hv, hi⟩ hd
    rw [Pkg04State03.mem_diags_local] at h1
    rw [Pkg04State03.mem_localDiags]
    exact ⟨fun h2 => h1.mp h2.2, fun h2 => ⟨rfl, h1.mpr h2⟩⟩
  have hD : IsDerivedCall (componentSource tree opt c).prog i →
      (⟨.es .state_referenced_locally, s⟩ ∈ (componentSource tree opt c).prog.warnDiags ↔
        ¬ Written (componentSource tree opt c).prog s ∧
        ¬ InTrackedArgument (componentSource tree opt c).prog s ∧
        ¬ InPropsFallback (componentSource tree opt c).prog s ∧
        SameFunction f anc g [.varDecl k decls vsp] ∧
        (f.place = .template → (∃ F ∈ anc, isFunc F = true) ∨
          TagRead (componentSource tree opt c).prog f b)) := by
    intro hi
    have h1 := Pkg05DerivedEffects01.referenced_locally_iff (p := (componentSource tree opt c).prog)
      (ds := (componentSource tree opt c).prog.diags) (by simp [Pkg05DerivedEffects01.check, hw]) ho
      hn hb ⟨i, hv, hi⟩ hd
    rw [mem_diags, mem_constDiags, mem_bindDiags, mem_exportDiags] at h1
    rw [← h1]
    refine ⟨fun h2 => .inr (.inr (.inr (.inr h2))), ?_⟩
    rintro (h2 | h2 | h2 | h2 | h2)
    · exact absurd h2 (not_mem_runeDiags_of_code (by simp))
    · cases h2.1
    · cases h2.1
    · rcases h2 with h2 | h2 <;> cases h2.1
    · exact h2
  rw [List.mem_append]
  constructor
  · rintro (hm | hm)
    · obtain ⟨raw, args, hi⟩ := hstate hm
      obtain ⟨h1, h2, h3, h4, h5⟩ := (hS raw args hi).mp hm
      obtain ⟨h6, h7⟩ := hplace.mp h5
      exact ⟨.inr ⟨raw, args, hi, h1⟩, h2, h6, h3, h4, h7⟩
    · have hi := hder hm
      obtain ⟨h2, h3, h4, h5⟩ := (hD hi).mp hm
      obtain ⟨h6, h7⟩ := hplace.mp h5
      exact ⟨.inl hi, h2, h6, h3, h4, h7⟩
  · rintro ⟨hl, h2, h6, h3, h4, h7⟩
    have h5 := hplace.mpr ⟨h6, h7⟩
    rcases hl with hi | ⟨raw, args, hi, h1⟩
    · exact .inr ((hD hi).mpr ⟨h2, h3, h4, h5⟩)
    · exact .inl ((hS raw args hi).mpr ⟨h1, h2, h3, h4, h5⟩)

/-- **decl.warn.referenced-locally**, the last sentence, "reads of state declared in the instance
    script from declaration tags and const tags do not cause it": a read of a variable of the
    instance script, outside every function, in the template causes no warning. -/
theorem instance_no_warning {ds : List UDiag} (hok : checkLocal tree opt c = .ok ds)
    {g f : Frag} {k : VarKind} {anc anc' : List Es} {n : String} {s : Span}
    (hg : g ∈ instanceFrags tree c)
    (hv : DeclaredVar (componentSource tree opt c).prog g m b k i anc')
    (hanc : ∀ F ∈ anc', isFunc F = false)
    (ho : Occ (componentSource tree opt c).prog f (.ident n s) anc) (hn : NotSpec anc)
    (hb : ¬ BindPos (f.role.isPattern = true) (.ident n s) anc) (hf : f.place = .template)
    (hd : Denotes (componentSource tree opt c).prog s b) :
    ⟨.es .state_referenced_locally, s⟩ ∉ ds := by
  obtain ⟨hu, hpl, rfl⟩ := ok_of_checkLocal hok
  have hw := Pkg04State03.Source.ok.prog hu
  have hne : ¬ SameFunction f anc g anc' := by
    have h0 : anc'.filter isFunc = [] := by
      rw [List.filter_eq_nil_iff]; exact fun F hF => by rw [hanc F hF]; simp
    unfold SameFunction
    rw [h0]
    cases hx : anc.filter isFunc with
    | cons => simp
    | nil =>
      simp only [List.head?_nil]
      rw [(instanceFrags_shape hg).2.2]
      rcases mem_frags.mp ho.1 with (h3 | h3) | ⟨bl, ch, x, tf, h3, h4, rfl⟩
      · rw [(moduleFrags_shape h3).2.2]; decide
      · rw [(instanceFrags_shape h3).2.1] at hf; cases hf
      · rw [(nodeT_shape h4).2]; decide
  obtain ⟨r, d, hr, hrs, hres, _, _, _, _, hdi, _⟩ := hd.decl hw hv
  intro hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨_, f', hf', r', hr', hs', hwn⟩ := Pkg04State03.mem_localDiags.mp hm
    have : ∃ raw args, IsStateCall (componentSource tree opt c) raw args i := by
      obtain rfl := site_unique hw (mem_sites.mpr ⟨f', hf', hr'⟩) hr (by rw [hrs, hs'])
      unfold Source.warns at hwn
      rw [hres] at hwn
      dsimp only at hwn
      split at hwn
      · cases hwn
      · rename_i raw args hi
        exact ⟨raw, args, hdi ▸ stateInit_iff.mp hi⟩
    obtain ⟨raw, args, hi⟩ := this
    have h1 := Pkg04State03.referenced_locally_iff (u := componentSource tree opt c)
      (ds := (componentSource tree opt c).diags) (by simp [Pkg04State03.check, hu]) ho hn hb
      ⟨i, hv, hi⟩ hd
    exact hne (h1.mp (Pkg04State03.mem_diags_local.mpr ⟨f', hf', r', hr', hs', hwn⟩)).2.2.2.2.1
  · obtain ⟨_, f', hf', r', hr', hs', hwn⟩ := mem_warnDiags.mp hm
    have hi : IsDerivedCall (componentSource tree opt c).prog i := by
      obtain rfl := site_unique hw (mem_sites.mpr ⟨f', hf', hr'⟩) hr (by rw [hrs, hs'])
      unfold Prog.warns at hwn
      rw [hres] at hwn
      simp only [Bool.and_eq_true] at hwn
      exact isDerivedInit_iff.mp (hdi ▸ hwn.1.1.1.1.1)
    have h1 := Pkg05DerivedEffects01.referenced_locally_iff (p := (componentSource tree opt c).prog)
      (ds := (componentSource tree opt c).prog.diags) (by simp [Pkg05DerivedEffects01.check, hw]) ho
      hn hb ⟨i, hv, hi⟩ hd
    exact hne (h1.mp (mem_diags.mpr (.inr (.inr (.inr (.inr hm)))))).2.2.2.1

end

end SvelteStatic.Pkg10TemplateTags05
