/-
  Annex D.5 (SvelteStatic), package 11-bindings-03: what "MUST be accepted" says in
  bind.target.general and bind.target.component, for every code of `checkAllScoped` and not only for
  the six codes of ValidateBindTarget.

  * `binds_accepted`: the rules of elements give no error because of a `bind:` directive, whatever its
    name is: if a start tag without its `bind:` directives is accepted, it is accepted with them.
  * `whole_errors`: on a component whose template is one element, at the top level or in an if block,
    the compile errors of `check-codes` are those of the compile options and those of `Violates` for
    its `bind:` directives, and no others.
  * `general_whole` (bind.target.general) and `component_whole` (bind.target.component): so a binding
    that the table marks "any" on a bound element, and every binding on a component element,
    `svelte:component` or `svelte:self`, leaves the errors of the compile options only.
-/
import SvelteStatic.Pkg11Bindings03Accept
import SvelteStatic.Pkg11Bindings02Clean
import SvelteStatic.Pkg91AnnexBLegacy01Forms

namespace SvelteStatic.Pkg11Bindings03

open SvelteCore
open SvelteStatic.Pkg15Components02 (ComponentLike RegularLike form_beq InTemplate)
open SvelteStatic.Pkg91AnnexBLegacy01 (Site PlainName HostElement ContainsText Accepted withItems
  site_visit attrFrags_js filterMap_skip any_skip findSome_skip filter_skip kind_beq nodeCtx nodeEnv
  slotEnv hideLets tagLets bindDiags assignDiags mem_assignDiags templateRefs ScopeCode)
open SvelteStatic.Pkg16SpecialElements02 (PlainTag TargetOk errors_nil NotMixed tag_ref
  badDirectiveValue_iff BadDirectiveValue special_errors SpecialError)

/-! ## The rules of the element -/

theorem title_site (p : Site) (e : Element) : Ctx.isTitleElement p.ancestors e = false := by
  cases p <;> simp [Ctx.isTitleElement, Ctx.enclosing, Site.ancestors]

/-- An element to which `bind:` can be written (sec-bind-targets): a regular element,
    `svelte:element`, `svelte:window`, `svelte:document`, `svelte:body` or a component. A legacy slot
    element (sec-slot-element) is not a regular element (sec-classifyelement). -/
def Bindable (e : Element) : Prop :=
  (e.form = .regular ∧ e.name ≠ "slot") ∨ e.form = .special .element ∨ HostElement e ∨ IsComponent e

/-- The value of a binding is one expression tag, or there is none (bind.early.text-value). -/
theorem target_noText {syn : JsSyntax} {st : JsStatic} {d : Directive} (hk : d.kind = .bind)
    (h : TargetOk syn st d) : ∀ v, d.value = some v → ¬ ContainsText v := by
  intro v hv ht
  have := target_value hk h
  rw [← Bool.not_eq_true, badDirectiveValue_iff] at this
  exact this ⟨v, hv, .inl ⟨.inl hk, ht⟩⟩

/-- **The rules of elements do not look at the names of bindings** (bind.target.general,
    bind.target.component): writing a `bind:` directive with any non-empty name anywhere in the start
    tag of a regular element, `svelte:element` or a component without content, outside `svelte:head`,
    changes no error and no warning of the rules of elements, in every context. -/
theorem bind_adds_nothing (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (hf : (e.form = .regular ∧ e.name ≠ "slot") ∨ e.form = .special .element ∨ IsComponent e)
    (hch : e.children = []) (ht : ∀ i, Ctx.isTitleElement v.ancestors (withItems e i) = false)
    (l r : List AttrItem) (d : Directive) (hk : d.kind = .bind) (hn : d.name ≠ "")
    (hv : ∀ v, d.value = some v → ¬ ContainsText v) :
    x.elementDiags v ign (withItems e (l ++ .directive d :: r)) =
      x.elementDiags v ign (withItems e (l ++ r)) := by
  have hbad : Ctx.invalidDirectiveValue d = false := by
    rw [← Bool.not_eq_true, badDirectiveValue_iff]
    rintro ⟨w, hw, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact hv w hw h
    · exact h hk
  have hon : (d.kind == .on) = false := by rw [hk]; rfl
  have hlet : (d.kind == .let_) = false := by rw [hk]; rfl
  have hem : d.name.isEmpty = false := by
    cases h : d.name.isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp h) hn
  obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
  cases hch
  have ho : ∀ i, (withItems ⟨form, name, nsp, attrs, [], ending, sp⟩ i) =
      ⟨form, name, nsp, i, [], ending, sp⟩ := fun _ => rfl
  simp only [ho] at ht ⊢
  have hslot : ∀ i, Ctx.isSlotElement v.ancestors ⟨form, name, nsp, i, [], ending, sp⟩ = false := by
    intro i
    unfold Ctx.isSlotElement
    rcases hf with ⟨_, h⟩ | h | (h | h | h)
    · have h : (name == "slot") = false := beq_eq_false_iff_ne.mpr h
      simp only [h, Bool.and_false, Bool.false_and]
    all_goals (have h : form = _ := h; subst h; rfl)
  have hdir : Ctx.directiveDiags ⟨form, name, nsp, l ++ .directive d :: r, [], ending, sp⟩ =
      Ctx.directiveDiags ⟨form, name, nsp, l ++ r, [], ending, sp⟩ := by
    unfold Ctx.directiveDiags
    dsimp only
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons]
    simp only [hbad, hon, hem, Bool.false_and, Bool.false_eq_true, ite_false, List.append_nil,
      List.nil_append]
    rfl
  have hval : ∀ n, Ctx.attrValueOf (l ++ .directive d :: r) n = Ctx.attrValueOf (l ++ r) n :=
    fun _ => findSome_skip _ rfl
  have hnames : attrNames (l ++ .directive d :: r) = attrNames (l ++ r) := by
    simp [attrNames, List.filterMap_append]
  have hletany : ∀ g : AttrItem → Bool, g (.directive d) = (d.kind == .let_) →
      (l ++ .directive d :: r).any g = (l ++ r).any g := fun g hg =>
    any_skip g (hg.trans hlet)
  have hnofrag : (form != .special .fragment) = true := by
    rcases hf with ⟨h, _⟩ | h | (h | h | h) <;> (have h : form = _ := h; subst h; rfl)
  have hleg : x.legacyElementDiags v ign ⟨form, name, nsp, l ++ .directive d :: r, [], ending, sp⟩ =
      x.legacyElementDiags v ign ⟨form, name, nsp, l ++ r, [], ending, sp⟩ := by
    unfold Ctx.legacyElementDiags
    simp only [hslot, hval, hnames, hnofrag, Bool.not_false, ite_true]
    rw [hletany _ rfl]
  have hthis : Ctx.thisAttribute? ⟨form, name, nsp, l ++ .directive d :: r, [], ending, sp⟩ =
      Ctx.thisAttribute? ⟨form, name, nsp, l ++ r, [], ending, sp⟩ := by
    unfold Ctx.thisAttribute?
    dsimp only
    rw [filterMap_skip _ rfl]
  have k1 : (DirectiveKind.bind == .transition) = false := rfl
  have k2 : (DirectiveKind.bind == .in_) = false := rfl
  have k3 : (DirectiveKind.bind == .out) = false := rfl
  have k4 : (DirectiveKind.bind == .animate) = false := rfl
  have k5 : (DirectiveKind.bind == .style) = false := rfl
  have k6 : (DirectiveKind.bind == .on) = false := rfl
  obtain ⟨b1, hreg⟩ : ∃ b, ∀ i, Ctx.isRegularLike ⟨form, name, nsp, i, [], ending, sp⟩ = b :=
    ⟨Ctx.isRegularLike ⟨form, name, nsp, [], [], ending, sp⟩, fun _ => rfl⟩
  obtain ⟨b2, hcom⟩ : ∃ b, ∀ i, Ctx.isComponentLike ⟨form, name, nsp, i, [], ending, sp⟩ = b :=
    ⟨Ctx.isComponentLike ⟨form, name, nsp, [], [], ending, sp⟩, fun _ => rfl⟩
  rcases hf with ⟨h, _⟩ | h | (h | h | h) <;> (have h : form = _ := h; subst h)
  all_goals
    unfold Ctx.elementDiags
    dsimp only
    rw [hdir, hleg, hthis]
    simp only [ht, hreg, hcom, List.filterMap_nil, List.any_nil, Bool.false_eq_true, ite_false,
      Bool.false_and, ite_self, List.append_nil, List.nil_append]
    simp only [List.filterMap_append, List.filterMap_cons, List.filter_append, List.filter_cons,
      List.flatMap_append, List.flatMap_cons, hk, k1, k2, k3, k4, k5, k6, Bool.false_and,
      Bool.false_eq_true, ite_false, List.nil_append]

/-- The same for the errors of `svelte:window`, `svelte:document` and `svelte:body`, whose rules
    are listed by `SpecialError` (bind.target.general). -/
theorem host_bind_errors (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (hf : HostElement e) (l r : List AttrItem) (d : Directive) (hk : d.kind = .bind) (hn : d.name ≠ "")
    (hv : ∀ v, d.value = some v → ¬ ContainsText v) {D : Diagnostic} (hs : D.severity = .error)
    (h : D ∈ x.elementDiags v ign (withItems e (l ++ .directive d :: r))) :
    D ∈ x.elementDiags v ign (withItems e (l ++ r)) := by
  rw [special_errors x v ign (withItems e (l ++ .directive d :: r)) (.inl hf) hs] at h
  rw [special_errors x v ign (withItems e (l ++ r)) (.inl hf) hs]
  have hnb : ¬ e.form = .special .boundary := by
    intro h'; rcases hf with h | h | h <;> rw [h] at h' <;> cases h'
  have hmem : ∀ i, i ≠ .directive d → i ∈ l ++ .directive d :: r → i ∈ l ++ r := by
    intro i hi h
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with h | h
      · exact absurd h hi
      · exact List.mem_append_right _ h
  have hbad : ¬ BadDirectiveValue d := by
    rintro ⟨w, hw, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact hv w hw h
    · exact h hk
  cases h with
  | illegal hh h =>
    refine .illegal (e := withItems e (l ++ r)) hf ?_
    rcases h with ⟨ex, sp, h⟩ | ⟨a, ha, h⟩
    · exact .inl ⟨ex, sp, hmem _ (by intro h; cases h) h⟩
    · exact .inr ⟨a, hmem _ (by intro h; cases h) ha, h⟩
  | content hh h => exact .content (e := withItems e (l ++ r)) hf h
  | placement hh h => exact .placement (e := withItems e (l ++ r)) hf h
  | foreign h _ => exact absurd h hnb
  | value h _ => exact absurd h hnb
  | @directiveName d' hd h =>
    exact .directiveName (hmem _ (by rintro ⟨⟩; exact hn h) hd) h
  | @directiveValue d' hd h =>
    exact .directiveValue (hmem _ (by rintro ⟨⟩; exact hbad h) hd) h
  | @styleModifier d' hd hk' h =>
    exact .styleModifier (hmem _ (by rintro ⟨⟩; rw [hk] at hk'; cases hk') hd) hk' h
  | letPlacement hh h =>
    obtain ⟨d', hd, hk'⟩ := h
    exact .letPlacement (e := withItems e (l ++ r)) hf
      ⟨d', hmem _ (by rintro ⟨⟩; rw [hk] at hk'; cases hk') hd, hk'⟩

/-- The items of a start tag other than its `bind:` directives (sec-bind-directive-syntax). -/
def noBinds (items : List AttrItem) : List AttrItem :=
  items.filter (fun | .directive d => !(d.kind == .bind) | _ => true)

/-- **`bind:` directives cause no error in the rules of elements** (bind.target.general,
    bind.target.component): if the element without its `bind:` directives is accepted, so is the
    element, whatever the names of its bindings are. -/
theorem binds_accepted {syn : JsSyntax} {st : JsStatic} {p : Site} {e : Element} (hf : Bindable e)
    (hch : e.children = [])
    (hb : ∀ d, .directive d ∈ e.attributes → d.kind = .bind → d.name ≠ "" ∧ TargetOk syn st d)
    (hrest : Accepted p (withItems e (noBinds e.attributes))) : Accepted p e := by
  have key : ∀ r l : List AttrItem,
      (∀ d, .directive d ∈ r → d.kind = .bind → d.name ≠ "" ∧ TargetOk syn st d) →
      Accepted p (withItems e (l ++ noBinds r)) → Accepted p (withItems e (l ++ r)) := by
    intro r
    induction r with
    | nil => intro l _ h; exact h
    | cons i r ih =>
      intro l hr h
      have hr' : ∀ d, .directive d ∈ r → d.kind = .bind → d.name ≠ "" ∧ TargetOk syn st d :=
        fun d hd => hr d (List.mem_cons_of_mem _ hd)
      by_cases hi : ∃ d, i = .directive d ∧ d.kind = .bind
      · obtain ⟨d, rfl, hk⟩ := hi
        have hdrop : noBinds (.directive d :: r) = noBinds r := by
          have : (d.kind == .bind) = true := by rw [hk]; rfl
          simp [noBinds, this]
        rw [hdrop] at h
        have h := ih l hr' h
        obtain ⟨hn, ht⟩ := hr d (List.mem_cons_self) hk
        intro x v ign h1 h2 D hD
        have hno : ∀ hf, _ := fun hf => bind_adds_nothing x v ign e hf hch
          (fun i => by rw [h2]; exact title_site _ _) l r d hk hn (target_noText hk ht)
        rcases hf with hf | hf | hf | hf
        · rw [hno (.inl hf)] at hD; exact h x v ign h1 h2 D hD
        · rw [hno (.inr (.inl hf))] at hD; exact h x v ign h1 h2 D hD
        · intro hs
          exact h x v ign h1 h2 D
            (host_bind_errors x v ign e hf l r d hk hn (target_noText hk ht) hs hD) hs
        · rw [hno (.inr (.inr hf))] at hD; exact h x v ign h1 h2 D hD
      · have hkeep : noBinds (i :: r) = i :: noBinds r := by
          unfold noBinds; rw [List.filter_cons]
          cases i with
          | directive d =>
            have : (d.kind == .bind) = false := by
              cases h : d.kind == .bind with
              | false => rfl
              | true => exact absurd ⟨d, rfl, (kind_beq _ _).mp h⟩ hi
            simp [this]
          | _ => rfl
        rw [hkeep] at h
        have := ih (l ++ [i]) hr' (by simpa using h)
        simpa using this
  exact key e.attributes [] hb hrest

/-! ## The other groups of rules -/

/-- No diagnostic of the list is a compile error (sec-diagnostic-codes). -/
def NoError (l : List XDiagnostic) : Prop := ∀ D ∈ l, D.severity ≠ .error

namespace NoError

theorem nil : NoError [] := fun _ h => by cases h
theorem append {l l' : List XDiagnostic} (h : NoError l) (h' : NoError l') : NoError (l ++ l') :=
  fun D hD => (List.mem_append.mp hD).elim (h D) (h' D)
theorem flatMap {α : Type} {l : List α} {f : α → List XDiagnostic} (h : ∀ a ∈ l, NoError (f a)) :
    NoError (l.flatMap f) := fun D hD => by
  obtain ⟨a, ha, hD⟩ := List.mem_flatMap.mp hD; exact h a ha D hD
theorem one {k : XCode} {s : Span} (h : k.severity = .warning) : NoError [xdiag k s] := by
  intro D hD hs
  cases List.mem_singleton.mp hD
  have : k.severity = .error := hs
  rw [h] at this; cases this
theorem warn {ign : List String} {k : XCode} {s : Span} (h : k.severity = .warning) :
    NoError (XCtx.warn ign k s) := by
  unfold XCtx.warn; split
  · exact nil
  · exact one h
theorem map {α : Type} {l : List α} {k : XCode} {f : α → Span} (h : k.severity = .warning) :
    NoError (l.map fun a => xdiag k (f a)) := by
  intro D hD
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hD
  exact one h _ (List.mem_singleton.mpr rfl)

end NoError

theorem bidi_noError (y : XCtx) : NoError y.checkBidi := by
  unfold XCtx.checkBidi
  dsimp only
  refine .append (.append (.flatMap fun v _ => .flatMap fun q _ => ?_)
    (.flatMap fun f _ => .flatMap fun q _ => .warn rfl))
    (.flatMap fun v _ => .flatMap fun q _ => .flatMap fun f _ => .flatMap fun w _ => .warn rfl)
  obtain ⟨n, i⟩ := q
  dsimp only
  split
  · exact .flatMap fun _ _ => .warn rfl
  · refine .flatMap fun a _ => .flatMap fun ch _ => ?_
    split
    · exact .flatMap fun _ _ => .warn rfl
    · exact .nil
  · exact .nil

theorem words_noError (y : XCtx) (t : String) (s : Span) : NoError (y.wordDiags t s) := by
  unfold XCtx.wordDiags
  split
  · exact .nil
  · intro D hD
    obtain ⟨w, _, h⟩ := List.mem_filterMap.mp hD
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    have : c.severity = .warning := by
      unfold ignoreWordCode at hc
      repeat' split at hc
      all_goals first | (cases hc; done) | (cases hc; rfl)
    exact NoError.one this _ (List.mem_singleton.mpr rfl)

theorem ignore_noError (y : XCtx) : NoError y.checkIgnoreWords := by
  unfold XCtx.checkIgnoreWords
  dsimp only
  refine .append (.append (.append (.flatMap fun v _ => ?_)
    (.flatMap fun s _ => .flatMap fun d _ => words_noError y _ _))
    (.flatMap fun s _ => .flatMap fun d _ => words_noError y _ _))
    (.flatMap fun f _ => .flatMap fun q _ => words_noError y _ _)
  unfold XCtx.htmlIgnoreDiags
  refine .flatMap fun q _ => ?_
  obtain ⟨n, i⟩ := q
  dsimp only
  split
  · exact .nil
  · split
    · exact .flatMap fun _ _ => words_noError y _ _
    · exact .nil
  · exact .flatMap fun _ _ => words_noError y _ _

/-! ## The whole of `check-codes` -/

/-- What the theorems of this file assume of an element besides `PlainTag`: the expressions in its
    start tag have no TypeScript construct (sec-typescript-early-errors), the names of its attributes
    are valid (attr.name.invalid), and it has no `let:` directive. None of these conditions is on a
    binding name. -/
structure PlainCodes (jc : JsCodes) (e : Element) : Prop where
  ts : ∀ i ∈ e.attributes, ∀ f ∈ attrFrags [] [] i, jc.tsConstructs f.js = []
  names : ∀ a, .attribute a ∈ e.attributes → XCtx.invalidAttrName a.name = false
  lets : ∀ d, .directive d ∈ e.attributes → d.kind ≠ .let_

/-- The test of the if block around the element has no TypeScript construct either. -/
def SiteCodes (jc : JsCodes) : Site → Prop
  | .top => True
  | .inIf t _ _ => jc.tsConstructs t = []

section
variable (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (filtered : List String)
  {p : Site} {src : String} {ts : Bool} {e : Element}

/-- The context of the rules of `check-codes` (sec-annex-d-static-codes). -/
def codesCtx (c : Component) : XCtx := ⟨mkCtx syn st (CheckOptions.ofCompile co) c, jc, co⟩

variable {syn st jc}

/-- No name resolves in the scope of the start tag (sec-let-directive-scoping). -/
theorem tag_env (hl : ∀ d, .directive d ∈ e.attributes → d.kind ≠ .let_) {v : FragVisit}
    (ha : v.ancestors = p.ancestors) (hr : ∀ n, resolve v.env n = none) (n : String) :
    resolve (nodeEnv st v (.element e)) n = none := by
  have hlets : tagLets st e = [] := by
    unfold tagLets
    split
    · rfl
    · unfold letBindings
      refine List.flatMap_eq_nil_iff.mpr fun i hi => ?_
      cases i with
      | directive d =>
        have : (d.kind == .let_) = false := by
          cases h : d.kind == .let_ with
          | false => rfl
          | true => exact absurd ((kind_beq _ _).mp h) (hl d hi)
        simp [this]
      | _ => rfl
  have hs : slotEnv v.ancestors v.env = v.env := by
    rw [ha]; cases p <;> (unfold slotEnv; rfl)
  have hh : (v.ancestors.head?.any Pkg91AnnexBLegacy01.Slotless) = false := by
    rw [ha]; cases p <;> rfl
  have hhide : hideLets false v.env = v.env := by cases v.env <;> rfl
  unfold nodeEnv
  dsimp only
  rw [hs, hh, Bool.and_false, hhide, hlets]
  exact hr n

theorem scope_nil (o : CheckOptions) (he : PlainTag syn st e) (hp : p.Plain syn st src)
    (hl : ∀ d, .directive d ∈ e.attributes → d.kind ≠ .let_)
    (hb : ∀ d, .directive d ∈ e.attributes → d.kind = .bind → TargetOk syn st d) :
    scopeDiags syn st o (p.component src ts e) = [] := by
  unfold scopeDiags
  refine List.filter_eq_nil_iff.mpr fun D hD => ?_
  exfalso
  rcases List.mem_append.mp hD with h | h
  · obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
    cases site_visit he.children hv with
    | content h' => rw [h'] at hn; cases hn
    | block _ _ h' => rw [h'] at hn; cases List.mem_singleton.mp hn; cases h
    | element _ h' ha hr =>
      rw [h'] at hn; cases List.mem_singleton.mp hn
      unfold Ctx.checkBinds at h
      obtain ⟨b, hbm, h⟩ := List.mem_flatMap.mp h
      have hb' : .directive b.d ∈ e.attributes ∧ b.d.kind = .bind ∧
          b.env = nodeEnv st v (.element e) := by
        unfold Ctx.binds nodeCtx at hbm
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hbm
        obtain ⟨i, hi, hbm⟩ := List.mem_filterMap.mp hbm
        cases i with
        | directive d =>
          dsimp only at hbm
          split at hbm
          · rename_i hk; cases hbm; exact ⟨hi, (kind_beq _ _).mp hk, rfl⟩
          · cases hbm
        | _ => cases hbm
      obtain ⟨hd, hk, henv⟩ := hb'
      have hr' : ∀ n, resolve b.env n = none := fun n => by
        rw [henv]; exact tag_env (p := p) hl ha hr n
      obtain ⟨ex, hv', ht⟩ := hb _ hd hk
      revert h
      dsimp only
      unfold Ctx.bindTarget
      rw [hv']
      dsimp only
      have hsyn : (nodeCtx (mkCtx syn st o (p.component src ts e)) v (.element e)).syn = syn := rfl
      rw [hsyn]
      rcases ht with ⟨hn, n, hs⟩ | ⟨a', b', c', hs, hroot⟩ | ⟨hn, f, g, hs⟩
      · rw [hs]
        simp only [hr', hn]
        intro h; cases h
      · rw [hs]
        dsimp only
        rw [Pkg11Bindings01.memberRoot_syn
          (nodeCtx (mkCtx syn st o (p.component src ts e)) v (.element e))
          ⟨syn, st, {}, default, .runes, [], [], [], []⟩ rfl _ _ (Nat.le_refl _)]
        cases hm : Ctx.memberRoot ⟨syn, st, {}, default, .runes, [], [], [], []⟩ (eraseTs syn ex) with
        | none => exact absurd hm hroot
        | some q => simp [hr']
      · rw [hs]
        simp [hn]
  · obtain ⟨r, hr, _, b, code, hb', _⟩ := mem_assignDiags.mp h
    rcases hr with ⟨hr, _⟩ | hr
    · rw [(tag_ref he hp hr).2] at hb'; cases hb'
    · obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨n, hn, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨f, hf, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
      have hnone : ∀ n, resolve f.env n = none := by
        cases site_visit he.children hv with
        | content h' => rw [h'] at hn; cases hn
        | block _ _ h' hr2 _ ha =>
          rw [h'] at hn; cases List.mem_singleton.mp hn
          cases List.mem_singleton.mp hf
          have : slotEnv v.ancestors v.env = v.env := by rw [ha]; rfl
          show ∀ n, resolve (slotEnv v.ancestors v.env) n = none
          rw [this]; exact hr2
        | element _ h' ha hr2 =>
          rw [h'] at hn; cases List.mem_singleton.mp hn
          obtain ⟨i, hi, hf⟩ := List.mem_flatMap.mp hf
          rw [(attrFrags_js hf).2.1]
          exact tag_env (p := p) hl ha hr2
      have : resolve f.env q.name = some b := hb'
      rw [hnone] at this; cases this

/-- The groups of rules other than those of the compile options and of `bind:` directives report no
    error for the component. -/
theorem others_noError (he : PlainTag syn st e) (hp : p.Plain syn st src) (hf : Bindable e)
    (hc : PlainCodes jc e) (hs : SiteCodes jc p)
    (hcr : (codesCtx syn st jc co (p.component src ts e)).isCustomRenderer = false) {D : XDiagnostic}
    (hsev : D.severity = .error) (h : D ∈ (codesCtx syn st jc co (p.component src ts e)).rules) :
    D ∈ (codesCtx syn st jc co (p.component src ts e)).checkCompileOptions ∨
      D ∈ (codesCtx syn st jc co (p.component src ts e)).checkBindings := by
  generalize hy : codesCtx syn st jc co (p.component src ts e) = y at *
  have hvis : ∀ {v}, v ∈ y.x.visits → Pkg91AnnexBLegacy01.SiteVisit st p e v := by
    intro v hv; subst hy; exact site_visit he.children hv
  have hscripts : y.x.c.scripts = [] := by subst hy; rfl
  have hstyles : y.x.c.styles = [] := by subst hy; rfl
  have hopts : y.x.c.options = [] := by subst hy; rfl
  have hinst : y.x.instItems = [] := by subst hy; rfl
  have hst : y.x.st = st := by subst hy; rfl
  have no : ∀ {l : List XDiagnostic}, NoError l → D ∈ l → False := fun h h' => h D h' hsev
  unfold XCtx.rules at h
  simp only [List.mem_append] at h
  rcases h with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact .inl h
  · simp [XCtx.checkOptionsAttributes, XCtx.optionsAttr, hopts] at h
  · unfold XCtx.checkCustomElementProps at h
    rw [hinst] at h
    split at h <;> cases h
  · simp [XCtx.checkStructure, hscripts, hstyles] at h
  · exfalso
    unfold XCtx.checkPlacement at h
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    cases hvis hv with
    | content h' => rw [h'] at h; cases h
    | block _ _ h' => rw [h'] at h; simp [List.zipIdx] at h
    | element _ h' ha =>
      rw [h', ha] at h
      have : XCtx.enclosingRegulars p.ancestors false = [] := by cases p <;> rfl
      simp only [List.zipIdx, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        XCtx.elementPlacement, this, ite_self] at h
      cases h
  · exact (no (NoError.map rfl) h).elim
  · exfalso
    unfold XCtx.checkElements at h
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    cases hvis hv with
    | content h' => rw [h'] at h; cases h
    | block _ _ h' => rw [h'] at h; simp [List.zipIdx] at h
    | element _ h' ha =>
      rw [h'] at h
      simp only [List.zipIdx, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
      unfold XCtx.elementDiags at h
      dsimp only at h
      have hunk : (e.form == .special .unknown) = false := by
        rcases hf with ⟨h, _⟩ | h | (h | h | h) | (h | h | h) <;> rw [h] <;> rfl
      have hinv : (XCtx.plainAttrs e).filterMap (fun a =>
          if XCtx.invalidAttrName a.name = true then some (xdiag .attribute_invalid_name a.span)
          else none) = [] := by
        refine List.filterMap_eq_nil_iff.mpr fun a ha => ?_
        rw [hc.names a (Pkg15Components02.mem_attrs.mp ha)]; rfl
      rw [hunk, hinv] at h
      refine no ?_ h
      refine .append (.append (.append (.append (.append (.append ?_ ?_) ?_) ?_) ?_) ?_) .nil
      · split <;> exact .nil
      · split
        · refine .flatMap fun a _ => ?_
          split
          · exact .warn rfl
          · exact .nil
        · exact .nil
      · split
        · refine .flatMap fun a _ => ?_
          split
          · exact .warn rfl
          · exact .nil
        · exact .nil
      · split
        · refine .flatMap fun a _ => ?_
          split
          · split
            · exact .warn rfl
            · exact .nil
          · exact .nil
        · exact .nil
      · split
        · split
          · exact .nil
          · exact .warn rfl
        · exact .nil
      · split
        · split
          · split
            · exact .warn rfl
            · exact .nil
          · exact .nil
        · exact .nil
  · exact .inr h
  · exfalso
    unfold XCtx.checkTags at h
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    have hcyc : ∀ l : List Node, (∀ t, Node.constTag t ∉ l) →
        (l.findSome? (fun | .constTag t => some t.span | _ => none)) = none := by
      intro l hl
      refine List.findSome?_eq_none_iff.mpr fun n hn => ?_
      cases n <;> first | rfl | exact absurd hn (hl _)
    cases hvis hv with
    | content h' => rw [h'] at h; simp at h
    | block _ _ h' => rw [h'] at h; simp at h
    | element _ h' ha => rw [h'] at h; simp at h
  · rw [XCtx.checkCustomRenderer, hcr] at h; cases h
  · exfalso
    unfold XCtx.checkRuneUsage at h
    split at h
    · cases h
    · obtain ⟨r, hr, h⟩ := List.mem_filterMap.mp h
      have hr : r ∈ refOccs syn st (p.component src ts e) := by subst hy; exact hr
      have hn := (tag_ref he hp hr).1.1
      have : ["$state", "$derived", "$props"].contains r.name = false := by
        rw [← Bool.not_eq_true, List.contains_iff_mem]
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm | hm <;> rw [hm] at hn <;> revert hn <;> decide +kernel
      rw [this] at h
      cases h
  · exfalso
    unfold XCtx.checkTypeScript at h
    obtain ⟨f, hfm, h⟩ := List.mem_flatMap.mp h
    have hfm : f ∈ fragOccs st (p.component src ts e) := by subst hy; exact hfm
    have hjc : y.jc = jc := by subst hy; rfl
    have hts : jc.tsConstructs f.js = [] := by
      have h0 : fragOccs st (p.component src ts e) = (fragVisits st (p.component src ts e)).flatMap
          (fun v => v.nodes.flatMap (nodeFrags st v.env v.ancestors)) := rfl
      rw [h0] at hfm
      obtain ⟨v, hv, hfn⟩ := List.mem_flatMap.mp hfm
      cases site_visit he.children hv with
      | content h' => rw [h'] at hfn; cases hfn
      | block hs' _ h' =>
        subst hs'
        rw [h'] at hfn; cases List.mem_singleton.mp hfn; exact hs
      | element _ h' =>
        rw [h', List.flatMap_cons, List.flatMap_nil, List.append_nil] at hfn
        obtain ⟨i, hi, hfn⟩ := List.mem_flatMap.mp hfn
        obtain ⟨⟨g, hg, hj⟩, _⟩ := attrFrags_js hfn
        rw [← hj]; exact hc.ts i hi g hg
    rw [hjc, hts] at h
    cases h
  · exact (no (bidi_noError y) h).elim
  · exact (no (ignore_noError y) h).elim
  · rw [hstyles] at h; cases h

/-- **All compile errors of `check-codes`, of any code** (sec-bind-targets-early-errors), on a component
    whose template is one bindable element, at the top level or in an if block, that is accepted
    without its `bind:` directives (`Accepted`), with any number of `bind:` directives with any
    non-empty, distinct names: they are the errors of the compile options, which do not depend on the
    template, and those of the rules `Violates` for the directives. So a rule with another code that
    rejects a binding because of its name, its element or an attribute does not exist. The binding
    expressions are accepted ones (`TargetOk`, sec-bind-directive-early-errors), and the
    component is not a custom renderer component, where every `bind:` directive of an element is
    rejected (renderer.restrict.bind-element). -/
theorem whole_errors (he : PlainTag syn st e) (hp : p.Plain syn st src) (hm : NotMixed e)
    (hf : Bindable e) (hc : PlainCodes jc e) (hs : SiteCodes jc p)
    (hb : ∀ d, .directive d ∈ e.attributes → d.kind = .bind → d.name ≠ "" ∧ TargetOk syn st d)
    (hrest : Accepted p (withItems e (noBinds e.attributes)))
    (hcr : (codesCtx syn st jc co (p.component src ts e)).isCustomRenderer = false) {D : XDiagnostic}
    (hsev : D.severity = .error) :
    D ∈ checkAllScoped syn st jc co filtered (p.component src ts e) ↔
      D ∈ (codesCtx syn st jc co (p.component src ts e)).checkCompileOptions ∨
      ∃ d en k, .directive d ∈ e.attributes ∧ d.kind = .bind ∧ ElementName e en ∧
        Violates d.name en e.attributes k ∧ D = xdiag k d.span := by
  have hacc := binds_accepted hf he.children hb hrest
  have hopt : e.form ≠ .options := by
    intro h; rcases hf with ⟨h', _⟩ | h' | (h' | h' | h') | (h' | h' | h') <;> rw [h] at h' <;> cases h'
  have hbase : errors (check syn st (CheckOptions.ofCompile co) (p.component src ts e)) = [] :=
    errors_nil syn st _ he hp hm hopt hacc (fun d hd hk => (hb d hd hk).2)
  have hbase' : ∀ d ∈ check syn st (CheckOptions.ofCompile co) (p.component src ts e),
      d.severity ≠ .error := by
    intro d hd hs
    have : d ∈ errors (check syn st (CheckOptions.ofCompile co) (p.component src ts e)) :=
      List.mem_filter.mpr ⟨hd, by simp [hs]⟩
    rw [hbase] at this; cases this
  have hscope := scope_nil (ts := ts) (CheckOptions.ofCompile co) he hp hc.lets
    (fun d hd hk => (hb d hd hk).2)
  have hin : InTemplate (p.component src ts e) e := by
    cases p with
    | top => exact ⟨_, .here (List.mem_singleton.mpr rfl)⟩
    | inIf t b s => exact ⟨_, .inIf (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
        (.here (List.mem_singleton.mpr rfl))⟩
  have hw : (D.severity == .warning) = false := by rw [hsev]; rfl
  -- `checkAllScoped` keeps the errors of the rules
  have hrules : D ∈ checkAllScoped syn st jc co filtered (p.component src ts e) ↔
      D ∈ (codesCtx syn st jc co (p.component src ts e)).rules ∧ xScopeCode D.code = false := by
    unfold checkAllScoped
    rw [hscope, List.map_nil, List.append_nil, List.mem_filter]
    have hcr' : (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile co) (p.component src ts e)) jc
        co).isCustomRenderer = false := hcr
    unfold checkAll
    dsimp only
    rw [hcr']
    simp only [Bool.false_eq_true, ite_false, List.mem_filter, List.mem_append, hw, Bool.false_and,
      Bool.not_false, and_true, Bool.not_eq_true']
    refine and_congr_left fun _ => ⟨fun h => h.elim (fun h => ?_) id, .inr⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    exact absurd hsev (hbase' d hd)
  constructor
  · intro h
    have hr := (hrules.mp h).1
    rcases others_noError co he hp hf hc hs hcr hsev hr with h1 | h1
    · exact .inl h1
    · -- an error of the rules of bindings is one of the six codes
      obtain ⟨k, s, hk, rfl⟩ : ∃ k s, k ∈ targetCodes ∧ D = xdiag k s := by
        unfold XCtx.checkBindings at h1
        dsimp only at h1
        obtain ⟨v, hv, h1⟩ := List.mem_flatMap.mp h1
        obtain ⟨⟨n, i⟩, hn, h1⟩ := List.mem_flatMap.mp h1
        dsimp only at h1
        split at h1
        · rename_i e'
          obtain ⟨i, hi, h1⟩ := List.mem_flatMap.mp h1
          split at h1
          · rename_i d
            split at h1
            · cases h1
            · rcases List.mem_append.mp h1 with h1 | h1
              · split at h1
                · rename_i en _
                  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h1
                  refine ⟨k, _, ?_, rfl⟩
                  have hv := (validate_iff d e' en k).mp (by simpa using hk)
                  cases hv <;> decide
                · cases h1
              · exfalso
                refine (?_ : NoError _) D h1 hsev
                repeat' split
                all_goals first | exact .nil | exact .warn rfl
          · cases h1
        · cases h1
      obtain ⟨e', d, en, he', hd, hk', rfl, hen, hv⟩ :=
        (reported_iff syn st jc co filtered _ hk s).mp h
      have : e' = e := by
        obtain ⟨v, hv, he'⟩ := (Pkg15Components02.mem_fragVisits_iff st _ e').mpr he'
        cases site_visit he.children hv with
        | content h' => rw [h'] at he'; cases he'
        | block _ _ h' => rw [h'] at he'; cases List.mem_singleton.mp he'
        | element _ h' => rw [h'] at he'; cases List.mem_singleton.mp he'; rfl
      subst this
      exact .inr ⟨d, en, k, hd, hk', hen, hv, rfl⟩
  · rintro (h | ⟨d, en, k, hd, hk, hen, hv, rfl⟩)
    · refine hrules.mpr ⟨?_, ?_⟩
      · unfold XCtx.rules
        simp only [List.mem_append, h, true_or]
      · -- the codes of the compile options are not codes of `check` that depend on a scope
        cases hx : xScopeCode D.code with
        | false => rfl
        | true =>
          exfalso
          obtain ⟨code, sp⟩ := D
          cases code with
          | ext => cases hx
          | base c =>
            have h1 : ScopeCode c = true := hx
            have h2 : Pkg11Bindings02.ordinary c = false := Pkg11Bindings02.cx14 _ _ h c rfl
            clear h hsev hrules hx hw
            cases c <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
    · have hk' : k ∈ targetCodes := by cases hv <;> decide
      exact (reported_iff syn st jc co filtered _ hk' d.span).mpr ⟨e, d, en, hin, hd, hk, rfl, hen, hv⟩

/-- **bind.target.general, acceptance by the whole of `check-codes`**: on a component whose template is
    one bound element (`ElementName`), with any number of `bind:` directives that the table marks
    "any" and does not exclude on the element, and that the rules for the `type`, `multiple` and
    `contenteditable` attributes and for `offsetWidth` do not reject, the only compile errors, of any
    code, are those of the compile options. The hypotheses are those of `whole_errors`. -/
theorem general_whole (he : PlainTag syn st e) (hp : p.Plain syn st src) (hm : NotMixed e)
    (hf : Bindable e) (hc : PlainCodes jc e) (hs : SiteCodes jc p)
    (hb : ∀ d, .directive d ∈ e.attributes → d.kind = .bind → d.name ≠ "" ∧ TargetOk syn st d)
    (hrest : Accepted p (withItems e (noBinds e.attributes)))
    (hcr : (codesCtx syn st jc co (p.component src ts e)).isCustomRenderer = false)
    {en : String} (hen : ElementName e en)
    (hg : ∀ d, .directive d ∈ e.attributes → d.kind = .bind →
      ((NotOnWindow d.name ∧ ¬ WindowOrDocument en) ∨ OnAny d.name) ∧
      ¬ BadType d.name en e.attributes ∧ ¬ BadMultiple d.name en e.attributes ∧
      (d.name = "offsetWidth" → en ∉ svgElementNames) ∧
      (Content d.name → ∃ a, First e.attributes "contenteditable" a ∧ ¬ Dynamic a.value))
    {D : XDiagnostic} (hsev : D.severity = .error) :
    D ∈ checkAllScoped syn st jc co filtered (p.component src ts e) ↔
      D ∈ (codesCtx syn st jc co (p.component src ts e)).checkCompileOptions := by
  rw [whole_errors co filtered he hp hm hf hc hs hb hrest hcr hsev]
  refine ⟨fun h => h.elim id ?_, .inl⟩
  rintro ⟨d, en', k, hd, hk, hen', hv, _⟩
  cases elementName_unique hen' hen
  obtain ⟨hn, h5, h6, h7, h8⟩ := hg d hd hk
  exfalso
  have h1 : d.name ≠ "checked" ∧ d.name ≠ "files" := by
    constructor <;> intro h <;> rw [h] at hn <;> rcases hn with ⟨hn, _⟩ | hn <;> revert hn <;> decide
  rcases (violates_allowed (.inr hn) k).mp hv with ⟨_, h⟩ | ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h⟩ |
    ⟨_, h, h'⟩ | ⟨h, _, _, ⟨_, h'⟩ | ⟨_, a', h', hd'⟩⟩
  · exact h5 h
  · exact h1.1 h
  · exact h1.2 h
  · exact h6 h
  · exact h7 h h'
  · obtain ⟨a, ⟨l, r, hi, hna, _⟩, _⟩ := h8 h
    exact h' a (hi ▸ by simp) hna
  · obtain ⟨a, ha, hnd⟩ := h8 h
    rcases attr_cases e "contenteditable" with ⟨_, _, hu⟩ | ⟨b, _, _, hu, _⟩
    · exact hu a ha
    · exact hnd ((hu a' h').trans (hu a ha).symm ▸ hd')

/-- **bind.target.component, acceptance by the whole of `check-codes`**: on a component whose template
    is a component element, `svelte:component` or `svelte:self`, with any number of `bind:` directives
    with any non-empty, distinct names, in or not in the table, the only compile errors, of any code,
    are those of the compile options. The hypotheses are those of `whole_errors`; none is on the names
    of the bindings. -/
theorem component_whole (he : PlainTag syn st e) (hp : p.Plain syn st src) (hf : IsComponent e)
    (hc : PlainCodes jc e) (hs : SiteCodes jc p)
    (hb : ∀ d, .directive d ∈ e.attributes → d.kind = .bind → d.name ≠ "" ∧ TargetOk syn st d)
    (hrest : Accepted p (withItems e (noBinds e.attributes)))
    (hcr : (codesCtx syn st jc co (p.component src ts e)).isCustomRenderer = false)
    {D : XDiagnostic} (hsev : D.severity = .error) :
    D ∈ checkAllScoped syn st jc co filtered (p.component src ts e) ↔
      D ∈ (codesCtx syn st jc co (p.component src ts e)).checkCompileOptions := by
  have hm : NotMixed e := by
    rintro (h | h) <;> rcases hf with h' | h' | h' <;> rw [h] at h' <;> cases h'
  rw [whole_errors co filtered he hp hm (.inr (.inr (.inr hf))) hc hs hb hrest hcr hsev]
  exact ⟨fun h => h.elim id fun ⟨_, en, _, _, _, hen, _⟩ => (component_no_name hf en hen).elim, .inl⟩

/-! ## Start tags with `bind:` directives only -/

/-- The hypothesis of the theorems above holds for a regular element, a component element and, at the
    top level, `svelte:window`, `svelte:document` and `svelte:body` whose start tag has only `bind:`
    directives, and for `svelte:self` in an if block. -/
theorem rest_accepted (hch : e.children = [])
    (hf : (e.form = .regular ∧ e.name ≠ "slot") ∨ e.form = .component ∨ (HostElement e ∧ p = .top) ∨
      (e.form = .special .self ∧ p ≠ .top)) : Accepted p (withItems e []) := by
  rcases hf with ⟨h, hn⟩ | h | ⟨h, rfl⟩ | ⟨h, hp⟩
  case inr.inr.inl =>
    exact fun x v ign h1 _ => Pkg16SpecialElements02.host_items_ok x v h1 ign _ h hch
      (fun _ h => by cases h)
  all_goals
    intro x v ign h1 h2 D hD hs
    have ht := title_site p (withItems e [])
    rw [← h2] at ht
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    cases hch
    have h : form = _ := h
    subst h
    unfold Ctx.elementDiags at hD
    dsimp only [withItems] at hD ht
    revert hD
  · have hn : ¬ name = "slot" := hn
    simp [ht, Ctx.isComponentLike, Ctx.isRegularLike, Ctx.directiveDiags, Ctx.legacyElementDiags,
      Ctx.attrValueOf, Ctx.isComponentForm, Ctx.isSlotElement, Pkg91AnnexBLegacy01.form_eq, bne, hn]
  · simp [ht, Ctx.isComponentLike, Ctx.isRegularLike, Ctx.directiveDiags, Ctx.legacyElementDiags,
      Ctx.legacyElementDiags.dups,
      Ctx.attrValueOf, Ctx.isComponentForm, Ctx.isSlotElement, Pkg91AnnexBLegacy01.form_eq, bne]
  · have ha : v.ancestors = [.block .if_] := by
      rw [h2]; cases p with
      | top => exact absurd rfl hp
      | inIf => rfl
    rw [ha] at ht ⊢
    simp [ht, Ctx.isComponentLike, Ctx.isRegularLike, Ctx.directiveDiags, Ctx.legacyElementDiags,
      Ctx.legacyElementDiags.dups,
      Ctx.attrValueOf, Ctx.isComponentForm, Ctx.isSlotElement, Pkg91AnnexBLegacy01.form_eq, bne]
    refine ⟨fun _ h => Pkg16SpecialElements02.not_warn hs rfl h, fun hn => ?_⟩
    have := hn (.block .if_) (by rw [ha]; exact List.mem_singleton.mpr rfl)
    cases this

/-- The hypothesis holds too for `svelte:component` with a `this` attribute whose value is one
    expression. -/
theorem svelteComponent_rest (hch : e.children = []) (hf : e.form = .special .component)
    (a : Attribute) (ha : a.name = "this") {ex : Js} {b : Bool} {s : Span}
    (hv : a.value = .expression ex b s) : Accepted p (withItems e [.attribute a]) := by
  intro x v ign h1 h2 D hD hs
  have ht := title_site p (withItems e [.attribute a])
  rw [← h2] at ht
  obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
  cases hch
  have h : form = _ := hf
  subst h
  unfold Ctx.elementDiags at hD
  dsimp only [withItems] at hD ht
  revert hD
  simp [ht, Ctx.isComponentLike, Ctx.isRegularLike, Ctx.directiveDiags, Ctx.legacyElementDiags,
    Ctx.legacyElementDiags.dups, Ctx.thisAttribute?, Ctx.isEventAttribute, ha, hv,
    AttrValue.singleExpression?,
    Ctx.attrValueOf, Ctx.isComponentForm, Ctx.isSlotElement, Pkg91AnnexBLegacy01.form_eq, bne]
  intro _ h
  exact Pkg16SpecialElements02.not_warn hs rfl h

end

end SvelteStatic.Pkg11Bindings03
