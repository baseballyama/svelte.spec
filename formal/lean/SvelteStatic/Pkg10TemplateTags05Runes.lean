/-
  Annex D.5 (SvelteStatic), package 10-template-tags-05: rune calls in the initializers of const tags
  and declaration tags (const.runes-in-initializer, decl.runes), on the ECMAScript syntax trees of
  the component.

  `checkRunes` gives the early errors of the rune references of the declaration tags, of the
  initializers of the const tags and of the variable declarations of the instance script, with one
  function `compPlacement` for the placement of all runes.

  * const.runes-in-initializer: `const_rejected` for the runes that the requirement lists with their
    codes, and `const_same` for "any other rune is allowed or rejected exactly as in the initializer
    of a variable declaration of the instance script"
  * decl.runes: `decl_rejected`, `decl_accepted`, `decl_nested` (a call of `$state`, `$state.raw`,
    `$derived` or `$derived.by` at any place of the tag) and `decl_same`

  `const_same` and `decl_same` compare two programs that may be different components: one has the
  expression as the initializer of a tag, the other as an initializer in the instance script.
-/
import SvelteStatic.Pkg10TemplateTags05Sites

namespace SvelteStatic.Pkg10TemplateTags05

open SvelteCore SvelteStatic.Es SvelteStatic.Unified
open SvelteStatic.Pkg04State01 (Keypath IsRuneName RunePath codesG callG oneG callG_some callG_none)
open SvelteStatic.Pkg05DerivedEffects01 (Prog Frag Occ NodeIn componentProg
  site_unique runeAt_site mem_sites Mark reach PPos wf here_eq node_frags script_frag
  eq_of_nodup_map instanceTop stmtChain ctxOf)

/-! ## The rules -/

/-- The placement rules of a rune call with parent `p` in a component (sec-isvalidstateruneplacement,
    effect.placement, props.early.placement, props.id.early.placement, bindable.early.location,
    host.early.placement, inspect.trace.early.placement): those of `modPlacement`, but `$props()`
    and `$props.id()` are accepted as an initializer at the top level of the instance script, and
    `$host()` in a custom element (`custom`). -/
def compPlacement (custom : Bool) (r : Rune) (p : SParent) : Option Code :=
  match r with
  | .props => match p with
    | .declInit _ _ true => none
    | _ => some .props_invalid_placement
  | .propsId => match p with
    | .declInit _ .identifier true => none
    | _ => some .props_id_invalid_placement
  | .host => if custom then none else some .host_invalid_placement
  | r => modPlacement r p

/-- The placement codes of a rune call with the steps `rest` after it (sec-runes-early-errors). -/
def compPlace (custom : Bool) (par : SParent) (r : Rune) (rest : List RefStep) : List Code :=
  (compPlacement custom r (if rest.isEmpty then par else .other)).toList

/-- The codes of the early errors of a rune reference (sec-runes-early-errors), by the rules of
    `codesG`, which `check` uses for components and `check-module-runes` for Svelte modules. -/
def siteCodes (custom : Bool) (r : SiteRef) : List Code :=
  codesG (compPlace custom r.parent) (fun _ _ => []) r.name r.steps

/-- The references of a declaration tag, of the initializer of a const tag, or of a variable
    declaration at the top level of the instance script (const.runes-in-initializer, decl.runes). -/
def ruleSites (f : Frag) : List SiteRef :=
  match f.role, f.place, f.root with
  | .declTag, _, _ | .constInit, _, _ => f.sites
  | .stmt, .instanceScript, .varDecl k ds _ => swDecls k true f.ctx ds
  | _, _, _ => []

/-- The early errors of the rune references of `ruleSites`. -/
def ruleDiags (custom : Bool) (p : Prog) : List UDiag :=
  p.frags.flatMap (fun f => (ruleSites f).flatMap (fun r =>
    if p.isRune r then (siteCodes custom r).map (fun c => ⟨.base c, r.sp⟩) else []))

/-- **The check of the runes of the tags** (const.runes-in-initializer, decl.runes), of a program
    whose trees have the shape of parsed trees. -/
def checkRunes (custom : Bool) (p : Prog) : Except String (List UDiag) :=
  if p.ok then .ok (ruleDiags custom p) else .error "the trees do not have the shape of parsed trees"

theorem ok_of_checkRunes {custom : Bool} {p : Prog} {ds : List UDiag}
    (h : checkRunes custom p = .ok ds) : p.ok = true ∧ ds = ruleDiags custom p := by
  unfold checkRunes at h
  split at h
  · exact ⟨by assumption, by cases h; rfl⟩
  · cases h

/-! ## The diagnostics at one reference -/

theorem ruleSites_core (f : Frag) :
    ruleSites f = [] ∨ (ruleSites f).map core = f.sites.map core := by
  unfold ruleSites
  split
  · exact .inr rfl
  · exact .inr rfl
  · rename_i k ds s hr _ hx
    refine .inr ?_
    unfold Frag.sites
    rw [hr, hx]
    simp only [SvelteStatic.Pkg05DerivedEffects01.Role.smode, sw]
    exact swDecls_core k f.ctx true false ds
  · exact .inl rfl

theorem ruleSites_site {f : Frag} {r : SiteRef} (h : r ∈ ruleSites f) :
    ∃ r0 ∈ f.sites, core r0 = core r := by
  rcases ruleSites_core f with h1 | h1
  · rw [h1] at h; cases h
  · have : core r ∈ f.sites.map core := h1 ▸ List.mem_map.mpr ⟨r, h, rfl⟩
    exact List.mem_map.mp this

theorem nodup_frag {p : Prog} (hw : p.ok = true) {f : Frag} (hf : f ∈ p.frags) :
    (f.sites.map (·.sp)).Nodup := by
  simp only [Prog.ok, Bool.and_eq_true, decide_eq_true_eq] at hw
  have h := hw.1.1.1.2
  unfold Prog.sites at h
  rw [List.map_flatMap] at h
  exact (List.pairwise_flatMap.mp h).1 f hf

theorem ruleSites_nodup {p : Prog} (hw : p.ok = true) {f : Frag} (hf : f ∈ p.frags) :
    ((ruleSites f).map (·.sp)).Nodup := by
  rcases ruleSites_core f with h1 | h1
  · rw [h1]; exact List.nodup_nil
  · have h2 := congrArg (List.map (fun x : String × Span × Es.Ctx × List RefStep => x.2.1)) h1
    simp only [List.map_map] at h2
    have h3 : (ruleSites f).map (·.sp) = f.sites.map (·.sp) := h2
    rw [h3]; exact nodup_frag hw hf

theorem isRune_core {p : Prog} {r r0 : SiteRef} (h : core r0 = core r) :
    p.isRune r0 = p.isRune r := by
  simp only [core, Prod.mk.injEq] at h
  simp only [Prog.isRune, Prog.resolve, Prog.outsideInstance,
    SvelteStatic.Pkg05DerivedEffects01.isCalleeSite, h.1, h.2.2.1, h.2.2.2]

/-- The diagnostics of `checkRunes` at a rune reference are those of its site. -/
theorem mem_ruleDiags {custom : Bool} {p : Prog} (hw : p.ok = true) {f : Frag} (hf : f ∈ p.frags)
    {r : SiteRef} (hr : r ∈ ruleSites f) (hi : p.runeAt r.sp = true) (c : UCode) :
    ⟨c, r.sp⟩ ∈ ruleDiags custom p ↔ ∃ k, c = .base k ∧ k ∈ siteCodes custom r := by
  have rune : ∀ {g : Frag} {q : SiteRef}, g ∈ p.frags → q ∈ ruleSites g → q.sp = r.sp →
      ∃ q0 ∈ g.sites, core q0 = core q ∧ q0 ∈ p.sites := by
    intro g q hg hq _
    obtain ⟨q0, h1, h2⟩ := ruleSites_site hq
    exact ⟨q0, h1, h2, mem_sites.mpr ⟨g, hg, h1⟩⟩
  obtain ⟨r0, h0, hc0, hm0⟩ := rune hf hr rfl
  have hs0 : r0.sp = r.sp := by simp only [core, Prod.mk.injEq] at hc0; exact hc0.2.1
  simp only [ruleDiags, List.mem_flatMap]
  constructor
  · rintro ⟨g, hg, q, hq, h⟩
    split at h
    · obtain ⟨k, hk, he⟩ := List.mem_map.mp h
      simp only [UDiag.mk.injEq] at he
      obtain ⟨rfl, hs⟩ := he
      obtain ⟨q0, h1, hc1, hm1⟩ := rune hg hq hs
      have hs1 : q0.sp = q.sp := by simp only [core, Prod.mk.injEq] at hc1; exact hc1.2.1
      have he0 : q0 = r0 := site_unique hw hm1 hm0 (by rw [hs1, hs0, hs])
      subst he0
      have hfg : g = f := SvelteStatic.Pkg05DerivedEffects01.frag_unique hw hg hf h1 h0
      subst hfg
      have : q = r := eq_of_nodup_map (ruleSites_nodup hw hg) hq hr hs
      subst this
      exact ⟨k, rfl, hk⟩
    · cases h
  · rintro ⟨k, rfl, hk⟩
    refine ⟨f, hf, r, hr, ?_⟩
    rw [ite_eq_left (by rw [← isRune_core hc0]; exact runeAt_site hw hm0 (hs0 ▸ hi))]
    exact List.mem_map.mpr ⟨k, hk, rfl⟩

/-! ## The codes of a rune call -/

theorem codesG_keypath {place : Rune → List RefStep → List Code} {n name : String}
    {st rest : List RefStep} {spr : List Bool} {o a : Bool}
    (h : Keypath n st name (.callee spr o a :: rest)) :
    codesG place (fun _ _ => []) n st = callG place (fun _ _ => []) name spr a rest := by
  generalize hr : RefStep.callee spr o a :: rest = q at h
  induction h with
  | refl => subst hr; rfl
  | @step n p name st rest' h1 _ ih =>
    simp only [codesG]
    rw [ite_eq_left (show (Rune.ofName? (n ++ "." ++ p)).isSome = true from h1)]
    exact ih hr

/-- Two placement rules that differ only for the runes `ex` of a call that is not itself called or
    accessed give the same codes to a reference that makes no such call. -/
theorem codesG_congr {p q : Rune → List RefStep → List Code} {ex : Rune → Prop}
    (h1 : ∀ r rest, ¬ (rest = [] ∧ ex r) → p r rest = q r rest) (h2 : ¬ ex .inspectWith) :
    ∀ (st : List RefStep) (n : String), (∀ name spr o a r, Keypath n st name [.callee spr o a] →
      Rune.ofName? name = some r → ¬ ex r) →
      codesG p (fun _ _ => []) n st = codesG q (fun _ _ => []) n st
  | [], _, _ => rfl
  | .computed :: _, _, _ => rfl
  | .member m :: st, n, h => by
    simp only [codesG]
    split
    · rename_i hi
      exact codesG_congr h1 h2 st _ (fun name spr o a r hk hr => h name spr o a r (.step hi hk) hr)
    · rfl
  | .callee spr o a :: st, n, h => by
    have one : ∀ (r : Rune) (s : List Bool) (rest : List RefStep), ¬ (rest = [] ∧ ex r) →
        oneG p (fun _ _ => []) r s a rest = oneG q (fun _ _ => []) r s a rest := by
      intro r s rest hr
      unfold oneG
      rw [h1 r rest hr]
    simp only [codesG]
    unfold callG
    split
    · rw [one _ _ _ (fun hh => h2 hh.2)]
    · rename_i r hr _
      refine one _ _ _ ?_
      rintro ⟨rfl, hx⟩
      exact h _ _ _ _ _ (.refl _ _) hr hx
    · rfl

/-- The codes of one call that a placement rule adds. -/
theorem placement_reported {place : Rune → List RefStep → List Code} {r : Rune} {s : List Bool}
    {a : Bool} {rest : List RefStep} {k : Code} (hk : k ∈ place r rest) (hh : r ≠ .host)
    (hs : Ctx.spreadPrecedes r = true → true ∉ s) : k ∈ oneG place (fun _ _ => []) r s a rest := by
  have hb : (r == Rune.host) = false := by cases r <;> first | rfl | exact absurd rfl hh
  have hany : Ctx.spreadPrecedes r = true → s.any id = false := by
    intro h
    rw [Bool.eq_false_iff]
    intro h'
    obtain ⟨x, hx, h2⟩ := List.any_eq_true.mp h'
    exact hs h ((show x = true from h2) ▸ hx)
  unfold oneG
  dsimp only
  cases hp : Ctx.spreadPrecedes r with
  | true =>
    rw [hany hp, hb]
    simp [hk]
  | false =>
    rw [hb]
    simp [hk]

/-- The codes of a call of a rune whose spread check does not come first, other than `$host`. -/
theorem oneG_plain {place : Rune → List RefStep → List Code} {r : Rune} {s : List Bool} {a : Bool}
    {rest : List RefStep} (h1 : Ctx.spreadPrecedes r = false) (h2 : (r == Rune.host) = false) :
    oneG place (fun _ _ => []) r s a rest =
      (if r != .inspect && s.any id then [Code.rune_invalid_spread] else []) ++
      (if Ctx.noArguments r && !s.isEmpty then [Code.rune_invalid_arguments] else []) ++
      (if !Ctx.argsAllowed r s.length then [Code.rune_invalid_arguments_length] else []) ++
      place r rest := by
  unfold oneG
  simp [h1, h2]

/-! ## The places of the requirements -/

section
variable {custom : Bool} {p p' : Prog} {ds ds' : List UDiag} {x callee : Es} {args : List Es}
  {o : Bool} {cs s : Span} {n name : String} {r : Rune}

/-- `x` is the initializer of a const tag of the program (const.initializer). -/
def ConstInit (p : Prog) (x : Es) : Prop := ∃ f ∈ p.frags, f.role = .constInit ∧ f.root = x

/-- `x` is the initializer of a declarator of a declaration tag of the program (decl.runes). -/
def DeclInit (p : Prog) (x : Es) : Prop :=
  ∃ f ∈ p.frags, f.role = .declTag ∧ ∃ k ds dsp t sp, f.root = .varDecl k ds dsp ∧
    Es.declarator t [x] sp ∈ ds

/-- `x` is the initializer of a declarator of a variable declaration of the instance script. -/
def ScriptInit (p : Prog) (x : Es) : Prop :=
  ∃ f ∈ p.frags, f.role = .stmt ∧ f.place = .instanceScript ∧ ∃ k ds dsp t sp,
    f.root = .varDecl k ds dsp ∧ Es.declarator t [x] sp ∈ ds

/-- The identifier at the span `s` is a reference in the expression `x`, at any depth. The scopes
    around `x` and its parent do not matter (`sw_ctx`, `sw_core`). -/
def RefIn (x : Es) (s : Span) : Prop := ∃ q ∈ sw .expr [] .other Es.Ctx.root x, q.sp = s

/-- The parents of the expression at the three places. -/
theorem ConstInit.sites (h : ConstInit p x) :
    ∃ f ∈ p.frags, sw .expr [] .other f.ctx x ⊆ ruleSites f := by
  obtain ⟨f, hf, hr, rfl⟩ := h
  refine ⟨f, hf, ?_⟩
  unfold ruleSites Frag.sites
  rw [hr]
  exact fun _ h => h

theorem DeclInit.sites (h : DeclInit p x) :
    ∃ f ∈ p.frags, ∃ k t, sw .expr [] (.declInit k t false) f.ctx x ⊆ ruleSites f := by
  obtain ⟨f, hf, hr, k, ds, dsp, t, sp, hx, hd⟩ := h
  refine ⟨f, hf, k, targetOf t, fun q hq => ?_⟩
  unfold ruleSites Frag.sites
  rw [hr, hx]
  simp only [SvelteStatic.Pkg05DerivedEffects01.Role.smode, sw]
  exact init_sub hd hq

theorem ScriptInit.sites (h : ScriptInit p x) :
    ∃ f ∈ p.frags, ∃ k t, sw .expr [] (.declInit k t true) f.ctx x ⊆ ruleSites f := by
  obtain ⟨f, hf, hr, hpl, k, ds, dsp, t, sp, hx, hd⟩ := h
  refine ⟨f, hf, k, targetOf t, fun q hq => ?_⟩
  unfold ruleSites
  rw [hr, hpl, hx]
  exact init_sub hd hq

/-- `x` is the call of the rune with the keypath `name` (`$state`, `$state.raw`, ...), whose
    identifier `n` at `s` is a rune reference (sec-getrunename), with the arguments `args`. -/
structure CallOf (p : Prog) (x : Es) (r : Rune) (s : Span) (args : List Es) : Prop where
  shape : ∃ callee o cs n name, x = .call callee args o cs ∧ RunePath callee n s name ∧
    Rune.ofName? name = some r
  rune : p.runeAt s = true

/-- The site of a rune call that is a whole expression with the parent `par`. -/
theorem CallOf.site (h : CallOf p x r s args) (hr : r ≠ .inspect) (par : SParent) (c : Es.Ctx) :
    ∃ q ∈ sw .expr [] par c x, q.sp = s ∧ siteCodes custom q =
      oneG (compPlace custom par) (fun _ _ => []) r (args.map isSpreadArg) false [] := by
  obtain ⟨⟨callee, o, cs, n, name, rfl, hc, hn⟩, _⟩ := h
  obtain ⟨st, h1, h2⟩ := path_site hc .expr [.callee (args.map isSpreadArg) o false] par c (by simp)
  refine ⟨_, by simp only [sw]; exact List.mem_append_left _ h1, rfl, ?_⟩
  unfold siteCodes
  rw [codesG_keypath h2, callG_some hn (fun _ _ _ _ h' _ => hr (by rw [hn] at h'; cases h'; rfl))]

/-! ## The runes that the requirements name -/

/-- The codes of const.runes-in-initializer: "a rune call of `$state`, `$state.raw`, `$derived` or
    `$derived.by` is rejected with `state_invalid_placement`; `$props()` with
    `props_invalid_placement`; `$props.id()` with `props_id_invalid_placement`; `$bindable()` with
    `bindable_invalid_location`; `$effect` and `$effect.pre` with `effect_invalid_placement`". -/
inductive ConstRejects : Rune → Code → Prop
  | state : ConstRejects .state .state_invalid_placement
  | stateRaw : ConstRejects .stateRaw .state_invalid_placement
  | derived : ConstRejects .derived .state_invalid_placement
  | derivedBy : ConstRejects .derivedBy .state_invalid_placement
  | props : ConstRejects .props .props_invalid_placement
  | propsId : ConstRejects .propsId .props_id_invalid_placement
  | bindable : ConstRejects .bindable .bindable_invalid_location
  | effect : ConstRejects .effect .effect_invalid_placement
  | effectPre : ConstRejects .effectPre .effect_invalid_placement

/-- The codes of decl.runes: `$props` with `props_invalid_placement`, `$props.id` with
    `props_id_invalid_placement`, `$bindable` with `bindable_invalid_location`, `$effect` and
    `$effect.pre` with `effect_invalid_placement`. -/
inductive DeclRejects : Rune → Code → Prop
  | props : DeclRejects .props .props_invalid_placement
  | propsId : DeclRejects .propsId .props_id_invalid_placement
  | bindable : DeclRejects .bindable .bindable_invalid_location
  | effect : DeclRejects .effect .effect_invalid_placement
  | effectPre : DeclRejects .effectPre .effect_invalid_placement

/-- The runes that decl.runes accepts as an initializer: `$state`, `$state.raw`, `$derived` and
    `$derived.by`. -/
inductive StateLike : Rune → Prop
  | state : StateLike .state
  | stateRaw : StateLike .stateRaw
  | derived : StateLike .derived
  | derivedBy : StateLike .derivedBy

theorem StateLike.preds (h : StateLike r) : Ctx.spreadPrecedes r = false ∧
    (r == Rune.host) = false ∧ Ctx.noArguments r = false := by cases h <;> decide

/-- No argument of the call is a spread element (`props.early.spread-precedence`: for `$props`,
    `$props.id` and `$bindable` a spread argument is rejected with `rune_invalid_spread` instead). -/
def NoSpread (args : List Es) : Prop := ∀ a ∈ args, isSpreadArg a = false

theorem NoSpread.not_mem (h : NoSpread args) : true ∉ args.map isSpreadArg := by
  intro h'
  obtain ⟨a, ha, h2⟩ := List.mem_map.mp h'
  rw [h a ha] at h2
  cases h2

/-- The codes of a call that the placement rule rejects. -/
theorem reported {q : SiteRef} {f : Frag} {par : SParent} {k : Code} (hw : p.ok = true)
    (hf : f ∈ p.frags) (hq : q ∈ ruleSites f) (hs : q.sp = s) (hi : p.runeAt s = true)
    (hc : siteCodes custom q =
      oneG (compPlace custom par) (fun _ _ => []) r (args.map isSpreadArg) false [])
    (hk : compPlacement custom r par = some k) (hh : r ≠ .host)
    (hsp : Ctx.spreadPrecedes r = true → NoSpread args) : ⟨.base k, s⟩ ∈ ruleDiags custom p := by
  subst hs
  refine (mem_ruleDiags hw hf hq hi _).mpr ⟨k, rfl, ?_⟩
  rw [hc]
  refine placement_reported ?_ hh (fun h => (hsp h).not_mem)
  simp [compPlace, hk]

/-- **const.runes-in-initializer**, the runes that the requirement names: a rune call of one of them
    that is the initializer of a const tag is rejected with the code that the requirement gives. -/
theorem const_rejected {k : Code} (hok : checkRunes custom p = .ok ds) (hx : ConstInit p x)
    (hc : CallOf p x r s args) (hk : ConstRejects r k)
    (hsp : Ctx.spreadPrecedes r = true → NoSpread args) : ⟨.base k, s⟩ ∈ ds := by
  obtain ⟨hw, rfl⟩ := ok_of_checkRunes hok
  obtain ⟨f, hf, hsub⟩ := hx.sites
  obtain ⟨q, hq, hs, he⟩ := hc.site (custom := custom) (by cases hk <;> simp) .other f.ctx
  exact reported hw hf (hsub hq) hs hc.rune he (by cases hk <;> rfl) (by cases hk <;> simp) hsp

/-- **decl.runes**, the rejected runes: a rune call of `$props`, `$props.id`, `$bindable`, `$effect`
    or `$effect.pre` that is the initializer of a declarator of a declaration tag is rejected with
    the code that the requirement gives. -/
theorem decl_rejected {k : Code} (hok : checkRunes custom p = .ok ds) (hx : DeclInit p x)
    (hc : CallOf p x r s args) (hk : DeclRejects r k)
    (hsp : Ctx.spreadPrecedes r = true → NoSpread args) : ⟨.base k, s⟩ ∈ ds := by
  obtain ⟨hw, rfl⟩ := ok_of_checkRunes hok
  obtain ⟨f, hf, kd, t, hsub⟩ := hx.sites
  obtain ⟨q, hq, hs, he⟩ := hc.site (custom := custom) (by cases hk <;> simp)
    (.declInit kd t false) f.ctx
  exact reported hw hf (hsub hq) hs hc.rune he (by cases hk <;> cases t <;> rfl)
    (by cases hk <;> simp) hsp

/-- **decl.runes**, the accepted runes: a rune call of `$state`, `$state.raw`, `$derived` or
    `$derived.by` with a number of arguments that the rune allows, none of them a spread element,
    is accepted as the initializer of a declarator of a declaration tag: nothing is reported at it. -/
theorem decl_accepted (hok : checkRunes custom p = .ok ds) (hx : DeclInit p x)
    (hc : CallOf p x r s args) (hr : StateLike r) (hn : Ctx.argsAllowed r args.length = true)
    (hsp : NoSpread args) (c : UCode) : ⟨c, s⟩ ∉ ds := by
  obtain ⟨hw, rfl⟩ := ok_of_checkRunes hok
  obtain ⟨f, hf, kd, t, hsub⟩ := hx.sites
  obtain ⟨q, hq, rfl, he⟩ := hc.site (custom := custom) (by cases hr <;> simp)
    (.declInit kd t false) f.ctx
  rw [mem_ruleDiags hw hf (hsub hq) hc.rune, he]
  have ha : (args.map isSpreadArg).any id = false := by
    rw [Bool.eq_false_iff]
    intro h'
    obtain ⟨b, hb, h2⟩ := List.any_eq_true.mp h'
    exact hsp.not_mem ((show b = true from h2) ▸ hb)
  rintro ⟨k, _, hk⟩
  rw [oneG_plain hr.preds.1 hr.preds.2.1, ha, List.length_map, hn, hr.preds.2.2] at hk
  cases hr <;> simp [compPlace, compPlacement, modPlacement, modValidState] at hk

/-! ## A call at any place of a declaration tag -/

/-- **decl.runes**, "a `$state` call nested in a larger expression is rejected with
    `state_invalid_placement`": a rune call of `$state`, `$state.raw`, `$derived` or `$derived.by`
    at any place of a declaration tag (with the ancestors `anc` in the tree of the declaration, the
    parent first) is rejected with `state_invalid_placement` exactly when it is not valid for
    IsValidStateRunePlacement (`ValidStatePlacement`): when it is not itself the initializer of a
    declarator, a class field or an assignment to a member of `this` in a constructor. -/
theorem decl_nested {f : Frag} {call : Es} {anc : List Es} (hok : checkRunes custom p = .ok ds)
    (hr : f.role = .declTag) (ho : Occ p f call anc) (hc : CallOf p call r s args)
    (hl : StateLike r) :
    ⟨.base .state_invalid_placement, s⟩ ∈ ds ↔ ¬ ValidStatePlacement call anc := by
  obtain ⟨hw, rfl⟩ := ok_of_checkRunes hok
  obtain ⟨⟨callee, o, cs, n, name, rfl, hp, hn⟩, hrune⟩ := hc
  obtain ⟨Q, hQ, hsub, hinv⟩ := reach hw ho (.inr (by simp))
  cases Q with
  | decl k c e => obtain ⟨_, _, _, h1⟩ := hinv.2.2.2; simp_all [PPos.e]
  | node m st par c e =>
    simp only [PPos.e] at hQ
    subst hQ
    have hm : m ≠ .decl := by
      rintro rfl
      have := hinv.1
      simp [PPos.mode, PPos.e, wf] at this
    obtain ⟨st', h1, h2⟩ := path_site hp .expr (.callee (args.map isSpreadArg) o false :: st) par c
      (by simp)
    have hmem : (⟨n, s, c, st', par⟩ : SiteRef) ∈ ruleSites f := by
      have : ruleSites f = f.sites := by unfold ruleSites; rw [hr]
      rw [this]
      refine hsub ?_
      show _ ∈ sw m st par c (.call callee args o cs)
      cases m <;> first
        | exact absurd rfl hm
        | (simp only [sw]; exact List.mem_append_left _ h1)
    have hmark : Mark (par.here st) (.call callee args o cs) anc := hinv.2.2.2 hm
    rw [show (⟨.base .state_invalid_placement, s⟩ : UDiag) =
      ⟨.base .state_invalid_placement, (⟨n, s, c, st', par⟩ : SiteRef).sp⟩ from rfl,
      mem_ruleDiags hw ho.1 hmem hrune, ← hmark.1]
    unfold siteCodes
    dsimp only
    rw [codesG_keypath h2, callG_some hn (fun _ _ _ _ h' _ => by
      rw [hn] at h'; cases h'; cases hl)]
    have hplace : ∀ k, k ∈ compPlace custom par r st ↔
        k = .state_invalid_placement ∧ modValidState (par.here st) = false := by
      intro k
      unfold compPlace
      rw [here_eq]
      cases hv : modValidState (par.here st) <;> cases hl <;>
        simp [compPlacement, modPlacement, hv]
    constructor
    · rintro ⟨k, hk, hmem⟩ hv
      cases hk
      have : Code.state_invalid_placement ∈ compPlace custom par r st := by
        rw [oneG_plain hl.preds.1 hl.preds.2.1] at hmem
        simp only [List.mem_append] at hmem
        rcases hmem with ((h | h) | h) | h
        · split at h <;> simp at h
        · split at h <;> simp at h
        · split at h <;> simp at h
        · exact h
      rw [((hplace _).mp this).2] at hv
      cases hv
    · intro hv
      refine ⟨_, rfl, placement_reported ((hplace _).mpr ⟨rfl, ?_⟩) (by cases hl <;> simp)
        (fun h => by rw [hl.preds.1] at h; cases h)⟩
      simpa using hv

/-! ## Any other rune -/

/-- The comparison of two places of the same expression. -/
theorem same_codes {par par' : SParent} {c c' : Es.Ctx} {ex : Rune → Prop} (h1 : Quiet par)
    (h2 : Quiet par') (hp : ∀ r, ¬ ex r → compPlacement custom r par = compPlacement custom r par')
    (hw : ¬ ex .inspectWith)
    (hx : ∀ callee args o cs n name r, x = .call callee args o cs → RunePath callee n s name →
      Rune.ofName? name = some r → ¬ ex r)
    {q q' : SiteRef} (hq : q ∈ sw .expr [] par c x) (hq' : q' ∈ sw .expr [] par' c' x)
    (hs : q.sp = s) (hs' : q'.sp = s) (hu : ((sw .expr [] par' c' x).map (·.sp)).Nodup) :
    siteCodes custom q = siteCodes custom q' := by
  have move : ∀ a ∈ sw .expr [] par' c x, a.sp = s → bare a = bare q' := by
    intro a ha hsa
    have : bare a ∈ (sw .expr [] par' c' x).map bare :=
      sw_ctx x .expr [] par' c c' ▸ List.mem_map.mpr ⟨a, ha, rfl⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp this
    have hsb : b.sp = q'.sp := by
      simp only [bare, Prod.mk.injEq] at he
      rw [he.2.1, hsa, hs']
    rw [← he, eq_of_nodup_map hu hb hq' hsb]
  rcases sw_parent h1 h2 c x [] q hq with h | ⟨hch, hpar, h⟩
  · have := move q h hs
    simp only [bare, Prod.mk.injEq] at this
    unfold siteCodes
    rw [this.1, this.2.2.1, this.2.2.2]
  · have := move _ h hs
    simp only [bare, Prod.mk.injEq] at this
    unfold siteCodes
    rw [← this.1, ← this.2.2.1, ← this.2.2.2, hpar]
    refine codesG_congr (ex := ex) ?_ hw _ _ ?_
    · intro r rest hr
      unfold compPlace
      cases rest with
      | nil => simp only [List.isEmpty_nil, ↓reduceIte]; rw [hp r (fun h => hr ⟨rfl, h⟩)]
      | cons => rfl
    · intro name spr o a r hk hr
      obtain ⟨callee, args, o', cs, hxc, hpa⟩ := chain_call hch hk
      exact hx callee args o' cs _ name r hxc (hs ▸ hpa) hr

theorem RefIn.site (h : RefIn x s) {par : SParent} (hq : Quiet par) (c : Es.Ctx) :
    ∃ q ∈ sw .expr [] par c x, q.sp = s := by
  obtain ⟨q, hq1, hs⟩ := h
  have h1 : bare q ∈ (sw .expr [] .other c x).map bare :=
    sw_ctx x .expr [] .other Es.Ctx.root c ▸ List.mem_map.mpr ⟨q, hq1, rfl⟩
  obtain ⟨a, ha, he⟩ := List.mem_map.mp h1
  have h2 : core a ∈ (sw .expr [] par c x).map core :=
    sw_core quiet_other hq c x [] ▸ List.mem_map.mpr ⟨a, ha, rfl⟩
  obtain ⟨b, hb, he'⟩ := List.mem_map.mp h2
  simp only [bare, core, Prod.mk.injEq] at he he'
  exact ⟨b, hb, by rw [he'.2.1, he.2.1, hs]⟩

theorem sub_nodup {par : SParent} {c : Es.Ctx} {f : Frag} (hw : p.ok = true) (hf : f ∈ p.frags)
    (h : (sw .expr [] par c x).Sublist (ruleSites f)) :
    ((sw .expr [] par c x).map (·.sp)).Nodup :=
  (h.map _).nodup (ruleSites_nodup hw hf)

theorem init_sublist {k : VarKind} {c : Es.Ctx} {top : Bool} {t : Es} {sp : Span} :
    ∀ {ds : List Es}, .declarator t [x] sp ∈ ds →
      (sw .expr [] (.declInit k (targetOf t) top) c x).Sublist (swDecls k top c ds)
  | d :: ds, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [swDecls, swList, List.append_nil]
      exact ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
    · have := init_sublist (k := k) (c := c) (top := top) h
      cases d <;> (simp only [swDecls]; exact this.trans (List.sublist_append_right _ _))

/-- The expression `x` is not itself a rune call of one of the runes `ex`, with the rune reference
    at `s`. -/
def NotWhole (x : Es) (s : Span) (ex : List Rune) : Prop :=
  ∀ callee args o cs n name r, x = .call callee args o cs → RunePath callee n s name →
    Rune.ofName? name = some r → r ∉ ex

theorem same_diags {par : SParent} {f : Frag} {ex : List Rune} (hw : p.ok = true)
    (hw' : p'.ok = true) (hf : f ∈ p.frags) (hsub : sw .expr [] par f.ctx x ⊆ ruleSites f)
    (hq : Quiet par) (hx' : ScriptInit p' x) (hs : RefIn x s) (hi : p.runeAt s = true)
    (hi' : p'.runeAt s = true)
    (hp : ∀ k t r, r ∉ ex → compPlacement custom r par = compPlacement custom r (.declInit k t true))
    (hwi : Rune.inspectWith ∉ ex) (hn : NotWhole x s ex) (c : UCode) :
    ⟨c, s⟩ ∈ ruleDiags custom p ↔ ⟨c, s⟩ ∈ ruleDiags custom p' := by
  obtain ⟨f', hf', hr', hpl', k, ds, dsp, t, sp, hroot, hd⟩ := hx'
  have hrs : ruleSites f' = swDecls k true f'.ctx ds := by unfold ruleSites; rw [hr', hpl', hroot]
  have hsub' : (sw .expr [] (.declInit k (targetOf t) true) f'.ctx x).Sublist (ruleSites f') :=
    hrs ▸ init_sublist hd
  obtain ⟨q, h1, h2⟩ := hs.site hq f.ctx
  obtain ⟨q', h1', h2'⟩ := hs.site (quiet_init k (targetOf t) true) f'.ctx
  have he := same_codes (custom := custom) (ex := (· ∈ ex)) hq (quiet_init k (targetOf t) true)
    (hp k (targetOf t)) hwi hn h1 h1' h2 h2' (sub_nodup hw' hf' hsub')
  rw [show (⟨c, s⟩ : UDiag) = ⟨c, q.sp⟩ from by rw [h2], mem_ruleDiags hw hf (hsub h1) (h2 ▸ hi),
    show (⟨c, q.sp⟩ : UDiag) = ⟨c, q'.sp⟩ from by rw [h2, h2'],
    mem_ruleDiags hw' hf' (hsub'.subset h1') (h2' ▸ hi'), he]

/-- **const.runes-in-initializer**, "any other rune is allowed or rejected in the initializer exactly
    as in the initializer of a variable declaration of the instance script": for the same expression
    as the initializer of a const tag and as an initializer in an instance script, the same codes
    are reported at every rune reference of the expression, at any depth, except when the expression
    itself is a call of `$state`, `$state.raw`, `$derived`, `$derived.by`, `$props` or `$props.id`. -/
theorem const_same (hok : checkRunes custom p = .ok ds) (hok' : checkRunes custom p' = .ok ds')
    (hx : ConstInit p x) (hx' : ScriptInit p' x) (hs : RefIn x s) (hi : p.runeAt s = true)
    (hi' : p'.runeAt s = true)
    (hn : NotWhole x s [.state, .stateRaw, .derived, .derivedBy, .props, .propsId]) (c : UCode) :
    ⟨c, s⟩ ∈ ds ↔ ⟨c, s⟩ ∈ ds' := by
  obtain ⟨hw, rfl⟩ := ok_of_checkRunes hok
  obtain ⟨hw', rfl⟩ := ok_of_checkRunes hok'
  obtain ⟨f, hf, hsub⟩ := hx.sites
  refine same_diags hw hw' hf hsub quiet_other hx' hs hi hi' ?_ (by simp) hn c
  intro k t r hr
  cases r <;> first | rfl | (exfalso; apply hr; simp)

/-- **decl.runes**, "any other rune is allowed or rejected exactly as in the initializer of a
    variable declaration of the instance script": for the same expression as the initializer of a
    declarator of a declaration tag and as an initializer in an instance script, the same codes are
    reported at every rune reference of the expression, at any depth, except when the expression
    itself is a call of `$props` or `$props.id`. -/
theorem decl_same (hok : checkRunes custom p = .ok ds) (hok' : checkRunes custom p' = .ok ds')
    (hx : DeclInit p x) (hx' : ScriptInit p' x) (hs : RefIn x s) (hi : p.runeAt s = true)
    (hi' : p'.runeAt s = true) (hn : NotWhole x s [.props, .propsId]) (c : UCode) :
    ⟨c, s⟩ ∈ ds ↔ ⟨c, s⟩ ∈ ds' := by
  obtain ⟨hw, rfl⟩ := ok_of_checkRunes hok
  obtain ⟨hw', rfl⟩ := ok_of_checkRunes hok'
  obtain ⟨f, hf, kd, td, hsub⟩ := hx.sites
  refine same_diags hw hw' hf hsub (quiet_init kd td false) hx' hs hi hi' ?_ (by simp) hn c
  intro k t r hr
  cases r <;> first | rfl | (exfalso; apply hr; simp)

/-- The accepted runes of the examples of both requirements: `$state.snapshot`, `$state.eager`,
    `$effect.tracking`, `$effect.pending` and `$effect.root` have no placement rule, so a
    call of one of them with an allowed number of arguments that is the initializer of either tag
    has no error. -/
theorem free_accepted (hok : checkRunes custom p = .ok ds) (hx : ConstInit p x ∨ DeclInit p x)
    (hc : CallOf p x r s args)
    (hr : r = .stateSnapshot ∨ r = .stateEager ∨ r = .effectTracking ∨ r = .effectPending ∨
      r = .effectRoot)
    (hn : Ctx.argsAllowed r args.length = true) (hna : Ctx.noArguments r = true → args = [])
    (hsp : NoSpread args) (c : UCode) : ⟨c, s⟩ ∉ ds := by
  obtain ⟨hw, rfl⟩ := ok_of_checkRunes hok
  have : ∃ f ∈ p.frags, ∃ par, sw .expr [] par f.ctx x ⊆ ruleSites f := by
    rcases hx with hx | hx
    · obtain ⟨f, hf, h⟩ := hx.sites; exact ⟨f, hf, _, h⟩
    · obtain ⟨f, hf, _, _, h⟩ := hx.sites; exact ⟨f, hf, _, h⟩
  obtain ⟨f, hf, par, hsub⟩ := this
  obtain ⟨q, hq, rfl, he⟩ := hc.site (custom := custom)
    (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp) par f.ctx
  rw [mem_ruleDiags hw hf (hsub hq) hc.rune, he]
  have ha : (args.map isSpreadArg).any id = false := by
    rw [Bool.eq_false_iff]
    intro h'
    obtain ⟨b, hb, h2⟩ := List.any_eq_true.mp h'
    exact hsp.not_mem ((show b = true from h2) ▸ hb)
  rintro ⟨k, _, hk⟩
  have hp : Ctx.spreadPrecedes r = false ∧ (r == Rune.host) = false := by
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [oneG_plain hp.1 hp.2, ha, List.length_map, hn] at hk
  have hna' : (Ctx.noArguments r && !(args.map isSpreadArg).isEmpty) = false := by
    cases h : Ctx.noArguments r with
    | false => rfl
    | true => rw [hna h]; rfl
  rw [hna'] at hk
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    simp [compPlace, compPlacement, modPlacement] at hk

/-- "`$inspect(...)` is allowed" in both requirements: a call of `$inspect` with at least one argument
    (spread elements are allowed, inspect.arguments) that is the initializer of either tag has no
    error. -/
theorem inspect_accepted (hok : checkRunes custom p = .ok ds) (hx : ConstInit p x ∨ DeclInit p x)
    (hc : CallOf p x .inspect s args) (hn : args ≠ []) (c : UCode) : ⟨c, s⟩ ∉ ds := by
  obtain ⟨hw, rfl⟩ := ok_of_checkRunes hok
  have : ∃ f ∈ p.frags, ∃ par, sw .expr [] par f.ctx x ⊆ ruleSites f := by
    rcases hx with hx | hx
    · obtain ⟨f, hf, h⟩ := hx.sites; exact ⟨f, hf, _, h⟩
    · obtain ⟨f, hf, _, _, h⟩ := hx.sites; exact ⟨f, hf, _, h⟩
  obtain ⟨f, hf, par, hsub⟩ := this
  obtain ⟨⟨callee, o, cs, n, name, rfl, hp, hr⟩, hrune⟩ := hc
  obtain ⟨st, h1, h2⟩ := path_site hp .expr [.callee (args.map isSpreadArg) o false] par f.ctx
    (by simp)
  have hq : (⟨n, s, f.ctx, st, par⟩ : SiteRef) ∈ ruleSites f :=
    hsub (by simp only [sw]; exact List.mem_append_left _ h1)
  rw [show (⟨c, s⟩ : UDiag) = ⟨c, (⟨n, s, f.ctx, st, par⟩ : SiteRef).sp⟩ from rfl,
    mem_ruleDiags hw hf hq hrune]
  rintro ⟨k, _, hk⟩
  unfold siteCodes at hk
  rw [codesG_keypath h2, callG_some hr (fun _ _ _ _ _ h => by cases h),
    oneG_plain (by decide) (by decide)] at hk
  have hl : Ctx.argsAllowed .inspect (args.map isSpreadArg).length = true := by
    cases args with
    | nil => exact absurd rfl hn
    | cons a as => simp [Ctx.argsAllowed]
  rw [hl] at hk
  rw [show Ctx.noArguments .inspect = false from rfl, show (Rune.inspect != .inspect) = false from rfl]
    at hk
  simp [compPlace, compPlacement, modPlacement] at hk

end

/-! ## Components -/

section
variable {tree : Js → List Es} {opt : Option Bool} {c : Component} {x : Es}

/-- The initializer of every const tag of the template, at any depth, is checked. -/
theorem const_component {t : ConstTag} (h : NodeIn c.fragment (.constTag t)) (hx : x ∈ tree t.init) :
    ConstInit (componentProg tree opt c) x := by
  obtain ⟨ch, h⟩ := node_frags (tree := tree) (opt := opt) h
  exact ⟨_, h (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩)), rfl, rfl⟩

/-- Every declaration tag of the template, at any depth, is checked. -/
theorem decl_component {t : DeclarationTag} (h : NodeIn c.fragment (.declarationTag t))
    {k : VarKind} {ds : List Es} {dsp sp : Span} {b : Es} (hx : .varDecl k ds dsp ∈ tree t.declaration)
    (hd : .declarator b [x] sp ∈ ds) : DeclInit (componentProg tree opt c) x := by
  obtain ⟨ch, h⟩ := node_frags (tree := tree) (opt := opt) h
  exact ⟨_, h (List.mem_map.mpr ⟨_, hx, rfl⟩), rfl, k, ds, dsp, b, sp, rfl, hd⟩

/-- Every variable declaration of the instance script is checked. -/
theorem script_component {s : Script} (h : instanceScript c = some s)
    {k : VarKind} {ds : List Es} {dsp sp : Span} {b : Es} (hx : .varDecl k ds dsp ∈ tree s.content)
    (hd : .declarator b [x] sp ∈ ds) : ScriptInit (componentProg tree opt c) x :=
  ⟨_, (script_frag (opt := opt) hx).2 h, rfl, rfl, k, ds, dsp, b, sp, rfl, hd⟩

end

end SvelteStatic.Pkg10TemplateTags05
