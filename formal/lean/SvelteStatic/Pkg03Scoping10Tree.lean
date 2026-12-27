/-
  Annex D.5 (SvelteStatic), package 03-scoping-10: a rune name in the module script that is the callee
  of a call, next to a store of its name (store.sub.module-script-rune-callee), on the syntax trees of
  a component (`Prog`, Pkg05DerivedEffects01Model.lean; `Source`, Pkg04State03.lean).

  * `site_scopes`: the scopes that the walk of a fragment adds are those of its functions, blocks and
    classes, never the instance scope;
  * `runes_of_option`, `runes_iff`, `source_runes`: `Prog.runes` is the mode of the component;
  * `calleeRune`: in runes mode a call in a fragment outside the instance scope whose callee is a rune
    name that resolves to no binding is a rune call, whatever declares the store name;
  * `module_runeAt`, `module_stateCall`, `module_runeCall`: the same for every call in a statement of
    the module script of a component, so that every theorem about rune calls holds for it;
    `module_state_diags`, `module_derived_diags`: what is reported at the call;
  * `module_state_variable`: a declarator with the call as its initializer declares a state variable;
  * `store_elsewhere`, `legacy_not_rune`: a reference in the instance script or in the template, and in
    legacy mode every reference, whose name is that of a store is not a rune.
-/
import SvelteStatic.Pkg04State02Free
import SvelteStatic.Pkg04State03Component
import SvelteStatic.Pkg05DerivedEffects01Component

namespace SvelteStatic.Pkg03Scoping10

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-! ## The scopes around a reference -/

/-- The context `b` has the scopes of `a` and otherwise only scopes of nodes of the tree
    (sec-scope-tree item 4), none of which has the tag of the scopes of a component. -/
def Within (a b : Es.Ctx) : Prop := ∀ s ∈ b.chain, s ∈ a.chain ∨ s.tag ≠ .outer

theorem Within.refl (a : Es.Ctx) : Within a a := fun _ h => .inl h

theorem Within.push {a b : Es.Ctx} (h : Within a b) {s : ScopeId} (hs : s.tag ≠ .outer) :
    Within a (b.push s) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .inr hs
  · exact h x hx

theorem Within.label (a : Es.Ctx) (d : Bool) (sp : Span) : Within a (a.label d sp) := by
  unfold Es.Ctx.label
  split
  · exact (Within.refl a).push (by simp)
  · exact .refl a

/-- The walk goes to smaller trees, and only adds scopes of nodes (sec-scope-tree). -/
theorem kids_within (p : Pos) : ∀ q ∈ p.kids, sizeOf q.e < sizeOf p.e ∧ Within p.c q.c := by
  intro q hq
  refine ⟨(Pkg04State02.kids_below p q hq).1, ?_⟩
  obtain ⟨m, st, par, c, e⟩ := p
  have inList : ∀ {m' par' c' es}, Within c c' → q ∈ listPos m' par' c' es → Within c q.c := by
    intro m' par' c' es h1 h2
    obtain ⟨y, _, rfl⟩ := mem_listPos_iff.mp h2; exact h1
  have inStmts : ∀ {ct ft c' es}, Within c c' → q ∈ stmtPos ct ft c' es → Within c q.c := by
    intro ct ft c' es h1 h2
    obtain ⟨y, f, _, rfl, _⟩ := mem_stmtPos_iff es ft h2; exact h1
  have inDecls : ∀ {k tp es}, q ∈ declPos k tp c es → Within c q.c := by
    intro k tp es h2
    rcases mem_declPos_iff es h2 with ⟨t, i, dsp, _, rfl | ⟨y, _, rfl⟩⟩ | ⟨y, _, rfl⟩ <;> exact .refl _
  have r := Within.refl c
  cases e <;> cases m <;> simp only [Pos.kids, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  all_goals try contradiction
  all_goals
    repeat' first
      | (rcases hq with hq | hq)
      | (split at hq)
  all_goals first
    | exact inDecls hq
    | (subst hq; exact Within.label ..)
    | (intro s hs; exact Within.label _ _ _ s hs)
    | (first
        | refine inList ?_ hq
        | refine inStmts ?_ hq
        | subst hq
        | skip
       intro s hs
       first
        | exact .inl hs
        | (simp only [Es.Ctx.push, Es.Ctx.enterFn, Es.Ctx.enter, List.mem_cons] at hs
           repeat' first
             | exact .inl hs
             | exact .inr (by rw [hs]; simp)
             | rcases hs with hs | hs))

theorem sw_within : ∀ (n : Nat) (p : Pos), sizeOf p.e < n → ∀ r ∈ p.sw, Within p.c r.ctx
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, p, h => by
    intro r hr
    rw [sw_eq] at hr
    rcases List.mem_append.mp hr with hr | hr
    · unfold Pos.own at hr
      split at hr
      · cases hr
      · simp only [List.mem_singleton] at hr; subst hr; exact .refl _
      · cases hr
    · obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨h1, h2⟩ := kids_within p q hq
      intro s hs
      rcases sw_within n q (by omega) r hr s hs with h3 | h3
      · exact h2 s h3
      · exact .inr h3

/-- **The scopes around a reference of a fragment** (sec-scope-tree) are those of the fragment and those
    of the functions, blocks and classes of its tree; the latter never are a scope of the component. -/
theorem site_scopes {f : Frag} {r : SiteRef} (h : r ∈ f.sites) {s : ScopeId} (ht : s.tag = .outer)
    (hs : s ∈ r.ctx.chain) : s ∈ f.ctx.chain :=
  (sw_within _ ⟨f.role.smode, [], .other, f.ctx, f.root⟩ (Nat.lt_succ_self _) r h s hs).resolve_right
    (fun h => h ht)

/-! ## The mode -/

/-- **`Prog.runes` is DetermineComponentMode** (sec-determinecomponentmode) for a component with the
    option `opt`: the option, or, without one, a top-level `await` or a reference that is free as a
    rune (sec-freerunereference). A call to which the exception of store.sub.module-script applies does
    not decide the mode: its store name is declared. -/
theorem runes_iff {tree : Js → List Es} {opt : Option Bool} {c : Component} :
    (componentProg tree opt c).runes = true ↔ runesOption tree opt c = some true ∨
      (runesOption tree opt c = none ∧
        ((∃ f ∈ (componentProg tree opt c).frags, f.hasTopAwait = true) ∨
          ∃ r ∈ (componentProg tree opt c).sites, (componentProg tree opt c).isFreeRune r = true)) := by
  unfold Prog.runes
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true]
  have h1 : (componentProg tree opt c).storeChain.isNone = false := rfl
  have h2 : (componentProg tree opt c).runesOff = (runesOption tree opt c == some false) := rfl
  have h3 : (componentProg tree opt c).runesOn = (runesOption tree opt c).getD
      ((componentProg tree opt c).frags.any Frag.hasTopAwait) := rfl
  rw [h1, h2, h3, List.any_eq_true]
  cases h : runesOption tree opt c with
  | none => simp [List.any_eq_true]
  | some b => cases b <;> simp

/-- With the `runes` option `true`, the erased component is in runes mode. -/
theorem runes_of_option {tree : Js → List Es} {opt : Option Bool} {c : Component}
    (h : runesOption tree opt c = some true) : (componentProg tree opt c).erase.runes = true := by
  have h1 : (componentProg tree opt c).erase.runesOff = (runesOption tree opt c == some false) := rfl
  have h2 : (componentProg tree opt c).erase.runesOn = (runesOption tree opt c).getD
      ((componentProg tree opt c).frags.any Frag.hasTopAwait) := rfl
  unfold Prog.runes
  rw [h1, h2, h]
  simp

/-- The mode of a source of package 04-state-03 is the mode of its program. -/
theorem source_runes {u : Pkg04State03.Source} (hm : u.isModule = false)
    (hs : u.storeChain.isSome = true) : u.runes = u.prog.runes := by
  have hiff : u.prog.sites.any u.prog.isRune = true → u.prog.runes = true ∨
      u.prog.sites.any u.prog.isFreeRune = true := by
    intro h
    obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
    simp only [Prog.isRune, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with h2 | h2
    · exact .inr (List.any_eq_true.mpr ⟨r, hr, by simp only [Prog.isFreeRune, h.1.1, h.1.2, h2,
        Bool.and_self]⟩)
    · exact .inl h2.1.1
  have hfree : u.prog.sites.any u.prog.isFreeRune = true → u.prog.sites.any u.prog.isRune = true := by
    intro h
    obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨r, hr, Prog.isRune_of_free h⟩
  have hn : u.prog.storeChain.isNone = false := by
    show u.storeChain.isNone = false
    cases h : u.storeChain <;> rw [h] at hs <;> first | rfl | cases hs
  have hoff : u.prog.runesOff = (u.runesOption == some false) := rfl
  have hon : u.prog.runesOn = u.runesOption.getD (u.prog.frags.any
    (fun f => decide (f.place ≠ .moduleScript) && Pkg04State03.topAwait f)) := rfl
  have hr : u.prog.runes = (!(u.runesOption == some false) && (u.runesOption.getD (u.prog.frags.any
      (fun f => decide (f.place ≠ .moduleScript) && Pkg04State03.topAwait f)) ||
      u.prog.sites.any u.prog.isFreeRune)) := by
    unfold Prog.runes; rw [hn, hoff, hon, Bool.false_or]
  unfold Pkg04State03.Source.runes
  rw [hm, Bool.false_or]
  cases h : u.runesOption with
  | some b => rw [hr, h]; cases b <;> simp
  | none =>
    rw [h] at hr
    simp only [Option.getD_none, show ((none : Option Bool) == some false) = false from rfl,
      Bool.not_false, Bool.true_and] at hr
    dsimp only
    rw [Bool.eq_iff_iff, Bool.or_eq_true]
    constructor
    · rintro (h1 | h1)
      · rw [hr, h1, Bool.true_or]
      · rcases hiff h1 with h2 | h2
        · exact h2
        · rw [hr, h2, Bool.or_true]
    · intro h1
      rw [hr, Bool.or_eq_true] at h1
      exact h1.imp id hfree

/-! ## The calls -/

section
variable {p : Prog} {f : Frag} {n : String} {s cs : Span} {args anc : List Es} {o : Bool}

/-- The reference at `s` resolves to no binding of the program (sec-store-subscription-classification:
    a dollar reference). -/
def Unbound (p : Prog) (s : Span) : Prop := ∀ q ∈ p.sites, q.sp = s → p.resolve q = none

/-- A name that no declaration of the program has is unbound. -/
theorem unbound_of_free (hw : p.ok = true) {q : SiteRef} (hq : q ∈ p.sites)
    (h : ∀ d ∈ p.decls, d.name ≠ q.name) : Unbound p q.sp := by
  intro q' hq' hs
  rw [site_unique hw hq' hq hs]
  exact resolveIn_free h _

/-- The site of a call whose callee is an identifier (sec-getrunename). -/
theorem call_site (hw : p.ok = true) (hocc : Occ p f (.call (.ident n s) args o cs) anc) :
    ∃ q ∈ f.sites, q.name = n ∧ q.sp = s ∧ isCalleeSite q = true := by
  obtain ⟨Q, hQ, hsub, hinv⟩ := reach hw hocc (.inr (by simp))
  cases Q with
  | decl k c e => obtain ⟨_, _, _, h1⟩ := hinv.2.2.2; simp_all [PPos.e]
  | node m st par c e =>
    simp only [PPos.e] at hQ
    subst hQ
    have hm : m ≠ .decl := by
      rintro rfl
      have := hinv.1
      simp [PPos.mode, PPos.e, wf] at this
    refine ⟨⟨n, s, c, .callee (args.map isSpreadArg) o false :: st, par⟩, hsub ?_, rfl, rfl, rfl⟩
    show _ ∈ sw m st par c (.call (.ident n s) args o cs)
    cases m <;> first | exact absurd rfl hm | simp [sw]

/-- **store.sub.module-script-rune-callee, for every program**: in runes mode, a call, at any depth of a
    fragment that is not in the instance scope `sc`, whose callee is the identifier `n` with a base rune
    name that resolves to no binding, is a call of the rune. Nothing is assumed about the declarations
    of the store name. -/
theorem calleeRune (hw : p.ok = true) (hocc : Occ p f (.call (.ident n s) args o cs) anc)
    (hbase : Rune.baseNames.contains n = true) (hu : Unbound p s) (hm : p.runes = true)
    {sc : ScopeId} {rest : List ScopeId} (hc : p.storeChain = some (sc :: rest))
    (ht : sc.tag = .outer) (hf : sc ∉ f.ctx.chain) : p.runeAt s = true := by
  obtain ⟨q, hq, rfl, rfl, hcal⟩ := call_site hw hocc
  have hmem : q ∈ p.sites := mem_sites.mpr ⟨f, hocc.1, hq⟩
  have hout : p.outsideInstance q = true := by
    unfold Prog.outsideInstance
    rw [hc]
    refine List.all_eq_true.mpr fun x hx => decide_eq_true fun h => ?_
    subst h
    exact hf (site_scopes hq ht hx)
  simp only [Prog.runeAt, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨q, hmem, rfl, ?_⟩
  simp only [Prog.isRune, hbase, hu q hmem rfl, hm, hout, hcal, Option.isNone_none, Bool.and_self,
    Bool.or_true]

/-- **Elsewhere the store is read** (store.sub.rune-name-declared): a reference in the instance scope, or
    one that is not a callee, is no rune reference when a store of its name is declared. -/
theorem store_elsewhere {q : SiteRef} (hs : p.isSub q.name = true)
    (h : p.outsideInstance q = false ∨ isCalleeSite q = false) : p.isRune q = false := by
  unfold Prog.isRune
  rcases h with h | h <;> simp [hs, h]

/-- In legacy mode the call is no rune call (store.sub.module-script-rune-callee; sec-rune-references:
    only a component in runes mode has rune references). -/
theorem legacy_not_rune (hl : p.runes = false) {q : SiteRef} (hq : q ∈ p.sites) : p.isRune q = false := by
  rw [← Bool.not_eq_true]
  intro h
  have hfree : p.isFreeRune q = true := by
    simp only [Prog.isRune, hl, Bool.false_and, Bool.or_false] at h
    exact h
  have : p.runes = true := by
    unfold Prog.runes
    have h1 : p.runesOff = false := by
      cases ho : p.runesOff with
      | false => rfl
      | true => simp [Prog.isFreeRune, Prog.isSub, ho] at hfree
    rw [h1, List.any_eq_true.mpr ⟨q, hq, hfree⟩]
    simp
  rw [hl] at this; cases this

end

/-! ## The module script of a component -/

section
variable {tree : Js → List Es} {opt : Option Bool} {c : Component} {sc : Script} {e : Es} {n : String}
  {s cs : Span} {args anc : List Es} {o : Bool}

/-- The fragment of a statement `e` of the module script, erased (ts.erase.static). -/
def moduleFrag (e : Es) : Frag :=
  ⟨Pkg05DerivedEffects01.erase e, .stmt, .moduleScript, ctxOf moduleTop [moduleScope]⟩

theorem moduleFrag_mem (hs : moduleScript c = some sc) (he : e ∈ tree sc.content) :
    moduleFrag e ∈ (componentProg tree opt c).erase.frags := by
  refine erase_frag (f := ⟨e, .stmt, .moduleScript, ctxOf moduleTop [moduleScope]⟩) ?_
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  unfold moduleFrags
  rw [hs]
  exact List.mem_map.mpr ⟨e, he, rfl⟩

/-- The instance scope is not a scope of the statements of the module script. (sec-scope-tree) -/
theorem instance_not_module : instanceScope ∉ [moduleScope] := by
  rw [List.mem_singleton]; decide

/-- **store.sub.module-script-rune-callee, on the syntax trees of a component**: in runes mode, every
    call in a statement `e` of the module script, at any depth, whose callee is a rune name that
    resolves to no binding, is a call of the rune, whatever the scripts declare with the store name. -/
theorem module_runeAt (hw : (componentProg tree opt c).erase.ok = true)
    (hs : moduleScript c = some sc) (he : e ∈ tree sc.content)
    (hu : Under (Pkg05DerivedEffects01.erase e) [] (.call (.ident n s) args o cs) anc)
    (hbase : Rune.baseNames.contains n = true)
    (hb : Unbound (componentProg tree opt c).erase s)
    (hm : (componentProg tree opt c).erase.runes = true) :
    (componentProg tree opt c).erase.runeAt s = true :=
  calleeRune (f := moduleFrag e) hw ⟨moduleFrag_mem hs he, hu⟩ hbase hb hm rfl rfl instance_not_module

/-- Such a call of `$state` is a rune call of package 04-state-02. -/
theorem module_stateCall (hw : (componentProg tree opt c).erase.ok = true)
    (hs : moduleScript c = some sc) (he : e ∈ tree sc.content)
    (hu : Under (Pkg05DerivedEffects01.erase e) [] (.call (.ident "$state" s) args o cs) anc)
    (hb : Unbound (componentProg tree opt c).erase s)
    (hm : (componentProg tree opt c).erase.runes = true) :
    Pkg04State02.StateCall (componentProg tree opt c).erase (moduleFrag e) .state s
      (.call (.ident "$state" s) args o cs) args o anc :=
  ⟨⟨moduleFrag_mem hs he, hu⟩, ⟨_, _, rfl, rfl⟩, module_runeAt hw hs he hu (by decide) hb hm⟩

/-- Such a call of `$derived` or `$effect` is a rune call of package 05-derived-effects-01. -/
theorem module_runeCall {r : Rune} (hr : r = .derived ∨ r = .effect)
    (hw : (componentProg tree opt c).erase.ok = true)
    (hs : moduleScript c = some sc) (he : e ∈ tree sc.content)
    (hu : Under (Pkg05DerivedEffects01.erase e) [] (.call (.ident (baseName r) s) args o cs) anc)
    (hb : Unbound (componentProg tree opt c).erase s)
    (hm : (componentProg tree opt c).erase.runes = true) :
    RuneCall (componentProg tree opt c).erase (moduleFrag e) r s
      (.call (.ident (baseName r) s) args o cs) args anc := by
  refine ⟨⟨moduleFrag_mem hs he, hu⟩, ⟨_, _, _, rfl, by rcases hr with rfl | rfl <;> rfl⟩, ?_⟩
  exact module_runeAt hw hs he hu (by rcases hr with rfl | rfl <;> decide) hb hm

/-- **What is reported at a call of `$state` in the module script** (store.sub.module-script-rune-callee,
    state.rune.spread, state.rune.arguments-state, state.placement.invalid), also next to a store named
    `state`: `rune_invalid_spread` exactly when an argument is a spread, `rune_invalid_arguments_length`
    exactly when there is more than one argument, `state_invalid_placement` exactly when the placement
    is not valid, and nothing else. -/
theorem module_state_diags {ds : List UDiag}
    (hok : Pkg04State02.checkTs (componentProg tree opt c) = .ok ds)
    (hs : moduleScript c = some sc) (he : e ∈ tree sc.content)
    (hu : Under (Pkg05DerivedEffects01.erase e) [] (.call (.ident "$state" s) args o cs) anc)
    (hb : Unbound (componentProg tree opt c).erase s)
    (hm : (componentProg tree opt c).erase.runes = true) (k : UCode) :
    ⟨k, s⟩ ∈ ds ↔
      (k = .base .rune_invalid_spread ∧ ∃ a ∈ args, isSpreadArg a = true) ∨
      (k = .base .rune_invalid_arguments_length ∧ 1 < args.length) ∨
      (k = .base .state_invalid_placement ∧
        ¬ValidStatePlacement (.call (.ident "$state" s) args o cs) anc) := by
  have hw := (Pkg04State02.ok_of_check hok).1
  have hc := module_stateCall hw hs he hu hb hm
  obtain ⟨par, hp, hd⟩ := hc.diags hok
  rw [hd, ← hp.1]
  refine or_congr Iff.rfl (or_congr (and_congr_right fun _ => ?_) ?_)
  · simp [Ctx.argsAllowed]
  · constructor
    · rintro ⟨k', rfl, h⟩
      unfold modPlacement at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hv; cases h; exact ⟨rfl, by simpa using hv⟩
    · rintro ⟨rfl, hv⟩
      refine ⟨_, rfl, ?_⟩
      unfold modPlacement
      dsimp only
      split
      · rename_i h; exact absurd h (by simpa using hv)
      · rfl

/-- **The same for `$derived` and `$effect`** (derived.arguments, effect.arguments,
    derived.placement.invalid, effect.placement). -/
theorem module_derived_diags {ds : List UDiag} {r : Rune} (hr : r = .derived ∨ r = .effect)
    (hok : checkTs (componentProg tree opt c) = .ok ds)
    (hs : moduleScript c = some sc) (he : e ∈ tree sc.content)
    (hu : Under (Pkg05DerivedEffects01.erase e) [] (.call (.ident (baseName r) s) args o cs) anc)
    (hb : Unbound (componentProg tree opt c).erase s)
    (hm : (componentProg tree opt c).erase.runes = true) :
    (⟨.base .rune_invalid_arguments_length, s⟩ ∈ ds ↔ args.length ≠ 1) ∧
    (r = .derived → (⟨.base .state_invalid_placement, s⟩ ∈ ds ↔
      ¬ValidStatePlacement (.call (.ident (baseName r) s) args o cs) anc)) ∧
    (r = .effect → (⟨.base .effect_invalid_placement, s⟩ ∈ ds ↔ ¬InExprStmt anc)) := by
  have hw := (ok_of_check hok).1
  have hc := module_runeCall hr hw hs he hu hb hm
  exact ⟨arguments_iff hok hc, fun h => derived_placement_iff hok hc (.inl h),
    fun h => effect_placement_iff hok hc (.inl h)⟩

/-- **"`let count = $state(0);` in the module script declares a state variable"**
    (store.sub.module-script-rune-callee, sec-state-variables): in runes mode, for a call of `$state` in a
    statement of the module script, a declarator with this call as its initializer is one of a state
    variable with the arguments of the call, for the rules of state variables (`Source.stateInit`,
    package 04-state-03). -/
theorem module_state_variable (hw : (Pkg04State03.componentSource tree opt c).prog.ok = true)
    (hs : moduleScript c = some sc) (he : e ∈ tree sc.content)
    (hu : Under e [] (.call (.ident "$state" s) args o cs) anc)
    (hb : Unbound (Pkg04State03.componentSource tree opt c).prog s)
    (hm : (Pkg04State03.componentSource tree opt c).runes = true) :
    (Pkg04State03.componentSource tree opt c).stateInit [.call (.ident "$state" s) args o cs] =
      some (false, args) := by
  have hmem : (⟨e, .stmt, .moduleScript, ctxOf moduleTop [moduleScope]⟩ : Frag) ∈
      (Pkg04State03.componentSource tree opt c).prog.frags := by
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    unfold moduleFrags
    rw [hs]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hm' : (Pkg04State03.componentSource tree opt c).prog.runes = true := by
    rw [← source_runes rfl rfl]; exact hm
  have h := calleeRune hw ⟨hmem, hu⟩ (by decide) hb hm' rfl rfl instance_not_module
  simp only [Pkg04State03.Source.stateInit, Pkg04State03.stateCallee, Option.bind_some, h, ↓reduceIte]

end

end SvelteStatic.Pkg03Scoping10
