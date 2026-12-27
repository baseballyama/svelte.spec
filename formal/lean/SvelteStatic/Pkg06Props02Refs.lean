/-
  Annex D.5 (SvelteStatic), package 06-props-02: which calls are the calls of `Call06`, with `$inspect`
  and `$inspect().with`.

  `Call06` needs the base name to be accepted by `PEnv.rune`. Package 06-props-01 discharges that
  condition for the callees of `Callee` (`moduleRuneCall_iff`, `componentRuneCall`), which do not
  include `$inspect(...)` and `$inspect(...).with(...)`. Here it is discharged for every callee of
  `Callee06`: the scope analysis records a reference at the callee of every call of an identifier
  (`walk_records_ident`), so in a Svelte module the call is a rune call exactly when no scope that its
  path crosses declares the base name (`moduleCall06_iff`), and in a component when the base name
  resolves to no binding (`componentCall06`). The trees have to be `Shaped`, which the command
  `check-rune-calls` evaluates on every input.
-/
import SvelteStatic.Pkg06Props02Reqs

namespace SvelteStatic.Pkg06Props02

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg06Props01 SvelteStatic.Rows

/-- **The analysis records the callee of every call of an identifier** (sec-identifier-resolution), as
    `walk_records` for any name. -/
theorem walk_records_ident (e : Es) : ∀ (m : Es.Mode) (c : Es.Ctx), ModeOk m e → Shaped [e] →
    ∀ {n : String} {s : Span} {args : List Es} {o : Bool} {sp : Span} {q : List PathStep},
      At [e] (.call (.ident n s) args o sp) q →
      ∃ x ∈ refs (walk m c e), x.name = n ∧ x.sp = s := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro m c hm hs n s args o sp q hat
    have sub : ∀ {y}, y ∈ Unified.children e → Shaped [y] := by
      intro y hy x p hx
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
      exact hs x _ (at_down hi hx)
    rcases at_top hat with ⟨rfl, -⟩ | ⟨i, y, q', hy, hat', -⟩
    · have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
      have : ∃ x ∈ refs (walk .expr c (.ident n s)), x.name = n ∧ x.sp = s :=
        ⟨_, List.mem_singleton_self _, rfl, rfl⟩
      obtain ⟨x, hx, h⟩ := this
      refine ⟨x, ?_, h⟩
      cases m <;> first
        | exact absurd rfl (hd _ _)
        | (simp only [walk, refs_append, List.mem_append]; exact .inl hx)
    · have hym := List.mem_of_getElem? hy
      have hsz := sizeOf_lt_of_mem_children hym
      by_cases hv : ∃ k ds sp, e = .varDecl k ds sp
      · obtain ⟨k, ds, vsp, rfl⟩ := hv
        have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
        have hw : refs (walk m c (.varDecl k ds vsp)) = refs (walkDecls k c ds) := by
          cases m <;> first
            | exact absurd rfl (hd _ _)
            | rfl
        rw [hw]
        rcases refs_walkDecls (k := k) (c := c) hym with h | ⟨t, i', dsp, rfl, h⟩
        · obtain ⟨x, hx, h'⟩ := ih y hsz .expr c (modeOk_expr _) (sub hym) hat'
          exact ⟨x, h x hx, h'⟩
        · rcases at_top hat' with ⟨h1, -⟩ | ⟨j, z, q'', hz, hat'', -⟩
          · cases h1
          · have hzm := List.mem_of_getElem? hz
            have hsz' := sizeOf_lt_of_mem_children hzm
            have hsub : Shaped [z] := fun x p hx => sub hym x _ (at_down hz hx)
            have ht : isBindingPat t = true :=
              sub hym (.declarator t i' dsp) [] (.root (List.mem_singleton_self _))
            rcases List.mem_cons.mp hzm with rfl | hzi
            · obtain ⟨x, hx, h'⟩ := ih z (Nat.lt_trans hsz' hsz) (.decl (Es.varForm k) i') c
                (modeOk_of ht) hsub hat''
              exact ⟨x, h x (.inl hx), h'⟩
            · obtain ⟨x, hx, h'⟩ := ih z (Nat.lt_trans hsz' hsz) .expr c (modeOk_expr _) hsub hat''
              exact ⟨x, h x (.inr (refs_walkList hzi hx)), h'⟩
      · have hn := hs e [] (.root (List.mem_singleton_self _))
        by_cases hx : ∃ ls sp, e = .exportNamed ls sp
        · exfalso
          obtain ⟨ls, lsp, rfl⟩ := hx
          have hid := List.all_eq_true.mp hn y hym
          cases y <;> simp [isIdent] at hid
          rcases at_top hat' with ⟨h1, -⟩ | ⟨j, z, _, hz, _⟩
          · cases h1
          · simp [Unified.children] at hz
        · obtain ⟨m', c', hm', h⟩ := contains_child (m := m) (c := c) hm hn
            (fun k ds sp h => hv ⟨k, ds, sp, h⟩) (fun ls sp h => hx ⟨ls, sp, h⟩) hym
          obtain ⟨x, hx, h'⟩ := ih y hsz m' c' hm' (sub hym) hat'
          exact ⟨x, h x hx, h'⟩

/-- The analysis of the statements of a script or a module, or of a template expression, records the
    base name of every call whose callee names a rune of chapter 06. -/
theorem analyze_records06 {roots : List Es} (hs : Shaped roots) {f : Es} {args : List Es} {o : Bool}
    {sp : Span} {q : List PathStep} (hat : At roots (.call f args o sp) q) {r : Rune} {n : String}
    {s : Span} (hc : Callee06 f r n s) : ∃ x ∈ refs (analyze roots), x.name = n ∧ x.sp = s := by
  have key : ∀ {n : String} {s : Span} {args : List Es} {o : Bool} {sp : Span} {q : List PathStep},
      At roots (.call (.ident n s) args o sp) q →
      ∃ x ∈ refs (analyze roots), x.name = n ∧ x.sp = s := by
    intro n s args o sp q hat
    obtain ⟨t, ht, hat⟩ := at_single hat
    obtain ⟨x, hx, h⟩ := walk_records_ident t .expr Es.Ctx.root (modeOk_expr _)
      (fun y p hy => hs y p (at_mono (fun z hz => by rw [List.mem_singleton.mp hz]; exact ht) hy)) hat
    exact ⟨x, refs_walkList ht hx, h⟩
  cases hc with
  | base hc => exact analyze_records hs hat hc
  | inspect => exact key hat
  | inspectWith => exact key (.kid (.kid hat (i := 0) rfl) (i := 0) rfl)

/-- The steps from a callee to its base name cross no scope. -/
theorem chainOf_inner {f : Es} {r : Rune} {n : String} {s : Span} (hc : Callee06 f r n s)
    (args : List Es) (o : Bool) (sp : Span) (path : List PathStep) :
    chainOf (inner f ++ ⟨.call f args o sp, 0⟩ :: path) = chainOf path := by
  cases hc with
  | base hc => cases hc <;> rfl
  | inspect | inspectWith => rfl

/-- **Which calls of a Svelte module are rune calls of chapter 06** (sec-rune-references,
    source.module.runes), on the trees alone and for all seven runes, `$inspect(...)` and
    `$inspect(...).with(...)` included: a call whose callee names the rune is one exactly when no scope
    that its path crosses, nor the scope of the module, declares the base name. -/
theorem moduleCall06_iff {m : ModuleInput} {side : SideTable} (hwf : TreesWF [⟨m.roots, m.span⟩])
    (hs : Shaped m.roots) {f : Es} {args : List Es} {o : Bool} {sp : Span} {path : List PathStep}
    (hat : At m.roots (.call f args o sp) path) {r : Rune} {n : String} {s : Span}
    (hc : Callee06 f r n s) :
    Call06 (Pkg06Props01.moduleEnv m.roots side) (moduleGroup m) r s args path ↔
      resolveIn (Es.decls (analyze m.roots)) (chainOf path ++ [outerScope]) n = none := by
  have hwf' : TreesWF (toGroups [moduleGroup m]) := hwf
  have hmem : moduleGroup m ∈ [moduleGroup m] := List.mem_singleton_self _
  have hi := ident_at hat hc
  have chain : ∀ x ∈ refs (analyze m.roots), x.sp = s →
      x.ctx.chain = chainOf path ++ [outerScope] := by
    intro x hx hxs
    obtain ⟨q', hi', hch⟩ := analyze_chain _ _ hx
    rw [hxs] at hi'
    obtain ⟨-, -, rfl⟩ := ident_unique hwf' hmem hmem (g := moduleGroup m) (g' := moduleGroup m) hi hi'
    rw [hch, chainOf_inner hc]
  have rune_iff : (Pkg06Props01.moduleEnv m.roots side).rune n s = true ↔
      ∃ x ∈ refs (analyze m.roots), x.name = n ∧ x.sp = s ∧
        x.resolved (Es.decls (analyze m.roots)) = none := by
    simp [Pkg06Props01.moduleEnv, List.any_eq_true, and_assoc]
  constructor
  · rintro ⟨f', o', sp', hat', n', hc', hr⟩
    obtain ⟨-, hn, -⟩ := ident_unique hwf' hmem hmem (g := moduleGroup m) (g' := moduleGroup m) hi
      (ident_at hat' hc')
    subst hn
    obtain ⟨x, hx, hxn, hxs, hres⟩ := rune_iff.mp hr
    rw [Ref.resolved, chain x hx hxs, hxn] at hres
    exact hres
  · intro h
    obtain ⟨x, hx, hxn, hxs⟩ := analyze_records06 hs hat hc
    exact ⟨_, _, _, hat, _, hc, rune_iff.mpr ⟨x, hx, hxn, hxs, by
      rw [Ref.resolved, chain x hx hxs, hxn]; exact h⟩⟩

/-- **Which calls of a component are rune calls of chapter 06** (sec-rune-references), for all seven
    runes: in runes mode, a call whose callee names the rune is one when a fragment `f` of the component
    contains its name, no declaration of the fragment is visible there, the base name resolves to
    nothing in the scope chain of the fragment (for the module script, with the module-visible
    snippets), and it is not a store subscription. -/
theorem componentCall06 {u : UInput} {c : Component} (hm : (u.ctx c).mode = .runes)
    {g : PlacedGroup} (hs : Shaped g.roots) {fe : Es} {args : List Es} {o : Bool} {sp : Span}
    {path : List PathStep} (hat : At g.roots (.call fe args o sp) path) {r : Rune} {n : String}
    {s : Span} (hc : Callee06 fe r n s) {f : FragOcc}
    (hf : f ∈ fragOccs (uSt u.groups u.syntax u.static) c) {e : FragmentEntry} {gsp : Span}
    (he : u.syntax.fragment? f.js = some e)
    (hg : groupFor (analysed (toGroups u.groups)) e.span = some (⟨g.roots, gsp⟩, analyze g.roots))
    (hin : within f.js.span s = true)
    (hfree : ∀ x ∈ refs (analyze g.roots), x.name = n → x.sp = s →
      isFreeIn (Es.decls (analyze g.roots)) f.js.span x = true)
    (hres : resolve (if f.place = .moduleScript then
      f.env ++ [moduleSnippetFrame (u.ctx c).syn (u.ctx c).st c] else f.env) n = none)
    (hst : isStoreSubscription (u.ctx c).syn (u.ctx c).st (u.ctx c).opts c n = false) :
    Call06 (compEnv u c) g r s args path := by
  obtain ⟨x, hx, rfl, rfl⟩ := analyze_records06 hs hat hc
  have hb : Rune.baseNames.contains x.name = true := by
    generalize x.name = n at hc
    cases hc with
    | base hc => cases hc <;> decide
    | inspect | inspectWith => decide
  refine ⟨_, _, _, hat, _, hc, ?_⟩
  by_cases hp : f.place = .moduleScript
  · rw [ite_eq_left hp] at hres
    exact compEnv_rune_moduleScript u c hm hf hp he hg hx hin (hfree x hx rfl rfl) hb hres hst
  · rw [ite_eq_right hp] at hres
    exact compEnv_rune_of_analysis u c hm hf hp he hg hx hin (hfree x hx rfl rfl) hb hres hst

/-- **Only a name that resolves to no binding is that of a call of `Call06`** (state.rune.shadowed), for
    a component: the component is in runes mode, and its reference at the name of the call resolves to
    no binding and is not a store subscription, or is the callee of a call in the module script
    (store.sub.module-script-rune-callee). -/
theorem call06_unbound {u : UInput} {c : Component} {g : PlacedGroup} {r : Rune} {s : Span}
    {args : List Es} {path : List PathStep} (h : Call06 (compEnv u c) g r s args path) :
    (u.ctx c).mode = .runes ∧ ∃ x ∈ (u.ctx c).refs, x.ref.span = s ∧ x.binding = none ∧
      (x.isStoreSub (u.ctx c).syn (u.ctx c).st (u.ctx c).opts (u.ctx c).c = false ∨
        x.isModuleRuneCallee (u.ctx c).st = true) := by
  obtain ⟨_, _, _, _, n, _, hr⟩ := h
  obtain ⟨hm, x, hx, _, hs, _, hb, hst⟩ := (compEnv_rune_iff _ _ _ _).mp hr
  exact ⟨hm, x, hx, hs, hb, hst⟩

end SvelteStatic.Pkg06Props02
