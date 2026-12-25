/-
  Annex D.5 (SvelteStatic), package 04-state-02: the hypotheses of the theorems of the package from
  the syntax trees and the declared names only, and the converse directions for whole programs.

  - `stateCall_of_free`: every call that has the form of a rune call of `$state` is a `StateCall`
    when nothing declares `$state` (or, in a component, a store named `state`).
  - `site_chain`: every reference of a fragment is inside the scopes of the fragment.
  - `target_reassigns`: every target of an assignment, an update or a `bind:` directive whose name
    has one declaration in the program, in a scope around the fragment, reassigns that variable,
    at any depth of nested functions, blocks and classes ("anywhere in the module",
    state.export.reassigned).
  - `reports_export_iff`: a program gets `state_invalid_export`, at any place, if and only if one of
    its exports is a reassigned state variable.
-/
import SvelteStatic.Pkg04State02Exports

namespace SvelteStatic.Pkg04State02

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-! ## Rune calls -/

/-- **Every call that has the form of a rune call of `$state` is one** (sec-rune-references,
    sec-getrunename): in a program in runes mode that declares neither `$state` nor, in a component,
    `state`, every call whose callee is the keypath of one of the four runes, optional or not,
    wherever it occurs, is a `StateCall`. So the theorems about placements hold for all of them. -/
theorem stateCall_of_free {p : Prog} {f : Frag} {r : Rune} {s : Span} {args anc : List Es}
    {callee : Es} {o : Bool} {cs : Span} (hw : p.ok = true)
    (hocc : Occ p f (.call callee args o cs) anc) (hc : StateRuneCallee r s callee)
    (hoff : p.runesOff = false) (hfree : ∀ d ∈ p.decls, d.name ≠ "$state")
    (hstore : p.storeChain = none ∨ ∀ d ∈ p.decls, d.name ≠ "state") :
    StateCall p f r s (.call callee args o cs) args o anc := by
  refine ⟨hocc, ⟨callee, cs, rfl, hc⟩, ?_⟩
  have hsub : p.isSub "$state" = false := isSub_of_free hoff hstore
  have h1 : Occ p f callee (.call callee args o cs :: anc) :=
    ⟨hocc.1, hocc.2.trans (.kid (by simp [Es.children]) (.refl _ _))⟩
  have hid : ∃ anc', Occ p f (.ident "$state" s) anc' ∧ NotSpec anc' ∧
      ¬ BindPos (f.role.isPattern = true) (.ident "$state" s) anc' := by
    rcases hc.four with rfl | rfl | rfl | rfl <;> simp only [StateRuneCallee] at hc <;>
      first
        | (subst hc; exact ⟨_, h1, trivial, fun h => h⟩)
        | (obtain ⟨ms, rfl⟩ := hc
           exact ⟨_, ⟨h1.1, h1.2.trans (.kid (by simp [Es.children]) (.refl _ _))⟩,
             trivial, fun h => h⟩)
  obtain ⟨anc', h2, h3, h4⟩ := hid
  exact runeAt_of_free hw h2 h3 h4 (by decide) hfree hsub

/-! ## The scopes of the references -/

/-- `b` is inside the scopes of `a` (sec-scope-tree). -/
def Inside (a b : Es.Ctx) : Prop := ∃ l, b.chain = l ++ a.chain

theorem Inside.refl (a : Es.Ctx) : Inside a a := ⟨[], rfl⟩

/-- The position `q` reads a smaller tree than `e`, inside the scopes of `c`. -/
def Below (e : Es) (c : Es.Ctx) (q : Pos) : Prop := sizeOf q.e < sizeOf e ∧ Inside c q.c

theorem below_list {e : Es} {c c' : Es.Ctx} {m : SMode} {par : SParent} {es : List Es}
    (hs : sizeOf es < sizeOf e) (hc : Inside c c') :
    ∀ q ∈ listPos m par c' es, Below e c q := by
  intro q hq
  obtain ⟨y, hy, rfl⟩ := mem_listPos_iff.mp hq
  exact ⟨Nat.lt_trans (List.sizeOf_lt_of_mem hy) hs, hc⟩

theorem below_stmts {e : Es} {c c' : Es.Ctx} {ct ft : Bool} {es : List Es}
    (hs : sizeOf es < sizeOf e) (hc : Inside c c') :
    ∀ q ∈ stmtPos ct ft c' es, Below e c q := by
  intro q hq
  obtain ⟨y, f, hy, rfl, _⟩ := mem_stmtPos_iff es ft hq
  exact ⟨Nat.lt_trans (List.sizeOf_lt_of_mem hy) hs, hc⟩

theorem below_decls {e : Es} {c : Es.Ctx} {k : VarKind} {tp : Bool} {es : List Es}
    (hs : sizeOf es < sizeOf e) : ∀ q ∈ declPos k tp c es, Below e c q := by
  intro q hq
  rcases mem_declPos_iff es hq with ⟨t, i, dsp, hd, hq⟩ | ⟨y, hy, rfl⟩
  · have h1 := List.sizeOf_lt_of_mem hd
    simp only [Es.declarator.sizeOf_spec] at h1
    rcases hq with rfl | ⟨y, hy, rfl⟩
    · exact ⟨by show sizeOf t < _; omega, .refl _⟩
    · have := List.sizeOf_lt_of_mem hy
      exact ⟨by show sizeOf y < _; omega, .refl _⟩
  · exact ⟨Nat.lt_trans (List.sizeOf_lt_of_mem hy) hs, .refl _⟩

theorem inside_label (c : Es.Ctx) (d : Bool) (sp : Span) : Inside c (c.label d sp) := by
  unfold Es.Ctx.label; split
  · exact ⟨[_], rfl⟩
  · exact .refl _

/-- The walk goes to smaller trees, and only adds scopes (sec-scope-tree). -/
theorem kids_below (p : Pos) : ∀ q ∈ p.kids, Below p.e p.c q := by
  obtain ⟨m, st, par, c, e⟩ := p
  have one : ∀ {m' st' par' c' y q}, q = (⟨m', st', par', c', y⟩ : Pos) → sizeOf y < sizeOf e →
      Inside c c' → Below e c q := by
    rintro _ _ _ _ _ _ rfl h1 h2; exact ⟨h1, h2⟩
  intro q hq
  cases e <;> cases m <;> simp only [Pos.kids, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  all_goals try contradiction
  all_goals
    repeat' first
      | (rcases hq with hq | hq)
      | (split at hq)
  all_goals first
    | exact below_list (by simp; omega) (.refl _) q hq
    | exact below_list (by simp; omega) ⟨[], rfl⟩ q hq
    | exact below_list (by simp; omega) ⟨[_], rfl⟩ q hq
    | exact below_stmts (by simp; omega) ⟨[_], rfl⟩ q hq
    | exact below_decls (by simp; omega) q hq
    | exact one hq (by simp; omega) (.refl _)
    | exact one hq (by simp; omega) ⟨[_], rfl⟩
    | exact below_list (by simp; omega) ⟨[_, _], rfl⟩ q hq
    | exact below_list (by simp; omega) ⟨[_, _, _], rfl⟩ q hq
    | exact below_stmts (by simp; omega) ⟨[_, _], rfl⟩ q hq
    | exact below_stmts (by simp; omega) ⟨[_, _, _], rfl⟩ q hq
    | (refine ⟨?_, ⟨[], rfl⟩⟩; simp; omega)
    | (refine ⟨?_, ⟨[_], rfl⟩⟩; simp; omega)
    | exact below_list (c := c) (c' := c.tracked _) (by simp; omega) ⟨[], rfl⟩ q hq
    | (refine ⟨?_, inside_label ..⟩; simp; omega)

/-- Every site of a position is inside the scopes of the position. (sec-scope-tree) -/
theorem sw_inside : ∀ (n : Nat) (p : Pos), sizeOf p.e < n → ∀ r ∈ p.sw, Inside p.c r.ctx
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
      obtain ⟨h1, l, h2⟩ := kids_below p q hq
      obtain ⟨l', h3⟩ := sw_inside n q (by omega) r hr
      exact ⟨l' ++ l, by rw [h3, h2, List.append_assoc]⟩

/-- **Every reference of a fragment is inside the scopes of the fragment** (sec-scope-tree): its
    scope chain is that of the fragment, with the scopes of the functions, blocks and classes
    around the reference before it. -/
theorem site_chain {f : Frag} {r : SiteRef} (h : r ∈ f.sites) :
    ∃ l, r.ctx.chain = l ++ f.ctx.chain :=
  sw_inside _ ⟨f.role.smode, [], .other, f.ctx, f.root⟩ (Nat.lt_succ_self _) r h

/-- A name with one declaration resolves to it from every scope inside one from which it resolves
    to it (sec-resolvebinding). -/
theorem resolve_inside {ds : List Decl} {n : String} {d : Decl} {ch : List ScopeId}
    (hr : resolveIn ds ch n = some d) (hu : ∀ d' ∈ ds, d'.name = n → d' = d) :
    ∀ l, resolveIn ds (l ++ ch) n = some d
  | [] => hr
  | a :: l => by
    simp only [List.cons_append, resolveIn]
    split
    · rename_i d' hd
      have h1 := List.mem_of_find?_eq_some hd
      have h2 := List.find?_some hd
      simp only [frameOf, List.mem_filter] at h1
      rw [hu d' h1.1 (by simpa using h2)]
    · exact resolve_inside hr hu l

/-! ## The targets of assignments -/

variable {p : Prog} {f g : Frag} {n m : String} {s b : Span} {k : VarKind} {i anc anc' : List Es}
  {ds : List UDiag}

/-- An occurrence that is not a binding occurrence and not a local name of an export specifier. -/
def RefOcc (p : Prog) (f : Frag) (x : Es) (anc : List Es) : Prop :=
  Occ p f x anc ∧ NotSpec anc ∧ ¬ BindPos (f.role.isPattern = true) x anc

theorem RefOcc.kid {x y : Es} (h : RefOcc p f x anc) (hy : y ∈ Es.children x)
    (hs : NotSpec (x :: anc)) (hb : BindPos (f.role.isPattern = true) y (x :: anc) →
      BindPos (f.role.isPattern = true) x anc) : RefOcc p f y (x :: anc) :=
  ⟨⟨h.1.1, h.1.2.trans (.kid hy (.refl _ _))⟩, hs, fun h1 => h.2.2 (hb h1)⟩

mutual

/-- Every identifier of the target pattern of an assignment is a reference of the program: the
    elements of array patterns, the values of properties, rest elements and elements with a default
    value, at any depth (sec-assignments). -/
theorem bound_occ : ∀ (t : Es) (anc : List Es), RefOcc p f t anc → (n, s) ∈ boundIds t →
    ∃ anc', RefOcc p f (.ident n s) anc'
  | .ident n' s', anc, h, hn => by
    simp only [boundIds, List.mem_singleton, Prod.mk.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact ⟨anc, h⟩
  | .objectPat ps sp, anc, h, hn =>
    boundL_occ ps (.objectPat ps sp :: anc) (fun y hy => h.kid (by simpa [Es.children] using hy)
      trivial (by simp only [BindPos]; exact id)) (by simpa [boundIds] using hn)
  | .arrayPat ps sp, anc, h, hn =>
    boundL_occ ps (.arrayPat ps sp :: anc) (fun y hy => h.kid (by simpa [Es.children] using hy)
      trivial (by simp only [BindPos]; exact id)) (by simpa [boundIds] using hn)
  | .property ke v sp, anc, h, hn =>
    bound_occ v (.property ke v sp :: anc) (h.kid (by simp [Es.children]) trivial
      (by simp only [BindPos]; exact fun h => h.2)) (by simpa [boundIds] using hn)
  | .defaultVal t v sp, anc, h, hn =>
    bound_occ t (.defaultVal t v sp :: anc) (h.kid (by simp [Es.children]) trivial
      (by simp only [BindPos]; exact fun h => h.2)) (by simpa [boundIds] using hn)
  | .rest a sp, anc, h, hn =>
    bound_occ a (.rest a sp :: anc) (h.kid (by simp [Es.children]) trivial
      (by simp only [BindPos]; exact id)) (by simpa [boundIds] using hn)
  | .leaf .., _, _, hn | .lit .., _, _, hn | .importDecl .., _, _, hn | .exportNamed .., _, _, hn
  | .node .., _, _, hn | .call .., _, _, hn | .new .., _, _, hn | .member .., _, _, hn
  | .assign .., _, _, hn | .update .., _, _, hn | .await .., _, _, hn | .func .., _, _, hn
  | .cls .., _, _, hn | .field .., _, _, hn | .method .., _, _, hn | .staticBlock .., _, _, hn
  | .varDecl .., _, _, hn | .declarator .., _, _, hn | .block .., _, _, hn | .forStmt .., _, _, hn
  | .forInOf .., _, _, hn | .catchClause .., _, _, hn | .switchStmt .., _, _, hn
  | .labeled .., _, _, hn => by simp [boundIds] at hn

/-- `bound_occ` for the elements of a pattern. (sec-assignments) -/
theorem boundL_occ : ∀ (es : List Es) (anc : List Es), (∀ y ∈ es, RefOcc p f y anc) →
    (n, s) ∈ boundIdsL es → ∃ anc', RefOcc p f (.ident n s) anc'
  | [], _, _, hn => by simp [boundIdsL] at hn
  | e :: es, anc, h, hn => by
    simp only [boundIdsL, List.mem_append] at hn
    rcases hn with hn | hn
    · exact bound_occ e anc (h e (List.mem_cons_self ..)) hn
    · exact boundL_occ es anc (fun y hy => h y (List.mem_cons_of_mem _ hy)) hn

end

/-- `n` at `s` is a target (`Target`) of the fragment `f`. -/
def TargetIn (p : Prog) (f : Frag) (n : String) (s : Span) : Prop :=
  (∃ x anc t, Occ p f x anc ∧ (n, s) ∈ boundIds t ∧
    ((∃ op v sp, x = .assign op t v sp) ∨ ∃ sp, x = .update t sp)) ∨
  (f ∈ p.frags ∧ f.role = .bind ∧ f.root = .ident n s)

theorem target_iff : Target p n s ↔ ∃ f, TargetIn p f n s := by
  constructor
  · rintro (⟨f, x, anc, t, h⟩ | ⟨f, h1, h2, h3⟩)
    · exact ⟨f, .inl ⟨x, anc, t, h⟩⟩
    · exact ⟨f, .inr ⟨h1, h2, h3⟩⟩
  · rintro ⟨f, ⟨x, anc, t, h⟩ | ⟨h1, h2, h3⟩⟩
    · exact .inl ⟨f, x, anc, t, h⟩
    · exact .inr ⟨f, h1, h2, h3⟩

/-- **Every target is a reference of the program** (sec-identifier-resolution): with its name and
    span, in its fragment. -/
theorem target_site (hw : p.ok = true) (h : TargetIn p f n s) :
    ∃ r ∈ f.sites, f ∈ p.frags ∧ r.name = n ∧ r.sp = s := by
  rcases h with ⟨x, anc, t, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hc : t ∈ Es.children x := by
      rcases h3 with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Es.children]
    have ht : RefOcc p f t (x :: anc) := by
      refine ⟨⟨h1.1, h1.2.trans (.kid hc (.refl _ _))⟩, ?_, ?_⟩ <;>
        rcases h3 with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [NotSpec, BindPos]
    obtain ⟨anc', ho, hn, hb⟩ := bound_occ t _ ht h2
    obtain ⟨Q, hQ, hs, hi⟩ := reach hw ho (.inl hn)
    cases Q with
    | decl k c e => obtain ⟨_, _, _, h1⟩ := hi.2.2.2; simp_all [PPos.e]
    | node m st par c e =>
      simp only [PPos.e] at hQ
      subst hQ
      have hm : m ≠ .decl := fun h => hb (hi.2.2.1 h)
      exact ⟨⟨n, s, c, st, par⟩, hs (by
        cases m <;> first | exact absurd rfl hm | simp [PPos.sites, sw]), h1.1, rfl, rfl⟩
  · exact ⟨⟨n, s, f.ctx, [], .other⟩, by simp [Frag.sites, h2, h3, sw, Role.smode], h1, rfl, rfl⟩

/-- **[state.export.reassigned]**, "anywhere", from the syntax tree only: a target of an assignment
    expression, of an update expression or of a `bind:` directive with the name of the variable
    `d`, at any depth of functions, blocks and classes of a fragment from which the name resolves to
    `d`, reassigns `d`, when `d` is the only declaration of its name in the program (so that no
    inner declaration can capture the name). -/
theorem target_reassigns (hw : p.ok = true) (ht : TargetIn p f n s) {d : Decl}
    (hr : resolveIn p.decls f.ctx.chain n = some d) (hu : ∀ d' ∈ p.decls, d'.name = n → d' = d) :
    Reassigned p d.sp := by
  obtain ⟨r, h1, h2, h3, h4⟩ := target_site hw ht
  obtain ⟨l, hl⟩ := site_chain h1
  exact ⟨n, s, target_iff.mpr ⟨f, ht⟩, r, mem_sites.mpr ⟨f, h2, h1⟩, h4, d,
    by rw [Prog.resolve, h3, hl]; exact resolve_inside hr hu l, rfl⟩

theorem resolveIn_name {ds : List Decl} {d : Decl} : ∀ {ch : List ScopeId},
    resolveIn ds ch n = some d → d.name = n
  | [], h => by cases h
  | a :: l, h => by
    simp only [resolveIn] at h
    split at h
    · rename_i hd
      cases h
      simpa using List.find?_some hd
    · exact resolveIn_name h

/-- **[state.export.not-reassigned]** from the syntax tree only: a variable is not reassigned when no
    assignment expression, update expression or `bind:` directive of the program has its name as a
    target; whatever else the program does with it (reads, calls, assignments to its properties). -/
theorem not_reassigned_of_no_target (hw : p.ok = true) {d : Decl} (hd : d ∈ p.decls)
    (hn : ∀ s, ¬ Target p d.name s) : ¬ Reassigned p d.sp := by
  rintro ⟨n, s, ht, r, hr, hs, d', hd', he⟩
  obtain ⟨f, hf⟩ := target_iff.mp ht
  obtain ⟨r', h1, h2, h3, h4⟩ := target_site hw hf
  obtain rfl := site_unique hw (mem_sites.mpr ⟨f, h2, h1⟩) hr (by rw [h4, hs])
  obtain rfl := decl_unique hw (resolveIn_mem hd') hd he
  have := resolveIn_name hd'
  rw [h3] at this
  exact hn s (this ▸ ht)

/-- **[state.export.reassigned], [state.export.not-reassigned]** in a Svelte module, for a variable
    `d` of the module scope whose name has one declaration: it is reassigned if and only if some
    target anywhere in the module has its name. -/
theorem module_reassigned_iff {roots : List Es} (hw : (moduleProg roots).erase.ok = true) {d : Decl}
    (hr : resolveIn (moduleProg roots).erase.decls [outerScope] n = some d)
    (hu : ∀ d' ∈ (moduleProg roots).erase.decls, d'.name = n → d' = d) :
    Reassigned (moduleProg roots).erase d.sp ↔ ∃ s, Target (moduleProg roots).erase n s := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact not_reassigned_of_no_target hw (resolveIn_mem hr)
      (by rw [resolveIn_name hr]; exact fun s hs => hn ⟨s, hs⟩) h
  · rintro ⟨s, h⟩
    obtain ⟨f, hf⟩ := target_iff.mp h
    obtain ⟨_, _, h2, _⟩ := target_site hw hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h2
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hg
    exact target_reassigns hw hf hr hu

/-! ## Whole programs -/

/-- No early error of a rune call is `state_invalid_export`. (sec-runes-early-errors) -/
theorem keypath_not_export : ∀ (st : List RefStep) (par : SParent) (n : String),
    Code.state_invalid_export ∉ modKeypathCodes par n st
  | [], _, _ => by simp [modKeypathCodes]
  | .computed :: _, _, _ => by simp [modKeypathCodes]
  | .member k :: rest, par, n => by
    simp only [modKeypathCodes]
    split
    · exact keypath_not_export rest par _
    · repeat' split
      all_goals simp
  | .callee spr o i :: rest, par, n => by
    have hp : ∀ (r : Rune) (q : SParent), modPlacement r q ≠ some .state_invalid_export := by
      intro r q
      unfold modPlacement
      split <;> repeat' split
      all_goals simp
    simp only [modKeypathCodes, modCallCodes]
    intro h
    repeat' split at h
    all_goals simp_all

theorem not_export_code (h : ⟨.base .state_invalid_export, s⟩ ∈ p.runeDiags) : False := by
  obtain ⟨r, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · obtain ⟨c, hc, he⟩ := List.mem_map.mp h
    simp only [UDiag.mk.injEq, UCode.base.injEq] at he
    exact keypath_not_export _ _ _ (he.1 ▸ hc)
  · cases h

theorem not_export_code' (h : ⟨.base .state_invalid_export, s⟩ ∈ stateDiags p) : False := by
  obtain ⟨r, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · obtain ⟨c, hc, he⟩ := List.mem_map.mp h
    simp only [UDiag.mk.injEq, UCode.base.injEq] at he
    exact keypath_not_export _ _ _ (he.1 ▸ hc)
  · cases h

/-- **[state.export.reassigned]**, **[state.export.instance-script]**, for the whole program:
    `state_invalid_export` is reported somewhere, at the span `s`, if and only if `s` is an exported
    name (`Prog.exports`) whose declaration is that of a state variable that is reassigned. No
    other program gets the error: neither for an export specifier of an instance script, which is
    not in `Prog.exports` (`instance_specifier_accepted`), nor for a variable that is not exported. -/
theorem reports_export_iff (hok : check p = .ok ds) : ⟨.base .state_invalid_export, s⟩ ∈ ds ↔
    ∃ d, (s, some d) ∈ p.exports ∧ IsStateCall p d.init ∧ Reassigned p d.sp := by
  constructor
  · intro h
    obtain ⟨hw, _, rfl⟩ := ok_of_check hok
    have : ⟨.base .state_invalid_export, s⟩ ∈ exportDiags p := by
      rcases mem_diags.mp h with h | h | h
      · exfalso
        rw [Pkg05DerivedEffects01.mem_diags, mem_constDiags, mem_bindDiags,
          Pkg05DerivedEffects01.mem_exportDiags, mem_warnDiags] at h
        rcases h with h | h | h | (h | h) | h
        · exact not_export_code h
        all_goals cases h.1
      · exact (not_export_code' h).elim
      · exact h
    obtain ⟨_, d, h1, h2, h3⟩ := mem_exportDiags.mp this
    exact ⟨d, h1, isStateInit_iff.mp h2, (isReassigned_iff hw).mp h3⟩
  · rintro ⟨d, h1, h2⟩
    exact (export_iff hok h1).mpr h2

end SvelteStatic.Pkg04State02
