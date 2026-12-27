/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-17: `let:` directives work in runes mode
  (legacy.let.runes-mode).

  * `mark_mode`, `place_mode`, `content_mode`: the scopes of the template of a component, and of the slot content
    that is written in it, have the mode of this component;
  * `let_signal`: what the derived of a directive does in the two modes; `let_mode`: these together, for a directive
    anywhere in the template of a component;
  * `runs_let_default`, `runs_let_rename`, `runs_let_destructure`, `runs_let_named_element`,
    `runs_let_named_fragment`, `runs_let_slotted_component`, `runs_let_children_invalid`: the requirements of
    `let:` directives, in every state that the implementation with signals reaches, in both modes;
  * `runs_step`: a flush of it throws only where the evaluation of the content throws.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy17Sound
import SvelteRender.Pkg91AnnexBLegacy12Interop

namespace SvelteRender.Pkg91AnnexBLegacy17

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Bnd Env Res eval lift envLook bndVal envCells bndCells)
open Pkg91AnnexBLegacy12

section
variable {V : Type} {O : Ops V} {E : Eqs V} {P : List (Comp V)}

/-! ## The mode of a scope -/

theorem runes_lookup {α : Type} (x : String) : ∀ l : List (String × α),
    (l.map (·.1)).contains x = (List.lookup x l).isSome
  | [] => rfl
  | (y, b) :: l => by
    have := runes_lookup x l
    simp only [List.map_cons, List.contains_cons, List.lookup_cons, this]
    cases x == y <;> simp

theorem runesScope_lookup (env : Sco V) : runesScope (vals env) = (List.lookup runesMark env).isSome := by
  rw [← runes_lookup, runesScope, names_vals]

theorem runesScope_skip {a b : Sco V} (h : runesMark ∉ a.map (·.1)) :
    runesScope (vals (a ++ b)) = runesScope (vals b) := by
  rw [runesScope_lookup, runesScope_lookup, lookup_skip h]

theorem snipBds_mem {env : Sco V} {up : Up V} {x : String} {ps : List (Pat V)} {b : List (Nd V)} :
    ∀ {ns : List (Nd V)}, .snippet x ps b ∈ ns → x ∈ (snipBds env up ns).map (·.1)
  | nd :: r, h => by
    rcases List.mem_cons.1 h with h | h
    · subst h; simp [snipBds]
    · have := snipBds_mem (env := env) (up := up) h
      cases nd <;> simp only [snipBds, List.map_cons, List.mem_cons, this, or_true]

/-- **The mode of a component.** The scope of the template of an instance has the mode of its component, if no
    declaration of the component has the reserved name `$$runes`. -/
theorem mark_mode {C : Comp V} (h1 : runesMark ∉ hides C) (h2 : runesMark ∉ C.props) (own : Own) (sc : Sc V)
    (attrs : List (Attr V)) (lets : List (Let V)) (kids : List (Nd V)) :
    runesScope (vals (childSc O (mark C) own sc attrs lets kids).env) = C.runes := by
  cases hr : C.runes with
  | true =>
    have : runesMark ∈ (childSc O (mark C) own sc attrs lets kids).env.map (·.1) := by
      simp only [childSc, List.map_append]
      refine List.mem_append_left _ (snipBds_mem (ps := []) (b := []) ?_)
      simp [mark, hr]
    simpa [runesScope, names_vals] using this
  | false =>
    have e : mark C = C := by simp [mark, hr]
    rw [e, runesScope_lookup, child_lookup h1, baseEnv,
      lookup_skip (by simpa [List.map_map, Function.comp_def] using h2)]
    rfl

/-- Every place of a template, at any depth, has the mode of the template. -/
theorem place_mode {σ : List V} {path : List (Nat × Nat)} {sc sc' : Sc V} {ns ns' : List (Nd V)}
    {xs ys : List (In V)} (h : At O P σ (sees runesMark) path sc ns xs sc' ns' ys) :
    runesScope (vals sc'.env) = runesScope (vals sc.env) := by
  rw [runesScope_lookup, runesScope_lookup, at_lookup h]

theorem slotLets_declared {attrs : List (Attr V)} {lets : List (Let V)} {n y : String}
    (h : y ∉ declared lets) : y ∉ declared (slotLets attrs lets n) := by
  unfold slotLets; split
  · exact h
  · simp [declared]

/-- **The mode of slot content.** The content of a component element has the mode of the component in whose template
    it is written, whatever the mode of the component is whose slot element renders it. -/
theorem content_mode {sc sc' : Sc V} {attrs sattrs : List (Attr V)} {lets slets : List (Let V)}
    (h : runesMark ∉ declared lets) :
    runesScope (vals (parentEnv O sc attrs lets)) = runesScope (vals sc.env) ∧
      runesScope (vals (slotSc O sc attrs lets sc' sattrs slets).env) = runesScope (vals sc.env) := by
  have h1 : runesScope (vals (parentEnv O sc attrs lets)) = runesScope (vals sc.env) := by
    simp only [parentEnv, compSc]
    split
    · exact runesScope_skip (by rw [names_ofVals, bindLets_names]; exact h)
    · exact runesScope_skip (by rw [names_ofVals, bindLets_names]; simp [declared])
  refine ⟨h1, ?_⟩
  rw [← h1]
  exact runesScope_skip (by rw [names_ofVals, bindLets_names]; exact slotLets_declared h)

/-! ## The signal of a directive -/

section
variable {σ0 σ1 : List V} {W : List Nat}

theorem envCh_skip {x : String} : ∀ {a b : Env V}, x ∉ a.map (·.1) →
    envCh O E σ0 σ1 W (a ++ b) x = envCh O E σ0 σ1 W b x
  | [], _, _ => rfl
  | (y, c) :: a, b, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hy : ¬ y = x := fun e => h.1 e.symm
    simp only [List.cons_append, envCh, ite_eq_right hy]
    exact envCh_skip h.2

/-- **The signal of a directive** `let:n={y}`, for the effects of the content in the two modes: `y` has changed if
    something that the slot prop `n` read has changed, and the values of the slot prop before and after are not
    equal: by StrictEquals if the directive is in a component in runes mode, and by SafeEquals, for which every
    object is another one, in legacy mode. (A state proxy whose properties changed counts as changed.) -/
theorem let_signal {sattrs : List (Attr V)} {senv env : Env V} {n y : String} (hy : y ≠ "") :
    ∀ {lets : List (Let V)} (rest : Env V), (n, .id y) ∈ lets → (declared lets).Nodup →
    envCh O E σ0 σ1 W (bindLets O (some (sattrs, senv)) env lets ++ rest) y =
      (exCh O E σ0 σ1 W senv (slotProp O sattrs n) && differs E (runesScope env)
        (valOf O σ0 senv (slotProp O sattrs n)) (valOf O σ1 senv (slotProp O sattrs n)))
  | [], _, h, _ => by cases h
  | (m, q) :: r, rest, h, hn => by
    simp only [declared, List.flatMap_cons, List.nodup_append] at hn
    simp only [bindLets, List.append_assoc]
    rcases List.mem_cons.1 h with e | h
    · cases e
      have hs : ∀ σ, (eval O.toOps σ (("", .thunk true (slotProp O sattrs n) senv) :: env)
          (select O (.id y) y)).2 = valOf O σ senv (slotProp O sattrs n) := fun σ => select_name
      have hm : runesScope (("", .thunk true (slotProp O sattrs n) senv) :: env) = runesScope env := by
        simp only [runesScope, List.map_cons, List.contains_cons]
        rw [show (runesMark == "") = false from by decide, Bool.false_or]
      have hc : rdCh (envLook O.toOps σ0 (("", .thunk true (slotProp O sattrs n) senv) :: env))
          (envCh O E σ0 σ1 W (("", .thunk true (slotProp O sattrs n) senv) :: env)) (select O (.id y) y) =
          exCh O E σ0 σ1 W senv (slotProp O sattrs n) := by
        simp only [select, rdCh, envCh, ↓reduceIte, bndCh, exCh, beq_self_eq_true, Bool.true_or, Bool.and_true,
          dest, Rd.bind]
        split <;> simp
      have hd : ∀ (b : Bnd V) (r : Env V), envCh O E σ0 σ1 W ((y, b) :: r) y = bndCh O E σ0 σ1 W false b :=
        fun b r => by rw [envCh, ite_eq_left rfl, beq_eq_false_iff_ne.2 hy]
      simp only [binds, Pat.names, List.map_cons, List.map_nil, List.cons_append]
      rw [hd, bndCh, hc, hs, hs, hm]
      simp
    · rw [envCh_skip (by
        rw [binds_names]
        exact fun hq => hn.2.2 y hq y (List.mem_flatMap.2 ⟨_, h, by simp [Pat.names]⟩) rfl)]
      exact let_signal hy rest h hn.2.1

/-- **legacy.let.runes-mode, the mode that decides.** A component element at any place of the template of the
    component `C` has a directive `let:n={y}`. Whatever component is rendered there, and whatever slot element of it
    renders the content: the scope of the content has the mode of `C`, the component in which the directive is
    written, and the signal of `y` has the equality of this mode, StrictEquals if `C` is in runes mode and SafeEquals
    if not. -/
theorem let_mode {C : Comp V} (h1 : runesMark ∉ hides C) (h2 : runesMark ∉ C.props) {own : Own} {sc0 sc : Sc V}
    {a0 attrs : List (Attr V)} {l0 lets : List (Let V)} {k0 : List (Nd V)} {path : List (Nat × Nat)}
    {ns : List (Nd V)} {xs ys : List (In V)}
    (h : At O P σ0 (sees runesMark) path (childSc O (mark C) own sc0 a0 l0 k0) (mark C).tmpl xs sc ns ys)
    (hm : runesMark ∉ declared lets) (hs : textAttr "slot" attrs = none) {n y : String} (hy : y ≠ "")
    (hl : (n, .id y) ∈ lets) (hd : (declared lets).Nodup) (sc' : Sc V) (sattrs : List (Attr V))
    (slets : List (Let V)) (hn : slotName sattrs = "default") :
    runesScope (vals (slotSc O sc attrs lets sc' sattrs slets).env) = C.runes ∧
      envCh O E σ0 σ1 W (vals (slotSc O sc attrs lets sc' sattrs slets).env) y =
        (exCh O E σ0 σ1 W (slotEnv O sc' slets) (slotProp O sattrs n) && differs E C.runes
          (valOf O σ0 (slotEnv O sc' slets) (slotProp O sattrs n))
          (valOf O σ1 (slotEnv O sc' slets) (slotProp O sattrs n))) := by
  have m := (place_mode h).trans (mark_mode (O := O) h1 h2 own sc0 a0 l0 k0)
  refine ⟨((content_mode hm).2).trans m, ?_⟩
  have e : slotLets attrs lets (slotName sattrs) = lets := ite_eq_left ⟨hn, hs⟩
  simp only [slotSc, contentSc, e, vals_append, vals_ofVals]
  rw [let_signal hy _ hl hd, (content_mode (sc' := sc') (sattrs := sattrs) (slets := slets) hm).1, m]
end

/-! ## The requirements of `let:` directives, in the implementation with signals -/

variable {props : List (Attr V)} {xs : List (In V)} {st : St V} {sc sc' : Sc V}
  {attrs sattrs a : List (Attr V)} {lets slets l : List (Let V)} {kids fb kk : List (Nd V)} {x : In V}
  {m n y : String} {p : Pat V}

/-- **legacy.let.runes-mode, legacy.let.default.** In every state that the implementation reaches, whatever the
    modes of the components are: the slot prop `n` is available as `n` at every depth of the default slot content,
    with its present value, and a name that no directive declares keeps its value. -/
theorem runs_let_default (hE : E.Lawful) (hr : Runs O P E props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x)
    (hs : textAttr "slot" attrs = none) (hn : slotName sattrs = "default") (hp : present "default" kids = true)
    (hl : (n, .id n) ∈ lets) (hd : (declared lets).Nodup) :
    ∃ id own ws, x = .node id (.slot true) own [.fr ws] ∧ view x = viewL ws ∧
      Avail O P st.cells (slotSc O sc attrs lets sc' sattrs slets) (content "default" kids) ws n
        (· = valOf O st.cells (slotEnv O sc' slets) (slotProp O sattrs n)) ∧
      ∀ z, z ∉ declared lets → Avail O P st.cells (slotSc O sc attrs lets sc' sattrs slets)
        (content "default" kids) ws z (· = look O st.cells (parentEnv O sc attrs lets) z) :=
  let_default (runs_reach hE hr) h hs hn hp hl hd

/-- **legacy.let.runes-mode, legacy.let.rename.** The same for `let:n={y}`. -/
theorem runs_let_rename (hE : E.Lawful) (hr : Runs O P E props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x)
    (hs : textAttr "slot" attrs = none) (hn : slotName sattrs = "default") (hp : present "default" kids = true)
    (hl : (n, .id y) ∈ lets) (hd : (declared lets).Nodup) :
    ∃ id own ws, x = .node id (.slot true) own [.fr ws] ∧ view x = viewL ws ∧
      Avail O P st.cells (slotSc O sc attrs lets sc' sattrs slets) (content "default" kids) ws y
        (· = valOf O st.cells (slotEnv O sc' slets) (slotProp O sattrs n)) :=
  let_rename (runs_reach hE hr) h hs hn hp hl hd

/-- **legacy.let.runes-mode, legacy.let.destructure.** The same for every name of any pattern. -/
theorem runs_let_destructure (hE : E.Lawful) (hr : Runs O P E props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x)
    (hs : textAttr "slot" attrs = none) (hn : slotName sattrs = "default") (hp : present "default" kids = true)
    (hl : (n, p) ∈ lets) (hy : y ∈ p.names) (hd : (declared lets).Nodup) :
    ∃ id own ws, x = .node id (.slot true) own [.fr ws] ∧ view x = viewL ws ∧
      Avail O P st.cells (slotSc O sc attrs lets sc' sattrs slets) (content "default" kids) ws y
        (LetRead O st.cells p (slotProp O sattrs n) (slotEnv O sc' slets) (vals (parentEnv O sc attrs lets)) y) :=
  let_destructure (runs_reach hE hr) h hs hn hp hl hy hd

/-- **legacy.let.runes-mode, legacy.let.named-slot.** An element with `slot="m"` and directives, in its attributes
    and in its content. -/
theorem runs_let_named_element (hE : E.Lawful) (hr : Runs O P E props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) {tag : String}
    {acts : List (String × Rd V V)} (hk : .el tag a l acts kk ∈ kids)
    (hs : textAttr "slot" a = some m) (hm : slotName sattrs = m) (hl : (n, p) ∈ l) (hy : y ∈ p.names)
    (hd : (declared l).Nodup) :
    ∃ (ws : List (In V)) (j : Nat) (z : In V) (as : List (String × String)) (ks : List (In V)),
      view x = viewL ws ∧ ws[j]? = some z ∧ view z = [.el tag as (viewL ks)] ∧
      evAttrs O st.cells (vals (kidSc O sc attrs lets sc' sattrs slets l).env) a = .ok as ∧
      LetRead O st.cells p (slotProp O sattrs n) (slotEnv O sc' slets)
        (vals (slotSc O sc attrs lets sc' sattrs slets).env) y
        (look O st.cells (kidSc O sc attrs lets sc' sattrs slets l).env y) ∧
      Avail O P st.cells (kidSc O sc attrs lets sc' sattrs slets l) kk ks y
        (LetRead O st.cells p (slotProp O sattrs n) (slotEnv O sc' slets)
          (vals (slotSc O sc attrs lets sc' sattrs slets).env) y) :=
  let_named_element (runs_reach hE hr) h hk hs hm hl hy hd

/-- **legacy.let.runes-mode, legacy.let.named-slot.** A `svelte:fragment` with `slot="m"` and directives. -/
theorem runs_let_named_fragment (hE : E.Lawful) (hr : Runs O P E props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x)
    (hk : .frag a l kk ∈ kids) (hs : textAttr "slot" a = some m) (hm : slotName sattrs = m)
    (hv : kk.any solid = true) (hl : (n, p) ∈ l) (hy : y ∈ p.names) (hd : (declared l).Nodup) :
    ∃ (ws : List (In V)) (j : Nat) (z : In V) (ks : List (In V)),
      view x = viewL ws ∧ ws[j]? = some z ∧ view z = viewL ks ∧
      Avail O P st.cells (kidSc O sc attrs lets sc' sattrs slets l) kk ks y
        (LetRead O st.cells p (slotProp O sattrs n) (slotEnv O sc' slets)
          (vals (slotSc O sc attrs lets sc' sattrs slets).env) y) :=
  let_named_fragment (runs_reach hE hr) h hk hs hm hv hl hy hd

/-- **legacy.let.runes-mode, legacy.let.slotted-component.** A component element with `slot="m"` and directives, in
    its attributes and in its content. -/
theorem runs_let_slotted_component (hE : E.Lawful) (hr : Runs O P E props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) {d : Nat}
    (hk : .comp d a l kk ∈ kids) (hs : textAttr "slot" a = some m) (hm : slotName sattrs = m)
    (hl : (n, p) ∈ l) (hy : y ∈ p.names) (hd : (declared l).Nodup) :
    ∃ (ws : List (In V)) (j id : Nat) (own : Own) (ks : List (In V)) (D : Comp V),
      view x = viewL ws ∧ ws[j]? = some (.node id .comp own [.fr ks]) ∧ P[d]? = some D ∧
      shL O P st.cells (childSc O D own (slotSc O sc attrs lets sc' sattrs slets) a l kk) D.tmpl ks ∧
      LetRead O st.cells p (slotProp O sattrs n) (slotEnv O sc' slets)
        (vals (slotSc O sc attrs lets sc' sattrs slets).env) y
        (look O st.cells (kidSc O sc attrs lets sc' sattrs slets l).env y) ∧
      received O (slotSc O sc attrs lets sc' sattrs slets) a l kk =
        .some [] kk (kidSc O sc attrs lets sc' sattrs slets l).env sc.up ∧
      ∀ (q : String) (v : AV V), .named q v ∈ a → q ∈ D.props → q ∉ hides D → (names a).Nodup →
        (∀ e, .spread e ∉ a) → snipNamed q kk = none →
        look O st.cells (childSc O D own (slotSc O sc attrs lets sc' sattrs slets) a l kk).env q =
          valOf O st.cells (vals (kidSc O sc attrs lets sc' sattrs slets l).env) (avRd O v) := by
  obtain ⟨ws, j, id, own, ks, D, h1, h2, h3, h4, h5, h6, h7⟩ :=
    let_slotted_component (runs_reach hE hr) h hk hs hm hl hy hd
  exact ⟨ws, j, id, own, ks, D, h1, h2, h3, h4, h5, h6, fun q v a1 a2 a3 a4 a5 a6 => (h7 q v a1 a2 a3 a4 a5 a6).1⟩

/-- **legacy.let.runes-mode, legacy.let.children-invalid.** With `let:` directives, the slot elements of the default
    slot show the content, and `children` is bound to the function that throws at every place of the template that
    does not declare the name again. -/
theorem runs_let_children_invalid (hE : E.Lawful) (hr : Runs O P E props xs st) {C : Comp V} {own : Own}
    {ks : List (In V)} (h : CompAt O P props st.cells xs sc attrs lets kids C own ks) (hi : Implicit attrs kids)
    (hl : usesLet lets kids = true) :
    (∀ (sc' : Sc V) (sattrs : List (Attr V)) (slets : List (Let V)) (fb : List (Nd V)) (x : In V),
      SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x → slotName sattrs = "default" →
      ∃ id own ws, x = .node id (.slot true) own [.fr ws] ∧ view x = viewL ws ∧
        shL O P st.cells (slotSc O sc attrs lets sc' sattrs slets) (content "default" kids) ws) ∧
    ("children" ∈ C.props → "children" ∉ hides C →
      ∀ (path : List (Nat × Nat)) (s : Sc V) (ns : List (Nd V)) (zs : List (In V)),
        At O P st.cells (sees "children") path (childSc O C own sc attrs lets kids) C.tmpl ks s ns zs →
        List.lookup "children" s.env = some .invalid) :=
  have h := let_children_invalid (runs_reach hE hr) h hi hl
  ⟨h.1, fun h1 h2 path s ns zs ha => (h.2 h1 h2 path s ns zs ha).1⟩

/-- **A flush of the implementation** throws only if the evaluation of an expression of the document throws, and
    then the same exception: from every state that it reaches, after any assignments that mutate no object in
    place, it gives the instances and the state of an evaluation of everything. -/
theorem runs_step (hE : E.Lawful) (hr : Runs O P E props xs st) (ws : List (Nat × V)) (again : Nat → Bool)
    (h : Intact O P E props xs st.cells (st.write ws).cells) (k : Nat) :
    step O P E k again Sc.top (root props) xs st ws = uL O P k Sc.top (root props) xs (st.write ws) :=
  step_same hE (runs_reach hE hr) ws again h k

mutual
theorem bndOk_of (h : ∀ a b, E.strict a b = true → a = b) (σ0 σ1 : List V) (g : Bool) :
    ∀ b : Bnd V, bndOk O E σ0 σ1 g b
  | .cell _ | .snip _ => by simp only [bndOk]
  | .thunk memo e env => by
    simp only [bndOk]; exact ⟨envOk_of h σ0 σ1 env, fun _ _ _ a b _ _ hs _ => h a b hs⟩
theorem envOk_of (h : ∀ a b, E.strict a b = true → a = b) (σ0 σ1 : List V) :
    ∀ env : List (String × Bnd V), envOk O E σ0 σ1 env
  | [] => by simp only [envOk]
  | (y, b) :: env => by simp only [envOk]; exact ⟨bndOk_of h σ0 σ1 _ b, envOk_of h σ0 σ1 env⟩
end

/-- If StrictEquals only holds for one and the same value, so without objects that are mutated, nothing is mutated
    in place. -/
theorem intact_of (h : ∀ a b, E.strict a b = true → a = b) (xs : List (In V)) (σ0 σ1 : List V) :
    Intact O P E props xs σ0 σ1 := fun _ _ _ _ _ => envOk_of h σ0 σ1 _

end

end SvelteRender.Pkg91AnnexBLegacy17
