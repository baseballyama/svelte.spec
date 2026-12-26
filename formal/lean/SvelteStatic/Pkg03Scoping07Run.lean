/-
  Annex D.5 (SvelteStatic), package 03-scoping-07: rendering, modules, instances and whole runs keep
  the invariant, and do not depend on the generated names. `run_good` and `run_same` are the results for
  a whole run.

  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg03Scoping07Eval

namespace SvelteStatic.Pkg03Scoping07

open SvelteCore
open SvelteStatic.Pkg03Scoping01 (InTemplate Opens rootScoped fragVisits_iff scopedOf)

section
variable {p : Program} {σ : St} {G : Gen}

/-! ## Places in the template -/

theorem frag_visit {u : CompUnit} {env : Env} {all : List Node}
    (h : InTemplate u.st u.comp ⟨env, all⟩) :
    ∃ v ∈ fragVisits u.st u.comp, v.env = env ∧ v.nodes = all := by
  obtain ⟨v, hv, he⟩ := (fragVisits_iff _ _ _).mpr h
  exact ⟨v, hv, congrArg (·.env) he, congrArg (·.nodes) he⟩

theorem frag_chainNames {u : CompUnit} {ctx : Ctx} {ns : List Node} (h : FragOk p σ u ctx ns) :
    ChainNames u ctx.chain := by
  obtain ⟨_, _, all, h1, _⟩ := h
  obtain ⟨v, hv, he, _⟩ := frag_visit h1
  intro n hn
  rw [← he] at hn
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨v, hv, hn⟩)))

theorem checkOk (hG : Hygienic G p) (g : Good p σ) {u : CompUnit} {ctx : Ctx} (hu : p[ctx.m]? = some u)
    (hc : ChainOk p σ ctx.m ctx.inst ctx.chain) (hn : ChainNames u ctx.chain) : scopeCheck G ctx = true :=
  genCheck_ok (env := ctx.env default) hG hu (fun a ha => (hc.mem g a ha).2.1) hn fun _ h => by cases h

/-- The site of a fragment of a node. -/
theorem frag_site {u : CompUnit} {ctx : Ctx} {ns : List Node} (h : FragOk p σ u ctx ns) {n : Node}
    (hn : n ∈ ns) {js : Js}
    (hj : ∀ anc, ∃ o ∈ nodeFrags u.st (frames ctx.chain) anc n, o.js = js ∧ o.env = frames ctx.chain) :
    SiteOk p σ (ctx.at js) := by
  obtain ⟨h1, h2, all, h3, h4⟩ := h
  obtain ⟨v, hv, he, hns⟩ := frag_visit h3
  obtain ⟨o, ho, hoj⟩ := hj v.ancestors
  refine ⟨u, h1, ⟨o, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨v, hv, List.mem_flatMap.mpr ⟨n, by rw [hns]; exact h4 n hn, by rw [he]; exact ho⟩⟩)), hoj⟩, h2⟩

/-- The site of a name of an element outside JavaScript fragments. -/
theorem name_site {u : CompUnit} {ctx : Ctx} {ns : List Node} (h : FragOk p σ u ctx ns) {e : Element}
    (hn : Node.element e ∈ ns) {n : String} {sp : Span}
    (hj : ∀ v : FragVisit, Node.element e ∈ v.nodes →
      ∃ r ∈ nameRefs v, r.occ.js = nameJs n sp ∧ r.occ.env = v.env) :
    SiteOk p σ (ctx.at (nameJs n sp)) := by
  obtain ⟨h1, h2, all, h3, h4⟩ := h
  obtain ⟨v, hv, he, hns⟩ := frag_visit h3
  obtain ⟨r, hr, hrj, hre⟩ := hj v (by rw [hns]; exact h4 _ hn)
  exact ⟨u, h1, ⟨r.occ, List.mem_append_right _ (List.mem_map.mpr
    ⟨r, List.mem_flatMap.mpr ⟨v, hv, hr⟩, rfl⟩), hrj, by rw [hre, he]; rfl⟩, h2⟩

theorem site_env {s : Site} (h : SiteOk p σ s) : EnvOk p σ ⟨s, []⟩ :=
  ⟨h, fun _ _ _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

theorem expr_names {u : CompUnit} {s : Site} (hu : p[s.m]? = some u) {e : Expr}
    (h : u.codes.expr s.js = some e) : NamesOk p s e.names := by
  intro u' hu' n hn
  rw [hu] at hu'; cases hu'
  unfold Codes.names
  rw [h]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ hn)

theorem stmt_names {u : CompUnit} {s : Site} (hu : p[s.m]? = some u) {b : Stmt}
    (h : u.codes.stmt s.js = some b) : NamesOk p s b.names := by
  intro u' hu' n hn
  rw [hu] at hu'; cases hu'
  unfold Codes.names
  rw [h]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ hn)

/-! ## Expressions of the template -/

theorem tri_evalAt (hG : Hygienic G p) (g : Good p σ) {u : CompUnit} {ctx : Ctx} {js : Js}
    (hu : p[ctx.m]? = some u) (h : SiteOk p σ (ctx.at js)) (f : Nat) :
    Tri p σ (evalAt G f u ctx js) (evalAt noGen f u ctx js) (fun v σ' => VOk p σ' v) := by
  refine .bind (.orFail (Q := fun e _ => u.codes.expr js = some e) g fun a ha => ha) fun e σ₁ g₁ e₁ he => ?_
  exact (tri_eval hG f).1 σ₁ _ e g₁ (site_env (h.mono e₁)) (expr_names (s := ctx.at js) hu he)

theorem tri_evalName (hG : Hygienic G p) (g : Good p σ) {ctx : Ctx} {n : String} {sp : Span}
    (h : SiteOk p σ (ctx.at (nameJs n sp))) :
    Tri p σ (evalName G ctx n sp) (evalName noGen ctx n sp) (fun v σ' => VOk p σ' v) := by
  refine tri_readRef hG g (site_env h) (fun u _ x hx => ?_) false
  rw [List.mem_singleton] at hx; subst hx
  exact List.mem_cons_self

theorem tri_setIdent (g : Good p σ) {a : Act} (ha : ActOk σ a) {i : Ident} {v : Value} (hv : VOk p σ v) :
    Tri p σ (setIdent a i v) (setIdent a i v) Any := by
  unfold setIdent
  cases h : a.cellAt i with
  | none => exact .fail g
  | some l =>
    unfold Act.cellAt at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨c, hc, _⟩ := ha.2 x (List.mem_of_find?_eq_some hx)
    exact tri_put g hc hv

theorem tri_defSnippets (g : Good p σ) {u : CompUnit} {ctx : Ctx} {ns : List Node}
    (h : FragOk p σ u ctx ns) {a : Act} (ha : ActOk σ a) :
    Tri p σ (defSnippets ctx a ns) (defSnippets ctx a ns) Any := by
  refine .forEach g fun n hn σ' g' e => ?_
  cases n with
  | snippetBlock b => exact tri_setIdent g' (ha.mono e) ⟨u, ns, h.mono e, hn⟩
  | _ => exact .pure g' trivial

theorem tri_runTags (hG : Hygienic G p) (g : Good p σ) {u : CompUnit} {ctx : Ctx} {ns : List Node}
    (h : FragOk p σ u ctx ns) {a : Act} (ha : ActOk σ a) (f : Nat) (fresh : Bool) :
    Tri p σ (runTags G f u ctx a fresh ns) (runTags noGen f u ctx a fresh ns) Any := by
  refine .forEach g fun n hn σ' g' e => ?_
  cases n with
  | constTag t =>
    simp only
    split
    · refine .bind (tri_evalAt hG g' h.1 (frag_site (h.mono e) hn fun anc =>
        ⟨⟨t.init, frames ctx.chain, .template, .constInit, anc⟩, ?_, rfl, rfl⟩) f) fun v σ₂ g₂ e₂ hv => ?_
      · simp [nodeFrags]
      · exact tri_setIdent g₂ ((ha.mono e).mono e₂) hv
    · exact .fail g'
  | declarationTag t =>
    refine .ite (fun _ => ?_) (fun _ => .pure g' trivial)
    have hs := frag_site (js := t.declaration) (h.mono e) hn fun anc =>
      ⟨⟨t.declaration, frames ctx.chain, .template, .declaration, anc⟩, by simp [nodeFrags], rfl, rfl⟩
    refine .bind (.orFail (Q := fun b _ => u.codes.stmt t.declaration = some b) g' fun a ha => ha)
      fun b σ₂ g₂ e₂ hb => ?_
    exact .bind ((tri_eval hG f).2.1 σ₂ _ b g₂ (site_env (hs.mono e₂)) (stmt_names (s := ctx.at _) h.1 hb))
      fun _ σ₃ g₃ _ _ => .pure g₃ trivial
  | _ => exact .pure g' trivial

theorem tri_chunks (hG : Hygienic G p) {u : CompUnit} {ctx : Ctx} (hu : p[ctx.m]? = some u) (f : Nat) :
    ∀ {cs : List Chunk} {σ : St}, Good p σ →
      (∀ e sp, Chunk.expression e sp ∈ cs → SiteOk p σ (ctx.at e)) →
      Tri p σ (chunksText G f u ctx cs) (chunksText noGen f u ctx cs) Any
  | [], _, g, _ => .pure g trivial
  | c :: cs, σ, g, h => by
    have h1 : Tri p σ (chunkText G f u ctx c) (chunkText noGen f u ctx c) Any := by
      cases c with
      | text => exact .pure g trivial
      | expression e sp =>
        exact .bind (tri_evalAt hG g hu (h e sp List.mem_cons_self) f) fun v σ₁ g₁ _ _ =>
          .orFail g₁ fun _ _ => trivial
    refine .bind h1 fun _ σ₁ g₁ e₁ _ => ?_
    exact .bind (tri_chunks hG hu f g₁ fun e sp he => (h e sp (List.mem_cons_of_mem _ he)).mono e₁)
      fun _ σ₂ g₂ _ _ => .pure g₂ trivial

theorem tri_addHandler (g : Good p σ) {s : Site} (h : SiteOk p σ s) :
    Tri p σ (addHandler s) (addHandler s) Any :=
  tri_handlers g (σ.handlers ++ [s]) fun s' hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact g.handlers s' hs
    · rw [List.mem_singleton] at hs; subst hs; exact h

theorem attr_frag {u : CompUnit} {env : Env} {e : Element} {a : Attribute} (ha : AttrItem.attribute a ∈ e.attributes)
    {js : Js} (hj : js ∈ valueExprs a.value) (anc : List Anc) :
    ∃ o ∈ nodeFrags u.st env anc (.element e), o.js = js ∧ o.env = env :=
  ⟨⟨js, env, .template, .expression, anc⟩, List.mem_flatMap.mpr ⟨_, ha, List.mem_map.mpr ⟨js, hj, rfl⟩⟩, rfl, rfl⟩

theorem tri_attrItem (hG : Hygienic G p) (g : Good p σ) {u : CompUnit} {ctx : Ctx} {ns : List Node}
    (h : FragOk p σ u ctx ns) {e : Element} (he : Node.element e ∈ ns) {i : AttrItem} (hi : i ∈ e.attributes)
    (f : Nat) : Tri p σ (attrItem G f u ctx i) (attrItem noGen f u ctx i) Any := by
  have hname : ∀ {d : Directive}, i = .directive d → (d.kind = .class_ ∨ d.kind = .style) → d.value = none →
      SiteOk p σ (ctx.at (nameJs d.name d.nameSpan)) := by
    intro d hd hk hv
    subst hd
    refine name_site h he fun v hv' => ?_
    refine ⟨⟨⟨d.name, d.nameSpan, .read, 0, false⟩,
      ⟨⟨.expression, d.nameSpan, d.name⟩, v.env, .template, .expression, v.ancestors⟩⟩, ?_, rfl, rfl⟩
    refine List.mem_flatMap.mpr ⟨_, hv', List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hi, ?_⟩)⟩
    rcases hk with hk | hk <;> simp [hk, hv]
  cases i with
  | «attribute» a =>
    have hs : ∀ js ∈ valueExprs a.value, SiteOk p σ (ctx.at js) := fun js hj =>
      frag_site h he fun anc => attr_frag hi hj anc
    unfold attrItem
    simp only
    cases hv : a.value with
    | boolean => exact .pure g trivial
    | expression js sh sp =>
      have hs := hs js (by rw [hv]; simp [valueExprs, AttrValue.chunkList])
      refine .ite (fun _ => .bind (tri_addHandler g hs) fun _ σ₁ g₁ _ _ => .pure g₁ trivial) fun _ => ?_
      exact .bind (tri_evalAt hG g h.1 hs f) fun v σ₁ g₁ _ _ =>
        .bind (.orFail (Q := Any) g₁ fun _ _ => trivial) fun _ σ₂ g₂ _ _ => .pure g₂ trivial
    | chunks q cs =>
      refine .bind (tri_chunks hG h.1 f g fun js sp hj => hs js ?_) fun _ σ₁ g₁ _ _ => .pure g₁ trivial
      rw [hv]
      exact List.mem_filterMap.mpr ⟨_, hj, rfl⟩
  | directive d =>
    unfold attrItem
    refine .ite (fun hd => ?_) fun _ => .ite (fun hd => ?_) fun _ => .fail g
    · exact .bind (tri_evalName hG g (hname rfl (.inl hd.1) hd.2)) fun v σ₁ g₁ _ _ => .pure g₁ trivial
    · exact .bind (tri_evalName hG g (hname rfl (.inr hd.1) hd.2)) fun v σ₁ g₁ _ _ =>
        .bind (.orFail (Q := Any) g₁ fun _ _ => trivial) fun _ σ₂ g₂ _ _ => .pure g₂ trivial
  | _ => exact .fail g

theorem tri_attrItems (hG : Hygienic G p) {u : CompUnit} {ctx : Ctx} {ns : List Node} {e : Element}
    (he : Node.element e ∈ ns) (f : Nat) : ∀ {is : List AttrItem} {σ : St}, Good p σ → FragOk p σ u ctx ns →
      (∀ i ∈ is, i ∈ e.attributes) → Tri p σ (attrItems G f u ctx is) (attrItems noGen f u ctx is) Any
  | [], _, g, _, _ => .pure g trivial
  | i :: _, _, g, h, hi =>
    .bind (tri_attrItem hG g h he (hi i List.mem_cons_self) f) fun _ _ g₁ e₁ _ =>
      .bind (tri_attrItems hG he f g₁ (h.mono e₁) fun j hj => hi j (List.mem_cons_of_mem _ hj))
        fun _ _ g₂ _ _ => .pure g₂ trivial

/-! ## Scopes -/

/-- The activation of the scope of a fragment. -/
theorem tri_enterScope (g : Good p σ) (ctx : Ctx) (key : ScopeKey) (id : String) (fr : Frame)
    (prev : Option Tree) :
    Tri p σ (enterScope ctx key id fr prev) (enterScope ctx key id fr prev) (fun r σ' =>
      ActOk σ' r.1 ∧ r.1.key = key ∧ r.1.inst = ctx.inst ∧ r.1.frame = fr) := by
  have hnew : ∀ k : Nat, Tri p σ (M.bind (activate key ctx.inst fr) fun a => M.pure (a, k, true, ([] : List Tree)))
      (M.bind (activate key ctx.inst fr) fun a => M.pure (a, k, true, ([] : List Tree))) (fun r σ' =>
      ActOk σ' r.1 ∧ r.1.key = key ∧ r.1.inst = ctx.inst ∧ r.1.frame = fr) := fun k =>
    .bind (tri_activate g key ctx.inst fr) fun a σ₁ g₁ _ h => .pure g₁ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  refine .get ?_
  cases prev with
  | none => exact hnew _
  | some t =>
    obtain ⟨_, i, id', kids⟩ := t
    simp only
    cases hi : σ.acts[i]? with
    | none => exact hnew _
    | some a =>
      refine .ite (fun h => ?_) fun _ => hnew _
      exact .pure g ⟨g.acts a (List.mem_of_getElem? hi), h.2.1, h.2.2.1, h.2.2.2⟩

/-- A fragment of the template is in the scope chain of an instance. -/
theorem frag_inst {u : CompUnit} {ctx : Ctx} {ns : List Node} (h : FragOk p σ u ctx ns) :
    ∃ i, ctx.inst = some i := by
  obtain ⟨_, ⟨mod, h1, h2⟩, all, h3, _⟩ := h
  cases hi : ctx.inst with
  | some i => exact ⟨i, rfl⟩
  | none =>
    rw [hi] at h2
    simp only at h2
    obtain ⟨pre, he⟩ := Pkg03Scoping01.Below.suffix h3
    rw [h2] at he
    have := congrArg List.length he
    simp [frames, rootScoped, rootEnv] at this

/-- The scope chain of a fragment of the template has the template scope, not the snippets that the
    instance script sees. -/
theorem root_of_template {u : CompUnit} {m : Nat} {ch pre : List Act} {all : List Node} {r s mod root : Act}
    (h : InTemplate u.st u.comp ⟨frames ch, all⟩) (he : ch = pre ++ [r, s, mod])
    (hr : r = root ∨ pre = [] ∧ ∃ u, p[m]? = some u ∧ r = snippetView u.comp root) : r = root := by
  rcases hr with hr | ⟨rfl, u', _, rfl⟩
  · exact hr
  · exfalso
    obtain ⟨pre, hp⟩ := Pkg03Scoping01.Below.suffix h
    subst he
    cases pre with
    | nil =>
      simp only [frames, rootScoped, rootEnv, List.nil_append, List.map_cons, List.cons.injEq] at hp
      have := congrArg Frame.kind hp.1
      simp [snippetView, topSnippetFrame, rootFrame, plainFrame] at this
    | cons a pre =>
      have := congrArg List.length hp
      simp [frames, rootScoped, rootEnv] at this

/-- The chain of a nested fragment. -/
theorem frag_push {u : CompUnit} {ctx : Ctx} {ns : List Node} (h : FragOk p σ u ctx ns) {a : Act}
    (ha : ActOk σ a) (hk : a.key.comp = ctx.m) (hi : a.inst = ctx.inst) {ms : List Node}
    (hm : InTemplate u.st u.comp ⟨a.frame :: frames ctx.chain, ms⟩) :
    FragOk p σ u { ctx with chain := a :: ctx.chain } ms := by
  obtain ⟨i, hi'⟩ := frag_inst h
  obtain ⟨h1, ⟨mod, h2, h3⟩, all, hall, _⟩ := h
  rw [hi'] at h3
  obtain ⟨x, pre, r, h4, h5, h6, h8, h7⟩ := h3
  refine ⟨h1, ⟨mod, h2, ?_⟩, ms, hm, fun _ h => h⟩
  simp only [hi']
  refine ⟨x, a :: pre, r, h4, h5, by rw [h6]; rfl, .inl (root_of_template hall h6 h8), fun b hb => ?_⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨ha, by rw [hi, hi'], hk⟩
  · exact h7 b hb

/-! ## Scripts, modules, instances -/

theorem tri_initVars (g : Good p σ) {a : Act} (ha : ActOk σ a) :
    Tri p σ (initVars a) (initVars a) Any := by
  refine .forEach g fun x hx σ' g' e => .ite (fun _ => ?_) fun _ => .pure g' trivial
  obtain ⟨c, hc, _⟩ := (ha.mono e).2 x hx
  exact tri_put g' hc trivial

theorem tri_runScript (hG : Hygienic G p) (g : Good p σ) {u : CompUnit} {ctx : Ctx} (hu : p[ctx.m]? = some u)
    {items : List TopLevelItem} (h : ∀ it ∈ items, SiteOk p σ (ctx.at (itemJs it))) (f : Nat) :
    Tri p σ (runScript G f u ctx items) (runScript noGen f u ctx items) Any := by
  refine .bind (.forEach g fun it hit σ' g' e => ?_) fun _ σ₁ g₁ e₁ _ => .forEach g₁ fun it hit σ' g' e => ?_
  · cases hc : u.codes.stmt (itemJs it) with
    | none => exact .pure g' trivial
    | some b => exact tri_hoist hG g' (site_env ((h it hit).mono e)) (stmt_names (s := ctx.at _) hu hc)
  · cases hc : u.codes.stmt (itemJs it) with
    | none =>
      simp only
      split
      · exact .pure g' trivial
      · exact .fail g'
    | some b =>
      exact .bind ((tri_eval hG f).2.1 σ' _ b g' (site_env (((h it hit).mono e₁).mono e))
        (stmt_names (s := ctx.at _) hu hc)) fun _ σ₂ g₂ _ _ => .pure g₂ trivial

theorem getElem?_push {α : Type} {l : List α} {a : α} : (l ++ [a])[l.length]? = some a := by simp

theorem getElem?_of_push {α : Type} {l : List α} {a b : α} {i : Nat} (h : (l ++ [a])[i]? = some b) :
    l[i]? = some b ∨ i = l.length ∧ b = a := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · rw [List.getElem?_append_left hi] at h; exact .inl h
  · rw [List.getElem?_append_right hi] at h
    cases hk : i - l.length with
    | zero => rw [hk] at h; simp only [List.getElem?_cons_zero, Option.some.injEq] at h; exact .inr ⟨by omega, h.symm⟩
    | succ k => rw [hk] at h; simp at h

theorem getElem?_old {α : Type} {l : List α} {a b : α} {i : Nat} (h : l[i]? = some b) :
    (l ++ [a])[i]? = some b := by rw [List.getElem?_append_left (lt_of_getElem? h)]; exact h

theorem module_site {u : CompUnit} {m : Nat} (hu : p[m]? = some u) {a : Act} (hm : σ.mods[m]? = some a)
    (hf : a.frame = moduleFrame u.comp) {it : TopLevelItem} (hit : it ∈ itemsOf (moduleScript u.comp)) :
    SiteOk p σ ((⟨m, none, [a]⟩ : Ctx).at (itemJs it)) := by
  refine ⟨u, hu, ⟨⟨itemJs it, moduleEnv u.comp, .moduleScript, .statement, []⟩, ?_, rfl, ?_⟩, a, hm, rfl⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨it, hit, rfl⟩)))
  · simp [Ctx.at, frames, moduleEnv, hf]

theorem moduleNames {u : CompUnit} : ∀ b ∈ (moduleFrame u.comp).bindings, b.name ∈ userNames u := by
  intro b hb
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
  exact List.mem_flatMap.mpr ⟨moduleFrame u.comp, by simp [instanceEnv], List.mem_map.mpr ⟨b, hb, rfl⟩⟩

theorem tri_evalModule (hG : Hygienic G p) (g : Good p σ) (f m : Nat) :
    Tri p σ (evalModule G f p m) (evalModule noGen f p m) Any := by
  refine .get ?_
  cases hu : p[m]? with
  | none => exact .fail g
  | some u =>
    refine .ite (fun hm => ?_) fun _ => .fail g
    refine .bind (tri_activate g (.module m) none (moduleFrame u.comp)) fun a σ₁ g₁ e₁ h => ?_
    obtain ⟨ha, hk, hi, hf, hmods, hinsts, hacts, _⟩ := h
    have hlen : σ₁.mods.length = m := by rw [hmods]; exact hm.1
    have e : Ext σ₁ { σ₁ with mods := σ₁.mods ++ [a] } :=
      ⟨fun _ c h => ⟨c, h, rfl⟩, fun _ _ h => getElem?_old h, fun _ _ h => h⟩
    refine .bind (Q := fun _ σ' => σ'.mods[m]? = some a ∧ ActOk σ' a) (y := fun σ => (.ok (), { σ with mods := σ.mods ++ [a] })) ?_ ?_
    · refine ⟨rfl, g₁.rest rfl rfl e (fun x hx => (g₁.globals x hx).mono e) (fun b hb => (g₁.acts b hb).mono e)
        g₁.apart ?_ (fun i x h => (g₁.insts i x h).mono e) (fun s h => (g₁.handlers s h).mono e), e, ?_⟩
      · intro m' b hb
        rcases getElem?_of_push hb with h | ⟨rfl, rfl⟩
        · exact (g₁.mods m' b h).mono e
        · exact ⟨ha.mono e, by rw [hk, hlen], hi, u, by rw [hlen]; exact hu, hf⟩
      · intro _ _
        refine ⟨?_, ha.mono e⟩
        rw [← hlen]
        exact getElem?_push
    · intro _ σ₂ g₂ e₂ h₂
      have hc : ChainOk p σ₂ m none [a] := ⟨a, h₂.1, rfl⟩
      have hn : ChainNames u [a] := by
        intro n hn
        obtain ⟨fr, h1, h2⟩ := List.mem_flatMap.mp hn
        simp only [frames, List.map_cons, List.map_nil, List.mem_singleton] at h1
        subst h1
        rw [hf] at h2
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2
        exact moduleNames b hb
      simp only [checkOk (ctx := ⟨m, none, [a]⟩) hG g₂ hu hc hn,
        checkOk (ctx := ⟨m, none, [a]⟩) (hygienic_noGen p) g₂ hu hc hn, ite_true]
      refine .bind (.forEach g₂ fun x hx σ' g' e' => ?_) fun _ σ₃ g₃ e₃ _ => ?_
      · refine .ite (fun _ => ?_) fun _ => .pure g' trivial
        obtain ⟨c, hc, _⟩ := (h₂.2.mono e').2 x hx
        split
        · exact tri_put g' hc trivial
        · exact .fail g'
      · refine .bind (tri_initVars g₃ (h₂.2.mono e₃)) fun _ σ₄ g₄ e₄ _ => ?_
        exact tri_runScript (ctx := ⟨m, none, [a]⟩) hG g₄ hu
          (fun it hit => module_site hu (e₄.mods _ _ (e₃.mods _ _ h₂.1)) hf hit) f

/-- The place of the root fragment of an instance. -/
theorem root_frag (g : Good p σ) {i : Nat} {x : Instance} {mod : Act} {u : CompUnit} (hx : σ.insts[i]? = some x)
    (hm : σ.mods[x.m]? = some mod) (hu : p[x.m]? = some u) :
    FragOk p σ u (rootCtx i x mod) u.comp.fragment := by
  have hi := g.insts i x hx
  obtain ⟨u', h1, h2, h3⟩ := hi.frame
  rw [hu] at h1; cases h1
  obtain ⟨u', h1, h4⟩ := (g.mods _ _ hm).frame
  rw [hu] at h1; cases h1
  refine ⟨hu, ⟨mod, hm, x, [], x.root, hx, rfl, rfl, .inl rfl, fun _ h => by cases h⟩, u.comp.fragment, ?_, fun _ h => h⟩
  · have : frames (rootCtx i x mod).chain = rootEnv u.st u.comp := by simp [frames, rootCtx, rootEnv, h2, h3, h4]
    rw [this]
    exact .refl _

/-- The chain of the instance script. -/
theorem script_chain (g : Good p σ) {i : Nat} {x : Instance} {mod : Act} {u : CompUnit} (hx : σ.insts[i]? = some x)
    (hm : σ.mods[x.m]? = some mod) (hu : p[x.m]? = some u) :
    ChainOk p σ x.m (some i) (scriptCtx u.comp i x mod).chain ∧
      frames (scriptCtx u.comp i x mod).chain = instanceEnv u.st u.comp := by
  have hi := g.insts i x hx
  obtain ⟨u', h1, h2, h3⟩ := hi.frame
  rw [hu] at h1; cases h1
  obtain ⟨u', h1, h4⟩ := (g.mods _ _ hm).frame
  rw [hu] at h1; cases h1
  refine ⟨⟨mod, hm, x, [], snippetView u.comp x.root, hx, rfl, rfl, .inr ⟨rfl, u, hu, rfl⟩, fun _ h => by cases h⟩, ?_⟩
  · simp [frames, scriptCtx, instanceEnv, snippetView, h3, h4]

theorem script_site (g : Good p σ) {i : Nat} {x : Instance} {mod : Act} {u : CompUnit} (hx : σ.insts[i]? = some x)
    (hm : σ.mods[x.m]? = some mod) (hu : p[x.m]? = some u) {it : TopLevelItem}
    (hit : it ∈ itemsOf (instanceScript u.comp)) :
    SiteOk p σ ((scriptCtx u.comp i x mod).at (itemJs it)) := by
  obtain ⟨h1, h2⟩ := script_chain g hx hm hu
  refine ⟨u, hu, ⟨⟨itemJs it, instanceEnv u.st u.comp, .instanceScript, .statement, []⟩, ?_, rfl, h2.symm⟩, h1⟩
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨it, hit, rfl⟩)))

/-- A new instance: its number, its activations and the activation of the module are recorded. -/
theorem tri_setup (hG : Hygienic G p) (g : Good p σ) {u : CompUnit} {m : Nat} (hu : p[m]? = some u) :
    Tri p σ (setup G u m) (setup noGen u m) (fun r σ' =>
      σ'.insts[r.1]? = some r.2.1 ∧ σ'.mods[m]? = some r.2.2 ∧ r.2.1.m = m ∧ σ.mods[m]? = some r.2.2 ∧
      r.1 = σ.insts.length ∧ ∀ l ∈ r.2.1.root.cells ++ r.2.1.script.cells, σ.heap[l]? = none) := by
  refine .get (.bind (.orFail (Q := fun a s => s = σ ∧ σ.mods[m]? = some a) g fun a ha => ⟨rfl, ha⟩)
    fun mod σ₀ g₀ e₀ h₀ => ?_)
  obtain ⟨rfl, hmod⟩ := h₀
  refine .bind (tri_activate g₀ _ _ _) fun root σ₁ g₁ e₁ h₁ => ?_
  obtain ⟨hr, hrk, hri, hrf, hm1, hi1, _, hn1⟩ := h₁
  refine .bind (tri_activate g₁ _ _ _) fun script σ₂ g₂ e₂ h₂ => ?_
  obtain ⟨hs, hsk, hsi, hsf, hm2, hi2, _, hn2⟩ := h₂
  let x : Instance := ⟨m, root, script⟩
  have hlen : σ₂.insts.length = σ₀.insts.length := by rw [hi2, hi1]
  have e : Ext σ₂ { σ₂ with insts := σ₂.insts ++ [x] } :=
    ⟨fun _ c h => ⟨c, h, rfl⟩, fun _ _ h => h, fun _ _ h => getElem?_old h⟩
  refine .bind (Q := fun _ σ' => σ'.insts[σ₀.insts.length]? = some x ∧ σ'.mods[m]? = some mod)
    (y := fun σ => (.ok (), { σ with insts := σ.insts ++ [x] })) ?_ ?_
  · refine ⟨rfl, g₂.rest rfl rfl e (fun x hx => (g₂.globals x hx).mono e) (fun b hb => (g₂.acts b hb).mono e)
        g₂.apart (fun m a h => (g₂.mods m a h).mono e) ?_ (fun s h => (g₂.handlers s h).mono e), e, ?_⟩
    · intro i y hy
      rcases getElem?_of_push hy with h | ⟨rfl, rfl⟩
      · exact (g₂.insts i y h).mono e
      · exact ⟨(hr.mono e₂).mono e, hs.mono e, hrk, hsk, by rw [hlen]; exact hri, by rw [hlen]; exact hsi,
          u, hu, hrf, hsf⟩
    · intro _ _
      refine ⟨?_, ?_⟩
      · rw [← hlen]; exact getElem?_push
      · simp only [hm2, hm1]; exact hmod
  · intro _ σ₃ g₃ e₃ h₃
    have hfr := root_frag g₃ h₃.1 h₃.2 hu
    have hsc := script_chain g₃ h₃.1 h₃.2 hu
    have hsn : ChainNames u (scriptCtx u.comp σ₀.insts.length x mod).chain := by
      intro n hn
      rw [hsc.2] at hn
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hn))
    have hchk : ∀ {G'}, Hygienic G' p → (scopeCheck G' (rootCtx σ₀.insts.length x mod) &&
        scopeCheck G' (scriptCtx u.comp σ₀.insts.length x mod)) = true := by
      intro G' h'
      rw [Bool.and_eq_true]
      exact ⟨checkOk h' g₃ hfr.1 hfr.2.1 (frag_chainNames hfr), checkOk h' g₃ hu hsc.1 hsn⟩
    simp only [x] at hchk
    simp only [hchk hG, hchk (hygienic_noGen p), ite_true]
    refine .bind (tri_initVars g₃ (g₃.insts _ _ h₃.1).script) fun _ σ₄ g₄ e₄ _ => ?_
    refine .bind (tri_defSnippets g₄ (hfr.mono e₄) ((g₃.insts _ _ h₃.1).root.mono e₄)) fun _ σ₅ g₅ e₅ _ => ?_
    refine .pure g₅ ⟨e₅.insts _ _ (e₄.insts _ _ h₃.1), e₅.mods _ _ (e₄.mods _ _ h₃.2), rfl, hmod, rfl, fun l hl => ?_⟩
    rcases List.mem_append.mp hl with hl | hl
    · exact hn1 l hl
    · cases ho : σ₀.heap[l]? with
      | none => rfl
      | some c =>
        obtain ⟨c', hc', _⟩ := e₁.heap _ _ ho
        rw [hn2 l hl] at hc'; cases hc'

/-! ## Rendering -/

/-- What `renderNode` and the other functions of the rendering keep, with the fuel `f`. -/
structure RenderOk (G : Gen) (p : Program) (f : Nat) : Prop where
  node : ∀ (σ : St) (u : CompUnit) (ctx : Ctx) (ns : List Node) (n : Node) (prev : Option Tree), Good p σ →
    FragOk p σ u ctx ns → n ∈ ns → Tri p σ (renderNode G p f u ctx n prev) (renderNode noGen p f u ctx n prev) Any
  ifs : ∀ (σ : St) (u : CompUnit) (ctx : Ctx) (ns : List Node) (b : IfBlock) (k : Nat) (prev : Option Tree),
    Good p σ → FragOk p σ u ctx ns → Node.ifBlock b ∈ ns →
    Tri p σ (renderIf G p f u ctx b k prev) (renderIf noGen p f u ctx b k prev) Any
  each : ∀ (σ : St) (u : CompUnit) (ctx : Ctx) (ns : List Node) (b : EachBlock) (ls : List Lit) (k : Nat)
    (old : List Tree), Good p σ → FragOk p σ u ctx ns → Node.eachBlock b ∈ ns →
    Tri p σ (renderEach G p f u ctx b ls k old) (renderEach noGen p f u ctx b ls k old) Any
  snippet : ∀ (σ : St) (v : Value) (args : List Value) (prev : Option Tree), Good p σ → VOk p σ v →
    (∀ w ∈ args, VOk p σ w) → Tri p σ (renderSnippet G p f v args prev) (renderSnippet noGen p f v args prev) Any
  frag : ∀ (σ : St) (u : CompUnit) (ctx : Ctx) (ns ms : List Node) (key : ScopeKey) (id : String) (fr : Frame)
    (init : List (Ident × Value)) (prev : Option Tree), Good p σ → FragOk p σ u ctx ns → key.comp = ctx.m →
    InTemplate u.st u.comp ⟨fr :: frames ctx.chain, ms⟩ → (∀ x ∈ init, VOk p σ x.2) →
    Tri p σ (openFrag G p f u ctx key id fr init ms prev) (openFrag noGen p f u ctx key id fr init ms prev) Any
  nodes : ∀ (σ : St) (u : CompUnit) (ctx : Ctx) (ns : List Node) (old : List Tree), Good p σ →
    FragOk p σ u ctx ns → Tri p σ (renderNodes G p f u ctx ns old) (renderNodes noGen p f u ctx ns old) Any
  inst : ∀ (σ : St) (m : Nat) (prev : Option Tree), Good p σ →
    Tri p σ (instantiate G p f m prev) (instantiate noGen p f m prev) Any

/-- The scope chain of a fragment that a node opens. -/
theorem frag_opens {u : CompUnit} {ctx : Ctx} {ns : List Node} (h : FragOk p σ u ctx ns) {n : Node} (hn : n ∈ ns)
    {fr : Frame} {ms : List Node} (ho : Opens u.st n fr ms) :
    InTemplate u.st u.comp ⟨fr :: frames ctx.chain, ms⟩ := by
  obtain ⟨_, _, all, h3, h4⟩ := h
  exact Pkg03Scoping01.InTemplate.opens h3 (h4 n hn) ho

theorem renderOk (hG : Hygienic G p) : ∀ f, RenderOk G p f
  | 0 => ⟨fun _ _ _ _ _ _ g _ _ => .fail g, fun _ _ _ _ _ _ _ g _ _ => .fail g, fun _ _ _ _ _ _ _ _ g _ _ => .fail g,
      fun _ _ _ _ g _ _ => .fail g, fun _ _ _ _ _ _ _ _ _ _ g _ _ _ _ => .fail g, fun _ _ _ _ _ g _ => .fail g,
      fun _ _ _ g => .fail g⟩
  | f + 1 => by
    have ih := renderOk hG f
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro σ u ctx ns n prev g h hn
      have hev : ∀ {js : Js}, (∀ anc, ∃ o ∈ nodeFrags u.st (frames ctx.chain) anc n, o.js = js ∧ o.env = frames ctx.chain) →
          Tri p σ (evalAt G f u ctx js) (evalAt noGen f u ctx js) (fun v σ' => VOk p σ' v) := fun hj =>
        tri_evalAt hG g h.1 (frag_site h hn hj) f
      cases n with
      | text | comment | snippetBlock | constTag | declarationTag => exact .pure g trivial
      | expressionTag t =>
        exact .bind (hev fun anc => ⟨⟨t.expr, _, .template, .expression, anc⟩, List.mem_singleton.mpr rfl, rfl, rfl⟩)
          fun v σ₁ g₁ _ _ => .bind (.orFail (Q := Any) g₁ fun _ _ => trivial) fun _ σ₂ g₂ _ _ => .pure g₂ trivial
      | element e =>
        unfold renderNode
        simp only
        cases hf : e.form with
        | regular =>
          refine .bind (tri_attrItems hG hn f g h fun _ h => h) fun ats σ₁ g₁ e₁ _ => ?_
          refine .bind (ih.frag σ₁ u ctx ns e.children _ _ _ [] prev g₁ (h.mono e₁) rfl ?_ fun _ h => by cases h)
            fun t σ₂ g₂ _ _ => by cases t; exact .pure g₂ trivial
          rw [← hf]
          exact frag_opens h hn (.element e)
        | component =>
          refine .ite (fun _ => ?_) fun _ => .fail g
          refine .bind (tri_evalName hG g (name_site h hn fun v hv => ?_)) fun v σ₁ g₁ _ _ => ?_
          · refine ⟨⟨⟨firstSegment e.name, e.nameSpan, .read, 0, false⟩,
              ⟨⟨.expression, e.nameSpan, firstSegment e.name⟩, v.env, .template, .expression, v.ancestors⟩⟩, ?_, rfl, rfl⟩
            refine List.mem_flatMap.mpr ⟨_, hv, List.mem_append_left _ ?_⟩
            simp only [hf]
            exact List.mem_singleton.mpr rfl
          · cases v with
            | comp m => exact ih.inst σ₁ m prev g₁
            | _ => exact .fail g₁
        | _ => exact .fail g
      | ifBlock b => exact ih.ifs σ u ctx ns b 0 prev g h hn
      | eachBlock b =>
        refine .ite (fun _ => .fail g) fun _ => ?_
        refine .bind (hev fun anc => ⟨⟨b.expression, frames ctx.chain, .template, .expression, anc⟩, ?_, rfl, rfl⟩) fun v σ₁ g₁ e₁ _ => ?_
        · simp [nodeFrags]
        · cases v with
          | list ls =>
            cases ls with
            | nil =>
              cases hb : b.fallback with
              | none => exact .pure g₁ trivial
              | some ms =>
                exact .bind (ih.frag σ₁ u ctx ns ms _ _ _ [] _ g₁ (h.mono e₁) rfl
                  (frag_opens h hn (.eachElse b ms hb)) fun _ h => by cases h) fun t σ₂ g₂ _ _ => .pure g₂ trivial
            | cons l ls =>
              exact .bind (ih.each σ₁ u ctx ns b (l :: ls) 0 _ g₁ (h.mono e₁) hn) fun t σ₂ g₂ _ _ => .pure g₂ trivial
          | _ => exact .fail g₁
      | keyBlock b =>
        refine .bind (hev fun anc => ⟨⟨b.expression, _, .template, .expression, anc⟩, List.mem_singleton.mpr rfl, rfl, rfl⟩)
          fun v σ₁ g₁ e₁ _ => .bind (.orFail (Q := Any) g₁ fun _ _ => trivial) fun id σ₂ g₂ e₂ _ => ?_
        exact ih.frag σ₂ u ctx ns b.body _ _ _ [] prev g₂ ((h.mono e₁).mono e₂) rfl (frag_opens h hn (.key b)) fun _ h => by cases h
      | awaitBlock b =>
        refine .bind (hev fun anc => ⟨⟨b.expression, frames ctx.chain, .template, .expression, anc⟩, ?_, rfl, rfl⟩) fun v σ₁ g₁ e₁ hv => ?_
        · simp [nodeFrags]
        · cases hc : b.thenClause with
          | none => exact .pure g₁ trivial
          | some cl =>
            have ho := frag_opens h hn (.awaitThen b cl hc)
            simp only
            split
            · exact ih.frag σ₁ u ctx ns cl.body _ _ _ [] prev g₁ (h.mono e₁) rfl ho fun _ h => by cases h
            · refine ih.frag σ₁ u ctx ns cl.body _ _ _ _ prev g₁ (h.mono e₁) rfl ho fun x h => ?_
              rw [List.mem_singleton] at h; subst h; exact hv
            · exact .fail g₁
      | renderTag t =>
        have hs := frag_site (js := t.expr) h hn fun anc =>
          ⟨⟨t.expr, _, .template, .expression, anc⟩, List.mem_singleton.mpr rfl, rfl, rfl⟩
        refine .bind (.orFail (Q := fun e _ => u.codes.expr t.expr = some e) g fun a ha => ha) fun e σ₁ g₁ e₁ he => ?_
        have hns := expr_names (p := p) (s := ctx.at t.expr) h.1 he
        cases e with
        | call0 e =>
          refine .bind ((tri_eval hG f).1 σ₁ _ e g₁ (site_env (hs.mono e₁)) hns) fun v σ₂ g₂ e₂ hv => ?_
          exact ih.snippet σ₂ v [] prev g₂ hv fun _ h => by cases h
        | call1 e a =>
          refine .bind ((tri_eval hG f).1 σ₁ _ e g₁ (site_env (hs.mono e₁))
            (hns.sub fun _ h => List.mem_append_left _ h)) fun v σ₂ g₂ e₂ hv => ?_
          refine .bind ((tri_eval hG f).1 σ₂ _ a g₂ (site_env ((hs.mono e₁).mono e₂))
            (hns.sub fun _ h => List.mem_append_right _ h)) fun w σ₃ g₃ e₃ hw => ?_
          exact ih.snippet σ₃ v [w] prev g₃ (hv.mono e₃) fun x h => by
            rw [List.mem_singleton] at h; subst h; exact hw
        | _ => exact .fail g₁
      | _ => exact .fail g
    · intro σ u ctx ns b k prev g h hn
      unfold renderIf
      cases hk : b.branches[k]? with
      | some br =>
        have hbr := List.mem_of_getElem? hk
        refine .bind (tri_evalAt hG g h.1 (frag_site h hn fun anc =>
          ⟨⟨br.test, _, .template, .expression, anc⟩, List.mem_map.mpr ⟨br, hbr, rfl⟩, rfl, rfl⟩) f) fun v σ₁ g₁ e₁ _ => ?_
        refine .ite (fun _ => ?_) fun _ => ih.ifs σ₁ u ctx ns b (k + 1) prev g₁ (h.mono e₁) hn
        exact ih.frag σ₁ u ctx ns br.body _ _ _ [] prev g₁ (h.mono e₁) rfl (frag_opens h hn (.ifBranch b br hbr))
          fun _ h => by cases h
      | none =>
        cases ha : b.alternate with
        | none => exact .pure g trivial
        | some ms =>
          exact ih.frag σ u ctx ns ms _ _ _ [] prev g h rfl (frag_opens h hn (.ifElse b ms ha)) fun _ h => by cases h
    · intro σ u ctx ns b ls k old g h hn
      cases ls with
      | nil => exact .pure g trivial
      | cons l ls =>
        unfold renderEach
        simp only
        split
        · exact .fail g
        · refine .bind (ih.frag σ u ctx ns b.body _ _ _ _ _ g h rfl (frag_opens h hn (.eachBody b)) fun x hx => ?_)
            fun t σ₁ g₁ e₁ _ => .bind (ih.each σ₁ u ctx ns b ls (k + 1) _ g₁ (h.mono e₁) hn) fun _ σ₂ g₂ _ _ => .pure g₂ trivial
          rcases List.mem_append.mp hx with hx | hx <;>
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
            trivial
    · intro σ v args prev g hv ha
      cases v with
      | snip ctx b =>
        obtain ⟨u, ns, h, hb⟩ := hv
        refine .bind (.orFail (Q := fun a s => s = σ ∧ p[ctx.m]? = some a) g fun a ha => ⟨rfl, ha⟩) fun u' σ₁ g₁ _ h₁ => ?_
        obtain ⟨rfl, hu⟩ := h₁
        rw [h.1] at hu; cases hu
        refine ih.frag σ₁ u ctx ns b.body _ _ _ _ prev g₁ h rfl (frag_opens h hb (.snippet b)) fun x hx => ?_
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        simp only
        cases hy : args[y.2]? with
        | none => trivial
        | some w => exact ha w (List.mem_of_getElem? hy)
      | _ => exact .fail g
    · intro σ u ctx ns ms key id fr init prev g h hk hm hi
      refine .bind (tri_enterScope g ctx key id fr prev) fun r σ₁ g₁ e₁ h₁ => ?_
      obtain ⟨a, i, fresh, old⟩ := r
      obtain ⟨ha, hak, hai, haf⟩ := h₁
      simp only at ha hak hai haf
      have h' : FragOk p σ₁ u { ctx with chain := a :: ctx.chain } ms :=
        frag_push (h.mono e₁) ha (by rw [hak]; exact hk) hai (by rw [haf]; exact hm)
      simp only [checkOk hG g₁ h'.1 h'.2.1 (frag_chainNames h'),
        checkOk (hygienic_noGen p) g₁ h'.1 h'.2.1 (frag_chainNames h'), ite_true]
      refine .bind (.forEach g₁ fun x hx σ' g' e' => tri_setIdent g' (ha.mono e') (((hi x hx).mono e₁).mono e'))
        fun _ σ₂ g₂ e₂ _ => ?_
      refine .bind (.ite (Q := Any) (fun _ => tri_defSnippets g₂ (h'.mono e₂) (ha.mono e₂)) fun _ => .pure g₂ trivial)
        fun _ σ₃ g₃ e₃ _ => ?_
      refine .bind (tri_runTags hG g₃ ((h'.mono e₂).mono e₃) ((ha.mono e₂).mono e₃) f fresh) fun _ σ₄ g₄ e₄ _ => ?_
      exact .bind (ih.nodes σ₄ u _ ms old g₄ (((h'.mono e₂).mono e₃).mono e₄)) fun _ σ₅ g₅ _ _ => .pure g₅ trivial
    · intro σ u ctx ns old g h
      cases ns with
      | nil => exact .pure g trivial
      | cons n ns =>
        refine .bind (ih.node σ u ctx (n :: ns) n _ g h List.mem_cons_self) fun t σ₁ g₁ e₁ _ => ?_
        have h' : FragOk p σ₁ u ctx ns := by
          obtain ⟨h1, h2, all, h3, h4⟩ := h.mono e₁
          exact ⟨h1, h2, all, h3, fun x hx => h4 x (List.mem_cons_of_mem _ hx)⟩
        exact .bind (ih.nodes σ₁ u ctx ns _ g₁ h') fun _ σ₂ g₂ _ _ => .pure g₂ trivial
    · intro σ m prev g
      refine .bind (.orFail (Q := fun a s => s = σ ∧ p[m]? = some a) g fun a ha => ⟨rfl, ha⟩) fun u σ₀ g₀ _ h₀ => ?_
      obtain ⟨rfl, hu⟩ := h₀
      refine .get ?_
      have hbody : ∀ (σ' : St) (i : Nat) (x : Instance) (mod : Act) (fresh : Bool) (kids : List Tree), Good p σ' →
          σ'.insts[i]? = some x → σ'.mods[m]? = some mod → x.m = m →
          Tri p σ' (M.bind (runTags G f u (rootCtx i x mod) x.root fresh u.comp.fragment) fun _ =>
              M.bind (renderNodes G p f u (rootCtx i x mod) u.comp.fragment kids) fun ts => M.pure (Tree.node .group i "instance" ts))
            (M.bind (runTags noGen f u (rootCtx i x mod) x.root fresh u.comp.fragment) fun _ =>
              M.bind (renderNodes noGen p f u (rootCtx i x mod) u.comp.fragment kids) fun ts => M.pure (Tree.node .group i "instance" ts))
            Any := by
        intro σ' i x mod fresh kids g' hx hm hxm
        subst hxm
        have hfr := root_frag g' hx hm hu
        refine .bind (tri_runTags hG g' hfr (g'.insts _ _ hx).root f fresh) fun _ σ₂ g₂ e₂ _ => ?_
        exact .bind (ih.nodes σ₂ u _ _ kids g₂ (hfr.mono e₂)) fun _ σ₃ g₃ _ _ => .pure g₃ trivial
      have hnew : Tri p σ₀ (M.bind (setup G u m) fun (i, x, mod) =>
            M.bind (runScript G f u (scriptCtx u.comp i x mod) (itemsOf (instanceScript u.comp))) fun _ =>
            M.bind (runTags G f u (rootCtx i x mod) x.root true u.comp.fragment) fun _ =>
            M.bind (renderNodes G p f u (rootCtx i x mod) u.comp.fragment []) fun ts => M.pure (Tree.node .group i "instance" ts))
          (M.bind (setup noGen u m) fun (i, x, mod) =>
            M.bind (runScript noGen f u (scriptCtx u.comp i x mod) (itemsOf (instanceScript u.comp))) fun _ =>
            M.bind (runTags noGen f u (rootCtx i x mod) x.root true u.comp.fragment) fun _ =>
            M.bind (renderNodes noGen p f u (rootCtx i x mod) u.comp.fragment []) fun ts => M.pure (Tree.node .group i "instance" ts))
          Any := by
        refine .bind (tri_setup hG g₀ hu) fun r σ₁ g₁ e₁ h₁ => ?_
        obtain ⟨i, x, mod⟩ := r
        obtain ⟨hx, hm, hxm, _⟩ := h₁
        simp only at hx hm hxm
        subst hxm
        refine .bind (tri_runScript hG g₁ hu (fun it hit => script_site g₁ hx hm hu hit) f) fun _ σ₂ g₂ e₂ _ => ?_
        exact hbody σ₂ i x mod true [] g₂ (e₂.insts _ _ hx) (e₂.mods _ _ hm) rfl
      cases prev with
      | none => exact hnew
      | some t =>
        obtain ⟨_, i, _, kids⟩ := t
        simp only
        split
        · rename_i x mod hx hm
          exact .ite (fun hxm => hbody σ₀ i x mod false kids g₀ hx hm hxm) fun _ => hnew
        · exact hnew

/-! ## Whole runs -/

theorem tri_flush (hG : Hygienic G p) (g : Good p σ) (f : Nat) (prev : Option Tree) :
    Tri p σ (flush G p f prev) (flush noGen p f prev) Any :=
  .bind (tri_handlers g [] fun _ h => by cases h) fun _ σ₁ g₁ _ _ => (renderOk hG f).inst σ₁ _ prev g₁

theorem tri_boot (hG : Hygienic G p) (g : Good p σ) (f : Nat) : Tri p σ (boot G p f) (boot noGen p f) Any :=
  .bind (.forEach g fun m _ _ g' _ => tri_evalModule hG g' f m) fun _ _ g₁ _ _ => tri_flush hG g₁ f none

theorem tri_step (hG : Hygienic G p) (g : Good p σ) (f : Nat) (t : Tree) (o : Op) :
    Tri p σ (step G p f t o) (step noGen p f t o) Any := by
  cases o with
  | click i =>
    unfold step
    refine .get ?_
    refine .bind (.orFail (Q := fun s σ' => SiteOk p σ' s) g fun s hs => g.handlers s (List.mem_of_getElem? hs))
      fun s σ₁ g₁ e₁ hs => ?_
    refine .bind (Q := Any) ?_ fun _ σ₂ g₂ _ _ => tri_flush hG g₂ f (some t)
    refine .bind (.orFail (Q := fun u σ' => σ' = σ₁ ∧ p[s.m]? = some u) g₁ fun a ha => ⟨rfl, ha⟩) fun u σ₂ g₂ e₂ hu => ?_
    obtain ⟨rfl, hu⟩ := hu
    refine .bind (.orFail (Q := fun e σ' => σ' = σ₂ ∧ u.codes.expr s.js = some e) g₂ fun a ha => ⟨rfl, ha⟩) fun e σ₃ g₃ _ he => ?_
    obtain ⟨rfl, he⟩ := he
    refine .bind ((tri_eval hG f).1 σ₃ _ e g₃ (site_env hs) (expr_names hu he)) fun v σ₄ g₄ _ hv => ?_
    exact .bind ((tri_eval hG f).2.2 σ₄ v none g₄ hv fun _ h => by cases h) fun _ σ₅ g₅ _ _ => .pure g₅ trivial
  | setGlobal n v =>
    unfold step
    refine .bind (Q := Any) ?_ fun _ σ₁ g₁ _ _ => tri_flush hG g₁ f (some t)
    have := tri_setGlobal (n := n) (v := .lit v) g trivial
    exact ⟨rfl, this.1, this.2, fun _ _ => trivial⟩

theorem runOps_good (hG : Hygienic G p) (f : Nat) : ∀ (os : List Op) (t : Tree) (σ : St), Good p σ →
    runOps G p f os t σ = runOps noGen p f os t σ ∧ Good p (runOps G p f os t σ).2
  | [], _, _, g => ⟨rfl, g⟩
  | o :: os, t, σ, g => by
    obtain ⟨h1, h2, _⟩ := tri_step hG g f t o
    unfold runOps
    rw [← h1]
    cases hr : step G p f t o σ with
    | mk r σ' =>
      rw [hr] at h2
      cases r with
      | err e => exact ⟨rfl, h2⟩
      | ok t' =>
        obtain ⟨h3, h4⟩ := runOps_good hG f os t' σ' h2
        simp only [h3] at h4 ⊢
        exact ⟨trivial, h4⟩

/-- The state before the program: nothing but the properties of the global object. -/
theorem good_init (p : Program) (gs : List (String × Lit)) :
    Good p { globals := gs.map (fun (n, l) => (n, .lit l)) } where
  heap l c v h := by simp at h
  globals x hx := by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; trivial
  writes l := by simp [lastWrite]
  acts a h := by cases h
  apart := List.nodup_nil
  mods m a h := by simp at h
  insts i x h := by simp at h
  handlers s h := by cases h
  trace := trivial

/-- **A run with generated names that satisfy `Hygienic` is the run without them**, and its last state
    satisfies the invariant. -/
theorem run_both (hG : Hygienic G p) (f : Nat) (gs : List (String × Lit)) (ops : List Op) :
    run G p f gs ops = run noGen p f gs ops ∧ Good p (run G p f gs ops).2 := by
  obtain ⟨h1, h2, _⟩ := tri_boot hG (good_init p gs) f
  unfold run
  rw [← h1]
  cases hr : boot G p f { globals := gs.map (fun (n, l) => (n, .lit l)) } with
  | mk r σ' =>
    rw [hr] at h2
    cases r with
    | err e => exact ⟨rfl, h2⟩
    | ok t =>
      obtain ⟨h3, h4⟩ := runOps_good hG f ops t σ' h2
      simp only [h3] at h4 ⊢
      exact ⟨trivial, h4⟩

end

end SvelteStatic.Pkg03Scoping07
