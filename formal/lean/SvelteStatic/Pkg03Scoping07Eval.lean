/-
  Annex D.5 (SvelteStatic), package 03-scoping-07: the evaluation of code keeps the invariant, and does
  not depend on the generated names (scope.hygiene, scope.hygiene-globals, scope.resolution).

  `Hygienic G p` is what the generated names have to satisfy: none is a name of the component, and no
  two scopes of a component declare the same one. Then an identifier of the component is looked up
  as if the generated names were not there (`look_user`), and the emitted code reaches its own names
  from everywhere (`genCheck_ok`).

  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg03Scoping07Inv

namespace SvelteStatic.Pkg03Scoping07

open SvelteCore

/-- The generated names of each component are different from the names of the component, and each is
    declared by one scope. -/
structure Hygienic (G : Gen) (p : Program) : Prop where
  fresh : ∀ (m : Nat) (u : CompUnit), p[m]? = some u → ∀ k : ScopeKey, k.comp = m → ∀ n ∈ G k, n ∉ userNames u
  single : ∀ k k' : ScopeKey, k.comp = k'.comp → ∀ n ∈ G k, n ∈ G k' → k = k'

theorem hygienic_noGen (p : Program) : Hygienic noGen p :=
  ⟨fun _ _ _ _ _ _ h => (List.not_mem_nil h).elim, fun _ _ _ _ h => (List.not_mem_nil h).elim⟩

section
variable {p : Program} {σ : St} {G : Gen}

theorem lookup_mem {α : Type} {l : List (String × α)} {n : String} {a : α} (h : l.lookup n = some a) :
    (n, a) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i h'
      cases h
      have : n = x.1 := by simpa using h'
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- The bindings of a chain have names of the component. -/
def ChainNames (u : CompUnit) (ch : List Act) : Prop := ∀ n ∈ envNames (frames ch), n ∈ userNames u

theorem chainNames_cons {u : CompUnit} {a : Act} {ch : List Act} (h : ChainNames u (a :: ch)) :
    (∀ b ∈ a.frame.bindings, b.name ∈ userNames u) ∧ ChainNames u ch := by
  constructor
  · intro b hb
    exact h _ (List.mem_flatMap.mpr ⟨a.frame, List.mem_cons_self, List.mem_map.mpr ⟨b, hb, rfl⟩⟩)
  · intro n hn
    obtain ⟨fr, h1, h2⟩ := List.mem_flatMap.mp hn
    exact h n (List.mem_flatMap.mpr ⟨fr, List.mem_cons_of_mem _ h1, h2⟩)

theorem chainLook_user (hG : Hygienic G p) {m : Nat} {u : CompUnit} (hu : p[m]? = some u) {n : String}
    (hn : n ∈ userNames u) : ∀ {ch : List Act}, (∀ a ∈ ch, a.key.comp = m) →
      chainLook G ch n = chainLook noGen ch n
  | [], _ => rfl
  | a :: ch, h => by
    have h1 : n ∉ G a.key := fun h' => hG.fresh m u hu _ (h a List.mem_cons_self) n h' hn
    have h2 : n ∉ noGen a.key := List.not_mem_nil
    simp only [chainLook, h1, h2, ite_false]
    rw [chainLook_user hG hu hn fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem slot_name {a : Act} {n : String} {x : Binding × Loc}
    (h : a.slots.find? (·.1.name == n) = some x) : x ∈ a.slots ∧ x.1 ∈ a.frame.bindings ∧ x.1.name = n := by
  have h1 := List.mem_of_find?_eq_some h
  exact ⟨h1, (List.of_mem_zip h1).1, by simpa using List.find?_some h⟩

theorem chainLook_gen (hG : Hygienic G p) {m : Nat} {u : CompUnit} (hu : p[m]? = some u) {k : ScopeKey}
    (hk : k.comp = m) {n : String} (hn : n ∈ G k) : ∀ {ch : List Act}, (∀ a ∈ ch, a.key.comp = m) →
      ChainNames u ch → (∃ a ∈ ch, a.key = k) → chainLook G ch n = .gen k
  | [], _, _, h => by obtain ⟨_, h, _⟩ := h; cases h
  | a :: ch, h, hc, he => by
    simp only [chainLook]
    split
    · rename_i h'
      rw [hG.single a.key k (by rw [h a List.mem_cons_self, hk]) n h' hn]
    · rename_i h'
      split
      · rename_i b l hf
        obtain ⟨_, h1, h2⟩ := slot_name hf
        have := (chainNames_cons hc).1 b h1
        rw [h2] at this
        exact (hG.fresh m u hu k hk n hn this).elim
      · obtain ⟨b, hb, rfl⟩ := he
        rcases List.mem_cons.mp hb with rfl | hb
        · exact (h' hn).elim
        · exact chainLook_gen hG hu hk hn (fun b hb => h b (List.mem_cons_of_mem _ hb))
            (chainNames_cons hc).2 ⟨b, hb, rfl⟩

/-- The emitted code reaches its own names. -/
theorem genCheck_ok (hG : Hygienic G p) {env : REnv} {u : CompUnit} (hu : p[env.site.m]? = some u)
    (h : ∀ a ∈ env.site.chain, a.key.comp = env.site.m) (hc : ChainNames u env.site.chain)
    (hl : ∀ x ∈ env.locals, x.1 ∈ userNames u) : genCheck G env = true := by
  unfold genCheck
  rw [List.all_eq_true]
  intro a ha
  rw [List.all_eq_true]
  intro n hn
  rw [decide_eq_true_eq]
  unfold look
  cases hx : env.locals.lookup n with
  | some l => exact (hG.fresh _ u hu a.key (h a ha) n hn (hl _ (lookup_mem hx))).elim
  | none => exact chainLook_gen hG hu (h a ha) hn h hc ⟨a, ha, rfl⟩

theorem userNames_code {u : CompUnit} {o : FragOcc} (ho : o ∈ occs u.st u.comp) {n : String}
    (h : n ∈ u.codes.names o.js) : n ∈ userNames u :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨o, ho, h⟩)

theorem SiteOk.chainNames {s : Site} {u : CompUnit} (hu : p[s.m]? = some u) (h : SiteOk p σ s) :
    ChainNames u s.chain := by
  obtain ⟨u', h1, ⟨o, h2, _, h3⟩, _⟩ := h
  rw [hu] at h1; cases h1
  intro n hn
  rw [← h3] at hn
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨o, h2, hn⟩))

theorem SiteOk.user {s : Site} {u : CompUnit} (hu : p[s.m]? = some u) (h : SiteOk p σ s)
    {ns : List String} (hn : NamesOk p s ns) : ∀ n ∈ ns, n ∈ userNames u := by
  obtain ⟨u', h1, ⟨o, h2, h3, _⟩, _⟩ := h
  rw [hu] at h1; cases h1
  intro n hx
  exact userNames_code h2 (by rw [h3]; exact hn u hu n hx)

/-- A name of the component denotes the same with and without the generated names. -/
theorem look_user (hG : Hygienic G p) (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {n : String}
    (hn : NamesOk p env.site [n]) : look G env n = look noGen env n := by
  obtain ⟨u, hu, _⟩ := id h.1
  unfold look
  rw [chainLook_user hG hu (h.1.user hu hn n List.mem_cons_self)
    fun a ha => ((h.1.choose_spec.2.2).mem g a ha).2.1]

theorem envCheck (hG : Hygienic G p) (g : Good p σ) {env : REnv} (h : EnvOk p σ env) :
    genCheck G env = true := by
  obtain ⟨u, hu, _⟩ := id h.1
  refine genCheck_ok hG hu (fun a ha => ((h.1.choose_spec.2.2).mem g a ha).2.1) (h.1.chainNames hu) ?_
  intro x hx
  exact h.1.user hu h.2.1 _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- The cell that a name denotes exists. -/
theorem look_cell (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {n : String} {l : Loc}
    (hl : look noGen env n = .local l ∨ look noGen env n = .cell l) : ∃ c, σ.heap[l]? = some c := by
  have key : ∀ {ch : List Act}, (∀ a ∈ ch, ActOk σ a) → chainLook noGen ch n = .cell l →
      ∃ c, σ.heap[l]? = some c := by
    intro ch
    induction ch with
    | nil => intro _ h; cases h
    | cons a ch ih =>
      intro ha h
      simp only [chainLook, noGen, List.not_mem_nil, ite_false] at h
      split at h
      · rename_i b l' hf
        cases h
        obtain ⟨c, hc, _⟩ := (ha a List.mem_cons_self).2 _ (slot_name hf).1
        exact ⟨c, hc⟩
      · exact ih (fun b hb => ha b (List.mem_cons_of_mem _ hb)) h
  have key' : ∀ {ch : List Act}, chainLook noGen ch n ≠ .local l := by
    intro ch
    induction ch with
    | nil => intro h; cases h
    | cons a ch ih =>
      simp only [chainLook, noGen, List.not_mem_nil, ite_false]
      split
      · intro h; cases h
      · exact ih
  unfold look at hl
  cases hx : env.locals.lookup n with
  | some l' =>
    rw [hx] at hl
    simp only [Target.local.injEq, reduceCtorEq, or_false] at hl
    subst hl
    exact h.2.2 _ (lookup_mem hx)
  | none =>
    rw [hx] at hl
    rcases hl with hl | hl
    · exact (key' hl).elim
    · exact key (fun a ha => ((h.1.choose_spec.2.2).mem g a ha).1) hl

theorem NamesOk.sub {s : Site} {ns ns' : List String} (h : NamesOk p s ns) (hs : ∀ n ∈ ns', n ∈ ns) :
    NamesOk p s ns' := fun u hu n hn => h u hu n (hs n hn)

/-- Reading a reference. -/
theorem tri_readRef (hG : Hygienic G p) (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {n : String}
    (hn : NamesOk p env.site [n]) (t : Bool) :
    Tri p σ (readRef G env n t) (readRef noGen env n t) (fun v σ' => VOk p σ' v) := by
  unfold readRef
  rw [look_user hG g h hn]
  cases hl : look noGen env n with
  | «local» l => exact (tri_cellVal g l).weaken fun v σ' _ e hv => hv.2.1.mono e
  | cell l =>
    refine .bind (tri_cellVal g l) fun v σ₁ g₁ e₁ hv => ?_
    obtain ⟨rfl, hv, hw⟩ := hv
    have hc : chainLook noGen env.site.chain n = .cell l := by
      unfold look at hl
      split at hl
      · cases hl
      · exact hl
    refine .bind (tri_record g₁ (fun _ _ => by simp) ⟨h.1, hn, hc, hw⟩) fun _ σ₂ g₂ e₂ _ => ?_
    exact .pure g₂ (hv.mono e₂)
  | gen k => exact .fail g
  | unresolved =>
    have hc : chainLook noGen env.site.chain n = .unresolved := by
      unfold look at hl
      split at hl
      · cases hl
      · exact hl
    refine .get (.bind (tri_record g (fun _ _ => by simp) ⟨h.1, hn, hc⟩) fun _ σ₂ g₂ e₂ _ => ?_)
    cases hg : σ.globals.lookup n with
    | some v => exact .pure g₂ ((g.globals _ (lookup_mem hg)).mono e₂)
    | none => exact .ite (fun _ => .pure g₂ trivial) (fun _ => .fail g₂)

/-- Writing a reference. -/
theorem tri_writeRef (hG : Hygienic G p) (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {n : String}
    (hn : NamesOk p env.site [n]) {v : Value} (hv : VOk p σ v) :
    Tri p σ (writeRef G env n v) (writeRef noGen env n v) Any := by
  unfold writeRef
  rw [look_user hG g h hn]
  have hput : ∀ l, look noGen env n = .local l ∨ look noGen env n = .cell l →
      Tri p σ (M.bind (cellVal l) fun _ => put l v) (M.bind (cellVal l) fun _ => put l v) Any := by
    intro l hl
    obtain ⟨c, hc⟩ := look_cell g h hl
    refine .bind (tri_cellVal g l) fun _ σ₁ g₁ e₁ h₁ => ?_
    obtain ⟨rfl, _⟩ := h₁
    exact tri_put g₁ hc hv
  cases hl : look noGen env n with
  | «local» l => exact hput l (.inl hl)
  | cell l => exact hput l (.inr hl)
  | gen k => exact .fail g
  | unresolved =>
    unfold Tri
    cases hg : σ.globals.lookup n with
    | some w => simp only [hg]; exact ⟨trivial, (tri_setGlobal g hv).1, (tri_setGlobal g hv).2, fun _ _ => trivial⟩
    | none => simp only [hg]; exact ⟨trivial, g, .refl _, fun _ h => by cases h⟩

/-- Initializing the variable of a declaration. -/
theorem tri_initRef (hG : Hygienic G p) (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {n : String}
    (hn : NamesOk p env.site [n]) {v : Value} (hv : VOk p σ v) :
    Tri p σ (initRef G env n v) (initRef noGen env n v) Any := by
  unfold initRef
  rw [look_user hG g h hn]
  cases hl : look noGen env n with
  | «local» l => obtain ⟨c, hc⟩ := look_cell g h (.inl hl); exact tri_put g hc hv
  | cell l => obtain ⟨c, hc⟩ := look_cell g h (.inr hl); exact tri_put g hc hv
  | gen k => exact .fail g
  | unresolved => exact .fail g

theorem declared_names : ∀ (s : Stmt), ∀ x ∈ s.declared, x.1 ∈ s.names
  | .seq a b, x, h => by
    simp only [Stmt.declared, List.mem_append] at h
    simp only [Stmt.names, List.mem_append]
    exact h.imp (declared_names a x) (declared_names b x)
  | .decl v n e, x, h => by
    simp only [Stmt.declared, List.mem_singleton] at h; subst h; exact List.mem_cons_self
  | .func n ps b, x, h => by
    simp only [Stmt.declared, List.mem_singleton] at h; subst h; exact List.mem_cons_self
  | .skip, _, h | .expr _, _, h | .ret _, _, h | .attempt _, _, h => by cases h

theorem functions_names : ∀ (s : Stmt), ∀ x ∈ s.functions, ∀ n ∈ x.1 :: (x.2.1 ++ x.2.2.names), n ∈ s.names
  | .seq a b, x, h, n, hn => by
    simp only [Stmt.functions, List.mem_append] at h
    simp only [Stmt.names, List.mem_append]
    exact h.imp (functions_names a x · n hn) (functions_names b x · n hn)
  | .func n ps b, x, h, _, hn => by
    simp only [Stmt.functions, List.mem_singleton] at h; subst h; exact hn
  | .skip, _, h, _, _ | .expr _, _, h, _, _ | .ret _, _, h, _, _ | .attempt _, _, h, _, _
  | .decl _ _ _, _, h, _, _ => by cases h

theorem tri_hoist (hG : Hygienic G p) (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {s : Stmt}
    (hs : NamesOk p env.site s.names) : Tri p σ (hoist G env s) (hoist noGen env s) Any := by
  refine .forEach g fun x hx σ' g' e => ?_
  have hn := functions_names s x hx
  refine tri_initRef hG g' (h.mono e) (hs.sub fun n hn' => hn n ?_)
    ⟨h.mono e, hs.sub fun n hn' => hn n (List.mem_cons_of_mem _ hn')⟩
  rw [List.mem_singleton] at hn'; subst hn'; exact List.mem_cons_self

theorem tri_enterFunction (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {ps : List String} {body : Stmt}
    (hs : NamesOk p env.site (ps ++ body.names)) {arg : Option Value} (ha : ∀ v, arg = some v → VOk p σ v) :
    Tri p σ (enterFunction env ps body arg) (enterFunction env ps body arg)
      (fun env' σ' => EnvOk p σ' env' ∧ env'.site = env.site) := by
  unfold enterFunction
  refine .bind (tri_newCells g _ _ _) fun ls σ₁ g₁ e₁ h₁ => ?_
  obtain ⟨_, _, _, rfl, hc⟩ := h₁
  have hls : ∀ l ∈ List.range' σ.heap.length ((ps ++ body.declared.map (·.1)).map (fun x => (⟨x, default⟩ : Ident))).length,
      ∃ c, σ₁.heap[l]? = some c := by
    intro l hl
    rw [List.mem_range'] at hl
    obtain ⟨k, hk, rfl⟩ := hl
    obtain ⟨c, h1, _⟩ := hc k _ (List.getElem?_eq_getElem hk)
    exact ⟨c, by simpa using h1⟩
  have hput : ∀ σ₂, Good p σ₂ → Ext σ₁ σ₂ → ∀ l ∈ List.range' σ.heap.length
      ((ps ++ body.declared.map (·.1)).map (fun x => (⟨x, default⟩ : Ident))).length, ∀ v, VOk p σ₂ v →
      Tri p σ₂ (put l v) (put l v) Any := by
    intro σ₂ g₂ e₂ l hl v hv
    obtain ⟨c, hc⟩ := hls l hl
    obtain ⟨c', hc', _⟩ := e₂.heap _ _ hc
    exact tri_put g₂ hc' hv
  refine .bind (.forEach g₁ fun x hx σ₂ g₂ e₂ => ?_) fun _ σ₂ g₂ e₂ _ =>
    .bind (.forEach g₂ fun x hx σ₃ g₃ e₃ => ?_) fun _ σ₃ g₃ e₃ _ => .pure g₃ ⟨⟨h.1.mono ((e₁.trans e₂).trans e₃), ?_, ?_⟩, rfl⟩
  · refine hput σ₂ g₂ e₂ _ (List.of_mem_zip hx).1 _ ?_
    split
    · cases arg with
      | none => trivial
      | some v => exact ((ha v rfl).mono e₁).mono e₂
    · trivial
  · refine .ite (fun _ => ?_) (fun _ => .pure g₃ trivial)
    exact hput σ₃ g₃ (e₂.trans e₃) _ (List.mem_of_mem_drop (List.of_mem_zip hx).1) _ trivial
  · intro u hu n hn
    simp only [List.map_append, List.mem_append, List.mem_map] at hn
    rcases hn with ⟨x, hx, rfl⟩ | hn
    · refine hs u hu _ ?_
      rcases List.mem_append.mp (List.of_mem_zip hx).1 with h' | h'
      · exact List.mem_append_left _ h'
      · obtain ⟨y, hy, he⟩ := List.mem_map.mp h'
        rw [← he]
        exact List.mem_append_right _ (declared_names body y hy)
    · exact h.2.1 u hu n (List.mem_map.mpr hn)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨c, hc⟩ := hls _ (List.of_mem_zip hx).2
      obtain ⟨c', hc', _⟩ := (e₂.trans e₃).heap _ _ hc
      exact ⟨c', hc'⟩
    · exact (h.mono ((e₁.trans e₂).trans e₃)).2.2 x hx

theorem vok_add {v w x : Value} (h : addVals v w = some x) : VOk p σ x := by
  unfold addVals at h
  split at h <;> cases h <;> trivial

theorem vok_eq {v w x : Value} (h : eqVals v w = some x) : VOk p σ x := by
  unfold eqVals at h
  split at h <;> cases h
  trivial

/-- **Evaluation keeps the invariant and does not observe generated names.** -/
theorem tri_eval (hG : Hygienic G p) : ∀ (f : Nat),
    (∀ (σ : St) (env : REnv) (e : Expr), Good p σ → EnvOk p σ env → NamesOk p env.site e.names →
      Tri p σ (eval G f env e) (eval noGen f env e) (fun v σ' => VOk p σ' v)) ∧
    (∀ (σ : St) (env : REnv) (s : Stmt), Good p σ → EnvOk p σ env → NamesOk p env.site s.names →
      Tri p σ (exec G f env s) (exec noGen f env s) (fun r σ' => ∀ v, r = some v → VOk p σ' v)) ∧
    (∀ (σ : St) (v : Value) (arg : Option Value), Good p σ → VOk p σ v → (∀ w, arg = some w → VOk p σ w) →
      Tri p σ (call G f v arg) (call noGen f v arg) (fun v σ' => VOk p σ' v))
  | 0 => ⟨fun _ _ _ g _ _ => .fail g, fun _ _ _ g _ _ => .fail g, fun _ _ _ g _ _ => .fail g⟩
  | f + 1 => by
    obtain ⟨ihe, ihs, ihc⟩ := tri_eval hG f
    refine ⟨?_, ?_, ?_⟩
    · intro σ env e g h hn
      have one : ∀ {n : String}, n ∈ e.names → NamesOk p env.site [n] := fun hx =>
        hn.sub fun n' h' => by rw [List.mem_singleton] at h'; subst h'; exact hx
      cases e with
      | lit | list => exact .pure g trivial
      | ref n => exact tri_readRef hG g h hn false
      | typeof_ n =>
        exact .bind (tri_readRef hG g h hn true) fun v σ₁ g₁ _ _ => .pure g₁ trivial
      | assign n e =>
        refine .bind (ihe σ env e g h (hn.sub fun _ h => List.mem_cons_of_mem _ h)) fun v σ₁ g₁ e₁ hv => ?_
        exact .bind (tri_writeRef hG g₁ (h.mono e₁) (one List.mem_cons_self) hv) fun _ σ₂ g₂ e₂ _ =>
          .pure g₂ (hv.mono e₂)
      | compound n e =>
        refine .bind (tri_readRef hG g h (one List.mem_cons_self) false) fun old σ₀ g₀ e₀ _ => ?_
        refine .bind (ihe σ₀ env e g₀ (h.mono e₀) (hn.sub fun _ h => List.mem_cons_of_mem _ h)) fun v σ₁ g₁ e₁ hv => ?_
        refine .bind (.orFail (Q := fun a s => VOk p s a) g₁ fun a ha => vok_add ha) fun w σ₂ g₂ e₂ hw => ?_
        exact .bind (tri_writeRef hG g₂ (((h.mono e₀).mono e₁).mono e₂) (one List.mem_cons_self) hw)
          fun _ σ₃ g₃ e₃ _ => .pure g₃ (hw.mono e₃)
      | update n d pre =>
        refine .bind (tri_readRef hG g h hn false) fun old σ₁ g₁ e₁ _ => ?_
        cases old with
        | lit l =>
          cases l with
          | num k =>
            exact .bind (tri_writeRef hG g₁ (h.mono e₁) hn trivial) fun _ σ₂ g₂ _ _ => .pure g₂ trivial
          | _ => exact .fail g₁
        | _ => exact .fail g₁
      | add a b =>
        refine .bind (ihe σ env a g h (hn.sub fun _ h => List.mem_append_left _ h)) fun v σ₁ g₁ e₁ _ => ?_
        refine .bind (ihe σ₁ env b g₁ (h.mono e₁) (hn.sub fun _ h => List.mem_append_right _ h)) fun w σ₂ g₂ _ _ => ?_
        exact .orFail g₂ fun a ha => vok_add ha
      | eq a b =>
        refine .bind (ihe σ env a g h (hn.sub fun _ h => List.mem_append_left _ h)) fun v σ₁ g₁ e₁ _ => ?_
        refine .bind (ihe σ₁ env b g₁ (h.mono e₁) (hn.sub fun _ h => List.mem_append_right _ h)) fun w σ₂ g₂ _ _ => ?_
        exact .orFail g₂ fun a ha => vok_eq ha
      | cond c a b =>
        refine .bind (ihe σ env c g h (hn.sub fun _ h => List.mem_append_left _ h)) fun v σ₁ g₁ e₁ _ => ?_
        exact .ite
          (fun _ => ihe σ₁ env a g₁ (h.mono e₁) (hn.sub fun _ h => List.mem_append_right _ (List.mem_append_left _ h)))
          (fun _ => ihe σ₁ env b g₁ (h.mono e₁) (hn.sub fun _ h => List.mem_append_right _ (List.mem_append_right _ h)))
      | seq a b =>
        refine .bind (ihe σ env a g h (hn.sub fun _ h => List.mem_append_left _ h)) fun v σ₁ g₁ e₁ _ => ?_
        exact ihe σ₁ env b g₁ (h.mono e₁) (hn.sub fun _ h => List.mem_append_right _ h)
      | arrow ps b => exact .pure g ⟨h, hn⟩
      | call0 e =>
        refine .bind (ihe σ env e g h hn) fun v σ₁ g₁ e₁ hv => ?_
        exact ihc σ₁ v none g₁ hv fun _ h => by cases h
      | call1 e a =>
        refine .bind (ihe σ env e g h (hn.sub fun _ h => List.mem_append_left _ h)) fun v σ₁ g₁ e₁ hv => ?_
        refine .bind (ihe σ₁ env a g₁ (h.mono e₁) (hn.sub fun _ h => List.mem_append_right _ h)) fun w σ₂ g₂ e₂ hw => ?_
        exact ihc σ₂ v (some w) g₂ (hv.mono e₂) fun _ h => by cases h; exact hw
      | log e =>
        refine .bind (ihe σ env e g h hn) fun v σ₁ g₁ e₁ _ => ?_
        exact .bind (tri_say g₁ v) fun _ σ₂ g₂ _ _ => .pure g₂ trivial
    · intro σ env s g h hn
      cases s with
      | skip | func => exact .pure g fun _ h => by cases h
      | seq a b =>
        refine .bind (ihs σ env a g h (hn.sub fun _ h => List.mem_append_left _ h)) fun r σ₁ g₁ e₁ hr => ?_
        cases r with
        | some v => exact .pure g₁ hr
        | none => exact ihs σ₁ env b g₁ (h.mono e₁) (hn.sub fun _ h => List.mem_append_right _ h)
      | expr e =>
        exact .bind (ihe σ env e g h hn) fun v σ₁ g₁ e₁ _ => .pure g₁ fun _ h => by cases h
      | decl v n e =>
        refine .bind (ihe σ env e g h (hn.sub fun _ h => List.mem_cons_of_mem _ h)) fun v σ₁ g₁ e₁ hv => ?_
        refine .bind (tri_initRef hG g₁ (h.mono e₁) (hn.sub fun n' h' => ?_) hv) fun _ σ₂ g₂ _ _ =>
          .pure g₂ fun _ h => by cases h
        rw [List.mem_singleton] at h'; subst h'; exact List.mem_cons_self
      | ret e =>
        exact .bind (ihe σ env e g h hn) fun v σ₁ g₁ e₁ hv => .pure g₁ fun _ h => by cases h; exact hv
      | attempt s => exact tri_attempt (ihs σ env s g h hn) fun _ _ h => by cases h
    · intro σ v arg g hv ha
      cases v with
      | clo env ps body =>
        refine .bind (tri_enterFunction g hv.1 hv.2 ha) fun env' σ₁ g₁ e₁ h₁ => ?_
        obtain ⟨h', hs⟩ := h₁
        rw [envCheck hG g₁ h', envCheck (hygienic_noGen p) g₁ h']
        have hb : NamesOk p env'.site body.names := by
          rw [hs]; exact hv.2.sub fun _ h => List.mem_append_right _ h
        refine .bind (tri_hoist hG g₁ h' hb) fun _ σ₂ g₂ e₂ _ => ?_
        refine .bind (ihs σ₂ env' body g₂ (h'.mono e₂) hb) fun r σ₃ g₃ e₃ hr => .pure g₃ ?_
        cases r with
        | none => trivial
        | some v => exact hr v rfl
      | _ => exact .fail g

end

end SvelteStatic.Pkg03Scoping07
