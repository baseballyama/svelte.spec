/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-06: the theorems on the model of
  `Pkg18SsrHydration06.lean`.

  * `hydrate_as_mount`, `hydrate_error_as_mount`, `recover_as_mount` (api.hydrate.options): with the
    same `props`, `context` and `transformError`, a successful hydration gives the instances, the
    exports objects, the state, the DOM and the boundary tasks of `mount`; a user exception
    during hydration is the one of `mount`; a recovery is a `mount` with these options.
  * `hydrate_boundary_error`, `settle_events` (api.hydrate.options): an error of the content of a
    boundary during hydration gives `onerror` and the `failed` snippet the result of
    `transformError`.
  * `returns_live`, `ret_read`, `ret_set` (api.hydrate.returns): `hydrate` returns the exports object
    of the live root instance, also after a recovery.
  * `legacy_methods`, `legacy_methods_refs`, `legacy_methods_iff` (api.misuse.legacy-methods).
  * `new_mount`, `new_hydrate`, `new_only`, `new_only_hydrate` (api.misuse.new).
-/
import SvelteSSR.Pkg18SsrHydration06

namespace SvelteSSR.Pkg18SsrHydration06

open SvelteRender.Comp (CMap cset cget inherit ctxMap TF OnErr BEv BRec bHandle)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## hydrate and mount instantiate the same tree -/

mutual
/-- An instance without the identities of its nodes. -/
def er : IT V → IT V
  | .text _ r => .text 0 r
  | .lit _ s => .lit 0 s
  | .el _ tag kids => .el 0 tag (erL kids)
  | .comp i fl obj this kids => .comp i fl obj this (erL kids)
  | .boundary st oe failed kids => .boundary st oe failed (erL kids)
/-- `er` of each instance. -/
def erL : List (IT V) → List (IT V)
  | [] => []
  | t :: ts => er t :: erL ts
end

/-- The same state, apart from the next node to create. -/
def SEq (s s' : S V) : Prop := s.nextI = s'.nextI ∧ s.cells = s'.cells

/-- The hydrating result `x` is a hydration mismatch, or agrees with the mounting result `x'`: the
    same exception, or values related by `R`. -/
def Sim {α β : Type} (R : α → β → Prop) (x : Res V α) (x' : Res V β) : Prop :=
  x.2 = .error .mismatch ∨ (SEq x.1 x'.1 ∧ match x.2, x'.2 with
    | .ok a, .ok b => R a b
    | .error (.err e), .error (.err e') => e = e'
    | _, _ => False)

theorem sim_bind {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {x : Res V α} {x' : Res V β}
    {f : α → S V → Res V γ} {f' : β → S V → Res V δ} (h : Sim R x x')
    (hf : ∀ a b s s', R a b → SEq s s' → Sim Q (f a s) (f' b s')) : Sim Q (bindR x f) (bindR x' f') := by
  obtain ⟨s, r⟩ := x
  obtain ⟨s', r'⟩ := x'
  rcases h with h | ⟨h1, h2⟩
  · simp only at h; subst h; exact .inl rfl
  · match r, r', h2 with
    | .ok a, .ok b, h2 => exact hf a b s s' h2 h1
    | .error (.err e), .error (.err e'), h2 => exact .inr ⟨h1, h2⟩

theorem sim_catch {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {x : Res V α} {x' : Res V β}
    {f : α → S V → Res V γ} {f' : β → S V → Res V δ} {g : Er V → S V → Res V γ}
    {g' : Er V → S V → Res V δ} (ab : Bool) (h : Sim R x x')
    (hf : ∀ a b s s', R a b → SEq s s' → Sim Q (f a s) (f' b s'))
    (hg : ∀ e s s', SEq s s' → Sim Q (g e s) (g' e s')) :
    Sim Q (catchR x ab f g) (catchR x' ab f' g') := by
  obtain ⟨s, r⟩ := x
  obtain ⟨s', r'⟩ := x'
  rcases h with h | ⟨h1, h2⟩
  · simp only at h; subst h; exact .inl rfl
  · match r, r', h2 with
    | .ok a, .ok b, h2 => exact hf a b s s' h2 h1
    | .error (.err e), .error (.err e'), h2 =>
      subst h2
      unfold catchR
      cases ab
      · exact .inr ⟨h1, rfl⟩
      · exact hg e s s' h1

/-- The result of hydrating agrees with that of mounting: the same tree without node identities. -/
def RI (a : IT V × Cur) (b : IT V × Cur) : Prop := er a.1 = er b.1 ∧ b.2 = none
/-- `RI` for lists. -/
def RL (a : List (IT V) × Cur) (b : List (IT V) × Cur) : Prop := erL a.1 = erL b.1 ∧ b.2 = none

mutual
theorem inst_sim (env : Env V) : ∀ (t : Tm V) (chain : List (Option (CMap String V)))
    (ps : List (String × Rd V)) (self : Nat) (c : Cur) (s s' : S V), SEq s s' →
    Sim RI (inst env chain ps self t c s) (inst env chain ps self t none s')
  | .text e, chain, ps, self, c, s, s', h => by
    simp only [inst]
    split
    · exact .inr ⟨h, by simp [RI, er]⟩
    · exact .inr ⟨h, by simp [RI, er]⟩
  | .el tag kids, chain, ps, self, c, s, s', h => by
    have key : ∀ (c' : Cur) (s1 s1' : S V) (i' i : Nat) (f : List (IT V) × Cur → S V → Res V (IT V × Cur)),
        SEq s1 s1' →
        (∀ a s2, (f a s2).2 = .error .mismatch ∨ ∃ rest, f a s2 = (s2, .ok (.el i tag a.1, rest))) →
        Sim RI (bindR (instL env chain ps self kids c' s1) f)
          (bindR (instL env chain ps self kids none s1') fun a s' => (s', .ok (.el i' tag a.1, none))) := by
      intro c' s1 s1' i i' f h1 hf
      refine sim_bind (instL_sim env kids chain ps self c' s1 s1' h1) ?_
      intro a b s2 s2' hab hs
      rcases hf a s2 with e | ⟨rest, e⟩
      · exact .inl e
      · rw [e]; exact .inr ⟨hs, by simp [RI, er, hab.1]⟩
    simp only [inst]
    split
    · exact key none _ _ _ _ _ h (fun a s2 => .inr ⟨_, rfl⟩)
    · split
      · rename_i i t ks rest ht
        refine key _ _ _ _ i _ h (fun a s2 => ?_)
        split
        · exact .inr ⟨_, rfl⟩
        · exact .inl rfl
      · exact .inl rfl
    · exact .inl rfl
  | .comp fl props exports script body this, chain, ps, self, c, s, s', h => by
    simp only [inst, ← h.1, ← h.2]
    split
    · exact .inr ⟨⟨rfl, rfl⟩, rfl⟩
    · split
      · exact .inr ⟨⟨rfl, rfl⟩, rfl⟩
      · refine sim_bind (instL_sim env body _ _ _ c _ _ ⟨by simp, rfl⟩) ?_
        intro a b s2 s2' hab hs
        exact .inr ⟨hs, by simp [RI, er, hab.1, hab.2]⟩
  | .boundary oe failed body, chain, ps, self, c, s, s', h => by
    simp only [inst]
    split
    · refine sim_catch _ (instL_sim env body _ _ _ none _ _ h) ?_ ?_
      · intro a b s2 s2' hab hs; exact .inr ⟨hs, by simp [RI, er, hab.1]⟩
      · intro e s2 s2' hs; exact .inr ⟨hs, by simp [RI]⟩
    · refine sim_catch _ (instL_sim env body _ _ _ _ _ _ h) ?_ ?_
      · intro a b s2 s2' hab hs
        split
        · exact .inr ⟨hs, by simp [RI, er, hab.1]⟩
        · exact .inl rfl
      · intro e s2 s2' hs
        split
        · exact .inr ⟨hs, by simp [RI]⟩
        · exact .inl rfl
    · exact .inl rfl
theorem instL_sim (env : Env V) : ∀ (ts : List (Tm V)) (chain : List (Option (CMap String V)))
    (ps : List (String × Rd V)) (self : Nat) (c : Cur) (s s' : S V), SEq s s' →
    Sim RL (instL env chain ps self ts c s) (instL env chain ps self ts none s')
  | [], chain, ps, self, c, s, s', h => by
    simp only [instL]; exact .inr ⟨h, by simp [RL]⟩
  | t :: ts, chain, ps, self, c, s, s', h => by
    simp only [instL]
    refine sim_bind (inst_sim env t chain ps self c s s' h) ?_
    intro a b s2 s2' hab hs
    rw [hab.2]
    refine sim_bind (instL_sim env ts chain ps self a.2 s2 s2' hs) ?_
    intro a' b' s3 s3' hab' hs'
    exact .inr ⟨hs', by simp [RL, erL, hab.1, hab'.1, hab'.2]⟩
end

/-! ## What does not depend on the identities of the nodes -/

mutual
theorem shown_er (rd : Rd V → String) : ∀ t : IT V, shown rd (er t) = shown rd t
  | .text _ _ => rfl
  | .lit _ _ => rfl
  | .el _ _ kids => by simp [er, shown, shownL_er rd kids]
  | .comp _ _ _ _ kids => by simp [er, shown, shownL_er rd kids]
  | .boundary _ _ _ kids => by simp [er, shown, shownL_er rd kids]
theorem shownL_er (rd : Rd V → String) : ∀ ts : List (IT V), shownL rd (erL ts) = shownL rd ts
  | [] => rfl
  | t :: ts => by simp [erL, shownL, shown_er rd t, shownL_er rd ts]
end

mutual
theorem comps_er : ∀ t : IT V, comps (er t) = comps t
  | .text _ _ => rfl
  | .lit _ _ => rfl
  | .el _ _ kids => by simp [er, comps, compsL_er kids]
  | .comp _ _ _ _ kids => by simp [er, comps, compsL_er kids]
  | .boundary _ _ _ kids => by simp [er, comps, compsL_er kids]
theorem compsL_er : ∀ ts : List (IT V), compsL (erL ts) = compsL ts
  | [] => rfl
  | t :: ts => by simp [erL, compsL, comps_er t, compsL_er ts]
end

mutual
theorem ftNode_er (w : String) : ∀ (f : Ft) (n n' : Nat),
    er (ftNode (V := V) w f n).1 = er (ftNode w f n').1
  | .text _, _, _ => rfl
  | .err, _, _ => rfl
  | .el _ kids, n, n' => by simp [ftNode, er, ftList_er w kids (n + 1) (n' + 1)]
theorem ftList_er (w : String) : ∀ (fs : List Ft) (n n' : Nat),
    erL (ftList (V := V) w fs n).1 = erL (ftList w fs n').1
  | [], _, _ => rfl
  | f :: fs, n, n' => by
    simp only [ftList, erL]
    rw [ftNode_er w f n n', ftList_er w fs _ (ftNode (V := V) w f n').2]
end

mutual
theorem settleT_er (o : Opts V) (showE : Er V → String) : ∀ (t : IT V) (n n' : Nat),
    er (settleT o showE t n).1 = er (settleT o showE (er t) n').1 ∧
      (settleT o showE t n).2.2 = (settleT o showE (er t) n').2.2
  | .text _ _, _, _ => ⟨rfl, rfl⟩
  | .lit _ _, _, _ => ⟨rfl, rfl⟩
  | .el _ _ kids, n, n' => by
    have h := settleL_er o showE kids n n'
    exact ⟨by simp [settleT, er, h.1], h.2⟩
  | .comp _ _ _ _ kids, n, n' => by
    have h := settleL_er o showE kids n n'
    exact ⟨by simp [settleT, er, h.1], h.2⟩
  | .boundary .content oe failed kids, n, n' => by
    have h := settleL_er o showE kids n n'
    exact ⟨by simp [settleT, er, h.1], h.2⟩
  | .boundary .done oe failed kids, n, n' => by
    refine ⟨?_, rfl⟩
    simp only [settleT, er]
    rw [erL_erL]
  | .boundary (.caught e) oe failed kids, n, n' => by
    simp only [settleT, er]
    split
    · exact ⟨by simp only [er]; rw [ftList_er _ _ n n'], rfl⟩
    · exact ⟨rfl, rfl⟩
theorem settleL_er (o : Opts V) (showE : Er V → String) : ∀ (ts : List (IT V)) (n n' : Nat),
    erL (settleL o showE ts n).1 = erL (settleL o showE (erL ts) n').1 ∧
      (settleL o showE ts n).2.2 = (settleL o showE (erL ts) n').2.2
  | [], _, _ => ⟨rfl, rfl⟩
  | t :: ts, n, n' => by
    have h1 := settleT_er o showE t n n'
    have h2 := settleL_er o showE ts (settleT o showE t n).2.1 (settleT o showE (er t) n').2.1
    exact ⟨by simp [settleL, erL, h1.1, h2.1], by simp [settleL, erL, h1.2, h2.2]⟩
theorem er_er : ∀ t : IT V, er (er t) = er t
  | .text _ _ => rfl
  | .lit _ _ => rfl
  | .el _ _ kids => by simp [er, erL_erL kids]
  | .comp _ _ _ _ kids => by simp [er, erL_erL kids]
  | .boundary _ _ _ kids => by simp [er, erL_erL kids]
theorem erL_erL : ∀ ts : List (IT V), erL (erL ts) = erL ts
  | [] => rfl
  | t :: ts => by simp [erL, er_er t, erL_erL ts]
end

/-- Trees that differ only in the identities of their nodes have the same boundary tasks and the
    same tree after them. -/
theorem settle_congr (o : Opts V) (showE : Er V → String) {t t' : IT V} (h : er t = er t') (n n' : Nat) :
    er (settleT o showE t n).1 = er (settleT o showE t' n').1 ∧
      (settleT o showE t n).2.2 = (settleT o showE t' n').2.2 := by
  have h1 := settleT_er o showE t n 0
  have h2 := settleT_er o showE t' n' 0
  rw [h] at h1
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-! ## Facts on every instantiation -/

mutual
/-- Whether a template calls, in some instance script, a component with `new` that throws
    (api.misuse.new). -/
def badNew : Tm V → Bool
  | .text _ => false
  | .el _ kids => badNewL kids
  | .comp _ _ _ script body _ => badScript script || badNewL body
  | .boundary _ _ body => badNewL body
/-- `badNew` of some node. -/
def badNewL : List (Tm V) → Bool
  | [] => false
  | t :: ts => badNew t || badNewL ts
/-- A script with a `new C()` that throws. -/
def badScript : List (Stm V) → Bool
  | [] => false
  | .construct fl :: ss => (checkTarget fl true).isSome || badScript ss
  | _ :: ss => badScript ss
end

mutual
/-- No component of the template exports a name of the class API (`export { x as $set }`). -/
def clean : Tm V → Prop
  | .text _ => True
  | .el _ kids => cleanL kids
  | .comp _ _ exports _ body _ => (∀ p ∈ exports, p.1 ∉ legacyNames) ∧ cleanL body
  | .boundary _ _ body => cleanL body
/-- `clean` of each node. -/
def cleanL : List (Tm V) → Prop
  | [] => True
  | t :: ts => clean t ∧ cleanL ts
end

/-- The exports object of an instance is the one that its component makes for it. -/
def Good (c : Nat × Fl × Obj × Option String) : Prop :=
  ∃ names : List String, c.2.2.1 = mkObj c.2.1 c.1 names ∧ ∀ n ∈ names, n ∉ legacyNames

/-- What holds after an instantiation from the state `s` with the cursor `c`. -/
structure Post {α : Type} (cs : α → List (Nat × Fl × Obj × Option String)) (cl : Prop) (bad : Bool)
    (c : Cur) (s : S V) (r : Res V (α × Cur)) : Prop where
  mono : s.nextI ≤ r.1.nextI
  good : ∀ a, r.2 = .ok a → cl → ∀ x ∈ cs a.1, Good x
  code : ∀ k, r.2 = .error (.err (.svelte k)) → k = "component_api_invalid_new" ∧ bad = true
  cur : c = none → ∀ a, r.2 = .ok a → a.2 = none
  noMis : c = none → r.2 ≠ .error .mismatch

theorem post_ok {α : Type} {cs : α → List (Nat × Fl × Obj × Option String)} {cl : Prop} {bad : Bool}
    {c : Cur} {s s' : S V} {a : α} {c' : Cur} (h : s.nextI ≤ s'.nextI) (hg : cl → ∀ x ∈ cs a, Good x)
    (hc : c = none → c' = none) : Post cs cl bad c s (s', .ok (a, c')) :=
  ⟨h, fun b hb => (by cases hb; exact hg), fun k hk => (by cases hk), fun hn b hb => (by cases hb; exact hc hn),
    fun _ h => by cases h⟩

theorem post_mis {α : Type} {cs : α → List (Nat × Fl × Obj × Option String)} {cl : Prop} {bad : Bool}
    {c : Cur} {s s' : S V} (h : s.nextI ≤ s'.nextI) (hc : c ≠ none) :
    Post (α := α) cs cl bad c s (s', .error .mismatch) :=
  ⟨h, fun b hb => (by cases hb), fun k hk => (by cases hk), fun hn b hb => (by cases hb), fun hn _ => hc hn⟩

theorem post_bind {α β : Type} {cs : α → List (Nat × Fl × Obj × Option String)}
    {cs' : β → List (Nat × Fl × Obj × Option String)} {cl cl' : Prop} {bad bad' : Bool} {c c' : Cur}
    {s s0 : S V} {x : Res V (α × Cur)} {f : α × Cur → S V → Res V (β × Cur)} (h : Post cs cl bad c s x)
    (h0 : s0.nextI ≤ s.nextI) (hbad : bad = true → bad' = true) (hcc : c' = none → c = none)
    (hf : ∀ a s', s.nextI ≤ s'.nextI → (cl → ∀ y ∈ cs a.1, Good y) → (c = none → a.2 = none) →
      Post cs' cl' bad' c' s' (f a s')) : Post cs' cl' bad' c' s0 (bindR x f) := by
  obtain ⟨s', r⟩ := x
  match r, h with
  | .ok a, h =>
    have hh := hf a s' h.mono (h.good a rfl) (fun hn => h.cur hn a rfl)
    exact ⟨Nat.le_trans (Nat.le_trans h0 h.mono) hh.mono, hh.good, hh.code, hh.cur, hh.noMis⟩
  | .error e, h =>
    refine ⟨Nat.le_trans h0 h.mono, fun b hb => (by cases hb), fun k hk => ?_, fun _ b hb => (by cases hb), ?_⟩
    · have := h.code k (by simpa [bindR] using hk)
      exact ⟨this.1, hbad this.2⟩
    · intro hn he
      exact h.noMis (hcc hn) (by simpa [bindR] using he)

theorem runScript_code (env : Env V) (cells : List ((Nat × String) × V)) (ps : List (String × Rd V))
    (self : Nat) (inh : CMap String V) : ∀ (ss : List (Stm V)) (own : Option (CMap String V)) (k : String),
    runScript env cells ps self inh own ss = .error (.svelte k) →
    k = "component_api_invalid_new" ∧ badScript ss = true
  | [], _, _, h => by cases h
  | .setCtx _ _ :: ss, own, k, h => by
    simp only [runScript] at h; exact runScript_code env cells ps self inh ss _ k h
  | .throws _ _ :: ss, own, k, h => by
    simp only [runScript] at h
    split at h
    · cases h
    · exact runScript_code env cells ps self inh ss _ k h
  | .construct fl :: ss, own, k, h => by
    simp only [runScript] at h
    split at h
    · rename_i code hc
      cases h
      refine ⟨?_, by simp [badScript, hc]⟩
      unfold checkTarget at hc
      split at hc
      · cases hc; rfl
      · cases hc
    · have := runScript_code env cells ps self inh ss _ k h
      exact ⟨this.1, by simp [badScript, this.2]⟩

theorem checkTarget_call (fl : Fl) : checkTarget fl false = none := by simp [checkTarget]

mutual
theorem inst_post (env : Env V) : ∀ (t : Tm V) (chain : List (Option (CMap String V)))
    (ps : List (String × Rd V)) (self : Nat) (c : Cur) (s : S V),
    Post comps (clean t) (badNew t) c s (inst env chain ps self t c s)
  | .text e, chain, ps, self, c, s => by
    simp only [inst]
    split
    · exact post_ok (Nat.le_refl _) (by simp [comps]) (by simp)
    · exact post_ok (Nat.le_refl _) (by simp [comps]) id
  | .el tag kids, chain, ps, self, c, s => by
    simp only [inst]
    split
    · refine post_bind (instL_post env kids chain ps self none _) (Nat.le_refl _) id id ?_
      intro a s' _ hg _
      exact post_ok (Nat.le_refl _) hg id
    · split
      · refine post_bind (instL_post env kids chain ps self _ _) (Nat.le_refl _) id (by simp) ?_
        intro a s' _ hg _
        split
        · exact post_ok (Nat.le_refl _) hg (by simp)
        · exact post_mis (Nat.le_refl _) (by simp)
      · exact post_mis (Nat.le_refl _) (by simp)
    · rename_i h1 h2
      exact post_mis (Nat.le_refl _) (fun hn => h1 hn)
  | .comp fl props exports script body this, chain, ps, self, c, s => by
    simp only [inst, checkTarget_call]
    split
    · rename_i e he
      refine ⟨by simp, fun a ha => (by cases ha), fun k hk => ?_, fun _ a ha => (by cases ha),
        fun _ h => (by cases h)⟩
      simp only [Except.error.injEq, Fail.err.injEq] at hk
      subst hk
      have := runScript_code env _ _ _ _ _ _ k he
      exact ⟨this.1, by simp [badNew, this.2]⟩
    · refine post_bind (instL_post env body _ _ _ c _) (by simp)
        (fun h => by simp [badNew, h]) id ?_
      intro a s' _ hg hc
      refine post_ok (Nat.le_refl _) ?_ hc
      intro hcl x hx
      simp only [comps, List.mem_cons] at hx
      rcases hx with rfl | hx
      · refine ⟨exports.map (·.1), rfl, ?_⟩
        intro n hn
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
        exact hcl.1 p hp
      · exact hg hcl.2 x hx
  | .boundary oe failed body, chain, ps, self, c, s => by
    have key : ∀ (c' c'' : Cur) (f : List (IT V) × Cur → S V → Res V (IT V × Cur))
        (g : Er V → S V → Res V (IT V × Cur)), (c'' = none → c' = none) →
        (∀ a s', (cleanL body → ∀ y ∈ compsL a.1, Good y) →
          Post comps (cleanL body) (badNewL body) c'' s' (f a s')) →
        (∀ e s', Post comps (cleanL body) (badNewL body) c'' s' (g e s')) →
        Post comps (cleanL body) (badNewL body) c'' s
          (catchR (instL env chain ps self body c' s) (able oe failed) f g) := by
      intro c' c'' f g hcc hf hg
      have h := instL_post env body chain ps self c' s
      revert h
      cases instL env chain ps self body c' s with
      | mk s' r =>
        intro h
        match r, h with
        | .ok a, h =>
          have hh := hf a s' (h.good a rfl)
          exact ⟨Nat.le_trans h.mono hh.mono, hh.good, hh.code, hh.cur, hh.noMis⟩
        | .error .mismatch, h =>
          exact ⟨h.mono, fun b hb => (by cases hb), fun k hk => (by cases hk), fun _ b hb => (by cases hb),
            fun hn _ => h.noMis (hcc hn) rfl⟩
        | .error (.err e), h =>
          simp only [catchR]
          split
          · have hh := hg e s'
            exact ⟨Nat.le_trans h.mono hh.mono, hh.good, hh.code, hh.cur, hh.noMis⟩
          · exact ⟨h.mono, fun b hb => (by cases hb),
              fun k hk => h.code k (by simpa using hk), fun _ b hb => (by cases hb),
              fun _ h => (by cases h)⟩
    simp only [inst]
    split
    · refine key none none _ _ id ?_ ?_
      · intro a s' hg; exact post_ok (Nat.le_refl _) hg id
      · intro e s'; exact post_ok (Nat.le_refl _) (by simp [comps, compsL]) id
    · refine key _ _ _ _ (by simp) ?_ ?_
      · intro a s' hg
        split
        · exact post_ok (Nat.le_refl _) hg (by simp)
        · exact post_mis (Nat.le_refl _) (by simp)
      · intro e s'
        split
        · exact post_ok (Nat.le_refl _) (by simp [comps, compsL]) (by simp)
        · exact post_mis (Nat.le_refl _) (by simp)
    · rename_i h1 h2
      exact post_mis (Nat.le_refl _) (fun hn => h1 hn)
theorem instL_post (env : Env V) : ∀ (ts : List (Tm V)) (chain : List (Option (CMap String V)))
    (ps : List (String × Rd V)) (self : Nat) (c : Cur) (s : S V),
    Post compsL (cleanL ts) (badNewL ts) c s (instL env chain ps self ts c s)
  | [], chain, ps, self, c, s => by
    simp only [instL]; exact post_ok (Nat.le_refl _) (by simp [compsL]) id
  | t :: ts, chain, ps, self, c, s => by
    simp only [instL]
    refine post_bind (inst_post env t chain ps self c s) (Nat.le_refl _)
      (fun h => by simp [badNewL, h]) id ?_
    intro a s1 _ hg hc
    refine post_bind (instL_post env ts chain ps self a.2 s1) (Nat.le_refl _)
      (fun h => by simp [badNewL, h]) hc ?_
    intro b s2 _ hg' hc'
    refine post_ok (Nat.le_refl _) ?_ (fun hn => hc' (hc hn))
    intro hcl x hx
    simp only [compsL, List.mem_append] at hx
    exact hx.elim (hg hcl.1 x) (hg' hcl.2 x)
end

/-! ## The root -/

/-- The root component as a template. -/
def rootTm (o : Opts V) (r : Root V) : Tm V :=
  .comp r.fl (o.props.map fun p => (p.1, .lit p.2)) r.exports r.script r.body none

/-- The root is the instance `s.nextI`, with the object that its component makes for it. -/
theorem instRoot_shape (env : Env V) (o : Opts V) (r : Root V) (c : Cur) (s : S V) :
    s.nextI < (instRoot env o r c s).1.nextI ∧ ∀ a, (instRoot env o r c s).2 = .ok a →
      ∃ kids, a.1 = .comp s.nextI r.fl (mkObj r.fl s.nextI (r.exports.map (·.1))) none kids := by
  unfold instRoot
  simp only [inst, checkTarget_call]
  split
  · exact ⟨by simp, fun a ha => by cases ha⟩
  · rename_i own _
    generalize hx : instL env (own :: [o.context]) _ _ r.body c _ = x
    have hp : s.nextI + 1 ≤ x.1.nextI := by
      rw [← hx]
      refine Nat.le_trans ?_ (instL_post env r.body _ _ _ c _).mono
      exact Nat.le_refl _
    obtain ⟨s', q⟩ := x
    cases q with
    | ok a =>
      simp only [bindR]
      exact ⟨Nat.lt_of_succ_le hp, fun b hb => by cases hb; exact ⟨a.1, rfl⟩⟩
    | error e =>
      simp only [bindR]
      exact ⟨Nat.lt_of_succ_le hp, fun b hb => by cases hb⟩

theorem mountApp_ok {env : Env V} {o : Opts V} {r : Root V} {s : S V} {x : App V}
    (h : mountApp env o r s = .ok x) :
    (instRoot env o r none s).2 = .ok (x.root, none) ∧ x.s = (instRoot env o r none s).1 ∧
      x.ret = x.root.obj ∧ x.before = [] ∧ x.after = [] := by
  have hp := (inst_post env (rootTm o r) [o.context] [] 0 none s).cur rfl
  unfold mountApp at h
  unfold rootTm at hp
  rw [show inst env [o.context] [] 0 _ none s = instRoot env o r none s from rfl] at hp
  revert h hp
  cases instRoot env o r none s with
  | mk s' q =>
    intro h hp
    match q with
    | .ok a =>
      simp only [Except.ok.injEq] at h
      subst h
      have := hp a rfl
      obtain ⟨t, c⟩ := a
      simp only at this
      subst this
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | .error .mismatch => cases h
    | .error (.err e) => cases h

/-- **`mount` never stops for a mismatch**: the code `hydration_mismatch` in `mountApp` is for a case
    that does not occur. -/
theorem mountApp_error {env : Env V} {o : Opts V} {r : Root V} {s : S V} {e : Er V}
    (h : mountApp env o r s = .error e) : (instRoot env o r none s).2 = .error (.err e) := by
  have hp := (inst_post env (rootTm o r) [o.context] [] 0 none s).noMis rfl
  rw [show inst env [o.context] [] 0 (rootTm o r) none s = instRoot env o r none s from rfl] at hp
  unfold mountApp at h
  revert h hp
  cases instRoot env o r none s with
  | mk s' q =>
    intro h hp
    match q with
    | .ok a => cases h
    | .error .mismatch => exact absurd rfl hp
    | .error (.err e') => cases h; rfl

theorem hydrateRoot_ok {env : Env V} {before : List DN} {q : Res V (IT V × Cur)} {x : App V}
    (h : hydrateRoot env before q = .ok x) :
    ∃ i after, q.2 = .ok (x.root, some (.closeB i :: after)) ∧ x.s = q.1 ∧ x.ret = x.root.obj ∧
      x.before = before ∧ x.after = .closeB i :: after := by
  unfold hydrateRoot at h
  split at h
  · cases h; exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
  all_goals cases h

/-- The two ways in which `hydrate` returns (sec-hydrate steps 5 and 9): the hydration succeeded, or
    the component was mounted, with the same options, by a later attempt when a start marker was
    found. -/
theorem hydrate_cases {env : Env V} {o : Opts V} {recover intro : Option Bool} {r : Root V}
    {target : List DN} {s : S V} {x : App V} {ws : List String} {ri : Option Bool}
    (h : hydrate env o recover intro r target s = .returned x ws ri) :
    (ri = none ∧ ws = [] ∧ ∃ before rest, findStart target = some (before, rest) ∧
      hydrateRoot env before (instRoot env o r (some rest) s) = .ok x) ∨
    (ri ≠ none ∧ ((findStart target = none ∧ mountApp env o r s = .ok x) ∨
      ∃ before rest, findStart target = some (before, rest) ∧
        mountApp { env with attempt := env.attempt + 1 } o r (instRoot env o r (some rest) s).1 = .ok x)) := by
  have hrec : ∀ (m : Except (Er V) (App V)) (ws' : List String),
      Api.recoverWith recover (intro.getD false) (fun _ => m) ws' = .returned x ws ri →
      ri ≠ none ∧ m = .ok x := by
    intro m ws' h
    unfold Api.recoverWith at h
    split at h
    · cases h
    · split at h
      · rename_i y hy; cases h; exact ⟨by simp, hy⟩
      · cases h
  unfold hydrate at h
  split at h
  · rename_i hf
    simp only [Api.hydrateApi, Bool.not_false, ite_true] at h
    obtain ⟨h1, h2⟩ := hrec _ _ h
    exact .inr ⟨h1, .inl ⟨hf, h2⟩⟩
  · rename_i before rest hf
    simp only [Api.hydrateApi, Bool.not_true, Bool.false_eq_true, ite_false] at h
    split at h
    · rename_i y hy
      cases h
      exact .inl ⟨rfl, rfl, before, rest, hf, hy⟩
    · obtain ⟨h1, h2⟩ := hrec _ _ h
      exact .inr ⟨h1, .inr ⟨before, rest, hf, h2⟩⟩
    · obtain ⟨h1, h2⟩ := hrec _ _ h
      exact .inr ⟨h1, .inr ⟨before, rest, hf, h2⟩⟩
    · cases h

/-! ## api.hydrate.options -/

/-- Two roots that differ only in the identities of their nodes: the same instances with the same
    exports objects and `bind:this` variables, the same state, the same returned object, the same
    DOM, and the same boundary tasks with the same DOM after them. -/
structure SameApp (undef : V) (show_ : V → String) (o : Opts V) (showE : Er V → String)
    (x y : App V) : Prop where
  ret : x.ret = y.ret
  comps : comps x.root = comps y.root
  cells : x.s.cells = y.s.cells
  dom : x.dom undef show_ = y.dom undef show_
  events : (settle o showE x).2 = (settle o showE y).2
  after : (settle o showE x).1.dom undef show_ = (settle o showE y).1.dom undef show_

theorem obj_er (t : IT V) : (er t).obj = t.obj := by cases t <;> rfl

theorem sameApp_of (undef : V) (show_ : V → String) (o : Opts V) (showE : Er V → String) {x y : App V}
    (hr : er x.root = er y.root) (hc : x.s.cells = y.s.cells) (h1 : x.ret = x.root.obj)
    (h2 : y.ret = y.root.obj) : SameApp undef show_ o showE x y := by
  have hs := settle_congr o showE hr x.s.nextN y.s.nextN
  refine ⟨by rw [h1, h2, ← obj_er, hr, obj_er], by rw [← comps_er, hr, comps_er], hc, ?_, hs.2, ?_⟩
  · unfold App.dom; rw [hc, ← shown_er, hr, shown_er]
  · simp only [App.dom, settle]; rw [hc, ← shown_er, hs.1, shown_er]

/-- **The options of `hydrate` have the meaning they have for `mount`** (api.hydrate.options). For
    every component, every options `props`, `context` and `transformError`, every target and every
    state: when the hydration succeeds, `mount` with the same options, called instead, succeeds, and
    the two roots are the same up to the identities of the nodes: what the instances read from
    their props and from their context, their exports objects, the errors that boundaries took,
    and, after the boundary tasks, the calls of `onerror` and the content of the `failed` snippets,
    which come from `transformError`. -/
theorem hydrate_as_mount (undef : V) (show_ : V → String) (showE : Er V → String) (env : Env V)
    (o : Opts V) (recover intro : Option Bool) (r : Root V) (target : List DN) (s : S V) (x : App V)
    (ws : List String) (h : hydrate env o recover intro r target s = .returned x ws none) :
    ∃ y, mountApp env o r s = .ok y ∧ SameApp undef show_ o showE x y := by
  rcases hydrate_cases h with ⟨_, _, before, rest, _, hx⟩ | ⟨h, _⟩
  · obtain ⟨i, after, h1, h2, h3, _, _⟩ := hydrateRoot_ok hx
    have hsim := inst_sim env (rootTm o r) [o.context] [] 0 (some rest) s s ⟨rfl, rfl⟩
    rw [show inst env [o.context] [] 0 (rootTm o r) (some rest) s = instRoot env o r (some rest) s from rfl,
      show inst env [o.context] [] 0 (rootTm o r) none s = instRoot env o r none s from rfl] at hsim
    rcases hsim with e | ⟨hs, hv⟩
    · rw [h1] at e; cases e
    · unfold mountApp
      revert hs hv
      rw [h1]
      cases instRoot env o r none s with
      | mk s' q =>
        intro hs hv
        match q, hv with
        | .ok b, hv =>
          exact ⟨_, rfl, sameApp_of undef show_ o showE hv.1 (by rw [h2]; exact hs.2) h3 rfl⟩
  · exact absurd rfl h

/-- **An exception of `hydrate` is that of `mount`** (api.hydrate.options): when an exception that no
    boundary takes stops the hydration, `mount` with the same options throws the same one. -/
theorem hydrate_error_as_mount (env : Env V) (o : Opts V) (r : Root V) (rest : List DN) (s : S V)
    (e : Er V) (h : (instRoot env o r (some rest) s).2 = .error (.err e)) :
    mountApp env o r s = .error e := by
  have hsim := inst_sim env (rootTm o r) [o.context] [] 0 (some rest) s s ⟨rfl, rfl⟩
  rw [show inst env [o.context] [] 0 (rootTm o r) (some rest) s = instRoot env o r (some rest) s from rfl,
    show inst env [o.context] [] 0 (rootTm o r) none s = instRoot env o r none s from rfl] at hsim
  unfold mountApp
  rcases hsim with e' | ⟨hs, hv⟩
  · rw [h] at e'; cases e'
  · revert hv
    rw [h]
    cases instRoot env o r none s with
    | mk s' q =>
      intro hv
      match q, hv with
      | .error (.err e'), hv => simp only at hv; subst hv; rfl

/-- **A recovery uses the same options** (api.hydrate.options, sec-hydrate step 9): when `hydrate`
    mounts the component after a failed hydration, it is a `mount` with the options of `hydrate`. -/
theorem recover_as_mount (env : Env V) (o : Opts V) (recover intro : Option Bool) (r : Root V)
    (target : List DN) (s : S V) (x : App V) (ws : List String) (i : Bool)
    (h : hydrate env o recover intro r target s = .returned x ws (some i)) :
    ∃ env' s', env'.undef = env.undef ∧ mountApp env' o r s' = .ok x := by
  rcases hydrate_cases h with ⟨h, _⟩ | ⟨_, ⟨_, hm⟩ | ⟨_, _, _, hm⟩⟩
  · cases h
  · exact ⟨_, _, rfl, hm⟩
  · exact ⟨{ env with attempt := env.attempt + 1 }, _, rfl, hm⟩

/-! ### Errors during hydration -/

mutual
/-- The DOM of a `failed` snippet called with an error that is written `w`. -/
def ftShown (w : String) : Ft → HT
  | .text t => .text t
  | .err => .text w
  | .el tag kids => .el tag (ftShownL w kids)
/-- `ftShown` of each node. -/
def ftShownL (w : String) : List Ft → List HT
  | [] => []
  | f :: fs => ftShown w f :: ftShownL w fs
end

mutual
theorem shown_ft (rd : Rd V → String) (w : String) : ∀ (f : Ft) (n : Nat),
    shown rd (ftNode w f n).1 = [ftShown w f]
  | .text _, _ => rfl
  | .err, _ => rfl
  | .el _ kids, n => by simp [ftNode, shown, ftShown, shown_ftL rd w kids]
theorem shown_ftL (rd : Rd V → String) (w : String) : ∀ (fs : List Ft) (n : Nat),
    shownL rd (ftList w fs n).1 = ftShownL w fs
  | [], _ => rfl
  | f :: fs, n => by simp [ftList, shownL, ftShownL, shown_ft rd w f, shown_ftL rd w fs]
end

/-- **An error caught by a boundary during hydration is passed to `transformError`, and its result
    reaches `onerror` and the `failed` snippet** (api.hydrate.options). For a boundary anywhere in a
    template, hydrated from the server's rendering of its content (the marker `openB i`, then
    `rest`, whose nodes after the end of the boundary are `rest'`): when its content throws `e`
    during the hydration, the hydration goes on after the boundary, and the boundary task calls
    `onerror` and renders the `failed` snippet with the value `v` that `transformError` gives for
    `e` (directly, or as the fulfillment value of a promise); without the option, `v` is `e`. -/
theorem hydrate_boundary_error (env : Env V) (chain : List (Option (CMap String V)))
    (ps : List (String × Rd V)) (self : Nat) (f : List Ft) (body : List (Tm V)) (i : Nat)
    (rest rest' : List DN) (s s1 : S V) (e v : Er V) (o : Opts V) (showE : Er V → String)
    (h : instL env chain ps self body (some rest) s = (s1, .error (.err e)))
    (hsk : skip 0 rest = some rest') (ht : transform o e = .value v ∨ transform o e = .fulfilled v) :
    ∃ t, inst env chain ps self (.boundary .returns (some f) body) (some (.openB i :: rest)) s =
        (s1, .ok (t, some rest')) ∧
      ∀ n, (settleT o showE t n).2.2 = [.contentDestroyed, .onerror v 0, .failed v 0] ∧
        ∀ rd, shown rd (settleT o showE t n).1 = ftShownL (showE v) f := by
  refine ⟨.boundary (.caught e) .returns (some f) [], ?_, ?_⟩
  · simp only [inst, h, catchR, able, Option.isSome_some, Bool.true_or, ite_true, hsk]
  · intro n
    have hev : taskEvents o .returns (some f) e = [.contentDestroyed, .onerror v 0, .failed v 0] := by
      unfold taskEvents
      rcases ht with h | h <;> simp [h, bHandle, SvelteRender.Comp.bFail]
    refine ⟨?_, fun rd => ?_⟩
    · simp only [settleT, hev, failedArg]
    · simp only [settleT, hev, failedArg, shown, shown_ftL]

mutual
/-- The boundaries of an instance that took an error, in order: `onerror`, `failed`, the error. -/
def caughts : IT V → List (OnErr (Er V) × Option (List Ft) × Er V)
  | .el _ _ kids => caughtsL kids
  | .comp _ _ _ _ kids => caughtsL kids
  | .boundary (.caught e) oe failed _ => [(oe, failed, e)]
  | .boundary .content _ _ kids => caughtsL kids
  | _ => []
/-- `caughts` of each instance. -/
def caughtsL : List (IT V) → List (OnErr (Er V) × Option (List Ft) × Er V)
  | [] => []
  | t :: ts => caughts t ++ caughtsL ts
end

mutual
theorem settleT_events (o : Opts V) (showE : Er V → String) : ∀ (t : IT V) (n : Nat),
    (settleT o showE t n).2.2 = (caughts t).flatMap fun c => taskEvents o c.1 c.2.1 c.2.2
  | .text _ _, _ => rfl
  | .lit _ _, _ => rfl
  | .el _ _ kids, n => by simp [settleT, caughts, settleL_events o showE kids]
  | .comp _ _ _ _ kids, n => by simp [settleT, caughts, settleL_events o showE kids]
  | .boundary .content _ _ kids, n => by simp [settleT, caughts, settleL_events o showE kids]
  | .boundary .done _ _ _, _ => rfl
  | .boundary (.caught e) oe failed _, n => by
    simp only [settleT, caughts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split <;> rfl
theorem settleL_events (o : Opts V) (showE : Er V → String) : ∀ (ts : List (IT V)) (n : Nat),
    (settleL o showE ts n).2.2 = (caughtsL ts).flatMap fun c => taskEvents o c.1 c.2.1 c.2.2
  | [], _ => rfl
  | t :: ts, n => by simp [settleL, caughtsL, settleT_events o showE t, settleL_events o showE ts]
end

/-- **Every error that a boundary took goes through `transformError`** (api.hydrate.options): the
    boundary tasks of a hydrated root are, for each boundary at any depth that took an error, the
    steps of sec-boundaryhandleerrornow with the `transformError` option of `hydrate`. -/
theorem settle_events (o : Opts V) (showE : Er V → String) (x : App V) :
    (settle o showE x).2 = (caughts x.root).flatMap fun c => taskEvents o c.1 c.2.1 c.2.2 :=
  settleT_events o showE x.root x.s.nextN

/-! ## Exports objects -/

theorem lookup_of {β : Type} : ∀ (l : List (String × β)) (k : String) (v : β), (∃ p ∈ l, p.1 = k) →
    (∀ p ∈ l, p.1 = k → p.2 = v) → l.lookup k = some v
  | [], _, _, ⟨_, h, _⟩, _ => by cases h
  | (k', v') :: l, k, v, ⟨p, hp, he⟩, h => by
    by_cases e : k = k'
    · subst e
      have := h (k, v') (List.mem_cons_self ..) rfl
      simp only at this
      simp [this]
    · simp only [List.lookup, beq_eq_false_iff_ne.mpr e]
      refine lookup_of l k v ⟨p, ?_, he⟩ (fun q hq => h q (List.mem_cons_of_mem _ hq))
      rcases List.mem_cons.mp hp with rfl | hp
      · exact absurd he.symm e
      · exact hp

/-- The three methods of an exports object of a component in development mode without
    `componentApi: 4`. -/
theorem mkObj_changed (fl : Fl) (i : Nat) (names : List String) (hd : fl.dev = true) (h4 : fl.api4 = false)
    (hc : ∀ n ∈ names, n ∉ legacyNames) (m : String) (hm : m ∈ legacyNames) :
    (mkObj fl i names).get m = some .changed := by
  unfold Obj.get
  have hp : (mkObj fl i names).props = legacyNames.map (·, PV.changed) ++ names.map (·, PV.binding) := by
    simp [mkObj, hd, h4]
  rw [hp]
  apply lookup_of
  · exact ⟨(m, .changed), by simp [hm], rfl⟩
  · intro p hp he
    simp only [List.mem_reverse, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨n, hn, rfl⟩
    · rfl
    · simp only at he; subst he; exact absurd hm (hc n hn)

/-- The property of an export. -/
theorem mkObj_binding (fl : Fl) (i : Nat) (names : List String) (hc : ∀ n ∈ names, n ∉ legacyNames)
    (n : String) (hn : n ∈ names) : (mkObj fl i names).get n = some .binding := by
  unfold Obj.get
  apply lookup_of
  · exact ⟨(n, .binding), by simp [mkObj, hn], rfl⟩
  · intro p hp he
    have hnl := hc n hn
    simp only [mkObj, List.mem_reverse, List.mem_append, List.mem_map] at hp
    rcases hp with (hp | ⟨_, _, rfl⟩) | hp
    · split at hp
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
        simp only at he; subst he
        exact absurd hm hnl
      · cases hp
    · rfl
    · split at hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp only at he <;> subst he <;> exact absurd (by decide) hnl
      · cases hp

/-! ## api.hydrate.returns -/

/-- **`hydrate` returns the exports object of the live root instance** (api.hydrate.returns). For
    every component and target, when `hydrate` returns, after a successful hydration (`ri = none`)
    or after the recovery (`ri = some _`):

    * the root of the tree is an instance of the component, and the returned object is the exports
      object that the component made for that instance;
    * that instance is the one of the successful attempt: after a hydration, the first instance
      created by the call (`s.nextI`); after a recovery from a failed attempt, a later one, not the
      instance `s.nextI` that the failed attempt created. -/
theorem returns_live (env : Env V) (o : Opts V) (recover intro : Option Bool) (r : Root V)
    (target : List DN) (s : S V) (x : App V) (ws : List String) (ri : Option Bool)
    (h : hydrate env o recover intro r target s = .returned x ws ri) :
    ∃ iid kids, x.root = .comp iid r.fl x.ret none kids ∧
      x.ret = mkObj r.fl iid (r.exports.map (·.1)) ∧
      (ri = none → iid = s.nextI) ∧
      (ri ≠ none → findStart target ≠ none → s.nextI < iid) := by
  have hm : ∀ env' s', mountApp env' o r s' = .ok x → ∃ kids, x.root = .comp s'.nextI r.fl x.ret none kids ∧
      x.ret = mkObj r.fl s'.nextI (r.exports.map (·.1)) := by
    intro env' s' h
    obtain ⟨h1, _, h3, _⟩ := mountApp_ok h
    obtain ⟨kids, hk⟩ := (instRoot_shape env' o r none s').2 _ h1
    simp only at hk
    rw [hk] at h3 ⊢
    exact ⟨kids, by rw [h3]; rfl, h3⟩
  rcases hydrate_cases h with ⟨hr, _, before, rest, hf, hx⟩ | ⟨hr, ⟨hf, hx⟩ | ⟨before, rest, hf, hx⟩⟩
  · obtain ⟨i, after, h1, _, h3, _⟩ := hydrateRoot_ok hx
    obtain ⟨kids, hk⟩ := (instRoot_shape env o r (some rest) s).2 _ h1
    simp only at hk
    rw [hk] at h3 ⊢
    exact ⟨s.nextI, kids, by rw [h3]; rfl, h3, fun _ => rfl, fun h => absurd hr h⟩
  · obtain ⟨kids, h1, h2⟩ := hm _ _ hx
    exact ⟨_, kids, h1, h2, fun h => absurd h hr, fun _ h => absurd hf h⟩
  · obtain ⟨kids, h1, h2⟩ := hm _ _ hx
    exact ⟨_, kids, h1, h2, fun h => absurd h hr, fun _ _ => (instRoot_shape env o r (some rest) s).1⟩

/-- `mount` returns the exports object of the root instance (component.mount.returns). -/
theorem mount_returns (env : Env V) (o : Opts V) (r : Root V) (s : S V) (x : App V)
    (h : mountApp env o r s = .ok x) :
    ∃ kids, x.root = .comp s.nextI r.fl x.ret none kids ∧
      x.ret = mkObj r.fl s.nextI (r.exports.map (·.1)) := by
  obtain ⟨h1, _, h3, _⟩ := mountApp_ok h
  obtain ⟨kids, hk⟩ := (instRoot_shape env o r none s).2 _ h1
  simp only at hk
  rw [hk] at h3 ⊢
  exact ⟨kids, by rw [h3]; rfl, h3⟩

/-- **The returned object reads the state of the live root** (api.hydrate.returns,
    source.interface.instance-export-value): for each export `n` of the component, `ret[n]` is the
    value that the template of the live root instance shows for the variable `n`. -/
theorem ret_read (env : Env V) (o : Opts V) (recover intro : Option Bool) (r : Root V)
    (target : List DN) (s : S V) (x : App V) (ws : List String) (ri : Option Bool)
    (h : hydrate env o recover intro r target s = .returned x ws ri)
    (hc : ∀ p ∈ r.exports, p.1 ∉ legacyNames) (n : String) (hn : n ∈ r.exports.map (·.1)) :
    ∃ iid fl kids, x.root = .comp iid fl x.ret none kids ∧
      readP env.undef x x.ret n = some ((Rd.cell iid n).val env.undef x.s.cells) := by
  obtain ⟨iid, kids, h1, h2, _⟩ := returns_live env o recover intro r target s x ws ri h
  refine ⟨iid, r.fl, kids, h1, ?_⟩
  have hb : x.ret.get n = some .binding := by
    rw [h2]
    refine mkObj_binding _ _ _ (fun m hm => ?_) n hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact hc p hp
  have hid : x.ret.id = iid := by rw [h2]; rfl
  simp only [readP, hb, hid]

/-- **Assigning an export of the returned object updates the live root** (api.hydrate.returns,
    source.interface.instance-export-assign-state): after `ret[n] = v`, `ret[n]` is `v`, and the
    DOM is that of the same tree in which everything that reads the variable `n` of the live root
    instance shows `v`, and everything else shows what it showed. -/
theorem ret_set (show_ : V → String) (env : Env V) (o : Opts V) (recover intro : Option Bool) (r : Root V)
    (target : List DN) (s : S V) (x : App V) (ws : List String) (ri : Option Bool)
    (h : hydrate env o recover intro r target s = .returned x ws ri)
    (hc : ∀ p ∈ r.exports, p.1 ∉ legacyNames) (n : String) (hn : n ∈ r.exports.map (·.1)) (v : V) :
    ∃ iid fl kids, x.root = .comp iid fl x.ret none kids ∧
      readP env.undef (setP x x.ret n v) x.ret n = some v ∧
      (setP x x.ret n v).dom env.undef show_ = shown (fun q => match q with
        | .const w => show_ w
        | .cell i m => if i = iid ∧ m = n then show_ v else show_ ((Rd.cell i m).val env.undef x.s.cells)) x.root := by
  obtain ⟨iid, kids, h1, h2, _⟩ := returns_live env o recover intro r target s x ws ri h
  refine ⟨iid, r.fl, kids, h1, ?_, ?_⟩
  all_goals
    have hb : x.ret.get n = some .binding := by
      rw [h2]
      refine mkObj_binding _ _ _ (fun m hm => ?_) n hn
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact hc p hp
    have hid : x.ret.id = iid := by rw [h2]; rfl
  · simp [readP, setP, hb, Rd.val]
  · simp only [App.dom, setP, hb, hid]
    congr 1
    funext q
    cases q with
    | const w => rfl
    | cell i m =>
      simp only [Rd.val, List.lookup]
      by_cases e : i = iid ∧ m = n
      · obtain ⟨rfl, rfl⟩ := e; simp
      · have : ((i, m) == (iid, n)) = false := by
          rw [beq_eq_false_iff_ne]; intro h; cases h; exact e ⟨rfl, rfl⟩
        simp [this, e]

/-! ## api.misuse.legacy-methods -/

/-- The states of a root after `mount` or `hydrate` returned: the boundary tasks run, and user code
    assigns properties of exports objects. -/
inductive Later (o : Opts V) (showE : Er V → String) (x : App V) : App V → Prop
  | refl : Later o showE x x
  | settle {y : App V} : Later o showE x y → Later o showE x (settle o showE y).1
  | set {y : App V} (obj : Obj) (k : String) (v : V) : Later o showE x y → Later o showE x (setP y obj k v)

mutual
theorem comps_ft (w : String) : ∀ (f : Ft) (n : Nat), comps (ftNode (V := V) w f n).1 = []
  | .text _, _ => rfl
  | .err, _ => rfl
  | .el _ kids, n => by simp [ftNode, comps, comps_ftL w kids]
theorem comps_ftL (w : String) : ∀ (fs : List Ft) (n : Nat), compsL (ftList (V := V) w fs n).1 = []
  | [], _ => rfl
  | f :: fs, n => by simp [ftList, compsL, comps_ft w f, comps_ftL w fs]
end

mutual
theorem comps_settle (o : Opts V) (showE : Er V → String) : ∀ (t : IT V) (n : Nat),
    ∀ c ∈ comps (settleT o showE t n).1, c ∈ comps t
  | .text _ _, _, c, h => h
  | .lit _ _, _, c, h => h
  | .el _ _ kids, n, c, h => compsL_settle o showE kids n c h
  | .comp _ _ _ _ kids, n, c, h => by
    simp only [settleT, comps, List.mem_cons] at h ⊢
    exact h.imp id (compsL_settle o showE kids n c)
  | .boundary .content _ _ kids, n, c, h => compsL_settle o showE kids n c h
  | .boundary .done _ _ _, _, c, h => h
  | .boundary (.caught e) oe failed _, n, c, h => by
    simp only [settleT] at h
    split at h
    · simp [comps, comps_ftL] at h
    · simp [comps, compsL] at h
theorem compsL_settle (o : Opts V) (showE : Er V → String) : ∀ (ts : List (IT V)) (n : Nat),
    ∀ c ∈ compsL (settleL o showE ts n).1, c ∈ compsL ts
  | [], _, c, h => h
  | t :: ts, n, c, h => by
    simp only [settleL, compsL, List.mem_append] at h ⊢
    exact h.imp (comps_settle o showE t n c) (compsL_settle o showE ts _ c)
end

theorem later_comps {o : Opts V} {showE : Er V → String} {x y : App V} (h : Later o showE x y) :
    y.ret = x.ret ∧ ∀ c ∈ comps y.root, c ∈ comps x.root := by
  induction h with
  | refl => exact ⟨rfl, fun _ h => h⟩
  | settle _ ih => exact ⟨ih.1, fun c hc => ih.2 c (comps_settle o showE _ _ c hc)⟩
  | set obj k v _ ih =>
    unfold setP
    split
    · exact ih
    · exact ih

/-- No export of the component or of a component of its template has a name of the class API. -/
def Root.clean (r : Root V) : Prop :=
  (∀ p ∈ r.exports, p.1 ∉ legacyNames) ∧ cleanL r.body

theorem root_good {env : Env V} {o : Opts V} {r : Root V} {c : Cur} {s : S V} {a : IT V × Cur}
    (hc : r.clean) (h : (instRoot env o r c s).2 = .ok a) : ∀ x ∈ comps a.1, Good x :=
  (inst_post env (rootTm o r) [o.context] [] 0 c s).good a h hc

/-- Every instance of a mounted or hydrated root has the exports object that its component makes. -/
theorem app_good {env : Env V} {o : Opts V} {r : Root V} {s : S V} {x : App V} (hc : r.clean)
    (h : mountApp env o r s = .ok x ∨ ∃ recover intro target ws ri,
      hydrate env o recover intro r target s = .returned x ws ri) : ∀ c ∈ comps x.root, Good c := by
  have hm : ∀ env' s', mountApp env' o r s' = .ok x → ∀ c ∈ comps x.root, Good c :=
    fun env' s' h => root_good (a := (x.root, none)) hc (mountApp_ok h).1
  rcases h with h | ⟨recover, intro_, target, ws, ri, h⟩
  · exact hm _ _ h
  · rcases hydrate_cases h with ⟨_, _, _, rest, _, hx⟩ | ⟨_, ⟨_, hx⟩ | ⟨_, _, _, hx⟩⟩
    · obtain ⟨i, after, h1, _⟩ := hydrateRoot_ok hx
      exact root_good (a := (x.root, _)) hc h1
    · exact hm _ _ hx
    · exact hm _ _ hx

/-- **The methods of the class API** (api.misuse.legacy-methods). Take any root that `mount` or
    `hydrate` returned (after a hydration or a recovery), at any later time. For every component
    instance of the tree, at any depth, whose component was compiled in development mode without
    `compatibility.componentApi: 4`, the exports object has the properties `$set`, `$on` and
    `$destroy`, and calling any of them throws `component_api_changed`. The hypothesis `r.clean` is
    that no component gives an export one of these three names (`export { x as $set }`), for which
    the document asks for two different properties of the same name. -/
theorem legacy_methods (env : Env V) (o : Opts V) (r : Root V) (s : S V) (x y : App V)
    (showE : Er V → String) (hc : r.clean)
    (h : mountApp env o r s = .ok x ∨ ∃ recover intro target ws ri,
      hydrate env o recover intro r target s = .returned x ws ri)
    (hl : Later o showE x y) (i : Nat) (fl : Fl) (obj : Obj) (this : Option String)
    (hm : (i, fl, obj, this) ∈ comps y.root) (hd : fl.dev = true) (h4 : fl.api4 = false) :
    ∀ m ∈ legacyNames, obj.get m ≠ none ∧ obj.call m = .threw "component_api_changed" := by
  intro m hmem
  obtain ⟨names, h1, h2⟩ := app_good hc h _ ((later_comps hl).2 _ hm)
  simp only at h1
  have := mkObj_changed fl i names hd h4 h2 m hmem
  rw [h1]
  exact ⟨by rw [this]; simp, by simp [Obj.call, this]⟩

/-- **However the object was obtained** (api.misuse.legacy-methods): the object that `mount` or
    `hydrate` returned is the object of an instance of the tree with the options of the root, and
    every value of `bind:this` is the object of an instance of the tree, so `legacy_methods` applies
    to them. -/
theorem legacy_methods_refs (env : Env V) (o : Opts V) (r : Root V) (s : S V) (x y : App V)
    (showE : Er V → String)
    (h : mountApp env o r s = .ok x ∨ ∃ recover intro target ws ri,
      hydrate env o recover intro r target s = .returned x ws ri) (hl : Later o showE x y) :
    (∃ i, (i, r.fl, y.ret, none) ∈ comps y.root) ∧
      ∀ v obj, (v, obj) ∈ refs y → ∃ i fl, (i, fl, obj, some v) ∈ comps y.root := by
  constructor
  · have hx : ∃ i kids, x.root = .comp i r.fl x.ret none kids := by
      rcases h with h | ⟨recover, intro_, target, ws, ri, h⟩
      · obtain ⟨kids, h1, _⟩ := mount_returns env o r s x h; exact ⟨_, kids, h1⟩
      · obtain ⟨i, kids, h1, _⟩ := returns_live env o recover intro_ r target s x ws ri h
        exact ⟨i, kids, h1⟩
    have hy : ∃ i kids, y.root = .comp i r.fl y.ret none kids := by
      induction hl with
      | refl => exact hx
      | settle _ ih =>
        obtain ⟨i, kids, h⟩ := ih
        exact ⟨i, _, by simp only [settle, h, settleT]; rfl⟩
      | set obj k v _ ih =>
        unfold setP
        split
        · exact ih
        · exact ih
    obtain ⟨i, kids, h⟩ := hy
    exact ⟨i, by rw [h]; exact List.mem_cons_self ..⟩
  · intro v obj hv
    simp only [refs, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at hv
    obtain ⟨⟨i, fl, ob, th⟩, h1, w, h2, rfl, h3⟩ := hv
    simp only at h2 h3
    subst h2 h3
    exact ⟨i, fl, h1⟩

/-- The object of a component for which these methods do not throw has none of them that throws
    (sec-imperative-api-misuse: in production mode their presence is implementation-defined, and
    here they are absent; with `componentApi: 4` they work, legacy.api.v4.mount). -/
theorem legacy_methods_iff (fl : Fl) (i : Nat) (names : List String) (hc : ∀ n ∈ names, n ∉ legacyNames) :
    (∀ m ∈ legacyNames, (mkObj fl i names).call m = .threw "component_api_changed") ↔
      fl.dev = true ∧ fl.api4 = false := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hp : (mkObj fl i names).call "$destroy" ≠ .threw "component_api_changed" := by
      have : ∀ p ∈ (mkObj fl i names).props, p.2 ≠ .changed := by
        intro p hp
        simp only [mkObj, List.mem_append, List.mem_map] at hp
        rcases hp with (hp | ⟨_, _, rfl⟩) | hp
        · split at hp
          · rename_i hf; simp at hf; exact absurd hf hn
          · cases hp
        · simp
        · split at hp
          · simp at hp; rcases hp with rfl | rfl <;> simp
          · cases hp
      have hg : ∀ (l : List (String × PV)), (∀ p ∈ l, p.2 ≠ .changed) → l.lookup "$destroy" ≠ some .changed := by
        intro l
        induction l with
        | nil => intro _ h; cases h
        | cons a l ih =>
          intro hl h
          obtain ⟨k, v⟩ := a
          simp only [List.lookup] at h
          split at h
          · cases h; exact hl _ (List.mem_cons_self ..) rfl
          · exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) h
      have hg' := hg (mkObj fl i names).props.reverse (fun p hp => this p (by simpa using hp))
      unfold Obj.call Obj.get
      revert hg'
      cases (mkObj fl i names).props.reverse.lookup "$destroy" with
      | none => simp
      | some v => cases v <;> simp
    exact hp (h "$destroy" (by decide))
  · rintro ⟨hd, h4⟩ m hm
    simp [Obj.call, mkObj_changed fl i names hd h4 hc m hm]

/-! ## api.misuse.new -/

/-- A statement that does not throw at this attempt. -/
def quiet (env : Env V) : Stm V → Prop
  | .setCtx _ _ => True
  | .throws at_ _ => env.attempt ∉ at_
  | .construct fl => checkTarget fl true = none

theorem runScript_new (env : Env V) (cells : List ((Nat × String) × V)) (ps : List (String × Rd V))
    (self : Nat) (inh : CMap String V) (fl : Fl) (hd : fl.dev = true) (h4 : fl.api4 = false)
    (post : List (Stm V)) : ∀ (pre : List (Stm V)) (own : Option (CMap String V)), (∀ st ∈ pre, quiet env st) →
    runScript env cells ps self inh own (pre ++ .construct fl :: post) =
      .error (.svelte "component_api_invalid_new")
  | [], own, _ => by simp [runScript, checkTarget, hd, h4]
  | .setCtx _ _ :: pre, own, h => by
    simp only [List.cons_append, runScript]
    exact runScript_new env cells ps self inh fl hd h4 post pre _ (fun st hs => h st (List.mem_cons_of_mem _ hs))
  | .throws at_ _ :: pre, own, h => by
    have := h _ (List.mem_cons_self ..)
    simp only [quiet] at this
    simp only [List.cons_append, runScript, this, ite_false]
    exact runScript_new env cells ps self inh fl hd h4 post pre _ (fun st hs => h st (List.mem_cons_of_mem _ hs))
  | .construct fl' :: pre, own, h => by
    have := h _ (List.mem_cons_self ..)
    simp only [quiet] at this
    simp only [List.cons_append, runScript, this]
    exact runScript_new env cells ps self inh fl hd h4 post pre _ (fun st hs => h st (List.mem_cons_of_mem _ hs))

theorem instRoot_new (env : Env V) (o : Opts V) (r : Root V) (c : Cur) (s : S V) (fl : Fl)
    (hd : fl.dev = true) (h4 : fl.api4 = false) (pre post : List (Stm V))
    (hs : r.script = pre ++ .construct fl :: post) (hq : ∀ st ∈ pre, quiet env st) :
    (instRoot env o r c s).2 = .error (.err (.svelte "component_api_invalid_new")) := by
  unfold instRoot
  simp only [inst, checkTarget_call]
  rw [hs, runScript_new env _ _ _ _ fl hd h4 post pre none hq]

/-- **`new C()` throws `component_api_invalid_new`** (api.misuse.new). For every component whose
    instance script reaches `new C(...)`, where `C` was compiled in development mode without
    `compatibility.componentApi: 4`, the call throws, and `mount` of the component throws a runtime
    error with that code (no boundary is around it). -/
theorem new_mount (env : Env V) (o : Opts V) (r : Root V) (s : S V) (fl : Fl) (hd : fl.dev = true)
    (h4 : fl.api4 = false) (pre post : List (Stm V)) (hs : r.script = pre ++ .construct fl :: post)
    (hq : ∀ st ∈ pre, quiet env st) :
    mountApp env o r s = .error (.svelte "component_api_invalid_new") := by
  have h := instRoot_new env o r none s fl hd h4 pre post hs hq
  unfold mountApp
  revert h
  cases instRoot env o r none s with
  | mk s' q => intro h; simp only at h; subst h; rfl

/-- **`new C()` during hydration** (api.misuse.new, api.hydrate.svelte-error): it is a Svelte runtime
    error, so `hydrate` throws it whatever `recover` is, and does not mount the component. -/
theorem new_hydrate (env : Env V) (o : Opts V) (recover intro : Option Bool) (r : Root V)
    (target before rest : List DN) (s : S V) (fl : Fl) (hd : fl.dev = true) (h4 : fl.api4 = false)
    (pre post : List (Stm V)) (hf : findStart target = some (before, rest))
    (hs : r.script = pre ++ .construct fl :: post) (hq : ∀ st ∈ pre, quiet env st) :
    hydrate env o recover intro r target s = .threw (.svelte "component_api_invalid_new") [] := by
  have h := instRoot_new env o r (some rest) s fl hd h4 pre post hs hq
  unfold hydrate
  simp only [hf]
  revert h
  cases instRoot env o r (some rest) s with
  | mk s' q => intro h; simp only at h; subst h; rfl

/-- **Only `new` throws it** (api.misuse.new): an ordinary call of a component, by `mount` or by a
    component element, never does. If `mount` throws a Svelte runtime error, its code is
    `component_api_invalid_new` and some instance script of the template calls with `new` a
    component compiled in development mode without `compatibility.componentApi: 4`. -/
theorem new_only (env : Env V) (o : Opts V) (r : Root V) (s : S V) (code : String)
    (h : mountApp env o r s = .error (.svelte code)) :
    code = "component_api_invalid_new" ∧ badNew (rootTm o r) = true :=
  (inst_post env (rootTm o r) [o.context] [] 0 none s).code code (mountApp_error h)

/-- `new_only` for `hydrate`: a Svelte runtime error other than `hydration_failed`. -/
theorem new_only_hydrate (env : Env V) (o : Opts V) (recover intro : Option Bool) (r : Root V)
    (target : List DN) (s : S V) (code : String) (ws : List String)
    (h : hydrate env o recover intro r target s = .threw (.svelte code) ws) :
    code = "hydration_failed" ∨ (code = "component_api_invalid_new" ∧ badNew (rootTm o r) = true) := by
  have hrec : ∀ (env' : Env V) (s' : S V) (ws' : List String),
      Api.recoverWith recover (intro.getD false) (fun _ => mountApp env' o r s') ws' = .threw (.svelte code) ws →
      code = "hydration_failed" ∨ (code = "component_api_invalid_new" ∧ badNew (rootTm o r) = true) := by
    intro env' s' ws' h
    unfold Api.recoverWith at h
    split at h
    · cases h; exact .inl rfl
    · split at h
      · cases h
      · rename_i e he; cases h; exact .inr (new_only env' o r s' code he)
  unfold hydrate at h
  split at h
  · simp only [Api.hydrateApi, Bool.not_false, ite_true] at h
    exact hrec _ _ _ h
  · rename_i before rest hf
    have hh : ∀ (q : Res V (IT V × Cur)) (k : String), hydrateRoot env before q = .svelte k →
        q.2 = .error (.err (.svelte k)) := by
      intro q k hq
      unfold hydrateRoot at hq
      split at hq <;> cases hq
      rfl
    simp only [Api.hydrateApi, Bool.not_true, Bool.false_eq_true, ite_false] at h
    split at h
    · cases h
    · exact hrec _ _ _ h
    · exact hrec _ _ _ h
    · rename_i c hc
      cases h
      have hp := (inst_post env (rootTm o r) [o.context] [] 0 (some rest) s).code code
      rw [show inst env [o.context] [] 0 (rootTm o r) (some rest) s = instRoot env o r (some rest) s from rfl] at hp
      exact .inr (hp (hh _ _ hc))

/-- `new C()` throws exactly in development mode without `compatibility.componentApi: 4`, and an
    ordinary call never does (api.misuse.new). -/
theorem checkTarget_iff (fl : Fl) (newTarget : Bool) :
    checkTarget fl newTarget = some "component_api_invalid_new" ↔
      newTarget = true ∧ fl.dev = true ∧ fl.api4 = false := by
  obtain ⟨d, a⟩ := fl
  cases d <;> cases a <;> cases newTarget <;> simp [checkTarget]

end SvelteSSR.Pkg18SsrHydration06
