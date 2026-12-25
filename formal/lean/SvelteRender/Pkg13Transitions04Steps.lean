/-
  Annex D.6 (SvelteRender), work package 13-transitions-04: what every step of the machine of
  `Pkg13Transitions04.lean` keeps and adds (`Le`), and the lemmas for the operations below TransitionIn,
  TransitionOut and the traversal. See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions04

namespace SvelteRender.Pkg13Transitions04

open SvelteRender.BindEvents (Lis)

/-! ## What the events of a history satisfy -/

/-- The event types of transitions (sec-transition-events). -/
def eventTypes : List String := ["introstart", "introend", "outrostart", "outroend"]

/-- What an event of the history says, in a state after it:

    * the code of transition directives and of handlers runs with no active reaction and no active
      effect, so `$effect.tracking()` is false in it and `$effect` throws (transition.fn.untracked,
      transition.events); the code of an effect runs in that effect;
    * the teardown of a `bind:this` is that of an element;
    * GetTransitionConfiguration names the variable of the `bind:this` of its element;
    * the exception of a directive names the boundaries around what evaluated it;
    * a dispatch is that of a `CustomEvent` with the default attributes of an event, with no active
      reaction and no active effect, and its calls are those of the DOM (transition.events). -/
def EvOK (S : St) : Ev → Prop
  | .code (.eff e) rx ax unt o => rx = some (.eff e) ∧ ax = some (.eff e) ∧ unt = false ∧
      ∀ t, o = .track t ∨ o = .owner t → t = true
  | .code _ rx ax _ o => rx = none ∧ ax = none ∧ ∀ t, o = .track t ∨ o = .owner t → t = false
  | .call _ m i b _ => ∃ y x, S.mgrs[m]? = some y ∧ y.i = i ∧ S.els[i]? = some x ∧ b = x.d.bind
  | .raise w bs => bsOf S w = some bs
  | .unbound _ i => ∃ x, S.els[i]? = some x
  | .disp r rx ax _ path calls => r.custom = true ∧ r.bubbles = false ∧ r.cancelable = false ∧
      rx = none ∧ ax = none ∧ r.type ∈ eventTypes ∧ calls = callsOf r path ∧
      r.composed = false ∧ r.detail = none
  | _ => True

/-- What an event says about the variables and listeners `c` before it: a read of a `bind:this`
    variable gives its value; a teardown finds its element in the variable; the path of a dispatch has the listeners added before, and the event
    attributes of the target are among them. -/
def EvSc (S : St) (c : Sc) : Ev → Prop
  | .code _ _ _ _ (.bread b v) => v = c.binds.lookup b
  | .disp _ _ _ i path _ => ∃ x, S.els[i]? = some x ∧
      path = (pathNodes i x.anc).map (fun n => (n, lisOf c.lis n)) ∧
      ∀ a ∈ x.d.attrs, ∀ l, attrLis a = some l → (nodeOf i, l) ∈ c.lis
  | .unbound b i => c.binds.lookup b = some i
  | _ => True

/-- `EvSc` for each event of a part of the history, from the variables and listeners `c`. -/
def ScOK (S : St) : Sc → List Ev → Prop
  | _, [] => True
  | c, e :: t => EvSc S c e ∧ ScOK S (c.step e) t

/-- The listeners of the event attributes of every element have been added. -/
def Attr (S : St) : Prop := ∀ i x, S.els[i]? = some x → ∀ a ∈ x.d.attrs, ∀ l, attrLis a = some l →
  (nodeOf i, l) ∈ S.sc.lis

/-- An effect read a signal with its own code, tracked. -/
def OwnRead (h : List Ev) (r : Rx) (s : Sig) : Prop :=
  ∃ e v, r = .eff e ∧ .code (.eff e) (some (.eff e)) (some (.eff e)) false (.read s v) ∈ h

/-- An event other than those of GetTransitionConfiguration and the teardown of a `bind:this`. -/
def Calm : Ev → Prop
  | .raise _ _ | .call _ _ _ _ _ | .unbound _ _ | .code (.trans _ _ _) _ _ _ _ => False
  | _ => True

/-- An event of the destruction of the elements `L`: a calm one, or the teardown of the `bind:this` of
    one of them. -/
def Des (L : List Nat) : Ev → Prop
  | .unbound _ i => i ∈ L
  | e => Calm e

/-- An event other than the teardown of a `bind:this`. -/
def NoUnbind (e : Ev) : Prop := ∀ b i, e ≠ .unbound b i

/-- An action of the code of the directive of the manager `m` of the element `i`. -/
def DirCode (m i : Nat) (e : Ev) : Prop := ∃ p rx ax u o, e = .code (.trans m i p) rx ax u o

theorem Calm.des {e : Ev} (h : Calm e) (L : List Nat) : Des L e := by
  cases e <;> first | exact h | exact h.elim

theorem Calm.noUnbind {e : Ev} (h : Calm e) : NoUnbind e := by
  rintro b i rfl; exact h

/-- Records are only added, and their fixed fields do not change. -/
structure Sta (S S' : St) : Prop where
  els : ∀ (i : Nat) (x : ElI), S.els[i]? = some x → S'.els[i]? = some x
  effs : ∀ (i : Nat) (x : EfI), S.effs[i]? = some x → S'.effs[i]? = some x
  mgrs : ∀ (m : Nat) (y : Mgr), S.mgrs[m]? = some y →
    ∃ y', S'.mgrs[m]? = some y' ∧ y'.i = y.i ∧ y'.d = y.d
  len : S.effs.length ≤ S'.effs.length

theorem Sta.refl (S : St) : Sta S S :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ y h => ⟨y, h, rfl, rfl⟩, Nat.le_refl _⟩

theorem Sta.trans {a b c : St} (h : Sta a b) (k : Sta b c) : Sta a c :=
  ⟨fun i x e => k.els i x (h.els i x e), fun i x e => k.effs i x (h.effs i x e), fun m y e => by
    obtain ⟨y1, e1, a1, a2⟩ := h.mgrs m y e
    obtain ⟨y2, e2, b1, b2⟩ := k.mgrs m y1 e1
    exact ⟨y2, e2, b1.trans a1, b2.trans a2⟩, Nat.le_trans h.len k.len⟩

theorem Sta.bsOf {S S' : St} (h : Sta S S') {w : Who} {bs : List (Nat × Bool)}
    (e : bsOf S w = some bs) : bsOf S' w = some bs := by
  cases w <;> simp only [Pkg13Transitions04.bsOf, Option.map_eq_some_iff] at e ⊢
  · obtain ⟨x, hx, rfl⟩ := e; exact ⟨x, h.els _ _ hx, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := e; exact ⟨x, h.effs _ _ hx, rfl⟩

theorem EvOK.mono {S S' : St} (h : Sta S S') {e : Ev} (k : EvOK S e) : EvOK S' e := by
  cases e with
  | code s => cases s <;> exact k
  | call w m i b =>
    obtain ⟨y, x, a, b, c, d⟩ := k
    obtain ⟨y', a', b', _⟩ := h.mgrs m y a
    exact ⟨y', x, a', b'.trans b, h.els _ _ c, d⟩
  | raise w bs => exact h.bsOf k
  | unbound b i => obtain ⟨x, hx⟩ := k; exact ⟨x, h.els _ _ hx⟩
  | _ => exact k

theorem EvSc.mono {S S' : St} (h : Sta S S') {c : Sc} {e : Ev} (k : EvSc S c e) : EvSc S' c e := by
  cases e with
  | code s a b u o => cases o <;> exact k
  | disp =>
    obtain ⟨x, a, b⟩ := k
    exact ⟨x, h.els _ _ a, b⟩
  | _ => exact k

theorem ScOK.mono {S S' : St} (h : Sta S S') : ∀ {t : List Ev} {c : Sc}, ScOK S c t → ScOK S' c t
  | [], _, _ => trivial
  | _ :: _, _, k => ⟨k.1.mono h, ScOK.mono h k.2⟩

theorem ScOK.append {S : St} : ∀ {t u : List Ev} {c : Sc}, ScOK S c t → ScOK S (t.foldl Sc.step c) u →
    ScOK S c (t ++ u)
  | [], _, _, _, k => k
  | _ :: _, _, _, h, k => ⟨h.1, ScOK.append h.2 k⟩

/-- What a step from `S` to `S'` keeps and adds; `P` holds for every new event.

    * The context, the values, the instantiated content and `halted` do not change.
    * A new dependency is a read by an effect's own code, and an effect that runs was dirty or is new.
    * The new events satisfy `EvOK` and `ScOK`. -/
structure Le (P : Ev → Prop) (S S' : St) : Prop where
  sta : Sta S S'
  ctx : S'.rx = S.rx ∧ S'.ax = S.ax ∧ S'.unt = S.unt
  env : S'.env = S.env
  tree : S'.tree = S.tree
  halted : S'.halted = S.halted
  attr : Attr S → Attr S'
  dirty : ∀ e ∈ S'.dirty, e ∈ S.dirty ∨ S.effs.length ≤ e
  hist : ∃ t, S'.hist = S.hist ++ t ∧ (∀ e ∈ t, EvOK S' e) ∧ (∀ e ∈ t, P e) ∧
    S'.sc = t.foldl Sc.step S.sc ∧ (Attr S → ScOK S' S.sc t) ∧
    (∀ r s, (r, s) ∈ S'.deps → (r, s) ∈ S.deps ∨ OwnRead t r s) ∧
    (∀ e, .run e ∈ t → e ∈ S.dirty ∨ S.effs.length ≤ e)

variable {P : Ev → Prop}

theorem Le.trans {a b c : St} (h : Le P a b) (k : Le P b c) : Le P a c where
  sta := h.sta.trans k.sta
  ctx := ⟨k.ctx.1.trans h.ctx.1, k.ctx.2.1.trans h.ctx.2.1, k.ctx.2.2.trans h.ctx.2.2⟩
  env := k.env.trans h.env
  tree := k.tree.trans h.tree
  halted := k.halted.trans h.halted
  attr x := k.attr (h.attr x)
  dirty e he := by
    rcases k.dirty e he with h1 | h1
    · exact h.dirty e h1
    · exact .inr (Nat.le_trans h.sta.len h1)
  hist := by
    obtain ⟨t, a1, a2, a3, a4, a5, a6, a7⟩ := h.hist
    obtain ⟨u, b1, b2, b3, b4, b5, b6, b7⟩ := k.hist
    refine ⟨t ++ u, by rw [b1, a1, List.append_assoc], fun e he => ?_, fun e he => ?_, ?_, fun ha => ?_,
      fun r s hr => ?_, fun e he => ?_⟩
    · rcases List.mem_append.mp he with he | he
      · exact (a2 e he).mono k.sta
      · exact b2 e he
    · rcases List.mem_append.mp he with he | he
      · exact a3 e he
      · exact b3 e he
    · rw [b4, a4, List.foldl_append]
    · exact ((a5 ha).mono k.sta).append (a4 ▸ b5 (h.attr ha))
    · rcases b6 r s hr with h1 | ⟨e, v, h1, h2⟩
      · rcases a6 r s h1 with h2 | ⟨e, v, h2, h3⟩
        · exact .inl h2
        · exact .inr ⟨e, v, h2, List.mem_append_left _ h3⟩
      · exact .inr ⟨e, v, h1, List.mem_append_right _ h2⟩
    · rcases List.mem_append.mp he with he | he
      · exact a7 e he
      · rcases b7 e he with h1 | h1
        · exact h.dirty e h1
        · exact .inr (Nat.le_trans h.sta.len h1)

theorem Le.imp {Q : Ev → Prop} (hpq : ∀ e, P e → Q e) {a b : St} (h : Le P a b) : Le Q a b :=
  ⟨h.sta, h.ctx, h.env, h.tree, h.halted, h.attr, h.dirty, by
    obtain ⟨t, a1, a2, a3, a4⟩ := h.hist
    exact ⟨t, a1, a2, fun e he => hpq e (a3 e he), a4⟩⟩

/-- Every new event is calm, so none is left out. -/
theorem Le.any {a b : St} (h : Le Calm a b) : Le (fun _ => True) a b := h.imp fun _ _ => trivial

/-- A step that adds no event and no record. -/
theorem le_frame {S S' : St} (h1 : S'.els = S.els) (h2 : S'.effs = S.effs)
    (h3 : ∀ (m : Nat) (y : Mgr), S.mgrs[m]? = some y → ∃ y' : Mgr, S'.mgrs[m]? = some y' ∧ y'.i = y.i ∧ y'.d = y.d)
    (h4 : S'.rx = S.rx ∧ S'.ax = S.ax ∧ S'.unt = S.unt) (h5 : S'.env = S.env) (h6 : S'.tree = S.tree)
    (h7 : S'.halted = S.halted) (h8 : S'.sc = S.sc) (h9 : S'.hist = S.hist)
    (h10 : ∀ e ∈ S'.dirty, e ∈ S.dirty) (h11 : ∀ r ∈ S'.deps, r ∈ S.deps) : Le P S S' where
  sta := ⟨fun _ _ h => h1 ▸ h, fun _ _ h => h2 ▸ h, h3, by rw [h2]; exact Nat.le_refl _⟩
  ctx := h4
  env := h5
  tree := h6
  halted := h7
  attr h := by intro i x hx; rw [h1] at hx; rw [h8]; exact h i x hx
  dirty e he := .inl (h10 e he)
  hist := ⟨[], by simp [h9], by simp, by simp, h8, fun _ => trivial, fun r s h => .inl (h11 _ h), by simp⟩

theorem le_refl (S : St) : Le P S S :=
  le_frame rfl rfl (fun _ y h => ⟨y, h, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl (fun _ h => h)
    (fun _ h => h)

theorem step_lis (c : Sc) (e : Ev) : ∀ p ∈ c.lis, p ∈ (c.step e).lis := by
  intro p hp; cases e <;> simp only [Sc.step] <;> first | exact hp | exact List.mem_append_left _ hp

theorem sta_emit (e : Ev) (S : St) : Sta S (emit e S) :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ y h => ⟨y, h, rfl, rfl⟩, Nat.le_refl _⟩

/-- A step that adds one event. -/
theorem le_emit {S : St} {e : Ev} (h1 : EvOK S e) (h2 : P e) (h3 : Attr S → EvSc S S.sc e)
    (h4 : ∀ n, e ≠ .run n) : Le P S (emit e S) where
  sta := sta_emit e S
  ctx := ⟨rfl, rfl, rfl⟩
  env := rfl
  tree := rfl
  halted := rfl
  attr h i x hx a ha l hl := step_lis _ _ _ (h i x hx a ha l hl)
  dirty _ he := .inl he
  hist := ⟨[e], rfl, fun _ he => List.mem_singleton.mp he ▸ h1.mono (sta_emit e S),
    fun _ he => List.mem_singleton.mp he ▸ h2, rfl, fun ha => ⟨(h3 ha).mono (sta_emit e S), trivial⟩,
    fun _ _ h => .inl h, fun n hn => absurd (List.mem_singleton.mp hn).symm (h4 n)⟩

/-- Folding steps. -/
theorem le_foldl {α : Type} {f : St → α → St} (h : ∀ S a, Le P S (f S a)) :
    ∀ (l : List α) (S : St), Le P S (l.foldl f S)
  | [], S => le_refl S
  | a :: l, S => (h S a).trans (le_foldl h l _)

/-! ## User code -/

/-- The context in which the code of a site runs: an effect in itself, and the code of directives and
    handlers with no active reaction and no active effect. -/
def CtxFor (S : St) : Site → Prop
  | .eff e => S.rx = some (.eff e) ∧ S.ax = some (.eff e) ∧ S.unt = false
  | _ => S.rx = none ∧ S.ax = none

theorem CtxFor.of {S S' : St} (h : S'.rx = S.rx ∧ S'.ax = S.ax ∧ S'.unt = S.unt) {site : Site}
    (k : CtxFor S site) : CtxFor S' site := by
  cases site <;> simp only [CtxFor, h.1, h.2.1, h.2.2] at k ⊢ <;> exact k

variable (C : Ctx)

theorem act_le {site : Site} (hP : ∀ rx ax u o, P (.code site rx ax u o)) {S : St} (h : CtxFor S site)
    (a : Act) : Le P S (act C site S a) := by
  have other : ∀ (o : Obs), (∀ t, o = .track t ∨ o = .owner t → t = S.tracks) →
      EvOK S (.code site S.rx S.ax S.unt o) := by
    intro o ho
    cases site <;> simp only [CtxFor] at h <;> simp only [EvOK]
    · exact ⟨h.1, h.2, fun t ht => by rw [ho t ht]; simp [St.tracks, h.1]⟩
    · exact ⟨h.1, h.2, fun t ht => by rw [ho t ht]; simp [St.tracks, h.1]⟩
    · exact ⟨h.1, h.2.1, h.2.2, fun t ht => by rw [ho t ht]; simp [St.tracks, h.1, h.2.2]⟩
  cases a with
  | read s =>
    refine ⟨⟨fun _ _ h => h, fun _ _ h => h, fun _ y h => ⟨y, h, rfl, rfl⟩, Nat.le_refl _⟩, ⟨rfl, rfl, rfl⟩,
      rfl, rfl, rfl, fun h => h, fun e he => .inl he,
      ⟨_, rfl, ?_, fun _ he => List.mem_singleton.mp he ▸ hP _ _ _ _, rfl, fun _ => ⟨trivial, trivial⟩, ?_, by simp⟩⟩
    · intro e he
      rw [List.mem_singleton] at he; subst he
      have := other (.read s (sigVal C S.env s)) (by simp)
      cases site <;> exact this
    · intro r s' hr
      simp only [act, emit, addDep] at hr
      cases site with
      | eff e =>
        obtain ⟨h1, h2, h3⟩ := h
        rw [h1, h3] at hr
        simp only [Bool.false_eq_true, ite_false, List.mem_cons, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl⟩ | hr
        · exact .inr ⟨e, _, rfl, by rw [h1, h2, h3]; exact List.mem_singleton.mpr rfl⟩
        · exact .inl hr
      | trans m i p => rw [h.1] at hr; exact .inl hr
      | handler a b => rw [h.1] at hr; exact .inl hr
  | bread b => exact le_emit (other _ (by simp)) (hP _ _ _ _) (fun _ => rfl) (by simp)
  | track => exact le_emit (other _ (by simp)) (hP _ _ _ _) (fun _ => trivial) (by simp)
  | owner =>
    have k : S.ax.isSome = S.tracks := by
      cases site <;> simp only [CtxFor] at h <;> simp [St.tracks, h]
    exact le_emit (other _ (by simp [k])) (hP _ _ _ _) (fun _ => trivial) (by simp)

theorem runCode_le {site : Site} (hP : ∀ rx ax u o, P (.code site rx ax u o)) :
    ∀ (c : Code) {S : St}, CtxFor S site → Le P S (runCode C site c S)
  | [], S, _ => le_refl S
  | a :: c, _, h => (act_le C hP h a).trans
      (runCode_le hP c (h.of (act_le C (P := P) hP h a).ctx))

/-- A step inside another context. -/
theorem inCtx_le {α : Type} {f : St → St × α} {S : St} {rx ax : Option Rx} {unt : Bool}
    (h : Le P { S with rx := rx, ax := ax, unt := unt } (f { S with rx := rx, ax := ax, unt := unt }).1) :
    Le P S (inCtx rx ax unt f S).1 where
  sta := ⟨h.sta.els, h.sta.effs, h.sta.mgrs, h.sta.len⟩
  ctx := ⟨rfl, rfl, rfl⟩
  env := h.env
  tree := h.tree
  halted := h.halted
  attr := h.attr
  dirty := h.dirty
  hist := by
    obtain ⟨t, a1, a2, a3, a4, a5, a6, a7⟩ := h.hist
    have s : Sta (f { S with rx := rx, ax := ax, unt := unt }).1 (inCtx rx ax unt f S).1 :=
      ⟨fun _ _ h => h, fun _ _ h => h, fun _ y h => ⟨y, h, rfl, rfl⟩, Nat.le_refl _⟩
    exact ⟨t, a1, fun e he => (a2 e he).mono s, a3, a4, fun ha => (a5 ha).mono s, a6, a7⟩

theorem runEff_le {e : Nat} (c : Code) {S : St} (h : e ∈ S.dirty ∨ S.effs.length ≤ e) :
    Le Calm S (runEff C e c S) := by
  have h1 : Le Calm S (emit (.run e)
      { S with deps := S.deps.filter (·.1 != .eff e), dirty := S.dirty.filter (· != e) }) := by
    refine ⟨⟨fun _ _ h => h, fun _ _ h => h, fun _ y h => ⟨y, h, rfl, rfl⟩, Nat.le_refl _⟩, ⟨rfl, rfl, rfl⟩,
      rfl, rfl, rfl, fun h => h, fun n hn => .inl (List.mem_filter.mp hn).1,
      ⟨_, rfl, by simp [EvOK], by simp [Calm], rfl, fun _ => ⟨trivial, trivial⟩,
        fun r s hr => .inl (List.mem_filter.mp hr).1, ?_⟩⟩
    intro n hn; simp at hn; subst hn; exact h
  exact h1.trans (inCtx_le (runCode_le C (fun _ _ _ _ => trivial) c ⟨rfl, rfl, rfl⟩))

/-! ## Transition events and runs -/

theorem dispatchEv_le {type : String} (ht : type ∈ eventTypes) (i : Nat) (S : St) :
    Le Calm S (dispatchEv C type i S) := by
  unfold dispatchEv
  split
  · exact le_refl S
  · rename_i x hx
    refine inCtx_le ?_
    generalize hS : ({ S with rx := none, ax := none, unt := S.unt } : St) = S1
    have hx1 : S1.els[i]? = some x := by rw [← hS]; exact hx
    have r1 : S1.rx = none := by rw [← hS]
    have r2 : S1.ax = none := by rw [← hS]
    have h1 : Le Calm S1 (emit (.disp (newCustomEvent type) S1.rx S1.ax i (pathLis S1 i x.anc)
        (callsOf (newCustomEvent type) (pathLis S1 i x.anc))) S1) :=
      le_emit ⟨rfl, rfl, rfl, r1, r2, ht, rfl, rfl, rfl⟩ trivial
        (fun ha => ⟨x, hx1, rfl, fun a h l hl => ha i x hx1 a h l hl⟩) (by simp)
    refine h1.trans ?_
    have key : ∀ (l : List (HD × Nat)) (T : St), T.rx = none → T.ax = none →
        Le Calm T (l.foldl (fun S c => runCode C (.handler c.1.id c.2) c.1.code S) T) := by
      intro l
      induction l with
      | nil => intro T _ _; exact le_refl T
      | cons c l ih =>
        intro T a b
        have := runCode_le C (P := Calm) (site := .handler c.1.id c.2) (fun _ _ _ _ => trivial) c.1.code
          (S := T) ⟨a, b⟩
        exact this.trans (ih _ (this.ctx.1.trans a) (this.ctx.2.1.trans b))
    exact key _ _ (h1.ctx.1.trans r1) (h1.ctx.2.1.trans r2)

/-- A change of the runs or of the pending removals. -/
theorem runs_le (S : St) (r : List Run) (p : List Pend) : Le P S { S with runs := r, pends := p } :=
  le_frame rfl rfl (fun _ y h => ⟨y, h, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl (fun _ h => h)
    (fun _ h => h)

theorem setRun_le (r : Nat) (f : Run → Run) (S : St) : Le P S (setRun r f S) := runs_le S _ _
theorem decr_le (p : Nat) (S : St) : Le P S (decr p S) := runs_le S _ _
theorem abortOpt_le (r : Option Nat) (S : St) : Le P S (abortOpt r S) := by
  cases r
  · exact le_refl S
  · exact setRun_le _ _ S

theorem setMgr_le (m : Nat) (f : Mgr → Bool × Option Nat × Option Nat) (S : St) : Le P S (setMgr m f S) := by
  refine le_frame rfl rfl (fun n y h => ?_) ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl (fun _ h => h) (fun _ h => h)
  simp only [setMgr, List.getElem?_modify, h]
  by_cases e : m = n <;> simp [e]

theorem finishRun_le (r : Nat) (S : St) : Le Calm S (finishRun C r S) := by
  unfold finishRun
  split
  · exact le_refl S
  · dsimp only
    split
    · exact setRun_le _ _ S
    split
    · exact (((setRun_le _ _ S).trans (dispatchEv_le C (by decide) _ _)).trans (abortOpt_le _ _)).trans
        (setMgr_le _ _ _)
    · split
      · exact ((setRun_le _ _ S).trans (dispatchEv_le C (by decide) _ _)).trans (decr_le _ _)
      · exact (setRun_le _ _ S).trans (dispatchEv_le C (by decide) _ _)

theorem startRun_le (r dur : Nat) (S : St) : Le Calm S (startRun C r dur S) := by
  unfold startRun
  split
  · exact le_refl S
  · rename_i x _
    dsimp only
    have h : Le Calm S (abortOpt x.cp
        (dispatchEv C (if x.intro then "introstart" else "outrostart") x.i S)) :=
      (dispatchEv_le C (by cases x.intro <;> decide) _ S).trans (abortOpt_le _ _)
    split
    · exact h.trans (finishRun_le C _ _)
    · exact h.trans (setRun_le _ _ _)

theorem runTransition_le (m i : Nat) (d : Dir) (intro : Bool) (cp pend : Option Nat) (S : St) :
    Le Calm S (runTransition C m i d intro cp pend S) := by
  unfold runTransition
  have h0 : Le Calm S { S with runs := S.runs ++ [({ m, i, intro, cp, pend } : Run)] } := runs_le S _ _
  cases cp with
  | none =>
    dsimp only
    split
    · exact h0.trans (startRun_le C _ _ _)
    · exact h0
  | some q =>
    dsimp only
    have h1 := h0.trans (setRun_le q (fun x => { x with active := false }) _)
    split
    · exact h1.trans (startRun_le C _ _ _)
    · exact h1

theorem evalPart_le (m i n : Nat) (p : Part) {S : St} (h : S.rx = none ∧ S.ax = none) :
    Le (DirCode m i) S (evalPart C m i n p S).1 :=
  runCode_le C (fun _ _ _ _ => ⟨_, _, _, _, _, rfl⟩) p.code h

theorem evalDir_le (m i : Nat) (d : Dir) {S : St} (h : S.rx = none ∧ S.ax = none) :
    Le (DirCode m i) S (evalDir C m i d S).1 := by
  have next {T : St} (k : Le (DirCode m i) S T) : T.rx = none ∧ T.ax = none :=
    ⟨k.ctx.1.trans h.1, k.ctx.2.1.trans h.2⟩
  have h0 := evalPart_le C m i 0 d.ref h
  unfold evalDir
  dsimp only
  split
  · exact h0
  · cases d.params with
    | none => exact h0.trans (evalPart_le C m i 2 d.fn (next h0))
    | some p =>
      have h1 := h0.trans (evalPart_le C m i 1 p (next h0))
      dsimp only
      split
      · exact h1
      · exact h1.trans (evalPart_le C m i 2 d.fn (next h1))

/-! ## Destruction and creation -/

theorem unbind_le (i : Nat) (S : St) : Le (Des [i]) S (unbind i S) := by
  unfold unbind
  split
  · rename_i b h
    obtain ⟨x, hx, _⟩ := Option.bind_eq_some_iff.mp h
    split
    · rename_i hb
      exact le_emit ⟨x, hx⟩ (List.mem_singleton.mpr rfl) (fun _ => hb) (by simp)
    · exact le_refl S
  · exact le_refl S

theorem stopMgr_le (S : St) (m : Nat) : Le P S (stopMgr S m) := by
  unfold stopMgr
  split
  · exact (abortOpt_le _ S).trans (abortOpt_le _ _)
  · exact le_refl S

theorem Le.sub {L L' : List Nat} (h : ∀ i ∈ L, i ∈ L') {a b : St} (k : Le (Des L) a b) :
    Le (Des L') a b := k.imp fun e he => by
  cases e <;> first | exact he | exact h _ he

theorem Le.des {a b : St} (k : Le Calm a b) (L : List Nat) : Le (Des L) a b := k.imp fun _ h => h.des L

theorem Le.inl {L : List Nat} {a b : St} (k : Le (Des L) a b) (L' : List Nat) : Le (Des (L ++ L')) a b :=
  k.sub fun _ h => List.mem_append_left _ h

theorem Le.inr {L : List Nat} {a b : St} (k : Le (Des L) a b) (L' : List Nat) : Le (Des (L' ++ L)) a b :=
  k.sub fun _ h => List.mem_append_right _ h

theorem Le.cons {L : List Nat} {a b : St} (k : Le (Des L) a b) (i : Nat) : Le (Des (i :: L)) a b :=
  k.sub fun _ h => List.mem_cons_of_mem _ h

theorem destroy_le (t : Tree) : ∀ S : St, Le (Des t.els) S (destroy t S) := by
  induction t with
  | nil => exact fun S => le_refl S
  | el i ms k r ihk ihr =>
    intro S
    have h1 : Le (Des (i :: (k.els ++ r.els))) S (unbind i (ms.foldl stopMgr S)) :=
      (le_foldl stopMgr_le ms S).trans ((unbind_le i _).inl (k.els ++ r.els))
    exact h1.trans ((((ihk _).inl r.els).trans ((ihr _).inr k.els)).cons i)
  | unit key st k r ihk ihr =>
    intro S
    cases st with
    | on => exact ((ihk S).inl r.els).trans ((ihr _).inr k.els)
    | leaving p =>
      have h1 : Le (Des (k.els ++ r.els)) S
        { S with pends := S.pends.modify p (fun x => { x with live := false }) } := runs_le S _ _
      exact h1.trans (((ihk _).inl r.els).trans ((ihr _).inr k.els))
  | eff e c r ihr => exact ihr
  | blk e k x b u r ihu ihr => exact fun S => ((ihu S).inl r.els).trans ((ihr _).inr u.els)
  | bnd b a f k r ihk ihr => exact fun S => ((ihk S).inl r.els).trans ((ihr _).inr k.els)
  | comp us k r ihk ihr => exact fun S => ((ihk S).inl r.els).trans ((ihr _).inr k.els)

theorem added_fold (n : Nat) : ∀ (ls : List (Lis HD)) (S : St),
    (∀ e ∈ ls.map (Ev.added n), Calm e) ∧
    (ls.foldl (fun S l => emit (.added n l) S) S) =
      { S with hist := S.hist ++ ls.map (Ev.added n), sc := (ls.map (Ev.added n)).foldl Sc.step S.sc } ∧
    ((ls.map (Ev.added n)).foldl Sc.step S.sc).lis = S.sc.lis ++ ls.map (fun l => (n, l))
  | [], S => by simp
  | l :: ls, S => by
    obtain ⟨_, h2, h3⟩ := added_fold n ls (emit (.added n l) S)
    refine ⟨by simp [Calm], ?_, ?_⟩
    · rw [List.foldl_cons, h2]; simp [emit]
    · simp only [emit, List.map_cons, List.foldl_cons] at h3 ⊢
      rw [h3]; simp [Sc.step]

theorem ScOK_added (S : St) (n : Nat) : ∀ (ls : List (Lis HD)) (c : Sc), ScOK S c (ls.map (Ev.added n))
  | [], _ => trivial
  | _ :: ls, _ => ⟨trivial, ScOK_added S n ls _⟩

theorem newEl_eq (d : El) (P : Pos) (S : St) : newEl d P S =
    { S with els := S.els ++ [⟨d, P.anc, P.bs⟩],
             mgrs := S.mgrs ++ d.dirs.map (fun t => ({ i := S.els.length, d := t } : Mgr)),
             hist := S.hist ++ (d.attrs.filterMap attrLis).map (Ev.added (nodeOf S.els.length)),
             sc := ((d.attrs.filterMap attrLis).map (Ev.added (nodeOf S.els.length))).foldl Sc.step S.sc } :=
  (added_fold (nodeOf S.els.length) (d.attrs.filterMap attrLis) _).2.1

theorem getElem?_append_some {α : Type} {l l' : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    (l ++ l')[i]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

theorem newEl_le (d : El) (Q : Pos) (S : St) : Le Calm S (newEl d Q S) := by
  have h3 := (added_fold (nodeOf S.els.length) (d.attrs.filterMap attrLis) S).2.2
  rw [newEl_eq]
  refine ⟨⟨fun i x h => getElem?_append_some h, fun _ _ h => h,
    fun m y h => ⟨y, getElem?_append_some h, rfl, rfl⟩, Nat.le_refl _⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, ?_,
    fun e he => .inl he, ⟨_, rfl, ?_, ?_, rfl, fun _ => ScOK_added _ _ _ _, fun r s h => .inl h, ?_⟩⟩
  · intro ha i x hx a hm l hl
    rw [show ((_ : St).sc).lis = _ from h3]
    rcases Nat.lt_or_ge i S.els.length with hi | hi
    · rw [List.getElem?_append_left hi] at hx
      exact List.mem_append_left _ (ha i x hx a hm l hl)
    · rw [List.getElem?_append_right hi] at hx
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hx
      simp only [List.length_singleton] at h1
      have hi' : i = S.els.length := by omega
      subst hi'
      simp only [Nat.sub_self, List.getElem_cons_zero] at h2
      subst h2
      exact List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_filterMap.mpr ⟨a, hm, hl⟩, rfl⟩)
  · intro e he; obtain ⟨l, _, rfl⟩ := List.mem_map.mp he; trivial
  · intro e he; obtain ⟨l, _, rfl⟩ := List.mem_map.mp he; trivial
  · intro e he; obtain ⟨l, _, h⟩ := List.mem_map.mp he; cases h

/-- A new effect, dirty or not. -/
theorem newEff_le (Q : Pos) (S : St) (ds : List Nat) (h : ∀ e ∈ ds, e ∈ S.dirty ∨ S.effs.length ≤ e) :
    Le P S (newEff Q { S with dirty := ds }) :=
  ⟨⟨fun _ _ h => h, fun _ _ h => getElem?_append_some h, fun _ y h => ⟨y, h, rfl, rfl⟩,
    by simp [newEff]⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, fun h => h, h,
    ⟨[], by simp [newEff], by simp, by simp, rfl, fun _ => trivial, fun r s h => .inl h, by simp⟩⟩

theorem newUsers_le (Q : Pos) : ∀ (cs : List Code) (S : St), Le P S (newUsers Q cs S).1
  | [], S => le_refl S
  | c :: cs, S => (newEff_le Q S _ (fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact .inr (Nat.le_refl _)
      · exact .inl he)).trans (newUsers_le Q cs _)

theorem instU_le {f : St → St × Tree × List Q × List Q} (h : ∀ S, Le Calm S (f S).1) :
    ∀ (ks : List Val) (S : St), Le Calm S (instU f ks S).1
  | [], S => le_refl S
  | _ :: ks, S => (h S).trans (instU_le h ks _)

/-- Creating the record of an effect and running it. -/
theorem runNew_le (Q : Pos) (c : Code) (S : St) : Le Calm S (runEff C S.effs.length c (newEff Q S)) := by
  have h1 : Le Calm S (newEff Q S) := newEff_le Q S S.dirty (fun _ h => .inl h)
  have h2 : Le Calm S (emit (.run S.effs.length) { newEff Q S with
      deps := S.deps.filter (·.1 != .eff S.effs.length), dirty := S.dirty.filter (· != S.effs.length) }) := by
    refine ⟨⟨h1.sta.els, h1.sta.effs, h1.sta.mgrs, h1.sta.len⟩, h1.ctx, rfl, rfl, rfl, fun h => h, fun n hn => .inl (List.mem_filter.mp hn).1,
      ⟨_, rfl, by simp [EvOK], by simp [Calm], rfl, fun _ => ⟨trivial, trivial⟩,
        fun r s hr => .inl (List.mem_filter.mp hr).1, ?_⟩⟩
    intro n hn; simp at hn; subst hn; exact .inr (Nat.le_refl _)
  exact h2.trans (inCtx_le (runCode_le C (fun _ _ _ _ => trivial) c ⟨rfl, rfl, rfl⟩))

theorem inst_le (t : Tmpl) : ∀ (Q : Pos) (S : St), Le Calm S (inst C t Q S).1 := by
  induction t with
  | nil => exact fun Q S => le_refl S
  | el d k r ihk ihr =>
    intro Q S
    unfold inst
    dsimp only
    split <;> exact ((newEl_le d Q S).trans (ihk _ _)).trans (ihr _ _)
  | blk k x b r ihb ihr =>
    intro Q S
    exact ((runNew_le C Q _ S).trans (instU_le (fun S => ihb _ S) _ _)).trans (ihr _ _)
  | bnd a k r ihk ihr =>
    intro Q S
    have h : Le Calm S { S with nb := S.nb + 1 } :=
      le_frame rfl rfl (fun _ y h => ⟨y, h, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl (fun _ h => h)
        (fun _ h => h)
    exact (h.trans (ihk _ _)).trans (ihr _ _)
  | comp cs k r ihk ihr =>
    intro Q S
    exact ((newUsers_le Q cs S).trans (ihk _ _)).trans (ihr _ _)
  | txt c r ihr => intro Q S; exact (runNew_le C Q c S).trans (ihr _ _)

theorem sweep_le (t : Tree) : ∀ S : St, Le (Des t.els) S (sweep t S).1 := by
  induction t with
  | nil => exact fun S => le_refl S
  | el i ms k r ihk ihr => exact fun S => (((ihk S).inl r.els).trans ((ihr _).inr k.els)).cons i
  | unit key st k r ihk ihr =>
    intro S
    unfold sweep
    cases st with
    | on => exact ((ihk S).inl r.els).trans ((ihr _).inr k.els)
    | leaving p =>
      dsimp only
      split
      · exact ((destroy_le k S).inl r.els).trans ((ihr _).inr k.els)
      · exact (ihr S).inr k.els
  | eff e c r ihr => exact ihr
  | blk e k x b u r ihu ihr => exact fun S => ((ihu S).inl r.els).trans ((ihr _).inr u.els)
  | bnd b a f k r ihk ihr => exact fun S => ((ihk S).inl r.els).trans ((ihr _).inr k.els)
  | comp us k r ihk ihr => exact fun S => ((ihk S).inl r.els).trans ((ihr _).inr k.els)

theorem fireRun_le (r : Nat) (S : St) : Le Calm S (fireRun C r S) := by
  unfold fireRun
  split
  · exact le_refl S
  · split
    · exact le_refl S
    split
    · exact startRun_le C _ _ S
    · exact finishRun_le C _ S
    · exact le_refl S

/-! ## Transitions and the traversal -/

/-- A calm step tears no `bind:this` down. -/
theorem Le.noUnbind {a b : St} (k : Le Calm a b) : Le NoUnbind a b := k.imp fun _ h => h.noUnbind

theorem raise_le (w : Who) (S : St) : Le NoUnbind S (raise w S) := by
  unfold raise
  split
  · rename_i bs h
    exact le_emit h (by rintro _ _ ⟨⟩) (fun _ => trivial) (by simp)
  · exact le_refl S

theorem getConfig_le (w : Who) (intro : Bool) (m : Nat) (S : St) :
    Le NoUnbind S (getConfig C w intro m S).1 := by
  unfold getConfig
  split
  · exact le_refl S
  · rename_i y hy
    split
    · exact le_refl S
    · rename_i x hx
      split
      · exact le_refl S
      · have h1 : Le NoUnbind S (emit (.call w m y.i x.d.bind intro) S) :=
          le_emit ⟨y, x, hy, rfl, hx, rfl⟩ (by rintro _ _ ⟨⟩) (fun _ => trivial) (by simp)
        have h3 : Le (DirCode m y.i) (emit (.call w m y.i x.d.bind intro) S)
            (withoutCtx (evalDir C m y.i y.d) (emit (.call w m y.i x.d.bind intro) S)).1 :=
          inCtx_le (evalDir_le C m y.i y.d ⟨rfl, rfl⟩)
        have h2 := h1.trans (h3.imp (Q := NoUnbind) (by rintro e ⟨_, _, _, _, _, rfl⟩ _ _ ⟨⟩))
        dsimp only
        split
        · exact h2.trans (raise_le _ _)
        · exact h2.trans (setMgr_le _ _ _)

theorem transitionIn_le (w : Who) (m : Nat) (S : St) : Le NoUnbind S (transitionIn C w m S).1 := by
  unfold transitionIn
  split
  · exact le_refl S
  · rename_i y _
    split
    · exact abortOpt_le _ S
    · have h1 : Le NoUnbind S (if y.d.isOut then S else abortOpt y.inRun S) := by
        split
        · exact le_refl S
        · exact abortOpt_le _ S
      dsimp only
      generalize (if y.d.isOut then S else abortOpt y.inRun S) = T at h1 ⊢
      have h2 := h1.trans (getConfig_le C w true m T)
      split
      · exact h2
      · exact (h2.trans (runTransition_le C _ _ _ _ _ _ _).noUnbind).trans (setMgr_le _ _ _)

theorem transitionOut_le (w : Who) (p m : Nat) (S : St) : Le NoUnbind S (transitionOut C w p m S).1 := by
  unfold transitionOut
  split
  · exact le_refl S
  · split
    · exact (decr_le p S).trans (setMgr_le _ _ _)
    · have h2 := getConfig_le C w false m S
      dsimp only
      split
      · exact h2
      · exact (h2.trans (runTransition_le C _ _ _ _ _ _ _).noUnbind).trans (setMgr_le _ _ _)

theorem forMs_le {f : Nat → St → St × Bool} (h : ∀ m S, Le P S (f m S).1) :
    ∀ (ms : List Nat) (S : St), Le P S (forMs f ms S).1
  | [], S => le_refl S
  | m :: ms, S => by
    unfold forMs
    dsimp only
    split
    · exact h m S
    · exact (h m S).trans (forMs_le h ms _)

theorem pause_le (e : Nat) (k : Tree) (S : St) : Le NoUnbind S (pause C e k S).1 :=
  (runs_le S _ _).trans (forMs_le (transitionOut_le C _ _) _ _)

theorem resume_le (e p : Nat) (k : Tree) (S : St) : Le NoUnbind S (resume C e p k S).1 :=
  (runs_le S _ _).trans (forMs_le (transitionIn_le C _) _ _)

end SvelteRender.Pkg13Transitions04
