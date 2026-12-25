/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-02: the properties that every template and
  component has (`TClosed`): how the end of a computation follows from the exceptions in the trace,
  which callbacks are registered, how the trace determines the variables and the renderings of a
  template, and what the contexts contain.
-/
import SvelteSSR.Pkg18SsrHydration02Trace

namespace SvelteSSR.Pkg18SsrHydration02

open SvelteRender.Comp (CMap cget cset ckeys applySets applySets_append)

set_option linter.unusedSimpArgs false

/-! ## Exceptions -/

/-- The exception in flight after some events: thrown last and not handled by a boundary since. -/
def flight : Option Val → List Ev → Option Val
  | o, [] => o
  | _, .raise v :: es => flight (some v) es
  | _, .caught :: es => flight none es
  | o, _ :: es => flight o es

theorem flight_append : ∀ (a b : List Ev) (o : Option Val), flight o (a ++ b) = flight (flight o a) b
  | [], _, _ => rfl
  | e :: es, b, o => by cases e <;> simp only [List.cons_append, flight, flight_append es b]

/-- The exception in flight decides how a computation ends (api.render.throw). -/
def PThrow : TProp := fun _ _ Δ e _ =>
  match e with
  | none => flight none Δ = none
  | some (.user v) => flight none Δ = some v
  | some .fuel => True

theorem throw_closed : TClosed PThrow where
  refl _ _ := rfl
  comp p s Δ s1 Δ' e s2 _ h1 h2 := by
    have h1 : flight none Δ = none := h1
    cases e with
    | none => show flight _ _ = _; rw [flight_append, h1]; exact h2
    | some e => cases e with
      | fuel => trivial
      | user v => show flight _ _ = _; rw [flight_append, h1]; exact h2
  plain _ _ e h := by cases e <;> first | rfl | (simp [Ev.plain] at h)
  raise _ _ _ := rfl
  fuel _ _ := trivial
  mods _ _ _ := rfl
  write _ _ _ _ := rfl
  alloc _ _ _ := rfl
  ref _ _ _ _ := rfl
  get _ _ _ _ _ _ := rfl
  has _ _ _ _ _ _ := rfl
  keys _ _ _ _ _ := rfl
  set _ _ _ _ _ _ _ := rfl
  reg _ _ _ _ := rfl
  hydr _ _ _ := rfl
  wb _ _ _ _ _ _ := rfl
  part _ _ _ _ _ := rfl
  start _ _ _ := rfl
  inst _ _ _ _ _ _ _ _ h := h
  caught _ _ Δ _ _ _ _ := by show flight _ _ = _; rw [flight_append]; rfl

/-! ## Callbacks -/

/-- The numbers of the callbacks that were registered. -/
def regs (Δ : List Ev) : List Nat := Δ.filterMap fun | .reg i => some i | _ => none

/-- Whether an event is one of the steps 9 and 10 of RenderComponent (sec-rendercomponent). -/
def Ev.ending : Ev → Bool
  | .call .. | .threw .. | .abort => true
  | _ => false

theorem regs_append (a b : List Ev) : regs (a ++ b) = regs a ++ regs b := List.filterMap_append

/-- Every registered callback is kept, whether or not the computation throws, and callbacks do not run
    during the rendering (sec-rendercomponent steps 9 and 10). -/
def PReg : TProp := fun _ s Δ _ s' =>
  ((s'.cbs ++ s'.own).map Cb.id).Perm ((s.cbs ++ s.own).map Cb.id ++ regs Δ) ∧
    s.nCb ≤ s'.nCb ∧ regs Δ = List.range' s.nCb (s'.nCb - s.nCb) ∧ s'.aborted = s.aborted ∧
    ∀ e ∈ Δ, e.ending = false

theorem PReg.none {p : IPath} {s s' : St} {Δ : List Ev} {e : Option Err} (h1 : s'.cbs = s.cbs)
    (h2 : s'.own = s.own) (h3 : s'.nCb = s.nCb) (h4 : regs Δ = []) (h5 : s'.aborted = s.aborted)
    (h6 : ∀ e ∈ Δ, e.ending = false) : PReg p s Δ e s' :=
  ⟨by rw [h1, h2, h4]; simp, by omega, by rw [h4, h3]; simp, h5, h6⟩

theorem reg_closed : TClosed PReg where
  refl _ _ := .none rfl rfl rfl rfl rfl nofun
  comp p s Δ s1 Δ' e s2 _ h1 h2 := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := h1
    obtain ⟨b1, b2, b3, b4, b5⟩ := h2
    refine ⟨?_, by omega, ?_, by rw [b4, a4], ?_⟩
    · rw [regs_append, ← List.append_assoc]
      exact b1.trans (a1.append_right _)
    · rw [regs_append, a3, b3, show s2.nCb - s.nCb = (s1.nCb - s.nCb) + (s2.nCb - s1.nCb) by omega]
      have := @List.range'_append s.nCb (s1.nCb - s.nCb) (s2.nCb - s1.nCb) 1
      rw [← this]
      congr 2
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact a5 x hx
      · exact b5 x hx
  plain _ _ e h := .none rfl rfl rfl (by cases e <;> first | rfl | simp [Ev.plain] at h) rfl
    (by intro x hx; simp at hx; subst hx; cases x <;> first | rfl | simp [Ev.plain] at h)
  raise _ _ _ := .none rfl rfl rfl rfl rfl (by simp [Ev.ending])
  fuel _ _ := .none rfl rfl rfl rfl rfl nofun
  mods _ _ _ := .none rfl rfl rfl rfl rfl nofun
  write _ _ _ _ := .none rfl rfl rfl rfl rfl (by simp [Ev.ending])
  alloc _ _ _ := .none rfl rfl rfl rfl rfl (by simp [Ev.ending])
  ref _ _ _ _ := .none rfl rfl rfl rfl rfl nofun
  get _ _ _ _ _ _ := .none rfl rfl rfl rfl rfl (by simp [Ev.ending])
  has _ _ _ _ _ _ := .none rfl rfl rfl rfl rfl (by simp [Ev.ending])
  keys _ _ _ _ _ := .none rfl rfl rfl rfl rfl (by simp [Ev.ending])
  set _ _ _ _ _ _ _ := .none rfl rfl rfl rfl rfl (by simp [Ev.ending])
  reg p s vs e := by
    refine ⟨?_, ?_, ?_, rfl, by simp [Ev.ending]⟩
    · simp [St.emit, regs]
    · simp [St.emit]
    · simp only [St.emit, regs]
      rw [Nat.add_sub_cancel_left]
      rfl
  hydr _ _ _ := .none rfl rfl rfl rfl rfl nofun
  wb _ _ _ _ _ _ := .none rfl rfl rfl rfl rfl (by simp [Ev.ending])
  part _ _ _ _ _ := .none rfl rfl rfl rfl rfl (by simp [Ev.ending])
  start _ _ _ := .none rfl rfl rfl rfl rfl (by simp [Ev.ending])
  inst p s src css Δ e s' _ h := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := h
    refine ⟨?_, a2, a3, a4, by simpa [Ev.ending] using a5⟩
    simp only [St.leave, St.emit, St.enter, List.append_nil, List.map_append] at a1 ⊢
    refine (a1.append_right _).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  caught p s Δ v s' _ h := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := h
    refine ⟨?_, a2, ?_, a4, ?_⟩
    · rw [regs_append]; simpa [regs, St.emit] using a1
    · rw [regs_append]; simpa [regs, St.emit] using a3
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact a5 x hx
      · simp at hx; subst hx; rfl

/-! ## Variables and renderings -/

/-- What an event does to the variables of the instances. -/
def Ev.cells (c : List Val) : Ev → List Val
  | .alloc _ v => c ++ [v]
  | .write a v => c.set a v
  | .wb _ a v => c.set a v
  | _ => c

/-- The variables after some events. -/
def replay (c : List Val) (Δ : List Ev) : List Val := Δ.foldl Ev.cells c

/-- A binding is only assigned while its variable is undefined (bindable.server.writeback). -/
def WbOK (c : List Val) (Δ : List Ev) : Prop :=
  ∀ pre p a v post, Δ = pre ++ .wb p a v :: post → (replay c pre)[a]? = some .undef ∧ v ≠ .undef

/-- The trace determines the variables. -/
def PCells : TProp := fun _ s Δ _ s' => s'.cells = replay s.cells Δ ∧ WbOK s.cells Δ

theorem WbOK.append {c : List Val} {a b : List Ev} (ha : WbOK c a) (hb : WbOK (replay c a) b) :
    WbOK c (a ++ b) := by
  intro pre p x v post h
  rcases List.append_eq_append_iff.mp h with ⟨l, h1, h2⟩ | ⟨l, h1, h2⟩
  · have := hb l p x v post h2
    rw [h1]
    simpa [replay, List.foldl_append] using this
  · cases l with
    | nil =>
      simp at h1 h2
      have := hb [] p x v post (by simp [h2])
      subst h1
      simpa [replay] using this
    | cons e l =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      exact ha pre p x v l h1

theorem WbOK.one {c : List Val} {e : Ev} (h : ∀ p a v, e = .wb p a v → c[a]? = some .undef ∧ v ≠ .undef) :
    WbOK c [e] := by
  intro pre p a v post hp
  cases pre with
  | nil => simp at hp; exact h p a v hp.1
  | cons x pre => simp at hp

theorem PCells.none {p : IPath} {s s' : St} {Δ : List Ev} {e : Option Err} (h1 : s'.cells = s.cells)
    (h2 : Δ = [] ∨ ∃ x, Δ = [x] ∧ Ev.cells s.cells x = s.cells ∧ ∀ p a v, x ≠ .wb p a v) : PCells p s Δ e s' := by
  rcases h2 with rfl | ⟨x, rfl, h2, h3⟩
  · exact ⟨h1, by intro pre p a v post h; simp at h⟩
  · exact ⟨by simp [replay, h1, h2], WbOK.one fun p a v h => absurd h (h3 p a v)⟩

theorem cells_closed : TClosed PCells where
  refl _ _ := .none rfl (.inl rfl)
  comp p s Δ s1 Δ' e s2 _ h1 h2 := by
    obtain ⟨a1, a2⟩ := h1
    obtain ⟨b1, b2⟩ := h2
    rw [a1] at b1 b2
    exact ⟨by rw [b1, replay, replay, replay, List.foldl_append], a2.append b2⟩
  plain _ s e h := .none rfl (.inr ⟨e, rfl, by cases e <;> first | rfl | simp [Ev.plain] at h,
    by intro p a v he; subst he; simp [Ev.plain] at h⟩)
  raise _ _ _ := .none rfl (.inr ⟨_, rfl, rfl, nofun⟩)
  fuel _ _ := .none rfl (.inl rfl)
  mods _ _ _ := .none rfl (.inl rfl)
  write _ _ _ _ := ⟨rfl, .one nofun⟩
  alloc _ _ _ := ⟨rfl, .one nofun⟩
  ref _ _ _ _ := .none rfl (.inl rfl)
  get _ _ _ _ _ _ := .none rfl (.inr ⟨_, rfl, rfl, nofun⟩)
  has _ _ _ _ _ _ := .none rfl (.inr ⟨_, rfl, rfl, nofun⟩)
  keys _ _ _ _ _ := .none rfl (.inr ⟨_, rfl, rfl, nofun⟩)
  set _ _ _ _ _ _ _ := .none rfl (.inr ⟨_, rfl, rfl, nofun⟩)
  reg _ _ _ _ := .none rfl (.inr ⟨_, rfl, rfl, nofun⟩)
  hydr _ _ _ := .none rfl (.inl rfl)
  wb _ s a v h1 h2 := ⟨rfl, .one fun _ _ _ e => by cases e; exact ⟨h1, h2⟩⟩
  part _ _ _ _ _ := .none rfl (.inr ⟨_, rfl, rfl, nofun⟩)
  start _ _ _ := .none rfl (.inr ⟨_, rfl, rfl, nofun⟩)
  inst p s src css Δ e s' _ h := by
    refine ⟨h.1, ?_⟩
    have := WbOK.append (c := s.cells) (a := [.inst (s.nInst :: p) css src]) (.one nofun) h.2
    exact this
  caught _ s Δ _ s' _ h := ⟨by rw [replay, List.foldl_append]; exact h.1, h.2.append (.one nofun)⟩

/-- Whether no binding of the instance `p` was assigned since the last rendering of its template
    started. -/
def settledBy (p : IPath) : Bool → List Ev → Bool
  | b, [] => b
  | b, .wb q _ _ :: es => settledBy p (if q = p then false else b) es
  | b, .render q :: es => settledBy p (if q = p then true else b) es
  | b, _ :: es => settledBy p b es

theorem settledBy_append (p : IPath) : ∀ (a b : List Ev) (x : Bool),
    settledBy p x (a ++ b) = settledBy p (settledBy p x a) b
  | [], _, _ => rfl
  | e :: es, b, x => by cases e <;> simp only [List.cons_append, settledBy, settledBy_append p es b]

/-- The instance whose template is rendered, or one of whose bindings is assigned. -/
def Ev.owner : Ev → Option IPath
  | .wb q _ _ | .render q => some q
  | _ => none

/-- The flag of the current instance follows from the trace. -/
def PSettled : TProp := fun p s Δ _ s' =>
  s'.settled = settledBy p s.settled Δ ∧ ∀ e ∈ Δ, ∀ q, e.owner = some q → p <:+ q

theorem settledBy_deeper {p : IPath} (id : Nat) : ∀ (Δ : List Ev) (b : Bool),
    (∀ e ∈ Δ, ∀ q, e.owner = some q → (id :: p) <:+ q) → settledBy p b Δ = b
  | [], _, _ => rfl
  | e :: es, b, h => by
    have ih := settledBy_deeper (p := p) id es b fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hne : ∀ q, e.owner = some q → q ≠ p := by
      intro q hq hp
      have := (h e (List.mem_cons_self ..) q hq).length_le
      subst hp
      simp at this
      omega
    cases e <;> first
      | exact ih
      | (simp only [settledBy]; simp only [hne _ rfl, ite_false]; exact ih)

theorem PSettled.none {p : IPath} {s s' : St} {Δ : List Ev} {e : Option Err} (h1 : s'.settled = s.settled)
    (h2 : Δ = [] ∨ ∃ x, Δ = [x] ∧ x.owner = none) : PSettled p s Δ e s' := by
  rcases h2 with rfl | ⟨x, rfl, h2⟩
  · exact ⟨h1, nofun⟩
  · exact ⟨by rw [h1]; cases x <;> first | rfl | simp [Ev.owner] at h2, by simp [h2]⟩

theorem settled_closed : TClosed PSettled where
  refl _ _ := .none rfl (.inl rfl)
  comp p s Δ s1 Δ' e s2 _ h1 h2 := by
    refine ⟨by rw [settledBy_append, ← h1.1]; exact h2.1, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h1.2 x hx
    · exact h2.2 x hx
  plain _ _ e h := .none rfl (.inr ⟨e, rfl, by cases e <;> first | rfl | simp [Ev.plain] at h⟩)
  raise _ _ _ := .none rfl (.inr ⟨_, rfl, rfl⟩)
  fuel _ _ := .none rfl (.inl rfl)
  mods _ _ _ := .none rfl (.inl rfl)
  write _ _ _ _ := .none rfl (.inr ⟨_, rfl, rfl⟩)
  alloc _ _ _ := .none rfl (.inr ⟨_, rfl, rfl⟩)
  ref _ _ _ _ := .none rfl (.inl rfl)
  get _ _ _ _ _ _ := .none rfl (.inr ⟨_, rfl, rfl⟩)
  has _ _ _ _ _ _ := .none rfl (.inr ⟨_, rfl, rfl⟩)
  keys _ _ _ _ _ := .none rfl (.inr ⟨_, rfl, rfl⟩)
  set _ _ _ _ _ _ _ := .none rfl (.inr ⟨_, rfl, rfl⟩)
  reg _ _ _ _ := .none rfl (.inr ⟨_, rfl, rfl⟩)
  hydr _ _ _ := .none rfl (.inl rfl)
  wb p _ _ _ _ _ := ⟨by simp [settledBy, St.emit], by simp [Ev.owner]⟩
  part _ _ _ _ _ := .none rfl (.inr ⟨_, rfl, rfl⟩)
  start p _ _ := ⟨by simp [settledBy, St.emit], by simp [Ev.owner]⟩
  inst p s src css Δ e s' _ h := by
    refine ⟨?_, ?_⟩
    · exact (settledBy_deeper s.nInst Δ s.settled h.2).symm
    · intro x hx q hq
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [Ev.owner] at hq
      · exact (List.suffix_cons _ _).trans (h.2 x hx q hq)
  caught p s Δ v s' _ h := by
    refine ⟨by rw [settledBy_append]; exact h.1, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.2 x hx
    · simp at hx; subst hx; simp [Ev.owner]

/-! ## Style sheets, templates and instances -/

/-- The style sheets of the instances that were created, in order. -/
def cssOf (Δ : List Ev) : List (Nat × String) := Δ.filterMap fun
  | .inst _ css _ => css
  | _ => none

/-- Whether a template is rendered: that of an instance, or a part of a template that is a template of
    its own. -/
def Ev.isTmpl : Ev → Bool
  | .render _ | .part .. => true
  | _ => false

/-- Whether an instance is created. -/
def Ev.isInst : Ev → Bool
  | .inst .. => true
  | _ => false

/-- The style sheets that are added are those of the instances that are created
    (css.injected.server), and the trace has every template that is rendered and every instance. -/
def PCount : TProp := fun _ s Δ _ s' => s'.styles = s.styles ++ cssOf Δ ∧
  s'.tmpls.length = s.tmpls.length + Δ.countP Ev.isTmpl ∧ s'.nInst = s.nInst + Δ.countP Ev.isInst

theorem PCount.none {p : IPath} {s s' : St} {Δ : List Ev} {e : Option Err} (h1 : s'.styles = s.styles)
    (h2 : s'.tmpls = s.tmpls) (h3 : s'.nInst = s.nInst)
    (h4 : ∀ x ∈ Δ, x.isTmpl = false ∧ x.isInst = false) : PCount p s Δ e s' := by
  have a1 : cssOf Δ = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    have := (h4 x hx).2
    cases x <;> first | rfl | simp [Ev.isInst] at this
  have a2 : Δ.countP Ev.isTmpl = 0 := List.countP_eq_zero.mpr fun x hx => by simp [(h4 x hx).1]
  have a3 : Δ.countP Ev.isInst = 0 := List.countP_eq_zero.mpr fun x hx => by simp [(h4 x hx).2]
  exact ⟨by rw [h1, a1]; simp, by rw [h2, a2]; rfl, by rw [h3, a3]; rfl⟩

theorem count_closed : TClosed PCount where
  refl _ _ := .none rfl rfl rfl nofun
  comp p s Δ s1 Δ' e s2 _ h1 h2 := by
    obtain ⟨a1, a2, a3⟩ := h1
    obtain ⟨b1, b2, b3⟩ := h2
    refine ⟨by rw [b1, a1, cssOf, cssOf, cssOf, List.filterMap_append, List.append_assoc], ?_, ?_⟩ <;>
      rw [List.countP_append] <;> omega
  plain _ _ e h := .none rfl rfl rfl (by
    intro x hx; simp at hx; subst hx; cases x <;> first | exact ⟨rfl, rfl⟩ | simp [Ev.plain] at h)
  raise _ _ _ := .none rfl rfl rfl (by simp [Ev.isTmpl, Ev.isInst])
  fuel _ _ := .none rfl rfl rfl nofun
  mods _ _ _ := .none rfl rfl rfl nofun
  write _ _ _ _ := .none rfl rfl rfl (by simp [Ev.isTmpl, Ev.isInst])
  alloc _ _ _ := .none rfl rfl rfl (by simp [Ev.isTmpl, Ev.isInst])
  ref _ _ _ _ := .none rfl rfl rfl nofun
  get _ _ _ _ _ _ := .none rfl rfl rfl (by simp [Ev.isTmpl, Ev.isInst])
  has _ _ _ _ _ _ := .none rfl rfl rfl (by simp [Ev.isTmpl, Ev.isInst])
  keys _ _ _ _ _ := .none rfl rfl rfl (by simp [Ev.isTmpl, Ev.isInst])
  set _ _ _ _ _ _ _ := .none rfl rfl rfl (by simp [Ev.isTmpl, Ev.isInst])
  reg _ _ _ _ := .none rfl rfl rfl (by simp [Ev.isTmpl, Ev.isInst])
  hydr _ _ _ := .none rfl rfl rfl nofun
  wb _ _ _ _ _ _ := .none rfl rfl rfl (by simp [Ev.isTmpl, Ev.isInst])
  part _ _ _ _ _ := ⟨by simp [cssOf, St.emit], by simp [St.emit, Ev.isTmpl], by simp [St.emit, Ev.isInst]⟩
  start _ _ _ := ⟨by simp [cssOf, St.emit], by simp [St.emit, Ev.isTmpl], by simp [St.emit, Ev.isInst]⟩
  inst p s src css Δ e s' _ h := by
    obtain ⟨a1, a2, a3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · show s'.styles = _
      rw [a1]
      cases css <;> simp [St.emit, St.enter, cssOf]
    · show s'.tmpls.length = _
      rw [a2]; simp [St.emit, St.enter, Ev.isTmpl]
    · show s'.nInst = _
      rw [a3, List.countP_cons, show ((s.enter css).emit (.inst (s.nInst :: p) css src)).nInst = s.nInst + 1 from rfl]
      simp only [Ev.isInst, ite_true]; omega
  caught p s Δ v s' _ h := by
    obtain ⟨a1, a2, a3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · show s'.styles = _
      rw [a1]; simp [cssOf]
    · show s'.tmpls.length = _
      rw [a2]; simp [Ev.isTmpl]
    · show s'.nInst = _
      rw [a3]; simp [Ev.isInst]

/-! ## Contexts -/

/-- The `setContext` calls among some events that the instance `p` sees: its own and those of its
    ancestors, in order (sec-setcontext). -/
def setsFor (p : IPath) (tr : List Ev) : List (String × Val) :=
  tr.filterMap fun
    | .setCtx q k v => if q.isSuffixOf p then some (k, v) else none
    | _ => none

/-- The context that the instance `p` sees after some events: the entries `opt` of the root with
    those calls applied. -/
def ctxAt (opt : CMap String Val) (p : IPath) (tr : List Ev) : CMap String Val :=
  applySets (setsFor p tr) opt

theorem filterMap_congr {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x (List.mem_cons_self ..),
      filterMap_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem setsFor_append (p : IPath) (a b : List Ev) : setsFor p (a ++ b) = setsFor p a ++ setsFor p b :=
  List.filterMap_append

/-- A context read gives what the instance sees. -/
def ReadOK (opt : CMap String Val) (pre : List Ev) : Ev → Prop
  | .getCtx p k r => r = cget k (ctxAt opt p pre)
  | .hasCtx p k b => b = (cget k (ctxAt opt p pre)).isSome
  | .ctxKeys p ks => ks = ckeys (ctxAt opt p pre)
  | _ => True

/-- Every context read of a trace gives what the instance sees at that point. -/
def ReadsOK (opt : CMap String Val) (tr : List Ev) : Prop :=
  ∀ pre e post, tr = pre ++ e :: post → ReadOK opt pre e

theorem ReadsOK.snoc {opt : CMap String Val} {tr : List Ev} {e : Ev} (h : ReadsOK opt tr)
    (he : ReadOK opt tr e) : ReadsOK opt (tr ++ [e]) := by
  intro pre x post hp
  rcases List.append_eq_append_iff.mp hp with ⟨l, h1, h2⟩ | ⟨l, h1, h2⟩
  · cases l with
    | nil => simp at h1 h2; obtain ⟨rfl, -⟩ := h2; subst h1; exact he
    | cons y l => simp at h2
  · cases l with
    | nil => simp at h1 h2; obtain ⟨rfl, -⟩ := h2; subst h1; exact he
    | cons y l => simp only [List.cons_append, List.cons.injEq] at h2; obtain ⟨rfl, -⟩ := h2; exact h pre x l h1

/-- The component contexts `cur` of the instance `p` and its ancestors, over the maps `maps`: each
    sees what `ctxAt` says, and the map of an instance is its own and not the `context` option. -/
def CtxOK (opt : CMap String Val) (maps : List (CMap String Val)) (tr : List Ev) :
    IPath → List (Option Nat) → Prop
  | [], cs => viewOf maps cs = opt ∧ (cs = [some 0] ∨ cs = [none])
  | id :: p, c :: cs => viewOf maps (c :: cs) = ctxAt opt (id :: p) tr ∧
      (∀ r, c = some r → r ≠ 0 ∧ r < maps.length ∧ some r ∉ cs) ∧ CtxOK opt maps tr p cs
  | _ :: _, [] => False

/-- What holds of the contexts at every moment of a render: `opt` are the entries that the root
    context sees and `m0` the `Map` of the `context` option. -/
structure CtxInv (opt m0 : CMap String Val) (p : IPath) (s : St) : Prop where
  ctx : CtxOK opt s.maps s.trace p s.cur
  zero : s.maps[0]? = some m0
  reads : ReadsOK opt s.trace
  fresh : (∀ i ∈ p, i < s.nInst) ∧ ∀ q k v, .setCtx q k v ∈ s.trace → ∀ i ∈ q, i < s.nInst

theorem viewOf_congr {maps maps' : List (CMap String Val)} : ∀ {cs : List (Option Nat)},
    (∀ r, some r ∈ cs → maps'[r]?.getD [] = maps[r]?.getD []) → viewOf maps' cs = viewOf maps cs
  | [], _ => rfl
  | some r :: _, h => h r (List.mem_cons_self ..)
  | none :: cs, h => viewOf_congr (cs := cs) fun r hr => h r (List.mem_cons_of_mem _ hr)

theorem CtxOK.range {opt : CMap String Val} {maps : List (CMap String Val)} {tr : List Ev}
    (h0 : maps ≠ []) : ∀ {p : IPath} {cs : List (Option Nat)}, CtxOK opt maps tr p cs →
      ∀ r, some r ∈ cs → r < maps.length
  | [], cs, h, r, hr => by
    rcases h.2 with rfl | rfl <;> simp at hr
    subst hr; exact List.length_pos_iff.mpr h0
  | _ :: _, [], h, _, _ => h.elim
  | id :: p, c :: cs, h, r, hr => by
    rcases List.mem_cons.mp hr with hr | hr
    · exact (h.2.1 r hr.symm).2.1
    · exact h.2.2.range h0 r hr

/-- The contexts of `p` and its ancestors do not depend on other maps, nor on events without a
    `setContext` call that they see. -/
theorem CtxOK.congr {opt : CMap String Val} {maps maps' : List (CMap String Val)} {tr tr' : List Ev}
    (hl : maps.length ≤ maps'.length) : ∀ {p : IPath} {cs : List (Option Nat)}, CtxOK opt maps tr p cs →
      (∀ r, some r ∈ cs → maps'[r]?.getD [] = maps[r]?.getD []) →
      (∀ q, q ≠ [] → q <:+ p → setsFor q tr' = setsFor q tr) → CtxOK opt maps' tr' p cs
  | [], _, h, hm, _ => ⟨by rw [viewOf_congr hm]; exact h.1, h.2⟩
  | _ :: _, [], h, _, _ => h
  | id :: p, c :: cs, h, hm, ht => by
    refine ⟨by rw [viewOf_congr hm, h.1, ctxAt, ctxAt, ht _ (by simp) (List.suffix_refl _)], ?_, ?_⟩
    · intro r hr
      obtain ⟨a, b, c⟩ := h.2.1 r hr
      exact ⟨a, by omega, c⟩
    · exact h.2.2.congr hl (fun r hr => hm r (List.mem_cons_of_mem _ hr))
        fun q hq hs => ht q hq (hs.trans (List.suffix_cons _ _))

/-- During the computations of an instance, the contexts stay as `CtxInv` says, and the contexts of
    the ancestors are the same at the end. -/
def PCtx (opt m0 : CMap String Val) : TProp := fun p s _ _ s' =>
  p ≠ [] → CtxInv opt m0 p s → CtxInv opt m0 p s' ∧ s'.cur.tail = s.cur.tail ∧ s.nInst ≤ s'.nInst

theorem CtxInv.same {opt m0 : CMap String Val} {p : IPath} {s s' : St} (h : CtxInv opt m0 p s)
    (h1 : s'.maps = s.maps) (h2 : s'.cur = s.cur) (h3 : s'.nInst = s.nInst)
    (h4 : s'.trace = s.trace ∨ ∃ e, s'.trace = s.trace ++ [e] ∧ ReadOK opt s.trace e ∧
      ∀ q k v, e ≠ .setCtx q k v) : CtxInv opt m0 p s' := by
  rcases h4 with h4 | ⟨e, h4, h5, h6⟩
  · exact ⟨by rw [h1, h2, h4]; exact h.ctx, by rw [h1]; exact h.zero, by rw [h4]; exact h.reads,
      by rw [h3, h4]; exact h.fresh⟩
  · refine ⟨?_, by rw [h1]; exact h.zero, by rw [h4]; exact h.reads.snoc h5, ?_⟩
    · rw [h1, h2, h4]
      refine h.ctx.congr (Nat.le_refl _) (fun _ _ => rfl) fun q _ _ => ?_
      rw [setsFor_append]
      have : setsFor q [e] = [] := by
        cases e <;> first | rfl | exact absurd rfl (h6 _ _ _)
      simp [this]
    · rw [h3, h4]
      refine ⟨h.fresh.1, fun q k v hq => ?_⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact h.fresh.2 q k v hq
      · simp at hq; exact absurd hq.symm (h6 _ _ _)

theorem PCtx.same {opt m0 : CMap String Val} {p : IPath} {s s' : St} {Δ : List Ev} {e : Option Err}
    (h1 : s'.maps = s.maps) (h2 : s'.cur = s.cur) (h3 : s'.nInst = s.nInst)
    (h4 : s'.trace = s.trace ∨ ∃ e, s'.trace = s.trace ++ [e] ∧
      (p ≠ [] → CtxInv opt m0 p s → ReadOK opt s.trace e) ∧ ∀ q k v, e ≠ .setCtx q k v) :
    PCtx opt m0 p s Δ e s' := fun hp h =>
  ⟨h.same h1 h2 h3 (h4.imp id fun ⟨e, a, b, c⟩ => ⟨e, a, b hp h, c⟩), by rw [h2], by omega⟩

/-- The map of the current component context has what the instance sees. -/
theorem CtxInv.map {opt m0 : CMap String Val} {p : IPath} {s : St} (h : CtxInv opt m0 p s)
    (hp : p ≠ []) {r : Nat} {cs : List (Option Nat)} (hc : s.cur = some r :: cs) :
    s.map r = ctxAt opt p s.trace := by
  cases p with
  | nil => exact absurd rfl hp
  | cons id p =>
    have := h.ctx
    rw [hc] at this
    exact this.1

theorem ctx_closed (opt m0 : CMap String Val) : TClosed (PCtx opt m0) where
  refl _ _ := .same rfl rfl rfl (.inl rfl)
  comp p s Δ s1 Δ' e s2 _ h1 h2 hp h := by
    obtain ⟨a, b, c⟩ := h1 hp h
    obtain ⟨a', b', c'⟩ := h2 hp a
    exact ⟨a', b'.trans b, Nat.le_trans c c'⟩
  plain _ _ e he := .same rfl rfl rfl (.inr ⟨e, rfl, fun _ _ => by cases e <;> first | trivial | simp [Ev.plain] at he,
    by intro q k v h; subst h; simp [Ev.plain] at he⟩)
  raise _ _ _ := .same rfl rfl rfl (.inr ⟨_, rfl, fun _ _ => trivial, nofun⟩)
  fuel _ _ := .same rfl rfl rfl (.inl rfl)
  mods _ _ _ := .same rfl rfl rfl (.inl rfl)
  write _ _ _ _ := .same rfl rfl rfl (.inr ⟨_, rfl, fun _ _ => trivial, nofun⟩)
  alloc _ _ _ := .same rfl rfl rfl (.inr ⟨_, rfl, fun _ _ => trivial, nofun⟩)
  reg _ _ _ _ := .same rfl rfl rfl (.inr ⟨_, rfl, fun _ _ => trivial, nofun⟩)
  hydr _ _ _ := .same rfl rfl rfl (.inl rfl)
  wb _ _ _ _ _ _ := .same rfl rfl rfl (.inr ⟨_, rfl, fun _ _ => trivial, nofun⟩)
  part _ _ _ _ _ := .same rfl rfl rfl (.inr ⟨_, rfl, fun _ _ => trivial, nofun⟩)
  start _ _ _ := .same rfl rfl rfl (.inr ⟨_, rfl, fun _ _ => trivial, nofun⟩)
  get p s r cs k hc := .same rfl rfl rfl (.inr ⟨_, rfl, fun hp h => by
    show cget k (s.map r) = _; rw [h.map hp hc], nofun⟩)
  has p s r cs k hc := .same rfl rfl rfl (.inr ⟨_, rfl, fun hp h => by
    show (cget k (s.map r)).isSome = _; rw [h.map hp hc], nofun⟩)
  keys p s r cs hc := .same rfl rfl rfl (.inr ⟨_, rfl, fun hp h => by
    show ckeys (s.map r) = _; rw [h.map hp hc], nofun⟩)
  ref p s cs hc hp h := by
    cases p with
    | nil => exact absurd rfl hp
    | cons id p =>
      have hx := h.ctx
      rw [hc] at hx
      have hne : s.maps ≠ [] := by intro e; have := h.zero; rw [e] at this; simp at this
      have hr := hx.2.2.range hne
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, h.reads, h.fresh⟩, by simp [hc], Nat.le_refl _⟩
      · show ((s.maps ++ [viewOf s.maps cs])[s.maps.length]?).getD [] = _
        simp only [List.getElem?_concat_length, Option.getD_some]
        exact hx.1
      · intro r e
        cases e
        refine ⟨by have := List.length_pos_iff.mpr hne; omega, by simp, fun hm => ?_⟩
        exact Nat.lt_irrefl _ (hr _ hm)
      · refine hx.2.2.congr (by simp) (fun r hm => ?_) fun _ _ _ => rfl
        rw [List.getElem?_append_left (hr r hm)]
      · show (s.maps ++ _)[0]? = _
        rw [List.getElem?_append_left (List.length_pos_iff.mpr hne)]
        exact h.zero
  set p s r cs k v hc hp h := by
    cases p with
    | nil => exact absurd rfl hp
    | cons id p =>
      have hx := h.ctx
      rw [hc] at hx
      obtain ⟨hr0, hrl, hrn⟩ := hx.2.1 r rfl
      have hself : List.isSuffixOf (id :: p) (id :: p) = true := by simp
      refine ⟨⟨?_, ?_, h.reads.snoc trivial, h.fresh.1, ?_⟩, by simp [St.emit], Nat.le_refl _⟩
      · show CtxOK opt _ _ (id :: p) s.cur
        rw [hc]
        refine ⟨?_, ?_, ?_⟩
        · show ((s.maps.set r _)[r]?).getD [] = _
          rw [List.getElem?_set_self hrl]
          have : setsFor (id :: p) [.setCtx (id :: p) k v] = [(k, v)] := by simp [setsFor]
          show cset k v (s.map r) = applySets (setsFor (id :: p) (s.trace ++ [_])) opt
          rw [setsFor_append, this, applySets_append, h.map hp hc]
          rfl
        · intro r' e
          cases e
          exact ⟨hr0, by simpa [St.emit] using hrl, hrn⟩
        · refine hx.2.2.congr (by simp [St.emit]) (fun r' hm => ?_) fun q hq hs => ?_
          · have : r ≠ r' := by rintro rfl; exact hrn hm
            simp [St.emit, List.getElem?_set_ne this]
          · simp only [St.emit, setsFor_append]
            have : setsFor q [.setCtx (id :: p) k v] = [] := by
              have : ¬(id :: p) <:+ q := fun e => by
                have h1 := e.length_le
                have h2 := hs.length_le
                simp at h1; omega
              simp [setsFor, this]
            simp [this]
      · show (s.maps.set r _)[0]? = _
        rw [List.getElem?_set_ne hr0]
        exact h.zero
      · intro q k' v' hq
        rcases List.mem_append.mp hq with hq | hq
        · exact h.fresh.2 q k' v' hq
        · simp at hq; obtain ⟨rfl, -, -⟩ := hq; exact h.fresh.1
  inst p s src css Δ e s' ht h1 hp h := by
    have hin : CtxInv opt m0 (s.nInst :: p) ((s.enter css).emit (.inst (s.nInst :: p) css src)) := by
      have hold : ∀ q, setsFor q (s.trace ++ [.inst (s.nInst :: p) css src]) = setsFor q s.trace := by
        intro q; rw [setsFor_append]; simp [setsFor]
      refine ⟨⟨?_, by simp, ?_⟩, h.zero, h.reads.snoc trivial, ?_, ?_⟩
      · show viewOf s.maps s.cur = ctxAt opt _ (s.trace ++ _)
        rw [ctxAt, hold]
        have : setsFor (s.nInst :: p) s.trace = setsFor p s.trace := by
          unfold setsFor
          apply filterMap_congr
          intro x hx
          cases x <;> try rfl
          rename_i q k v
          have hne : q ≠ s.nInst :: p := by
            rintro rfl
            exact Nat.lt_irrefl _ (h.fresh.2 _ k v hx _ (List.mem_cons_self ..))
          have : q.isSuffixOf (s.nInst :: p) = q.isSuffixOf p := by
            rw [Bool.eq_iff_iff, List.isSuffixOf_iff_suffix, List.isSuffixOf_iff_suffix, List.suffix_cons_iff]
            simp [hne]
          simp only [this]
        rw [this]
        cases p with
        | nil => exact absurd rfl hp
        | cons id p =>
          have := h.ctx
          rcases hcur : s.cur with _ | ⟨c, cs⟩
          · rw [hcur] at this; exact this.elim
          · rw [hcur] at this; exact this.1
      · exact h.ctx.congr (Nat.le_refl _) (fun _ _ => rfl) fun q _ _ => hold q
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · simp [St.emit, St.enter]
        · have := h.fresh.1 i hi; simp [St.emit, St.enter]; omega
      · intro q k v hq i hi
        have hq : Ev.setCtx q k v ∈ s.trace ++ [.inst (s.nInst :: p) css src] := hq
        have : Ev.setCtx q k v ∈ s.trace := by simpa using hq
        have := h.fresh.2 q k v this i hi
        simp [St.emit, St.enter]; omega
    obtain ⟨a, b, c⟩ := h1 (by simp) hin
    have hcur : s'.cur.tail = s.cur := b
    have hc : s.nInst + 1 ≤ s'.nInst := c
    refine ⟨⟨?_, a.zero, a.reads, fun i hi => ?_, a.fresh.2⟩, rfl, by show s.nInst ≤ s'.nInst; omega⟩
    · show CtxOK opt s'.maps s'.trace p s.cur
      have := a.ctx
      rcases hs : s'.cur with _ | ⟨c, cs⟩
      · rw [hs] at this; exact this.elim
      · rw [hs] at this hcur
        simp only [List.tail_cons] at hcur
        subst hcur
        exact this.2.2
    · have := h.fresh.1 i hi; show i < s'.nInst; omega
  caught p s Δ v s' _ h1 hp h := by
    obtain ⟨a, b, c⟩ := h1 hp h
    exact ⟨a.same rfl rfl rfl (.inr ⟨_, rfl, trivial, nofun⟩), b, c⟩

end SvelteSSR.Pkg18SsrHydration02
