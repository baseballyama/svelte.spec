/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-02: properties of the events of a server render. A
  property `P p s Δ e s'` relates the state `s` before a computation of the instance `p`, the events `Δ`
  that it adds to the trace, how it ends (`e`), and the state `s'` after it. `TClosed` lists the cases
  that make it hold for every template and component (`TClosed.closed`).
-/
import SvelteSSR.Pkg18SsrHydration02Closed

namespace SvelteSSR.Pkg18SsrHydration02

open SvelteRender.Comp (CMap cget cset ckeys)

set_option linter.unusedSimpArgs false

/-- How a computation ends: `none` when it returns. -/
def errOf {α : Type} : Except Err α → Option Err
  | .ok _ => none
  | .error e => some e

/-- A relation between the state before, the new events, the end and the state after. -/
abbrev TProp := IPath → St → List Ev → Option Err → St → Prop

/-- The property of computations of a relation. -/
def TQ (P : TProp) : MProp := fun p _ m =>
  ∀ s, ∃ Δ, (m s).2.trace = s.trace ++ Δ ∧ P p s Δ (errOf (m s).1) (m s).2

/-- The entries of the map `r`. -/
def St.map (s : St) (r : Nat) : CMap String Val := s.maps[r]?.getD []

/-- The state after an instance ends: what `withInst` restores. -/
def St.leave (s' s : St) : St :=
  { s' with cur := s.cur, own := s.own, settled := s.settled, cbs := s'.cbs ++ s'.own }

/-- The cases of the evaluation of an expression. -/
structure TClosedE (P : TProp) : Prop where
  refl : ∀ p s, P p s [] none s
  comp : ∀ p s Δ s1 Δ' e s2, s1.trace = s.trace ++ Δ → P p s Δ none s1 → P p s1 Δ' e s2 →
    P p s (Δ ++ Δ') e s2
  plain : ∀ p s e, (e.plain = true ∧ ∀ q, e = .head q → q = p) → P p s [e] none (s.emit e)
  raise : ∀ p s v, P p s [.raise v] (some (.user v)) (s.emit (.raise v))
  mods : ∀ p s l, P p s [] none { s with mods := l }
  write : ∀ p s a v, P p s [.write a v] none ({ s with cells := s.cells.set a v }.emit (.write a v))
  ref : ∀ p s cs, s.cur = none :: cs → P p s [] none
    { s with maps := s.maps ++ [viewOf s.maps cs], cur := some s.maps.length :: cs }
  get : ∀ p s r cs k, s.cur = some r :: cs →
    P p s [.getCtx p k (cget k (s.map r))] none (s.emit (.getCtx p k (cget k (s.map r))))
  has : ∀ p s r cs k, s.cur = some r :: cs →
    P p s [.hasCtx p k (cget k (s.map r)).isSome] none (s.emit (.hasCtx p k (cget k (s.map r)).isSome))
  keys : ∀ p s r cs, s.cur = some r :: cs →
    P p s [.ctxKeys p (ckeys (s.map r))] none (s.emit (.ctxKeys p (ckeys (s.map r))))

/-- The cases of a template without component elements. -/
structure TClosedT (P : TProp) : Prop extends TClosedE P where
  fuel : ∀ p s, P p s [] (some .fuel) s
  alloc : ∀ p s v, P p s [.alloc s.cells.length v] none
    ({ s with cells := s.cells ++ [v] }.emit (.alloc s.cells.length v))
  set : ∀ p s r cs k v, s.cur = some r :: cs → P p s [.setCtx p k v] none
    ({ s with maps := s.maps.set r (cset k v (s.map r)) }.emit (.setCtx p k v))
  reg : ∀ p s vs e, P p s [.reg s.nCb] none
    ({ s with own := s.own ++ [Cb.mk s.nCb vs e], nCb := s.nCb + 1 }.emit (.reg s.nCb))
  hydr : ∀ p s t, P p s [] none { s with hydr := t }
  wb : ∀ p s a v, s.cells[a]? = some .undef → v ≠ .undef → P p s [.wb p a v] none
    ({ s with cells := s.cells.set a v, settled := false }.emit (.wb p a v))
  part : ∀ p s t q f, P p s [.part t q] none ({ s with tmpls := s.tmpls ++ [f] }.emit (.part t q))
  caught : ∀ p s Δ v s', s'.trace = s.trace ++ Δ → P p s Δ (some (.user v)) s' →
    P p s (Δ ++ [.caught]) none (s'.emit .caught)

/-- The cases of the induction. -/
structure TClosed (P : TProp) : Prop extends TClosedT P where
  start : ∀ p s f, P p s [.render p] none
    ({ s with settled := true, tmpls := s.tmpls ++ [f] }.emit (.render p))
  inst : ∀ p s src css Δ e s',
    s'.trace = ((s.enter css).emit (.inst (s.nInst :: p) css src)).trace ++ Δ →
    P (s.nInst :: p) ((s.enter css).emit (.inst (s.nInst :: p) css src)) Δ e s' →
    P p s (.inst (s.nInst :: p) css src :: Δ) e (s'.leave s)

section
variable {P : TProp}

theorem TQ_prim {α : Type} (p : IPath) (m : M α) (h : ∀ s, ∃ Δ, (m s).2.trace = s.trace ++ Δ ∧
    P p s Δ (errOf (m s).1) (m s).2) : TQ P p m := h

theorem TQ_same {α : Type} (h : TClosedE P) (p : IPath) (m : M α) (hm : ∀ s, ∃ a, m s = (.ok a, s)) :
    TQ P p m := fun s => by
  obtain ⟨a, ha⟩ := hm s
  exact ⟨[], by simp [ha], by rw [ha]; exact h.refl p s⟩

theorem TQ_bind {α β : Type} (h : TClosedE P) (p : IPath) (m : M α) (f : α → M β) (hm : TQ P p m)
    (hf : ∀ a, TQ P p (f a)) : TQ P p (M.bind m f) := fun s => by
  obtain ⟨Δ, h1, h2⟩ := hm s
  rcases hs : m s with ⟨_ | a, s1⟩
  · rw [bind_error hs]
    rw [hs] at h1 h2
    exact ⟨Δ, h1, h2⟩
  · rw [bind_ok hs]
    rw [hs] at h1 h2
    obtain ⟨Δ', h3, h4⟩ := hf a s1
    exact ⟨Δ ++ Δ', by rw [h3, h1, List.append_assoc], h.comp p s Δ s1 Δ' _ _ h1 h2 h4⟩

theorem TQ_step {α : Type} {p : IPath} {m : M α} {s : St} {a : Except Err α} {s' : St} {e : Ev}
    (hm : m s = (a, s'.emit e)) (ht : s'.trace = s.trace) (hP : P p s [e] (errOf a) (s'.emit e)) :
    ∃ Δ, (m s).2.trace = s.trace ++ Δ ∧ P p s Δ (errOf (m s).1) (m s).2 :=
  ⟨[e], by simp [hm, St.emit, ht], by rw [hm]; exact hP⟩

theorem TQ_ctxRef (h : TClosedE P) (p : IPath) : TQ P p ctxRef := fun s => by
  unfold ctxRef
  split
  · exact ⟨[.raise (.err "lifecycle_outside_component")], rfl, h.raise p s _⟩
  · exact ⟨[], by simp, h.refl p s⟩
  · rename_i cs hc
    exact ⟨[], by simp, h.ref p s cs hc⟩

theorem ctxRef_ok {s : St} {r : Nat} {s' : St} (h : ctxRef s = (.ok r, s')) :
    ∃ cs, s'.cur = some r :: cs := by
  unfold ctxRef at h
  split at h
  · simp [Pkg18SsrHydration02.raise] at h
  · rename_i r' cs hc
    simp only [Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨cs, hc⟩
  · simp only [Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl⟩

/-- A context function: the map of the context, then something that succeeds and records an event. -/
theorem TQ_ctx {α : Type} (h : TClosedE P) (p : IPath) (f : Nat → M α)
    (hf : ∀ r cs s, s.cur = some r :: cs → ∃ Δ, (f r s).2.trace = s.trace ++ Δ ∧
      P p s Δ (errOf (f r s).1) (f r s).2) : TQ P p (M.bind ctxRef f) := fun s => by
  obtain ⟨Δ, h1, h2⟩ := TQ_ctxRef h p s
  rcases hs : ctxRef s with ⟨_ | r, s1⟩
  · rw [bind_error hs]
    rw [hs] at h1 h2
    exact ⟨Δ, h1, h2⟩
  · rw [bind_ok hs]
    rw [hs] at h1 h2
    obtain ⟨cs, hc⟩ := ctxRef_ok hs
    obtain ⟨Δ', h3, h4⟩ := hf r cs s1 hc
    exact ⟨Δ ++ Δ', by rw [h3, h1, List.append_assoc], h.comp p s Δ s1 Δ' _ _ h1 h2 h4⟩

theorem TClosedE.closedE (h : TClosedE P) : ClosedE (TQ P) where
  pure p _ a := TQ_same h p _ fun s => ⟨a, pure_apply a s⟩
  bind p _ _ m f hm hf := TQ_bind h p m f hm hf
  log p l := fun s => TQ_step (s' := s) rfl rfl (h.plain p s _ ⟨rfl, nofun⟩)
  raise p _ v := fun s => TQ_step (s' := s) rfl rfl (h.raise p s v)
  readCell p a := TQ_same h p _ fun s => ⟨_, rfl⟩
  readMod p i := TQ_same h p _ fun s => ⟨_, rfl⟩
  readAborted p := TQ_same h p _ fun s => ⟨_, rfl⟩
  writeMod p i v := fun s => ⟨[], by simp [writeMod], h.mods p s _⟩
  writeCell p a v := fun s => by
    cases a with
    | none => exact ⟨[], by simp [writeCell], h.refl p s⟩
    | some a => exact TQ_step (s' := { s with cells := s.cells.set a v }) rfl rfl (h.write p s a v)
  getCtx p k := by
    simp only [Pkg18SsrHydration02.getCtx, bind_eq, pure_eq]
    refine TQ_ctx h p _ fun r cs s hc => ?_
    exact TQ_step (s' := s) (a := .ok ((cget k (s.map r)).getD .undef))
      (by simp only [bind_apply, pure_apply, readMap, Pkg18SsrHydration02.emit]; rfl) rfl (h.get p s r cs k hc)
  hasCtx p k := by
    simp only [Pkg18SsrHydration02.hasCtx, bind_eq, pure_eq]
    refine TQ_ctx h p _ fun r cs s hc => ?_
    exact TQ_step (s' := s) (a := .ok (.bool (cget k (s.map r)).isSome))
      (by simp only [bind_apply, pure_apply, readMap, Pkg18SsrHydration02.emit]; rfl) rfl (h.has p s r cs k hc)
  ctxKeys p := by
    simp only [Pkg18SsrHydration02.ctxKeys, bind_eq, pure_eq]
    refine TQ_ctx h p _ fun r cs s hc => ?_
    exact TQ_step (s' := s) (a := .ok (.list (ckeys (s.map r))))
      (by simp only [bind_apply, pure_apply, readMap, Pkg18SsrHydration02.emit]; rfl) rfl (h.keys p s r cs hc)

/-- A template has the property, when the cases hold and its component elements have it. -/
theorem TClosedT.closedT (h : TClosedT P) : ClosedT (TQ P) where
  toClosedE := h.toTClosedE.closedE
  alloc p v := fun s => TQ_step (s' := { s with cells := s.cells ++ [v] }) rfl rfl (h.alloc p s v)
  setCtx p k v := by
    simp only [Pkg18SsrHydration02.setCtx, bind_eq, pure_eq]
    refine TQ_ctx h.toTClosedE p _ fun r cs s hc => ?_
    exact TQ_step (s' := { s with maps := s.maps.set r (cset k v (s.map r)) }) (a := .ok _)
      (by simp only [bind_apply, writeMap, Pkg18SsrHydration02.emit]; rfl) rfl (h.set p s r cs k v hc)
  register p vs e := fun s =>
    TQ_step (s' := { s with own := s.own ++ [Cb.mk s.nCb vs e], nCb := s.nCb + 1 }) rfl rfl (h.reg p s vs e)
  hydrPut p C k v := fun s => by
    unfold Pkg18SsrHydration02.hydrPut
    split
    · exact ⟨[], by simp, h.hydr p s _⟩
    · exact TQ_step (s' := s) rfl rfl (h.raise p s _)
  mark p t q v := ⟨fun s => TQ_step (s' := s) rfl rfl (h.plain p s _ ⟨rfl, nofun⟩),
    fun s => TQ_step (s' := s) rfl rfl (h.plain p s _ ⟨rfl, nofun⟩),
    fun s => TQ_step (s' := s) rfl rfl (h.plain p s _ ⟨rfl, fun q e => by cases e; rfl⟩)⟩
  headOut p x y := fun s => TQ_step (s' := s) rfl rfl (h.plain p s _ ⟨rfl, nofun⟩)
  writeBack1 p a v := fun s => by
    unfold Pkg18SsrHydration02.writeBack1
    split
    · rename_i hc
      exact ⟨[.wb p a v], rfl, h.wb p s a v hc.1 hc.2⟩
    · exact ⟨[], by simp, h.refl p s⟩
  startPart p t q f := fun s =>
    TQ_step (s' := { s with tmpls := s.tmpls ++ [f] }) (a := .ok _) rfl rfl (h.part p s t q f)
  guard p _ body g hb hg := fun s => by
    obtain ⟨Δ, h1, h2⟩ := hb s
    unfold Pkg18SsrHydration02.guard
    split
    · rename_i v s' hs
      rw [hs] at h1 h2
      split
      · rename_i g
        obtain ⟨Δ', h3, h4⟩ := hg _ rfl v (s'.emit .caught)
        have h5 : (s'.emit .caught).trace = s.trace ++ (Δ ++ [.caught]) := by
          simp only [St.emit]; rw [show s'.trace = _ from h1, List.append_assoc]
        exact ⟨Δ ++ [.caught] ++ Δ', by rw [h3, h5, List.append_assoc],
          h.comp p s _ _ _ _ _ h5 (h.caught p s Δ v s' h1 h2) h4⟩
      · exact ⟨Δ, h1, h2⟩
    · exact ⟨Δ, h1, h2⟩

/-- **Every template and component has the property**, when the cases hold. -/
theorem TClosed.closed (h : TClosed P) : Closed (TQ P) where
  toClosedT := h.toTClosedT.closedT
  fuel p _ := fun s => ⟨[], by simp [outOfFuel], h.fuel p s⟩
  finals p ds vs := TQ_same h.toTClosedE p _ fun s => ⟨_, rfl⟩
  readSettled p := TQ_same h.toTClosedE p _ fun s => ⟨_, rfl⟩
  startRender p f := fun s =>
    TQ_step (s' := { s with settled := true, tmpls := s.tmpls ++ [f] }) (a := .ok _) rfl rfl (h.start p s f)
  inst p _ src css f hf := fun s => by
    obtain ⟨Δ, h1, h2⟩ := hf s.nInst ((s.enter css).emit (.inst (s.nInst :: p) css src))
    refine ⟨.inst (s.nInst :: p) css src :: Δ, ?_, h.inst p s src css Δ _ _ h1 h2⟩
    show (f s.nInst _).2.trace = _
    rw [h1]
    simp [St.emit, St.enter]
end

end SvelteSSR.Pkg18SsrHydration02
