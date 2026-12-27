/-
  Annex D.7 (SvelteSSR), package 91-annex-b-legacy-15: a component without asynchronous work renders the same
  in both modes (legacy.api.render, api.render.sync-mode-await).

  Asynchronous work is `await` in the script of the root and calls of `hydratable`. Without it (`App.quiet`),
  a render does not depend on the mode, on whether the runtime is in async mode, or on the promises
  (`content_quiet`), and it has no hydratable values.
-/
import SvelteSSR.Pkg91AnnexBLegacy15Render

namespace SvelteSSR.Pkg91AnnexBLegacy15

open Pkg18SsrHydration02 (Val Expr Param Stmt Node Frag Brs Comp Cfg World Err DN M Env Out Attr Pos
  bind_eq pure_eq)

/-! ## No calls of `hydratable` -/

/-- The statement does not call `hydratable`. -/
def Quiet.stmt : Stmt → Bool
  | .hydr .. => false
  | _ => true

mutual
/-- No component in the node calls `hydratable`. -/
def Quiet.node : Node → Bool
  | .text _ | .lit _ | .html _ | .title _ => true
  | .el _ _ f | .dyn _ _ f | .key _ f | .render _ f | .boundary f | .head f => Quiet.frag f
  | .ifc b => Quiet.brs b
  | .each _ f g | .aw _ f g | .boundaryF f g => Quiet.frag f && Quiet.frag g
  | .comp _ c => Quiet.comp c

/-- No component in the fragment calls `hydratable`. -/
def Quiet.frag : Frag → Bool
  | .nil => true
  | .cons n f => Quiet.node n && Quiet.frag f
  | .const _ f => Quiet.frag f

/-- No component in the branches calls `hydratable`. -/
def Quiet.brs : Brs → Bool
  | .els f => Quiet.frag f
  | .br _ f b => Quiet.frag f && Quiet.brs b

/-- Neither the component nor one inside it calls `hydratable`. -/
def Quiet.comp : Comp → Bool
  | .mk _ ss f _ => ss.all Quiet.stmt && Quiet.frag f
end

/-- The root has no asynchronous work. -/
def App.quiet (a : App) : Bool :=
  a.script.all (fun | .sync s => Quiet.stmt s | .await _ => false) && Quiet.frag a.body

/-! ## The induction -/

/-- The computation leaves the hydratable table as it is. -/
def Keeps {α : Type} (m : M α) : Prop := ∀ s, (m s).2.hydr = s.hydr

/-- Two computations are the same, and leave the hydratable table as it is. -/
structure Same {α : Type} (m m' : M α) : Prop where
  eq : m = m'
  keeps : Keeps m

theorem Same.refl {α : Type} {m : M α} (h : Keeps m) : Same m m := ⟨rfl, h⟩

theorem keeps_pure {α : Type} (a : α) : Keeps (M.pure a) := fun s => by rw [Pkg18SsrHydration02.pure_apply]

theorem keeps_bind {α β : Type} {m : M α} {f : α → M β} (hm : Keeps m) (hf : ∀ a, Keeps (f a)) :
    Keeps (M.bind m f) := fun s => by
  have h := hm s
  rcases hs : m s with ⟨_ | a, s1⟩ <;> rw [hs] at h
  · rw [Pkg18SsrHydration02.bind_error hs]; exact h
  · rw [Pkg18SsrHydration02.bind_ok hs]; exact (hf a s1).trans h

theorem Same.bind {α β : Type} {m m' : M α} {f f' : α → M β} (hm : Same m m') (hf : ∀ a, Same (f a) (f' a)) :
    Same (M.bind m f) (M.bind m' f') :=
  ⟨by rw [hm.eq, show f = f' from funext fun a => (hf a).eq], keeps_bind hm.keeps fun a => (hf a).keeps⟩

theorem keeps_ctxRef {α : Type} {f : Nat → M α} (h : ∀ r, Keeps (f r)) :
    Keeps (M.bind Pkg18SsrHydration02.ctxRef f) :=
  keeps_bind (fun s => by unfold Pkg18SsrHydration02.ctxRef; split <;> rfl) h

theorem keeps_closed : Pkg18SsrHydration02.ClosedE fun _ _ m => Keeps m where
  pure _ _ a := keeps_pure a
  bind _ _ _ _ _ := keeps_bind
  log _ _ := fun _ => rfl
  raise _ _ _ := fun _ => rfl
  readCell _ _ := fun _ => rfl
  writeCell _ a _ := fun _ => by cases a <;> rfl
  readMod _ _ := fun _ => rfl
  writeMod _ _ _ := fun _ => rfl
  readAborted _ := fun _ => rfl
  getCtx _ _ := keeps_ctxRef fun _ => keeps_bind (fun _ => rfl) fun _ => keeps_bind (fun _ => rfl) fun _ => keeps_pure _
  hasCtx _ _ := keeps_ctxRef fun _ => keeps_bind (fun _ => rfl) fun _ => keeps_bind (fun _ => rfl) fun _ => keeps_pure _
  ctxKeys _ := keeps_ctxRef fun _ => keeps_bind (fun _ => rfl) fun _ => keeps_bind (fun _ => rfl) fun _ => keeps_pure _

theorem keeps_ev (env : Env) (e : Expr) : Keeps (Pkg18SsrHydration02.ev env e) :=
  Pkg18SsrHydration02.closed_ev keeps_closed env e

theorem keeps_evAt (env : Env) (q : Pos) (e : Expr) : Keeps (Pkg18SsrHydration02.evAt env q e) := by
  simp only [Pkg18SsrHydration02.evAt, bind_eq, pure_eq]
  exact keeps_bind (fun _ => rfl) fun _ => keeps_bind (keeps_ev env e) fun _ => keeps_bind (fun _ => rfl) fun _ => keeps_pure _

theorem keeps_rAttrs (env : Env) (q : Pos) : ∀ (as : List Attr) (k : Nat) (acc : Pkg18SsrHydration02.AAcc),
    Keeps (Pkg18SsrHydration02.rAttrs env q k as acc)
  | [], _, _ => keeps_pure _
  | _ :: as, _, _ => by
    simp only [Pkg18SsrHydration02.rAttrs, bind_eq]
    exact keeps_bind (keeps_evAt _ _ _) fun _ => keeps_rAttrs env q as _ _

theorem keeps_rExprs (env : Env) (q : Pos) : ∀ (es : List Expr) (k : Nat),
    Keeps (Pkg18SsrHydration02.rExprs env q k es)
  | [], _ => keeps_pure _
  | _ :: es, _ => by
    simp only [Pkg18SsrHydration02.rExprs, bind_eq, pure_eq]
    exact keeps_bind (keeps_evAt _ _ _) fun _ => keeps_bind (keeps_rExprs env q es _) fun _ => keeps_pure _

theorem keeps_rArgs (env : Env) (q : Pos) : ∀ (as : List Pkg18SsrHydration02.Arg) (k : Nat),
    Keeps (Pkg18SsrHydration02.rArgs env q k as)
  | [], _ => keeps_pure _
  | .prop .. :: as, _ => by
    simp only [Pkg18SsrHydration02.rArgs, bind_eq, pure_eq]
    exact keeps_bind (keeps_evAt _ _ _) fun _ => keeps_bind (keeps_rArgs env q as _) fun _ => keeps_pure _
  | .spread _ :: as, _ => by
    simp only [Pkg18SsrHydration02.rArgs, bind_eq, pure_eq]
    exact keeps_bind (keeps_evAt _ _ _) fun _ => keeps_bind (keeps_rArgs env q as _) fun _ => keeps_pure _
  | .bind .. :: as, _ => keeps_rArgs env q as _

theorem keeps_allocs : ∀ (vs : List Val) (env : Env), Keeps (Pkg18SsrHydration02.allocs env vs)
  | [], _ => keeps_pure _
  | _ :: vs, env => by
    simp only [Pkg18SsrHydration02.allocs, bind_eq]
    exact keeps_bind (fun _ => rfl) fun a => keeps_allocs vs (env.add a)

theorem keeps_rParams (ps : List (String × Val)) (bs : List (String × Nat)) : ∀ (ds : List Param) (env : Env),
    Keeps (Pkg18SsrHydration02.rParams ps bs env ds)
  | [], _ => keeps_pure _
  | d :: ds, env => by
    unfold Pkg18SsrHydration02.rParams
    simp only [bind_eq, pure_eq]
    refine keeps_bind (Pkg18SsrHydration02.closed_propVal keeps_closed [] ps bs d.name) fun v => ?_
    split
    · exact keeps_bind (keeps_ev _ _) fun _ => keeps_bind (fun _ => rfl) fun a => keeps_rParams ps bs ds (env.add a)
    · exact keeps_bind (keeps_pure _) fun _ => keeps_bind (fun _ => rfl) fun a => keeps_rParams ps bs ds (env.add a)

theorem same_rScript (C C' : Cfg) : ∀ (ss : List Stmt) (env : Env), ss.all Quiet.stmt = true →
    Same (Pkg18SsrHydration02.rScript C env ss) (Pkg18SsrHydration02.rScript C' env ss)
  | [], _, _ => .refl (keeps_pure _)
  | st :: ss, env, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases st <;> unfold Pkg18SsrHydration02.rScript <;> simp only [bind_eq]
    · exact .bind (.refl (keeps_ev _ _)) fun _ => .bind (.refl fun _ => rfl) fun a => same_rScript C C' ss (env.add a) h.2
    · exact .bind (.refl (keeps_ev _ _)) fun _ => same_rScript C C' ss env h.2
    · refine .bind (.refl (keeps_ev _ _)) fun _ => .bind (.refl ?_) fun _ => same_rScript C C' ss env h.2
      exact keeps_ctxRef fun _ => keeps_bind (fun _ => rfl) fun _ _ => rfl
    · exact .bind (.refl fun _ => rfl) fun _ => same_rScript C C' ss env h.2
    · simp [Quiet.stmt] at h

theorem same_settle {p : Pkg18SsrHydration02.IPath} {f : Frag} {b b' : Nat → M Out} (h : ∀ t, Same (b t) (b' t)) :
    ∀ n, Same (Pkg18SsrHydration02.settle p f b n) (Pkg18SsrHydration02.settle p f b' n)
  | 0 => .refl fun _ => rfl
  | n + 1 => by
    simp only [Pkg18SsrHydration02.settle, bind_eq, pure_eq]
    refine .bind (.refl fun _ => rfl) fun t => .bind (h t) fun _ => .bind (.refl fun _ => rfl) fun b => ?_
    cases b
    · exact same_settle h n
    · exact .refl (keeps_pure _)

theorem same_rItems {f f' : Nat → String → M Out} (h : ∀ k x, Same (f k x) (f' k x)) : ∀ (xs : List String) (k : Nat),
    Same (Pkg18SsrHydration02.rItems f k xs) (Pkg18SsrHydration02.rItems f' k xs)
  | [], _ => .refl (keeps_pure _)
  | _ :: xs, k => by
    simp only [Pkg18SsrHydration02.rItems, bind_eq, pure_eq]
    exact .bind (h _ _) fun _ => .bind (same_rItems h xs _) fun _ => .refl (keeps_pure _)

theorem keeps_writeBack (p : Pkg18SsrHydration02.IPath) (bs : List (String × Nat)) : ∀ fs,
    Keeps (Pkg18SsrHydration02.writeBack p bs fs)
  | [] => keeps_pure _
  | (n, v) :: fs => by
    simp only [Pkg18SsrHydration02.writeBack, bind_eq]
    split
    · refine keeps_bind (fun s => ?_) fun _ => keeps_writeBack p bs fs
      unfold Pkg18SsrHydration02.writeBack1
      split <;> rfl
    · exact keeps_writeBack p bs fs

theorem same_guard {α : Type} {b b' : M α} {h h' : Option (Val → M α)} (hb : Same b b')
    (hn : h = none ↔ h' = none) (hh : ∀ g g', h = some g → h' = some g' → ∀ v, Same (g v) (g' v)) :
    Same (Pkg18SsrHydration02.guard b h) (Pkg18SsrHydration02.guard b' h') := by
  cases h with
  | none =>
    rw [hn.mp rfl, hb.eq]
    refine .refl fun s => ?_
    have := hb.keeps s
    rw [hb.eq] at this
    unfold Pkg18SsrHydration02.guard
    split <;> rename_i he <;> first | (rw [he] at this; exact this) | exact this
  | some g =>
    cases h' with
    | none => exact absurd (hn.mpr rfl) (by simp)
    | some g' =>
      have e : g = g' := funext fun v => (hh g g' rfl rfl v).eq
      subst e
      rw [hb.eq]
      refine .refl fun s => ?_
      have := hb.keeps s
      rw [hb.eq] at this
      unfold Pkg18SsrHydration02.guard
      split
      · rename_i v s' he
        rw [he] at this
        exact ((hh g g rfl rfl v).keeps _).trans this
      · exact this

variable {C C' : Cfg}

mutual
/-- **A template without calls of `hydratable`** does the same in two configurations with the same `transformError`
    function and the same bound, whatever their modes. -/
theorem same_rNode (ht : C.tf = C'.tf) (hf : C.fuel = C'.fuel) : ∀ (n : Node) (env : Env) (q : Pos), Quiet.node n = true →
    Same (Pkg18SsrHydration02.rNode C env q n) (Pkg18SsrHydration02.rNode C' env q n)
  | .text _, env, q, _ => by
    unfold Pkg18SsrHydration02.rNode; simp only [bind_eq, pure_eq]
    exact .refl (keeps_bind (keeps_evAt _ _ _) fun _ => keeps_pure _)
  | .lit _, env, q, _ => by
    unfold Pkg18SsrHydration02.rNode; simp only [pure_eq]
    exact .refl (keeps_pure _)
  | .html _, env, q, _ => by
    unfold Pkg18SsrHydration02.rNode; simp only [bind_eq, pure_eq]
    exact .refl (keeps_bind (keeps_evAt _ _ _) fun _ => keeps_pure _)
  | .title _, env, q, _ => by
    unfold Pkg18SsrHydration02.rNode; simp only [bind_eq, pure_eq]
    exact .refl (keeps_bind (keeps_evAt _ _ _) fun _ => keeps_pure _)
  | .el _ as f, env, q, h => by
    unfold Pkg18SsrHydration02.rNode; simp only [bind_eq, pure_eq]; simp only [Quiet.node] at h
    exact .bind (.refl (keeps_rAttrs _ _ as _ _)) fun _ =>
      .bind (same_rFrag ht hf f env _ _ h) fun _ => .refl (keeps_pure _)
  | .dyn _ as f, env, q, h => by
    unfold Pkg18SsrHydration02.rNode; simp only [bind_eq, pure_eq]; simp only [Quiet.node] at h
    refine .bind (.refl (keeps_evAt _ _ _)) fun v => ?_
    split
    · exact .bind (.refl (keeps_rAttrs _ _ as _ _)) fun _ =>
        .bind (same_rFrag ht hf f env _ _ h) fun _ => .refl (keeps_pure _)
    · exact .refl (keeps_pure _)
  | .ifc b, env, q, h => by
    unfold Pkg18SsrHydration02.rNode; simp only [Quiet.node] at h
    exact same_rBrs ht hf b env q 0 h
  | .each _ f g, env, q, h => by
    unfold Pkg18SsrHydration02.rNode; simp only [bind_eq]; simp only [Quiet.node, Bool.and_eq_true] at h
    refine .bind (.refl (keeps_evAt _ _ _)) fun v => ?_
    split
    · exact same_rFrag ht hf g env _ _ h.2
    · exact same_rItems (fun k x => .bind (.refl fun _ => rfl) fun t => .bind (.refl fun _ => rfl) fun a =>
        same_rFrag ht hf f { (env.add a) with tid := t } _ _ h.1) _ _
  | .key _ f, env, q, h => by
    unfold Pkg18SsrHydration02.rNode; simp only [Quiet.node] at h
    exact same_rFrag ht hf f env _ _ h
  | .aw _ f g, env, q, h => by
    unfold Pkg18SsrHydration02.rNode; simp only [bind_eq]; simp only [Quiet.node, Bool.and_eq_true] at h
    refine .bind (.refl (keeps_evAt _ _ _)) fun v => ?_
    split
    · exact same_rFrag ht hf f env _ _ h.1
    · exact .bind (.refl fun _ => rfl) fun a => same_rFrag ht hf g (env.add a) _ _ h.2
  | .render as f, env, q, h => by
    unfold Pkg18SsrHydration02.rNode; simp only [bind_eq]; simp only [Quiet.node] at h
    exact .bind (.refl (keeps_rExprs _ _ as _)) fun vs => .bind (.refl fun _ => rfl) fun t =>
      .bind (.refl (keeps_allocs vs env)) fun env' => same_rFrag ht hf f { env' with tid := t } _ _ h
  | .comp as c, env, q, h => by
    unfold Pkg18SsrHydration02.rNode; simp only [bind_eq, pure_eq]; simp only [Quiet.node] at h
    exact .bind (.refl (keeps_rArgs _ _ as _)) fun ps => .bind (same_rComp ht hf c _ _ _ _ _ h) fun x =>
      .bind (.refl (keeps_writeBack _ _ _)) fun _ => .refl (keeps_pure _)
  | .boundary f, env, q, h => by
    unfold Pkg18SsrHydration02.rNode; simp only [Quiet.node] at h
    exact same_guard (same_rFrag ht hf f env _ _ h) .rfl nofun
  | .boundaryF f g, env, q, h => by
    unfold Pkg18SsrHydration02.rNode; simp only [Quiet.node, Bool.and_eq_true] at h
    rw [ht]
    refine same_guard (same_rFrag ht hf f env _ _ h.1) (by cases C'.tf <;> simp) fun k k' e e' v => ?_
    cases htf : C'.tf with
    | none => simp [htf] at e
    | some tf =>
      simp only [htf, Option.map_some, Option.some.injEq] at e e'
      subst e; subst e'
      simp only [bind_eq]
      split
      · exact .refl fun _ => rfl
      · exact .bind (.refl fun _ => rfl) fun t => .bind (.refl fun _ => rfl) fun a =>
          same_rFrag ht hf g { (env.add a) with tid := t } _ _ h.2
  | .head f, env, q, h => by
    unfold Pkg18SsrHydration02.rNode; simp only [bind_eq, pure_eq]; simp only [Quiet.node] at h
    refine .bind (.refl fun _ => rfl) fun _ => .bind (same_rFrag ht hf f { env with inHead := true } _ _ h) fun o =>
      .bind (.refl ?_) fun _ => .refl (keeps_pure _)
    unfold Pkg18SsrHydration02.endHead
    split
    · exact keeps_pure _
    · exact fun _ => rfl

theorem same_rFrag (ht : C.tf = C'.tf) (hf : C.fuel = C'.fuel) : ∀ (f : Frag) (env : Env) (q : Pos) (i : Nat), Quiet.frag f = true →
    Same (Pkg18SsrHydration02.rFrag C env q i f) (Pkg18SsrHydration02.rFrag C' env q i f)
  | .nil, _, _, _, _ => by
    unfold Pkg18SsrHydration02.rFrag; simp only [pure_eq]
    exact .refl (keeps_pure _)
  | .cons n f, env, q, i, h => by
    unfold Pkg18SsrHydration02.rFrag; simp only [bind_eq, pure_eq]; simp only [Quiet.frag, Bool.and_eq_true] at h
    exact .bind (same_rNode ht hf n env _ h.1) fun _ =>
      .bind (same_rFrag ht hf f env q (i + 1) h.2) fun _ => .refl (keeps_pure _)
  | .const _ f, env, q, i, h => by
    unfold Pkg18SsrHydration02.rFrag; simp only [bind_eq]; simp only [Quiet.frag] at h
    exact .bind (.refl (keeps_evAt _ _ _)) fun _ => .bind (.refl fun _ => rfl) fun a =>
      same_rFrag ht hf f (env.add a) q (i + 1) h

theorem same_rBrs (ht : C.tf = C'.tf) (hf : C.fuel = C'.fuel) : ∀ (b : Brs) (env : Env) (q : Pos) (j : Nat), Quiet.brs b = true →
    Same (Pkg18SsrHydration02.rBrs C env q j b) (Pkg18SsrHydration02.rBrs C' env q j b)
  | .els f, env, q, j, h => by
    unfold Pkg18SsrHydration02.rBrs; simp only [Quiet.brs] at h
    exact same_rFrag ht hf f env _ _ h
  | .br _ f b, env, q, j, h => by
    unfold Pkg18SsrHydration02.rBrs; simp only [bind_eq]; simp only [Quiet.brs, Bool.and_eq_true] at h
    refine .bind (.refl (keeps_evAt _ _ _)) fun v => ?_
    split
    · exact same_rFrag ht hf f env _ _ h.1
    · exact same_rBrs ht hf b env q (j + 1) h.2

theorem same_rComp (ht : C.tf = C'.tf) (hf : C.fuel = C'.fuel) : ∀ (c : Comp) (path : Pkg18SsrHydration02.IPath)
    (src : Option (Nat × Pos)) (inHead : Bool) (props : List (String × Val)) (binds : List (String × Nat)), Quiet.comp c = true →
    Same (Pkg18SsrHydration02.rComp C path src inHead props binds c) (Pkg18SsrHydration02.rComp C' path src inHead props binds c)
  | .mk params script body css, path, src, inHead, props, binds, h => by
    simp only [Quiet.comp, Bool.and_eq_true] at h
    have hb : ∀ id, Same (Pkg18SsrHydration02.instBody C path inHead props binds params script body id)
        (Pkg18SsrHydration02.instBody C' path inHead props binds params script body id) := fun id => by
      unfold Pkg18SsrHydration02.instBody
      simp only [bind_eq, pure_eq]
      rw [hf]
      exact .bind (.refl (keeps_rParams _ _ _ _)) fun env => .bind (same_rScript C C' script env h.1) fun env =>
        .bind (same_settle (fun t => same_rFrag ht hf body { env with tid := t } [] 0 h.2) _) fun _ =>
          .bind (.refl fun _ => rfl) fun _ => .refl (keeps_pure _)
    rw [Pkg18SsrHydration02.rComp_eq, Pkg18SsrHydration02.rComp_eq, show Pkg18SsrHydration02.instBody C path inHead
      props binds params script body = _ from funext fun id => (hb id).eq]
    refine .refl fun s => ?_
    have := (hb s.nInst).keeps ((s.enter css).emit (.inst (s.nInst :: path) css src))
    rw [(hb s.nInst).eq] at this
    exact this
end

/-! ## A render without asynchronous work -/

variable (H : Host) (o : ROpts)

theorem scriptAt_quiet (σ σ' : Store) : ∀ ss : List AStmt, ss.all (fun | .sync s => Quiet.stmt s | .await _ => false) = true →
    scriptAt σ ss = scriptAt σ' ss ∧ (scriptAt σ ss).all Quiet.stmt = true ∧ firstOpen σ ss = none
  | [], _ => ⟨rfl, rfl, rfl⟩
  | .sync s :: ss, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := scriptAt_quiet σ σ' ss h.2
    exact ⟨by simp only [scriptAt, h1], by simp only [scriptAt, List.all_cons, h.1, h2]; rfl, by simp [firstOpen, h3]⟩
  | .await _ :: _, h => by simp at h

/-- **Without asynchronous work, both modes render the same** (legacy.api.render, api.render.sync-mode-await): an
    asynchronous render waits for no promise, and it has the outcome of a synchronous one in the same world: the
    same `head` and `body`, or the same exception. -/
theorem quiet_modes (a : App) (ha : a.quiet = true) (σ σ' : Store) (w w' : World) :
    waitsFor H o a σ w' = none ∧ (perform H o .async a σ w).1 = (perform H o .sync a σ' w).1 := by
  simp only [App.quiet, Bool.and_eq_true] at ha
  obtain ⟨h1, h2, h3⟩ := scriptAt_quiet σ σ' a.script ha.1
  refine ⟨by simp only [waitsFor, h3], ?_⟩
  have hc : a.at σ = a.at σ' := by simp only [App.at, h1]
  have hs := same_rComp (C := H.cfg o .async) (C' := H.cfg o .sync) rfl rfl (a.at σ') [] none false o.base.props []
    (by rw [← hc]; simp only [App.at, Quiet.comp, h2, ha.2]; rfl)
  have hcon : Pkg18SsrHydration02.content (H.cfg o .async) o.base (a.at σ') (o.world w) =
      Pkg18SsrHydration02.content (H.cfg o .sync) o.base (a.at σ') (o.world w) := by
    unfold Pkg18SsrHydration02.content; rw [hs.eq]
  have hh : (Pkg18SsrHydration02.content (H.cfg o .sync) o.base (a.at σ') (o.world w)).2.hydr = [] := by
    have := hs.keeps (Pkg18SsrHydration02.St.init o.base (o.world w))
    rw [hs.eq] at this
    rw [Pkg18SsrHydration02.content_snd]
    exact this
  unfold perform renderCsp completionCsp
  rw [hc, hcon]
  rcases he : Pkg18SsrHydration02.content (H.cfg o .sync) o.base (a.at σ') (o.world w) with ⟨_ | out, s⟩ <;>
    rw [he] at hh
  · have hs : s.hydr = [] := hh
    have hc : cspScript H .async o.csp s = cspScript H .sync o.csp s := by simp [cspScript, hs, Hydratable.serializeHydratables]
    simp only [hc]

end SvelteSSR.Pkg91AnnexBLegacy15
