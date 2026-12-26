/-
  Annex D.9 (SvelteAsync), work package 08-async-08: two comparisons of whole executions.

  * `created_as_declared` (async.derived.in-step): a script that awaits a function which creates an async derived before its
    first `await` behaves as the script that declares the async derived in its place, for every order of events.
  * `server_as_client` (async.ssr.script): the server executes scripts as the client does.
-/
import SvelteAsync.Pkg08Async08Derived

namespace SvelteAsync.Pkg08Async08

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## A function in the place of a declaration -/

/-- The code of `f` followed by `k`, applied to the value that `f` returns: the statements of `f` written in the caller. -/
def Code.bind : Code V → (Ref V → Code V) → Code V
  | .ret r, k => k r
  | .say v c, k => .say v (c.bind k)
  | .fail v, _ => .fail v
  | .read r c, k => .read r (fun v => (c v).bind k)
  | .expose x r c, k => .expose x r (c.bind k)
  | .getCtx key c, k => .getCtx key (fun r => (c r).bind k)
  | .setCtx key v c, k => .setCtx key v (c.bind k)
  | .await p c, k => .await p (fun v => (c v).bind k)
  | .der p dep c, k => .der p dep (fun r => (c r).bind k)
  | .call f c, k => .call f (c.bind k)
  | .awaitCall f c, k => .awaitCall f (fun r => (c r).bind k)

/-- Code that only logs, reads and returns. -/
inductive Tail : Code V → Prop where
  | ret {r} : Tail (.ret r)
  | say {v k} : Tail k → Tail (.say v k)
  | read {r k} : (∀ v, Tail (k v)) → Tail (.read r k)

/-- An async function that creates an async derived before its first `await` (async.derived.in-step): it may log, read and
  call `getContext` before the declaration, and log and read before it returns. -/
inductive Creates : Code V → Prop where
  | der {p dep k} : (∀ r, Tail (k r)) → Creates (.der p dep k)
  | say {v k} : Creates k → Creates (.say v k)
  | read {r k} : (∀ v, Creates (k v)) → Creates (.read r k)
  | getCtx {key k} : (∀ r, Creates (k r)) → Creates (.getCtx key k)

/-- Two scripts that differ in that, at any places, the first has `await f()` where the second has the statements of `f`. -/
inductive Inl : Code V → Code V → Prop where
  | refl {c} : Inl c c
  | inline {f k k'} : Creates f → (∀ r, Inl (k r) (k' r)) → Inl (.awaitCall f k) (f.bind k')
  | say {v k k'} : Inl k k' → Inl (.say v k) (.say v k')
  | read {r k k'} : (∀ v, Inl (k v) (k' v)) → Inl (.read r k) (.read r k')
  | expose {x r k k'} : Inl k k' → Inl (.expose x r k) (.expose x r k')
  | getCtx {key k k'} : (∀ r, Inl (k r) (k' r)) → Inl (.getCtx key k) (.getCtx key k')
  | setCtx {key v k k'} : Inl k k' → Inl (.setCtx key v k) (.setCtx key v k')
  | await {p k k'} : (∀ v, Inl (k v) (k' v)) → Inl (.await p k) (.await p k')
  | der {p dep k k'} : (∀ r, Inl (k r) (k' r)) → Inl (.der p dep k) (.der p dep k')
  | call {f k k'} : Inl k k' → Inl (.call f k) (.call f k')
  | awaitCall {f k k'} : (∀ r, Inl (k r) (k' r)) → Inl (.awaitCall f k) (.awaitCall f k')

/-- The part of an entry that does not depend on whether a statement stands in a function: not its kind and position, and not
  the entries for the call and the return of an awaited function. -/
def coreOf : Ent V → Option (Ent V)
  | .act t a =>
    match a with
    | .callA => none
    | .got _ => none
    | .done _ => none
    | a => some (.act ⟨t.own, .func, .lost⟩ a)
  | e => some e

/-- What was logged, called, assigned, read, created, thrown and reported, in order. -/
def core (l : List (Ent V)) : List (Ent V) := l.filterMap coreOf

/-- The frames of the two scripts. -/
inductive FR (ders : List (Der V)) (own : Nat) (wt : Wait V) : List (Frame V) → List (Frame V) → Prop where
  | same {fs : List (Frame V)} {k k' : Frame V} : (∀ r, Inl (k r) (k' r)) → FR ders own wt (fs ++ [k]) (fs ++ [k'])
  | inline {k0 k k' : Frame V} {d : Nat} {s : Der V} : (∀ r, Tail (k0 r)) → (∀ r, Inl (k r) (k' r)) → wt = .der d → ders[d]? = some s → s.own = own →
      FR ders own wt [k0, k] [fun r => (k0 r).bind k']

inductive TR (ders : List (Der V)) : Thread V → Thread V → Prop where
  | other {t : Thread V} : t.kind ≠ .script → TR ders t t
  | script {own : Nat} {wt : Wait V} {sv : Amb} {fs fs' : List (Frame V)} : FR ders own wt fs fs' → TR ders ⟨own, .script, wt, fs, sv⟩ ⟨own, .script, wt, fs', sv⟩

/-- Two lists of the same length, related element by element. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : All2 R [] []
  | cons {a b l l'} : R a b → All2 R l l' → All2 R (a :: l) (b :: l')

/-- The two states, but for the global variables. -/
structure Sim0 (w w' : W V) : Prop where
  src : w'.src = w.src
  tbl : w'.tbl = w.tbl
  comps : w'.comps = w.comps
  ders : w'.ders = w.ders
  shown : w'.shown = w.shown
  core : core w'.log = core w.log
  threads : All2 (TR w.ders) w.threads w'.threads

structure Sim (w w' : W V) : Prop extends Sim0 w w' where
  amb : w'.amb = w.amb

/-- The async deriveds of the first list are in the second one, with the same owner. -/
def DerLe (l l' : List (Der V)) : Prop := ∀ (d : Nat) (s : Der V), l[d]? = some s → ∃ s', l'[d]? = some s' ∧ s'.own = s.own

theorem TR.mono {l l' : List (Der V)} (h : DerLe l l') {t t' : Thread V} (r : TR l t t') : TR l' t t' := by
  cases r with
  | other hk => exact .other hk
  | script f =>
    cases f with
    | same hk => exact .script (.same hk)
    | inline h1 h2 h3 h4 h5 => obtain ⟨s', q1, q2⟩ := h _ _ h4; exact .script (.inline h1 h2 h3 q1 (q2.trans h5))

theorem forall2_mono {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) {l : List α} {l' : List β} (f : All2 R l l') : All2 S l l' := by
  induction f with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h _ _ h1) ih

theorem forall2_append {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {m1 m2 : List β} (f : All2 R l1 m1) (g : All2 R l2 m2) :
    All2 R (l1 ++ l2) (m1 ++ m2) := by
  induction f with
  | nil => exact g
  | cons h1 _ ih => exact .cons h1 ih

theorem derLe_refl (l : List (Der V)) : DerLe l l := fun _ s h => ⟨s, h, rfl⟩

theorem derLe_append (l m : List (Der V)) : DerLe l (l ++ m) := by
  intro d s h
  exact ⟨s, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h, rfl⟩

theorem derLe_map (l : List (Der V)) (f : Der V → Der V) (hf : ∀ s, (f s).own = s.own) : DerLe l (l.map f) := by
  intro d s h
  exact ⟨f s, by simp [h], hf s⟩

theorem core_append (l m : List (Ent V)) : core (l ++ m) = core l ++ core m := List.filterMap_append

theorem Sim0.act {w w' : W V} (h : Sim0 w w') {t t' : Tag} {a a' : Act V} (e : coreOf (.act t' a') = coreOf (.act t a)) : Sim0 (w.act t a) (w'.act t' a') :=
  { h with core := by simp only [W.act, W.emit, core_append, h.core]; simp only [Pkg08Async08.core, List.filterMap_cons, e] }

theorem core_act {l l' : List (Ent V)} (h : core l' = core l) (own : Nat) (kd kd' : Kind) (pos pos' : Pos) (a : Act V) :
    core (l' ++ [.act ⟨own, kd', pos'⟩ a]) = core (l ++ [.act ⟨own, kd, pos⟩ a]) := by
  rw [core_append, core_append, h]; congr 1

theorem Sim.act {w w' : W V} (h : Sim w w') {t t' : Tag} {a a' : Act V} (e : coreOf (.act t' a') = coreOf (.act t a)) : Sim (w.act t a) (w'.act t' a') :=
  { h.toSim0.act e with amb := h.amb }

theorem Sim0.upd {w w' : W V} (h : Sim0 w w') (c : Nat) (f : Comp V → Comp V) : Sim0 (w.upd c f) (w'.upd c f) :=
  { h with comps := by simp only [W.upd, h.comps] }

theorem Sim.upd {w w' : W V} (h : Sim w w') (c : Nat) (f : Comp V → Comp V) : Sim (w.upd c f) (w'.upd c f) :=
  { h.toSim0.upd c f with amb := h.amb }

theorem Sim0.value {w w' : W V} (h : Sim0 w w') (r : Ref V) : w'.value r = w.value r := by
  cases r <;> simp [W.value, h.ders]

theorem Sim0.ctx {w w' : W V} (h : Sim0 w w') (c key : Nat) : w'.ctx c key = w.ctx c key := by
  simp [W.ctx, h.comps]

theorem Sim.enter {w w' : W V} (h : Sim w w') (kd : Kind) : Sim (w.enter kd) (w'.enter kd) := by
  unfold W.enter; split
  · exact { src := h.src, tbl := h.tbl, comps := h.comps, ders := h.ders, shown := h.shown, core := h.core, threads := h.threads, amb := by simp [h.amb] }
  · exact h

theorem Sim0.newDer {w w' : W V} (h : Sim0 w w') (own p : Nat) (dep : Option Nat) :
    Sim0 { w with ders := w.ders ++ [mkDer w own p dep] } { w' with ders := w'.ders ++ [mkDer w' own p dep] } := by
  refine { h with ders := ?_, threads := forall2_mono (fun _ _ => TR.mono (derLe_append _ _)) h.threads }
  simp only [h.ders]; congr 2; simp only [mkDer, h.src, h.tbl]

theorem Sim0.thread {w w' : W V} (h : Sim0 w w') {t : Thread V} (ht : t.kind ≠ .script) :
    Sim0 { w with threads := w.threads ++ [t] } { w' with threads := w'.threads ++ [t] } :=
  { h with threads := forall2_append h.threads (.cons (.other ht) .nil) }

theorem Sim.thread {w w' : W V} (h : Sim w w') {t : Thread V} (ht : t.kind ≠ .script) :
    Sim { w with threads := w.threads ++ [t] } { w' with threads := w'.threads ++ [t] } :=
  { h.toSim0.thread ht with amb := h.amb }

/-- The same code does the same in the two states. -/
theorem exec_sim_same (srv : Bool) (own : Nat) (code : Code V) : ∀ (kd : Kind) (pos pos' : Pos) (w w' : W V), Sim w w' →
    Sim (exec srv own kd pos code w).1 (exec srv own kd pos' code w').1 ∧ (exec srv own kd pos' code w').2 = (exec srv own kd pos code w).2 := by
  induction code with
  | ret r => intro kd pos pos' w w' h; exact ⟨h.act rfl, rfl⟩
  | say v k ih => intro kd pos pos' w w' h; exact ih _ _ _ _ _ (h.act rfl)
  | fail v => intro kd pos pos' w w' h; exact ⟨h.act rfl, rfl⟩
  | read r k ih => intro kd pos pos' w w' h; simp only [exec, h.value]; exact ih _ _ _ _ _ _ (h.act rfl)
  | expose x r k ih => intro kd pos pos' w w' h; exact ih _ _ _ _ _ (Sim.upd (by exact h.act rfl) _ _)
  | getCtx key k ih =>
    intro kd pos pos' w w' h; simp only [exec, h.amb]; split
    · exact ⟨h.act rfl, rfl⟩
    · rw [h.ctx]; exact ih _ _ _ _ _ _ (h.act rfl)
  | setCtx key v k ih =>
    intro kd pos pos' w w' h; simp only [exec, h.amb, h.comps]; split
    · exact ⟨h.act rfl, rfl⟩
    · split
      · exact ⟨h.act rfl, rfl⟩
      · exact ih _ _ _ _ _ (Sim.upd (by exact h.act rfl) _ _)
  | await p k ih => intro kd pos pos' w w' h; exact ⟨(h.enter kd).act rfl, rfl⟩
  | der p dep k ih =>
    intro kd pos pos' w w' h
    have h := h.enter kd
    simp only [exec, h.amb]; split
    · have q := h.toSim0.newDer ((w.enter kd).amb.comp.getD own) p dep
      have e : (mkDer (w'.enter kd) ((w.enter kd).amb.comp.getD own) p dep).req = (mkDer (w.enter kd) ((w.enter kd).amb.comp.getD own) p dep).req := by simp [mkDer, h.src]
      rw [h.ders] at q ⊢; rw [e]
      exact ⟨{ q with amb := rfl, core := core_act q.core _ _ _ _ _ _ }, rfl⟩
    · exact ⟨h.act rfl, rfl⟩
  | call f k ihf ihk =>
    intro kd pos pos' w w' h; simp only [exec]
    obtain ⟨q1, q2⟩ := ihf .func pos pos' (w.act ⟨own, kd, pos⟩ .call) (w'.act ⟨own, kd, pos'⟩ .call) (h.act rfl)
    rw [q2]
    split
    · exact ihk _ _ _ _ _ (q1.thread (by simp))
    · exact ihk _ _ _ _ _ (q1.thread (by simp))
    · exact ihk _ _ _ _ _ q1
  | awaitCall f k ihf ihk =>
    intro kd pos pos' w w' h; simp only [exec]
    obtain ⟨q1, q2⟩ := ihf .func (pos.enter kd) (pos'.enter kd) ((w.enter kd).act ⟨own, kd, pos.enter kd⟩ .callA) ((w'.enter kd).act ⟨own, kd, pos'.enter kd⟩ .callA) ((h.enter kd).act rfl)
    rw [q2]; exact ⟨q1, rfl⟩

/-- How the executions of the two scripts end. -/
inductive OR (ders : List (Der V)) (own : Nat) : Out V → Out V → Prop where
  | fin {r} : OR ders own (.fin r) (.fin r)
  | err {e} : OR ders own (.err e) (.err e)
  | stop : OR ders own .stop .stop
  | susp {wt fs fs'} : FR ders own wt fs fs' → OR ders own (.susp wt fs) (.susp wt fs')

/-- A function that creates an async derived, called by a step, and its statements in the script. -/
theorem creates_sim (srv : Bool) (own : Nat) {f : Code V} (hf : Creates f) {k k' : Ref V → Code V} (hk : ∀ r, Inl (k r) (k' r)) :
    ∀ (pos pos' : Pos) (w w' : W V), Sim0 w w' → w.amb = ⟨some own, true⟩ → w'.amb.comp = some own →
      Sim (exec srv own .func pos f w).1 (exec srv own .script pos' (f.bind k') w').1 ∧
        ∃ wt fs fs', (exec srv own .func pos f w).2 = .susp wt fs ∧ (exec srv own .script pos' (f.bind k') w').2 = .susp wt fs' ∧
          FR (exec srv own .func pos f w).1.ders own wt (fs ++ [k]) fs' := by
  induction hf with
  | @der p dep k0 ht =>
    intro pos pos' w w' h ha ha'
    have he : (w'.enter .script).amb = ⟨some own, true⟩ := by simp only [W.enter, ite_true, ha']
    have h' : Sim0 w (w'.enter .script) := ⟨h.src, h.tbl, h.comps, h.ders, h.shown, h.core, h.threads⟩
    have hw : w.enter .func = w := by simp [W.enter]
    simp only [exec, Code.bind, hw, ha, he, Bool.or_true, ite_true, Option.getD_some]
    have q := h'.newDer own p dep
    have e : (mkDer (w'.enter .script) own p dep).req = (mkDer w own p dep).req := by simp [mkDer, h'.src]
    rw [h'.ders] at q ⊢; rw [e]
    refine ⟨{ q with amb := rfl, core := core_act q.core _ _ _ _ _ _ }, _, _, _, rfl, rfl, ?_⟩
    exact .inline (s := mkDer w own p dep) ht hk rfl (by simp [W.act, W.emit]) rfl
  | say _ ih => intro pos pos' w w' h ha ha'; exact ih _ _ (w.act _ _) (w'.act _ _) (h.act rfl) ha ha'
  | read _ ih =>
    intro pos pos' w w' h ha ha'; simp only [exec, Code.bind, h.value]
    exact ih _ _ _ (w.act _ _) (w'.act _ _) (h.act rfl) ha ha'
  | getCtx _ ih =>
    intro pos pos' w w' h ha ha'; simp only [exec, Code.bind, ha, ha', h.ctx]
    exact ih _ _ _ (w.act _ _) (w'.act _ _) (h.act rfl) ha ha'

/-- The executions of the two scripts. -/
theorem exec_sim (srv : Bool) (own : Nat) {c c' : Code V} (hc : Inl c c') : ∀ (pos pos' : Pos) (w w' : W V), Sim w w' → w.amb.comp = some own →
    Sim (exec srv own .script pos c w).1 (exec srv own .script pos' c' w').1 ∧
      OR (exec srv own .script pos c w).1.ders own (exec srv own .script pos c w).2 (exec srv own .script pos' c' w').2 := by
  induction hc with
  | @refl c =>
    intro pos pos' w w' h ha
    obtain ⟨q1, q2⟩ := exec_sim_same srv own c .script pos pos' w w' h
    refine ⟨q1, ?_⟩
    rw [q2]
    have hne := fun wt fs => exec_susp_ne srv own c .script pos w (wt := wt) (fs := fs)
    cases ho : (exec srv own .script pos c w).2 with
    | fin r => exact .fin
    | err e => exact .err
    | stop => exact .stop
    | susp wt fs =>
      rcases List.eq_nil_or_concat fs with rfl | ⟨l, x, rfl⟩
      · exact absurd rfl (hne _ _ ho)
      · rw [List.concat_eq_append]; exact .susp (.same (fun _ => .refl))
  | @inline f k k' hf hk ih =>
    intro pos pos' w w' h ha
    have ha1 : (w.enter .script).amb = ⟨some own, true⟩ := by simp only [W.enter, ite_true, ha]
    have h0 : Sim0 ((w.enter .script).act ⟨own, .script, pos.enter .script⟩ .callA) w' := by
      refine ⟨h.src, h.tbl, h.comps, h.ders, h.shown, ?_, h.threads⟩
      simp only [W.act, W.emit, enter_log, core_append, h.core]; simp [core, coreOf]
    obtain ⟨q1, wt, fs, fs', q2, q3, q4⟩ := creates_sim srv own hf hk (pos.enter .script) pos' _ w' h0 ha1 (by rw [h.amb]; exact ha)
    simp only [exec]
    rw [q2, q3]
    exact ⟨q1, .susp q4⟩
  | say _ ih => intro pos pos' w w' h ha; exact ih _ _ _ _ (h.act rfl) ha
  | read _ ih => intro pos pos' w w' h ha; simp only [exec, h.value]; exact ih _ _ _ _ _ (h.act rfl) ha
  | expose _ ih => intro pos pos' w w' h ha; exact ih _ _ _ _ (Sim.upd (by exact h.act rfl) _ _) ha
  | getCtx _ ih => intro pos pos' w w' h ha; simp only [exec, h.amb, ha, h.ctx]; exact ih _ _ _ _ _ (h.act rfl) ha
  | setCtx _ ih =>
    intro pos pos' w w' h ha; simp only [exec, h.amb, h.comps, ha]; split
    · exact ⟨h.act rfl, .err⟩
    · exact ih _ _ _ _ (Sim.upd (by exact h.act rfl) _ _) ha
  | await hk ih => intro pos pos' w w' h ha; exact ⟨(h.enter _).act rfl, .susp (.same (fs := []) (fun r => hk _))⟩
  | @der p dep k k' hk ih =>
    intro pos pos' w w' h ha
    have h := h.enter .script
    simp only [exec, h.amb]; split
    · have q := h.toSim0.newDer ((w.enter .script).amb.comp.getD own) p dep
      have e : (mkDer (w'.enter .script) ((w.enter .script).amb.comp.getD own) p dep).req = (mkDer (w.enter .script) ((w.enter .script).amb.comp.getD own) p dep).req := by simp [mkDer, h.src]
      rw [h.ders] at q ⊢; rw [e]
      exact ⟨{ q with amb := rfl, core := core_act q.core _ _ _ _ _ _ }, .susp (.same (fs := []) hk)⟩
    · exact ⟨h.act rfl, .err⟩
  | @call f k k' _ ih =>
    intro pos pos' w w' h ha; simp only [exec]
    obtain ⟨q1, q2⟩ := exec_sim_same srv own f .func pos pos' (w.act ⟨own, .script, pos⟩ .call) (w'.act ⟨own, .script, pos'⟩ .call) (h.act rfl)
    have a : (exec srv own .func pos f (w.act ⟨own, .script, pos⟩ .call)).1.amb.comp = some own := by rw [exec_amb _ _ _ _ _ _ (by simp)]; exact ha
    rw [q2]
    split
    · exact ih _ _ _ _ (q1.thread (by simp)) a
    · exact ih _ _ _ _ (q1.thread (by simp)) a
    · exact ih _ _ _ _ q1 a
  | @awaitCall f k k' hk ih =>
    intro pos pos' w w' h ha; simp only [exec]
    obtain ⟨q1, q2⟩ := exec_sim_same srv own f .func (pos.enter .script) (pos'.enter .script) ((w.enter .script).act ⟨own, .script, pos.enter .script⟩ .callA) ((w'.enter .script).act ⟨own, .script, pos'.enter .script⟩ .callA) ((h.enter _).act rfl)
    rw [q2]; refine ⟨q1, ?_⟩
    split
    · exact .susp (.same (fs := []) hk)
    · exact .susp (.same hk)
    · exact .susp (.same (fs := []) hk)
    · exact .stop

theorem finish_sim {own : Nat} {sv : Option Amb} {w w' : W V} {o o' : Out V} (h : Sim w w') (ho : OR w.ders own o o') :
    Sim (finish own .script sv (w, o)) (finish own .script sv (w', o')) := by
  cases ho with
  | fin => simp only [finish, ite_true]; exact h.upd _ _
  | stop => exact h
  | err =>
    exact { src := h.src, tbl := h.tbl, comps := by simp [finish, W.emit, h.comps], ders := h.ders, shown := h.shown, amb := h.amb, threads := h.threads,
            core := by simp only [finish, ite_true, W.emit, core_append, h.core] }
  | susp f =>
    simp only [finish, h.amb]
    exact { src := h.src, tbl := h.tbl, comps := h.comps, ders := h.ders, shown := h.shown, amb := rfl, core := h.core,
            threads := forall2_append h.threads (.cons (.script f) .nil) }

theorem finish_sim_other {own : Nat} {kd : Kind} (hk : kd ≠ .script) {sv : Option Amb} {w w' : W V} {o : Out V} (h : Sim w w') :
    Sim (finish own kd sv (w, o)) (finish own kd sv (w', o)) := by
  cases o with
  | fin r => simp only [finish, hk, ite_false]; exact h
  | stop => exact h
  | err e =>
    simp only [finish, hk, ite_false]
    exact { src := h.src, tbl := h.tbl, comps := h.comps, ders := h.ders, shown := h.shown, amb := h.amb, threads := h.threads,
            core := by simp only [W.emit, core_append, h.core] }
  | susp wt fs => simp only [finish, h.amb]; exact { h.toSim0.thread (t := ⟨own, kd, wt, fs, sv.getD w.amb⟩) hk with amb := rfl }

/-- The function returns after its await, and its statements in the script. -/
theorem tail_sim (srv : Bool) (own : Nat) {c : Code V} (hc : Tail c) (k' : Ref V → Code V) : ∀ (pos' : Pos) (w w' : W V), Sim0 w w' →
    ∃ w1 w1' r, exec srv own .func .lost c w = (w1, .fin r) ∧ exec srv own .script pos' (c.bind k') w' = exec srv own .script pos' (k' r) w1' ∧
      Sim0 w1 w1' ∧ w1'.amb = w'.amb ∧ w1.comps = w.comps := by
  induction hc with
  | @ret r => intro pos' w w' h; exact ⟨_, w', r, rfl, rfl, ⟨h.src, h.tbl, h.comps, h.ders, h.shown, by rw [h.core]; simp [W.act, W.emit, core, coreOf], h.threads⟩, rfl, rfl⟩
  | @say v c _ ih =>
    intro pos' w w' h
    obtain ⟨w1, w1', r, h1, h2, h3, h4, h5⟩ := ih pos' (w.act ⟨own, .func, .lost⟩ (.say v)) (w'.act ⟨own, .script, pos'⟩ (.say v)) (h.act rfl)
    exact ⟨w1, w1', r, h1, h2, h3, h4, h5⟩
  | @read r0 c _ ih =>
    intro pos' w w' h
    obtain ⟨w1, w1', r, h1, h2, h3, h4, h5⟩ := ih (w.value r0) pos' (w.act ⟨own, .func, .lost⟩ (.read r0 (w.value r0))) (w'.act ⟨own, .script, pos'⟩ (.read r0 (w.value r0))) (h.act rfl)
    exact ⟨w1, w1', r, h1, by simp only [exec, Code.bind, h.value]; exact h2, h3, h4, h5⟩

theorem last_sim (srv : Bool) {own : Nat} {k k' : Frame V} (hk : ∀ r, Inl (k r) (k' r)) (r : Ref V) {w w' : W V} (h : Sim w w') :
    let x := resumeF srv own .script ⟨some own, true⟩ r [k] w
    let x' := resumeF srv own .script ⟨some own, true⟩ r [k'] w'
    (Sim0 x.1 x'.1) ∧ OR x.1.ders own x.2 x'.2 ∧ (x'.1.amb = x.1.amb) := by
  have e : (w'.comps own).dead = (w.comps own).dead := by rw [h.comps]
  simp only [resumeF, ite_true, e]
  split
  · exact ⟨h.toSim0, .stop, h.amb⟩
  · have h1 : Sim (({ w with amb := ⟨some own, true⟩ } : W V).act ⟨own, .script, .step own⟩ (.got r)) (({ w' with amb := ⟨some own, true⟩ } : W V).act ⟨own, .script, .step own⟩ (.got r)) :=
      Sim.act (w := ({ w with amb := ⟨some own, true⟩ } : W V)) (w' := ({ w' with amb := ⟨some own, true⟩ } : W V))
        { src := h.src, tbl := h.tbl, comps := h.comps, ders := h.ders, shown := h.shown, core := h.core, threads := h.threads, amb := rfl } rfl
    obtain ⟨q1, q2⟩ := exec_sim srv own (hk r) (.step own) (.step own) _ _ h1 rfl
    exact ⟨q1.toSim0, q2, q1.amb⟩

theorem resume_sim (srv : Bool) {own : Nat} {k k' : Frame V} (hk : ∀ r, Inl (k r) (k' r)) : ∀ (fs : List (Frame V)) (r : Ref V) (w w' : W V), Sim w w' →
    let x := resumeF srv own .script ⟨some own, true⟩ r (fs ++ [k]) w
    let x' := resumeF srv own .script ⟨some own, true⟩ r (fs ++ [k']) w'
    Sim x.1 x'.1 ∧ OR x.1.ders own x.2 x'.2
  | [], r, w, w', h => by
    obtain ⟨a, b, c⟩ := last_sim srv hk r h
    exact ⟨{ a with amb := c }, b⟩
  | g :: fs, r, w, w', h => by
    obtain ⟨q1, q2⟩ := exec_sim_same srv own (g r) .func .lost .lost (w.act ⟨own, .func, .lost⟩ (.got r)) (w'.act ⟨own, .func, .lost⟩ (.got r)) (h.act rfl)
    have shape : ∀ x : Frame V, ∃ y ys, fs ++ [x] = y :: ys := by intro x; cases fs with | nil => exact ⟨x, [], rfl⟩ | cons a l => exact ⟨a, l ++ [x], rfl⟩
    have unf : ∀ (x : Frame V) (w : W V), resumeF srv own .script ⟨some own, true⟩ r (g :: (fs ++ [x])) w =
        match exec srv own .func .lost (g r) (w.act ⟨own, .func, .lost⟩ (.got r)) with
        | (w1, .fin r') => resumeF srv own .script ⟨some own, true⟩ r' (fs ++ [x]) w1
        | (w1, .susp wt gs) => (w1, .susp wt (gs ++ (fs ++ [x])))
        | (w1, .err e) => (w1, if (w1.comps own).dead = true then .stop else .err e)
        | (w1, .stop) => (w1, .stop) := by
      intro x w
      obtain ⟨y, ys, e⟩ := shape x
      rw [e]; simp only [resumeF, true_and]
      generalize exec srv own .func .lost (g r) (w.act ⟨own, .func, .lost⟩ (.got r)) = z
      obtain ⟨w1, o⟩ := z
      cases o <;> rfl
    simp only [List.cons_append]
    rw [unf k w, unf k' w']
    generalize exec srv own .func .lost (g r) (w.act ⟨own, .func, .lost⟩ (.got r)) = x at q1 q2
    generalize exec srv own .func .lost (g r) (w'.act ⟨own, .func, .lost⟩ (.got r)) = x' at q1 q2
    obtain ⟨w1, o⟩ := x
    obtain ⟨w1', o'⟩ := x'
    simp only at q1 q2
    subst q2
    cases o' with
    | fin r' => exact resume_sim srv hk fs r' w1 w1' q1
    | susp wt gs =>
      refine ⟨q1, .susp ?_⟩
      rw [← List.append_assoc, ← List.append_assoc]; exact .same hk
    | err e =>
      simp only [q1.comps]
      refine ⟨q1, ?_⟩
      split
      · exact .stop
      · exact .err
    | stop => exact ⟨q1, .stop⟩

/-- Two programs that differ only in functions that create async deriveds in the places of declarations. -/
structure SameButInl (P P' : Prog V) : Prop where
  srv : P'.srv = P.srv
  items : P'.items = P.items
  exports : P'.exports = P.exports
  script : ∀ c, Inl (P.script c) (P'.script c)

theorem create_sim {P P' : Prog V} (hP : SameButInl P P') {c : Nat} {w w' : W V} (h : Sim w w') : Sim (create P c w) (create P' c w') := by
  simp only [create, h.amb, h.comps, hP.srv]
  generalize (c :: (match w.amb.comp with | some p => (w.comps p).chain | none => []) : List Nat) = ch
  have h1 : Sim { (w.emit (.create c)).upd c (fun s => { s with made := true, chain := ch }) with amb := ⟨some c, false⟩ }
      { (w'.emit (.create c)).upd c (fun s => { s with made := true, chain := ch }) with amb := ⟨some c, false⟩ } :=
    { src := h.src, tbl := h.tbl, comps := by simp only [W.upd, W.emit, h.comps], ders := h.ders, shown := h.shown, threads := h.threads, amb := rfl,
      core := by simp only [W.upd, W.emit, core_append, h.core] }
  obtain ⟨q1, q2⟩ := exec_sim P.srv c (hP.script c) (.pre c) (.pre c) _ _ h1 rfl
  have q3 := finish_sim (sv := none) q1 q2
  have q4 := q3.toSim0.upd c (fun s => { s with inited := true })
  exact { q4 with amb := rfl }

theorem deliver_sim {w w' : W V} (h : Sim0 w w') : Sim0 (deliver w) (deliver w') := by
  refine { h with ders := ?_, threads := forall2_mono (fun _ _ => TR.mono (derLe_map _ _ ?_)) h.threads }
  · simp only [deliver, h.ders, h.comps, h.tbl]
  · intro s; split
    · rfl
    · split <;> rfl

theorem forall2_get {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (f : All2 R l l') : ∀ (n : Nat),
    (l[n]? = none ∧ l'[n]? = none) ∨ ∃ a b, l[n]? = some a ∧ l'[n]? = some b ∧ R a b := by
  induction f with
  | nil => intro n; exact .inl ⟨rfl, rfl⟩
  | cons h _ ih =>
    intro n; cases n with
    | zero => exact .inr ⟨_, _, rfl, rfl, h⟩
    | succ n => simpa using ih n

theorem forall2_erase {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (f : All2 R l l') : ∀ (n : Nat),
    All2 R (l.eraseIdx n) (l'.eraseIdx n) := by
  induction f with
  | nil => intro n; exact .nil
  | cons h t ih => intro n; cases n with
    | zero => exact t
    | succ n => exact .cons h (ih n)

theorem busy_sim {w w' : W V} (h : Sim0 w w') : w'.busy = w.busy := by
  have : ∀ {l l' : List (Thread V)}, All2 (TR w.ders) l l' →
      l'.any (fun t => t.kind = .script && !(w.comps t.own).dead) = l.any (fun t => t.kind = .script && !(w.comps t.own).dead) := by
    intro l l' f
    induction f with
    | nil => rfl
    | cons h _ ih => simp only [List.any_cons, ih]; cases h <;> rfl
  simp only [W.busy, h.comps, h.ders]; rw [this h.threads]

theorem step_sim {P P' : Prog V} (hP : SameButInl P P') {src : Nat → V} {w w' : W V} (hr : Reach P src w) (h : Sim w w') (e : Ev V) : Sim (step P w e) (step P' w' e) := by
  have i := reach_inv hr
  cases e with
  | mount =>
    simp only [step, h.comps]; split
    · exact h
    · exact create_sim hP h
  | place c j =>
    simp only [step, hP.items]; split
    · exact h
    · rename_i it _
      have hp : w'.placeable c j it = w.placeable c j it := by simp only [W.placeable, h.comps]
      rw [hp]; split
      · have h1 : Sim ((w.emit (.place c j)).upd c (fun s => { s with placed := fun i => decide (i = j) || s.placed i })) ((w'.emit (.place c j)).upd c (fun s => { s with placed := fun i => decide (i = j) || s.placed i })) :=
          Sim.upd (w := w.emit (.place c j)) (w' := w'.emit (.place c j))
            { src := h.src, tbl := h.tbl, comps := h.comps, ders := h.ders, shown := h.shown, threads := h.threads, amb := h.amb, core := by simp only [W.emit, core_append, h.core] } _ _
        generalize (w.emit (.place c j)).upd c (fun s => { s with placed := fun i => decide (i = j) || s.placed i }) = w1 at h1
        generalize (w'.emit (.place c j)).upd c (fun s => { s with placed := fun i => decide (i = j) || s.placed i }) = w1' at h1
        split
        · exact h1
        · rename_i a _ _ _
          have e1 : ((w1'.comps a).made || (w1'.comps a).dead) = ((w1.comps a).made || (w1.comps a).dead) := by rw [h1.comps]
          rw [e1]; split
          · exact h1
          · have q := create_sim hP (c := a) (w := { w1 with amb := ⟨some c, false⟩ }) (w' := { w1' with amb := ⟨some c, false⟩ })
              { src := h1.src, tbl := h1.tbl, comps := h1.comps, ders := h1.ders, shown := h1.shown, threads := h1.threads, amb := rfl, core := h1.core }
            exact { q.toSim0 with amb := h.amb }
      · exact h
  | settle q r =>
    simp only [step, h.tbl]; split
    · exact h
    · have := deliver_sim (w := { w.emit (.settle q r) with tbl := fun p => if p = q then some r else w.tbl p }) (w' := { w'.emit (.settle q r) with tbl := fun p => if p = q then some r else w.tbl p })
        { src := h.src, tbl := rfl, comps := h.comps, ders := h.ders, shown := h.shown, threads := h.threads, core := by simp only [W.emit, core_append, h.core] }
      exact { this with amb := h.amb }
  | handler c f =>
    simp only [step, hP.srv]; split
    · exact h
    · obtain ⟨q1, q2⟩ := exec_sim_same P.srv c f .func .lost .lost w w' h
      show Sim (finish c .func none (_, _)) (finish c .func none (_, _))
      rw [q2]; exact finish_sim_other (by simp) q1
  | module m f =>
    simp only [step, hP.srv]
    obtain ⟨q1, q2⟩ := exec_sim_same P.srv m f .mod .lost .lost w w' h
    show Sim (finish m .mod none (_, _)) (finish m .mod none (_, _))
    rw [q2]; exact finish_sim_other (by simp) q1
  | write i v =>
    simp only [step, hP.srv, h.src]; split
    · exact h
    · split
      · exact h
      · have hh : ∀ s : Der V, s.hit w' i = s.hit w i := by intro s; simp only [Der.hit, h.comps]
        simp only [h.ders, hh]
        have q : Sim0 { w with
              src := fun j => if j = i then v else w.src j
              log := w.log ++ (w.ders.zipIdx.filter (fun s => s.1.hit w i)).map (fun s => .rerun s.2 (s.1.p, some v))
              ders := w.ders.map (fun s => if s.hit w i then { s with req := (s.p, some v) } else s) }
            { w' with
              src := fun j => if j = i then v else w.src j
              log := w'.log ++ (w.ders.zipIdx.filter (fun s => s.1.hit w i)).map (fun s => .rerun s.2 (s.1.p, some v))
              ders := w.ders.map (fun s => if s.hit w i then { s with req := (s.p, some v) } else s) } :=
          { src := rfl, tbl := h.tbl, comps := h.comps, ders := rfl, shown := h.shown, core := by simp only [core_append, h.core]
            threads := forall2_mono (fun _ _ => TR.mono (derLe_map _ _ (by intro s; split <;> rfl))) h.threads }
        exact { deliver_sim q with amb := h.amb }
  | destroy c =>
    simp only [step, hP.srv]; split
    · exact h
    · exact { src := h.src, tbl := h.tbl, comps := by simp only [h.comps], ders := h.ders, shown := h.shown, threads := h.threads, amb := h.amb, core := by simp only [W.emit, core_append, h.core] }
  | reveal =>
    simp only [step, busy_sim h.toSim0]; split
    · exact h
    · exact { src := h.src, tbl := h.tbl, comps := h.comps, ders := h.ders, shown := rfl, threads := h.threads, amb := h.amb, core := by simp only [W.emit, core_append, h.core] }
  | resume n =>
    have hres : ∀ wt : Wait V, w'.result wt = w.result wt := by intro wt; cases wt <;> simp only [W.result, h.tbl, h.ders, h.comps]
    rcases forall2_get h.threads n with ⟨h1, h2⟩ | ⟨t, t', h1, h2, hT⟩
    · simp only [step, h1, h2]; exact h
    · have h0 : Sim { w with threads := w.threads.eraseIdx n } { w' with threads := w'.threads.eraseIdx n } :=
        { src := h.src, tbl := h.tbl, comps := h.comps, ders := h.ders, shown := h.shown, threads := forall2_erase h.threads n, amb := h.amb, core := h.core }
      simp only [step, h1, h2]
      have hw : t'.wait = t.wait := by cases hT <;> rfl
      rw [hw, hres, hP.srv]
      cases hr0 : w.result t.wait with
      | none => exact h
      | some r =>
        simp only
        suffices hs : Sim0 (resume P.srv t r { w with threads := w.threads.eraseIdx n }) (resume P.srv t' r { w' with threads := w'.threads.eraseIdx n }) from { hs with amb := rfl }
        cases hT with
        | other hk =>
          cases r with
          | error e =>
            simp only [resume, hk, false_and, ite_false]
            exact (finish_sim_other hk h0).toSim0
          | ok r =>
            have go : ∀ (fs : List (Frame V)) (r : Ref V) (w w' : W V), Sim w w' → Sim (resumeF P.srv t.own t.kind t.saved r fs w).1 (resumeF P.srv t.own t.kind t.saved r fs w').1 ∧
                (resumeF P.srv t.own t.kind t.saved r fs w').2 = (resumeF P.srv t.own t.kind t.saved r fs w).2 := by
              intro fs
              induction fs with
              | nil => intro r w w' h; exact ⟨h, rfl⟩
              | cons g fs ih =>
                intro r w w' h
                cases fs with
                | nil => simp only [resumeF, hk, ite_false]; exact exec_sim_same _ _ _ _ _ _ _ _ (h.act rfl)
                | cons g2 fs =>
                  obtain ⟨q1, q2⟩ := exec_sim_same P.srv t.own (g r) .func .lost .lost (w.act ⟨t.own, .func, .lost⟩ (.got r)) (w'.act ⟨t.own, .func, .lost⟩ (.got r)) (h.act rfl)
                  simp only [resumeF]
                  generalize exec P.srv t.own .func .lost (g r) (w.act ⟨t.own, .func, .lost⟩ (.got r)) = x at q1 q2
                  generalize exec P.srv t.own .func .lost (g r) (w'.act ⟨t.own, .func, .lost⟩ (.got r)) = x' at q1 q2
                  obtain ⟨w1, o⟩ := x
                  obtain ⟨w1', o'⟩ := x'
                  simp only at q1 q2; subst q2
                  cases o' with
                  | fin r' => exact ih r' w1 w1' q1
                  | susp wt gs => exact ⟨q1, rfl⟩
                  | err e => exact ⟨q1, by simp only [hk, false_and, ite_false]⟩
                  | stop => exact ⟨q1, rfl⟩
            obtain ⟨q1, q2⟩ := go t.frames r _ _ h0
            simp only [resume]
            show Sim0 (finish t.own t.kind (some t.saved) (_, _)) (finish t.own t.kind (some t.saved) (_, _))
            rw [q2]; exact (finish_sim_other hk q1).toSim0
        | @script own wt sv fs fs' hF =>
          have tm : (⟨own, .script, wt, fs, sv⟩ : Thread V) ∈ w.scripts := List.mem_filter.2 ⟨List.mem_of_getElem? h1, by simp [Thread.isScript]⟩
          have hsv : sv = ⟨some own, true⟩ := (i.k.thr _ tm).2.saved
          subst hsv
          cases r with
          | error e =>
            have e1 : (w'.comps own).dead = (w.comps own).dead := by rw [h.comps]
            simp only [resume, true_and, e1]
            split
            · exact h0.toSim0
            · exact (finish_sim h0 .err).toSim0
          | ok r =>
            simp only [resume]
            cases hF with
            | same hk =>
              obtain ⟨q1, q2⟩ := resume_sim P.srv hk _ r _ _ h0
              exact (finish_sim (sv := some ⟨some own, true⟩) q1 q2).toSim0
            | @inline k0 k k' d s ht hk hwt hd hown =>
              -- the async derived has a value, so its component is not destroyed
              have hal : (w.comps own).dead = false := by
                subst hwt
                simp only [W.result, hd, hown] at hr0
                cases hx : (w.comps own).dead with
                | false => rfl
                | true => rw [hx] at hr0; cases hr0
              have h1' : Sim0 (({ w with threads := w.threads.eraseIdx n } : W V).act ⟨own, .func, .lost⟩ (.got r))
                  (({ w' with threads := w'.threads.eraseIdx n, amb := ⟨some own, true⟩ } : W V).act ⟨own, .script, .step own⟩ (.got r)) :=
                Sim0.act (w := ({ w with threads := w.threads.eraseIdx n } : W V)) (w' := ({ w' with threads := w'.threads.eraseIdx n, amb := ⟨some own, true⟩ } : W V))
                  { src := h0.src, tbl := h0.tbl, comps := h0.comps, ders := h0.ders, shown := h0.shown, core := h0.core, threads := h0.threads } rfl
              obtain ⟨w1, w1', r', q1, q2, q3, q4, q5⟩ := tail_sim P.srv own (ht r) k' (.step own) _ _ h1'
              have hal1 : (w1.comps own).dead = false := by rw [q5]; exact hal
              have hal' : (w'.comps own).dead = false := by rw [h.comps]; exact hal
              have h2' : Sim (({ w1 with amb := ⟨some own, true⟩ } : W V).act ⟨own, .script, .step own⟩ (.got r')) w1' := by
                refine { src := q3.src, tbl := q3.tbl, comps := q3.comps, ders := q3.ders, shown := q3.shown, threads := q3.threads, amb := q4, core := ?_ }
                rw [q3.core]; simp [W.act, W.emit, core, coreOf]
              obtain ⟨p1, p2⟩ := exec_sim P.srv own (hk r') (.step own) (.step own) _ _ h2' rfl
              simp only [resumeF, ite_true, q1, hal1, hal', Bool.false_eq_true, ite_false]
              rw [q2]
              exact (finish_sim (sv := some ⟨some own, true⟩) p1 p2).toSim0

/-- **A function called by a step creates an async derived as if it were declared in the script**
  (async.derived.in-step). Let `P'` be the program `P` in which, at any places in its scripts, `await f()` for a function `f` that
  creates an async derived before its first `await` (`Creates`) is replaced by the statements of `f` (`Code.bind`). Then,
  for every sequence of events, the two have the same async deriveds, with the same owners, calls and values, the same
  variables, contexts, exports and content, and the same log of everything that user code does, in the same order, except for the
  entries for the call and the return of `f`. -/
theorem created_as_declared {P P' : Prog V} (hP : SameButInl P P') (src : Nat → V) (es : List (Ev V)) :
    let w := run P (init src) es
    let w' := run P' (init src) es
    w'.ders = w.ders ∧ w'.comps = w.comps ∧ core w'.log = core w.log ∧
      ∀ c x, w'.dom P' c = w.dom P c ∧ (w'.instance P' c x).map w'.value = (w.instance P c x).map w.value := by
  have go : ∀ (es : List (Ev V)) {w w' : W V}, Reach P src w → Sim w w' → Sim (run P w es) (run P' w' es) := by
    intro es
    induction es with
    | nil => intro w w' _ h; exact h
    | cons e es ih => intro w w' hr h; exact ih (.step e hr) (step_sim hP hr h e)
  have h := go es .init ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, .nil⟩, rfl⟩
  refine ⟨h.ders, h.comps, h.core, fun c x => ⟨?_, ?_⟩⟩
  · simp only [W.dom, W.texts, h.shown, h.comps, hP.items, h.toSim0.value]
  · simp only [W.instance, h.comps, hP.exports]
    congr 1; funext r; exact h.toSim0.value r

/-! ## async.ssr.script -/

/-- The execution on the server is that on the client, unless the client refuses an async derived. -/
theorem exec_srv (own : Nat) (code : Code V) : ∀ (kd : Kind) (pos : Pos) (w : W V), (∀ t, .act t (.throw .orphan) ∉ (exec false own kd pos code w).1.log) →
    exec true own kd pos code w = exec false own kd pos code w := by
  induction code with
  | ret r => intro kd pos w _; rfl
  | say v k ih => intro kd pos w h; exact ih _ _ _ h
  | fail v => intro kd pos w _; rfl
  | read r k ih => intro kd pos w h; exact ih _ _ _ _ h
  | expose x r k ih => intro kd pos w h; exact ih _ _ _ h
  | getCtx key k ih =>
    intro kd pos w h; simp only [exec] at h ⊢
    cases hc : w.amb.comp with
    | none => rfl
    | some c => rw [hc] at h; exact ih _ _ _ _ h
  | setCtx key v k ih =>
    intro kd pos w h; simp only [exec] at h ⊢
    cases hc : w.amb.comp with
    | none => rfl
    | some c =>
      rw [hc] at h; simp only at h ⊢
      split
      · rfl
      · rename_i hi; rw [ite_eq_right hi] at h; exact ih _ _ _ h
  | await p k ih => intro kd pos w _; rfl
  | der p dep k ih =>
    intro kd pos w h; simp only [exec] at h ⊢
    cases hr : (w.enter kd).amb.run with
    | true => simp
    | false => rw [hr] at h; exact absurd (by simp [W.act, W.emit]) (h ⟨own, kd, pos.enter kd⟩)
  | call f k ihf ihk =>
    intro kd pos w h; simp only [exec] at h ⊢
    have s := fun w1 : W V => (exec_same false own k kd pos w1).log
    have hf : ∀ t, .act t (.throw .orphan) ∉ (exec false own .func pos f (w.act ⟨own, kd, pos⟩ .call)).1.log := by
      intro t ht
      refine h t ?_
      obtain ⟨l, hl, -⟩ := s _
      rw [hl]; refine List.mem_append_left _ ?_
      split <;> exact ht
    rw [ihf _ _ _ hf]
    exact ihk _ _ _ h
  | awaitCall f k ihf ihk =>
    intro kd pos w h; simp only [exec] at h ⊢
    rw [ihf _ _ _ h]

theorem finish_log (own : Nat) (kd : Kind) (sv : Option Amb) (x : W V × Out V) : ∃ l, (finish own kd sv x).log = x.1.log ++ l := by
  obtain ⟨w, o⟩ := x
  cases o with
  | fin r => exact ⟨[], by simp only [finish]; split <;> simp [W.upd]⟩
  | susp wt fs => exact ⟨[], by simp [finish]⟩
  | err e => simp only [finish]; split <;> exact ⟨_, rfl⟩
  | stop => exact ⟨[], by simp [finish]⟩

theorem mem_finish {own : Nat} {kd : Kind} {sv : Option Amb} {x : W V × Out V} {e : Ent V} (h : e ∈ x.1.log) : e ∈ (finish own kd sv x).log := by
  obtain ⟨l, hl⟩ := finish_log own kd sv x
  rw [hl]; exact List.mem_append_left _ h

theorem resumeF_log {srv : Bool} {own : Nat} {kd : Kind} {sv : Amb} : ∀ (fs : List (Frame V)) (r : Ref V) (w : W V), ∃ l, (resumeF srv own kd sv r fs w).1.log = w.log ++ l
  | [], _, w => ⟨[], by simp [resumeF]⟩
  | [k], r, w => by
    have key : ∀ (kd' : Kind) (pos : Pos) (w0 : W V), w0.log = w.log → ∃ l, (exec srv own kd' pos (k r) (w0.act ⟨own, kd', pos⟩ (.got r))).1.log = w.log ++ l := by
      intro kd' pos w0 e
      obtain ⟨l, hl, -⟩ := ((same_act w0 ⟨own, kd', pos⟩ (.got r)).trans (exec_same srv own (k r) kd' pos _)).log
      exact ⟨l, by rw [hl, e]⟩
    simp only [resumeF]; split
    · split
      · exact ⟨[], by simp⟩
      · exact key _ _ _ rfl
    · exact key _ _ _ rfl
  | k :: k2 :: fs, r, w => by
    obtain ⟨l, hl, -⟩ := ((same_act w ⟨own, .func, .lost⟩ (.got r)).trans (exec_same srv own (k r) .func .lost _)).log
    simp only [resumeF]
    generalize exec srv own .func .lost (k r) (w.act ⟨own, .func, .lost⟩ (.got r)) = x at hl
    obtain ⟨w1, o⟩ := x
    cases o with
    | fin r' =>
      obtain ⟨m, hm⟩ := resumeF_log (srv := srv) (own := own) (kd := kd) (sv := sv) (k2 :: fs) r' w1
      exact ⟨l ++ m, by rw [hm, show w1.log = _ from hl, List.append_assoc]⟩
    | susp wt gs => exact ⟨l, hl⟩
    | err e => exact ⟨l, hl⟩
    | stop => exact ⟨l, hl⟩

theorem resumeF_srv {own : Nat} {kd : Kind} {sv : Amb} : ∀ (fs : List (Frame V)) (r : Ref V) (w : W V), (∀ t, .act t (.throw .orphan) ∉ (resumeF false own kd sv r fs w).1.log) →
    resumeF true own kd sv r fs w = resumeF false own kd sv r fs w
  | [], _, _, _ => rfl
  | [k], r, w, h => by
    simp only [resumeF] at h ⊢
    split
    · split
      · rfl
      · rename_i hk hd; rw [ite_eq_left hk, ite_eq_right hd] at h; exact exec_srv _ _ _ _ _ h
    · rename_i hk; rw [ite_eq_right hk] at h; exact exec_srv _ _ _ _ _ h
  | k :: k2 :: fs, r, w, h => by
    have hf : ∀ t, .act t (.throw .orphan) ∉ (exec false own .func .lost (k r) (w.act ⟨own, .func, .lost⟩ (.got r))).1.log := by
      intro t ht
      refine h t ?_
      simp only [resumeF]
      generalize exec false own .func .lost (k r) (w.act ⟨own, .func, .lost⟩ (.got r)) = x at ht
      obtain ⟨w1, o⟩ := x
      cases o with
      | fin r' =>
        obtain ⟨m, hm⟩ := resumeF_log (srv := false) (own := own) (kd := kd) (sv := sv) (k2 :: fs) r' w1
        simp only; rw [hm]; exact List.mem_append_left _ ht
      | susp wt gs => exact ht
      | err e => exact ht
      | stop => exact ht
    simp only [resumeF] at h ⊢
    rw [exec_srv _ _ _ _ _ hf]
    generalize exec false own .func .lost (k r) (w.act ⟨own, .func, .lost⟩ (.got r)) = x at h
    obtain ⟨w1, o⟩ := x
    cases o with
    | fin r' => exact resumeF_srv (k2 :: fs) r' w1 h
    | susp wt gs => rfl
    | err e => rfl
    | stop => rfl

/-- The events that a server render has: no events of the user, no changes of state, no destruction. -/
def Ev.onServer : Ev V → Bool
  | .handler _ _ => false
  | .write _ _ => false
  | .destroy _ => false
  | _ => true

/-- `P` on the client and on the server. -/
def Prog.client (P : Prog V) : Prog V := { P with srv := false }
def Prog.server (P : Prog V) : Prog V := { P with srv := true }

theorem create_srv {P : Prog V} {c : Nat} {w : W V} (h : ∀ t, .act t (.throw .orphan) ∉ (create P.client c w).log) : create P.server c w = create P.client c w := by
  simp only [create, Prog.client, Prog.server] at h ⊢
  rw [exec_srv _ _ _ _ _ (fun t ht => h t (mem_finish ht))]

theorem step_srv {P : Prog V} {w : W V} {e : Ev V} (he : e.onServer = true) (h : ∀ t, .act t (.throw .orphan) ∉ (step P.client w e).log) :
    step P.server w e = step P.client w e := by
  cases e with
  | handler c f => cases he
  | write i v => cases he
  | destroy c => cases he
  | settle q r => rfl
  | reveal => rfl
  | mount =>
    simp only [step] at h ⊢; split
    · rfl
    · rename_i hm; rw [ite_eq_right hm] at h; exact create_srv h
  | place c i =>
    simp only [step, show P.server.items = P.client.items from rfl] at h ⊢
    cases hi : (P.client.items c)[i]? with
    | none => rfl
    | some it =>
      rw [hi] at h; simp only at h ⊢
      split
      · rename_i hp; rw [ite_eq_left hp] at h
        cases it with
        | text x => rfl
        | child a needs =>
          simp only at h ⊢
          split
          · rfl
          · rename_i hm; rw [ite_eq_right hm] at h
            rw [create_srv h]
      · rfl
  | module m f =>
    simp only [step, show P.server.srv = true from rfl, show P.client.srv = false from rfl] at h ⊢
    rw [exec_srv _ _ _ _ _ (fun t ht => h t (by
      obtain ⟨l, hl⟩ := finish_log m .mod none (exec false m .mod .lost f w)
      rw [hl]; exact List.mem_append_left _ ht))]
  | resume n =>
    simp only [step, show P.server.srv = true from rfl, show P.client.srv = false from rfl] at h ⊢
    cases ht : w.threads[n]? with
    | none => rfl
    | some t =>
      rw [ht] at h; simp only at h ⊢
      cases hr : w.result t.wait with
      | none => rfl
      | some r =>
        rw [hr] at h; simp only at h ⊢
        cases r with
        | error e => rfl
        | ok r =>
          simp only [resume] at h ⊢
          rw [resumeF_srv _ _ _ (fun t' ht' => h t' (by
            obtain ⟨l, hl⟩ := finish_log t.own t.kind (some t.saved) (resumeF false t.own t.kind t.saved r t.frames { w with threads := w.threads.eraseIdx n })
            rw [hl]; exact List.mem_append_left _ ht'))]

theorem step_log (P : Prog V) (w : W V) (e : Ev V) : ∃ l, (step P w e).log = w.log ++ l := by
  have ex : ∀ (own : Nat) (kd : Kind) (pos : Pos) (code : Code V) (w0 : W V), ∃ l, (finish own kd none (exec P.srv own kd pos code w0)).log = w0.log ++ l := by
    intro own kd pos code w0
    obtain ⟨l, hl⟩ := finish_log own kd none (exec P.srv own kd pos code w0)
    obtain ⟨m, hm, -⟩ := (exec_same P.srv own code kd pos w0).log
    exact ⟨m ++ l, by rw [hl, hm, List.append_assoc]⟩
  have cr : ∀ (c : Nat) (w0 : W V), ∃ l, (create P c w0).log = w0.log ++ l := by
    intro c w0
    obtain ⟨l, hl⟩ := ex c .script (.pre c) (P.script c) { (w0.emit (.create c)).upd c (fun s => { s with made := true, chain := c :: (match w0.amb.comp with | some p => (w0.comps p).chain | none => []) }) with amb := ⟨some c, false⟩ }
    exact ⟨.create c :: l, hl.trans (by simp [W.upd, W.emit])⟩
  have z : ∃ l, w.log = w.log ++ l := ⟨[], by simp⟩
  cases e with
  | mount => simp only [step]; split
             · exact z
             · exact cr _ _
  | place c i =>
    simp only [step]; split
    · exact z
    · split
      · split
        · exact ⟨_, rfl⟩
        · split
          · exact ⟨_, rfl⟩
          · rename_i a _ _ _ _
            obtain ⟨l, hl⟩ := cr a { (w.emit (.place c i)).upd c (fun s => { s with placed := fun j => decide (j = i) || s.placed j }) with amb := ⟨some c, false⟩ }
            exact ⟨.place c i :: l, by simp only; rw [hl]; simp [W.upd, W.emit]⟩
      · exact z
  | settle q r => simp only [step]; split
                  · exact z
                  · exact ⟨_, rfl⟩
  | resume n =>
    simp only [step]; split
    · exact z
    · split
      · exact z
      · rename_i t _ _ r _
        cases r with
        | error e =>
          simp only [resume]; split
          · exact z
          · exact finish_log t.own t.kind (some t.saved) ({ w with threads := w.threads.eraseIdx n }, .err e)
        | ok r =>
          simp only [resume]
          obtain ⟨l, hl⟩ := finish_log t.own t.kind (some t.saved) (resumeF P.srv t.own t.kind t.saved r t.frames { w with threads := w.threads.eraseIdx n })
          obtain ⟨m, hm⟩ := resumeF_log (srv := P.srv) (own := t.own) (kd := t.kind) (sv := t.saved) t.frames r { w with threads := w.threads.eraseIdx n }
          exact ⟨m ++ l, by rw [hl, hm, List.append_assoc]⟩
  | handler c f => simp only [step]; split
                   · exact z
                   · exact ex _ _ _ _ _
  | module m f => exact ex _ _ _ _ _
  | write i v => simp only [step]; split
                 · exact z
                 · split
                   · exact z
                   · exact ⟨_, rfl⟩
  | destroy c => simp only [step]; split
                 · exact z
                 · exact ⟨_, rfl⟩
  | reveal => simp only [step]; split
              · exact z
              · exact ⟨_, rfl⟩

/-- The log only grows. -/
theorem run_log (P : Prog V) : ∀ (es : List (Ev V)) (w : W V), ∃ l, (run P w es).log = w.log ++ l
  | [], w => ⟨[], by simp [run]⟩
  | e :: es, w => by
    obtain ⟨l, hl⟩ := step_log P w e
    obtain ⟨m, hm⟩ := run_log P es (step P w e)
    exact ⟨l ++ m, by show (run P (step P w e) es).log = _; rw [hm, hl, List.append_assoc]⟩

/-- **On the server, the scripts are evaluated as on the client** (async.ssr.script). For every program and every sequence of
  the events that a server render has, if on the client no creation of an async derived is refused, then the server goes through
  the same states: the same steps in the same order with the same values, the same results of `getContext` and the same errors of
  `setContext`, and the same content. (The scripts themselves are never refused one, `script_not_refused`.) -/
theorem server_as_client {P : Prog V} (src : Nat → V) (es : List (Ev V)) (he : ∀ e ∈ es, e.onServer = true)
    (h : ∀ t, .act t (.throw .orphan) ∉ (run P.client (init src) es).log) : run P.server (init src) es = run P.client (init src) es := by
  have go : ∀ (es : List (Ev V)) (w : W V), (∀ e ∈ es, e.onServer = true) → (∀ t, .act t (.throw .orphan) ∉ (run P.client w es).log) →
      run P.server w es = run P.client w es := by
    intro es
    induction es with
    | nil => intro w _ _; rfl
    | cons e es ih =>
      intro w he h
      have h1 : step P.server w e = step P.client w e := step_srv (he e List.mem_cons_self) (fun t ht => h t (by
        obtain ⟨l, hl⟩ := run_log P.client es (step P.client w e)
        show _ ∈ (run P.client (step P.client w e) es).log
        rw [hl]; exact List.mem_append_left _ ht))
      show run P.server (step P.server w e) es = run P.client (step P.client w e) es
      rw [h1]; exact ih _ (fun e he' => he e (List.mem_cons_of_mem _ he')) h
  exact go es _ he h

/-- The top level of a script is never refused an async derived (async.derived.in-step, async.ssr.script). -/
theorem script_not_refused {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {t : Tag} (ht : t.kind = .script) : .act t (.throw .orphan) ∉ w.log := by
  intro hd
  have hm : (.throw .orphan : Act V) ∈ sacts t.own w.log := List.mem_filterMap.2 ⟨_, hd, by simp [sactOf, ht]⟩
  have hc : (w.comps t.own).made = true := by
    cases hc : (w.comps t.own).made with
    | true => rfl
    | false => rw [((reach_inv h).k.unmade _ hc).1] at hm; cases hm
  obtain ⟨e, p, -⟩ := script_follows h hc
  have none : ∀ {b : Bool} {s : Code V} {as : List (Act V)} {e : End V}, Path b s as e → (.throw .orphan : Act V) ∉ as := by
    intro b s as e p
    induction p with
    | ret => simp
    | fail => simp
    | setLate => simp
    | await => simp
    | der => simp
    | awaitCall => simp
    | say _ ih => simpa using ih
    | read _ ih => simpa using ih
    | expose _ ih => simpa using ih
    | getCtx _ ih => simpa using ih
    | setCtx _ ih => simpa using ih
    | call _ ih => simpa using ih
    | awaited _ ih => simpa using ih
    | derived _ _ ih => simpa using ih
    | called _ _ ih => simpa using ih
  exact none p hm

/-- **The content is rendered with the values of the script** (async.ssr.script): once the content is shown, every text of a
  created node of a component is in the output, with the current value of its variable. With `text_value`: these are all. -/
theorem text_rendered {P : Prog V} {w : W V} {c i x : Nat} {r : Ref V} (hs : w.shown = true) (hd : (w.comps c).dead = false)
    (hi : (P.items c)[i]? = some (.text x)) (hp : (w.comps c).placed i = true) (hx : (w.comps c).bind x = some r) :
    (i, w.value r) ∈ w.dom P c := by
  simp only [W.dom, hs, ite_true, W.texts, hd, Bool.false_eq_true, ite_false]
  exact List.mem_filterMap.2 ⟨(.text x, i), List.mem_zipIdx_iff_getElem?.2 hi, by simp [hp, hx]⟩

/-- The content is shown only when no script of a component that is not destroyed is suspended (async.script.suspend). -/
theorem reveal_waits {P : Prog V} {w : W V} (h : (step P w .reveal).shown = true) (h0 : w.shown = false) :
    ∀ t ∈ w.threads, t.kind = .script → (w.comps t.own).dead = true := by
  intro t ht hk
  cases hd : (w.comps t.own).dead with
  | true => rfl
  | false =>
    have : w.busy = true := by
      simp only [W.busy, Bool.or_eq_true, List.any_eq_true]
      exact .inl ⟨t, ht, by simp [hk, hd]⟩
    simp only [step, this, ite_true] at h
    rw [h0] at h; cases h

end

end SvelteAsync.Pkg08Async08
