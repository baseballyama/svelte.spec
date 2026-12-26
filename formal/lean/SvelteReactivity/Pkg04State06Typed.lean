/-
  Annex D.1, package 04-state-06: programs that write only the state that they create
  (state.unsafe-mutation.local).

  * `local_check`, `local_var_ok` (req state.unsafe-mutation.local): after any program of a run, CheckMutation passes for
    every state variable, state field and state proxy that the run created, whatever the program stored in them.
  * `Has`: programs that write only state that they create, as typing rules: a variable declared in the function,
    a proxy created in it, and what is read from it (`own`), also through functions, getters and state
    fields; all other values (`val`) are only read.
  * `local_ok` (req state.unsafe-mutation.local): the evaluation of such a program by a derived, a block effect or any
    other reaction, from every memory, never ends with `state_unsafe_mutation`.

  Clause references: sec-state-unsafe-mutation, sec-reactivity-owned-sources, sec-checkmutation,
  sec-createsource, sec-state-fields.
-/
import SvelteReactivity.Pkg04State06Local

namespace SvelteReactivity.Pkg04State06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P] {E : Env P} {J : JS P} {loaded : Bool} {eq : Nat → SV P → SV P → Bool}

/-! ### Every write to state that the run created passes CheckMutation -/

/-- Step 6 of sec-checkmutation: an owned source passes, in every reaction. -/
theorem check_owned {h : H P} {s : Nat} (hs : s ∈ h.owned) : checkMutation s h = .ret (.ok () h) := by
  unfold checkMutation
  split
  · rfl
  · split
    · rfl
    · split
      · rename_i hc; exact absurd hs hc.2
      · rfl

/-- **State created during the evaluation may be written during it** (req state.unsafe-mutation.local). `t` is any program
  that a run evaluates from its start, and `h'` is the memory at that point. A source of a state variable that did
  not exist at the start, and a proxy that did not, are state of the run (or of a derived that the run evaluated),
  and CheckMutation passes for every source that the run owns and for the [[Version]] of every proxy that the run
  created. -/
theorem local_check (hE : EnvOwn E) {k : RK} {h h' : H P} (hv : Versions h) {σ σ' : Nat → SV P} {n : Nat} {t : Tm P} {ρ : Rho P} {v : LV P}
    (hr : Runs E J loaded eq n t ρ (beginRun k h) σ v h' σ') :
    (∀ s ∈ h'.owned, h.nsrc ≤ s ∧ checkMutation s h' = .ret (.ok () h')) ∧
    ∀ i r, prxAt h' i = some r → (r.born = h'.run ↔ checkMutation r.version { h' with rx := some .derived, untrack := false } =
      .ret (.ok () { h' with rx := some .derived, untrack := false })) := by
  obtain ⟨hi, _, hs⟩ := runs_own hE (ownInv_begin hv k) hr
  refine ⟨fun s hin => ⟨?_, check_owned hin⟩, fun i r hp => ?_⟩
  · rcases hs.newOwned s hin with h1 | h1
    · exact absurd h1 List.not_mem_nil
    · exact h1
  · have hrx : h'.rx.isSome = true := by rw [hs.rx]; rfl
    rw [← (hi.own hrx).2 i r hp]
    refine ⟨fun hin => check_owned hin, fun hc => ?_⟩
    by_cases hin : r.version ∈ h'.owned
    · exact hin
    · simp [checkMutation, hin] at hc

/-- The assignment `x = v` of a state variable whose source the run owns stores `v` and does not throw, in every kind of
  reaction and in both modes (req state.unsafe-mutation.local). -/
theorem local_var_ok (hE : EnvFresh E) {h : H P} {s : Nat} (hs : s ∈ h.owned) (raw : Bool) (v : XJ P) (σ : Nat → SV P)
    (hq : ∀ s v w, eq s v w = svEq E.O v w) (hlt : s < h.nsrc) :
    ∃ pv h', ((setVarX E s raw v h).exec eq σ).1 = .ok pv h' ∧ Conv E raw v h pv h' := by
  obtain ⟨pv, h', h0, h2⟩ := conv_ret E raw v h
  have h1 : (conv E raw v h).exec eq σ = (.ok pv h', [], σ) := by rw [h0]; rfl
  refine ⟨pv, h', ?_, h2⟩
  unfold setVarX
  rw [bind_ok (A := []) (h1 := h) (σ1 := σ) (a := ()) (by rw [check_owned hs]; rfl)]
  dsimp only
  rw [bind_ok h1, bind_ok (setSrc_exec E.O eq σ h' s (.js pv) (Nat.lt_of_lt_of_le hlt h2.nsrc) (hq s))]
  rfl

/-! ### Typed programs -/

/-- What a program may do with a value: read it (`val`), also write it, because it is state of the run or no state
  (`own`), call it (`fn`), or use the members of an object with accessors (`rcd`). -/
inductive Ty where
  | val | own
  | fn (a b : Ty)
  | rcd (l : List (PKey × Ty))

/-- `Has Γ t T`: the program `t`, whose free names have the types `Γ`, writes only state that it creates or that `Γ` gives
  as `own`, and its value has the type `T`. The rules for writes are `asg`, `set`, `setCell`, `del` and `push`. -/
inductive Has : List (Nat × Ty) → Tm P → Ty → Prop
  | sub {Γ t} : Has Γ t .own → Has Γ t .val
  | prim {Γ} (p : P) : Has Γ (.prim p) .own
  | undef {Γ} : Has Γ .undef .own
  | obj {Γ} (arr : Bool) : Has Γ (.obj arr) .own
  | fld {Γ o k e} : Has Γ o .own → Has Γ e .own → Has Γ (.fld o k e) .own
  | var {Γ x T} : find Γ x = some T → Has Γ (.var x) T
  | letv {Γ x e b S T} : Has Γ e S → Has ((x, S) :: Γ) b T → Has Γ (.letv x e b) T
  | state {Γ raw x e b T} : Has Γ e .own → Has ((x, .own) :: Γ) b T → Has Γ (.state raw x e b) T
  | asg {Γ x e} : find Γ x = some .own → Has Γ e .own → Has Γ (.asg x e) .own
  | getOwn {Γ o k} : Has Γ o .own → Has Γ (.get o k) .own
  | getVal {Γ o k} : Has Γ o .val → Has Γ (.get o k) .val
  | getMem {Γ o k l T} : Has Γ o (.rcd l) → find l k = some T → Has Γ (.get o k) T
  | set {Γ o k e} : Has Γ o .own → Has Γ e .own → Has Γ (.set o k e) .own
  | setCell {Γ o k e l} : Has Γ o (.rcd l) → find l k = some .own → Has Γ e .own → Has Γ (.set o k e) .own
  | del {Γ o k} : Has Γ o .own → Has Γ (.del o k) .own
  | push {Γ o e} : Has Γ o .own → Has Γ e .own → Has Γ (.push o e) .own
  | lam {Γ x b S T} : Has ((x, S) :: Γ) b T → Has Γ (.lam x b) (.fn S T)
  | app {Γ f a S T} : Has Γ f (.fn S T) → Has Γ a S → Has Γ (.app f a) T
  | rnil {Γ} : Has Γ .rnil (.rcd [])
  | rcell {Γ r k x l T} : Has Γ r (.rcd l) → find Γ x = some T → Has Γ (.rcell r k x) (.rcd ((k, T) :: l))
  | rget {Γ r k b l T} : Has Γ r (.rcd l) → Has Γ b T → Has Γ (.rget r k b) (.rcd ((k, T) :: l))
  | rval {Γ r k e l T} : Has Γ r (.rcd l) → Has Γ e T → Has Γ (.rval r k e) (.rcd ((k, T) :: l))
  | seq {Γ a b S T} : Has Γ a S → Has Γ b T → Has Γ (.seq a b) T
  | ite {Γ c a b S T} : Has Γ c S → Has Γ a T → Has Γ b T → Has Γ (.ite c a b) T
  | bin {Γ op a b S T} : Has Γ a S → Has Γ b T → Has Γ (.bin op a b) .own
  | untrack {Γ e T} : Has Γ e T → Has Γ (.untrack e) T
  | attempt {Γ e T} : Has Γ e T → Has Γ (.attempt e) T
  | print {Γ e T} : Has Γ e T → Has Γ (.print e) .own

mutual
/-- The value `w` has the type `T` in the run of `h`. A primitive has every type: calling it or assigning a property of
  it throws a `TypeError` or does nothing. -/
inductive VTy (E : Env P) (b : Nat) (h : H P) : LV P → Ty → Prop
  | undef (T : Ty) : VTy E b h (.js .undef) T
  | prim (p : P) (T : Ty) : VTy E b h (.js (.prim p)) T
  | js (v : XJ P) : VTy E b h (.js v) .val
  | own (v : XJ P) : OwnV E b h v → VTy E b h (.js v) .own
  | ref (s : Nat) (raw : Bool) : VTy E b h (.ref s raw) .val
  | refOwn (s : Nat) (raw : Bool) : s ∈ h.owned → VTy E b h (.ref s raw) .own
  | clo (x : Nat) (t : Tm P) (ρ : Rho P) (Γ : List (Nat × Ty)) (S T : Ty) : ETy E b h ρ Γ → Has ((x, S) :: Γ) t T →
      VTy E b h (.clo x t ρ) (.fn S T)
  | acc (t : Tm P) (ρ : Rho P) (Γ : List (Nat × Ty)) (T : Ty) : ETy E b h ρ Γ → Has Γ t T → VTy E b h (.acc t ρ) T
  | rnil : VTy E b h (.rcd []) (.rcd [])
  | rcons (k : PKey) (w : LV P) (T : Ty) (fs : List (PKey × LV P)) (l : List (PKey × Ty)) : VTy E b h w T →
      VTy E b h (.rcd fs) (.rcd l) → VTy E b h (.rcd ((k, w) :: fs)) (.rcd ((k, T) :: l))
/-- The bindings have the types `Γ`. -/
inductive ETy (E : Env P) (b : Nat) (h : H P) : Rho P → List (Nat × Ty) → Prop
  | nil : ETy E b h [] []
  | cons (x : Nat) (w : LV P) (T : Ty) (ρ : Rho P) (Γ : List (Nat × Ty)) : VTy E b h w T → ETy E b h ρ Γ →
      ETy E b h ((x, w) :: ρ) ((x, T) :: Γ)
end

section mono
variable {b : Nat} {h h' : H P} (hv : ∀ v, OwnV E b h v → OwnV E b h' v) (ho : ∀ s ∈ h.owned, s ∈ h'.owned)
include hv ho

mutual
theorem VTy.mono : ∀ {w : LV P} {T : Ty}, VTy E b h w T → VTy E b h' w T
  | _, _, .undef T => .undef T
  | _, _, .prim p T => .prim p T
  | _, _, .js v => .js v
  | _, _, .own v h1 => .own v (hv v h1)
  | _, _, .ref s raw => .ref s raw
  | _, _, .refOwn s raw hin => .refOwn s raw (ho _ hin)
  | _, _, .clo x t ρ Γ S T he ht => .clo x t ρ Γ S T (ETy.mono he) ht
  | _, _, .acc t ρ Γ T he ht => .acc t ρ Γ T (ETy.mono he) ht
  | _, _, .rnil => .rnil
  | _, _, .rcons k w T fs l h1 h2 => .rcons k w T fs l (VTy.mono h1) (VTy.mono h2)
theorem ETy.mono : ∀ {ρ : Rho P} {Γ : List (Nat × Ty)}, ETy E b h ρ Γ → ETy E b h' ρ Γ
  | _, _, .nil => .nil
  | _, _, .cons x w T ρ Γ h1 h2 => .cons x w T ρ Γ (VTy.mono h1) (ETy.mono h2)
end
end mono

theorem VTy.same {b : Nat} {h h' : H P} {σ σ' : Nat → SV P} {w : LV P} {T : Ty} (hv : VTy E b h w T) (hw : Region E b h σ)
    (hw' : Region E b h' σ') (hs : SameRun h h') : VTy E b h' w T := hv.mono (fun _ h1 => hw.keepV hw' hs h1) hs.owned

theorem ETy.same {b : Nat} {h h' : H P} {σ σ' : Nat → SV P} {ρ : Rho P} {Γ : List (Nat × Ty)} (hv : ETy E b h ρ Γ) (hw : Region E b h σ)
    (hw' : Region E b h' σ') (hs : SameRun h h') : ETy E b h' ρ Γ := hv.mono (fun _ h1 => hw.keepV hw' hs h1) hs.owned

section sound
variable {b : Nat} {h : H P} {σ : Nat → SV P}

theorem ETy.find : ∀ {ρ : Rho P} {Γ : List (Nat × Ty)}, ETy E b h ρ Γ → ∀ {x : Nat} {T : Ty}, find Γ x = some T →
    ∃ w, Pkg04State06.find ρ x = some w ∧ VTy E b h w T
  | _, _, .cons y w S ρ Γ h1 h2, x, T, hx => by
    unfold Pkg04State06.find at hx ⊢
    split at hx
    · rename_i hy; cases hx; exact ⟨w, by simp [hy], h1⟩
    · rename_i hy; simp only [hy, ↓reduceIte]; exact h2.find hx

theorem VTy.member : ∀ (l : List (PKey × Ty)) {fs : List (PKey × LV P)}, VTy E b h (.rcd fs) (.rcd l) → ∀ {k : PKey} {T : Ty},
    Pkg04State06.find l k = some T → ∃ w, Pkg04State06.find fs k = some w ∧ VTy E b h w T
  | [], _, _, k, T, hx => by cases hx
  | (k', S) :: l, fs, hv, k, T, hx => by
    cases hv with
    | rcons _ w _ fs _ h1 h2 =>
      unfold Pkg04State06.find at hx ⊢
      split at hx
      · rename_i hy; cases hx; exact ⟨w, by simp [hy], h1⟩
      · rename_i hy; simp only [hy, ↓reduceIte]; exact VTy.member l h2 hx

theorem VTy.toVal {w : LV P} (hv : VTy E b h w .own) : VTy E b h w .val := by
  cases hv with
  | undef => exact .undef _
  | prim p => exact .prim p _
  | own v _ => exact .js v
  | refOwn s raw _ => exact .ref s raw
  | acc t ρ Γ _ he ht => exact .acc t ρ Γ _ he (.sub ht)

theorem toJs_at (hw : Region E b h σ) (w : LV P) : At E b h σ (toJs w h) (fun v h' => h' = h ∧ w = .js v) := by
  unfold toJs
  ats
  · exact .pure hw ⟨rfl, rfl⟩
  · exact .typeError hw

theorem VTy.ownV {v : XJ P} (hv : VTy E b h (.js v) .own) : OwnV E b h v := by
  cases hv with
  | undef => trivial
  | prim p => trivial
  | own _ hv => exact hv

/-- Reading a binding (not a getter) keeps its type. -/
theorem readB_at (hw : Region E b h σ) {w : LV P} {T : Ty} (hv : VTy E b h w T) :
    At E b h σ (readB (some w) h) (fun v h' => VTy E b h' v T) := by
  cases w with
  | ref s raw =>
    refine .bind (getVar_at hw s) (fun v h1 σ1 hw1 s1 a1 => .pure hw1 ?_)
    cases hv with
    | ref => exact .js v
    | refOwn _ _ hin => exact .own v (hw.keepV hw1 s1 (a1 hin))
  | _ => exact .pure hw hv

theorem writeB_at (hw : Region E b h σ) {w : LV P} (hv : VTy E b h w .own) {v : XJ P} (hv' : OwnV E b h v) :
    At E b h σ (writeB E (some w) v h) (fun v h' => VTy E b h' v .own) := by
  cases w with
  | ref s raw =>
    cases hv with
    | refOwn _ _ hin => exact .bind (setVarX_at hw hin raw hv') (fun pv h1 σ1 hw1 s1 a1 => .pure hw1 (.own pv a1))
  | _ => exact .typeError hw

theorem region_untrack (hw : Region E b h σ) (u : Bool) : Region E b { h with untrack := u } σ :=
  ⟨⟨hw.fresh.unset, hw.fresh.inits, hw.fresh.owned, hw.fresh.pos⟩, ⟨hw.inv.owned, hw.inv.ver, hw.inv.own⟩, hw.rx, hw.len, hw.src, hw.prx, hw.obj⟩

theorem region_log (hw : Region E b h σ) (l : List String) : Region E b { h with log := l } σ :=
  ⟨⟨hw.fresh.unset, hw.fresh.inits, hw.fresh.owned, hw.fresh.pos⟩, ⟨hw.inv.owned, hw.inv.ver, hw.inv.own⟩, hw.rx, hw.len, hw.src, hw.prx, hw.obj⟩

theorem untrack_at {α : Type} {m : M P α} {R : α → H P → Prop} (hm : At E b { h with untrack := true } σ (m { h with untrack := true }) R)
    (hR : ∀ a h' u, R a h' → R a { h' with untrack := u }) : At E b h σ (StateExt.untrack m h) R := by
  intro eq
  have h0 := hm eq
  unfold StateExt.untrack
  rw [Prg.exec_bind]
  revert h0
  generalize (m { h with untrack := true }).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  rintro ⟨a1, a2, a3, a4⟩
  have sm : SameRun h { res.mem with untrack := h.untrack } := ⟨a2.rx, a2.run, rfl, a2.owned, a2.ver, a2.nsrc, a2.newOwned⟩
  cases res with
  | ok a h' => exact ⟨region_untrack a1 _, sm, fun _ he => (by cases he), fun _ _ he => by cases he; exact hR _ _ _ (a4 a h' rfl)⟩
  | err x h' => exact ⟨region_untrack a1 _, sm, fun h2 he => a3 h' (by cases he; rfl), fun _ _ he => by cases he⟩

theorem attempt_at {m : M P (LV P)} {R : LV P → H P → Prop} (hm : At E b h σ (m h) R) (hR : ∀ p h', R (.js (.prim p)) h') :
    At E b h σ (attemptM J m h) R := by
  intro eq
  have h0 := hm eq
  unfold attemptM
  rw [Prg.exec_bind]
  revert h0
  generalize (m h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  rintro ⟨a1, a2, a3, a4⟩
  cases res with
  | ok a h' => exact ⟨a1, a2, fun _ he => (by cases he), fun _ _ he => by cases he; exact a4 a h' rfl⟩
  | err x h' => exact ⟨a1, a2, fun _ he => (by cases he), fun _ _ he => by cases he; exact hR _ _⟩

theorem print_at (hw : Region E b h σ) (s : String) : At E b h σ (printM s h) (fun _ _ => True) :=
  .ret (h := h) (h' := { h with log := h.log ++ [s] }) (region_log hw _) ⟨rfl, rfl, rfl, fun _ hs => hs, fun j r hr => ⟨r, hr, rfl⟩, Nat.le_refl _, fun _ hs => .inl hs⟩ trivial

/-- **Soundness of the typing rules**: a typed program keeps the region, its value has the type, and it does not end
  with `state_unsafe_mutation`. -/
theorem typed_at (hE : EnvPlain E) : ∀ (n : Nat) {Γ : List (Nat × Ty)} {t : Tm P} {T : Ty}, Has Γ t T → ∀ {ρ : Rho P} {h : H P} {σ : Nat → SV P},
    Region E b h σ → ETy E b h ρ Γ → At E b h σ (evalT E J loaded n t ρ h) (fun w h' => VTy E b h' w T)
  | 0, _, _, _, _, _, _, _, hw, _ => .rangeError hw
  | n + 1, Γ, t, T, ht, ρ, h, σ, hw, he => by
    have ih := @typed_at hE n
    have js : ∀ {Γ : List (Nat × Ty)} {e : Tm P} {h : H P} {σ : Nat → SV P}, Has Γ e .own → Region E b h σ → ETy E b h ρ Γ → ∀ {β : Type} {f : XJ P → M P β}
        {S : β → H P → Prop}, (∀ v h' σ', Region E b h' σ' → SameRun h h' → OwnV E b h' v → At E b h' σ' (f v h') S) →
        At E b h σ (M.bind (evalT E J loaded n e ρ) (fun v => M.bind (toJs v) f) h) S := by
      intro Γ e h σ ht hw he β f S hf
      refine .bind (ih ht hw he) (fun w h1 σ1 hw1 s1 a1 => .bind (toJs_at hw1 w) (fun v h2 σ2 hw2 s2 ⟨e1, e2⟩ => ?_))
      subst e1; subst e2
      exact hf v h2 σ2 hw2 s1 a1.ownV
    induction ht with
    | sub _ ih' => exact .imp (ih' he) (fun _ _ h1 => VTy.toVal h1)
    | prim p => exact .pure hw (.prim p _)
    | undef => exact .pure hw (.undef _)
    | obj arr => exact .bind (alloc_at hw arr) (fun v h1 σ1 hw1 s1 a1 => .pure hw1 (.own v a1))
    | @fld Γ o k e ho h2 =>
      refine .bind (ih ho hw he) (fun w h1 σ1 hw1 s1 a1 => js h2 hw1 (he.same hw hw1 s1) (fun v h2 σ2 hw2 s2 a2 => ?_))
      refine .bind (R := fun _ (_ : H P) => True) ?_ (fun _ h3 σ3 hw3 s3 _ => .pure hw3 (a1.same hw1 hw3 (s2.trans s3)))
      unfold addFld
      ats
      · exact objSet_at hw2 _ _ a2
      · exact .pure hw2 trivial
    | @var Γ x T hx =>
      obtain ⟨w, h1, h2⟩ := he.find hx
      show At E b h σ (readB (find ρ x) h) _
      rw [h1]; exact readB_at hw h2
    | letv h1 h2 =>
      exact .bind (ih h1 hw he) (fun w h1 σ1 hw1 s1 a1 => ih h2 hw1 (.cons _ _ _ _ _ a1 (he.same hw hw1 s1)))
    | state h1 h2 =>
      exact js h1 hw he (fun v h1 σ1 hw1 s1 a1 => .bind (stateVar_at hw1 _ a1) (fun s h3 σ3 hw3 s3 a3 =>
        ih h2 hw3 (.cons _ _ _ _ _ (.refOwn s _ a3) (he.same hw hw3 (s1.trans s3)))))
    | @asg Γ x e hx h1 =>
      refine js h1 hw he (fun v h1 σ1 hw1 s1 a1 => ?_)
      obtain ⟨w, h2, h3⟩ := (he.same hw hw1 s1).find hx
      show At E b h1 σ1 (writeB E (find ρ x) v h1) _
      rw [h2]; exact writeB_at hw1 h3 a1
    | getOwn h1 =>
      refine .bind (ih h1 hw he) (fun w h1 σ1 hw1 s1 a1 => ?_)
      cases a1 with
      | undef => exact .bind (vGet_at hE hw1 _ _) (fun v h2 σ2 hw2 s2 a2 => .pure hw2 (.own v (a2 trivial)))
      | prim p => exact .bind (vGet_at hE hw1 _ _) (fun v h2 σ2 hw2 s2 a2 => .pure hw2 (.own v (a2 trivial)))
      | own v hv => exact .bind (vGet_at hE hw1 _ _) (fun v h2 σ2 hw2 s2 a2 => .pure hw2 (.own v (a2 hv)))
      | _ => exact .pure hw1 (.undef _)
    | getVal h1 =>
      refine .bind (ih h1 hw he) (fun w h1 σ1 hw1 s1 a1 => ?_)
      cases a1 with
      | undef => exact .bind (vGet_at hE hw1 _ _) (fun v h2 σ2 hw2 s2 a2 => .pure hw2 (.js v))
      | prim p => exact .bind (vGet_at hE hw1 _ _) (fun v h2 σ2 hw2 s2 a2 => .pure hw2 (.js v))
      | js v => exact .bind (vGet_at hE hw1 _ _) (fun v h2 σ2 hw2 s2 a2 => .pure hw2 (.js v))
      | _ => exact .pure hw1 (.undef _)
    | getMem h1 hk =>
      refine .bind (ih h1 hw he) (fun w h1 σ1 hw1 s1 a1 => ?_)
      cases w with
      | js v =>
        cases a1 with
        | undef => exact .bind (.pure (R := fun v (_ : H P) => v = .undef) hw1 rfl) (fun v h2 σ2 hw2 s2 a2 => by subst a2; exact .pure hw2 (.undef _))
        | prim p => exact .bind (.pure (R := fun v (_ : H P) => v = .undef) hw1 rfl) (fun v h2 σ2 hw2 s2 a2 => by subst a2; exact .pure hw2 (.undef _))
      | rcd fs =>
        obtain ⟨w, h2, h3⟩ := VTy.member _ a1 hk
        simp only [getP, h2]
        cases w with
        | acc t ρ1 =>
          cases h3 with
          | acc _ _ Γ1 _ h4 h5 => exact ih h5 hw1 h4
        | _ => exact readB_at hw1 h3
      | _ => exact .pure hw1 (.undef _)
    | set h1 h2 =>
      refine .bind (ih h1 hw he) (fun w h1 σ1 hw1 s1 a1 => js h2 hw1 (he.same hw hw1 s1) (fun v h2 σ2 hw2 s2 a2 => ?_))
      have a3 := a1.same hw1 hw2 s2
      cases w with
      | js o => exact .bind (setVal_at hE hw2 a3.ownV _ a2) (fun _ h3 σ3 hw3 s3 _ => .pure hw3 (.own v (hw2.keepV hw3 s3 a2)))
      | rcd => cases a3
      | _ => exact .typeError hw2
    | setCell h1 hk h2 =>
      refine .bind (ih h1 hw he) (fun w h1 σ1 hw1 s1 a1 => js h2 hw1 (he.same hw hw1 s1) (fun v h2 σ2 hw2 s2 a2 => ?_))
      have a3 := a1.same hw1 hw2 s2
      cases w with
      | js o =>
        refine .bind (setVal_at hE hw2 ?_ _ a2) (fun _ h3 σ3 hw3 s3 _ => .pure hw3 (.own v (hw2.keepV hw3 s3 a2)))
        cases a3 <;> trivial
      | rcd fs =>
        obtain ⟨w, h4, h5⟩ := VTy.member _ a3 hk
        simp only [setP, h4]
        exact .bind (writeB_at hw2 h5 a2) (fun _ h3 σ3 hw3 s3 _ => .pure hw3 (.own v (hw2.keepV hw3 s3 a2)))
      | _ => exact .typeError hw2
    | del h1 =>
      refine .bind (ih h1 hw he) (fun w h1 σ1 hw1 s1 a1 => ?_)
      cases w with
      | js o => exact .bind (delVal_at hE hw1 a1.ownV _) (fun _ h3 σ3 hw3 s3 _ => .pure hw3 (.undef _))
      | _ => exact .typeError hw1
    | push h1 h2 =>
      refine .bind (ih h1 hw he) (fun w h1 σ1 hw1 s1 a1 => .bind (ih h2 hw1 (he.same hw hw1 s1)) (fun v h2 σ2 hw2 s2 a2 => ?_))
      refine .bind (toJs_at hw2 w) (fun o h3 σ3 hw3 s3 ⟨e1, e2⟩ => ?_)
      subst e1; subst e2
      refine .bind (toJs_at hw3 v) (fun v h4 σ4 hw4 s4 ⟨e1, e2⟩ => ?_)
      subst e1; subst e2
      exact .bind (pushVal_at hE hw4 (a1.same hw1 hw4 s2).ownV a2.ownV) (fun x h5 σ5 hw5 s5 a5 => .pure hw5 (.own x a5))
    | lam h1 => exact .pure hw (.clo _ _ _ _ _ _ he h1)
    | app h1 h2 =>
      refine .bind (ih h1 hw he) (fun w h1 σ1 hw1 s1 a1 => .bind (ih h2 hw1 (he.same hw hw1 s1)) (fun v h2 σ2 hw2 s2 a2 => ?_))
      cases a1.same hw1 hw2 s2 with
      | clo x t ρ1 Γ1 _ _ h3 h4 => exact ih h4 hw2 (.cons _ _ _ _ _ a2 h3)
      | _ => exact .typeError hw2
    | rnil => exact .pure hw .rnil
    | @rcell Γ r k x l T h1 hx =>
      refine .bind (ih h1 hw he) (fun w h1 σ1 hw1 s1 a1 => ?_)
      obtain ⟨c, h2, h3⟩ := (he.same hw hw1 s1).find hx
      simp only [h2]
      cases c with
      | ref s raw =>
        cases w with
        | rcd fs => exact .pure hw1 (.rcons _ _ _ _ _ h3 a1)
        | _ => exact .typeError hw1
      | _ => exact .typeError hw1
    | rget h1 h2 =>
      refine .bind (ih h1 hw he) (fun w h1 σ1 hw1 s1 a1 => ?_)
      cases w with
      | rcd fs => exact .pure hw1 (.rcons _ _ _ _ _ (.acc _ _ _ _ (he.same hw hw1 s1) h2) a1)
      | _ => exact .typeError hw1
    | rval h1 h2 =>
      refine .bind (ih h1 hw he) (fun w h1 σ1 hw1 s1 a1 => .bind (ih h2 hw1 (he.same hw hw1 s1)) (fun v h2 σ2 hw2 s2 a2 => ?_))
      cases w with
      | rcd fs => exact .pure hw2 (.rcons _ _ _ _ _ a2 (a1.same hw1 hw2 s2))
      | _ => exact .typeError hw2
    | seq h1 h2 => exact .bind (ih h1 hw he) (fun w h1 σ1 hw1 s1 _ => ih h2 hw1 (he.same hw hw1 s1))
    | ite h1 h2 h3 =>
      refine .bind (ih h1 hw he) (fun w h1 σ1 hw1 s1 _ => ?_)
      ats
      · exact ih h2 hw1 (he.same hw hw1 s1)
      · exact ih h3 hw1 (he.same hw hw1 s1)
    | bin h1 h2 =>
      refine .bind (ih h1 hw he) (fun v h1 σ1 hw1 s1 _ => .bind (ih h2 hw1 (he.same hw hw1 s1)) (fun w h2 σ2 hw2 s2 _ => ?_))
      exact .bind (toJs_at hw2 v) (fun v h3 σ3 hw3 s3 _ => .bind (toJs_at hw3 w) (fun w h4 σ4 hw4 s4 _ => .pure hw4 (.prim _ _)))
    | untrack h1 =>
      exact untrack_at (ih h1 (region_untrack hw true) (ETy.mono (h := h) (h' := { h with untrack := true }) (fun v h2 => by cases v <;> exact h2) (fun _ h2 => h2) he))
        (fun a h1 u h2 => VTy.mono (h := h1) (h' := { h1 with untrack := u }) (fun v h3 => by cases v <;> exact h3) (fun _ h3 => h3) h2)
    | attempt h1 => exact attempt_at (ih h1 hw he) (fun p h' => .prim p _)
    | print h1 =>
      exact .bind (ih h1 hw he) (fun v h1 σ1 hw1 s1 _ => .bind (print_at hw1 _) (fun _ h2 σ2 hw2 s2 _ => .pure hw2 (.undef _)))

/-- A run that starts from a memory without inconsistencies starts with a region: it owns nothing yet. -/
theorem region_begin (hf : Fresh h σ) (hv : Versions h) (k : RK) : Region E h.objs.length (beginRun k h) σ :=
  ⟨⟨hf.unset, hf.inits, fun _ hs => absurd hs List.not_mem_nil, hf.pos⟩, ownInv_begin hv k, rfl, Nat.le_refl _, fun _ hs => absurd hs List.not_mem_nil,
    fun i r hr hb => absurd (show r.born = newRun h from hb) (Nat.ne_of_lt (born_lt_newRun (h := h) hr)),
    fun j arr props len hj ho => absurd (lt_of_getElem?_some ho) (Nat.not_lt.mpr hj)⟩

/-- The bindings that exist before the evaluation: the program reads them (`val`), whether they are state or not. -/
def outer (ρ : Rho P) : List (Nat × Ty) := ρ.map (fun q => (q.1, .val))

/-- The bindings hold values or state variables, not functions or objects with accessors. -/
def Values (ρ : Rho P) : Prop := ∀ q ∈ ρ, (∃ v, q.2 = .js v) ∨ ∃ s raw, q.2 = .ref s raw

theorem outer_ty : ∀ {ρ : Rho P}, Values ρ → ETy E b h ρ (outer ρ)
  | [], _ => .nil
  | (x, w) :: ρ, hρ => by
    refine .cons _ _ _ _ _ ?_ (outer_ty (fun q hq => hρ q (List.mem_cons_of_mem _ hq)))
    rcases hρ (x, w) List.mem_cons_self with ⟨v, h1⟩ | ⟨s, raw, h1⟩ <;> (simp only at h1; subst h1)
    · exact .js v
    · exact .ref s raw

/-- **A program that writes only the state that it creates never throws `state_unsafe_mutation`** (req
  state.unsafe-mutation.local): in a derived, a block effect, any reaction (`k`), in every memory, for every value
  of the state that it reads, at any depth of its local objects and arrays, also through local functions,
  getters and state fields. -/
theorem local_ok (hE : EnvPlain E) (n : Nat) {t : Tm P} {ρ : Rho P} (hρ : Values ρ) {T : Ty} (ht : Has (outer ρ) t T) (k : RK)
    (hf : Fresh h σ) (hv : Versions h) (eq : Nat → SV P → SV P → Bool) :
    NotUnsafe ((evalT E J loaded n t ρ (beginRun k h)).exec eq σ).1 :=
  (typed_at hE n ht (region_begin hf hv k) (outer_ty hρ) eq).2.2.1

end sound

end SvelteReactivity.Pkg04State06
