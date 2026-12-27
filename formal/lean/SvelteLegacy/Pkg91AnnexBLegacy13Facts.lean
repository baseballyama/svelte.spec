/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-13): what each entry of a program writes, reads and
  logs, for every program.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy13Tree

namespace SvelteLegacy.Pkg91AnnexBLegacy13

open SvelteLegacy.LegacyFull (jsSet)
open Pkg91AnnexBLegacy07 (Val O seq)

/-! ## Entries of the system -/

variable {p : Prog} {e : Nat} {l : Lab}

theorem sys_lt (h : (p.entries .client)[e]? = some l) : e < (sysOf p).n :=
  (List.getElem?_eq_some_iff.mp h).1

theorem sys_label (h : e < (sysOf p).n) : ∃ l, (p.entries .client)[e]? = some l :=
  ⟨_, List.getElem?_eq_getElem h⟩

theorem sys_user (h : (p.entries .client)[e]? = some l) : (sysOf p).user e = l.role.isUser := by
  simp [sysOf, h]

theorem sys_once (h : (p.entries .client)[e]? = some l) : (sysOf p).once e = (l.role == .script) := by
  simp [sysOf, h]

theorem sys_reads (h : (p.entries .client)[e]? = some l) (env : E) :
    (sysOf p).reads e env = readsL p .client l env := by simp [sysOf, h]

theorem sys_body (h : (p.entries .client)[e]? = some l) (env : E) :
    (sysOf p).body e env = bodyT p l env := by simp [sysOf, h]

theorem sys_body_none (h : ¬ e < (sysOf p).n) (env : E) : (sysOf p).body e env = [] := by
  have : (p.entries .client)[e]? = none := List.getElem?_eq_none (Nat.not_lt.mp h)
  simp [sysOf, this]

/-! ## Sequences of writes -/

theorem mem_seqW {w : Src × Cell} : ∀ {fs : List (E → W)} {env : E}, w ∈ seqW fs env →
    ∃ f ∈ fs, ∃ env', w ∈ f env'
  | [], _, h => by cases h
  | f :: fs, env, h => by
    simp only [seqW, List.mem_append] at h
    rcases h with h | h
    · exact ⟨f, List.mem_cons_self, env, h⟩
    · obtain ⟨g, hg, env', h⟩ := mem_seqW h
      exact ⟨g, List.mem_cons_of_mem _ hg, env', h⟩

/-- An invariant of the values that each step keeps. -/
theorem seqW_inv (Q : E → Prop) : ∀ {fs : List (E → W)} {env : E},
    (∀ f ∈ fs, ∀ env, Q env → Q (applyW env (f env))) → Q env → Q (applyW env (seqW fs env))
  | [], _, _, h => h
  | f :: fs, env, hf, h => by
    simp only [seqW, applyW_append]
    exact seqW_inv Q (fun g hg => hf g (List.mem_cons_of_mem _ hg)) (hf f List.mem_cons_self _ h)

theorem seqW_some {s : Src} : ∀ {fs : List (E → W)} {env : E},
    (∃ f ∈ fs, ∀ env, (applyW env (f env) s).isSome) → (applyW env (seqW fs env) s).isSome
  | [], _, h => by obtain ⟨_, h, _⟩ := h; cases h
  | f :: fs, env, ⟨g, hg, h⟩ => by
    simp only [seqW, applyW_append]
    rcases List.mem_cons.mp hg with rfl | hg
    · exact applyW_some (h _)
    · exact seqW_some ⟨g, hg, h⟩

/-! ## The location of a variable -/

theorem src_cases (p : Prog) (i : Nat) (x : String) :
    (src p i x = .prop i x ∧ (p.comp i).props.contains x = true ∧ sig p i x = [.prop i x]) ∨
    (src p i x = .var i x ∧ (p.comp i).props.contains x = false ∧ reactive p i x = true ∧
      sig p i x = [.var i x]) ∨
    (src p i x = .raw i x ∧ (p.comp i).props.contains x = false ∧ reactive p i x = false ∧ sig p i x = []) := by
  unfold src sig
  cases h : (p.comp i).props.contains x
  · cases h2 : reactive p i x
    · exact Or.inr (Or.inr ⟨by simp, rfl, rfl, by simp⟩)
    · exact Or.inr (Or.inl ⟨by simp, rfl, rfl, by simp⟩)
  · exact Or.inl ⟨by simp, rfl, by simp⟩

/-- The variables that a component declares, except imports. -/
def Comp.declares (c : Comp) (x : String) : Bool := c.lets.contains x || c.props.contains x || c.implicit x

/-- **A variable of the template that some code assigns is reactive** (sec-islegacystate step 3): so a
    variable that is not reactive never changes once the script has run, if the template shows it. -/
theorem reactive_of_updated {i : Nat} {x : String} (hd : (p.comp i).declares x = true)
    (hu : (p.comp i).updated x = true) (ht : p.inTemplate i x = true) : src p i x ≠ .raw i x := by
  intro h
  rcases src_cases p i x with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, h3, _⟩
  · rw [h1] at h; cases h
  · rw [h1] at h; cases h
  · simp only [Comp.declares, Bool.or_eq_true, h2, Bool.false_eq_true, or_false] at hd
    simp only [reactive, Bool.or_eq_false_iff] at h3
    rcases hd with hd | hd
    · simp only [isLegacyState, hd, h2, hu, ht, Bool.not_false, Bool.true_or, Bool.and_self] at h3
      exact absurd h3.1.1 (by decide)
    · rw [h3.1.2] at hd; cases hd

/-! ## What is written -/

theorem mem_regs {sd : Side} {c : Comp} {cb : CB} :
    (cb ∈ (regs sd c).before → Item.before cb ∈ c.script) ∧ (cb ∈ (regs sd c).after → Item.after cb ∈ c.script) ∧
      (cb ∈ (regs sd c).mount → Item.mount cb ∈ c.script) := by
  have : ∀ (its : List Item) (r : Regs), let r' := its.foldl (register sd) r
      (cb ∈ r'.before → cb ∈ r.before ∨ Item.before cb ∈ its) ∧
      (cb ∈ r'.after → cb ∈ r.after ∨ Item.after cb ∈ its) ∧
      (cb ∈ r'.mount → cb ∈ r.mount ∨ Item.mount cb ∈ its) := by
    intro its
    induction its with
    | nil => intro r; exact ⟨Or.inl, Or.inl, Or.inl⟩
    | cons it its ih =>
      intro r
      obtain ⟨h1, h2, h3⟩ := ih (register sd r it)
      simp only [List.foldl_cons, List.mem_cons]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rcases h1 h with h | h
        · cases sd <;> cases it <;> simp_all [register]
          rcases h with h | h <;> simp [h]
        · exact Or.inr (Or.inr h)
      · rcases h2 h with h | h
        · cases sd <;> cases it <;> simp_all [register]
          rcases h with h | h <;> simp [h]
        · exact Or.inr (Or.inr h)
      · rcases h3 h with h | h
        · cases sd <;> cases it <;> simp_all [register]
          rcases h with h | h <;> simp [h]
        · exact Or.inr (Or.inr h)
  obtain ⟨h1, h2, h3⟩ := this c.script ⟨[], [], []⟩
  exact ⟨fun h => (h1 h).resolve_left (by simp), fun h => (h2 h).resolve_left (by simp),
    fun h => (h3 h).resolve_left (by simp)⟩

theorem cb_fnStmts {c : Comp} {cb : CB} {it : Item} (h : it ∈ c.script) (hc : it.cb? = some cb) {s : Stmt}
    (hs : s ∈ cb.body) : s ∈ c.fnStmts := by
  simp only [Comp.fnStmts, List.mem_append, List.mem_flatMap, List.mem_filterMap]
  exact Or.inr ⟨cb, ⟨it, h, hc⟩, hs⟩

/-- Whether the component assigns `x`. -/
def Comp.assigned (c : Comp) (x : String) : Bool := c.fnStmts.any (·.assigns x) || c.stmts.any (·.1 == x)

theorem assigned_updated {c : Comp} {x : String} (h : c.assigned x = true) : c.updated x = true := by
  simp only [Comp.assigned, Comp.updated, Bool.or_eq_true, List.any_eq_true] at h ⊢
  exact h.imp (fun ⟨s, h1, h2⟩ => ⟨s, h1, Or.inl h2⟩) id

/-- The locations that a statement of instance `i` writes. -/
inductive StmtTgt (p : Prog) (i : Nat) (s : Stmt) : Src → Prop where
  | set (x : String) : s.assigns x = true → StmtTgt p i s (src p i x)
  | inval (x : String) : s.mutates x = true → (∀ j y, src p i x ≠ .raw j y) → StmtTgt p i s (src p i x)
  | field (r : Nat) (k : String) : StmtTgt p i s (.field r k)
  | store (t : String) : StmtTgt p i s (.store t)
  | sub (j : Nat) (t : String) : StmtTgt p i s (.sub j t)

theorem assignW_fst {i : Nat} {x : String} {v : Val} {env : E} {w : Src × Cell} (h : w ∈ assignW p i x v env) :
    w.1 = src p i x := by
  unfold assignW at h
  split at h <;> simp only [List.mem_singleton] at h <;> subst h
  · rename_i hs; exact hs.symm
  · rfl

theorem invalidateW_fst {i : Nat} {x : String} {env : E} {w : Src × Cell} (h : w ∈ invalidateW p i x env) :
    w.1 = src p i x ∧ ∀ j y, src p i x ≠ .raw j y := by
  unfold invalidateW at h
  split at h
  · cases h
  · rename_i hs
    simp only [List.mem_singleton] at h; subst h; exact ⟨rfl, hs⟩

theorem stmtW_tgt {i : Nat} {s : Stmt} {env : E} {w : Src × Cell} (h : w ∈ stmtW p i s env) :
    StmtTgt p i s w.1 := by
  cases s with
  | set x e =>
    rw [assignW_fst h]; exact .set x (by simp [Stmt.assigns])
  | «mut» x k e =>
    simp only [stmtW] at h
    split at h
    · obtain ⟨f, hf, env', h⟩ := mem_seqW h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · simp only [fieldW, List.mem_singleton] at h; subst h; exact .field _ _
      · rw [(invalidateW_fst h).1]; exact .inval x (by simp [Stmt.mutates]) (invalidateW_fst h).2
    · cases h
  | setStore t e =>
    simp only [stmtW, storeW, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨j, _, h⟩
    · exact .store _
    · split at h
      · simp only [List.mem_singleton] at h; subst h; exact .sub _ _
      · cases h
  | setField r k e =>
    simp only [stmtW, fieldW, List.mem_singleton] at h; subst h; exact .field _ _

theorem mem_callsW {i : Nat} {k : Kind} {f : E → W} : ∀ {n : Nat} {cbs : List CB}, f ∈ callsW p i k n cbs →
    (∃ c, f = logW c) ∨ ∃ cb ∈ cbs, ∃ s ∈ cb.body, f = stmtW p i s
  | _, [], h => by cases h
  | n, cb :: cbs, h => by
    simp only [callsW, List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with rfl | ⟨s, hs, rfl⟩ | h
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨cb, List.mem_cons_self, s, hs, rfl⟩
    · exact (mem_callsW h).imp id fun ⟨cb, h1, h2⟩ => ⟨cb, List.mem_cons_of_mem _ h1, h2⟩

/-- The list of callbacks that an entry calls. -/
def cbsOf (p : Prog) (sd : Side) (l : Lab) : List CB :=
  match l.role with
  | .before => (regs sd (p.comp l.i)).before
  | .mount => (regs sd (p.comp l.i)).mount
  | .after => (regs sd (p.comp l.i)).after
  | _ => []

/-- The locations that an entry writes. -/
inductive Target (p : Prog) (sd : Side) (l : Lab) : Src → Prop where
  | log : (l.role = .script ∨ cbsOf p sd l ≠ []) → Target p sd l .log
  | prop (k : Nat) (x : String) : l.role = .prop k → Target p sd l (.prop l.i x)
  | ver : l.role = .ver → Target p sd l (.ver l.i)
  | prev : l.role = .ver → Target p sd l (.prev l.i)
  | decl (x : String) : l.role = .script → Target p sd l (src p l.i x)
  | impl (x : String) : l.role = .script → Target p sd l (.var l.i x)
  | sub (s : String) : (l.role = .script ∨ (∃ k, l.role = .stmt k) ∨ l.role = .tmpl) →
      Target p sd l (.sub l.i s)
  | stmt (k : Nat) (x : String) : l.role = .stmt k → (p.comp l.i).assigned x = true →
      Target p sd l (src p l.i x)
  | dom : l.role = .tmpl → Target p sd l (.dom l.i)
  | call (cb : CB) (s : Stmt) (t : Src) : cb ∈ cbsOf p sd l → s ∈ cb.body → s ∈ (p.comp l.i).fnStmts →
      StmtTgt p l.i s t → Target p sd l t

theorem teSubW_fst {i : Nat} {te : TE} {env : E} {w : Src × Cell} (h : w ∈ teSubW i te env) :
    ∃ s ∈ te.subs, w.1 = .sub i s := by
  cases te with
  | expr e => cases h
  | sub s =>
    simp only [teSubW, subW] at h
    split at h
    · cases h
    · simp only [List.mem_singleton] at h; subst h; exact ⟨s, by simp [TE.subs], rfl⟩

theorem calls_target {sd : Side} {k : Kind} {cbs : List CB} {n : Nat} {env : E} {w : Src × Cell}
    (hc : cbsOf p sd l = cbs) (hm : ∀ cb ∈ cbs, ∀ s ∈ cb.body, s ∈ (p.comp l.i).fnStmts)
    (h : w ∈ seqW (callsW p l.i k n cbs) env) : Target p sd l w.1 := by
  obtain ⟨f, hf, env', h⟩ := mem_seqW h
  rcases mem_callsW hf with ⟨c, rfl⟩ | ⟨cb, h1, s, h2, rfl⟩
  · simp only [logW, List.mem_singleton] at h
    subst h
    refine .log (Or.inr ?_)
    rw [hc]
    rintro rfl
    cases hf
  · exact .call cb s _ (hc ▸ h1) h2 (hm cb h1 s h2) (stmtW_tgt h)

/-- **What an entry writes**. -/
theorem body_target {sd : Side} {env : E} {w : Src × Cell} (h : w ∈ bodyL p sd l env) : Target p sd l w.1 := by
  unfold bodyL at h
  split at h
  · rename_i k hr
    split at h
    · simp only [propW, List.mem_singleton] at h; subst h; exact .prop k _ hr
    · cases h
  · rename_i hr
    unfold verW at h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact .prev hr
      · exact .ver hr
    · cases h
  · rename_i hr
    obtain ⟨f, hf, env', h⟩ := mem_seqW h
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hf
    rcases hf with rfl | ⟨y, _, rfl⟩ | ⟨it, _, rfl⟩
    · simp only [logW, List.mem_singleton] at h; subst h; exact .log (Or.inl hr)
    · simp only [implicitW, List.mem_singleton] at h; subst h; exact .impl y hr
    · cases it with
      | letD x te =>
        obtain ⟨f, hf, env'', h⟩ := mem_seqW h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · obtain ⟨s, _, h⟩ := teSubW_fst h; rw [h]; exact .sub s (Or.inl hr)
        · simp only [declW, List.mem_singleton] at h; subst h; exact .decl x hr
      | imp x r => simp only [itemW, List.mem_singleton] at h; subst h; exact .decl x hr
      | before _ => cases h
      | after _ => cases h
      | mount _ => cases h
  · rename_i k hr
    dsimp only at h
    split at h
    · rename_i x te hk
      obtain ⟨f, hf, env', h⟩ := mem_seqW h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · obtain ⟨s, _, h⟩ := teSubW_fst h; rw [h]; exact .sub s (Or.inr (Or.inl ⟨k, hr⟩))
      · rw [assignW_fst h]
        refine .stmt k x hr ?_
        simp only [Comp.assigned, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨_, List.mem_of_getElem? hk, by simp⟩
    · cases h
  · rename_i hr
    exact calls_target (by simp [cbsOf, hr]) (fun cb h1 s h2 => cb_fnStmts (mem_regs.1 h1) rfl h2) h
  · rename_i hr
    obtain ⟨f, hf, env', h⟩ := mem_seqW h
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf
    rcases hf with ⟨te, _, rfl⟩ | rfl
    · obtain ⟨s, _, h⟩ := teSubW_fst h; rw [h]; exact .sub s (Or.inr (Or.inr hr))
    · simp only [domW, List.mem_singleton] at h; subst h; exact .dom hr
  · rename_i hr
    exact calls_target (by simp [cbsOf, hr]) (fun cb h1 s h2 => cb_fnStmts (mem_regs.2.2 h1) rfl h2) h
  · rename_i hr
    exact calls_target (by simp [cbsOf, hr]) (fun cb h1 s h2 => cb_fnStmts (mem_regs.2.1 h1) rfl h2) h

theorem src_eq_raw {i j : Nat} {x y : String} (h : src p i x = .raw j y) : i = j ∧ x = y := by
  rcases src_cases p i x with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at h <;> cases h
  exact ⟨rfl, rfl⟩

theorem src_eq_var {i j : Nat} {x y : String} (h : src p i x = .var j y) : i = j ∧ x = y := by
  rcases src_cases p i x with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at h <;> cases h
  exact ⟨rfl, rfl⟩

/-- Only the script of an instance and code that assigns `x` write a variable that is not reactive. -/
theorem Target.raw {sd : Side} {i : Nat} {x : String} (h : Target p sd l (.raw i x)) :
    l.i = i ∧ src p i x = .raw i x ∧ (l.role = .script ∨ (p.comp i).assigned x = true) := by
  generalize hs : Src.raw i x = s at h
  cases h with
  | decl y hr =>
    obtain ⟨rfl, rfl⟩ := src_eq_raw hs.symm; exact ⟨rfl, hs ▸ hs.symm, Or.inl hr⟩
  | stmt k y hr hu =>
    obtain ⟨rfl, rfl⟩ := src_eq_raw hs.symm; exact ⟨rfl, hs ▸ hs.symm, Or.inr hu⟩
  | call cb s _ h1 h2 h3 h4 =>
    generalize ht : s = t at h4
    subst hs
    generalize hs : Src.raw i x = t at h4
    cases h4 with
    | set y hy =>
      obtain ⟨rfl, rfl⟩ := src_eq_raw hs.symm
      refine ⟨rfl, hs ▸ hs.symm, Or.inr ?_⟩
      simp only [Comp.assigned, Bool.or_eq_true, List.any_eq_true]
      exact Or.inl ⟨s, h3, ht ▸ hy⟩
    | inval y _ hn => exact absurd hs.symm (hn _ _)
    | _ => cases hs
  | _ => cases hs

theorem src_ne {i : Nat} {x : String} : (∀ j, src p i x ≠ .dom j) ∧ (∀ j, src p i x ≠ .ver j) ∧
    (∀ j, src p i x ≠ .prev j) ∧ src p i x ≠ .log ∧ (∀ j s, src p i x ≠ .sub j s) := by
  rcases src_cases p i x with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> simp

theorem StmtTgt.ne {i : Nat} {s : Stmt} {t : Src} (h : StmtTgt p i s t) : (∀ j, t ≠ .dom j) ∧
    (∀ j, t ≠ .ver j) ∧ (∀ j, t ≠ .prev j) ∧ t ≠ .log := by
  cases h with
  | set x _ => exact ⟨src_ne.1, src_ne.2.1, src_ne.2.2.1, src_ne.2.2.2.1⟩
  | inval x _ _ => exact ⟨src_ne.1, src_ne.2.1, src_ne.2.2.1, src_ne.2.2.2.1⟩
  | _ => simp

/-- Only the template effect of an instance writes what it shows. -/
theorem Target.dom_role {sd : Side} {i : Nat} (h : Target p sd l (.dom i)) : l.i = i ∧ l.role = .tmpl := by
  generalize hs : Src.dom i = s at h
  cases h with
  | dom hr => cases hs; exact ⟨rfl, hr⟩
  | decl y _ => exact absurd hs.symm (src_ne.1 i)
  | stmt _ y _ _ => exact absurd hs.symm (src_ne.1 i)
  | call _ _ _ _ _ _ h4 => exact absurd hs.symm (h4.ne.1 i)
  | _ => cases hs

/-- Only the entry of the version writes the version and the previous props. -/
theorem Target.ver_role {sd : Side} {i : Nat} (h : Target p sd l (.ver i)) : l.i = i ∧ l.role = .ver := by
  generalize hs : Src.ver i = s at h
  cases h with
  | ver hr => cases hs; exact ⟨rfl, hr⟩
  | decl y _ => exact absurd hs.symm (src_ne.2.1 i)
  | stmt _ y _ _ => exact absurd hs.symm (src_ne.2.1 i)
  | call _ _ _ _ _ _ h4 => exact absurd hs.symm (h4.ne.2.1 i)
  | _ => cases hs

theorem Target.prev_role {sd : Side} {i : Nat} (h : Target p sd l (.prev i)) : l.i = i ∧ l.role = .ver := by
  generalize hs : Src.prev i = s at h
  cases h with
  | prev hr => cases hs; exact ⟨rfl, hr⟩
  | decl y _ => exact absurd hs.symm (src_ne.2.2.1 i)
  | stmt _ y _ _ => exact absurd hs.symm (src_ne.2.2.1 i)
  | call _ _ _ _ _ _ h4 => exact absurd hs.symm (h4.ne.2.2.1 i)
  | _ => cases hs

/-! ## What is read -/

/-- The locations that are signals: a read of them in an effect is a dependency. -/
def Src.isSignal : Src → Bool
  | .var _ _ | .prop _ _ | .sub _ _ | .field _ _ | .ver _ => true
  | _ => false

theorem sig_signal {i : Nat} {x : String} {s : Src} (h : s ∈ sig p i x) : s.isSignal = true := by
  rcases src_cases p i x with ⟨_, _, h1⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ <;> rw [h1] at h <;>
    simp only [List.mem_singleton, List.not_mem_nil] at h <;> subst h <;> rfl

theorem deep_signal {env : E} {s : Src} : ∀ {f r}, s ∈ deep p env f r → ∃ r k, s = .field r k
  | 0, _, h => by cases h
  | f + 1, r, h => by
    simp only [deep, List.mem_flatMap, List.mem_cons] at h
    obtain ⟨k, _, rfl | h⟩ := h
    · exact ⟨r, k, rfl⟩
    · split at h
      · exact deep_signal h
      · cases h

theorem nestedProxy_signal {env : E} {s : Src} {v : Val} (h : s ∈ nestedProxy p env v) : ∃ r k, s = .field r k := by
  unfold nestedProxy at h
  split at h
  · split at h
    · exact deep_signal h
    · cases h
  · cases h

theorem nested_signal {env : E} {s : Src} {v : Val} (h : s ∈ nested p env v) : ∃ r k, s = .field r k := by
  unfold nested at h
  split at h
  · split at h
    · exact deep_signal h
    · simp only [List.mem_flatMap] at h
      obtain ⟨_, _, h⟩ := h; exact nestedProxy_signal h
  · cases h

/-- The signals of a template expression: those of its variables, and nested state. -/
theorem mem_sigT {i : Nat} {env : E} {e : Expr} {s : Src} (h : s ∈ sigT p i env e) :
    (∃ x ∈ e.refs, s ∈ sig p i x) ∨ ∃ r k, s = .field r k := by
  simp only [sigT, List.mem_flatMap, List.mem_append] at h
  obtain ⟨x, hx, h | h⟩ := h
  · exact Or.inl ⟨x, hx, h⟩
  · split at h
    · exact Or.inr (nested_signal h)
    · cases h

theorem sigT_mem {i : Nat} {env : E} {e : Expr} {x : String} (hx : x ∈ e.refs) {s : Src} (hs : s ∈ sig p i x) :
    s ∈ sigT p i env e := by
  simp only [sigT, List.mem_flatMap, List.mem_append]
  exact ⟨x, hx, Or.inl hs⟩

theorem sigC_signal {i : Nat} {env : E} {s : Src} : ∀ {e : Expr}, s ∈ sigC p i env e → s.isSignal = true
  | .lit _, h => by cases h
  | .var x, h => sig_signal h
  | .mem x k, h => by
    simp only [sigC, List.mem_append] at h
    rcases h with h | h
    · exact sig_signal h
    · split at h
      · split at h
        · simp only [List.mem_singleton] at h; subst h; rfl
        · cases h
      · cases h
  | .add a b, h => (List.mem_append.mp h).elim sigC_signal sigC_signal
  | .min a b, h => (List.mem_append.mp h).elim sigC_signal sigC_signal

theorem sigT_signal {i : Nat} {env : E} {e : Expr} {s : Src} (h : s ∈ sigT p i env e) : s.isSignal = true := by
  rcases mem_sigT h with ⟨_, _, h⟩ | ⟨_, _, rfl⟩
  · exact sig_signal h
  · rfl

theorem cbReads_signal {i : Nat} {env : E} {cb : CB} {s : Src} (h : s ∈ cbReads p i env cb) : s.isSignal = true := by
  simp only [cbReads, List.mem_append, List.mem_flatMap] at h
  rcases h with ⟨x, _, h⟩ | ⟨st, _, h⟩
  · exact sig_signal h
  · cases st with
    | «mut» x k e =>
      simp only [List.mem_append] at h
      exact h.elim sig_signal sigC_signal
    | _ => exact sigC_signal h

/-- **The update signals, in the words of the clause** (legacy.lifecycle.update-signals,
    sec-legacy-lifecycle-client): the sources that exist for the legacy state, the implicitly declared
    bindings and the store subscriptions of the instance; and for the props the signals that
    ReadNestedState of the props object reads (the signals of the variables in the attributes, and the
    state nested in state proxies), or, in an immutable component, only the version of the props; and the
    deriveds of the declared props, none of which a parent binds in the model. -/
theorem mem_updateSignals {env : E} {s : Src} : s ∈ updateSignals p l env ↔
    (∃ x, ((p.comp l.i).lets.contains x = true ∧ isLegacyState p l.i x = true ∨
        (p.comp l.i).implicit x = true) ∧ s = .var l.i x ∧ (env s).isSome) ∨
    (∃ t ∈ (p.comp l.i).subs, s = .sub l.i t ∧ (env s).isSome) ∨
    ((p.comp l.i).immutable = true ∧ s = .ver l.i) ∨
    ((p.comp l.i).immutable = false ∧ ∃ a ∈ argsAt p l,
      s ∈ sigT p a.1 env a.2 ∨ s ∈ nestedProxy p env (evalE p a.1 env a.2)) ∨
    (∃ x, (p.comp l.i).props.contains x = true ∧ s = .prop l.i x) := by
  have hn : ∀ x, x ∈ stateNames p l.i ↔ ((p.comp l.i).lets.contains x = true ∧ isLegacyState p l.i x = true ∨
      (p.comp l.i).implicit x = true) := by
    intro x
    simp only [stateNames, List.mem_append, List.mem_filter, List.contains_iff_mem]
    refine or_congr Iff.rfl ⟨And.right, fun h => ⟨?_, h⟩⟩
    simp only [Comp.implicit, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨a, ha, rfl⟩, _⟩, _⟩, _⟩ := h
    exact List.mem_map_of_mem ha
  simp only [updateSignals, List.mem_append, List.mem_filter, List.mem_map, hn]
  constructor
  · rintro (⟨⟨x, h, rfl⟩ | ⟨t, h, rfl⟩, hs⟩ | h | ⟨x, h, rfl⟩)
    · exact Or.inl ⟨x, h, rfl, hs⟩
    · exact Or.inr (Or.inl ⟨t, h, rfl, hs⟩)
    · cases him : (p.comp l.i).immutable
      · simp only [him, Bool.false_eq_true, ↓reduceIte, propSignals, List.mem_flatMap, List.mem_append] at h
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))
      · simp only [him, ↓reduceIte, List.mem_singleton] at h
        exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, List.contains_iff_mem.mpr h, rfl⟩)))
  · rintro (⟨x, h, rfl, hs⟩ | ⟨t, h, rfl, hs⟩ | ⟨him, rfl⟩ | ⟨him, h⟩ | ⟨x, h, rfl⟩)
    · exact Or.inl ⟨Or.inl ⟨x, h, rfl⟩, hs⟩
    · exact Or.inl ⟨Or.inr ⟨t, h, rfl⟩, hs⟩
    · exact Or.inr (Or.inl (by simp [him]))
    · exact Or.inr (Or.inl (by simpa [him, propSignals, List.mem_flatMap] using h))
    · exact Or.inr (Or.inr ⟨x, List.contains_iff_mem.mp h, rfl⟩)

theorem updateSignals_signal {env : E} {s : Src} (h : s ∈ updateSignals p l env) : s.isSignal = true := by
  rcases mem_updateSignals.mp h with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl⟩ | ⟨_, a, _, h | h⟩ | ⟨_, _, rfl⟩
  · rfl
  · rfl
  · rfl
  · exact sigT_signal h
  · obtain ⟨_, _, rfl⟩ := nestedProxy_signal h; rfl
  · rfl

/-- **An entry reads only signals**: never a variable that is not reactive. -/
theorem reads_signal {sd : Side} {env : E} {s : Src} (h : s ∈ readsL p sd l env) : s.isSignal = true := by
  unfold readsL at h
  split at h
  · cases h
  · cases h
  · cases h
  · split at h
    · simp only [sigR, List.mem_flatMap, List.mem_append] at h
      obtain ⟨x, _, h | h⟩ := h
      · exact sig_signal h
      · split at h
        · obtain ⟨_, _, rfl⟩ := nested_signal h; rfl
        · cases h
    · simp only [List.mem_singleton] at h; subst h; rfl
    · cases h
  · simp only [List.mem_append, List.mem_flatMap] at h
    rcases h with h | ⟨_, _, h⟩
    · exact updateSignals_signal h
    · exact cbReads_signal h
  · simp only [List.mem_flatMap] at h
    obtain ⟨te, _, h⟩ := h
    cases te with
    | expr e => exact sigT_signal h
    | sub t => simp only [List.mem_singleton] at h; subst h; rfl
  · cases h
  · simp only [List.mem_append, List.mem_flatMap] at h
    rcases h with h | ⟨_, _, h⟩
    · exact updateSignals_signal h
    · exact cbReads_signal h

/-! ## Values -/

/-- The value of an expression without members depends only on the values of its variables. -/
theorem evalE_congr {i : Nat} {env env' : E} : ∀ {e : Expr}, e.hasMem = false →
    (∀ x ∈ e.refs, valOf env (src p i x) = valOf env' (src p i x)) → evalE p i env e = evalE p i env' e
  | .lit _, _, _ => rfl
  | .var x, _, h => h x (by simp [Expr.refs])
  | .mem _ _, h, _ => by simp [Expr.hasMem] at h
  | .add a b, hm, h => by
    simp only [Expr.hasMem, Bool.or_eq_false_iff] at hm
    simp only [evalE, evalE_congr hm.1 fun x hx => h x (by simp [Expr.refs, hx]),
      evalE_congr hm.2 fun x hx => h x (by simp [Expr.refs, hx])]
  | .min a b, hm, h => by
    simp only [Expr.hasMem, Bool.or_eq_false_iff] at hm
    simp only [evalE, evalE_congr hm.1 fun x hx => h x (by simp [Expr.refs, hx]),
      evalE_congr hm.2 fun x hx => h x (by simp [Expr.refs, hx])]

theorem valOf_congr {env env' : E} {s : Src} (h : env s = env' s) : valOf env s = valOf env' s := by
  unfold valOf; rw [h]

/-! ## Logs -/

/-- The identity of a call: instance, list and number. -/
def Call.tag (c : Call) : Nat × Kind × Nat := (c.inst, c.kind, c.fn)

/-- The identities of the calls logged so far. -/
def tagsOf (env : E) : List (Nat × Kind × Nat) := (logOf env).map Call.tag

/-- The calls of `m` callbacks of a list, in order, from number `n`. -/
def cbTags (i : Nat) (k : Kind) (n m : Nat) : List (Nat × Kind × Nat) := (List.range' n m).map fun f => (i, k, f)

/-- The calls that a run of an entry makes. -/
def entryTags (p : Prog) (sd : Side) (l : Lab) : List (Nat × Kind × Nat) :=
  match l.role with
  | .script => [(l.i, .script, 0)]
  | .before => cbTags l.i .before 0 (regs sd (p.comp l.i)).before.length
  | .mount => cbTags l.i .mount 0 (regs sd (p.comp l.i)).mount.length
  | .after => cbTags l.i .after 0 (regs sd (p.comp l.i)).after.length
  | _ => []

theorem tags_keep {env : E} {ws : W} (h : ∀ w ∈ ws, w.1 ≠ .log) : tagsOf (applyW env ws) = tagsOf env := by
  unfold tagsOf logOf; rw [applyW_keep h]

theorem tags_log (c : E → Call) (env : E) : tagsOf (applyW env (logW c env)) = tagsOf env ++ [(c env).tag] := by
  simp [tagsOf, logW, applyW, upd, logOf]

theorem tags_seq_keep {fs : List (E → W)} {env : E} (h : ∀ f ∈ fs, ∀ env, ∀ w ∈ f env, w.1 ≠ .log) :
    tagsOf (applyW env (seqW fs env)) = tagsOf env :=
  seqW_inv (fun e => tagsOf e = tagsOf env) (fun f hf e he => by rw [tags_keep (h f hf e)]; exact he) rfl

theorem seqW_append (env : E) : ∀ (as bs : List (E → W)),
    applyW env (seqW (as ++ bs) env) = applyW (applyW env (seqW as env)) (seqW bs (applyW env (seqW as env)))
  | [], bs => rfl
  | a :: as, bs => by
    simp only [List.cons_append, seqW, applyW_append]
    exact seqW_append _ as bs

theorem tags_calls (i : Nat) (k : Kind) : ∀ (cbs : List CB) (n : Nat) (env : E),
    tagsOf (applyW env (seqW (callsW p i k n cbs) env)) = tagsOf env ++ cbTags i k n cbs.length
  | [], n, env => by simp [callsW, seqW, applyW_nil, cbTags]
  | cb :: cbs, n, env => by
    simp only [callsW, seqW, applyW_append, seqW_append]
    rw [tags_calls i k cbs (n + 1), tags_seq_keep, tags_log]
    · simp [cbTags, callOf, Call.tag, List.range'_succ]
    · intro f hf env w hw
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf
      exact (stmtW_tgt hw).ne.2.2.2

theorem Target.not_log {sd : Side} {s : Src} (h : Target p sd l s) (h1 : l.role ≠ .script) (h2 : cbsOf p sd l = []) :
    s ≠ .log := by
  cases h with
  | log h => exact absurd h (by simp [h1, h2])
  | decl x _ => exact src_ne.2.2.2.1
  | stmt _ x _ _ => exact src_ne.2.2.2.1
  | call _ _ _ h _ _ _ => rw [h2] at h; cases h
  | _ => simp

/-- **A run of an entry logs its calls**: every callback of its list, once, in order. -/
theorem body_tags (sd : Side) (l : Lab) (env : E) :
    tagsOf (applyW env (bodyL p sd l env)) = tagsOf env ++ entryTags p sd l := by
  cases hr : l.role
  case script =>
    simp only [bodyL, hr, entryTags, seqW, applyW_append]
    rw [tags_seq_keep, tags_log]
    · rfl
    · intro f hf env w hw
      simp only [List.mem_append, List.mem_map] at hf
      rcases hf with ⟨y, _, rfl⟩ | ⟨it, _, rfl⟩
      · simp only [implicitW, List.mem_singleton] at hw; subst hw; simp
      · cases it with
        | letD x te =>
          obtain ⟨f, hf, env'', hw⟩ := mem_seqW hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · obtain ⟨s, _, h⟩ := teSubW_fst hw; rw [h]; simp
          · simp only [declW, List.mem_singleton] at hw; subst hw; exact src_ne.2.2.2.1
        | imp x r => simp only [itemW, List.mem_singleton] at hw; subst hw; exact src_ne.2.2.2.1
        | before _ => cases hw
        | after _ => cases hw
        | mount _ => cases hw
  case before => simp only [bodyL, hr, entryTags]; exact tags_calls _ _ _ _ _
  case mount => simp only [bodyL, hr, entryTags]; exact tags_calls _ _ _ _ _
  case after => simp only [bodyL, hr, entryTags]; exact tags_calls _ _ _ _ _
  all_goals
    rw [tags_keep fun w hw => (body_target hw).not_log (by simp [hr]) (by simp [cbsOf, hr])]
    simp [entryTags, hr]

/-! ## Deriveds -/

theorem mem_derLabs {l : Lab} : l ∈ derLabs p ↔ l ∈ p.entries .client ∧ l.role.isDer = true := by
  simp [derLabs]

/-- A derived writes its own value, and the version of the props also the props that it compares with. -/
inductive DerTgt (l : Lab) : Src → Prop where
  | prop (k : Nat) (x : String) : l.role = .prop k → DerTgt l (.prop l.i x)
  | ver : l.role = .ver → DerTgt l (.ver l.i)
  | prev : l.role = .ver → DerTgt l (.prev l.i)

theorem der_tgt {l : Lab} (hd : l.role.isDer = true) {env : E} {w : Src × Cell} (h : w ∈ bodyL p .client l env) :
    DerTgt l w.1 := by
  cases hr : l.role with
  | prop k =>
    simp only [bodyL, hr] at h
    split at h
    · simp only [propW, List.mem_singleton] at h; subst h; exact .prop k _ hr
    · cases h
  | ver =>
    simp only [bodyL, hr, verW] at h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact .prev hr
      · exact .ver hr
    · cases h
  | _ => rw [hr] at hd; cases hd

/-- What the deriveds write. -/
theorem mem_derGo {env0 : E} {w : Src × Cell} : ∀ {ls : List Lab} {ch : List Src} {env : E},
    (∀ l ∈ ls, l.role.isDer = true) → w ∈ derGo p env0 ls ch env →
      ∃ l ∈ ls, (∃ env', w ∈ bodyL p .client l env') ∧ DerTgt l w.1
  | [], _, _, _, h => by cases h
  | l :: ls, ch, env, hd, h => by
    have hd' := fun l' h' => hd l' (List.mem_cons_of_mem _ h')
    unfold derGo at h
    split at h
    · rcases List.mem_append.mp h with h | h
      · exact ⟨l, List.mem_cons_self, ⟨_, h⟩, der_tgt (hd l List.mem_cons_self) h⟩
      · obtain ⟨l', h1, h2⟩ := mem_derGo hd' h; exact ⟨l', List.mem_cons_of_mem _ h1, h2⟩
    · obtain ⟨l', h1, h2⟩ := mem_derGo hd' h; exact ⟨l', List.mem_cons_of_mem _ h1, h2⟩

/-- No derived is computed again if nothing that it read has changed. -/
theorem derGo_nil {env0 : E} : ∀ {ls : List Lab} {ch : List Src} {env : E},
    (∀ s ∈ ch, ∀ l ∈ ls, s ∉ derReads p l env0) → derGo p env0 ls ch env = []
  | [], _, _, _ => rfl
  | l :: ls, ch, env, h => by
    have : trig p env0 ch l = false := by
      unfold trig
      rw [Bool.and_eq_false_iff]; right
      rw [List.any_eq_false]
      intro s hs hc
      exact h s (of_decide_eq_true hc) l List.mem_cons_self hs
    unfold derGo
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    exact derGo_nil fun s hs l' hl' => h s hs l' (List.mem_cons_of_mem _ hl')

/-- A derived reads signals of variables and state nested in proxies. -/
theorem mem_derReads {l : Lab} {env : E} {s : Src} (h : s ∈ derReads p l env) :
    (∃ q x, s ∈ sig p q x) ∨ ∃ r k, s = .field r k := by
  have key : ∀ {q e}, s ∈ sigT p q env e → (∃ q x, s ∈ sig p q x) ∨ ∃ r k, s = .field r k := fun h =>
    (mem_sigT h).imp (fun ⟨x, _, h⟩ => ⟨_, x, h⟩) id
  unfold derReads at h
  split at h
  · split at h
    · exact key h
    · cases h
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h; exact key h
  · cases h

theorem derReads_shape {l : Lab} {env : E} {s : Src} (h : s ∈ derReads p l env) :
    (∃ i x, s = .prop i x) ∨ (∃ i x, s = .var i x) ∨ ∃ r k, s = .field r k := by
  rcases mem_derReads h with ⟨q, x, h⟩ | h
  · rcases src_cases p q x with ⟨_, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ <;> rw [h2] at h <;>
      simp only [List.mem_singleton, List.not_mem_nil] at h
    · exact Or.inl ⟨_, _, h⟩
    · exact Or.inr (Or.inl ⟨_, _, h⟩)
  · exact Or.inr (Or.inr h)

/-- What code writes: its own writes, and those of the deriveds that it causes. -/
theorem mem_total {env : E} {ws : W} {w : Src × Cell} (h : w ∈ total p env ws) :
    w ∈ ws ∨ ∃ l ∈ derLabs p, (∃ env', w ∈ bodyL p .client l env') ∧ DerTgt l w.1 := by
  unfold total at h
  exact (List.mem_append.mp h).imp id (mem_derGo fun l hl => (mem_derLabs.mp hl).2)

/-- Code that changes no variable, prop or property causes no change of a derived. -/
theorem total_eq {env : E} {ws : W} (h : ∀ w ∈ ws, (∀ i x, w.1 ≠ .prop i x) ∧ (∀ i x, w.1 ≠ .var i x) ∧
    ∀ r k, w.1 ≠ .field r k) : total p env ws = ws := by
  unfold total
  rw [derGo_nil, List.append_nil]
  intro s hs l _ hc
  obtain ⟨w, hw, rfl⟩ := changed_mem hs
  obtain ⟨h1, h2, h3⟩ := h w hw
  rcases derReads_shape hc with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact h1 _ _ h
  · exact h2 _ _ h
  · exact h3 _ _ h

theorem changed_total {env : E} {ws : W} {s : Src} (h : s ∈ changed env ws) : s ∈ changed env (total p env ws) := by
  unfold total; rw [changed_append]; exact List.mem_append_left _ h

theorem DerTgt.ne {l : Lab} {s : Src} (h : DerTgt l s) : s ≠ .log ∧ (∀ i x, s ≠ .raw i x) ∧ (∀ i, s ≠ .dom i) ∧
    (∀ i x, s ≠ .var i x) ∧ (∀ i t, s ≠ .sub i t) ∧ (∀ t, s ≠ .store t) ∧ ∀ r k, s ≠ .field r k := by
  cases h <;> simp

/-- What a run of an entry on the client writes. -/
theorem mem_bodyT {l : Lab} {env : E} {w : Src × Cell} (h : w ∈ bodyT p l env) :
    w ∈ bodyL p .client l env ∨ (l.role.isDer = false ∧
      ∃ l' ∈ derLabs p, (∃ env', w ∈ bodyL p .client l' env') ∧ DerTgt l' w.1) := by
  unfold bodyT at h
  cases hd : l.role.isDer
  · rw [hd] at h; exact (mem_total h).imp id fun h => ⟨rfl, h⟩
  · rw [hd] at h; exact Or.inl h

theorem bodyT_some {l : Lab} {env : E} {s : Src} (h : (applyW env (bodyL p .client l env) s).isSome) :
    (applyW env (bodyT p l env) s).isSome := by
  unfold bodyT total
  split
  · exact h
  · rw [applyW_append]; exact applyW_some h

theorem total_keep {env : E} {ws : W} {s : Src} (hn : ∀ l, ¬ DerTgt l s) :
    applyW env (total p env ws) s = applyW env ws s := by
  unfold total
  rw [applyW_append]
  refine applyW_keep fun w hw hc => ?_
  obtain ⟨l, _, _, h⟩ := mem_derGo (fun l hl => (mem_derLabs.mp hl).2) hw
  exact hn l (hc ▸ h)

theorem bodyT_keep {l : Lab} {env : E} {s : Src} (hn : ∀ l, ¬ DerTgt l s) :
    applyW env (bodyT p l env) s = applyW env (bodyL p .client l env) s := by
  unfold bodyT
  split
  · rfl
  · exact total_keep hn

theorem bodyT_tags (l : Lab) (env : E) :
    tagsOf (applyW env (bodyT p l env)) = tagsOf env ++ entryTags p .client l := by
  rw [← body_tags]
  unfold tagsOf logOf
  rw [bodyT_keep fun l h => h.ne.1 rfl]

end SvelteLegacy.Pkg91AnnexBLegacy13
