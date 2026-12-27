/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-16): what the update signals of the props stand for
  (legacy.lifecycle.update-signals, sec-legacy-lifecycle-client). The nested state that ReadNestedState of the
  props reads is every property that is reachable from a state proxy, at any depth; and the derived of a prop
  has, when it is up to date, the value of the attribute of the component element. So the callbacks of an
  immutable component run when the parent passes another value.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy16Reqs
import SvelteLegacy.Pkg91AnnexBLegacy13Immutable

namespace SvelteLegacy.Pkg91AnnexBLegacy16

open SvelteLegacy.LegacyFull (Phase setAt)
open Pkg91AnnexBLegacy07 (Val O seq)
open Pkg91AnnexBLegacy13

variable {p : Prog}

/-! ## Nested state -/

/-- Object `r'` is `r`, or the value of a property of an object that is reachable from `r`. -/
inductive Reach (p : Prog) (env : E) : Nat → Nat → Prop where
  | here (r : Nat) : Reach p env r r
  | prop {r r' r'' : Nat} (k : String) : k ∈ p.keys r → valOf env (.field r k) = .obj r' → Reach p env r' r'' →
      Reach p env r r''

/-- `Reach` with the objects on the way. -/
inductive Path (p : Prog) (env : E) : Nat → List Nat → Nat → Prop where
  | here (r : Nat) : Path p env r [r] r
  | prop {r r' r'' : Nat} {l : List Nat} (k : String) : k ∈ p.keys r → valOf env (.field r k) = .obj r' →
      Path p env r' l r'' → Path p env r (r :: l) r''

theorem path_suffix {env : E} {a b x : Nat} {l : List Nat} (h : Path p env a l b) (hx : x ∈ l) (hn : l.Nodup) :
    ∃ l', Path p env x l' b ∧ l'.Nodup := by
  induction h with
  | here r => rw [List.mem_singleton.mp hx]; exact ⟨_, .here r, hn⟩
  | prop k h1 h2 h3 ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, .prop k h1 h2 h3, hn⟩
    · exact ih hx (List.nodup_cons.mp hn).2

/-- An object that is reachable is reachable without a repetition. -/
theorem reach_path {env : E} {a b : Nat} (h : Reach p env a b) : ∃ l, Path p env a l b ∧ l.Nodup := by
  induction h with
  | here r => exact ⟨_, .here r, by simp⟩
  | @prop r _ _ k h1 h2 _ ih =>
    obtain ⟨l, h3, h4⟩ := ih
    by_cases hr : r ∈ l
    · exact path_suffix h3 hr h4
    · exact ⟨_, .prop k h1 h2 h3, List.nodup_cons.mpr ⟨hr, h4⟩⟩

theorem keys_lt {r : Nat} {k : String} (h : k ∈ p.keys r) : r < p.objs.length := by
  refine Nat.lt_of_not_le fun hc => ?_
  have h0 : p.objs[r]? = none := List.getElem?_eq_none hc
  unfold Pkg91AnnexBLegacy13.Prog.keys at h
  rw [h0] at h; cases h

theorem path_lt {env : E} {a b : Nat} {l : List Nat} (h : Path p env a l b) {k : String} (hk : k ∈ p.keys b) :
    ∀ x ∈ l, x < p.objs.length := by
  induction h with
  | here r => intro x hx; rw [List.mem_singleton.mp hx]; exact keys_lt hk
  | prop k' h1 _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact keys_lt h1
    · exact ih hk x hx

theorem path_deep {env : E} {a b : Nat} {l : List Nat} (h : Path p env a l b) {k : String} (hk : k ∈ p.keys b) :
    ∀ {f : Nat}, l.length ≤ f → Src.field b k ∈ deep p env f a := by
  induction h with
  | here r =>
    intro f hf
    cases f with
    | zero => cases hf
    | succ f => exact List.mem_flatMap.mpr ⟨k, hk, List.mem_cons_self⟩
  | prop k' h1 h2 _ ih =>
    intro f hf
    cases f with
    | zero => cases hf
    | succ f =>
      refine List.mem_flatMap.mpr ⟨k', h1, List.mem_cons_of_mem _ ?_⟩
      rw [h2]
      exact ih hk (Nat.le_of_succ_le_succ hf)

theorem deep_reach {env : E} {s : Src} : ∀ {f r : Nat}, s ∈ deep p env f r →
    ∃ r' k, Reach p env r r' ∧ k ∈ p.keys r' ∧ s = .field r' k
  | 0, _, h => by cases h
  | f + 1, r, h => by
    obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨r, k, .here r, hk, rfl⟩
    · split at h
      · rename_i r1 hr
        obtain ⟨r', k', h1, h2, h3⟩ := deep_reach h
        exact ⟨r', k', .prop k hk hr h1, h2, h3⟩
      · cases h

/-- **ReadNestedState reads every property that is reachable from a state proxy, at any depth, and nothing else**
    (legacy.lifecycle.update-signals, sec-readnestedstate step 2), in a heap with cycles too: the bound on the
    depth in `deep` hides nothing. -/
theorem mem_nestedProxy {env : E} {v : Val} {s : Src} : s ∈ nestedProxy p env v ↔
    ∃ r r' k, v = .obj r ∧ p.isProxy r = true ∧ Reach p env r r' ∧ k ∈ p.keys r' ∧ s = .field r' k := by
  constructor
  · intro h
    unfold nestedProxy at h
    split at h
    · rename_i r
      split at h
      · rename_i hr
        obtain ⟨r', k, h1, h2, h3⟩ := deep_reach h
        exact ⟨r, r', k, rfl, hr, h1, h2, h3⟩
      · cases h
    · cases h
  · rintro ⟨r, r', k, rfl, hr, h1, h2, rfl⟩
    obtain ⟨l, h3, h4⟩ := reach_path h1
    simp only [nestedProxy, hr, ↓reduceIte]
    refine path_deep h3 h2 ?_
    have := h4.length_le_of_subset (l₂ := List.range p.objs.length) fun x hx => List.mem_range.mpr (path_lt h3 h2 x hx)
    simpa using this

/-- **A change of state nested in the value of a prop makes the callbacks run** (legacy.lifecycle.update-signals),
    at any depth, if the component is not immutable: the value is a state proxy at the start of the last run of
    the callbacks, and the property is reachable from it then. -/
theorem nested_calls (hw : p.Wf) {st : St} (h : Exec p false st) (hs : pending p st = false) {e i : Nat} {k : Which}
    (ha : At p e i k.role) (him : (p.comp i).immutable = false) :
    ∃ l env, lab p e = some l ∧ l.i = i ∧ lastRun e st.hist = some env ∧
      ∀ a ∈ argsAt p l, ∀ r, evalE p a.1 env a.2 = .obj r → p.isProxy r = true →
        ∀ r' x, Reach p env r r' → x ∈ p.keys r' → ∀ (ev : Pkg91AnnexBLegacy13.Ev),
          (Pkg91AnnexBLegacy16.event p ev st).mem.env (.field r' x) ≠ st.mem.env (.field r' x) → ∀ f,
            Called p i k st (flush p (f + 1) (Pkg91AnnexBLegacy16.event p ev st)) := by
  obtain ⟨l, env, h1, rfl, h3, h4⟩ := update_signal_calls hw h hs ha
  refine ⟨l, env, h1, rfl, h3, fun a ha' r hr hp r' x hr' hx ev hc f => h4 _ ?_ (by simp) (by simp) ev hc f⟩
  exact mem_signals.mpr (Or.inr (Or.inr (Or.inr ⟨him, Or.inl ⟨a, ha', Or.inr
    (mem_nestedProxy.mpr ⟨r, r', x, hr, hp, hr', hx, rfl⟩)⟩⟩)))

/-! ## The value of a prop -/

/-- The derived of prop `x` of instance `i` is that of the attribute `x={e}`, which instance `q` evaluates. -/
structure AttrOf (p : Prog) (i : Nat) (x : String) (q : Nat) (e : Expr) (l : Lab) (n : Nat) : Prop where
  mem : l ∈ rders p
  inst : l.i = i
  role : l.role = .prop n
  name : ∃ e', (p.args i)[n]? = some (x, e')
  attr : (argsAt p l)[n]? = some (q, e)

/-- No code of the program assigns or mutates the prop `x` of instance `i` itself, with the name that it has there or
    through a `bind:` of a child. (Code that does gives the derived a value of its own, `own_prop_calls`.) -/
def Unassigned (p : Prog) (i : Nat) (x : String) : Prop :=
  ∀ j y, (p.comp j).updated y = true → src p j y ≠ .prop i x

/-- What the derived has is the value of the attribute at its last computation, and that computation read signals that
    have the same content as long as they have the versions that it recorded. -/
def Holds (p : Prog) (i : Nat) (x : String) (q : Nat) (e : Expr) (m : Mem) : Prop :=
  ∀ r, m.der (.prop i x) = some r → ∃ env, r.deps = sigT p q env e ∧ valOf m.env (.prop i x) = evalE p q env e ∧
    ∀ s ∈ r.deps, r.seen s ≤ m.wv s ∧ (m.wv s = r.seen s → m.env s = env s)

variable {i q n : Nat} {x : String} {e : Expr} {l : Lab}

theorem AttrOf.tgt (h : AttrOf p i x q e l n) : tgt p l = .prop i x := by
  obtain ⟨e', h1⟩ := h.name
  rw [tgt_prop h.role, h.inst, h1]; rfl

theorem holds_write {m : Mem} (h : Holds p i x q e m) {w : Src × Cell} (hw : Src.prop i x ≠ w.1) :
    Holds p i x q e (m.write w) := by
  intro r hr
  rw [write_der] at hr
  obtain ⟨env, h1, h2, h3⟩ := h r hr
  refine ⟨env, h1, by rw [← h2]; exact valOf_congr (write_ne m hw).1, fun s hs => ?_⟩
  obtain ⟨h4, h5⟩ := h3 s hs
  have h6 := write_le m w s
  refine ⟨Nat.le_trans h4 h6, fun hc => ?_⟩
  have h7 : (m.write w).wv s = m.wv s := by omega
  rw [write_same m h7, h5 (h7.symm.trans hc)]

theorem holds_der {m m' : Mem} (h : Holds p i x q e m) (h1 : m'.env = m.env) (h2 : m'.wv = m.wv)
    (h3 : m'.der (.prop i x) = m.der (.prop i x)) : Holds p i x q e m' := by
  intro r hr
  rw [h1, h2]; exact h r (h3 ▸ hr)

theorem holds_fold {ws : W} (hw : ∀ w ∈ ws, Src.prop i x ≠ w.1) : ∀ {m : Mem}, Holds p i x q e m →
    Holds p i x q e (ws.foldl Mem.write m) := by
  induction ws with
  | nil => exact id
  | cons w ws ih =>
    intro m h
    exact ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) (holds_write h (hw w List.mem_cons_self))

theorem tgt_not_need {l : Lab} : ∀ {L : List Lab}, Ordered p L → l ∈ L → tgt p l ∉ dneeds p l
  | [], _, h => by cases h
  | _ :: _, ho, h => (List.mem_cons.mp h).elim (fun h => h ▸ ho.2.1 _ List.mem_cons_self) (tgt_not_need ho.2.2)

theorem holds_comp (hw : p.Wf) (ha : AttrOf p i x q e l n) {l' : Lab} (hl : l' ∈ rders p) {m : Mem}
    (h : Holds p i x q e m) : Holds p i x q e (comp p l' m) := by
  have ht := ha.tgt
  by_cases hc : tgt p l' = .prop i x
  · obtain rfl := tgt_inj (ordered hw) hl ha.mem (hc.trans ht.symm)
    obtain ⟨e', h1⟩ := ha.name
    intro r hr
    rw [← ht, comp_der] at hr
    cases hr
    have hreads : dreads p l' m.env = sigT p q m.env e := by
      simp only [dreads, derReads, ha.role, ha.attr]
    refine ⟨m.env, hreads, ?_, fun s hs => ⟨comp_le l' m s, fun _ => ?_⟩⟩
    · show valOf ((compW p l' m.env).foldl Mem.write m).env (.prop i x) = _
      rw [fold_env]
      obtain ⟨c, h2⟩ := setCell_val (p.comp i).immutable m.env (.prop i x) (evalE p q m.env e)
      simp only [compW, ha.role, bodyL, ha.attr, propW, ha.inst, h1, applyW_cons, applyW_nil]
      simp [valOf, Pkg91AnnexBLegacy13.upd, h2]
    · refine (comp_ne (rders_der hl) m ?_ (dreads_ne hs).2).1
      rintro rfl
      rcases dreads_split hs with h3 | ⟨a, b, h3⟩
      · exact tgt_not_need (ordered hw) hl h3
      · rw [ht] at h3; cases h3
  · refine holds_der (holds_fold (ws := compW p l' m.env) (fun w hw' => ?_) h) rfl rfl ?_
    · rcases compW_tgt (rders_der hl) hw' with h1 | ⟨_, h1⟩ <;> rw [h1]
      · exact fun h => hc h.symm
      · simp
    · rw [comp_der_ne (fun h => hc h.symm), fold_der]

theorem holds_ensureR (hw : p.Wf) (ha : AttrOf p i x q e l n) : ∀ {ls : List Lab}, (∀ l ∈ ls, l ∈ rders p) →
    ∀ {need : List Src} {m : Mem}, Holds p i x q e m → Holds p i x q e (ensureR p ls need m)
  | [], _, _, _, h => h
  | l' :: ls, hs, need, m, h => by
    have ih := fun (need : List Src) => holds_ensureR hw ha (need := need) (fun l h => hs l (List.mem_cons_of_mem _ h)) h
    unfold ensureR
    split
    · rcases recomp_or l' (ensureR p ls (dneeds p l' ++ need) m) with ⟨h1, _⟩ | h1 <;> rw [h1]
      · exact ih _
      · exact holds_comp hw ha (hs l' List.mem_cons_self) (ih _)
    · exact ih _

theorem holds_ensure (hw : p.Wf) (ha : AttrOf p i x q e l n) (need : List Src) {m : Mem} (h : Holds p i x q e m) :
    Holds p i x q e (ensure p need m) := holds_ensureR hw ha (fun _ h => h) h

theorem holds_wr {a : Option Nat} {ph : Phase} {st : St} {w : Src × Cell} (hw : Src.prop i x ≠ w.1)
    (h : Holds p i x q e st.mem) : Holds p i x q e (wr p a ph st w).mem := by
  unfold wr
  split
  · exact h
  · refine holds_der (holds_write h hw) rfl rfl ?_
    show (st.mem.assign w).der _ = _
    rw [assign_der_ne st.mem hw, write_der]

/-! ### The code of a program does not write the derived -/

/-- A step that does not write the derived. -/
def Avoids (i : Nat) (x : String) (s : Step) : Prop := ∀ env, ∀ w ∈ s.writes env, Src.prop i x ≠ w.1

theorem stmtW_prop {j : Nat} {s : Stmt} {env : E} {w : Src × Cell} (h : w ∈ stmtW p j s env) (hx : Src.prop i x = w.1) :
    ∃ y, (s.assigns y || s.mutates y) = true ∧ src p j y = .prop i x := by
  cases s with
  | set y e =>
    refine ⟨y, by simp [Stmt.assigns], ?_⟩
    simp only [stmtW, assignW] at h
    split at h <;> simp only [List.mem_singleton] at h <;> subst h
    · cases hx
    · exact hx.symm
  | «mut» y k e =>
    refine ⟨y, by simp [Stmt.mutates], ?_⟩
    simp only [stmtW] at h
    split at h
    · obtain ⟨f, hf, env', h⟩ := mem_seqW h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · simp only [fieldW, List.mem_singleton] at h; subst h; cases hx
      · unfold invalidateW at h
        split at h
        · cases h
        · simp only [List.mem_singleton] at h; subst h; exact hx.symm
    · cases h
  | setStore t e =>
    simp only [stmtW, storeW, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨j, _, h⟩
    · cases hx
    · split at h
      · simp only [List.mem_singleton] at h; subst h; cases hx
      · cases h
  | setField r k e =>
    simp only [stmtW, fieldW, List.mem_singleton] at h; subst h; cases hx

theorem stmts_avoid (hu : Unassigned p i x) {j : Nat} {ss : List Stmt} (hs : ∀ s ∈ ss, s ∈ (p.comp j).fnStmts) :
    ∀ s ∈ stmtSteps p j ss, Avoids i x s := by
  intro s h env w hw hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
  obtain ⟨y, h1, h2⟩ := stmtW_prop hw hx
  refine hu j y ?_ h2
  unfold Comp.updated
  rw [Bool.or_eq_true]
  exact Or.inl (List.any_eq_true.mpr ⟨t, hs t ht, h1⟩)

theorem cb_stmts {c : Comp} {cb : CB} {it : Item} (hi : it ∈ c.script) (hc : it.cb? = some cb) :
    ∀ s ∈ cb.body, s ∈ c.fnStmts := fun _ hs =>
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨cb, List.mem_filterMap.mpr ⟨it, hi, hc⟩, hs⟩)

theorem calls_avoid (hu : Unassigned p i x) {j m : Nat} {k : Kind} {cbs : List CB}
    (hs : ∀ cb ∈ cbs, ∀ s ∈ cb.body, s ∈ (p.comp j).fnStmts) : ∀ s ∈ callSteps p j k m cbs, Avoids i x s := by
  intro s h
  rcases mem_callSteps h with ⟨cb, _, c, rfl⟩ | ⟨cb, hc, h⟩
  · intro env w hw hx
    simp only [logW, List.mem_singleton] at hw; subst hw; cases hx
  · exact stmts_avoid hu (hs cb hc) s h

/-- The location of a variable that a component declares is not a prop. -/
theorem src_declared {j : Nat} {y : String} (h : y ∉ (p.comp j).props) : src p j y ≠ .prop i x := by
  have h1 : (p.comp j).props.contains y = false := by simpa using h
  have h2 : bindOf p j y = none := by unfold bindOf; simp [h]
  unfold src srcAt
  rw [owner_unbound h2]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  split <;> simp

theorem steps_avoid (hw : p.Wf) (hu : Unassigned p i x) {e : Nat} {l : Lab} (hl : lab p e = some l) :
    ∀ s ∈ steps p l, Avoids i x s := by
  intro s h
  have hin := (flat_mem (List.mem_of_getElem? hl)).1
  unfold steps at h
  split at h
  · cases h
  · cases h
  · simp only [List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with rfl | ⟨y, _, rfl⟩ | ⟨it, hit, rfl⟩ <;> intro env w hw' hx
    · simp only [logW, List.mem_singleton] at hw'; subst hw'; cases hx
    · simp only [implicitW, List.mem_singleton] at hw'; subst hw'; cases hx
    · cases it with
      | letD y te =>
        obtain ⟨f, hf, env', h1⟩ := mem_seqW hw'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · obtain ⟨t, _, h2⟩ := teSubW_fst h1; rw [h2] at hx; cases hx
        · simp only [declW, List.mem_singleton] at h1; subst h1
          refine src_declared (fun hp => ?_) hx.symm
          exact (hw.once _ hin y hp).1 (List.mem_filterMap.mpr ⟨_, hit, rfl⟩)
      | imp y r =>
        simp only [itemW, List.mem_singleton] at hw'; subst hw'
        refine src_declared (fun hp => ?_) hx.symm
        exact (hw.once _ hin y hp).2 (List.mem_filterMap.mpr ⟨_, hit, rfl⟩)
      | before _ => cases hw'
      | after _ => cases hw'
      | mount _ => cases hw'
  · rename_i k hr
    simp only [List.mem_singleton] at h; subst h
    intro env w hw' hx
    simp only [bodyL, hr] at hw'
    split at hw'
    · rename_i y te hs
      obtain ⟨f, hf, env', h1⟩ := mem_seqW hw'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · obtain ⟨t, _, h2⟩ := teSubW_fst h1; rw [h2] at hx; cases hx
      · obtain ⟨y', h2, h3⟩ := stmtW_prop (s := .set y (.lit (evalT p l.i env' te))) (env := env') h1 hx
        simp only [Stmt.assigns, Stmt.mutates, Bool.or_false, beq_iff_eq] at h2
        subst h2
        refine hu l.i y ?_ h3
        unfold Comp.updated
        rw [Bool.or_eq_true]
        exact Or.inr (List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hs, by simp⟩)
    · cases hw'
  · rename_i hr
    simp only [List.mem_singleton] at h; subst h
    intro env w hw' hx
    simp only [bodyL, hr] at hw'
    obtain ⟨f, hf, env', h1⟩ := mem_seqW hw'
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf
    rcases hf with ⟨te, _, rfl⟩ | rfl
    · obtain ⟨t, _, h2⟩ := teSubW_fst h1; rw [h2] at hx; cases hx
    · simp only [domW, List.mem_singleton] at h1; subst h1; cases hx
  · exact calls_avoid hu (fun cb hc => cb_stmts (mem_regs.1 hc) rfl) s h
  · exact calls_avoid hu (fun cb hc => cb_stmts (mem_regs.2.2 hc) rfl) s h
  · exact calls_avoid hu (fun cb hc => cb_stmts (mem_regs.2.1 hc) rfl) s h

theorem event_avoid (hu : Unassigned p i x) (ev : Pkg91AnnexBLegacy13.Ev) :
    ∀ s ∈ stmtSteps p (evStmts p ev).1 (evStmts p ev).2, Avoids i x s := by
  cases ev with
  | call j h =>
    refine stmts_avoid hu fun s hs => List.mem_append_left _ ?_
    simp only [evStmts] at hs
    cases hh : (p.comp j).handlers[h]? with
    | none => rw [hh] at hs; cases hs
    | some ss => rw [hh] at hs; exact List.mem_flatten.mpr ⟨ss, List.mem_of_getElem? hh, hs⟩
  | ext ss =>
    intro s h env w hw hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨y, _, h2⟩ := stmtW_prop hw hx
    refine src_declared ?_ h2
    have : p.insts[p.insts.length]? = none := List.getElem?_eq_none (Nat.le_refl _)
    simp only [evStmts, Pkg91AnnexBLegacy13.Prog.comp, this]
    exact List.not_mem_nil

/-! ### In every execution -/

theorem holds_doStep (hw : p.Wf) (ha : AttrOf p i x q e l n) {a : Option Nat} {ph : Phase} {tr : Bool} {st : St} {s : Step}
    (hs : Avoids i x s) (h : Holds p i x q e st.mem) : Holds p i x q e (doStep p a ph tr st s).mem := by
  have key : ∀ {ws : W}, (∀ w ∈ ws, Src.prop i x ≠ w.1) → ∀ {st : St}, Holds p i x q e st.mem →
      Holds p i x q e (ws.foldl (wr p a ph) st).mem := by
    intro ws
    induction ws with
    | nil => intro _ _ h; exact h
    | cons w ws ih =>
      intro hw st h
      exact ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) (holds_wr (hw w List.mem_cons_self) h)
  unfold doStep
  exact key (hs _) (holds_ensure hw ha _ h)

theorem holds_doSteps (hw : p.Wf) (ha : AttrOf p i x q e l n) {a : Option Nat} {ph : Phase} {tr : Bool} :
    ∀ {ss : List Step} {st : St}, (∀ s ∈ ss, Avoids i x s) → Holds p i x q e st.mem →
      Holds p i x q e (ss.foldl (doStep p a ph tr) st).mem
  | [], _, _, h => h
  | s :: _, _, hs, h => by
    rw [List.foldl_cons]
    exact holds_doSteps hw ha (fun s h => hs s (List.mem_cons_of_mem _ h)) (holds_doStep hw ha (hs s List.mem_cons_self) h)

theorem holds_run (hw : p.Wf) (ha : AttrOf p i x q e l n) (hu : Unassigned p i x) {ph : Phase} {j : Nat} {l' : Lab}
    (hl : lab p j = some l') {st : St} (h : Holds p i x q e st.mem) : Holds p i x q e (run p ph j l' st).mem :=
  holds_doSteps hw ha (st := begin p j l' st) (steps_avoid hw hu hl) (holds_ensure hw ha _ h)

theorem holds_visit (hw : p.Wf) (ha : AttrOf p i x q e l n) (hu : Unassigned p i x) {ph : Phase} {j : Nat} {st : St}
    (h : Holds p i x q e st.mem) : Holds p i x q e (visit p ph j st).mem := by
  unfold visit
  split
  · exact h
  · rename_i l' hl
    have hc : Holds p i x q e (check p j st).mem := holds_ensure hw ha _ h
    split
    · split
      · exact holds_run hw ha hu hl hc
      · exact hc
    · exact h

/-- **In every state of every execution the derived of a prop has the value that the attribute had when it was last
    computed** (sec-updatederived). -/
theorem Exec.holds (hw : p.Wf) (ha : AttrOf p i x q e l n) (hu : Unassigned p i x) {u : Bool} {st : St} (h : Exec p u st) :
    Holds p i x q e st.mem := by
  induction h with
  | mounted =>
    refine foldl_inv (fun st : St => Holds p i x q e st.mem) (fun st j h => ?_) _ _ (fun _ h => by cases h)
    unfold create
    split
    · exact h
    · rename_i l' hl
      split
      · exact h
      · rw [tabulate_eq]; exact holds_run hw ha hu hl h
  | event ev _ ih =>
    unfold Pkg91AnnexBLegacy16.event
    rw [tabulate_eq]
    exact holds_doSteps hw ha (event_avoid hu ev) ih
  | traverse j _ _ ih => exact holds_visit hw ha hu ih
  | between _ ih => exact ih
  | user j _ _ ih => exact holds_visit hw ha hu ih
  | endBatch _ ih => exact ih

/-! ### Up to date -/

theorem fresh_der {m : Mem} {l : Lab} : ∀ {ls : List Lab} {need : List Src}, l ∈ ls → tgt p l ∈ need → FreshR p m ls need →
    ∃ r, m.der (tgt p l) = some r ∧ r.outdated m.wv = false
  | [], _, h, _, _ => by cases h
  | l' :: ls, need, h1, h2, hf => by
    unfold FreshR at hf
    rcases List.mem_cons.mp h1 with rfl | h1
    · rw [ite_eq_left h2] at hf; exact hf.1
    · split at hf
      · exact fresh_der h1 (List.mem_append_right _ h2) hf.2
      · exact fresh_der h1 h2 hf

/-- What an up to date derived reads is up to date. -/
theorem fresh_need {m : Mem} {l l' : Lab} : ∀ {ls : List Lab} {need : List Src}, Ordered p ls → l ∈ ls → l' ∈ ls →
    tgt p l' ∈ need → tgt p l ∈ dneeds p l' → FreshR p m ls need → ∃ r, m.der (tgt p l) = some r ∧ r.outdated m.wv = false
  | [], _, _, h, _, _, _, _ => by cases h
  | h :: ls, need, ho, h1, h2, h3, h4, hf => by
    have hne : l ≠ h := by rintro rfl; exact ho.2.1 _ h2 h4
    have h6 := (List.mem_cons.mp h1).resolve_left hne
    unfold FreshR at hf
    rcases List.mem_cons.mp h2 with rfl | h2
    · rw [ite_eq_left h3] at hf
      exact fresh_der h6 (List.mem_append_left _ h4) hf.2
    · split at hf
      · exact fresh_need ho.2.2 h6 h2 (List.mem_append_right _ h3) h4 hf.2
      · exact fresh_need ho.2.2 h6 h2 h3 h4 hf

theorem evalE_congr {env env' : E} (hq : ∀ y ∈ e.refs, env (src p q y) = env' (src p q y)) (hm : e.hasMem = false) :
    evalE p q env e = evalE p q env' e := by
  induction e with
  | lit v => rfl
  | var y => exact valOf_congr (hq y (by simp [Expr.refs]))
  | mem y k => simp [Expr.hasMem] at hm
  | add a b iha ihb =>
    simp only [Expr.hasMem, Bool.or_eq_false_iff] at hm
    simp only [evalE, iha (fun y hy => hq y (List.mem_append_left _ hy)) hm.1, ihb (fun y hy => hq y (List.mem_append_right _ hy)) hm.2]
  | min a b iha ihb =>
    simp only [Expr.hasMem, Bool.or_eq_false_iff] at hm
    simp only [evalE, iha (fun y hy => hq y (List.mem_append_left _ hy)) hm.1, ihb (fun y hy => hq y (List.mem_append_right _ hy)) hm.2]

/-- **What the comparison of the props of an immutable component sees** (legacy.lifecycle.update-signals): when
    the recorded signals are up to date, the value of a prop is that of its attribute in some environment in which
    every signal that the attribute read has its content of now. -/
theorem prop_value (hw : p.Wf) (ha : AttrOf p i x q e l n) (hu : Unassigned p i x) {u : Bool} {st : St} (h : Exec p u st)
    {need : List Src} (hv : Src.ver i ∈ need) (him : (p.comp i).immutable = true)
    (hf : Fresh p st.mem need) : ∃ env, valOf st.mem.env (.prop i x) = evalE p q env e ∧
      ∀ s ∈ sigT p q env e, st.mem.env s = env s := by
  obtain ⟨c, hl⟩ := List.getElem?_of_mem (mem_rders.mp ha.mem).1
  obtain ⟨l', h1, h2, h3⟩ := ver_lab (p := p) (e := c) hl (by rw [ha.inst]; exact him)
  have hx : x ∈ propNames p i := by
    obtain ⟨e', hn⟩ := ha.name
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? hn, rfl⟩)
  obtain ⟨r, h4, h5⟩ := fresh_need (ordered hw) ha.mem h1 (by rw [tgt_ver h2, h3, ha.inst]; exact hv)
    (by
      simp only [dneeds, h2, ha.tgt, h3, ha.inst, List.mem_append]
      exact Or.inr (List.mem_map_of_mem hx)) hf
  rw [ha.tgt] at h4
  obtain ⟨env, h6, h7, h8⟩ := h.holds hw ha hu r h4
  exact ⟨env, h7, fun s hs => (h8 s (h6 ▸ hs)).2 (outdated_false.mp h5 s (h6 ▸ hs))⟩

/-- The attribute reads its variables through sources, and no property of an object. -/
def Tracked (p : Prog) (q : Nat) (e : Expr) : Prop := e.hasMem = false ∧ ∀ y ∈ e.refs, sig p q y ≠ []

theorem prop_current (hw : p.Wf) (ha : AttrOf p i x q e l n) (hu : Unassigned p i x) (ht : Tracked p q e)
    {u : Bool} {st : St} (h : Exec p u st) {need : List Src} (hv : Src.ver i ∈ need)
    (him : (p.comp i).immutable = true) (hf : Fresh p st.mem need) :
    valOf st.mem.env (.prop i x) = evalE p q st.mem.env e := by
  obtain ⟨env, h1, h2⟩ := prop_value hw ha hu h hv him hf
  rw [h1]
  refine evalE_congr (fun y hy => (h2 _ (sigT_mem hy ?_)).symm) ht.1
  have := ht.2 y hy
  obtain ⟨o, _, ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨_, h4⟩⟩ := src_cases p q y
  · rw [h3, h4]; exact List.mem_singleton_self _
  · rw [h3, h4]; exact List.mem_singleton_self _
  · exact absurd h4 this

/-- **If the parent passes another value to an immutable component, its callbacks run**
    (legacy.lifecycle.update-signals): if after an event and a flush that ended the expression of an attribute has another
    value than before, every callback of a list that writes nothing itself has been called. -/
theorem immutable_attr_calls (hw : p.Wf) (ha : AttrOf p i x q e l n) (hu : Unassigned p i x) (ht : Tracked p q e)
    {st : St} (h : Exec p false st) (hs : pending p st = false) {j : Nat} {k : Which} (hat : At p j i k.role)
    (him : (p.comp i).immutable = true) (hq : ∀ cb ∈ k.cbs p i, cb.body = [])
    (ev : Pkg91AnnexBLegacy13.Ev) (f : Nat) (hs' : pending p (flush p f (Pkg91AnnexBLegacy16.event p ev st)) = false)
    (hc : evalE p q (flush p f (Pkg91AnnexBLegacy16.event p ev st)).mem.env e ≠ evalE p q st.mem.env e) :
    Called p i k st (flush p f (Pkg91AnnexBLegacy16.event p ev st)) := by
  have key : ∀ {st : St}, Exec p false st → pending p st = false →
      valOf st.mem.env (.prop i x) = evalE p q st.mem.env e := by
    intro st h hs
    obtain ⟨l', h1, h2, hr, hcb⟩ := at_lab hat
    obtain ⟨v, h3, _, h4⟩ := settled_hold hw h hs h1 ⟨hr, by rw [hcb]; exact hq⟩
    exact prop_current hw ha hu ht h (ver_recorded hw h hat him h3) him h4
  have h2 := exec_flush f (h.event ev)
  refine immutable_change_calls hw h hs hat him hq ev f hs' fun hp => hc ?_
  rw [← key h hs, ← key h2 hs']
  have hx : x ∈ propNames p i := by
    obtain ⟨e', hn⟩ := ha.name
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? hn, rfl⟩)
  exact List.map_inj_left.mp hp x hx

end SvelteLegacy.Pkg91AnnexBLegacy16
