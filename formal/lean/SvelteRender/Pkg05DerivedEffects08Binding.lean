/-
  Annex D.6 (SvelteRender), package 05-derived-effects-08: a two-way binding of a writable derived
  (derived.override.binding), `<input bind:value={d}>` with `let d = $derived(..)`. The deriveds are those of
  the extended machine of Annex D.1 (`XM`); this module adds the element: an input event sets the variable
  (sec-bindvalue), which is AssignDerived for a derived, and an effect of the template writes the value
  of the variable to the element when the variable has changed.
-/
import SvelteReactivity.MachineDerivedProofs

namespace SvelteRender.Pkg05DerivedEffects08.Bind

set_option autoImplicit false

open SvelteReactivity
open SvelteReactivity.XM

variable {V X R : Type}

/-- The state of the program and of the element: the sources and deriveds, the value that the element shows,
    and the version of the derived that the last run of the effect of the binding has read. -/
structure BSt (V X R : Type) where
  ds : DS V X R
  el : V
  seen : Nat

/-- What can happen: a change of the element by the user, `d = w` in the program, `s = v` for a source, and a
    flush. -/
inductive BOp (V : Type) where
  | input (w : V)
  | prog (w : V)
  | set (i : Nat) (v : V)
  | flush

section
variable [Inhabited V] [DecidableEq V] (g : XGraph V X R) (d : Nat)

/-- The effect of the binding in a flush: the derived is brought up to date; if its version is not the one
    that the last run has read, the effect runs and writes the value to the element. When the derived throws,
    the effect writes nothing. -/
def sync (b : BSt V X R) : BSt V X R :=
  let ds := upd g d b.ds
  if ds.dver d = b.seen then { b with ds := ds }
  else ⟨ds, match ds.dval d with | some (.ok v) => v | _ => b.el, ds.dver d⟩

/-- One operation. The input event has changed the element; its listener assigns the new value to the
    variable: AssignDerived (sec-assignderived), as `d = w` does. -/
def BOp.run : BOp V → BSt V X R → BSt V X R
  | .input w, b => ⟨assign g d w b.ds, w, b.seen⟩
  | .prog w, b => { b with ds := assign g d w b.ds }
  | .set i v, b => { b with ds := setS g i v b.ds }
  | .flush, b => sync g d b

/-- The binding is created: the first run of the effect. `el0` is the value of the new element. -/
def mount (vals : Nat → V) (el0 : V) : BSt V X R :=
  let ds := upd g d (DS.init vals)
  ⟨ds, match ds.dval d with | some (.ok v) => v | _ => el0, ds.dver d⟩

/-- Operations one after the other. -/
def runs (ops : List (BOp V)) (b : BSt V X R) : BSt V X R := ops.foldl (fun b o => o.run g d b) b

/-- What holds in every state: the element shows the value of the derived, or the effect will run. -/
structure BInv (b : BSt V X R) : Prop where
  inv : Inv g b.ds
  seenLe : b.seen ≤ b.ds.wv
  shown : ∀ v, b.ds.dval d = some (.ok v) → b.el = v ∨ b.seen ≠ b.ds.dver d

variable {g d}

omit [DecidableEq V] in
/-- A step of the graph keeps what the element shows, or gives the derived a new version. -/
theorem shown_step {b : BSt V X R} (h : BInv g d b) {st : DS V X R} (hs : VerStep b.ds st) (hi : Inv g st)
    (hsome : (b.ds.dval d).isSome ∨ st.dval d = b.ds.dval d ∨ st.dver d ≠ b.ds.dver d) :
    BInv g d { b with ds := st } where
  inv := hi
  seenLe := Nat.le_trans h.seenLe hs.wv
  shown v hv := by
    replace hv : st.dval d = some (.ok v) := hv
    by_cases he : st.dver d = b.ds.dver d
    · have hk := hs.valKeep (.der d) he
      have hd : b.ds.dval d = some (.ok v) := by
        rcases hsome with hd | hd | hd
        · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hd
          simp only [DS.cur, hv, hx, Option.getD_some] at hk
          rw [hx, ← hk]
        · rw [← hd]; exact hv
        · exact (hd he).elim
      rcases h.shown v hd with h1 | h1
      · exact .inl h1
      · exact .inr (by rw [he]; exact h1)
    · have := hs.verFresh (.der d) he
      have h2 := h.seenLe
      simp only [DS.curVer] at this
      exact .inr (by simp only; omega)

theorem sync_eq (b : BSt V X R) : (sync g d b).ds = upd g d b.ds := by
  unfold sync; dsimp only; split <;> rfl

/-- After the effect of the binding: the element shows the value of the derived. -/
theorem sync_shown (hg : g.Acyclic) {b : BSt V X R} (h : BInv g d b) (hsome : (b.ds.dval d).isSome) :
    BInv g d (sync g d b) ∧ ∀ v, (sync g d b).ds.dval d = some (.ok v) → (sync g d b).el = v := by
  have hu := upd_ok g hg d b.ds h.inv
  have hb := shown_step h hu.mono.vs hu.mono.inv (.inl hsome)
  unfold sync
  dsimp only
  split
  · rename_i he
    refine ⟨hb, fun v hv => (hb.shown v hv).resolve_right fun hn => hn he.symm⟩
  · have : ∀ v, (upd g d b.ds).dval d = some (.ok v) →
        (match (upd g d b.ds).dval d with | some (.ok v) => v | _ => b.el) = v := fun v hv => by rw [hv]
    exact ⟨⟨hu.mono.inv, hu.mono.inv.dverLe d, fun v hv => .inl (this v hv)⟩, this⟩

theorem assign_step (hg : g.Acyclic) {st : DS V X R} (hi : Inv g st) (w : V) : VerStep st (assign g d w st) := by
  have hu := upd_ok g hg d st hi
  rcases assign_cases g d w st with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact hu.mono.vs
  · rw [h]
    refine hu.mono.vs.trans ⟨curVer_le hu.mono.inv, Nat.le_succ _, fun s hs => ?_, fun s hs => ?_⟩
    · cases s with
      | src i => rfl
      | der j =>
        by_cases hj : j = d
        · subst hj
          have := hu.mono.inv.dverLe j
          simp only [DS.curVer, ovr, fset_same] at hs; omega
        · simp [DS.cur, ovr, fset, hj]
    · cases s with
      | src i => exact (hs rfl).elim
      | der j =>
        by_cases hj : j = d
        · subst hj; simp [DS.curVer, ovr]
        · exact (hs (by simp [DS.curVer, ovr, fset, hj])).elim

theorem set_step {st : DS V X R} (hi : Inv g st) (i : Nat) (v : V) : VerStep st (setS g i v st) := by
  rcases setS_cases g i v st with h | ⟨_, h⟩
  · rw [h]; exact .refl (curVer_le hi)
  · rw [h]
    refine ⟨curVer_le hi, Nat.le_succ _, fun s hs => ?_, fun s hs => ?_⟩
    · cases s with
      | src j =>
        by_cases hj : j = i
        · subst hj
          have := hi.sverLe j
          simp only [DS.curVer, fset_same] at hs; omega
        · simp [DS.cur, fset, hj]
      | der j => rfl
    · cases s with
      | src j =>
        by_cases hj : j = i
        · subst hj; simp [DS.curVer]
        · exact (hs (by simp [DS.curVer, fset, hj])).elim
      | der j => exact (hs rfl).elim

theorem setS_der (i : Nat) (v : V) (st : DS V X R) : (setS g i v st).dval = st.dval ∧
    (setS g i v st).deps = st.deps ∧ (setS g i v st).asg = st.asg ∧ (setS g i v st).force = st.force := by
  rcases setS_cases g i v st with h | ⟨_, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every operation keeps the invariant; the derived keeps a value (it has run). -/
theorem run_inv (hg : g.Acyclic) (hse : ∀ a b, g.strictEq a b = true → a = b) (o : BOp V) {b : BSt V X R}
    (h : BInv g d b) (hs : (b.ds.dval d).isSome) :
    BInv g d (o.run g d b) ∧ ((o.run g d b).ds.dval d).isSome := by
  have ha : ∀ w, ((assign g d w b.ds).dval d) = some (.ok w) := fun w => by
    have hf := (assign_ok g hg h.inv d w).2
    have := (Prod.mk.inj (assign_get g hg hse h.inv d w)).2
    rw [fresh_der] at hf
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hf.1
    have hu := upd_fresh g d _ (assign_ok g hg h.inv d w).2
    simp only [hu, DS.cur, hx, Option.getD_some] at this
    rw [hx, this]
  cases o with
  | input w =>
    refine ⟨⟨(assign_ok g hg h.inv d w).1, Nat.le_trans h.seenLe (assign_step hg h.inv w).wv, fun v hv => ?_⟩, ?_⟩
    · simp only [BOp.run] at hv ⊢
      rw [ha w] at hv; cases hv; exact .inl rfl
    · simp only [BOp.run, ha w]; rfl
  | prog w =>
    refine ⟨shown_step h (assign_step hg h.inv w) (assign_ok g hg h.inv d w).1 (.inl hs), ?_⟩
    simp only [BOp.run, ha w]; rfl
  | set i v =>
    refine ⟨shown_step h (set_step h.inv i v) (setS_inv g h.inv i v) (.inl hs), ?_⟩
    simp only [BOp.run, (setS_der i v b.ds).1]; exact hs
  | flush =>
    refine ⟨(sync_shown hg h hs).1, ?_⟩
    simp only [BOp.run, sync_eq]
    have := (upd_ok g hg d b.ds h.inv).fresh
    rw [fresh_der] at this; exact this.1

theorem mount_inv (hg : g.Acyclic) (vals : Nat → V) (el0 : V) :
    BInv g d (mount g d vals el0) ∧ ((mount g d vals el0).ds.dval d).isSome := by
  have hu := upd_ok g hg d (DS.init vals) (init_inv g vals)
  refine ⟨⟨hu.mono.inv, hu.mono.inv.dverLe d, fun v hv => .inl ?_⟩, ?_⟩
  · simp only [mount] at hv ⊢; rw [hv]
  · have := hu.fresh; rw [fresh_der] at this; exact this.1

theorem runs_inv (hg : g.Acyclic) (hse : ∀ a b, g.strictEq a b = true → a = b) : ∀ (ops : List (BOp V))
    {b : BSt V X R}, BInv g d b → (b.ds.dval d).isSome →
    BInv g d (runs g d ops b) ∧ ((runs g d ops b).ds.dval d).isSome
  | [], _, h, hs => ⟨h, hs⟩
  | o :: ops, b, h, hs => by
    have h1 := run_inv hg hse o h hs
    exact runs_inv hg hse ops h1.1 h1.2

/-! ## The requirement -/

/-- **The binding reflects the variable** (derived.override.binding): after any operations and a flush, the
    element shows the value of the derived, whether an input event, an assignment or its function gave it. -/
theorem reflects (hg : g.Acyclic) (hse : ∀ a b, g.strictEq a b = true → a = b) (vals : Nat → V) (el0 : V)
    (ops : List (BOp V)) {v : V}
    (hv : (sync g d (runs g d ops (mount g d vals el0))).ds.dval d = some (.ok v)) :
    (sync g d (runs g d ops (mount g d vals el0))).el = v := by
  have h0 := mount_inv (d := d) hg vals el0
  have h1 := runs_inv hg hse ops h0.1 h0.2
  exact (sync_shown hg h1.1 h1.2).2 v hv

/-- Writes of sources. -/
def sets (ws : List (Nat × V)) : List (BOp V) := ws.map fun w => .set w.1 w.2

theorem dependsOn_deps {a b : DS V X R} (h : a.deps = b.deps) (i : Nat) : ∀ (s : Sig),
    dependsOn a i s → dependsOn b i s
  | .src _, hd => by rw [dependsOn] at hd ⊢; exact hd
  | .der j, hd => by
    rw [dependsOn_der] at hd ⊢
    obtain ⟨e, he, hd⟩ := hd
    refine ⟨e, h ▸ he, hd.imp id ?_⟩
    rintro ⟨m, h1, h2, h3⟩
    exact ⟨m, h1, h2, dependsOn_deps h i (.der m) h3⟩
termination_by s => sigRank s
decreasing_by simp [sigRank]; omega

theorem sets_run : ∀ (ws : List (Nat × V)) (b : BSt V X R), (runs g d (sets ws) b).el = b.el ∧
    (runs g d (sets ws) b).seen = b.seen ∧ (runs g d (sets ws) b).ds.deps = b.ds.deps
  | [], _ => ⟨rfl, rfl, rfl⟩
  | w :: ws, b => by
    have := sets_run ws (b := (BOp.set w.1 w.2).run g d b)
    exact ⟨this.1, this.2.1, this.2.2.trans (setS_der w.1 w.2 b.ds).2.1⟩

theorem sets_fresh : ∀ (ws : List (Nat × V)) {b : BSt V X R}, fresh b.ds (.der d) →
    (∀ w ∈ ws, ¬ dependsOn b.ds w.1 (.der d)) →
    fresh (runs g d (sets ws) b).ds (.der d) ∧ (runs g d (sets ws) b).ds.cur (.der d) = b.ds.cur (.der d)
  | [], _, h, _ => ⟨h, rfl⟩
  | w :: ws, b, h, hn => by
    have h1 := setS_fresh g w.1 w.2 b.ds (.der d) h (hn w (List.mem_cons_self ..))
    have h2 := sets_fresh ws (b := (BOp.set w.1 w.2).run g d b) h1.1 fun x hx hd =>
      hn x (List.mem_cons_of_mem _ hx) (dependsOn_deps (setS_der w.1 w.2 b.ds).2.1 x.1 _ hd)
    exact ⟨h2.1, h2.2.trans h1.2.1⟩

/-- **A write through a two-way binding is an assignment that overrides the value until a dependency changes**
    (derived.override.binding, derived.override): after any operations `ops`, the user changes the element to
    `w`, and then the program writes sources on which the derived does not depend, directly or through other
    deriveds. The derived has the value `w`, and after a flush the element still shows `w`. -/
theorem input_overrides (hg : g.Acyclic) (hse : ∀ a b, g.strictEq a b = true → a = b) (vals : Nat → V) (el0 : V)
    (ops : List (BOp V)) (w : V) (ws : List (Nat × V))
    (hn : ∀ x ∈ ws, ¬ dependsOn ((BOp.input w).run g d (runs g d ops (mount g d vals el0))).ds x.1 (.der d)) :
    let b := runs g d (ops ++ .input w :: sets ws) (mount g d vals el0)
    (get g (.der d) b.ds).2 = .ok w ∧ (sync g d b).ds.dval d = some (.ok w) ∧ (sync g d b).el = w := by
  intro b
  have h0 := mount_inv (d := d) hg vals el0
  have h1 := runs_inv hg hse ops h0.1 h0.2
  have hb : b = runs g d (sets ws) ((BOp.input w).run g d (runs g d ops (mount g d vals el0))) := by
    show runs g d _ _ = _
    simp only [runs, List.foldl_append, List.foldl_cons]
  have hf := (assign_ok g hg h1.1.inv d w).2
  have h2 := sets_fresh (g := g) ws (b := (BOp.input w).run g d (runs g d ops (mount g d vals el0))) hf hn
  rw [← hb] at h2
  have hw : b.ds.cur (.der d) = .ok w := by
    rw [h2.2]
    have := (Prod.mk.inj (assign_get g hg hse h1.1.inv d w)).2
    simp only [upd_fresh g d _ hf] at this
    exact this
  have hd : b.ds.dval d = some (.ok w) := by
    have hs := h2.1; rw [fresh_der] at hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs.1
    simp only [DS.cur, hx, Option.getD_some] at hw; rw [hx, hw]
  have hsd : (sync g d b).ds.dval d = some (.ok w) := by rw [sync_eq, upd_fresh g d _ h2.1]; exact hd
  exact ⟨by rw [get_memo g d _ h2.1]; exact hw, hsd,
    reflects hg hse vals el0 (ops ++ .input w :: sets ws) hsd⟩

/-- UpdateDerived either leaves the recorded dependencies, which have then the recorded versions, or runs the
    function, which clears the mark of an assigned value (sec-updatederived). -/
theorem upd_dep (hg : g.Acyclic) {st : DS V X R} (hi : Inv g st) {e : Dep (Except X V)} (he : e ∈ st.deps d)
    (hch : (upd g d st).curVer e.sig ≠ e.ver) : (upd g d st).asg d = false := by
  have hrec : RecOKFor g d (fun j _ st' => upd g j st') := fun j _ st' hi' => upd_ok g hg j st' hi'
  revert hch
  rw [upd_eq]
  dsimp only [updStepX]
  obtain ⟨h1, h2, h3⟩ := isDirtyX_ok g hrec st hi
  split
  · rename_i hd
    intro _
    exact (executeX_ok g hrec (hg d) h1 (fun hf => by rw [h3 hf] at hd; cases hd)).2.2
  · rename_i hd
    intro hch
    have hf := h2 (by simpa using hd)
    rw [fresh_der] at hf
    exact (hch (hf.2.2 e (by rw [(h1.above d (Nat.le_refl _)).deps]; exact he)).1).elim

/-- **When a dependency changes, the binding shows the re-evaluated value** (derived.override.binding): the
    user has changed the element to `w`, and then the program writes sources. If a dependency `e` of the
    derived, a source or another derived, has another version when the flush has brought the derived up to
    date, the value of the derived is the result of its function on the current values, not `w`, and the
    element shows it. -/
theorem input_reset (hg : g.Acyclic) (hse : ∀ a b, g.strictEq a b = true → a = b) (vals : Nat → V) (el0 : V)
    (ops : List (BOp V)) (w : V) (ws : List (Nat × V)) {e : Dep (Except X V)}
    (he : e ∈ ((BOp.input w).run g d (runs g d ops (mount g d vals el0))).ds.deps d) :
    let b := sync g d (runs g d (ops ++ .input w :: sets ws) (mount g d vals el0))
    b.ds.curVer e.sig ≠ e.ver →
      b.ds.dval d = some ((g.fn d).eval b.ds.cur (oracleR (b.ds.ureads d))) ∧
      ∀ v, (g.fn d).eval b.ds.cur (oracleR (b.ds.ureads d)) = .ok v → b.el = v := by
  intro b hch
  have h0 := mount_inv (d := d) hg vals el0
  have h1 := runs_inv hg hse (ops ++ .input w :: sets ws) h0.1 h0.2
  have hb : b.ds = upd g d (runs g d (ops ++ .input w :: sets ws) (mount g d vals el0)).ds := sync_eq _
  have he' : e ∈ (runs g d (ops ++ .input w :: sets ws) (mount g d vals el0)).ds.deps d := by
    have : runs g d (ops ++ .input w :: sets ws) (mount g d vals el0) =
        runs g d (sets ws) ((BOp.input w).run g d (runs g d ops (mount g d vals el0))) := by
      simp only [runs, List.foldl_append, List.foldl_cons]
    rw [this, (sets_run ws _).2.2]; exact he
  have hu := upd_ok g hg d _ h1.1.inv
  have ha := upd_dep hg h1.1.inv he' (by rw [← hb]; exact hch)
  have hc := (consistency g hu.mono.inv hu.fresh ha).1
  rw [← hb] at hc
  exact ⟨hc, fun v hv => reflects hg hse vals el0 _ (hc.trans (by rw [hv]))⟩

/-- The versions of the sources only grow, and a write of another value gives a new one. -/
theorem sets_sver : ∀ (ws : List (Nat × V)) (b : BSt V X R), Inv g b.ds → ∀ i,
    b.ds.sver i ≤ (runs g d (sets ws) b).ds.sver i
  | [], _, _, _ => Nat.le_refl _
  | w :: ws, b, hi, i => by
    refine Nat.le_trans ?_ (sets_sver ws ((BOp.set w.1 w.2).run g d b) (setS_inv g hi w.1 w.2) i)
    show b.ds.sver i ≤ (setS g w.1 w.2 b.ds).sver i
    rcases setS_cases g w.1 w.2 b.ds with h | ⟨_, h⟩
    · rw [h]; exact Nat.le_refl _
    · rw [h]; simp only [fset]; split
      · exact Nat.le_succ_of_le (hi.sverLe i)
      · exact Nat.le_refl _

/-- The case of `input_reset` in which the program changes a source that the function of the derived has read
    (derived.override.binding), and possibly other sources after it. -/
theorem input_reset_source (hg : g.Acyclic) (hse : ∀ a b, g.strictEq a b = true → a = b) (vals : Nat → V)
    (el0 : V) (ops : List (BOp V)) (w : V) {i : Nat} {v : V} (ws : List (Nat × V)) {e : Dep (Except X V)}
    (he : e ∈ ((BOp.input w).run g d (runs g d ops (mount g d vals el0))).ds.deps d) (hs : e.sig = .src i)
    (hch : g.srcEquals i v (((BOp.input w).run g d (runs g d ops (mount g d vals el0))).ds.sval i) = false) :
    let b := sync g d (runs g d (ops ++ .input w :: sets ((i, v) :: ws)) (mount g d vals el0))
    b.ds.dval d = some ((g.fn d).eval b.ds.cur (oracleR (b.ds.ureads d))) ∧
      ∀ u, (g.fn d).eval b.ds.cur (oracleR (b.ds.ureads d)) = .ok u → b.el = u := by
  have h0 := mount_inv (d := d) hg vals el0
  have h1 := runs_inv hg hse ops h0.1 h0.2
  have h2 := (run_inv hg hse (.input w) h1.1 h1.2).1.inv
  refine input_reset hg hse vals el0 ops w ((i, v) :: ws) he ?_
  have hr : runs g d (ops ++ .input w :: sets ((i, v) :: ws)) (mount g d vals el0) =
      runs g d (sets ws) ((BOp.set i v).run g d ((BOp.input w).run g d (runs g d ops (mount g d vals el0)))) := by
    simp only [runs, sets, List.map_cons, List.foldl_append, List.foldl_cons]
  have hi2 := setS_inv g h2 i v
  have hle := sets_sver (d := d) ws ((BOp.set i v).run g d ((BOp.input w).run g d (runs g d ops (mount g d vals el0)))) hi2 i
  have hv := h2.depLe d e he
  have hiz := (runs_inv hg hse (ops ++ .input w :: sets ((i, v) :: ws)) h0.1 h0.2).1.inv
  have hf := (upd_ok g hg d _ hiz).mono.frame.sver
  have hset : (setS g i v ((BOp.input w).run g d (runs g d ops (mount g d vals el0))).ds).sver i =
      ((BOp.input w).run g d (runs g d ops (mount g d vals el0))).ds.wv + 1 := by
    simp only [setS, hch, Bool.false_eq_true, ↓reduceIte, fset_same]
  rw [sync_eq, hs]
  simp only [DS.curVer]
  rw [hf, hr]
  simp only [BOp.run] at hle hset hv ⊢
  omega

end

/-! ## Programs of the command -/

/-- The function of a derived of the command `derived-binding`: `cond c a b` is `c ? a : b`. -/
inductive BE where
  | lit (n : Nat)
  | get (s : Sig)
  | add (a b : BE)
  | cond (c a b : BE)

/-- The expression, whose value goes to `k`, as a program of the machine. An exception is rethrown. -/
def BE.toX : BE → (Nat → XProg Nat Unit) → XProg Nat Unit
  | .lit n, k => k n
  | .get s, k => .read s fun | .ok v => k v | .error x => .throw x
  | .add a b, k => a.toX fun x => b.toX fun y => k (x + y)
  | .cond c a b, k => c.toX fun x => if x ≠ 0 then a.toX k else b.toX k

/-- The value of the expression when the signals have the values `o`. -/
def BE.val (o : Sig → Nat) : BE → Nat
  | .lit n => n
  | .get s => o s
  | .add a b => a.val o + b.val o
  | .cond c a b => if c.val o ≠ 0 then a.val o else b.val o

/-- The expression reads deriveds with a number below `n` only. -/
def BE.belowB (n : Nat) : BE → Bool
  | .lit _ | .get (.src _) => true
  | .get (.der j) => j < n
  | .add a b => a.belowB n && b.belowB n
  | .cond c a b => c.belowB n && a.belowB n && b.belowB n

theorem BE.toX_below {n : Nat} : ∀ (e : BE) {k : Nat → XProg Nat Unit}, e.belowB n = true → (∀ v, (k v).Below n) →
    (e.toX k).Below n
  | .lit _, _, _, hk => hk _
  | .get (.src _), _, _, hk => by
    refine ⟨fun j h => (by cases h), fun r => ?_⟩
    cases r with
    | ok v => exact hk v
    | error x => trivial
  | .get (.der j), _, h, hk => by
    refine ⟨fun j' h' => (by cases h'; simpa [BE.belowB] using h), fun r => ?_⟩
    cases r with
    | ok v => exact hk v
    | error x => trivial
  | .add a b, _, h, hk => by
    simp only [BE.belowB, Bool.and_eq_true] at h
    exact toX_below a h.1 fun _ => toX_below b h.2 fun _ => hk _
  | .cond c a b, _, h, hk => by
    simp only [BE.belowB, Bool.and_eq_true] at h
    refine toX_below c h.1.1 fun x => ?_
    split
    · exact toX_below a h.1.2 hk
    · exact toX_below b h.2 hk

theorem BE.toX_eval (o : Sig → Nat) (u : Sig → Except Unit Nat) : ∀ (e : BE) (k : Nat → XProg Nat Unit),
    (e.toX k).eval (fun s => .ok (o s)) u = (k (e.val o)).eval (fun s => .ok (o s)) u
  | .lit _, _ => rfl
  | .get _, _ => rfl
  | .add a b, k => by
    simp only [BE.toX]
    rw [toX_eval o u a, toX_eval o u b]
    rfl
  | .cond c a b, k => by
    simp only [BE.toX, BE.val]
    rw [toX_eval o u c]
    split
    · exact toX_eval o u a k
    · exact toX_eval o u b k

/-- The deriveds of a program of the command. -/
def graph (es : List BE) : XGraph Nat Unit Unit where
  fn n := match es[n]? with
    | some e => if e.belowB n then e.toX .ret else .ret 0
    | none => .ret 0
  strictEq a b := a == b
  stale := ()
  isError _ := true

theorem graph_acyclic (es : List BE) : (graph es).Acyclic := by
  intro n
  simp only [graph]
  split
  · split
    · rename_i h; exact BE.toX_below _ h fun _ => trivial
    · trivial
  · trivial

theorem graph_strict (es : List BE) : ∀ a b, (graph es).strictEq a b = true → a = b := by
  intro a b h; simpa [graph] using h

end SvelteRender.Pkg05DerivedEffects08.Bind
