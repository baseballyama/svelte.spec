/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-16): the invariant of the executions, for every program:
  what each effect has recorded, which changes have marked it, and what the comparisons of the props of an
  immutable instance have seen at each run of its callbacks.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy16Mem

namespace SvelteLegacy.Pkg91AnnexBLegacy16

open SvelteLegacy.LegacyFull (Phase setAt)
open Pkg91AnnexBLegacy07 (Val O seq)
open Pkg91AnnexBLegacy13

variable {p : Prog}

/-! ## The runs of an instance -/

/-- Whether entry `e` is the effect of a list of `beforeUpdate` or `afterUpdate` callbacks of instance `i`. -/
def mine (p : Prog) (i e : Nat) : Bool :=
  match lab p e with
  | some l => l.i == i && (l.role == .before || l.role == .after)
  | none => false

/-- The values at the start of the last run of `e`. -/
def lastRun (e : Nat) (h : List (Nat × E)) : Option E := (h.find? fun x => x.1 == e).map (·.2)

/-- The values at the start of the last run of a list of callbacks of instance `i`. -/
def lastOf (p : Prog) (i : Nat) (h : List (Nat × E)) : Option E := (h.find? fun x => mine p i x.1).map (·.2)

/-- The values at the start of each run of a list of callbacks of instance `i` after the last run of `e`. -/
def since (p : Prog) (i e : Nat) : List (Nat × E) → List E
  | [] => []
  | x :: h => if x.1 = e then [] else if mine p i x.1 then x.2 :: since p i e h else since p i e h

theorem lastOf_since {i e : Nat} (he : mine p i e = true) : ∀ {h : List (Nat × E)} {env : E}, lastRun e h = some env →
    ∃ env', lastOf p i h = some env' ∧ (env' = env ∨ env' ∈ since p i e h)
  | [], _, h => by cases h
  | (j, x) :: h, env, hl => by
    by_cases hj : j = e
    · subst hj
      simp only [lastRun, List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at hl
      exact ⟨x, by simp [lastOf, he], Or.inl hl⟩
    · have hl' : lastRun e h = some env := by
        simpa [lastRun, List.find?_cons, beq_eq_false_iff_ne.mpr hj] using hl
      obtain ⟨env', h1, h2⟩ := lastOf_since he hl'
      cases hm : mine p i j
      · exact ⟨env', by simpa [lastOf, List.find?_cons, hm] using h1, by simpa [since, hj, hm] using h2⟩
      · exact ⟨x, by simp [lastOf, hm], Or.inr (by simp [since, hj, hm])⟩

/-! ## What the code of an entry reads and writes -/

/-- **The update signals, in the words of the clause** (legacy.lifecycle.update-signals,
    sec-legacy-lifecycle-client): the sources that exist, in the state given, for the legacy state, the
    implicitly declared bindings and the store subscriptions of the instance; and for the props, the
    signals that ReadNestedState of the props object reads (those of the variables in the attributes, bound or not, and
    the state nested in the values) and the deriveds of the declared props that the parent did not bind, or, in
    an immutable component, instead of these, only the version of the props. -/
theorem mem_signals {l : Lab} {env : E} {s : Src} : s ∈ signals p l env ↔
    (∃ x, ((p.comp l.i).lets.contains x = true ∧ isLegacyState p l.i x = true ∨
        (p.comp l.i).implicit x = true) ∧ s = .var l.i x ∧ (env s).isSome) ∨
    (∃ t ∈ (p.comp l.i).subs, s = .sub l.i t ∧ (env s).isSome) ∨
    ((p.comp l.i).immutable = true ∧ s = .ver l.i) ∨
    ((p.comp l.i).immutable = false ∧ ((∃ a ∈ argsAt p l,
        s ∈ sigT p a.1 env a.2 ∨ s ∈ nestedProxy p env (evalE p a.1 env a.2)) ∨
      ∃ x, (p.comp l.i).props.contains x = true ∧ bindOf p l.i x = none ∧ s = .prop l.i x)) := by
  have hn : ∀ x, x ∈ stateNames p l.i ↔ ((p.comp l.i).lets.contains x = true ∧ isLegacyState p l.i x = true ∨
      (p.comp l.i).implicit x = true) := by
    intro x
    simp only [stateNames, List.mem_append, List.mem_filter, List.contains_iff_mem]
    refine or_congr Iff.rfl ⟨And.right, fun h => ⟨?_, h⟩⟩
    simp only [Comp.implicit, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨a, ha, rfl⟩, _⟩, _⟩, _⟩ := h
    exact List.mem_map_of_mem ha
  simp only [signals, List.mem_append, List.mem_filter, List.mem_map, hn]
  constructor
  · rintro (⟨⟨x, h, rfl⟩ | ⟨t, h, rfl⟩, hs⟩ | h)
    · exact Or.inl ⟨x, h, rfl, hs⟩
    · exact Or.inr (Or.inl ⟨t, h, rfl, hs⟩)
    · cases him : (p.comp l.i).immutable
      · simp only [him, Bool.false_eq_true, ↓reduceIte, propSignals, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_filter, Option.isNone_iff_eq_none] at h
        rcases h with h | ⟨x, ⟨h1, h2⟩, rfl⟩
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨x, List.contains_iff_mem.mpr h1, h2, rfl⟩⟩))
      · simp only [him, ↓reduceIte, List.mem_singleton] at h
        exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
  · rintro (⟨x, h, rfl, hs⟩ | ⟨t, h, rfl, hs⟩ | ⟨him, rfl⟩ | ⟨him, h | ⟨x, h1, h2, rfl⟩⟩)
    · exact Or.inl ⟨Or.inl ⟨x, h, rfl⟩, hs⟩
    · exact Or.inl ⟨Or.inr ⟨t, h, rfl⟩, hs⟩
    · exact Or.inr (by simp [him])
    · refine Or.inr ?_
      rw [him]
      exact List.mem_append_left _ (by simpa [propSignals, List.mem_flatMap] using h)
    · refine Or.inr ?_
      rw [him]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨List.contains_iff_mem.mp h1, by simp [h2]⟩, rfl⟩)

theorem sigT_ne {i : Nat} {env : E} {e : Expr} {s : Src} (h : s ∈ sigT p i env e) : s.isSignal = true ∧ ∀ j, s ≠ .ver j := by
  rcases mem_sigT h with ⟨y, _, h⟩ | ⟨_, _, rfl⟩
  · obtain ⟨_, _, rfl | rfl⟩ := sig_cases h <;> simp [Src.isSignal]
  · simp [Src.isSignal]

theorem signals_signal {l : Lab} {env : E} {s : Src} (h : s ∈ signals p l env) : s.isSignal = true := by
  rcases mem_signals.mp h with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl⟩ | ⟨_, ⟨a, _, h | h⟩ | ⟨_, _, _, rfl⟩⟩
  · rfl
  · rfl
  · rfl
  · exact (sigT_ne h).1
  · obtain ⟨_, _, rfl⟩ := nestedProxy_signal h; rfl
  · rfl

theorem signals_ver {l : Lab} {env : E} {i : Nat} (h : Src.ver i ∈ signals p l env) :
    i = l.i ∧ (p.comp l.i).immutable = true := by
  rcases mem_signals.mp h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨h1, h2⟩ | ⟨_, ⟨a, _, h | h⟩ | ⟨_, _, _, h⟩⟩
  · cases h
  · cases h
  · exact ⟨by simpa using h2, h1⟩
  · exact absurd rfl ((sigT_ne h).2 i)
  · obtain ⟨_, _, h⟩ := nestedProxy_signal h; cases h
  · cases h

theorem ver_signals {l : Lab} (h : (p.comp l.i).immutable = true) (env : E) : Src.ver l.i ∈ signals p l env := by
  simp [signals, h]

/-- Signals other than the version of props. -/
def Code (s : Src) : Prop := s.isSignal = true ∧ ∀ i, s ≠ .ver i

theorem sig_code {i : Nat} {x : String} {s : Src} (h : s ∈ sig p i x) : Code s := by
  obtain ⟨_, _, rfl | rfl⟩ := sig_cases h <;> simp [Code, Src.isSignal]

theorem sigC_code {i : Nat} {env : E} {s : Src} : ∀ {e : Expr}, s ∈ sigC p i env e → Code s
  | .lit _, h => by cases h
  | .var x, h => sig_code h
  | .mem x k, h => by
    simp only [sigC, List.mem_append] at h
    rcases h with h | h
    · exact sig_code h
    · split at h
      · split at h
        · simp only [List.mem_singleton] at h; subst h; exact ⟨rfl, by simp⟩
        · cases h
      · cases h
  | .add a b, h => (List.mem_append.mp h).elim sigC_code sigC_code
  | .min a b, h => (List.mem_append.mp h).elim sigC_code sigC_code

theorem sigT_code {i : Nat} {env : E} {e : Expr} {s : Src} (h : s ∈ sigT p i env e) : Code s := by
  rcases mem_sigT h with ⟨_, _, h⟩ | ⟨_, _, rfl⟩
  · exact sig_code h
  · exact ⟨rfl, by simp⟩

theorem stmtReads_code {i : Nat} {env : E} {st : Stmt} {s : Src} (h : s ∈ stmtReads p i env st) : Code s := by
  cases st with
  | «mut» x k e => exact (List.mem_append.mp h).elim sig_code sigC_code
  | _ => exact sigC_code h

/-- A step of code that no comparison of props depends on, and that writes none of what the comparisons keep. -/
structure Step.Ok (s : Step) : Prop where
  reads : ∀ env, ∀ x ∈ s.reads env, Code x
  writes : ∀ env, ∀ w ∈ s.writes env, ∀ i, w.1 ≠ .prev i ∧ w.1 ≠ .ver i

theorem stmtSteps_ok {i : Nat} {ss : List Stmt} {s : Step} (h : s ∈ stmtSteps p i ss) : s.Ok := by
  obtain ⟨st, _, rfl⟩ := List.mem_map.mp h
  exact ⟨fun _ _ hx => stmtReads_code hx, fun _ _ hw i => ⟨(stmtW_free hw).2.1 i, (stmtW_free hw).1 i⟩⟩

/-- The steps of a list of callbacks: calls that are logged, and the statements of the callbacks. -/
theorem mem_callSteps {i : Nat} {k : Kind} {s : Step} : ∀ {n : Nat} {cbs : List CB}, s ∈ callSteps p i k n cbs →
    (∃ cb ∈ cbs, ∃ c, s = ⟨fun _ => cb.logs.flatMap (sig p i), logW c⟩) ∨ ∃ cb ∈ cbs, s ∈ stmtSteps p i cb.body
  | _, [], h => by cases h
  | n, cb :: cbs, h => by
    simp only [callSteps, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact Or.inl ⟨cb, List.mem_cons_self, _, rfl⟩
    · exact Or.inr ⟨cb, List.mem_cons_self, h⟩
    · exact (mem_callSteps h).imp (fun ⟨c, h1, h2⟩ => ⟨c, List.mem_cons_of_mem _ h1, h2⟩)
        fun ⟨c, h1, h2⟩ => ⟨c, List.mem_cons_of_mem _ h1, h2⟩

theorem callSteps_ok {i : Nat} {k : Kind} {n : Nat} {cbs : List CB} {s : Step} (h : s ∈ callSteps p i k n cbs) : s.Ok := by
  rcases mem_callSteps h with ⟨cb, _, c, rfl⟩ | ⟨_, _, h⟩
  · refine ⟨fun _ x hx => ?_, fun _ w hw i => ?_⟩
    · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hx; exact sig_code h
    · simp only [logW, List.mem_singleton] at hw; subst hw; simp
  · exact stmtSteps_ok h

theorem steps_ok {l : Lab} {s : Step} (h : s ∈ steps p l) : s.Ok := by
  unfold steps at h
  split at h
  · cases h
  · cases h
  · simp only [List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with rfl | ⟨y, _, rfl⟩ | ⟨it, _, rfl⟩
    · refine ⟨fun _ _ h => (by cases h), fun _ w hw i => ?_⟩
      simp only [logW, List.mem_singleton] at hw; subst hw; simp
    · refine ⟨fun _ _ h => (by cases h), fun _ w hw i => ?_⟩
      simp only [implicitW, List.mem_singleton] at hw; subst hw; simp
    · refine ⟨fun env x hx => ?_, fun _ w hw i => ?_⟩
      · dsimp only [itemReads] at hx
        split at hx
        · exact sigT_code hx
        · cases hx
      · exact ⟨(itemW_free hw).2.1 i, (itemW_free hw).1 i⟩
  · rename_i k hr
    simp only [List.mem_singleton] at h; subst h
    refine ⟨fun env x hx => ?_, fun _ w hw i => ⟨(bodyL_free (Or.inl ⟨k, hr⟩) hw).2.1 i, (bodyL_free (Or.inl ⟨k, hr⟩) hw).1 i⟩⟩
    dsimp only [reactiveReads] at hx
    split at hx
    · obtain ⟨y, _, hx⟩ := List.mem_flatMap.mp hx
      rcases List.mem_append.mp hx with h | h
      · exact sig_code h
      · split at h
        · obtain ⟨_, _, rfl⟩ := nested_signal h; exact ⟨rfl, by simp⟩
        · cases h
    · simp only [List.mem_singleton] at hx; subst hx; exact ⟨rfl, by simp⟩
    · cases hx
  · rename_i hr
    simp only [List.mem_singleton] at h; subst h
    refine ⟨fun env x hx => ?_, fun _ w hw i => ⟨(bodyL_free (Or.inr hr) hw).2.1 i, (bodyL_free (Or.inr hr) hw).1 i⟩⟩
    simp only [tmplReads, List.mem_flatMap] at hx
    obtain ⟨te, _, h⟩ := hx
    cases te with
    | expr e => exact sigT_code h
    | sub t => simp only [List.mem_singleton] at h; subst h; exact ⟨rfl, by simp⟩
  · exact callSteps_ok h
  · exact callSteps_ok h
  · exact callSteps_ok h

theorem not_plain_prev {s : Src} (h : s.isSignal = true) : ∀ i, s ≠ .prev i := by
  rintro i rfl; cases h

/-! ## The invariant -/

/-- The invariant of the state as a whole: `MInv`; recorded signals are signals; only the callbacks of an
    immutable instance record the version of its props; and the last comparison of the props of an immutable
    instance saw the props of the last run of a list of its callbacks. -/
structure GInv (p : Prog) (st : St) : Prop where
  mem : MInv p st.mem
  sig : ∀ e, ∀ s ∈ st.deps e, s.isSignal = true
  dver : ∀ e i, Src.ver i ∈ st.deps e → mine p i e = true ∧ (p.comp i).immutable = true
  prev : ∀ i, (p.comp i).immutable = true → st.mem.env (.prev i) = (lastOf p i st.hist).map fun env => .vals (props p i env)

/-- The invariant of effect `e` with label `l`, when it is not running. `u` says that the user effects of a
    batch are running, so that an effect may be marked only for the next batch.
    - `ok`: it is marked, or every variable, subscription and property that it recorded has the version of the
      end of its last run.
    - `ran`: it has recorded what it read before its code, and signals that its code read.
    - `cmp`: for a list of callbacks of an immutable instance, the version of the props is that of the end of
      its last run only if every list of the instance that has run since had the same props; and it is if they
      had, and no prop is NaN. -/
structure EInv (p : Prog) (u : Bool) (e : Nat) (l : Lab) (st : St) : Prop where
  ok : st.mark e = true ∨ (u = true ∧ st.next e = true) ∨
    ∃ v, st.snap e = some v ∧ ∀ s ∈ st.deps e, Plain p s → st.mem.wv s = v s
  ran : ∀ v, st.snap e = some v → ∃ env D, lastRun e st.hist = some env ∧ st.deps e = obs p l env ++ D ∧
    ∀ s ∈ D, ∃ t ∈ steps p l, ∃ env', s ∈ t.reads env'
  le : ∀ v, st.snap e = some v → ∀ s, v s ≤ st.mem.wv s
  cmp : ∀ v, st.snap e = some v → (p.comp l.i).immutable = true → mine p l.i e = true →
    ∀ env, lastRun e st.hist = some env →
      (st.mem.wv (.ver l.i) = v (.ver l.i) → ∀ env' ∈ since p l.i e st.hist, props p l.i env' = props p l.i env) ∧
      ((∀ env' ∈ since p l.i e st.hist, props p l.i env' = props p l.i env) → (∀ x ∈ props p l.i env, x ≠ .nan) →
        st.mem.wv (.ver l.i) = v (.ver l.i))

/-- The invariant while `a` runs, if it is an entry, or code outside of every effect. -/
structure Inv (p : Prog) (a : Option Nat) (u : Bool) (st : St) : Prop where
  g : GInv p st
  eff : ∀ e l, lab p e = some l → Role.active l.role = true → some e ≠ a → EInv p u e l st

theorem mine_lab {e : Nat} {l : Lab} (h : lab p e = some l) {i : Nat} :
    mine p i e = true ↔ l.i = i ∧ (l.role = .before ∨ l.role = .after) := by
  simp [mine, h]

theorem ensure_no_ver {i : Nat} {need : List Src} (h : Src.ver i ∉ need) (m : Mem) :
    (ensure p need m).env (.prev i) = m.env (.prev i) ∧ (ensure p need m).wv (.ver i) = m.wv (.ver i) :=
  let h := ensureR_no_ver (fun _ h => h) m (Or.inl h)
  ⟨h.1, h.2.1⟩

theorem ensure_nil (m : Mem) : ensure p [] m = m := by
  unfold ensure
  generalize rders p = ls
  induction ls with
  | nil => rfl
  | cons l ls ih => unfold ensureR; simpa using ih

/-- Code brings the signals that it reads up to date. -/
theorem inv_ensure {a : Option Nat} {u : Bool} {st : St} (h : Inv p a u st) {need : List Src}
    (hn : ∀ i, Src.ver i ∉ need) {deps : Nat → List Src} (hd : ∀ e, some e ≠ a → deps e = st.deps e)
    (hs : ∀ e, ∀ s ∈ deps e, s ∈ st.deps e ∨ Code s) :
    Inv p a u { st with mem := ensure p need st.mem, deps := deps } where
  g :=
    { mem := ensure_minv h.g.mem
      sig := fun e s hs1 => (hs e s hs1).elim (h.g.sig e s) (·.1)
      dver := fun e i hs1 => (hs e _ hs1).elim (h.g.dver e i) fun hc => absurd rfl (hc.2 i)
      prev := fun i hi => by rw [← h.g.prev i hi]; exact (ensure_no_ver (hn i) st.mem).1 }
  eff e l hl ha he := by
    have hi := h.eff e l hl ha he
    constructor
    · refine hi.ok.imp id (Or.imp id ?_)
      rintro ⟨v, h1, h2⟩
      refine ⟨v, h1, fun s hs1 hpl => ?_⟩
      rw [show ({ st with mem := ensure p need st.mem, deps := deps } : St).deps e = st.deps e from hd e he] at hs1
      exact (ensure_other hpl need st.mem).2.trans (h2 s hs1 hpl)
    · intro v hv
      rw [show ({ st with mem := ensure p need st.mem, deps := deps } : St).deps e = st.deps e from hd e he]
      exact hi.ran v hv
    · exact fun v hv s => Nat.le_trans (hi.le v hv s) (ensure_le need st.mem s)
    · intro v hv him hm env hl
      dsimp only
      rw [(ensure_no_ver (hn l.i) st.mem).2]
      exact hi.cmp v hv him hm env hl

/-- A write marks the effects that depend on the location. -/
theorem inv_wr {a : Option Nat} {u : Bool} {st : St} (h : Inv p a u st) {ph : Phase} (hph : ph = .user → u = true)
    {w : Src × Cell} (hw : ∀ i, w.1 ≠ .prev i ∧ w.1 ≠ .ver i) : Inv p a u (wr p a ph st w) := by
  unfold wr
  split
  · exact h
  · have hver : ∀ i, (st.mem.assign w).wv (.ver i) = st.mem.wv (.ver i) := fun i => (write_ne st.mem (hw i).2.symm).2
    constructor
    · refine ⟨h.g.mem.assign (fun i => (hw i).1) fun i => (hw i).2, h.g.sig, h.g.dver, fun i hi => ?_⟩
      rw [← h.g.prev i hi]
      exact (write_ne st.mem (hw i).1.symm).1
    · intro e l hl ha he
      have hi := h.eff e l hl ha he
      refine ⟨?_, hi.ran, fun v hv s => Nat.le_trans (hi.le v hv s) (write_le st.mem w s), ?_⟩
      · dsimp only
        by_cases hc : w.1 ∈ clos p st.mem.der (st.deps e)
        · have hne : decide (a ≠ some e) = true := by simpa using he.symm
          cases ph
          · exact Or.inl (by simp [hc, he.symm])
          · exact Or.inl (by simp [hc, he.symm])
          · exact Or.inr (Or.inl ⟨hph rfl, by simp [hc, he.symm]⟩)
        · rcases hi.ok with h1 | ⟨h1, h2⟩ | ⟨v, h1, h2⟩
          · exact Or.inl (by simp [h1])
          · exact Or.inr (Or.inl ⟨h1, by simp [h2]⟩)
          · refine Or.inr (Or.inr ⟨v, h1, fun s hs hpl => ?_⟩)
            rw [← h2 s hs hpl]
            exact (write_ne st.mem (by rintro rfl; exact hc (closR_sub hs))).2
      · intro v hv him hm env hl
        have := hi.cmp v hv him hm env hl
        rw [← hver] at this; exact this

theorem inv_wrs {a : Option Nat} {u : Bool} {ph : Phase} (hph : ph = .user → u = true) :
    ∀ {ws : W} {st : St}, (∀ w ∈ ws, ∀ i, w.1 ≠ .prev i ∧ w.1 ≠ .ver i) → Inv p a u st →
      Inv p a u (ws.foldl (wr p a ph) st)
  | [], _, _, h => h
  | w :: ws, _, hw, h => by
    rw [List.foldl_cons]
    exact inv_wrs hph (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (inv_wr h hph (hw w List.mem_cons_self))

theorem inv_doStep {a : Option Nat} {u : Bool} {ph : Phase} (hph : ph = .user → u = true) {st : St} {s : Step}
    (hs : s.Ok) (tr : Bool) (h : Inv p a u st) : Inv p a u (doStep p a ph tr st s) := by
  unfold doStep
  refine inv_wrs hph (hs.writes _) (inv_ensure h (fun i hc => (hs.reads _ _ hc).2 i rfl) (fun e he => ?_) fun e s hs1 => ?_)
  · cases a with
    | none => rfl
    | some a =>
      dsimp only
      split
      · have : e ≠ a := fun hc => he (by rw [hc])
        simp [setAt, this]
      · rfl
  · cases a with
    | none => exact Or.inl hs1
    | some a =>
      dsimp only at hs1
      split at hs1
      · by_cases hea : e = a
        · subst hea
          simp only [setAt, ↓reduceIte, List.mem_append] at hs1
          exact hs1.imp id (hs.reads _ s)
        · simp only [setAt, hea, ↓reduceIte] at hs1; exact Or.inl hs1
      · exact Or.inl hs1

/-! ## The state of a running entry -/

theorem wr_hist (a : Option Nat) (ph : Phase) (st : St) (w : Src × Cell) :
    (wr p a ph st w).hist = st.hist ∧ (wr p a ph st w).deps = st.deps ∧ (wr p a ph st w).snap = st.snap := by
  unfold wr; split <;> exact ⟨rfl, rfl, rfl⟩

theorem wrs_hist (a : Option Nat) (ph : Phase) : ∀ (ws : W) (st : St),
    (ws.foldl (wr p a ph) st).hist = st.hist ∧ (ws.foldl (wr p a ph) st).deps = st.deps ∧
      (ws.foldl (wr p a ph) st).snap = st.snap
  | [], _ => ⟨rfl, rfl, rfl⟩
  | w :: ws, st => by
    obtain ⟨h1, h2, h3⟩ := wrs_hist a ph ws (wr p a ph st w)
    obtain ⟨g1, g2, g3⟩ := wr_hist (p := p) a ph st w
    exact ⟨h1.trans g1, h2.trans g2, h3.trans g3⟩

/-- The code of an entry adds signals that it reads to those that the entry has recorded, and no run. -/
theorem doSteps_deps {e : Nat} {ph : Phase} {tr : Bool} : ∀ {ss : List Step} {st : St},
    (ss.foldl (doStep p (some e) ph tr) st).hist = st.hist ∧ (ss.foldl (doStep p (some e) ph tr) st).snap = st.snap ∧
      ∃ D, (ss.foldl (doStep p (some e) ph tr) st).deps e = st.deps e ++ D ∧ ∀ s ∈ D, ∃ t ∈ ss, ∃ env, s ∈ t.reads env
  | [], st => ⟨rfl, rfl, [], by simp⟩
  | s :: ss, st => by
    obtain ⟨h1, h2, D, h3, h4⟩ := doSteps_deps (ss := ss) (st := doStep p (some e) ph tr st s) (e := e) (ph := ph) (tr := tr)
    obtain ⟨g1, g2, g3⟩ : (doStep p (some e) ph tr st s).hist = st.hist ∧
        (doStep p (some e) ph tr st s).deps = (if tr then setAt st.deps e
          (st.deps e ++ s.reads (ensure p (s.reads st.mem.env) st.mem).env) else st.deps) ∧
        (doStep p (some e) ph tr st s).snap = st.snap := wrs_hist (some e) ph _ _
    refine ⟨h1.trans g1, h2.trans g3, ?_⟩
    simp only [List.foldl_cons]
    rw [h3, g2]
    cases tr
    · exact ⟨D, by simp, fun s hs => (h4 s hs).imp fun t ⟨h, h'⟩ => ⟨List.mem_cons_of_mem _ h, h'⟩⟩
    · refine ⟨_, by simp only [↓reduceIte, setAt, List.append_assoc]; rfl, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨s, List.mem_cons_self, _, hx⟩
      · exact (h4 x hx).imp fun t ⟨h, h'⟩ => ⟨List.mem_cons_of_mem _ h, h'⟩

theorem inv_doSteps {a : Option Nat} {u : Bool} {ph : Phase} (hph : ph = .user → u = true) (tr : Bool) :
    ∀ {ss : List Step} {st : St}, (∀ s ∈ ss, s.Ok) → Inv p a u st → Inv p a u (ss.foldl (doStep p a ph tr) st)
  | [], _, _, h => h
  | s :: _, _, hs, h => by
    rw [List.foldl_cons]
    exact inv_doSteps hph tr (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (inv_doStep hph (hs s List.mem_cons_self) tr h)

/-! ## The start of a run -/

/-- Two updates, one after the other, make at most one comparison that finds a change. -/
theorem compared_two (hw : p.Wf) {m : Mem} (h : MInv p m) (i : Nat) (need1 need2 : List Src)
    (hp : ∀ s ∈ need1, ∀ i, s ≠ .prev i) : Compared m (ensure p need2 (ensure p need1 m)) i := by
  have h2 := ensure_ver hw i need2 (ensure p need1 m)
  by_cases hv : Src.ver i ∈ need1
  · have h1 := ensure_ver hw i need1 m
    have := (ensure_keep hw need2 (ensure_minv h) hp (ensure_fresh hw need1 h)).1 _ hv
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, _⟩
    · unfold Compared at h1 ⊢; rwa [h3, h4]
    · omega
  · have h1 := ensure_no_ver (p := p) hv m
    unfold Compared at h2 ⊢; rwa [h1.1, h1.2] at h2

theorem ver_lab {e : Nat} {l : Lab} (h : lab p e = some l) (hi : (p.comp l.i).immutable = true) :
    ∃ l' ∈ rders p, l'.role = .ver ∧ l'.i = l.i := by
  obtain ⟨a, h1, h2, h3⟩ := flat_has (p := p) (sd := .client) (par := none) (flat_mem (List.mem_of_getElem? h)).1 .ver
    (Or.inl hi)
  exact ⟨a, mem_rders.mpr ⟨h1, by rw [h3]; rfl⟩, h3, h2⟩

/-- **The start of a run** of entry `e`, after its check brought the signals `need` up to date. -/
theorem inv_begin (hw : p.Wf) {u : Bool} {st : St} (h : Inv p none u st) {e : Nat} {l : Lab} (hl : lab p e = some l)
    {need : List Src} (hn : ∀ s ∈ need, s.isSignal = true) (hv : ∀ i, Src.ver i ∈ need → mine p i e = true)
    {mk : Nat → Bool} (hmk : ∀ j, j ≠ e → mk j = st.mark j) :
    Inv p (some e) u (begin p e l { st with mem := ensure p need st.mem, mark := mk }) := by
  have hm1 := ensure_minv (need := need) h.g.mem
  generalize ho : obs p l (ensure p need st.mem).env = ob
  have hob : ∀ i, Src.ver i ∈ ob → mine p i e = true ∧ (p.comp i).immutable = true := by
    intro i hi
    subst ho
    unfold obs at hi
    split at hi
    · rename_i hr; obtain ⟨rfl, h1⟩ := signals_ver hi; exact ⟨(mine_lab hl).mpr ⟨rfl, Or.inl hr⟩, h1⟩
    · rename_i hr; obtain ⟨rfl, h1⟩ := signals_ver hi; exact ⟨(mine_lab hl).mpr ⟨rfl, Or.inr hr⟩, h1⟩
    · cases hi
  have hob2 : ∀ {env : E}, ∀ s ∈ obs p l env, s.isSignal = true := by
    intro env s hs
    unfold obs at hs
    split at hs
    · exact signals_signal hs
    · exact signals_signal hs
    · cases hs
  have hob3 : ∀ {env : E} {i : Nat}, Src.ver i ∈ obs p l env → mine p i e = true ∧ (p.comp i).immutable = true := by
    intro env i hi
    unfold obs at hi
    split at hi
    · rename_i hr; obtain ⟨rfl, h1⟩ := signals_ver hi; exact ⟨(mine_lab hl).mpr ⟨rfl, Or.inl hr⟩, h1⟩
    · rename_i hr; obtain ⟨rfl, h1⟩ := signals_ver hi; exact ⟨(mine_lab hl).mpr ⟨rfl, Or.inr hr⟩, h1⟩
    · cases hi
  have hcmp := fun i => compared_two hw h.g.mem i need ob fun s hs => not_plain_prev (hn s hs)
  have hm2 := ensure_minv (need := ob) hm1
  have hfr := ensure_fresh hw ob hm1
  have hplain : ∀ {s : Src}, Plain p s → (ensure p ob (ensure p need st.mem)).wv s = st.mem.wv s := fun hs =>
    (ensure_other hs ob _).2.trans (ensure_other hs need _).2
  have hle : ∀ s, st.mem.wv s ≤ (ensure p ob (ensure p need st.mem)).wv s := fun s =>
    Nat.le_trans (ensure_le need st.mem s) (ensure_le ob _ s)
  -- an instance whose callbacks do not include `e`
  have hother : ∀ i, mine p i e = false → (ensure p ob (ensure p need st.mem)).env (.prev i) = st.mem.env (.prev i) ∧
      (ensure p ob (ensure p need st.mem)).wv (.ver i) = st.mem.wv (.ver i) := by
    intro i hi
    have h1 := ensure_no_ver (p := p) (need := need) (i := i) (fun hc => by rw [hv i hc] at hi; cases hi) st.mem
    have h2 := ensure_no_ver (p := p) (need := ob) (i := i) (fun hc => by rw [(hob i hc).1] at hi; cases hi) (ensure p need st.mem)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  -- the comparison of the instance of `e`
  have hcur : ∀ i, mine p i e = true → (p.comp i).immutable = true →
      (ensure p ob (ensure p need st.mem)).env (.prev i) =
        some (.vals (props p i (ensure p ob (ensure p need st.mem)).env)) := by
    intro i hi him
    obtain ⟨rfl, hr⟩ := (mine_lab hl).mp hi
    obtain ⟨l', h1, h2, h3⟩ := ver_lab hl him
    have : Src.ver l'.i ∈ ob := by
      rw [← ho, h3]
      rcases hr with hr | hr <;> simp only [obs, hr] <;> exact ver_signals him _
    rw [← h3]
    exact fresh_cur hm2 h1 h2 this hfr
  unfold begin
  dsimp only
  rw [ho]
  generalize hm : ensure p ob (ensure p need st.mem) = m at *
  constructor
  · refine ⟨hm2, fun e' s hs => ?_, fun e' i hs => ?_, fun i him => ?_⟩
    · by_cases hee : e' = e
      · subst hee; simp only [setAt, ↓reduceIte] at hs; exact hob2 s hs
      · simp only [setAt, hee, ↓reduceIte] at hs; exact h.g.sig e' s hs
    · by_cases hee : e' = e
      · subst hee; simp only [setAt, ↓reduceIte] at hs; exact hob3 hs
      · simp only [setAt, hee, ↓reduceIte] at hs; exact h.g.dver e' i hs
    · cases hme : mine p i e
      · have : lastOf p i ((e, m.env) :: st.hist) = lastOf p i st.hist := by simp [lastOf, hme]
        rw [this, ← h.g.prev i him]; exact (hother i hme).1
      · have : lastOf p i ((e, m.env) :: st.hist) = some m.env := by simp [lastOf, hme]
        rw [this]; exact hcur i hme him
  · intro e' l' hl' ha' hne
    have hne : e' ≠ e := fun hc => hne (by rw [hc])
    have hi := h.eff e' l' hl' ha' (by simp)
    have hlr : lastRun e' ((e, m.env) :: st.hist) = lastRun e' st.hist := by
      simp [lastRun, beq_eq_false_iff_ne.mpr hne.symm]
    constructor
    · simp only [setAt, hne, ↓reduceIte, hmk e' hne]
      refine hi.ok.imp id (Or.imp id ?_)
      rintro ⟨v, h1, h2⟩
      exact ⟨v, h1, fun s hs hpl => (hplain hpl).trans (h2 s hs hpl)⟩
    · intro v hv
      simp only [setAt, hne, ↓reduceIte, hlr]
      exact hi.ran v hv
    · exact fun v hv s => Nat.le_trans (hi.le v hv s) (hle s)
    · intro v hv him hme env hlast
      dsimp only at hlast ⊢
      rw [hlr] at hlast
      have hold := hi.cmp v hv him hme env hlast
      cases hm3 : mine p l'.i e
      · have : since p l'.i e' ((e, m.env) :: st.hist) = since p l'.i e' st.hist := by
          simp [since, hne.symm, hm3]
        rw [this, (hother _ hm3).2]; exact hold
      · have hs : since p l'.i e' ((e, m.env) :: st.hist) = m.env :: since p l'.i e' st.hist := by
          simp [since, hne.symm, hm3]
        obtain ⟨envn, h1, h2⟩ := lastOf_since hme hlast
        have hprev := h.g.prev l'.i him
        rw [h1] at hprev
        have hc := hcur _ hm3 him
        rw [hs]
        simp only [List.mem_cons, forall_eq_or_imp]
        rcases hcmp l'.i with ⟨c1, c2⟩ | ⟨c1, vs, c2, c3⟩
        · have heq : props p l'.i m.env = props p l'.i envn := by
            rw [hc, hprev] at c1; simpa using c1
          rw [c2]
          refine ⟨fun hv => ?_, fun ⟨_, h3⟩ hnan => hold.2 h3 hnan⟩
          have h3 := hold.1 hv
          refine ⟨heq.trans ?_, h3⟩
          rcases h2 with rfl | h2
          · rfl
          · exact h3 _ h2
        · have hle' := hi.le v hv (.ver l'.i)
          refine ⟨fun hv => by omega, fun ⟨h3, h4⟩ hnan => ?_⟩
          exfalso
          rw [hc] at c2
          simp only [Option.some.injEq, Cell.vals.injEq] at c2
          have h5 : props p l'.i envn = props p l'.i env := by
            rcases h2 with rfl | h2
            · rfl
            · exact h4 _ h2
          rw [hprev, ← c2, Option.map_some, propsChanged_false.mpr ⟨h5.trans h3.symm, by rw [h3]; exact hnan⟩] at c3
          cases c3

/-- **A run keeps the invariant**. -/
theorem inv_run (hw : p.Wf) {u : Bool} {ph : Phase} (hph : ph = .user → u = true) {st : St} (h : Inv p none u st)
    {e : Nat} {l : Lab} (hl : lab p e = some l) {need : List Src} (hn : ∀ s ∈ need, s.isSignal = true)
    (hv : ∀ i, Src.ver i ∈ need → mine p i e = true) {mk : Nat → Bool} (hmk : ∀ j, j ≠ e → mk j = st.mark j) :
    Inv p none u (run p ph e l { st with mem := ensure p need st.mem, mark := mk }) := by
  have hb := inv_begin hw h hl hn hv hmk
  have hdeps : (begin p e l { st with mem := ensure p need st.mem, mark := mk }).deps e =
      obs p l (begin p e l { st with mem := ensure p need st.mem, mark := mk }).mem.env := by
    simp [begin, setAt]
  have hhist : (begin p e l { st with mem := ensure p need st.mem, mark := mk }).hist =
      (e, (begin p e l { st with mem := ensure p need st.mem, mark := mk }).mem.env) :: st.hist := rfl
  unfold run
  generalize begin p e l { st with mem := ensure p need st.mem, mark := mk } = st1 at hb hdeps hhist
  have h2 := inv_doSteps hph (Role.tracks l.role) (fun s hs => steps_ok hs) hb (ss := steps p l)
  obtain ⟨h3, _, D, h4, h5⟩ := doSteps_deps (p := p) (e := e) (ph := ph) (tr := Role.tracks l.role) (ss := steps p l) (st := st1)
  generalize (steps p l).foldl (doStep p (some e) ph (Role.tracks l.role)) st1 = st2 at h2 h3 h4
  rw [hhist] at h3
  rw [hdeps] at h4
  have hlast : lastRun e st2.hist = some st1.mem.env := by rw [h3]; simp [lastRun]
  refine ⟨⟨h2.g.mem, h2.g.sig, h2.g.dver, h2.g.prev⟩, fun e' l' hl' ha' _ => ?_⟩
  by_cases hee : e' = e
  · subst hee
    rw [hl] at hl'; cases hl'
    have hsnap : (finish e' st2).snap e' = some st2.mem.wv := by simp [finish, setAt]
    constructor
    · exact Or.inr (Or.inr ⟨_, hsnap, fun _ _ _ => rfl⟩)
    · exact fun v _ => ⟨_, D, hlast, h4, h5⟩
    · intro v hv s; rw [hsnap] at hv; cases hv; exact Nat.le_refl _
    · intro v hv _ _ env _
      rw [hsnap] at hv; cases hv
      refine ⟨fun _ env' he => ?_, fun _ _ => rfl⟩
      rw [show (finish e' st2).hist = _ from h3] at he
      simp [since] at he
  · have hi := h2.eff e' l' hl' ha' (by simpa using hee)
    have hsnap : (finish e st2).snap e' = st2.snap e' := by simp [finish, setAt, hee]
    exact ⟨by rw [hsnap]; exact hi.ok, by rw [hsnap]; exact hi.ran, by rw [hsnap]; exact hi.le, by rw [hsnap]; exact hi.cmp⟩

/-- **A check that finds no change keeps the invariant**. -/
theorem inv_check (hw : p.Wf) {u : Bool} {st : St} (h : Inv p none u st) {e : Nat} {l : Lab} (hl : lab p e = some l)
    (hc : changed (check p e st) e = false) : Inv p none u (check p e st) := by
  unfold changed at hc
  split at hc
  · cases hc
  · rename_i v hv
    simp only [List.any_eq_false, decide_eq_true_eq, Decidable.not_not] at hc
    have hv' : st.snap e = some v := hv
    have hsame : ∀ i, (ensure p (st.deps e) st.mem).env (.prev i) = st.mem.env (.prev i) ∧
        (ensure p (st.deps e) st.mem).wv (.ver i) = st.mem.wv (.ver i) := by
      intro i
      by_cases hd : Src.ver i ∈ st.deps e
      · have h1 : (ensure p (st.deps e) st.mem).wv (.ver i) = v (.ver i) := hc _ hd
        have h2 : v (.ver i) ≤ st.mem.wv (.ver i) := by
          have hm := (h.g.dver e i hd).1
          have ha : Role.active l.role = true := by
            rcases ((mine_lab hl).mp hm).2 with hr | hr <;> rw [hr] <;> rfl
          exact (h.eff e l hl ha (by simp)).le v hv' _
        rcases ensure_ver hw i (st.deps e) st.mem with h3 | ⟨h3, _⟩
        · exact h3
        · omega
      · exact ensure_no_ver hd st.mem
    refine ⟨⟨ensure_minv h.g.mem, h.g.sig, h.g.dver, fun i hi => (hsame i).1.trans (h.g.prev i hi)⟩, fun e' l' hl' ha' _ => ?_⟩
    have hi := h.eff e' l' hl' ha' (by simp)
    constructor
    · by_cases hee : e' = e
      · subst hee
        exact Or.inr (Or.inr ⟨v, hv, fun s hs _ => hc s hs⟩)
      · simp only [check, setAt, hee, ↓reduceIte]
        refine hi.ok.imp id (Or.imp id ?_)
        rintro ⟨v, h1, h2⟩
        exact ⟨v, h1, fun s hs hpl => (ensure_other hpl _ _).2.trans (h2 s hs hpl)⟩
    · exact hi.ran
    · exact fun v hv s => Nat.le_trans (hi.le v hv s) (ensure_le _ _ s)
    · intro v hv him hm env hl
      have := hi.cmp v hv him hm env hl
      rw [← (hsame l'.i).2] at this; exact this

theorem inv_visit (hw : p.Wf) {u : Bool} {ph : Phase} (hph : ph = .user → u = true) {st : St} (h : Inv p none u st)
    (e : Nat) : Inv p none u (visit p ph e st) := by
  unfold visit
  split
  · exact h
  · rename_i l hl
    split
    · split
      · exact inv_run hw hph h hl (h.g.sig e) (fun i hi => (h.g.dver e i hi).1) (mk := setAt st.mark e false)
          fun j hj => by simp [setAt, hj]
      · rename_i hc; exact inv_check hw h hl (Bool.eq_false_iff.mpr hc)
    · exact h

/-! ## Executions -/

/-- The states of the executions of a program: those that `mounted`, `event` and `flush` reach, and those in
    which each effect is visited in a batch. In a state with `true` the user effects of a batch are running. -/
inductive Exec (p : Prog) : Bool → St → Prop where
  | mounted : Exec p false (mounted p)
  | event {st} (ev : Pkg91AnnexBLegacy13.Ev) : Exec p false st → Exec p false (event p ev st)
  | traverse {st} (e : Nat) : isUser p e = false → Exec p false st → Exec p false (visit p .traverse e st)
  | between {st} : Exec p false st → Exec p true (between st)
  | user {st} (e : Nat) : isUser p e = true → Exec p true st → Exec p true (visit p .user e st)
  | endBatch {st} : Exec p true st → Exec p false (endBatch st)

theorem exec_batch {st : St} (h : Exec p false st) : Exec p false (batch p st) := by
  have h1 : ∀ (L : List Nat) st, Exec p false st →
      Exec p false (L.foldl (fun st e => if isUser p e then st else visit p .traverse e st) st) := by
    intro L
    induction L with
    | nil => intro _ h; exact h
    | cons e L ih =>
      intro st h
      refine ih _ ?_
      dsimp only
      cases hu : isUser p e
      · exact .traverse e hu h
      · exact h
  have h2 : ∀ (L : List Nat) st, Exec p true st →
      Exec p true (L.foldl (fun st e => if isUser p e then visit p .user e st else st) st) := by
    intro L
    induction L with
    | nil => intro _ h; exact h
    | cons e L ih =>
      intro st h
      refine ih _ ?_
      dsimp only
      cases hu : isUser p e
      · exact h
      · exact .user e hu h
  unfold batch
  rw [tabulate_eq]
  exact .endBatch (h2 _ _ (.between (h1 _ _ h)))

theorem exec_flush : ∀ (f : Nat) {st : St}, Exec p false st → Exec p false (flush p f st)
  | 0, _, h => h
  | f + 1, _, h => by
    unfold flush
    split
    · exact exec_flush f (exec_batch h)
    · exact h

/-- **The states that the subcommand `legacy-update-signals` prints are states of these executions**. -/
theorem states_exec (f : Nat) : ∀ {evs : List Pkg91AnnexBLegacy13.Ev} {st : St}, Exec p false st →
    ∀ st' ∈ states p f st evs, Exec p false st'
  | [], _, _, _, h => by cases h
  | ev :: evs, st, h, st', hs => by
    have h1 := exec_flush f (h.event ev)
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h1
    · exact states_exec f h1 st' hs

theorem run_eq {ph : Phase} {e : Nat} {l : Lab} (st : St) :
    run p ph e l st = run p ph e l { st with mem := ensure p [] st.mem, mark := st.mark } := by rw [ensure_nil]

theorem inv_start : Inv p none false (start p) := by
  constructor
  · constructor
    · constructor
      · intro _ _ h; cases h
      · intro _ _ h; cases h
      · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _; rfl
  · intro _ _ _ _ _
    constructor
    · exact Or.inl rfl
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ h; cases h

/-- A property of states that every kind of step of an execution keeps. -/
theorem foldl_inv {α β : Type} (Q : α → Prop) {f : α → β → α} (hf : ∀ a b, Q a → Q (f a b)) :
    ∀ (L : List β) (a : α), Q a → Q (L.foldl f a)
  | [], _, h => h
  | b :: L, a, h => foldl_inv Q hf L _ (hf a b h)

theorem inv_mounted (hw : p.Wf) : Inv p none false (mounted p) := by
  refine foldl_inv (Inv p none false) (fun st e h => ?_) _ _ inv_start
  unfold create
  split
  · exact h
  · rename_i l hl
    split
    · exact h
    · rw [tabulate_eq, run_eq]
      exact inv_run hw (by simp) h hl (by simp) (by simp) fun _ _ => rfl

/-- **The invariant holds in every execution**. -/
theorem Exec.inv (hw : p.Wf) {u : Bool} {st : St} (h : Exec p u st) : Inv p none u st := by
  induction h with
  | mounted => exact inv_mounted hw
  | event ev _ ih =>
    unfold Pkg91AnnexBLegacy16.event
    rw [tabulate_eq]
    exact inv_doSteps (by simp) false (fun s hs => stmtSteps_ok hs) ih
  | traverse e _ _ ih => exact inv_visit hw (by simp) ih e
  | between _ ih =>
    refine ⟨⟨ih.g.mem, ih.g.sig, ih.g.dver, ih.g.prev⟩, fun e l hl ha hn => ?_⟩
    have hi := ih.eff e l hl ha hn
    exact ⟨hi.ok.imp id (Or.imp (fun ⟨h, _⟩ => by cases h) id), hi.ran, hi.le, hi.cmp⟩
  | user e _ _ ih => exact inv_visit hw (fun _ => rfl) ih e
  | endBatch _ ih =>
    refine ⟨⟨ih.g.mem, ih.g.sig, ih.g.dver, ih.g.prev⟩, fun e l hl ha hn => ?_⟩
    have hi := ih.eff e l hl ha hn
    refine ⟨?_, hi.ran, hi.le, hi.cmp⟩
    rcases hi.ok with h | ⟨_, h⟩ | h
    · exact Or.inl (by simp [Pkg91AnnexBLegacy16.endBatch, h])
    · exact Or.inl (by simp [Pkg91AnnexBLegacy16.endBatch, h])
    · exact Or.inr (Or.inr h)

end SvelteLegacy.Pkg91AnnexBLegacy16
