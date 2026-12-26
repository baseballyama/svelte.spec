/-
  Annex D.6 (SvelteRender), package 05-derived-effects-08: what the code of an instance script or of an
  effect function does (`execS`, `execL`): the sources (`Ext`), the events and their instance, the effects
  that it creates, and the order of the events (effect.pre.init).
-/
import SvelteRender.Pkg05DerivedEffects08

namespace SvelteRender.Pkg05DerivedEffects08

set_option autoImplicit false

/-! ## Sources -/

/-- `S'` is a later state of the sources: versions do not decrease, and a source that keeps its version keeps
    its value (sec-newversion). -/
structure Ext (S S' : Store) : Prop where
  ver : ∀ s, S.ver s ≤ S'.ver s
  val : ∀ s, S'.ver s = S.ver s → S'.val s = S.val s

theorem Ext.refl (S : Store) : Ext S S := ⟨fun _ => Nat.le_refl _, fun _ _ => rfl⟩

theorem Ext.trans {A B C : Store} (h : Ext A B) (k : Ext B C) : Ext A C := by
  refine ⟨fun s => Nat.le_trans (h.ver s) (k.ver s), fun s e => ?_⟩
  have h1 := h.ver s
  have h2 := k.ver s
  rw [k.val s (by omega), h.val s (by omega)]

theorem ext_set (S : Store) (s : Src) (v : Nat) : Ext S (S.set s v) := by
  unfold Store.set
  split
  · exact .refl S
  · constructor
    · intro x
      by_cases e : x = s
      · subst e; simp
      · simp [e]
    · intro x e
      by_cases h : x = s
      · subst h; simp at e
      · simp [h]

/-- A write of another value gives the source a new version (sec-internalset step 5). -/
theorem set_ver {S : Store} {s : Src} {v : Nat} (h : S.val s ≠ v) : (S.set s v).ver s = S.ver s + 1 := by
  simp [Store.set, h]

theorem set_val (S : Store) (s : Src) (v : Nat) : (S.set s v).val s = v := by
  unfold Store.set; split <;> simp [*]

theorem set_other (S : Store) {s x : Src} (v : Nat) (h : x ≠ s) : (S.set s v).val x = S.val x := by
  unfold Store.set; split <;> simp [*]

/-! ## Dependencies -/

/-- The recorded versions are not from the future. -/
def Past (S : Store) (deps : Deps) : Prop := ∀ d ∈ deps, d.2 ≤ S.ver d.1

theorem stale_iff (S : Store) (deps : Deps) : stale S deps = true ↔ ∃ d ∈ deps, S.ver d.1 ≠ d.2 := by
  simp [stale, bne_iff_ne]

theorem fresh_iff (S : Store) (deps : Deps) : stale S deps = false ↔ ∀ d ∈ deps, S.ver d.1 = d.2 := by
  simp [stale]

theorem stale_snap (S : Store) (rd : List Src) : stale S (snap S rd) = false := by
  rw [fresh_iff]; intro d hd
  simp only [snap, List.mem_map] at hd
  obtain ⟨s, _, rfl⟩ := hd; rfl

theorem past_snap (S : Store) (rd : List Src) : Past S (snap S rd) := by
  intro d hd
  simp only [snap, List.mem_map] at hd
  obtain ⟨s, _, rfl⟩ := hd; exact Nat.le_refl _

theorem Past.ext {S S' : Store} {deps : Deps} (h : Past S deps) (e : Ext S S') : Past S' deps :=
  fun d hd => Nat.le_trans (h d hd) (e.ver _)

/-- **An effect stays dirty until it runs** (sec-isdirty): a later write does not undo an earlier one. -/
theorem stale_ext {S S' : Store} {deps : Deps} (h : Past S deps) (e : Ext S S') (hs : stale S deps = true) :
    stale S' deps = true := by
  rw [stale_iff] at hs ⊢
  obtain ⟨d, hd, hne⟩ := hs
  have := h d hd; have := e.ver d.1
  exact ⟨d, hd, by omega⟩

/-- **A change of a dependency makes the effect dirty** (sec-markreactions). -/
theorem stale_set {S : Store} {deps : Deps} (h : Past S deps) {d : Src × Nat} (hd : d ∈ deps) {v : Nat}
    (hv : S.val d.1 ≠ v) : stale (S.set d.1 v) deps = true := by
  rw [stale_iff]
  refine ⟨d, hd, ?_⟩
  rw [set_ver hv]; have := h d hd; omega

/-! ## Expressions -/

/-- An expression reads the same sources and has the same value while what it reads does not change. -/
theorem exp_congr {S S' : Store} : ∀ (e : Exp), (∀ s ∈ e.reads S, S'.val s = S.val s) →
    e.reads S' = e.reads S ∧ e.eval S' = e.eval S
  | .lit _, _ => ⟨rfl, rfl⟩
  | .get s, h => ⟨rfl, h s (by simp [Exp.reads])⟩
  | .add a b, h => by
    simp only [Exp.reads, List.mem_append] at h
    obtain ⟨a1, a2⟩ := exp_congr a fun s hs => h s (.inl hs)
    obtain ⟨b1, b2⟩ := exp_congr b fun s hs => h s (.inr hs)
    simp [Exp.reads, Exp.eval, a1, a2, b1, b2]
  | .cond c a b, h => by
    simp only [Exp.reads, List.mem_append] at h
    obtain ⟨c1, c2⟩ := exp_congr c fun s hs => h s (.inl hs)
    by_cases hc : c.eval S = 0
    · obtain ⟨b1, b2⟩ := exp_congr b fun s hs => h s (.inr (by simpa [hc] using hs))
      simp [Exp.reads, Exp.eval, c1, c2, hc, b1, b2]
    · obtain ⟨a1, a2⟩ := exp_congr a fun s hs => h s (.inr (by simpa [hc] using hs))
      simp [Exp.reads, Exp.eval, c1, c2, hc, a1, a2]

/-! ## Effects that code creates -/

/-- **The dependencies of an effect** (effect.deps, sec-commitdependencies): none before its first run; then
    the sources that its function read in its last run, with their versions at the start of the run (`S0`). -/
def Made (S : Store) (t : Tag) (pre : Bool) (fn : List Stmt) (ran : Bool) (deps : Deps) : Prop :=
  (ran = false ∧ deps = []) ∨
    (ran = true ∧ ∃ S0, Ext S0 S ∧ deps = snap S0 (execL ⟨t, false, !pre⟩ fn S0).rd)

theorem Made.past {S : Store} {t : Tag} {pre : Bool} {fn : List Stmt} {ran : Bool} {deps : Deps}
    (h : Made S t pre fn ran deps) : Past S deps := by
  rcases h with ⟨_, rfl⟩ | ⟨_, S0, e, rfl⟩
  · simp [Past]
  · exact (past_snap _ _).ext e

theorem Made.ext {S S' : Store} {t : Tag} {pre : Bool} {fn : List Stmt} {ran : Bool} {deps : Deps}
    (h : Made S t pre fn ran deps) (e : Ext S S') : Made S' t pre fn ran deps := by
  rcases h with h | ⟨h, S0, e0, h2⟩
  · exact .inl h
  · exact .inr ⟨h, S0, e0.trans e, h2⟩

mutual
/-- The node is an effect, or an effect root, that belongs to the part `t` of an instance, and so do all its
    descendants; its dependencies are those of its last run. -/
def EffN (S : Store) (t : Tag) : Node → Prop
  | .eff t' pre _ fn ran _ deps kids => t' = t ∧ Made S t pre fn ran deps ∧ EffL S t kids
  | .root kids => EffL S t kids
  | _ => False

/-- `EffN` of each node. -/
def EffL (S : Store) (t : Tag) : List Node → Prop
  | [] => True
  | n :: ns => EffN S t n ∧ EffL S t ns
end

theorem effL_append {S : Store} {t : Tag} : ∀ {a b : List Node}, EffL S t a → EffL S t b → EffL S t (a ++ b)
  | [], _, _, h => h
  | _ :: _, _, h, k => ⟨h.1, effL_append h.2 k⟩

mutual
theorem effN_ext {S S' : Store} (e : Ext S S') {t : Tag} : ∀ (n : Node), EffN S t n → EffN S' t n
  | .eff .., h => ⟨h.1, h.2.1.ext e, effL_ext e _ h.2.2⟩
  | .root kids, h => effL_ext e kids h
  | .text .., h => h.elim
  | .inst .., h => h.elim
  | .block .., h => h.elim
theorem effL_ext {S S' : Store} (e : Ext S S') {t : Tag} : ∀ (ns : List Node), EffL S t ns → EffL S' t ns
  | [], _ => trivial
  | n :: ns, h => ⟨effN_ext e n h.1, effL_ext e ns h.2⟩
end

/-- The part of a new effect that waits for the end of the initialization. -/
def lateOf (t : Tag) : Tag := ⟨t.p, .late⟩

/-- What code does, in every context: the sources go on; if the code may not write, they do not change; every
    event belongs to the running part and is not the start of a user effect; the effects created at once
    belong to it; only the code of an instance script defers effects, and these have not run. -/
structure ExecOk (cx : Cx) (S : Store) (o : Out) : Prop where
  ext : Ext S o.S
  same : cx.w = false → o.S = S
  tag : ∀ e ∈ o.evs, e.tag = cx.t
  quiet : ∀ e ∈ o.evs, e.isUser = false
  notext : ∀ e ∈ o.evs, ∀ p v, e ≠ .text p v
  kids : EffL o.S cx.t o.kids
  defs : ∀ n ∈ o.defs, ∃ l fn, n = .eff (lateOf cx.t) false l fn false false [] []
  nodefs : cx.init = false → o.defs = []

theorem execOk_nil (cx : Cx) (S : Store) : ExecOk cx S ⟨S, [], [], [], []⟩ := by
  constructor <;> simp [Ext.refl, EffL]

theorem execOk_seq {cx : Cx} {S : Store} {x y : Out} (h : ExecOk cx S x) (k : ExecOk cx x.S y) :
    ExecOk cx S ⟨y.S, x.evs ++ y.evs, x.rd ++ y.rd, x.kids ++ y.kids, x.defs ++ y.defs⟩ where
  ext := h.ext.trans k.ext
  same w := by rw [← h.same w]; exact k.same w
  tag e he := (List.mem_append.mp he).elim (h.tag e) (k.tag e)
  quiet e he := (List.mem_append.mp he).elim (h.quiet e) (k.quiet e)
  notext e he := (List.mem_append.mp he).elim (h.notext e) (k.notext e)
  kids := effL_append (effL_ext k.ext _ h.kids) k.kids
  defs n hn := (List.mem_append.mp hn).elim (h.defs n) (k.defs n)
  nodefs i := by simp [h.nodefs i, k.nodefs i]

mutual
theorem execS_ok (cx : Cx) : ∀ (s : Stmt) (S : Store), ExecOk cx S (execS cx s S)
  | .say l e, S => by constructor <;> simp [execS, Ext.refl, EffL, Ev.tag, Ev.isUser]
  | .write i e, S => by
    cases hw : cx.w <;> constructor <;> simp [execS, hw, Ext.refl, ext_set, EffL]
  | .eff true l fn, S => by
    have h := execL_ok ⟨cx.t, false, false⟩ fn S
    have hS := h.same rfl
    constructor <;> simp only [execS]
    · exact .refl S
    · simp
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact h.tag e he
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact h.quiet e he
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact fun _ _ h => by cases h
      · exact h.notext e he
    · exact ⟨⟨rfl, .inr ⟨rfl, S, .refl S, rfl⟩, by have := h.kids; rwa [hS] at this⟩, trivial⟩
    · simp
    · simp
  | .eff false l fn, S => by
    cases hi : cx.init <;> constructor <;> simp [execS, hi, Ext.refl, EffL, EffN, Made, lateOf]
  | .root fn, S => by
    have h := execL_ok ⟨cx.t, false, cx.w⟩ fn S
    constructor <;> simp only [execS]
    · exact h.ext
    · exact h.same
    · exact h.tag
    · exact h.quiet
    · exact h.notext
    · exact ⟨h.kids, trivial⟩
    · simp
    · simp
  | .call fn, S => by rw [execS]; exact execL_ok cx fn S

theorem execL_ok (cx : Cx) : ∀ (ss : List Stmt) (S : Store), ExecOk cx S (execL cx ss S)
  | [], S => by rw [execL]; exact execOk_nil cx S
  | s :: ss, S => by rw [execL]; exact execOk_seq (execS_ok cx s S) (execL_ok cx ss _)
end

/-- Code runs in sequence. -/
theorem execL_append (cx : Cx) (a b : List Stmt) (S : Store) : execL cx (a ++ b) S =
    ⟨(execL cx b (execL cx a S).S).S, (execL cx a S).evs ++ (execL cx b (execL cx a S).S).evs,
      (execL cx a S).rd ++ (execL cx b (execL cx a S).S).rd,
      (execL cx a S).kids ++ (execL cx b (execL cx a S).S).kids,
      (execL cx a S).defs ++ (execL cx b (execL cx a S).S).defs⟩ := by
  induction a generalizing S with
  | nil => simp [execL]
  | cons s a ih => simp [execL, ih, List.append_assoc]

/-! ## What a script creates -/

/-- The statement `s` runs when the code `fn` runs: it is in `fn`, or in the body of a function or
    constructor that `fn` calls, directly or through other calls (effect.class). -/
inductive Runs (s : Stmt) : List Stmt → Prop where
  | here {fn : List Stmt} : s ∈ fn → Runs s fn
  | call {fn g : List Stmt} : .call g ∈ fn → Runs s g → Runs s fn

/-- What one statement of the code does is part of what the code does; `S'` are the sources at that time. -/
theorem execL_mem {cx : Cx} {s : Stmt} : ∀ {fn : List Stmt} (S : Store), s ∈ fn →
    ∃ S', Ext S S' ∧ (∀ e ∈ (execS cx s S').evs, e ∈ (execL cx fn S).evs) ∧
      (∀ n ∈ (execS cx s S').kids, n ∈ (execL cx fn S).kids) ∧
      (∀ n ∈ (execS cx s S').defs, n ∈ (execL cx fn S).defs)
  | x :: fn, S, h => by
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨S, .refl S, ?_, ?_, ?_⟩ <;> simp only [execL, List.mem_append] <;> exact fun _ h => .inl h
    · obtain ⟨S', e, h1, h2, h3⟩ := execL_mem (cx := cx) (fn := fn) (execS cx x S).S h
      refine ⟨S', (execS_ok cx x S).ext.trans e, ?_, ?_, ?_⟩ <;> simp only [execL, List.mem_append]
      · exact fun a ha => .inr (h1 a ha)
      · exact fun a ha => .inr (h2 a ha)
      · exact fun a ha => .inr (h3 a ha)

/-- The same for a statement that runs through calls: a called function or constructor creates its effects
    in the context of its caller (effect.class). -/
theorem execL_runs {cx : Cx} {s : Stmt} {fn : List Stmt} (h : Runs s fn) : ∀ (S : Store),
    ∃ S', Ext S S' ∧ (∀ e ∈ (execS cx s S').evs, e ∈ (execL cx fn S).evs) ∧
      (∀ n ∈ (execS cx s S').kids, n ∈ (execL cx fn S).kids) ∧
      (∀ n ∈ (execS cx s S').defs, n ∈ (execL cx fn S).defs) := by
  induction h with
  | here h => exact fun S => execL_mem S h
  | call hg _ ih =>
    intro S
    obtain ⟨S1, e1, a1, a2, a3⟩ := execL_mem (cx := cx) S hg
    obtain ⟨S2, e2, b1, b2, b3⟩ := ih S1
    simp only [execS] at a1 a2 a3
    exact ⟨S2, e1.trans e2, fun e he => a1 e (b1 e he), fun n hn => a2 n (b2 n hn), fun n hn => a3 n (b3 n hn)⟩

end SvelteRender.Pkg05DerivedEffects08
