/-
  Annex D.7 (SvelteSSR), work package 00-front-11: what the parts of a component read and change
  (sec-scopes-runtime, component.instance.independent).

  The content at a place reads the sources of the instances around it, and creating or updating it writes
  only the sources of the instances in it. So the values that one part of the document shows do not change
  while another part is created.
-/
import SvelteSSR.Pkg00Front11

namespace SvelteSSR.Pkg00Front11

open SvelteSSR SvelteRender

set_option autoImplicit false

/-! ## Later sources -/

/-- `S'` is later than `S`: versions grow, and the same version has the same value (sec-reactivity-sources). -/
def Ext (S S' : Store) : Prop := ∀ s, S.ver s ≤ S'.ver s ∧ (S.ver s = S'.ver s → S.val s = S'.val s)

theorem Ext.refl (S : Store) : Ext S S := fun _ => ⟨Nat.le_refl _, fun _ => rfl⟩

theorem Ext.trans {a b c : Store} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := fun s =>
  ⟨Nat.le_trans (h1 s).1 (h2 s).1, fun e => by
    have := (h1 s).1; have := (h2 s).1
    rw [(h1 s).2 (by omega), (h2 s).2 (by omega)]⟩

theorem ext_put (S : Store) (s : Src) (v : Val) : Ext S (S.put s v) := fun x => by
  simp only [Store.put]
  by_cases h : x = s
  · simp [h]
  · simp [h]

theorem ext_set (S : Store) (s : Src) (v : Val) : Ext S (S.set s v) := by
  unfold Store.set; split
  · exact .refl S
  · exact ext_put S s v

/-- The sources of `P` are the same in both. -/
def Same (P : Src → Prop) (S S' : Store) : Prop := ∀ s, P s → S.val s = S'.val s ∧ S.ver s = S'.ver s

theorem Same.refl (P : Src → Prop) (S : Store) : Same P S S := fun _ _ => ⟨rfl, rfl⟩

theorem Same.trans {P : Src → Prop} {a b c : Store} (h1 : Same P a b) (h2 : Same P b c) : Same P a c :=
  fun s h => ⟨(h1 s h).1.trans (h2 s h).1, (h1 s h).2.trans (h2 s h).2⟩

theorem Same.symm {P : Src → Prop} {a b : Store} (h : Same P a b) : Same P b a :=
  fun s hs => ⟨(h s hs).1.symm, (h s hs).2.symm⟩

theorem Same.mono {P Q : Src → Prop} {a b : Store} (h : Same P a b) (hq : ∀ s, Q s → P s) : Same Q a b :=
  fun s hs => h s (hq s hs)

/-! ## The sources of an expression -/

/-- Every source that occurs in the expression has the property `P`. -/
def CE.In (P : Src → Prop) : CE → Prop
  | .lit _ => True
  | .get s => P s
  | .memo _ e | .prop e | .nth e _ | .un _ e => e.In P
  | .add a b | .cat a b | .eq a b => a.In P ∧ b.In P
  | .cond c a b => c.In P ∧ a.In P ∧ b.In P

theorem CE.In.mono {P Q : Src → Prop} (hq : ∀ s, P s → Q s) {e : CE} (h : e.In P) : e.In Q := by
  induction e with
  | lit _ => trivial
  | get s => exact hq s h
  | memo _ _ ih | prop _ ih | nth _ _ ih | un _ _ ih => exact ih h
  | add _ _ i1 i2 | cat _ _ i1 i2 | eq _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
  | cond _ _ _ i0 i1 i2 => exact ⟨i0 h.1, i1 h.2.1, i2 h.2.2⟩

/-- The value and the reads of an expression depend only on its sources. -/
theorem eval_same {P : Src → Prop} {S S' : Store} (hs : Same P S S') : ∀ {e : CE}, e.In P →
    e.eval S = e.eval S' ∧ e.cells S = e.cells S' ∧ e.reads S = e.reads S'
  | .lit _, _ => ⟨rfl, rfl, rfl⟩
  | .get s, h => by simp [CE.eval, CE.cells, CE.reads, hs s h]
  | .memo _ e, h => by have := eval_same hs (e := e) h; simp [CE.eval, CE.cells, CE.reads, this]
  | .prop e, h => by have := eval_same hs (e := e) h; simp [CE.eval, CE.cells, CE.reads, this]
  | .nth e _, h | .un _ e, h => by have := eval_same hs (e := e) h; simp [CE.eval, CE.cells, CE.reads, this]
  | .add a b, h | .cat a b, h | .eq a b, h => by
    have h1 := eval_same hs (e := a) h.1; have h2 := eval_same hs (e := b) h.2
    simp [CE.eval, CE.cells, CE.reads, h1, h2]
  | .cond c a b, h => by
    have h0 := eval_same hs (e := c) h.1; have h1 := eval_same hs (e := a) h.2.1
    have h2 := eval_same hs (e := b) h.2.2
    simp [CE.eval, CE.cells, CE.reads, h0, h1, h2]

/-- An expression whose dependencies are not dirty has the value that it had, and reads the same. -/
theorem eval_clean {S S' : Store} (he : Ext S S') : ∀ {e : CE}, stale S' (e.reads S) = false →
    e.eval S = e.eval S'
  | .lit _, _ => rfl
  | .get s, h => by
    simp [stale, CE.reads, Dep.stale] at h
    exact (he s).2 h.symm
  | .memo _ e, h => by
    simp [stale, CE.reads, Dep.stale] at h
    exact h.symm
  | .prop e, h => eval_clean he (e := e) h
  | .nth e _, h | .un _ e, h => by simp only [CE.eval, eval_clean he (e := e) h]
  | .add a b, h | .cat a b, h | .eq a b, h => by
    simp only [stale, CE.reads, List.any_append, Bool.or_eq_false_iff] at h
    simp only [CE.eval, eval_clean he (e := a) h.1, eval_clean he (e := b) h.2]
  | .cond c a b, h => by
    simp only [stale, CE.reads, List.any_append, Bool.or_eq_false_iff] at h
    simp only [CE.eval, ← eval_clean he (e := c) h.1]
    by_cases hc : (c.eval S).truthy = true
    · simp only [hc, ite_true] at h ⊢; exact eval_clean he (e := a) h.2
    · simp only [hc] at h ⊢; exact eval_clean he (e := b) h.2

/-- What a dependency says about the check whether an effect is dirty: the source and its version, or the
    derived and its value, without the sources behind it. -/
inductive Core where
  | cell (s : Src) (ver : Nat)
  | memo (e : CE) (seen : Val)

/-- The core of a dependency. -/
def Dep.core : Dep → Core
  | .cell s n => .cell s n
  | .memo e v _ => .memo e v

/-- The cores of dependencies. -/
def core (ds : List Dep) : List Core := ds.map Dep.core

theorem core_append (a b : List Dep) : core (a ++ b) = core a ++ core b := List.map_append

theorem stale_core {S : Store} : ∀ {ds ds' : List Dep}, core ds = core ds' → stale S ds = stale S ds'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [core] at h
  | _ :: _, [], h => by simp [core] at h
  | d :: ds, d' :: ds', h => by
    simp only [core, List.map_cons, List.cons.injEq] at h
    have ih := stale_core (S := S) (ds := ds) (ds' := ds') h.2
    simp only [stale, List.any_cons] at ih ⊢
    rw [ih]
    congr 1
    have := h.1
    cases d <;> cases d' <;> simp [Dep.core] at this <;> simp [Dep.stale, this]

theorem stale_append (S : Store) (a b : List Dep) : stale S (a ++ b) = (stale S a || stale S b) := List.any_append

/-- An expression whose dependencies are not dirty would read the same. -/
theorem reads_clean {S S' : Store} (he : Ext S S') : ∀ {e : CE}, stale S' (e.reads S) = false →
    core (e.reads S) = core (e.reads S')
  | .lit _, _ => rfl
  | .get s, h => by
    simp [stale, CE.reads, Dep.stale] at h
    simp [CE.reads, core, Dep.core, h]
  | .memo _ e, h => by
    simp [stale, CE.reads, Dep.stale] at h
    simp [CE.reads, core, Dep.core, h]
  | .prop e, h => reads_clean he (e := e) h
  | .nth e _, h | .un _ e, h => reads_clean he (e := e) h
  | .add a b, h | .cat a b, h | .eq a b, h => by
    simp only [CE.reads, stale_append, Bool.or_eq_false_iff] at h
    simp only [CE.reads, core_append, reads_clean he (e := a) h.1, reads_clean he (e := b) h.2]
  | .cond c a b, h => by
    simp only [CE.reads, stale_append, Bool.or_eq_false_iff] at h
    simp only [CE.reads, core_append, reads_clean he (e := c) h.1, ← eval_clean he (e := c) h.1]
    by_cases hc : (c.eval S).truthy = true
    · simp only [hc, ite_true] at h ⊢; rw [reads_clean he (e := a) h.2]
    · simp only [hc] at h ⊢; simp only [Bool.false_eq_true, ite_false] at h ⊢; rw [reads_clean he (e := b) h.2]

/-- Whether an earlier evaluation is dirty depends only on the sources of the expression. -/
theorem stale_same {P : Src → Prop} {S0 S S' : Store} (hs : Same P S S') : ∀ {e : CE}, e.In P →
    stale S (e.reads S0) = stale S' (e.reads S0)
  | .lit _, _ => rfl
  | .get s, h => by simp [stale, CE.reads, Dep.stale, (hs s h).2]
  | .memo _ e, h => by simp [stale, CE.reads, Dep.stale, (eval_same hs (e := e) h).1]
  | .prop e, h => stale_same hs (e := e) h
  | .nth e _, h | .un _ e, h => stale_same hs (e := e) h
  | .add a b, h | .cat a b, h | .eq a b, h => by
    simp only [CE.reads, stale_append, stale_same hs (e := a) h.1, stale_same hs (e := b) h.2]
  | .cond c a b, h => by
    simp only [CE.reads, stale_append, stale_same hs (e := c) h.1]
    split
    · rw [stale_same hs (e := a) h.2.1]
    · rw [stale_same hs (e := b) h.2.2]

/-- The sources behind a derived were not written: it has the value that it had. -/
theorem cells_clean {S S' : Store} (he : Ext S S') : ∀ {e : CE}, ((e.cells S).any fun c => S'.ver c.1 != c.2) = false →
    e.eval S = e.eval S'
  | .lit _, _ => rfl
  | .get s, h => by
    simp [CE.cells] at h
    exact (he s).2 h.symm
  | .memo _ e, h => cells_clean he (e := e) h
  | .prop e, h => cells_clean he (e := e) h
  | .nth e _, h | .un _ e, h => by simp only [CE.eval, cells_clean he (e := e) h]
  | .add a b, h | .cat a b, h | .eq a b, h => by
    simp only [CE.cells, List.any_append, Bool.or_eq_false_iff] at h
    simp only [CE.eval, cells_clean he (e := a) h.1, cells_clean he (e := b) h.2]
  | .cond c a b, h => by
    simp only [CE.cells, List.any_append, Bool.or_eq_false_iff] at h
    simp only [CE.eval, ← cells_clean he (e := c) h.1]
    by_cases hc : (c.eval S).truthy = true
    · simp only [hc, ite_true] at h ⊢; exact cells_clean he (e := a) h.2
    · simp only [hc] at h ⊢; exact cells_clean he (e := b) h.2

/-! ## Scopes -/

/-- Every source of the scope has the property `P`. -/
def EnvIn (P : Src → Prop) (env : Env) : Prop := ∀ e ∈ env, e.In P

theorem EnvIn.mono {P Q : Src → Prop} {env : Env} (h : EnvIn P env) (hq : ∀ s, P s → Q s) : EnvIn Q env :=
  fun e he => (h e he).mono hq

theorem close_in {P : Src → Prop} {env : Env} (h : EnvIn P env) : ∀ e : Exp, (e.close env).In P
  | .lit _ => trivial
  | .var i => by
    simp only [Exp.close]
    cases hi : env[i]? with
    | none => trivial
    | some x => exact h x (List.mem_of_getElem? hi)
  | .add a b | .cat a b | .eq a b => ⟨close_in h a, close_in h b⟩
  | .cond c a b => ⟨close_in h c, close_in h a, close_in h b⟩
  | .un _ e => close_in (e := e) h

theorem EnvIn.append {P : Src → Prop} {env : Env} (h : EnvIn P env) {e : CE} (he : e.In P) :
    EnvIn P (env ++ [e]) := fun x hx => by
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · cases List.mem_singleton.mp hx; exact he

theorem propEnv_in {P : Src → Prop} {env : Env} (h : EnvIn P env) (ps : List (Exp × Bool)) :
    EnvIn P (propEnv env ps) := fun x hx => by
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  split
  · exact close_in h _
  · exact close_in h p.1

theorem itemOf_in {P : Src → Prop} {L : Path} (keyed : Bool) {e : CE} (h : e.In P) (k : Nat) :
    (itemOf L keyed e k).In P := by
  cases keyed
  · exact h
  · trivial

/-- The sources of the instances around the content at `L`, and of the instance at `L`. -/
def Up (L : Path) (s : Src) : Prop := s.1 <+: L

/-- The sources of the instances strictly around `L`. -/
def Out (L : Path) (s : Src) : Prop := s.1 <+: L ∧ s.1.length < L.length

/-- The sources of the instances around `L` or in it. -/
def Near (L : Path) (s : Src) : Prop := s.1 <+: L ∨ L <+: s.1

/-- The sources outside of the content at `L`: those of an instance that is neither at `L` nor in it. -/
def Not (L : Path) (s : Src) : Prop := ¬ L <+: s.1

theorem out_up {L : Path} {s : Src} (h : Out L s) : Up L s := h.1

theorem up_near {L : Path} {s : Src} (h : Up L s) : Near L s := .inl h

theorem up_out_snoc {L : Path} {s : Src} (i : Nat) (h : Up L s) : Out (L ++ [i]) s :=
  ⟨h.trans (List.prefix_append ..), by have := h.length_le; simp; omega⟩

theorem out_not {L : Path} {s : Src} (h : Out L s) : Not L s := fun h2 => by
  have := h2.length_le; have := h.2; omega

theorem not_mono {L M : Path} (h : L <+: M) {s : Src} (hs : Not L s) : Not M s := fun h2 => hs (h.trans h2)

theorem near_of_below {L M : Path} (h : L <+: M) {s : Src} (hs : Near M s) : Near L s := by
  rcases hs with hs | hs
  · rcases Nat.le_total s.1.length L.length with hl | hl
    · exact .inl (List.prefix_of_prefix_length_le hs h hl)
    · exact .inr (List.prefix_of_prefix_length_le h hs hl)
  · exact .inr (h.trans hs)

theorem snoc_ne {L X : Path} {i j : Nat} (h1 : L ++ [i] <+: X) (h2 : L ++ [j] <+: X) : i = j := by
  have := List.prefix_of_prefix_length_le h1 h2 (by simp)
  have := this.eq_of_length (by simp)
  simpa using this

/-- What is around or in one part of a fragment is outside of the other parts. -/
theorem near_not {L : Path} {i j : Nat} (h : i ≠ j) {s : Src} (hs : Near (L ++ [i]) s) : Not (L ++ [j]) s := by
  intro h2
  rcases hs with hs | hs
  · exact h (snoc_ne (List.prefix_refl _) (h2.trans hs))
  · exact h (snoc_ne hs h2)

/-! ## What the parts change -/

/-- `S'` is later than `S`, and only sources in the content at `L` have changed. -/
def Within (L : Path) (S S' : Store) : Prop := Ext S S' ∧ Same (Not L) S S'

theorem Within.refl (L : Path) (S : Store) : Within L S S := ⟨.refl S, .refl _ S⟩

theorem Within.trans {L : Path} {a b c : Store} (h1 : Within L a b) (h2 : Within L b c) : Within L a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem Within.up {L M : Path} {a b : Store} (h : Within M a b) (hl : L <+: M) : Within L a b :=
  ⟨h.1, h.2.mono fun _ hs => not_mono hl hs⟩

theorem Within.snoc {L : Path} {i : Nat} {a b : Store} (h : Within (L ++ [i]) a b) : Within L a b :=
  h.up (List.prefix_append ..)

/-- `S'` is later than `S`, and only sources in the parts of the content at `L` whose number has the
    property `Q` have changed. -/
def Parts (L : Path) (Q : Nat → Prop) (S S' : Store) : Prop :=
  Ext S S' ∧ ∀ s, (∀ j, Q j → Not (L ++ [j]) s) → S.val s = S'.val s ∧ S.ver s = S'.ver s

theorem Parts.refl (L : Path) (Q : Nat → Prop) (S : Store) : Parts L Q S S := ⟨.refl S, fun _ _ => ⟨rfl, rfl⟩⟩

theorem Parts.trans {L : Path} {Q : Nat → Prop} {a b c : Store} (h1 : Parts L Q a b) (h2 : Parts L Q b c) :
    Parts L Q a c :=
  ⟨h1.1.trans h2.1, fun s hs => ⟨(h1.2 s hs).1.trans (h2.2 s hs).1, (h1.2 s hs).2.trans (h2.2 s hs).2⟩⟩

theorem Parts.mono {L : Path} {Q R : Nat → Prop} {a b : Store} (h : Parts L Q a b) (hq : ∀ j, Q j → R j) :
    Parts L R a b := ⟨h.1, fun s hs => h.2 s fun j hj => hs j (hq j hj)⟩

theorem Within.parts {L : Path} {i : Nat} {a b : Store} (h : Within (L ++ [i]) a b) : Parts L (· = i) a b :=
  ⟨h.1, fun s hs => h.2 s (hs i rfl)⟩

theorem Parts.within {L : Path} {Q : Nat → Prop} {a b : Store} (h : Parts L Q a b) : Within L a b :=
  ⟨h.1, fun s hs => h.2 s fun _ _ => not_mono (List.prefix_append ..) hs⟩

/-- The parts leave the sources of the instance at `L` and of those around it as they are. -/
theorem Parts.up {L : Path} {Q : Nat → Prop} {a b : Store} (h : Parts L Q a b) : Same (Up L) a b :=
  fun s hs => h.2 s fun j _ => out_not (up_out_snoc j hs)

/-- The parts leave what is around or in another part as it is. -/
theorem Parts.near {L : Path} {Q : Nat → Prop} {a b : Store} {i : Nat} (h : Parts L Q a b) (hi : ¬ Q i) :
    Same (Near (L ++ [i])) a b :=
  fun s hs => h.2 s fun j hj => near_not (fun e => hi (by rw [e]; exact hj)) hs

/-! ## Functions -/

/-- What the statements of a function read (sec-commitdependencies), when it writes nothing. -/
def fnReads (S : Store) (fn : List CAct) : List Dep :=
  fn.flatMap fun a => match a with
    | .log _ e => e.reads S
    | _ => []

theorem runActs_quiet (t : Option Tag) (S : Store) : ∀ fn : List CAct,
    runActs t false fn S = (S, logsOf t S fn, fnReads S fn)
  | [] => rfl
  | .log l e :: as => by simp [runActs, runActs_quiet t S as, logsOf, fnReads]
  | .set s e :: as => by simp [runActs, runActs_quiet t S as, logsOf, fnReads]
  | .skip :: as => by simp [runActs, runActs_quiet t S as, logsOf, fnReads]

theorem runActs_ext (t : Option Tag) (w : Bool) : ∀ (fn : List CAct) (S : Store), Ext S (runActs t w fn S).1
  | [], S => .refl S
  | .log l e :: as, S => runActs_ext t w as S
  | .set s e :: as, S => by
    simp only [runActs]
    split
    · exact (ext_set S s _).trans (runActs_ext t w as _)
    · exact runActs_ext t w as _
  | .skip :: as, S => runActs_ext t w as S

/-- Every source in a function has the property `P`. -/
def CAct.In (P : Src → Prop) : CAct → Prop
  | .log _ e => e.In P
  | .set s e => P s ∧ e.In P
  | .skip => True

theorem act_in {P : Src → Prop} {env : Env} (h : EnvIn P env) (a : Act) : (a.close env).In P := by
  cases a with
  | log l e => exact close_in h e
  | set x e =>
    simp only [Act.close]
    split
    · rename_i s hs
      exact ⟨h _ (List.mem_of_getElem? hs), close_in h e⟩
    · trivial

theorem logs_same {P : Src → Prop} {S S' : Store} (hs : Same P S S') (t : Option Tag) :
    ∀ {fn : List CAct}, (∀ a ∈ fn, a.In P) → logsOf t S fn = logsOf t S' fn ∧ fnReads S fn = fnReads S' fn
  | [], _ => ⟨rfl, rfl⟩
  | a :: as, h => by
    have ih := logs_same hs t (fn := as) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a List.mem_cons_self
    cases a with
    | log l e =>
      have := eval_same hs (e := e) ha
      simp only [logsOf, fnReads, List.filterMap_cons, List.flatMap_cons] at ih ⊢
      rw [ih.1, ih.2, this.1, this.2.2]; exact ⟨rfl, rfl⟩
    | set s e => simpa [logsOf, fnReads] using ih
    | skip => simpa [logsOf, fnReads] using ih

/-- A function whose dependencies are not dirty would read the same. -/
theorem fn_clean {S S' : Store} (he : Ext S S') : ∀ {fn : List CAct}, stale S' (fnReads S fn) = false →
    core (fnReads S fn) = core (fnReads S' fn)
  | [], _ => rfl
  | .log _ e :: as, h => by
    simp only [fnReads, List.flatMap_cons, stale_append, Bool.or_eq_false_iff] at h ⊢
    have := fn_clean he (fn := as) h.2
    simp only [fnReads] at this
    rw [core_append, core_append, reads_clean he h.1, this]
  | .set _ _ :: as, h => by simpa [fnReads] using fn_clean he (fn := as) (by simpa [fnReads] using h)
  | .skip :: as, h => by simpa [fnReads] using fn_clean he (fn := as) (by simpa [fnReads] using h)

theorem fn_stale_same {P : Src → Prop} {S0 S S' : Store} (hs : Same P S S') : ∀ {fn : List CAct},
    (∀ a ∈ fn, a.In P) → stale S (fnReads S0 fn) = stale S' (fnReads S0 fn)
  | [], _ => rfl
  | a :: as, h => by
    have ih := fn_stale_same (S0 := S0) hs (fn := as) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a List.mem_cons_self
    simp only [fnReads, List.flatMap_cons, stale_append] at ih ⊢
    rw [ih]
    cases a with
    | log l e => dsimp only; rw [stale_same hs (e := e) ha]
    | set s e => rfl
    | skip => rfl

theorem close_acts_in {P : Src → Prop} {env : Env} (h : EnvIn P env) (fn : List Act) :
    ∀ a ∈ fn.map (Act.close env), a.In P := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  exact act_in h b

/-! ## Scripts -/

/-- The sources that the script of the instance at `L` can read after `n` declarations and props. -/
def Decl (L : Path) (n : Nat) (s : Src) : Prop := Out L s ∨ (s.1 = L ∧ s.2 < n)

theorem decl_mono {L : Path} {n m : Nat} (h : n ≤ m) {s : Src} : Decl L n s → Decl L m s
  | .inl h' => .inl h'
  | .inr h' => .inr ⟨h'.1, by omega⟩

theorem decl_up {L : Path} {n : Nat} {s : Src} : Decl L n s → Up L s
  | .inl h => h.1
  | .inr h => h.1 ▸ List.prefix_refl _

theorem bind_in {L : Path} {env : Env} (h : EnvIn (Decl L env.length) env) (s : Stmt) :
    EnvIn (Decl L (s.bind L env).length) (s.bind L env) := by
  have h' : EnvIn (Decl L (env.length + 1)) env := h.mono fun _ => decl_mono (Nat.le_succ _)
  cases s with
  | state e =>
    simp only [Stmt.bind, List.length_append, List.length_singleton]
    exact h'.append (.inr ⟨rfl, Nat.lt_succ_self _⟩)
  | derived e =>
    simp only [Stmt.bind, List.length_append, List.length_singleton]
    exact h'.append (e := .memo _ _) (close_in h' e)
  | log l e => exact h
  | eff k l fn td => exact h

theorem bind_length (L : Path) (env : Env) (s : Stmt) : env.length ≤ (s.bind L env).length := by
  cases s <;> simp [Stmt.bind]

theorem scriptEnv_cons (L : Path) (env : Env) (s : Stmt) (ss : List Stmt) :
    scriptEnv L env (s :: ss) = scriptEnv L (s.bind L env) ss := rfl

theorem scriptEnv_in {L : Path} : ∀ {ss : List Stmt} {env : Env}, EnvIn (Decl L env.length) env →
    EnvIn (Decl L (scriptEnv L env ss).length) (scriptEnv L env ss)
  | [], _, h => h
  | s :: ss, _, h => scriptEnv_in (ss := ss) (bind_in h s)

/-- The scope of the template of an instance whose props come from outside. -/
theorem body_env {L : Path} {env : Env} (h : EnvIn (Out L) env) (ss : List Stmt) :
    EnvIn (Up L) (scriptEnv L env ss) :=
  (scriptEnv_in (h.mono fun _ => .inl)).mono fun _ => decl_up

/-- The initial values of the `$state` variables of an instance. -/
def scriptInits (L : Path) : Env → List Stmt → List (Src × CE)
  | _, [] => []
  | env, s :: ss =>
    (match s with
      | .state e => [((L, env.length), e.close env)]
      | _ => []) ++ scriptInits L (s.bind L env) ss

/-- The variables of an instance from number `n` on may change. -/
def Decls (L : Path) (n : Nat) (S S' : Store) : Prop :=
  Ext S S' ∧ ∀ s, ¬ (s.1 = L ∧ n ≤ s.2) → S.val s = S'.val s ∧ S.ver s = S'.ver s

theorem Decls.same {L : Path} {n : Nat} {S S' : Store} (h : Decls L n S S') : Same (Decl L n) S S' :=
  fun s hs => h.2 s fun h2 => by
    rcases hs with hs | hs
    · have := hs.2; rw [h2.1] at this; exact Nat.lt_irrefl _ this
    · omega

theorem Decls.within {L : Path} {n : Nat} {S S' : Store} (h : Decls L n S S') : Within L S S' :=
  ⟨h.1, fun s hs => h.2 s fun h2 => hs (h2.1 ▸ List.prefix_refl _)⟩

/-- **The script of an instance**: what it does is `scriptLog` for the values that it leaves; its effects are
    those of `scriptEffs`, of which the `pre` effects have run and the others have not; and every `$state`
    variable has the value of its initial expression. -/
theorem runScript_ok (L : Path) : ∀ (ss : List Stmt) (j : Nat) (env : Env) (S : Store),
    EnvIn (Decl L env.length) env →
    let r := runScript L j env ss S
    Decls L env.length S r.S ∧ r.evs = scriptLog r.S L j env ss ∧
      r.pres = (scriptEffs true L j env ss).map (fun x => ⟨x, true, false, fnReads r.S x.fn⟩) ∧
      r.lates = (scriptEffs false L j env ss).map (fun x => ⟨x, false, false, []⟩) ∧
      ∀ p ∈ scriptInits L env ss, r.S.val p.1 = p.2.eval r.S
  | [], j, env, S, _ => ⟨⟨.refl S, fun _ _ => ⟨rfl, rfl⟩⟩, rfl, rfl, rfl, by simp [scriptInits]⟩
  | s :: ss, j, env, S, h => by
    have hb := bind_in h s
    have hl := bind_length L env s
    cases s with
    | state e =>
      have ih := runScript_ok L ss (j + 1) _ (S.put (L, env.length) ((e.close env).eval S)) hb
      simp only [runScript, scriptLog, scriptEffs, scriptInits, List.nil_append] at ih ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      have hp : Decls L env.length S (S.put (L, env.length) ((e.close env).eval S)) :=
        ⟨ext_put _ _ _, fun x hx => by
          have : x ≠ (L, env.length) := fun e => hx (by subst e; exact ⟨rfl, Nat.le_refl _⟩)
          simp [Store.put, this]⟩
      have h1' : Decls L env.length S _ :=
        ⟨hp.1.trans h1.1, fun x hx => by
          have a := hp.2 x hx
          have b := h1.2 x fun hx' => hx ⟨hx'.1, Nat.le_trans hl hx'.2⟩
          exact ⟨a.1.trans b.1, a.2.trans b.2⟩⟩
      refine ⟨h1', h2, h3, h4, ?_⟩
      intro p hp'
      rcases List.mem_cons.mp hp' with rfl | hp'
      · have a := (h1.2 (L, env.length) (by simp [Stmt.bind])).1
        have b := (eval_same h1'.same (close_in h e)).1
        dsimp only at a b ⊢
        rw [← a, ← b]
        simp [Store.put]
      · exact h5 p hp'
    | derived e =>
      have ih := runScript_ok L ss (j + 1) _ S hb
      simp only [runScript, scriptLog, scriptEffs, scriptInits, List.nil_append] at ih ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      exact ⟨⟨h1.1, fun x hx => h1.2 x fun hx' => hx ⟨hx'.1, Nat.le_trans hl hx'.2⟩⟩, h2, h3, h4, h5⟩
    | log l e =>
      have ih := runScript_ok L ss (j + 1) _ S hb
      simp only [runScript, scriptLog, scriptEffs, scriptInits, List.nil_append] at ih ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      refine ⟨h1, ?_, h3, h4, h5⟩
      rw [(eval_same h1.same (close_in h e)).1, h2]; rfl
    | eff k l fn td =>
      have ih := runScript_ok L ss (j + 1) _ S hb
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      have hf := logs_same h1.same (some (L, j)) (close_acts_in h fn)
      cases k <;>
        simp only [runScript, scriptLog, scriptEffs, scriptInits, List.nil_append, runPre, specOf,
          runActs_quiet] at h2 h3 h4 h5 ⊢ <;>
        refine ⟨h1, ?_, ?_, ?_, h5⟩ <;> simp_all [Stmt.bind]

end SvelteSSR.Pkg00Front11
