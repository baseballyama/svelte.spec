/-
  Annex D.12 (SvelteElements), package "19-custom-elements-05": the effects of an instance over
  programs. In every state that a program reaches (`EInv`, `reach_inv`), the last run of an effect saw
  the values that the props had at the versions it recorded; after a flush (`flushE_spec`) every effect
  has run with the current value of each prop it reads, at most once in that flush.
-/
import SvelteElements.Pkg19CustomElements05

namespace SvelteElements.Pkg19CustomElements05

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.Pkg19CustomElements03 SvelteElements.Pkg19CustomElements04

variable {V : Type}

theorem ok_inj {α : Type} {a b : α} (h : (pure a : Except V α) = .ok b) : a = b := by
  simpa only [pure, Except.pure, Except.ok.injEq] using h

/-! ## Versions -/

theorem verOf_set (ver : List (String × Nat)) (n m : String) (k : Nat) :
    verOf (setAttr n k ver) m = if m = n then k else verOf ver m := by
  unfold verOf
  split
  · rename_i h; subst h; rw [getAttr_setAttr_same]; rfl
  · rename_i h; rw [getAttr_setAttr_ne _ h]

theorem verOf_bump : ∀ (ns : List String) (ver : List (String × Nat)) (n : String),
    verOf ver n ≤ verOf (bump ns ver) n ∧ (n ∈ ns → verOf ver n < verOf (bump ns ver) n)
  | [], _, _ => ⟨Nat.le_refl _, fun h => by simp at h⟩
  | m :: ns, ver, n => by
    obtain ⟨h1, h2⟩ := verOf_bump ns (setAttr m (verOf ver m + 1) ver) n
    have e : bump (m :: ns) ver = bump ns (setAttr m (verOf ver m + 1) ver) := rfl
    rw [e]
    rw [verOf_set] at h1 h2
    by_cases hn : n = m
    · subst hn
      simp only [↓reduceIte] at h1
      exact ⟨by omega, fun _ => by omega⟩
    · simp only [hn, ↓reduceIte] at h1 h2
      exact ⟨h1, fun h => h2 (List.mem_of_ne_of_mem hn h)⟩

/-- From the versions `ver` and the instance `i` to `ver'` and `i'`: versions only grow, and the
    derived of a prop whose version is the same holds the same value (`Same`). -/
def Adv (P : PComp V) (O : Oracle V) (ver : List (String × Nat)) (i : Inst V)
    (ver' : List (String × Nat)) (i' : Inst V) : Prop :=
  (∀ d, verOf ver d ≤ verOf ver' d) ∧
    ∀ d ∈ P.declared, ∀ c, getAttr d i.cache = some c →
      ∃ c', getAttr d i'.cache = some c' ∧ (verOf ver' d = verOf ver d → Same O c c')

theorem Adv.of_cache (P : PComp V) (O : Oracle V) (ver : List (String × Nat)) (i i' : Inst V)
    (ns : List String) (h : i'.cache = i.cache) : Adv P O ver i (bump ns ver) i' :=
  ⟨fun d => (verOf_bump ns ver d).1, fun _ _ c hc => ⟨c, by rw [h]; exact hc, fun _ => .inl rfl⟩⟩

/-- The evaluation of the derived of a prop. -/
theorem adv_evalProp (P : PComp V) (O : Oracle V) (b : List String) (ver : List (String × Nat))
    (i : Inst V) (n : String) :
    Adv P O ver i (bump (one (evalBump (instComp P b) O i n) n) ver) (evalProp (instComp P b) O i n) := by
  refine ⟨fun d => (verOf_bump _ ver d).1, fun d _ c hc => ?_⟩
  by_cases e : d = n
  · subst e
    unfold evalProp
    split
    · rename_i hs
      refine ⟨_, getAttr_setAttr_same _ _ _, fun hv => .inr ?_⟩
      cases hq : O.sameValue c (instGet (instComp P b) O i.props d) with
      | true => rfl
      | false =>
        have hb : evalBump (instComp P b) O i d = true := by unfold evalBump; rw [hs, hc]; simp [hq]
        rw [hb] at hv
        have := (verOf_bump (one true d) ver d).2 (by simp [one])
        omega
    · exact ⟨c, hc, fun _ => .inl rfl⟩
  · exact ⟨c, (evalProp_cache_ne _ O i n d e).1.trans hc, fun _ => .inl rfl⟩

/-- An assignment of a local prop. -/
theorem adv_assign (P : PComp V) (O : Oracle V) (b : List String) (ver : List (String × Nat))
    (i : Inst V) (n : String) (v : V) :
    Adv P O ver i
      (bump (one (evalBump (instComp P b) O i n || !assignSame (instComp P b) O i n v) n) ver)
      (assignProp (instComp P b) O i n v) := by
  refine ⟨fun d => (verOf_bump _ ver d).1, fun d hd c hc => ?_⟩
  cases hs : assignSame (instComp P b) O i n v with
  | true =>
    have e : assignProp (instComp P b) O i n v = evalProp (instComp P b) O i n := by
      unfold assignSame at hs
      unfold assignProp
      dsimp only
      split at hs
      · rename_i ov ho; simp [ho, hs]
      · cases hs
    rw [e]
    simpa using (adv_evalProp P O b ver i n).2 d hd c hc
  | false =>
    by_cases e : d = n
    · subst e
      have hv : ∃ c', getAttr d (assignProp (instComp P b) O i d v).cache = some c' := by
        unfold assignProp
        dsimp only
        obtain ⟨c', h', _⟩ := (adv_evalProp P O b ver i d).2 d hd c hc
        split <;> split <;> first | exact ⟨_, h'⟩ | exact ⟨_, getAttr_setAttr_same _ _ _⟩
      obtain ⟨c', h'⟩ := hv
      refine ⟨c', h', fun hv => ?_⟩
      have := (verOf_bump (one (evalBump (instComp P b) O i d || !false) d) ver d).2 (by simp [one])
      omega
    · refine ⟨c, ?_, fun _ => .inl rfl⟩
      have h1 := (evalProp_cache_ne (instComp P b) O i n d e).1.trans hc
      unfold assignProp
      dsimp only
      split <;> split <;>
        first | exact h1 | exact (getAttr_setAttr_ne _ e _).trans h1

/-! ## The invariant -/

/-- The last run of each effect of the instance `i` saw, for every prop it reads, a version and a
    value; when the prop still has that version its derived holds the same value. -/
def EffOk (K : EComp V) (O : Oracle V) (ver : List (String × Nat)) (log : List (Run V)) (i : Inst V) :
    Prop :=
  ∀ k r, lastRun log k i.gen = some r → ∀ e, K.effects[k]? = some e → ∀ d ∈ K.deps e,
    ∃ sv v, getAttr d r.saw = some (sv, v) ∧ sv ≤ verOf ver d ∧
      (sv = verOf ver d → ∃ c, getAttr d i.cache = some c ∧ Same O v c)

theorem dep_declared {K : EComp V} {e : Eff} {d : String} (h : d ∈ K.deps e) : d ∈ K.declared :=
  (isDeclared_iff K.toComp d).mp (List.mem_filter.mp h).2

theorem EffOk.adv {K : EComp V} {O : Oracle V} (T : SameTrans O) {ver ver' : List (String × Nat)}
    {log : List (Run V)} {i i' : Inst V} (h : EffOk K O ver log i) (hg : i'.gen = i.gen)
    (ha : Adv K.toPComp O ver i ver' i') : EffOk K O ver' log i' := by
  intro k r hr e he d hd
  rw [hg] at hr
  obtain ⟨sv, v, h1, h2, h3⟩ := h k r hr e he d hd
  have hle := ha.1 d
  refine ⟨sv, v, h1, by omega, fun hs => ?_⟩
  obtain ⟨c, hc, hv⟩ := h3 (by omega)
  obtain ⟨c', hc', hs'⟩ := ha.2 d (dep_declared hd) c hc
  exact ⟨c', hc', hv.trans T (hs' (by omega))⟩

/-- What holds of a state between the parts of a step. -/
structure Pre (K : EComp V) (O : Oracle V) (z : ESt V) : Prop where
  inst : ∀ i, z.x.h.inst = some i →
    InstOk (instComp K.toPComp z.x.bound) O i ∧ i.gen < z.x.h.nextGen
  own : ∀ d ∈ K.defs, getAttr d.name z.x.h.own = none
  ownE : ∀ e ∈ K.exports, defOf K.defs e.1 = none → getAttr e.1 z.x.h.own = none
  sync : InSync K.toPComp O z.x
  gens : ∀ r ∈ z.log, r.gen < z.x.h.nextGen
  eff : ∀ i, z.x.h.inst = some i → EffOk K O z.ver z.log i

/-- What holds of a state after every program: `Pre`, and nothing is pending for the instance when no
    microtask flush is queued (`Inv`). -/
structure EInv (K : EComp V) (O : Oracle V) (z : ESt V) : Prop extends Pre K O z where
  clean : ∀ i, z.x.h.inst = some i → Task.flush ∉ z.x.h.queue →
    Clean (instComp K.toPComp z.x.bound) O i

theorem EInv.base {K : EComp V} {O : Oracle V} {z : ESt V} (h : EInv K O z) : Inv K.toPComp O z.x :=
  ⟨h.inst, h.clean, h.own⟩

theorem EInv.of {K : EComp V} {O : Oracle V} {z : ESt V} (h : Inv K.toPComp O z.x)
    (ho : ∀ e ∈ K.exports, defOf K.defs e.1 = none → getAttr e.1 z.x.h.own = none)
    (hs : InSync K.toPComp O z.x) (hg : ∀ r ∈ z.log, r.gen < z.x.h.nextGen)
    (he : ∀ i, z.x.h.inst = some i → EffOk K O z.ver z.log i) : EInv K O z :=
  ⟨⟨h.inst, h.own, ho, hs, hg, he⟩, h.clean⟩

theorem EInv.new (K : EComp V) (O : Oracle V) : EInv K O ESt.new :=
  .of (Inv.new _ O) (fun _ _ _ => rfl) (sync_new _ O) (fun _ h => by cases h)
    (fun _ h => by cases h)

/-! ## The runs of a flush -/

theorem mem_order (K : EComp V) (k : Nat) : k ∈ K.order ↔ k < K.effects.length := by
  unfold EComp.order
  simp only [List.mem_append, List.mem_filter, List.mem_range]
  cases (K.effects[k]?).any (·.eager) <;> simp

theorem order_nodup (K : EComp V) : K.order.Nodup := by
  unfold EComp.order
  rw [List.nodup_append]
  refine ⟨List.nodup_range.filter _, List.nodup_range.filter _, fun a ha b hb e => ?_⟩
  subst e
  have h1 := (List.mem_filter.mp ha).2
  have h2 := (List.mem_filter.mp hb).2
  rw [h1] at h2; cases h2

theorem getAttr_map_mem {W : Type} (f : String → W) (n : String) :
    ∀ l : List String, n ∈ l → getAttr n (l.map fun m => (m, f m)) = some (f n)
  | [], h => by simp at h
  | m :: l, h => by
    simp only [List.map_cons, getAttr]
    by_cases e : m = n
    · subst e; simp
    · simp only [e, ↓reduceIte]
      exact getAttr_map_mem f n l (List.mem_of_ne_of_mem (Ne.symm e) h)

/-- The last run of an effect after the runs of `runsOf`: its new run when it was due, the one before
    otherwise. -/
theorem lastRun_runs (K : EComp V) (O : Oracle V) (b : List String) (i : Inst V)
    (ver : List (String × Nat)) (log : List (Run V)) (ks : List Nat) (k : Nat) :
    lastRun ((runsOf K O b i ver log ks).reverse ++ log) k i.gen =
      if k ∈ ks ∧ due K ver log i.gen k = true then some (runOf K O b i ver k)
      else lastRun log k i.gen := by
  have hmem : ∀ r, r ∈ (runsOf K O b i ver log ks).reverse ↔
      ∃ m, (m ∈ ks ∧ due K ver log i.gen m = true) ∧ runOf K O b i ver m = r := by
    intro r
    simp only [runsOf, List.mem_reverse, List.mem_map, List.mem_filter]
  unfold lastRun
  rw [List.find?_append]
  split
  · rename_i h
    cases hf : (runsOf K O b i ver log ks).reverse.find? fun r => r.eff == k && r.gen == i.gen with
    | none =>
      have := List.find?_eq_none.mp hf _ ((hmem _).mpr ⟨k, h, rfl⟩)
      simp [runOf] at this
    | some r =>
      obtain ⟨m, _, hr⟩ := (hmem r).mp (List.mem_of_find?_eq_some hf)
      have hk := List.find?_some hf
      subst hr
      simp only [runOf, beq_self_eq_true, Bool.and_true, beq_iff_eq] at hk
      subst hk; rfl
  · rename_i h
    have hf : (runsOf K O b i ver log ks).reverse.find? (fun r => r.eff == k && r.gen == i.gen) = none := by
      rw [List.find?_eq_none]
      intro r hr
      obtain ⟨m, hm, rfl⟩ := (hmem r).mp hr
      simp only [runOf, beq_self_eq_true, Bool.and_true, beq_iff_eq]
      rintro rfl; exact h hm
    rw [hf]; rfl

theorem runOf_saw (K : EComp V) (O : Oracle V) (b : List String) (i : Inst V)
    (ver : List (String × Nat)) (k : Nat) (e : Eff) (he : K.effects[k]? = some e) (d : String)
    (hd : d ∈ K.deps e) :
    getAttr d (runOf K O b i ver k).saw = some (verOf ver d, valOf K O b i d) := by
  unfold runOf
  simp only [he, Option.elim_some]
  exact getAttr_map_mem (fun d => (verOf ver d, valOf K O b i d)) d _ hd

/-- Every effect of the instance has run, and its last run saw the current value of every prop that it
    reads (or a value that the equality of the prop does not distinguish from it). -/
def UpToDate (K : EComp V) (O : Oracle V) (z : ESt V) (i : Inst V) : Prop :=
  ∀ k e, K.effects[k]? = some e → ∃ r, lastRun z.log k i.gen = some r ∧
    ∀ d ∈ K.deps e, ∃ sv v, getAttr d r.saw = some (sv, v) ∧ Same O v (valOf K O z.x.bound i d)

theorem runs_eff (K : EComp V) (O : Oracle V) (b : List String) (i : Inst V)
    (ver : List (String × Nat)) (log : List (Run V)) (ks : List Nat) :
    (runsOf K O b i ver log ks).map (·.eff) = ks.filter (due K ver log i.gen) := by
  simp [runsOf, runOf, Function.comp_def]

/-- Flush() with the effects of the instance (sec-flush), from a state between the parts of a step. -/
theorem flushE_spec (K : EComp V) (O : Oracle V) (E : EqLaws O) (z z' : ESt V) (hz : Pre K O z)
    (h : flushE K O z = .ok z') :
    EInv K O z' ∧ z'.x.bound = z.x.bound ∧ z'.exps = z.exps ∧ z'.x.h.queue = z.x.h.queue ∧
      z'.x.h.nextGen = z.x.h.nextGen ∧
      (z.x.h.inst = none → z'.x.h.inst = none) ∧
      ∀ i, z.x.h.inst = some i → ∃ i', z'.x.h.inst = some i' ∧ i'.gen = i.gen ∧ i'.props = i.props ∧
        (∀ n, valOf K O z'.x.bound i' n = valOf K O z.x.bound i n) ∧
        (∀ n ∈ K.declared, getAttr n i'.shown = some (valOf K O z'.x.bound i' n)) ∧
        UpToDate K O z' i' ∧
        ∃ new : List (Run V), z'.log = new.reverse ++ z.log ∧ (new.map (·.eff)).Nodup ∧
          ∀ r ∈ new, r.gen = i.gen := by
  unfold flushE at h
  obtain ⟨y, hy, h⟩ := except_bind_ok h
  obtain ⟨hf, hb⟩ := flushP_ok hy
  obtain ⟨f1, f2, f3, f4, f5⟩ := flush_frame _ O _ _ hf
  obtain ⟨v1, v2⟩ := inv_flush K.toPComp O E z.x y hz.inst hz.own hy
  have hsy : InSync K.toPComp O y := sync_flush K.toPComp O z.x y z.x.h rfl hf hb hz.sync
  cases hi : z.x.h.inst with
  | none =>
    rw [hi] at h
    have h := ok_inj h
    subst h
    have hn : y.h.inst = none := by rw [f5 hi]; exact hi
    refine ⟨.of v1 (fun e he hd => by show getAttr e.1 y.h.own = none; rw [f1]; exact hz.ownE e he hd)
      hsy (fun r hr => by show r.gen < y.h.nextGen; rw [f2]; exact hz.gens r hr)
      (fun i hi => by
        have hi : y.h.inst = some i := hi
        rw [hn] at hi; cases hi), hb, rfl, f4, f2, fun _ => hn, fun i hi => by cases hi⟩
  | some i =>
    rw [hi] at h
    have h := ok_inj h
    generalize hver : bump (K.declared.filter (evalBump (instComp K.toPComp z.x.bound) O i)) z.ver = ver
      at h
    obtain ⟨hok, hgen⟩ := hz.inst i hi
    obtain ⟨i', a1, a2, a3, a4, _, a6, a7⟩ := flush_inst _ O E.same _ _ i hi hok hf
    have hvb : ∀ n, valOf K O y.bound i' n = valOf K O z.x.bound i n := fun n => by
      unfold valOf; rw [hb]; exact a4 n
    -- a version that did not grow: the derived held the current value
    have hsame : ∀ d ∈ K.declared, ∀ c, getAttr d i.cache = some c → verOf ver d = verOf z.ver d →
        Same O c (valOf K O z.x.bound i d) := by
      intro d hd c hc hv
      cases hs : i.stale.contains d with
      | false => exact .inl (cache_eq_cur _ O i d c hs hc).symm
      | true =>
        have hcur : valOf K O z.x.bound i d = instGet (instComp K.toPComp z.x.bound) O i.props d := by
          unfold valOf cur; rw [hs]; rfl
        rw [hcur]
        cases hq : O.sameValue c (instGet (instComp K.toPComp z.x.bound) O i.props d) with
        | true => exact .inr hq
        | false =>
          exfalso
          have hb : evalBump (instComp K.toPComp z.x.bound) O i d = true := by
            unfold evalBump; rw [hs, hc]; simp [hq]
          have := (verOf_bump (K.declared.filter (evalBump (instComp K.toPComp z.x.bound) O i))
            z.ver d).2 (List.mem_filter.mpr ⟨hd, hb⟩)
          rw [hver] at this
          omega
    have hle : ∀ d, verOf z.ver d ≤ verOf ver d := fun d => by rw [← hver]; exact (verOf_bump _ _ d).1
    -- the last run of every effect after the flush
    have hup : ∀ k e, K.effects[k]? = some e → ∃ r,
        lastRun ((runsOf K O z.x.bound i ver z.log K.order).reverse ++ z.log) k i.gen = some r ∧
        ∀ d ∈ K.deps e, ∃ v, getAttr d r.saw = some (verOf ver d, v) ∧
          Same O v (valOf K O z.x.bound i d) := by
      intro k e he
      have hk : k ∈ K.order := (mem_order K k).mpr (by
        rcases Nat.lt_or_ge k K.effects.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at he; cases he)
      rw [lastRun_runs]
      cases hd : due K ver z.log i.gen k with
      | true =>
        simp only [hk, and_self, ↓reduceIte]
        exact ⟨_, rfl, fun d hd => ⟨_, runOf_saw K O z.x.bound i ver k e he d hd, .inl rfl⟩⟩
      | false =>
        simp only [Bool.false_eq_true, and_false, ↓reduceIte]
        unfold due at hd
        rw [he] at hd
        simp only at hd
        cases hl : lastRun z.log k i.gen with
        | none => rw [hl] at hd; cases hd
        | some r =>
          rw [hl] at hd
          simp only at hd
          refine ⟨r, rfl, fun d hdd => ?_⟩
          obtain ⟨sv, v, g1, g2, g3⟩ := hz.eff i hi k r hl e he d hdd
          have hq := List.any_eq_false.mp hd d hdd
          rw [g1] at hq
          simp only [Option.map_some, bne_iff_ne, ne_eq, Option.some.injEq, Decidable.not_not] at hq
          have h1 := hle d
          obtain ⟨c, hc, hvc⟩ := g3 (by omega)
          exact ⟨v, by rw [g1, hq], hvc.trans E.same (hsame d (dep_declared hdd) c hc (by omega))⟩
    subst h
    refine ⟨.of v1 (fun e he hd => by show getAttr e.1 y.h.own = none; rw [f1]; exact hz.ownE e he hd)
      hsy (fun r hr => ?_) (fun j hj => ?_), hb, rfl, f4, f2, (fun h => by cases h), fun j hj => ?_⟩
    · show r.gen < y.h.nextGen
      rw [f2]
      rcases List.mem_append.mp hr with hr | hr
      · simp only [runsOf, List.mem_reverse, List.mem_map] at hr
        obtain ⟨_, _, rfl⟩ := hr
        exact hgen
      · exact hz.gens r hr
    · have hj' : y.h.inst = some j := hj
      rw [a1] at hj'; cases hj'
      intro k r hr e he d hd
      rw [a3] at hr
      obtain ⟨r', h1, h2⟩ := hup k e he
      have hr' : lastRun ((runsOf K O z.x.bound i ver z.log K.order).reverse ++ z.log) k i.gen = some r := hr
      rw [h1] at hr'; cases hr'
      obtain ⟨v, h3, h4⟩ := h2 d hd
      refine ⟨_, v, h3, Nat.le_refl _, fun _ => ?_⟩
      obtain ⟨c, hc⟩ := a7.cached d (dep_declared hd)
      refine ⟨c, hc, ?_⟩
      have h5 := cache_eq_cur (instComp K.toPComp z.x.bound) O i' d c (a6.fresh d (dep_declared hd)) hc
      rw [← h5, a4 d]; exact h4
    · cases hj
      refine ⟨i', a1, a3, a2, hvb, fun n hn => ?_, fun k e he => ?_,
        ⟨runsOf K O z.x.bound i ver z.log K.order, rfl, ?_, ?_⟩⟩
      · show _ = some (valOf K O y.bound i' n)
        unfold valOf; rw [hb]; exact a6.shown n hn
      · obtain ⟨r, h1, h2⟩ := hup k e he
        refine ⟨r, by rw [a3]; exact h1, fun d hd => ?_⟩
        obtain ⟨v, h3, h4⟩ := h2 d hd
        exact ⟨_, v, h3, by show Same O v (valOf K O y.bound i' d); rw [hvb]; exact h4⟩
      · rw [runs_eff]; exact (order_nodup K).filter _
      · intro r hr
        simp only [runsOf, List.mem_map] at hr
        obtain ⟨_, _, rfl⟩ := hr; rfl

theorem Pre.queue {K : EComp V} {O : Oracle V} {z : ESt V} (h : Pre K O z) (q : List Task) :
    Pre K O { z with x := { z.x with h := { z.x.h with queue := q } } } :=
  ⟨h.inst, h.own, h.ownE, h.sync.congr rfl rfl, h.gens, h.eff⟩

/-- `flushSync()`: as a flush, and no microtask flush is queued after it. -/
theorem flushSyncE_spec (K : EComp V) (O : Oracle V) (E : EqLaws O) (z z' : ESt V) (hz : Pre K O z)
    (h : flushSyncE K O z = .ok z') :
    EInv K O z' ∧ z'.x.bound = z.x.bound ∧ z'.exps = z.exps ∧ Task.flush ∉ z'.x.h.queue ∧
      z'.x.h.nextGen = z.x.h.nextGen ∧
      (z.x.h.inst = none → z'.x.h.inst = none) ∧
      ∀ i, z.x.h.inst = some i → ∃ i', z'.x.h.inst = some i' ∧ i'.gen = i.gen ∧ i'.props = i.props ∧
        (∀ n, valOf K O z'.x.bound i' n = valOf K O z.x.bound i n) ∧
        (∀ n ∈ K.declared, getAttr n i'.shown = some (valOf K O z'.x.bound i' n)) ∧
        UpToDate K O z' i' ∧
        ∃ new : List (Run V), z'.log = new.reverse ++ z.log ∧ (new.map (·.eff)).Nodup ∧
          ∀ r ∈ new, r.gen = i.gen := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := flushE_spec K O E _ z' (hz.queue _) h
  exact ⟨h1, h2, h3, by rw [h4]; simp, h5⟩

/-! ## Writes -/

theorem writeB_cache (P : PComp V) (O : Oracle V) (x : PHost V) (i : Inst V) (n : String) (v : V) :
    ∃ i', (writeB P O x i n v).h.inst = some i' ∧ i'.gen = i.gen ∧ i'.cache = i.cache ∧
      i'.props = setAttr n v i.props := by
  obtain ⟨_, _, _, _, _, _, i', w1, w2, _, w4, w5, _⟩ := writeB_spec P O x i n v
  exact ⟨i', w1, w4, w5, w2⟩

/-- The state after the setter of a declared prop has assigned it, before its Flush(). -/
theorem writeRef_pre (K : EComp V) (O : Oracle V) (E : EqLaws O) (z : ESt V) (hz : Pre K O z)
    (i : Inst V) (hi : z.x.h.inst = some i) (n : String) (v : V) :
    Pre K O { z with x := writeRef K.toPComp O z.x i n v,
                     ver := bump (one (refBump K.toPComp O z.x.bound i n v) n) z.ver } := by
  obtain ⟨o1, o2⟩ := hz.inst i hi
  obtain ⟨w1, w2, _, _, w5⟩ := ok_writeRef K.toPComp O E z.x i n v o1 o2
  have hng : (writeRef K.toPComp O z.x i n v).h.nextGen = z.x.h.nextGen := by
    unfold writeRef
    split
    · exact (writeB_spec K.toPComp O z.x i n v).2.2.2.2.2.1
    · rfl
  refine ⟨w5, fun d hd => by show getAttr _ (writeRef _ O z.x i n v).h.own = _; rw [w2]; exact hz.own d hd,
    fun e he hd => by show getAttr _ (writeRef _ O z.x i n v).h.own = _; rw [w2]; exact hz.ownE e he hd,
    ?_, fun r hr => by show r.gen < (writeRef _ O z.x i n v).h.nextGen; rw [hng]; exact hz.gens r hr, ?_⟩
  · show InSync K.toPComp O (writeRef K.toPComp O z.x i n v)
    unfold writeRef
    split
    · exact sync_writeB _ O E.safe z.x i hi n v hz.sync
    · rename_i hb
      exact sync_local _ O z.x _ i hi n (localV K.toPComp n v) (by simpa using hb) rfl rfl hz.sync
  · intro j hj
    have hj : (writeRef K.toPComp O z.x i n v).h.inst = some j := hj
    show EffOk K O (bump _ z.ver) z.log j
    unfold writeRef at hj
    unfold refBump
    split at hj
    · rename_i hb
      obtain ⟨i', e1, e2, e3, _⟩ := writeB_cache K.toPComp O z.x i n v
      rw [e1] at hj; cases hj
      exact (hz.eff i hi).adv E.same e2 (.of_cache _ O _ _ _ _ e3)
    · rename_i hb
      cases hj
      rw [ite_eq_right hb]
      exact (hz.eff i hi).adv E.same (assignProp_props _ O i n _).2.2
        (adv_assign K.toPComp O z.x.bound z.ver i n _)

/-- The setter of the accessor of a declared prop (sec-custom-element-accessors). -/
theorem accessE_inv (K : EComp V) (O : Oracle V) (E : EqLaws O) (z z' : ESt V) (hz : EInv K O z)
    (n : String) (v : V) (h : accessE K O z n v = .ok z') : EInv K O z' := by
  unfold accessE at h
  split at h
  · rw [← ok_inj h]; exact hz
  · rename_i i hi
    exact (flushSyncE_spec K O E _ z' (writeRef_pre K O E z hz.toPre i hi n _) h).1

theorem recordE_inv (K : EComp V) (O : Oracle V) (E : EqLaws O) (z : ESt V) (hz : EInv K O z)
    (n : String) (v : V) : EInv K O (recordE K O z n v) := by
  unfold recordE
  split
  · exact hz
  · rename_i i hi
    obtain ⟨b, _, _, b3, _, b5, _⟩ := writeB_spec K.toPComp O z.x i n v
    obtain ⟨i', e1, e2, e3, _⟩ := writeB_cache K.toPComp O z.x i n v
    refine .of (inv_writeB _ O E z.x i hi n v hz.base)
      (fun e he hd => by show getAttr _ (writeB _ O z.x i n v).h.own = _; rw [b3]; exact hz.ownE e he hd)
      (sync_writeB _ O E.safe z.x i hi n v hz.sync)
      (fun r hr => by show r.gen < (writeB _ O z.x i n v).h.nextGen; rw [b5]; exact hz.gens r hr)
      (fun j hj => ?_)
    have hj : (writeB K.toPComp O z.x i n v).h.inst = some j := hj
    rw [e1] at hj; cases hj
    exact (hz.eff i hi).adv E.same e2 (.of_cache _ O _ _ _ _ e3)

theorem assignE_inv (K : EComp V) (O : Oracle V) (E : EqLaws O) (z : ESt V) (hz : EInv K O z)
    (n : String) (v : V) : EInv K O (assignE K O z n v) := by
  unfold assignE
  split
  · exact hz
  · rename_i i hi
    split
    · have hfr : (assignP K.toPComp O z.x n v).h.own = z.x.h.own ∧
          (assignP K.toPComp O z.x n v).h.nextGen = z.x.h.nextGen ∧
          ∀ j, (assignP K.toPComp O z.x n v).h.inst = some j → j.gen = i.gen ∧
            Adv K.toPComp O z.ver i (bump (one (refBump K.toPComp O z.x.bound i n v) n) z.ver) j := by
        unfold assignP refBump
        simp only [hi]
        split
        · obtain ⟨_, _, _, b3, _, b5, _⟩ := writeB_spec K.toPComp O z.x i n v
          obtain ⟨i', e1, e2, e3, _⟩ := writeB_cache K.toPComp O z.x i n v
          refine ⟨b3, b5, fun j hj => ?_⟩
          rw [e1] at hj; cases hj
          exact ⟨e2, .of_cache _ O _ _ _ _ e3⟩
        · have hin : (selfAssign (instComp K.toPComp z.x.bound) O z.x.h n (localV K.toPComp n v)).inst =
              some (assignProp (instComp K.toPComp z.x.bound) O i n (localV K.toPComp n v)) := by
            unfold selfAssign; rw [hi]; dsimp only; split
            · rfl
            · rw [schedule_inst]
          refine ⟨?_, ?_, fun j hj => ?_⟩
          · unfold selfAssign; rw [hi]; dsimp only; split
            · rfl
            · exact (schedule_frame _).2.2.1
          · unfold selfAssign; rw [hi]; dsimp only; split
            · rfl
            · exact (schedule_frame _).2.2.2.2.2
          · have hj := hin.symm.trans hj
            cases hj
            exact ⟨(assignProp_props _ O i n _).2.2, adv_assign K.toPComp O z.x.bound z.ver i n _⟩
      obtain ⟨p1, p2, p3⟩ := hfr
      refine .of (inv_assign _ O E z.x n v hz.base)
        (fun e he hd => by show getAttr _ (assignP _ O z.x n v).h.own = _; rw [p1]; exact hz.ownE e he hd)
        (sync_assign _ O E.safe z.x n v hz.sync)
        (fun r hr => by show r.gen < (assignP _ O z.x n v).h.nextGen; rw [p2]; exact hz.gens r hr)
        (fun j hj => ?_)
      obtain ⟨q1, q2⟩ := p3 j hj
      exact (hz.eff i hi).adv E.same q1 q2
    · exact hz

theorem readE_inv (K : EComp V) (O : Oracle V) (E : EqLaws O) (z : ESt V) (hz : EInv K O z)
    (n : String) : EInv K O (readE K O z n) := by
  unfold readE
  split
  · exact hz
  · rename_i i hi
    obtain ⟨o1, o2⟩ := hz.inst i hi
    obtain ⟨p1, _, p3, _⟩ := evalProp_props (instComp K.toPComp z.x.bound) O i n
    refine ⟨⟨fun j hj => ?_, hz.own, hz.ownE, fun j hj m hm => ?_, hz.gens, fun j hj => ?_⟩,
      fun j hj hq => ?_⟩ <;> cases hj
    · exact ⟨ok_evalProp _ O E.same i n o1, by rw [p3]; exact o2⟩
    · obtain ⟨s1, s2⟩ := hz.sync i hi m hm
      refine ⟨s1, ?_⟩
      show Agree O (cur (instComp K.toPComp z.x.bound) O _ m) (instGet (instComp K.toPComp z.x.bound) O _ m)
      rw [cur_evalProp, p1]; exact s2
    · exact (hz.eff i hi).adv E.same p3 (adv_evalProp K.toPComp O z.x.bound z.ver i n)
    · exact clean_eval _ O i n (hz.clean i hi hq)

theorem setExportE_inv (K : EComp V) (O : Oracle V) (z : ESt V) (hz : EInv K O z)
    (e : String) (v : V) : EInv K O (setExportE z e v) := by
  unfold setExportE
  split
  · exact ⟨⟨hz.inst, hz.own, hz.ownE, hz.sync, hz.gens, hz.eff⟩, hz.clean⟩
  · exact hz

theorem setObj_inv (K : EComp V) (O : Oracle V) (E : EqLaws O) (z z' : ESt V) (hz : EInv K O z)
    (n : String) (v : V) (h : setObj K O z n v = .ok z') : EInv K O z' := by
  unfold setObj at h
  split at h
  · exact accessE_inv K O E z z' hz _ v h
  · split at h
    · rw [← ok_inj h]; exact assignE_inv K O E z hz _ v
    · rw [← ok_inj h]; exact setExportE_inv K O z hz _ v
  · rw [← ok_inj h]; exact hz

/-! ## The prototype of the element class -/

theorem fold_set_ne {W A : Type} (key : A → String) (f : A → W) (n : String) :
    ∀ (l : List A) (o : List (String × W)), (∀ a ∈ l, key a ≠ n) →
      getAttr n (l.foldl (fun o a => setAttr (key a) (f a) o) o) = getAttr n o
  | [], _, _ => rfl
  | a :: l, o, h => by
    rw [List.foldl_cons, fold_set_ne key f n l _ fun b hb => h b (List.mem_cons_of_mem _ hb)]
    exact getAttr_setAttr_ne _ (h a (List.mem_cons_self ..)).symm _

theorem fold_set_mem {W A : Type} (key : A → String) (f : A → W) (n : String) (w : W)
    (hf : ∀ a, key a = n → f a = w) :
    ∀ (l : List A) (o : List (String × W)), (∃ a ∈ l, key a = n) →
      getAttr n (l.foldl (fun o a => setAttr (key a) (f a) o) o) = some w
  | [], _, h => by obtain ⟨_, h, _⟩ := h; simp at h
  | a :: l, o, h => by
    rw [List.foldl_cons]
    by_cases hl : ∃ b ∈ l, key b = n
    · exact fold_set_mem key f n w hf l _ hl
    · rw [fold_set_ne key f n l _ fun b hb e => hl ⟨b, hb, e⟩]
      obtain ⟨b, hb, e⟩ := h
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [← hf b e, ← e]; exact getAttr_setAttr_same _ _ _
      · exact absurd ⟨b, hb, e⟩ hl

/-- sec-createcustomelementclass step 4: the prototype has an accessor for each prop of the
    definition. -/
theorem proto_prop (K : EComp V) (n : String) (h : (defOf K.defs n).isSome = true) :
    getAttr n (proto K) = some ⟨some (.host n), some (.host n), false⟩ := by
  unfold proto
  rw [fold_set_ne (fun e : String × Export V => e.1) (fun e => (⟨some (.hostExport e.1), none, false⟩ : Desc)) n]
  · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨h1, h2⟩ := defOf_some_mem hd
    refine fold_set_mem (fun d : PropDef => d.name)
      (fun d => (⟨some (.host d.name), some (.host d.name), false⟩ : Desc)) n _ (fun a ha => by rw [ha]) _ _
      ⟨d, h1, h2⟩
  · intro e he heq
    have := (List.mem_filter.mp he).2
    rw [heq] at this
    simp only [Option.isNone_iff_eq_none] at this
    rw [this] at h; cases h

/-- sec-createcustomelementclass step 5: for an export that is not a prop of the definition the
    prototype has an accessor property with a getter and no setter. -/
theorem proto_export (K : EComp V) (n : String) (hd : defOf K.defs n = none)
    (h : ∃ e ∈ K.exports, e.1 = n) :
    getAttr n (proto K) = some ⟨some (.hostExport n), none, false⟩ := by
  unfold proto
  obtain ⟨e, he, rfl⟩ := h
  exact fold_set_mem (fun e : String × Export V => e.1) (fun e => (⟨some (.hostExport e.1), none, false⟩ : Desc))
    e.1 _ (fun a ha => by rw [ha]) _ _ ⟨e, List.mem_filter.mpr ⟨he, by simp [hd]⟩, rfl⟩

theorem proto_none (K : EComp V) (n : String) (hd : defOf K.defs n = none)
    (h : ∀ e ∈ K.exports, e.1 ≠ n) : getAttr n (proto K) = none := by
  unfold proto
  rw [fold_set_ne (fun e : String × Export V => e.1) (fun e => (⟨some (.hostExport e.1), none, false⟩ : Desc)) n _ _
    fun e he => h e (List.mem_filter.mp he).1,
    fold_set_ne (fun d : PropDef => d.name) (fun d => (⟨some (.host d.name), some (.host d.name), false⟩ : Desc)) n _ _
    fun d hd' => defOf_none_ne hd d hd']
  rfl

theorem Pre.data {K : EComp V} {O : Oracle V} {z : ESt V} (h : EInv K O z) (ds : List (String × V)) :
    EInv K O { z with x := { z.x with h := { z.x.h with data := ds } } } :=
  ⟨⟨h.inst, h.own, h.ownE, h.sync.congr rfl rfl, h.gens, h.eff⟩, h.clean⟩

theorem hostSet_inv (K : EComp V) (O : Oracle V) (E : EqLaws O) (z z' : ESt V) (hz : EInv K O z)
    (n : String) (v : V) (h : hostSet K O z n v = .ok z') : EInv K O z' := by
  unfold hostSet at h
  dsimp only at h
  split at h
  · rw [← ok_inj h]; exact Pre.data hz _
  · split at h
    · exact setObj_inv K O E _ z' (Pre.data hz _) n _ h
    · rw [← ok_inj h]; exact recordE_inv K O E _ (Pre.data hz _) n _

theorem elemSet_inv (K : EComp V) (O : Oracle V) (E : EqLaws O) (z z' : ESt V) (hz : EInv K O z)
    (n : String) (v : V) (h : elemSet K O z n v = .ok z') : EInv K O z' := by
  have hown : ((∃ w, getAttr n z.x.h.own = some w) ∨ getAttr n (proto K) = none) →
      EInv K O { z with x := { z.x with h := { z.x.h with own := setAttr n v z.x.h.own } } } := by
    intro hn
    have key : ∀ m, getAttr m z.x.h.own = none → getAttr m (proto K) ≠ none →
        getAttr m (setAttr n v z.x.h.own) = none := by
      intro m hm hp
      refine (getAttr_setAttr_ne _ ?_ _).trans hm
      rintro rfl
      rcases hn with ⟨w, hw⟩ | hn
      · rw [hm] at hw; cases hw
      · exact hp hn
    refine ⟨⟨hz.inst, fun d hd => key _ (hz.own d hd) ?_, fun e he hd => key _ (hz.ownE e he hd) ?_,
      hz.sync.congr rfl rfl, hz.gens, hz.eff⟩, hz.clean⟩
    · rw [proto_prop K d.name]
      · simp
      · cases hdo : defOf K.defs d.name with
        | some _ => rfl
        | none => exact absurd rfl (defOf_none_ne hdo d hd)
    · rw [proto_export K e.1 hd ⟨e, he, rfl⟩]; simp
  unfold elemSet at h
  dsimp only at h
  split at h
  · rename_i w hw
    rw [← ok_inj h]; exact hown (.inl ⟨_, by assumption⟩)
  · rename_i hw hp
    rw [← ok_inj h]; exact hown (.inr (by assumption))
  · split at h
    · exact hostSet_inv K O E z z' hz _ v h
    · rw [← ok_inj h]; exact hz

/-! ## Attributes and creation -/

theorem changeAttr_frame (P : PComp V) (O : Oracle V) (x y : PHost V) (n : String) (s : Option String)
    (h : changeAttr P O x n s = .ok y) :
    y.h.own = x.h.own ∧ y.h.nextGen = x.h.nextGen ∧
      ∀ j, y.h.inst = some j → ∃ i, x.h.inst = some i ∧ j.gen = i.gen ∧ j.cache = i.cache := by
  unfold changeAttr at h
  dsimp only at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, fun j hj => ⟨j, hj, rfl, rfl⟩⟩
  · split at h
    · unfold attrChanged at h
      obtain ⟨v, _, h⟩ := except_bind_ok h
      dsimp only at h
      split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, fun j hj => ⟨j, hj, rfl, rfl⟩⟩
      · rename_i i hi
        have h := ok_inj h
        subst h
        obtain ⟨_, _, _, b3, _, b5, _⟩ := writeB_spec P O _ i (propNameL P.low P.defs (lower n)) v
        obtain ⟨i', e1, e2, e3, _⟩ := writeB_cache P O _ i (propNameL P.low P.defs (lower n)) v
        refine ⟨b3, b5, fun j hj => ?_⟩
        rw [e1] at hj; cases hj
        exact ⟨i, hi, e2, e3⟩
    · rw [← ok_inj h]; exact ⟨rfl, rfl, fun j hj => ⟨j, hj, rfl, rfl⟩⟩

/-- The first runs of the effects of a new instance. -/
theorem born_inv (K : EComp V) (O : Oracle V) (z : ESt V) (y : PHost V) (hy : Inv K.toPComp O y)
    (hs : InSync K.toPComp O y) (g : ∀ r ∈ z.log, r.gen < z.x.h.nextGen)
    (ho : ∀ e ∈ K.exports, defOf K.defs e.1 = none → getAttr e.1 y.h.own = none)
    (hng : z.x.h.nextGen ≤ y.h.nextGen)
    (hi : ∀ i, y.h.inst = some i → z.x.h.nextGen ≤ i.gen ∧ i.stale = []) :
    EInv K O (born K O z y) ∧ (born K O z y).x = y ∧ (born K O z y).ver = z.ver ∧
      ∀ i, y.h.inst = some i → (born K O z y).exps = initExports K i.props := by
  unfold born
  split
  · rename_i hn
    exact ⟨.of hy ho hs (fun r hr => Nat.lt_of_lt_of_le (g r hr) hng) (fun i h => by
      have h : y.h.inst = some i := h
      rw [hn] at h; cases h), rfl, rfl, fun i h => by rw [hn] at h; cases h⟩
  · rename_i i hin
    obtain ⟨g1, g2⟩ := hi i hin
    unfold firstRuns
    simp only [hin]
    refine ⟨.of hy ho hs (fun r hr => ?_) (fun j hj => ?_), trivial, trivial, fun j hj => by cases hj; rfl⟩
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [runsOf, List.mem_reverse, List.mem_map] at hr
        obtain ⟨_, _, rfl⟩ := hr
        exact (hy.inst i hin).2
      · exact Nat.lt_of_lt_of_le (g r hr) hng
    · have hj : y.h.inst = some j := hj
      rw [hin] at hj; cases hj
      intro k r hr e he d hd
      rw [lastRun_runs] at hr
      split at hr
      · cases hr
        refine ⟨_, _, runOf_saw K O y.bound i z.ver k e he d hd, Nat.le_refl _, fun _ => ?_⟩
        obtain ⟨c, hc⟩ := (hy.inst i hin).1.cached d (dep_declared hd)
        exact ⟨c, hc, .inl (cache_eq_cur _ O i d c (by rw [g2]; rfl) hc)⟩
      · unfold lastRun at hr
        have h1 := g r (List.mem_of_find?_eq_some hr)
        have h2 := List.find?_some hr
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        omega

theorem microE_inv (K : EComp V) (O : Oracle V) (E : EqLaws O) (z z' : ESt V) (hz : EInv K O z)
    (h : microE K O z = .ok z') : EInv K O z' := by
  unfold microE at h
  split at h
  · rw [← ok_inj h]; exact hz
  · rename_i t ts hq
    cases t with
    | flush => exact (flushE_spec K O E _ z' (hz.toPre.queue ts) h).1
    | destroy =>
      have h := ok_inj h
      subst h
      have hb : Inv K.toPComp O { z.x with h := destroy { z.x.h with queue := ts } } :=
        inv_task K.toPComp O E z.x _ .destroy ts hq rfl hz.base
      have hs : InSync K.toPComp O { z.x with h := destroy { z.x.h with queue := ts } } :=
        sync_task K.toPComp O { z.x with h := { z.x.h with queue := ts } } _ .destroy rfl
          (hz.sync.congr rfl rfl)
      refine .of hb ?_ hs ?_ ?_ <;> dsimp only [destroy] <;> split
      · exact hz.ownE
      · exact hz.ownE
      · exact hz.gens
      · exact hz.gens
      · intro i hi; cases hi
      · exact hz.eff
    | create =>
      obtain ⟨y, hy, h⟩ := except_bind_ok h
      have hb : Inv K.toPComp O y := inv_task K.toPComp O E z.x y .create ts hq hy hz.base
      split at h
      · rename_i hc
        obtain ⟨c1, c2⟩ := (Bool.and_eq_true _ _).mp hc
        obtain ⟨_, r, _, _, _, a4, a5, _, a7, _, _⟩ :=
          create_full K.toPComp O { z.x with h := { z.x.h with queue := ts } } y (by simpa using c2) c1
            hz.own hy
        rw [← ok_inj h]
        refine (born_inv K O _ y hb ?_ hz.gens
          (fun e he hd => by rw [a7]; exact hz.ownE e he hd) (by rw [a5]; exact Nat.le_succ _)
          (fun i hi => ?_)).1
        · exact sync_create K.toPComp O _ y hy (hz.sync.congr rfl rfl)
        · rw [a4] at hi; cases hi; exact ⟨Nat.le_refl _, rfl⟩
      · rename_i hc
        have he := create_noop K.toPComp O _ y (by simpa only [Bool.not_eq_true] using hc) hy
        subst he
        rw [← ok_inj h]
        exact .of hb hz.ownE (hz.sync.congr rfl rfl) hz.gens hz.eff

/-! ## Programs -/

theorem stepE_inv (K : EComp V) (O : Oracle V) (E : EqLaws O) (z z' : ESt V) (s : EStep V)
    (hz : EInv K O z) (h : stepE K O z s = .ok z') : EInv K O z' := by
  cases s with
  | attr n s =>
    obtain ⟨y, hy, h⟩ := except_bind_ok h
    rw [← ok_inj h]
    obtain ⟨f1, f2, f3⟩ := changeAttr_frame K.toPComp O z.x y n s hy
    refine .of (inv_attr K.toPComp O E z.x y n s hy hz.base)
      (fun e he hd => by show getAttr _ y.h.own = _; rw [f1]; exact hz.ownE e he hd)
      (sync_attr K.toPComp O E.safe z.x y n s hy hz.sync)
      (fun r hr => by show r.gen < y.h.nextGen; rw [f2]; exact hz.gens r hr) (fun j hj => ?_)
    obtain ⟨i, hi, e1, e2⟩ := f3 j hj
    exact (hz.eff i hi).adv E.same e1 (.of_cache _ O _ _ _ _ e2)
  | elem n v => exact elemSet_inv K O E z z' hz n v h
  | obj n v => exact setObj_inv K O E z z' hz n v h
  | assign n v => rw [← ok_inj h]; exact assignE_inv K O E z hz n v
  | «export» e v => rw [← ok_inj h]; exact setExportE_inv K O z hz e v
  | record n v => rw [← ok_inj h]; exact recordE_inv K O E z hz n v
  | read n => rw [← ok_inj h]; exact readE_inv K O E z hz n
  | connect =>
    rw [← ok_inj h]
    have hx : (connectP z.x).h.own = z.x.h.own ∧ (connectP z.x).h.nextGen = z.x.h.nextGen ∧
        (connectP z.x).h.inst = z.x.h.inst ∧ (connectP z.x).bound = z.x.bound ∧
        (Task.flush ∉ (connectP z.x).h.queue → Task.flush ∉ z.x.h.queue) := by
      unfold connectP connect
      dsimp only
      split <;> exact ⟨rfl, rfl, rfl, rfl, fun h => by simpa using h⟩
    obtain ⟨x1, x2, x3, x4, x5⟩ := hx
    refine .of (hz.base.congr x3 x4 x2 x1 x5)
      (fun e he hd => by show getAttr _ (connectP z.x).h.own = _; rw [x1]; exact hz.ownE e he hd)
      (hz.sync.congr x3 x4) (fun r hr => by show r.gen < (connectP z.x).h.nextGen; rw [x2]; exact hz.gens r hr)
      (fun j hj => hz.eff j (x3.symm.trans hj))
  | disconnect =>
    rw [← ok_inj h]
    exact .of (hz.base.congr rfl rfl rfl rfl fun h => by
      have h : Task.flush ∉ z.x.h.queue ++ [Task.destroy] := h
      simpa using h) hz.ownE (hz.sync.congr rfl rfl) hz.gens hz.eff
  | micro => exact microE_inv K O E z z' hz h
  | flush => exact (flushSyncE_spec K O E z z' hz.toPre h).1

theorem runE_inv (K : EComp V) (O : Oracle V) (E : EqLaws O) :
    ∀ (ss : List (EStep V)) (z z' : ESt V), EInv K O z → runE K O z ss = .ok z' → EInv K O z'
  | [], z, z', hz, h => by rw [← ok_inj h]; exact hz
  | s :: ss, z, z', hz, h => by
    obtain ⟨y, h1, h2⟩ := except_bind_ok h
    exact runE_inv K O E ss y z' (stepE_inv K O E z y s hz h1) h2

/-- What `mount` and `hydrate` make (sec-mount): an instance with the given props record, whose DOM
    shows its props, and whose flush is pending. -/
theorem mountE_spec (K : EComp V) (O : Oracle V) (hd : K.defs = []) (stateful : Bool)
    (props : List (String × V)) (z : ESt V) (h : mountE K O stateful props = .ok z) :
    EInv K O z ∧ Task.flush ∈ z.x.h.queue ∧
      z.x.bound = (if stateful then boundAt K.toPComp props else []) ∧
      ∃ i r, z.x.h.inst = some i ∧ initRecord K.toPComp O z.x.bound props = .ok r ∧
        i.props = r ∧ z.exps = initExports K r ∧
        ∀ n, valOf K O z.x.bound i n = instGet (instComp K.toPComp z.x.bound) O r n ∧
          (n ∈ K.declared → getAttr n i.shown = some (valOf K O z.x.bound i n)) := by
  unfold mountE at h
  dsimp only at h
  generalize hb : (if stateful then boundAt K.toPComp props else []) = b at h ⊢
  obtain ⟨r, hr, h⟩ := except_bind_ok h
  have h := ok_inj h
  obtain ⟨n1, n2⟩ := clean_new (instComp K.toPComp b) O 0 r
  have hb' : ∀ n, b.contains n = true → K.isDeclared n = true := by
    intro n hn
    rw [← hb] at hn
    split at hn
    · unfold boundAt at hn
      have := (List.mem_filter.mp (List.contains_iff_mem.mp hn)).1
      exact (isDeclared_iff K.toComp n).mpr this
    · simp at hn
  have hin : (schedule { (Host.new : Host V) with
      inst := some (Inst.mk' (instComp K.toPComp b) O 0 r), nextGen := 1 }).inst =
      some (Inst.mk' (instComp K.toPComp b) O 0 r) := schedule_inst _
  obtain ⟨_, _, s3, _, _, s6⟩ := schedule_frame { (Host.new : Host V) with
      inst := some (Inst.mk' (instComp K.toPComp b) O 0 r), nextGen := 1 }
  obtain ⟨b1, b2, _, b4⟩ := born_inv K O ESt.new ⟨schedule { (Host.new : Host V) with
      inst := some (Inst.mk' (instComp K.toPComp b) O 0 r), nextGen := 1 }, b⟩
    ⟨fun i hi => by
        have hi := hin.symm.trans hi; cases hi
        exact ⟨n1, by show 0 < (schedule _).nextGen; rw [s6]; exact Nat.one_pos⟩,
      fun i hi _ => by have hi := hin.symm.trans hi; cases hi; exact n2,
      fun d hd' => by rw [hd] at hd'; simp at hd'⟩
    (fun i hi n hn => by
      have hi := hin.symm.trans hi; cases hi
      exact ⟨hb' n hn, .inl (cur_mk' _ O 0 r n)⟩)
    (fun r hr => by cases hr)
    (fun e _ _ => by show getAttr e.1 (schedule _).own = none; rw [s3]; rfl)
    (Nat.zero_le _) (fun i hi => by have hi := hin.symm.trans hi; cases hi; exact ⟨Nat.le_refl _, rfl⟩)
  rw [h] at b1 b2 b4
  have bb : z.x.bound = b := by rw [b2]
  refine ⟨b1, by rw [b2]; exact flush_mem_schedule _, bb, _, r, by rw [b2]; exact hin, by rw [bb]; exact hr,
    rfl, b4 _ hin, fun n => ⟨by rw [bb]; exact cur_mk' _ O 0 r n, fun hn => ?_⟩⟩
  rw [bb]; exact n2.shown n hn

/-- Every state that a program reaches satisfies the invariant. -/
theorem reach_inv (O : Oracle V) (E : EqLaws O) (K : EComp V) (z : ESt V) (h : Reach O K z) :
    EInv K O z := by
  cases h with
  | host _ h => exact runE_inv K O E _ _ z (.new K O) h
  | mount h1 h2 => exact runE_inv _ O E _ _ z (mountE_spec _ O rfl _ _ _ h1).1 h2

end SvelteElements.Pkg19CustomElements05
