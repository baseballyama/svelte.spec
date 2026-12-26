/-
  Annex D.1, package 04-state-07: what the operations of a program keep, over any sequence of them.

  * `Act`, `runActs`: the operations that a program performs (reads, assignments, deletions, `push`, declarations and
    assignments of variables, new objects, the start and the end of the run of a reaction), each in its own `try`.
  * `Holds`: a property has a source whose current value is `v`. `Holds.run`: any operations that do not touch the property keep
    it; `Holds.read`: a read returns `v` and does nothing else; `set_holds`: an assignment of an object establishes it;
    `get_holds`: so does the first read.
  * `target_unchanged` (req state.proxy.target-unchanged).
  * `get_deep` (req state.proxy.get-deep), `shared_initial` (req state.proxy.shared-initial).
  * `stored_state`, `stored_assign`, `stored_prop` (req state.proxy.idempotent, req state.proxy.idempotent-wrapper): a value that
    CreateStateProxy returns unchanged is what the variable or the property holds afterwards.

  Clause references: sec-createstateproxy, sec-stateproxyget, sec-stateproxyset, sec-stateproxydelete, sec-set, sec-get,
  sec-initializestatevariable.
-/
import SvelteReactivity.Pkg04State07Foot
import SvelteReactivity.Rows46FinQuiet
import SvelteReactivity.Rows46FinDefine

namespace SvelteReactivity.Pkg04State07

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.Pkg04State06 (bind_ok bind_err getS_exec getVar_run changes_or_same Gets)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type}

/-- An operation of a program on values that it has computed. -/
inductive Act (P : Type) where
  | get (o : XJ P) (k : PKey)
  | set (o : XJ P) (k : PKey) (v : XJ P)
  | del (o : XJ P) (k : PKey)
  | push (o v : XJ P)
  | declare (raw : Bool) (v : XJ P)
  | assign (s : Nat) (raw : Bool) (v : XJ P)
  | alloc (o : HObj P)
  | enter (k : RK)
  | leave

variable [DecidableEq P] (E : Env P)

/-- The operation, without its result. -/
def Act.run : Act P → M P Unit
  | .get o k => fun h => (vGet E o k h).bind (fun r => .ret (.ok () r.mem))
  | .set o k v => fun h => (setVal E o k v h).bind (fun r => .ret (.ok () r.mem))
  | .del o k => fun h => (delVal E o k h).bind (fun r => .ret (.ok () r.mem))
  | .push o v => fun h => (pushVal E o v h).bind (fun r => .ret (.ok () r.mem))
  | .declare raw v => fun h => (stateVar E raw v h).bind (fun r => .ret (.ok () r.mem))
  | .assign s raw v => fun h => (setVarX E s raw v h).bind (fun r => .ret (.ok () r.mem))
  | .alloc o => fun h => (allocObj o h).bind (fun r => .ret (.ok () r.mem))
  | .enter k => fun h => .ret (.ok () (startRun k h))
  | .leave => fun h => .ret (.ok () (endRun h))

/-- The operations in order. -/
def runActs : List (Act P) → M P Unit
  | [] => M.pure ()
  | a :: as => M.bind (a.run E) (fun _ => runActs as)

/-- The operation stays in an area that has every proxy: the properties and variables that it may write, and the ordinary object
  that it writes. -/
def Act.Within (A : Area) : Act P → Prop
  | .get o k => ∀ i, proxyOf E o = some i → A.key i k
  | .set o k _ => (∀ i, proxyOf E o = some i → ∀ k', touches k k' → A.key i k') ∧ ∀ i, o = .ho i → A.obj i
  | .del o k => (∀ i, proxyOf E o = some i → A.key i k) ∧ ∀ i, o = .ho i → A.obj i
  | .push o _ => (∀ i, proxyOf E o = some i → A.key i .length ∧ ∀ n, A.key i (.idx n)) ∧ ∀ i, o = .ho i → A.obj i
  | .assign s _ _ => A.var s
  | _ => True

variable {E} {A : Area}

theorem foot_ctx {h h' : H P} (h1 : h'.prx = h.prx) (h2 : h'.nsrc = h.nsrc) (h3 : h'.inits = h.inits) (h4 : h'.objs = h.objs) :
    Grow E A h h' :=
  .of h1 (by rw [h2]; exact Nat.le_refl _) ⟨[], by rw [h3, List.append_nil], fun _ h => absurd h List.not_mem_nil⟩
    (fun i o ho _ => by rw [h4]; exact ho) (fun hp => ⟨by rw [h1]; exact hp.1, hp.2.imp id (fun hc => by rw [h4]; exact hc)⟩)

theorem Act.foot (hE : EnvFoot E) (ha : ∀ j, A.prx j) {a : Act P} (hw : a.Within E A) : FootOp E A (a.run E) := by
  have hin : ∀ v : XJ P, In E A v := fun v m _ => ha m
  intro h
  cases a with
  | get o k => exact .attempt (.vGet hE (hin o) hw)
  | set o k v => exact .attempt (.setVal hE (hin o) hw.1 (hin v) (fun i hi => ⟨hw.2 i hi, ha⟩))
  | del o k => exact .attempt (.delVal hE (hin o) hw.1 (fun i hi => ⟨hw.2 i hi, ha⟩))
  | push o v => exact .attempt (.pushVal hE (hin o) hw.1 (hin v) (fun i hi => ⟨hw.2 i hi, ha⟩))
  | declare raw v => exact .attempt (.stateVar (hin v))
  | assign s raw v => exact .attempt (.setVarX hw (hin v))
  | alloc o => exact .attempt (.alloc ha)
  | enter k => exact .ret (foot_ctx rfl rfl rfl rfl)
  | leave => exact .ret (foot_ctx rfl rfl rfl rfl)

theorem runActs_foot (hE : EnvFoot E) (ha : ∀ j, A.prx j) : ∀ {as : List (Act P)}, (∀ a ∈ as, a.Within E A) → FootOp E A (runActs E as)
  | [], _, h => .pure _
  | a :: as, hw, h => .bind (Act.foot hE ha (hw a (.head _)) h) (fun _ h' _ =>
      runActs_foot hE ha (fun b hb => hw b (.tail _ hb)) h')

theorem pre_all (ha : ∀ j, A.prx j) (h : H P) : Pre E A h := ⟨fun j _ => ha j, .inl ha⟩

/-- What a run with a footprint keeps: the memory grows, and a source outside the area is not changed. -/
theorem Foot.exec {α : Type} {eq : Nat → SV P → SV P → Bool} {h : H P} {p : Prg (SV P) (Res P α)} (hf : Foot E A h p) (hp : Pre E A h) (σ : Nat → SV P) :
    Grow E A h (p.exec eq σ).1.mem ∧ ∀ s, s < h.nsrc → ¬ A.Has h s → ¬ p.Changes eq s σ ∧
      cur (p.exec eq σ).1.mem (p.exec eq σ).2.2 s = cur h σ s := by
  obtain ⟨h1, h2⟩ := hf hp
  have g := Prg.All.exec eq σ p h2
  refine ⟨g, fun s hs hn => ?_⟩
  have hq : ¬ p.Changes eq s σ := Wr.quiet eq (fun v hv => hv.1.elim hn (fun h3 => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hs h3))) p σ h1
  refine ⟨hq, ?_⟩
  have h3 := (changes_or_same (eq := eq) s p σ).resolve_left hq
  obtain ⟨l, h4, h5⟩ := g.inits
  unfold cur M.resolve
  rw [h3]
  cases σ s <;> simp only
  rw [h4]
  exact initOf_append s h.nsrc hs _ _ (fun q hq => (h5 q hq).1)

/-! ### The target object -/

/-- **No operation on a state proxy modifies its target** (req state.proxy.target-unchanged), nor any other ordinary object: over any
  sequence of reads, assignments, deletions and `push` through state proxies, assignments of variables and runs of
  reactions, an object that the program does not write itself keeps its properties and its length. `hw` says that no operation
  of the sequence is an assignment to the object `t` itself. -/
theorem target_unchanged (hE : EnvFoot E) {t : Nat} {o : HObj P} {as : List (Act P)}
    (hw : ∀ a ∈ as, (∀ k v, a ≠ .set (.ho t) k v) ∧ (∀ k, a ≠ .del (.ho t) k) ∧ ∀ v, a ≠ .push (.ho t) v)
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) {h : H P} (ht : h.objs[t]? = some o) :
    ((runActs E as h).exec eq σ).1.mem.objs[t]? = some o := by
  let A : Area := ⟨fun _ => True, fun _ _ => True, fun _ => True, fun i => i ≠ t⟩
  have ha : ∀ j, A.prx j := fun _ => trivial
  have := runActs_foot (A := A) hE ha (as := as) (fun a hm => by
    obtain ⟨h1, h2, h3⟩ := hw a hm
    cases a with
    | set o k v => exact ⟨fun _ _ _ _ => trivial, fun i hi hh => h1 k v (by rw [hi]; exact congrArg (fun x => Act.set (.ho x) k v) hh)⟩
    | del o k => exact ⟨fun _ _ => trivial, fun i hi hh => h2 k (by rw [hi]; exact congrArg (fun x => Act.del (.ho x) k) hh)⟩
    | push o v => exact ⟨fun _ _ => ⟨trivial, fun _ => trivial⟩, fun i hi hh => h3 v (by rw [hi]; exact congrArg (fun x => Act.push (.ho x) v) hh)⟩
    | get o k => exact fun _ _ => trivial
    | assign s raw v => trivial
    | _ => trivial) h
  exact (this.exec (eq := eq) (pre_all ha h) σ).1.objs t o ht (fun h => h rfl)

/-! ### A property that holds a value -/

/-- The property `k` of the state proxy `i` has the source `s`. -/
def SrcAt (h : H P) (i : Nat) (k : PKey) (s : Nat) : Prop := ∃ r, prxAt h i = some r ∧ srcOf r.sources k = some s ∧ s < h.nsrc

/-- The property `k` of the state proxy `i` has a source, and its current value is `v`. -/
def Holds (h : H P) (σ : Nat → SV P) (i : Nat) (k : PKey) (v : XJ P) : Prop := ∃ s, SrcAt h i k s ∧ val h σ s = v

/-- The area of everything but the property `k` of the proxy `i`, whose source is `s`. -/
def but (i : Nat) (k : PKey) (s : Nat) : Area := ⟨fun _ => True, fun j k' => ¬ (j = i ∧ k' = k), fun x => x ≠ s, fun _ => True⟩

theorem nodup_proxy {h : H P} (hw : WF E h) {i j : Nat} {r r' : PR P} (hr : prxAt h i = some r) (hr' : prxAt h j = some r')
    {s : Nat} (hs : s ∈ r.version :: r.sources.map (·.2)) (hs' : s ∈ r'.version :: r'.sources.map (·.2)) : i = j := by
  have key : ∀ (l : List (PR P)) (i j : Nat) (r r' : PR P), l[i]? = some r → l[j]? = some r' → (allSrcs l).Nodup →
      s ∈ r.version :: r.sources.map (·.2) → s ∈ r'.version :: r'.sources.map (·.2) → i = j := by
    intro l
    induction l with
    | nil => intro i j r r' hr; simp at hr
    | cons a l ih =>
      have hmem : ∀ (j : Nat) (r : PR P), l[j]? = some r → s ∈ r.version :: r.sources.map (·.2) → s ∈ allSrcs l := fun j r hr hs => by
        rcases List.mem_cons.1 hs with rfl | hs
        · exact (allSrcs_mem hr).1
        · obtain ⟨ks, h1, rfl⟩ := List.mem_map.1 hs; exact (allSrcs_mem hr).2 ks h1
      intro i j r r' hr hr' hn hs hs'
      simp only [allSrcs] at hn
      obtain ⟨hn1, hn2, hn3⟩ := List.nodup_append.1 hn
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          simp at hr hr'; subst hr
          exact absurd rfl (hn3 s hs s (hmem j r' hr' hs'))
      | succ i =>
        cases j with
        | zero =>
          simp at hr hr'; subst hr'
          exact absurd rfl (hn3 s hs' s (hmem i r hr hs))
        | succ j => simp at hr hr'; rw [ih i j r r' hr hr' hn2 hs hs']
  exact key h.prx i j r r' hr hr' hw.nodup hs hs'

theorem mem_unique : ∀ {l : List (PKey × Nat)}, (l.map (·.2)).Nodup → ∀ {k k' : PKey} {s : Nat}, (k, s) ∈ l → (k', s) ∈ l → k = k'
  | [], _, _, _, _, h, _ => absurd h List.not_mem_nil
  | (a, b) :: l, hn, k, k', s, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h1 with h1 | h1 <;> rcases List.mem_cons.1 h2 with h2 | h2
    · cases h1; cases h2; rfl
    · cases h1; exact absurd (List.mem_map.2 ⟨_, h2, rfl⟩) hn.1
    · cases h2; exact absurd (List.mem_map.2 ⟨_, h1, rfl⟩) hn.1
    · exact mem_unique hn.2 h1 h2

/-- The source of a property belongs to no other property and is no [[Version]]. -/
theorem not_has_but {h : H P} (hw : WF E h) {i s : Nat} {k : PKey} (hs : SrcAt h i k s) : ¬ (but i k s).Has h s := by
  obtain ⟨r, hr, hs, _⟩ := hs
  have hm := Rows46Gap.srcOf_mem _ _ _ hs
  have hin : s ∈ r.version :: r.sources.map (·.2) := List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hm, rfl⟩)
  rintro (⟨j, r', hr', h1⟩ | h1)
  · have hij : i = j := nodup_proxy hw hr hr' hin (by
      rcases h1 with ⟨_, h1⟩ | ⟨k', _, h1⟩
      · rw [h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, h1, rfl⟩))
    subst hij
    rw [hr] at hr'; cases hr'
    rcases h1 with ⟨_, h1⟩ | ⟨k', hk, h1⟩
    · exact StateExt.Rows46Fin.version_ne_src E h hw _ r hr k s hs h1.symm
    · have := StateExt.Rows46Fin.nodup_block h.prx _ r hr hw.nodup
      exact hk ⟨rfl, (mem_unique (List.nodup_cons.1 this).2 h1 hm)⟩
  · exact h1 rfl

theorem SrcAt.grow {h h' : H P} {i s : Nat} {k : PKey} (hs : SrcAt h i k s) (g : Grow E A h h') : SrcAt h' i k s := by
  obtain ⟨r, h1, h2, h3⟩ := hs
  obtain ⟨r', c1, _, _, _, _, c6, _⟩ := g.keep i r h1
  exact ⟨r', c1, c6 k s h2, Nat.lt_of_lt_of_le h3 g.nsrc⟩

/-- A run that does not touch a property leaves its value. -/
theorem Holds.foot {α : Type} {eq : Nat → SV P → SV P → Bool} {h : H P} {σ : Nat → SV P} (hw : WF E h) {i s : Nat} {k : PKey} {v : XJ P}
    (hs : SrcAt h i k s) (hv : val h σ s = v) {p : Prg (SV P) (Res P α)} (hf : Foot E (but i k s) h p) :
    SrcAt (p.exec eq σ).1.mem i k s ∧ val (p.exec eq σ).1.mem (p.exec eq σ).2.2 s = v := by
  obtain ⟨g, h1⟩ := hf.exec (eq := eq) (pre_all (fun _ => trivial) h) σ
  have hlt := hs
  obtain ⟨r, _, _, hlt⟩ := hlt
  refine ⟨hs.grow g, ?_⟩
  unfold val
  rw [(h1 s hlt (not_has_but hw hs)).2]; exact hv

/-- **A property keeps its value until it is assigned**, whatever else the program does in between, in any number of runs of reactions. -/
theorem Holds.run (hE : EnvFoot E) {eq : Nat → SV P → SV P → Bool} {h : H P} {σ : Nat → SV P} (hw : WF E h) {i s : Nat} {k : PKey} {v : XJ P}
    (hs : SrcAt h i k s) (hv : val h σ s = v) {as : List (Act P)} (ha : ∀ a ∈ as, a.Within E (but i k s)) :
    SrcAt ((runActs E as h).exec eq σ).1.mem i k s ∧ val ((runActs E as h).exec eq σ).1.mem ((runActs E as h).exec eq σ).2.2 s = v :=
  Holds.foot hw hs hv (runActs_foot hE (fun _ => trivial) ha h)

/-- A read of a property with a source returns its value and does nothing else. -/
theorem Holds.read {h : H P} {σ : Nat → SV P} {i : Nat} {k : PKey} {v : XJ P} (hv : Holds h σ i k v) {o : XJ P} (ho : proxyOf E o = some i)
    (eq : Nat → SV P → SV P → Bool) : ∃ B, (vGet E o k h).exec eq σ = (.ok v h, B, σ) := by
  obtain ⟨s, ⟨r, h1, h2, _⟩, rfl⟩ := hv
  exact Pkg04State06.vGet_source σ ho h1 h2

/-! ### The first read, and an assignment -/

/-- The value of a new source is its initial value. -/
theorem new_cur {h h' : H P} {σ : Nat → SV P} (hf : Fresh h σ) (own : Bool) (v : SV P)
    (hi : h'.inits = h.inits ++ [(h.nsrc, v)]) : cur h' σ h.nsrc = v := by
  unfold cur M.resolve
  rw [hf.unset _ (Nat.le_refl _)]
  simp only
  rw [hi]
  have : ∀ (l : List (Nat × SV P)), (∀ q ∈ l, q.1 < h.nsrc) → M.initOf (l ++ [(h.nsrc, v)]) h.nsrc = v := by
    intro l
    induction l with
    | nil => intro _; simp [M.initOf]
    | cons a l ih =>
      intro hl
      have := hl a (.head _)
      simp only [List.cons_append, M.initOf]
      rw [ite_eq_right (Nat.ne_of_lt this)]
      exact ih (fun q hq => hl q (.tail _ hq))
  exact this _ hf.inits

theorem createProp_val {i : Nat} {k : PKey} {v : SV P} {h : H P} {r : PR P} (hr : prxAt h i = some r) {σ : Nat → SV P} (hf : Fresh h σ) :
    ∃ h', createProp i k v h = .ret (.ok h.nsrc h') ∧ prxAt h' i = some { r with sources := r.sources ++ [(k, h.nsrc)] } ∧
      cur h' σ h.nsrc = v ∧ h'.nsrc = h.nsrc + 1 ∧ h'.objs = h.objs ∧ h'.prx.length = h.prx.length ∧
      (∀ j, j ≠ i → prxAt h' j = prxAt h j) ∧ ∀ t, t < h.nsrc → cur h' σ t = cur h σ t := by
  obtain ⟨own, hown⟩ : ∃ own, (match prxAt h i with | some r => ownAs h r.born | none => false) = own := ⟨_, rfl⟩
  let h1 : H P := { h with nsrc := h.nsrc + 1, owned := if own then h.owned ++ [h.nsrc] else h.owned, inits := h.inits ++ [(h.nsrc, v)] }
  have e : createProp i k v h = .ret (.ok h.nsrc (addSrcH i k h.nsrc h1)) := by
    unfold createProp
    simp only [hr] at hown ⊢
    rw [hown]
    simp only [M.bind, M.newSrc, Prg.bind, addSource_eq, M.pure]
    rfl
  have hp : addSrcH i k h.nsrc h1 = { h1 with prx := lset h.prx i { r with sources := r.sources ++ [(k, h.nsrc)] } } := by
    unfold addSrcH
    have : prxAt h1 i = some r := hr
    rw [this]
  refine ⟨_, e, by rw [hp]; exact lset_self h.prx i _ r hr, new_cur hf own v (by rw [hp]), by rw [hp], by rw [hp], by rw [hp]; exact lset_length _ _ _,
    fun j hj => by rw [hp]; exact lset_getElem?_ne h.prx i j _ hj, fun t ht => ?_⟩
  unfold cur M.resolve
  cases σ t <;> simp only
  rw [hp]
  exact initOf_append t h.nsrc ht _ _ (fun q hq => by cases List.mem_singleton.1 hq; exact Nat.le_refl _)

theorem tHas_of_gop (hL : TLaws E.T) {os : List (HObj P)} {t : XJ P} {k : PKey} {d : Desc P} (h : tGop E os t k = some d) : tHas E os t k = true := by
  cases t with
  | ext a => exact hL.own_has a k d h
  | ho a => simp [tHas, h]
  | _ => cases h

/-- **The first read of a data property** (steps 4 and 5 of sec-stateproxyget): it gives CreateStateProxy of the value `x` that
  the target has, created as if by the reaction in which the proxy was created, and the property holds that value from
  then on. -/
theorem get_holds (hL : TLaws E.T) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {h : H P} {σ : Nat → SV P} (hf : Fresh h σ) {r : PR P} (hr : prxAt h i = some r) {k : PKey}
    (hs : srcOf r.sources k = none) {x : XJ P} {e c : Bool} (hx : tGop E h.objs r.target k = some (.data x true e c)) (eq : Nat → SV P → SV P → Bool) :
    ∃ pv h1 h' B, proxifyO E (ownAs h r.born) x h = .ret (.ok pv h1) ∧ (∀ j r', j ≠ i → prxAt h1 j = some r' → prxAt h' j = some r') ∧
      h'.prx.length = h1.prx.length ∧ h'.objs = h.objs ∧ (vGet E o k h).exec eq σ = (.ok pv h', B, σ) ∧
      ((∃ s, prxAt h' i = some { r with sources := r.sources ++ [(k, s)] }) ∧ ∀ t, t < h1.nsrc → val h' σ t = val h1 σ t) ∧ Holds h' σ i k pv := by
  have ht : tracked E h.objs r.target k = true := by simp [tracked, hx]
  have hh : tHas E h.objs r.target k = true := tHas_of_gop hL hx
  let A : Area := ⟨fun _ => True, fun _ _ => True, fun _ => True, fun _ => True⟩
  obtain ⟨v, h1, e1, e2, _, g, hv⟩ := initial_grow (E := E) (A := A) (pre_all (fun _ => trivial) h) r.born r.target k (.inr ht)
  obtain ⟨x', w', e', c', h2, pv, rfl, h3⟩ := hv.resolve_left (fun h => by rw [hh] at h; cases h.1)
  rw [hx] at h2; cases h2
  have hf1 : Fresh h1 σ := by
    have := (fresh_proxifyO E (ownAs h r.born) x).app (eq := eq) hf
    rw [h3] at this; exact this
  have hr1 : prxAt h1 i = some r := by
    obtain ⟨pv', h1', e4, h4⟩ := Pkg04State06.proxifyO_ret (E := E) (ownAs h r.born) x h
    rw [h3] at e4; cases e4; exact h4 i r hr
  obtain ⟨h', e5, h5, h6, h7, h8, h9, h10⟩ := createProp_val (k := k) (v := .js pv) hr1 hf1
  have hp : vGet E o k h = M.bind (M.getS h1.nsrc) (fun v => M.pure (decode v)) h' := by
    unfold vGet
    rw [ho]
    simp only [pget, hr, hs, ht, Bool.or_true, ite_true]
    show M.bind (initial E r.born r.target k (tHas E h.objs r.target k)) _ h = _
    simp only [M.bind, e1, Prg.bind, e5]
  have hval : val h' σ h1.nsrc = pv := by unfold val; rw [h6]; rfl
  obtain ⟨a1, a2, _⟩ := getVar_run (eq := eq) h' σ h1.nsrc
  refine ⟨pv, h1, h', ((getVar h1.nsrc h').exec eq σ).2.1, h3, fun j r' hj hr' => ?_, h9, h8.trans e2, ?_, ⟨⟨_, h5⟩, fun t ht => by unfold val; rw [h10.2 t ht]⟩,
    h1.nsrc, ⟨_, h5, Pkg04State06.srcOf_append hs, by rw [h7]; exact Nat.lt_succ_self _⟩, hval⟩
  · rw [h10.1 j hj]; exact hr'
  · rw [hp]
    exact Prod.ext (a1.trans (by rw [hval])) (Prod.ext rfl a2)

/-- The properties that [[Set]] writes through a source (steps 6 and 7 of sec-stateproxyset): the property has one, or the target has
  no such own property and no inherited one stops the write, or has it as a writable data property. -/
def Settable (E : Env P) (os : List (HObj P)) (r : PR P) (k : PKey) : Prop :=
  (∃ s, srcOf r.sources k = some s) ∨ ((tGop E os r.target k).isSome || inhIgnored E os r.target k) = false ∨ tracked E os r.target k = true

theorem Settable.grow {os : List (HObj P)} {r r' : PR P} {k : PKey} (hs : Settable E os r k) (ht : r'.target = r.target)
    (hk : ∀ k s, srcOf r.sources k = some s → srcOf r'.sources k = some s) : Settable E os r' k := by
  rcases hs with ⟨s, h⟩ | h | h
  · exact .inl ⟨s, hk k s h⟩
  · exact .inr (.inl (by rw [ht]; exact h))
  · exact .inr (.inr (by rw [ht]; exact h))

/-- The last steps of an assignment of a property may write everything but the property and the variables. -/
def rest (i : Nat) (k : PKey) : Area := ⟨fun _ => True, fun j k' => ¬ (j = i ∧ k' = k), fun _ => False, fun _ => True⟩

theorem bind_ret {α β : Type} {m : M P α} {f : α → M P β} {h h1 : H P} {a : α} (hm : m h = .ret (.ok a h1)) : M.bind m f h = f a h1 := by
  unfold M.bind; rw [hm]; rfl

theorem bind_err' {α β : Type} {eq : Nat → SV P → SV P → Bool} {m : M P α} {f : α → M P β} {h h1 : H P} {σ σ1 : Nat → SV P} {x : Err} {B : List (Prg.Act (SV P))}
    (hm : (m h).exec eq σ = (.err x h1, B, σ1)) : (M.bind m f h).exec eq σ = (.err x h1, B, σ1) := by
  unfold M.bind; rw [Prg.exec_bind, hm]; simp [Prg.exec]

/-- The property has the source `s` with the value `v`, and the steps that follow do not write it. -/
structure Stored (i : Nat) (k : PKey) (s : Nat) (v : XJ P) (h : H P) (σ : Nat → SV P) : Prop where
  src : SrcAt h i k s
  val : val h σ s = v
  not : ¬ (rest i k).Has h s

theorem Stored.of {h : H P} (hw : WF E h) {i s : Nat} {k : PKey} {v : XJ P} {σ : Nat → SV P} (hs : SrcAt h i k s) (hv : Pkg04State05.val h σ s = v) : Stored i k s v h σ :=
  ⟨hs, hv, fun hh => not_has_but hw hs (by
    rcases hh with ⟨j, r, hr, h1⟩ | h1
    · exact .inl ⟨j, r, hr, h1⟩
    · exact h1.elim)⟩

theorem Stored.foot {α : Type} {eq : Nat → SV P → SV P → Bool} {i s : Nat} {k : PKey} {v : XJ P} {h : H P} {σ : Nat → SV P} (hs : Stored i k s v h σ)
    {p : Prg (SV P) (Res P α)} (hf : Foot E (rest i k) h p) : Stored i k s v (p.exec eq σ).1.mem (p.exec eq σ).2.2 := by
  obtain ⟨g, h1⟩ := hf.exec (eq := eq) (pre_all (fun _ => trivial) h) σ
  have hlt := hs.src
  obtain ⟨r, _, _, hlt⟩ := hlt
  refine ⟨hs.src.grow g, ?_, fun hh => (g.has hh).elim hs.not (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt h))⟩
  unfold Pkg04State05.val
  rw [(h1 s hlt hs.not).2]; exact hs.val

/-- If a first step leads to a state in which the property holds the value and the rest does not write it, it holds the value at the end. -/
theorem Stored.after {α β : Type} {eq : Nat → SV P → SV P → Bool} {i s : Nat} {k : PKey} {v : XJ P} {h h1 : H P} {σ σ1 : Nat → SV P} {m : M P α} {f : α → M P β}
    {a : α} {B : List (Prg.Act (SV P))} (hm : (m h).exec eq σ = (.ok a h1, B, σ1)) (hs : Stored i k s v h1 σ1) (hf : Foot E (rest i k) h1 (f a h1)) :
    Stored i k s v ((M.bind m f h).exec eq σ).1.mem ((M.bind m f h).exec eq σ).2.2 := by
  rw [bind_ok hm]
  exact hs.foot hf

theorem Stored.first {α β : Type} {eq : Nat → SV P → SV P → Bool} {i s : Nat} {k : PKey} {v : XJ P} {h : H P} {σ : Nat → SV P} {m : M P α} {f : α → M P β}
    (hm : Stored i k s v ((m h).exec eq σ).1.mem ((m h).exec eq σ).2.2) (hf : ∀ a, FootOp E (rest i k) (f a)) :
    Stored i k s v ((M.bind m f h).exec eq σ).1.mem ((M.bind m f h).exec eq σ).2.2 := by
  cases hx : (m h).exec eq σ with
  | mk r p =>
    obtain ⟨B, σ1⟩ := p
    rw [hx] at hm
    cases r with
    | ok a h1 => rw [bind_ok hx]; exact Stored.foot hm (hf a h1)
    | err e h1 => rw [bind_err' hx]; exact hm

theorem conv_obj {v pv : XJ P} {h h1 : H P} (hv : ∀ p, v ≠ .prim p) (h1 : proxify E v h = .ret (.ok pv h1)) : ∀ p, pv ≠ .prim p := by
  obtain ⟨pv', h', e, c⟩ := conv_ret E false v h
  have : proxify E v h = .ret (.ok pv' h') := e
  rw [h1] at this; cases this
  by_cases hs : isStateProxy E v = true
  · rw [(c.same (.inr (.inl hs))).1]; exact hv
  · by_cases hk : kindOf E h.objs v = some .plain ∨ kindOf E h.objs v = some .array
    · rw [(c.proxied rfl (by simpa using hs) hk).1]; exact fun p hp => by cases hp
    · rw [(c.same (.inr (.inr ⟨fun h => hk (.inl h), fun h => hk (.inr h)⟩))).1]; exact hv

/-- **An assignment of an object makes the property hold what CreateStateProxy gives for it** (steps 6 and 7 of sec-stateproxyset). The
  operation completes or throws afterwards, when the target forbids the change. `hm`: CheckMutation passes. -/
theorem set_holds (hE : EnvFoot E) {eq : Nat → SV P → SV P → Bool} (hEq : ∀ s v w, eq s v w = svEq E.O v w) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i)
    {h : H P} {σ : Nat → SV P} (hw : WF E h) (hf : Fresh h σ) {r : PR P} (hr : prxAt h i = some r) {k : PKey} (hk : Settable E h.objs r k)
    (hl : ¬ (r.isArray = true ∧ k = .length)) (hm : MayWrite r.version h) {v : XJ P} (hv : ∀ p, v ≠ .prim p) :
    ∃ pv s, (∃ h0 h1, proxify E v h0 = .ret (.ok pv h1) ∧ h0.prx.length = h.prx.length ∧ h0.objs = h.objs) ∧
      Stored i k s pv ((setVal E o k v h).exec eq σ).1.mem ((setVal E o k v h).exec eq σ).2.2 := by
  have hx : setVal E o k v h = proxySetX E i k v h := by unfold setVal; rw [ho]
  have hidx : ∀ n, k = .idx n → (rest i k).key i .length := fun n hn => by subst hn; rintro ⟨_, h⟩; cases h
  rw [hx]
  unfold proxySetX
  suffices hs : ∃ pv s, (∃ h0 h1, proxify E v h0 = .ret (.ok pv h1) ∧ h0.prx.length = h.prx.length ∧ h0.objs = h.objs) ∧
      Stored i k s pv ((psetX E i k v h).exec eq σ).1.mem ((psetX E i k v h).exec eq σ).2.2 by
    obtain ⟨pv, s, h1, h2⟩ := hs
    refine ⟨pv, s, h1, h2.first (E := E) (fun a h3 => .step rfl (fun _ => .refl h3) (fun _ => ?_))⟩
    cases prxAt h3 i with
    | none => exact .pure _
    | some r => dsimp only; split; exact .pure _; exact .throw _
  unfold psetX
  simp only [hr]
  cases hs : srcOf r.sources k with
  | some s =>
    simp only [hl, ite_false]
    have hw' : checkMutation r.version h = .ret (.ok () h) := hm
    rw [bind_ret hw']
    obtain ⟨pv, h1, e1, c⟩ := conv_ret E false v h
    have e1 : proxify E v h = .ret (.ok pv h1) := e1
    refine ⟨pv, s, ⟨h, h1, e1, rfl, rfl⟩, ?_⟩
    have hsa : SrcAt h i k s := ⟨r, hr, hs, (hw.srcs s ((allSrcs_mem hr).2 _ (Rows46Gap.srcOf_mem _ _ _ hs))).2⟩
    unfold psetHit
    rw [bind_ok (m := M.peekS s) (a := cur h σ s) (h1 := h) (σ1 := σ) (A := [.peek s]) rfl]
    simp only
    rw [bind_ret e1]
    have w1 : WF E h1 := by have := good_proxify (E := E) v h hw; rw [e1] at this; exact this.1
    have g1 := (proxifyO_grow (E := E) (A := but i k s) (inReaction h) (v := v) (h := h) (fun _ _ => trivial) trivial)
    obtain ⟨pv', h1', e2, _, _, g1⟩ := g1
    have e2 : proxify E v h = .ret (.ok pv' h1') := e2
    rw [e1] at e2; cases e2
    have hs1 := hsa.grow g1
    obtain ⟨_, _, _, hlt⟩ := id hs1
    refine Stored.after (E := E) (setSrc_exec E.O eq σ h1 s (.js pv) hlt (hEq s)) (.of w1 hs1 ?_) ?_
    · unfold Pkg04State05.val
      rw [cur_setTo]
      split
      · rfl
      · rename_i hh
        rw [svEq_obj (O := E.O) (w := cur h1 σ s) (conv_obj hv e1) (by simpa using hh)]; rfl
    · show Foot E (rest i k) h1 _
      refine .bind .getH (fun _ h4 _ => .bind (.callSetter hE k v _) (fun _ h5 _ => ?_))
      split
      · exact .added trivial hidx
      · exact .pure _
  | none =>
    have hw' : checkMutation r.version h = .ret (.ok () h) := hm
    have hc : (!((tGop E h.objs r.target k).isSome || inhIgnored E h.objs r.target k) || tracked E h.objs r.target k) = true := by
      rcases hk with ⟨s, h1⟩ | h1 | h1
      · rw [hs] at h1; cases h1
      · simp [h1]
      · simp [h1]
    obtain ⟨h1, e1, f1, f2, f3, f4, f5, f6⟩ := createProp_val (k := k) (v := .js .undef) hr hf
    have w1 : WF E h1 := by have := good_createProp (E := E) i k (.js .undef) h hw; rw [e1] at this; exact this.1
    have u1 : Fresh h1 σ := by have := (fresh_createProp i k (.js .undef)).app (eq := eq) hf; rw [e1] at this; exact this
    obtain ⟨pv, h2, e2, c⟩ := conv_ret E false v h1
    have e2 : proxify E v h1 = .ret (.ok pv h2) := e2
    have w2 : WF E h2 := by have := good_proxify (E := E) v h1 w1; rw [e2] at this; exact this.1
    have hs1 : SrcAt h1 i k h.nsrc := ⟨_, f1, Pkg04State06.srcOf_append hs, by rw [f3]; exact Nat.lt_succ_self _⟩
    have hs2 : SrcAt h2 i k h.nsrc := by
      obtain ⟨pv', h1', e3, _, _, g⟩ := proxifyO_grow (E := E) (A := rest i k) (inReaction h1) (v := v) (h := h1) (fun _ _ => trivial) trivial
      have e3 : proxify E v h1 = .ret (.ok pv' h1') := e3
      rw [e2] at e3; cases e3
      exact hs1.grow g
    refine ⟨pv, h.nsrc, ⟨h1, h2, e2, f5, f4⟩, ?_⟩
    dsimp only
    unfold pset
    simp only [hr, M.bind_eq, M.pure_eq]
    rw [bind_ret hw', bind_ret (m := M.getH) (a := h) (h1 := h) rfl]
    simp only [hl, ite_false]
    unfold psetTail
    simp only [M.bind_eq, M.pure_eq, hs]
    rw [bind_ret (m := M.getH) (a := h) (h1 := h) rfl]
    simp only [hc, ite_true]
    rw [bind_ret e1, bind_ret e2]
    obtain ⟨_, _, _, hlt⟩ := id hs2
    have hun : σ h.nsrc = .unset := hf.unset _ (Nat.le_refl _)
    have hset : ∃ B σ1, (M.setS h.nsrc (.js pv) h2).exec eq σ = (.ok () h2, B, σ1) ∧ val h2 σ1 h.nsrc = pv := by
      have hcur : M.resolve h2 h.nsrc .unset = .js .undef := by
        have := c.cur σ (s := h.nsrc) (by rw [f3]; exact Nat.lt_succ_self _)
        rw [f2] at this; unfold cur at this; rw [hun] at this; exact this
      simp only [M.setS, Prg.exec, hun, hcur, hlt, true_and]
      by_cases hp : (SV.js XJ.undef : SV P) = .js pv
      · refine ⟨_, σ, by simp only [hp, not_true_eq_false, ite_false]; rfl, ?_⟩
        unfold val cur; rw [hun, hcur]; cases hp; rfl
      · refine ⟨_, fset σ h.nsrc (.js pv), by simp [hp, Prg.exec, hun, hEq, svEq_unset]; rfl, ?_⟩
        unfold val; rw [cur_written]; rfl
    obtain ⟨B, σ1, e4, e5⟩ := hset
    exact Stored.after e4 (.of w2 hs2 e5) (.psetRest hE trivial hidx _ h2)

/-! ### Values that are stored unchanged -/

/-- `let x = $state(v)` for a value that CreateStateProxy returns unchanged: the new variable holds `v` itself. -/
theorem stored_state {v : XJ P} (hv : Kept E v) {h : H P} {σ : Nat → SV P} (hf : Fresh h σ) :
    ∃ h', stateVar E false v h = .ret (.ok h.nsrc h') ∧ h.nsrc < h'.nsrc ∧ h'.prx = h.prx ∧ val h' σ h.nsrc = v := by
  let h' : H P := { h with nsrc := h.nsrc + 1, owned := if inReaction h then h.owned ++ [h.nsrc] else h.owned, inits := h.inits ++ [(h.nsrc, .js v)] }
  have e : stateVar E false v h = .ret (.ok h.nsrc h') := by
    show M.bind (proxify E v) (fun pv => M.bind M.getH (fun h => M.newSrc (.js pv) (inReaction h))) h = _
    rw [bind_ret (proxify_kept hv h)]; rfl
  refine ⟨h', e, Nat.lt_succ_self _, rfl, ?_⟩
  unfold val
  rw [new_cur (h' := h') hf (inReaction h) (.js v) rfl]; rfl

/-- `x = v` for such a value that is no primitive: the variable holds `v` itself. -/
theorem stored_assign {v : XJ P} (hv : Kept E v) (hp : ∀ p, v ≠ .prim p) {eq : Nat → SV P → SV P → Bool} {h : H P} (σ : Nat → SV P) {s : Nat}
    (hEq : ∀ v w, eq s v w = svEq E.O v w) (hs : s < h.nsrc) (hm : MayWrite s h) :
    ∃ B σ', (setVarX E s false v h).exec eq σ = (.ok v h, B, σ') ∧ val h σ' s = v := by
  obtain ⟨pv, h', e1, _, e2⟩ := setVarX_exec E eq σ false v hs hm hEq
  have e3 : conv E false v h = .ret (.ok v h) := proxify_kept hv h
  rw [e3] at e1; cases e1
  refine ⟨_, _, e2, ?_⟩
  unfold val
  rw [cur_setTo]
  split
  · rfl
  · rename_i hh
    rw [svEq_obj (O := E.O) (w := cur h σ s) hp (by simpa using hh)]; rfl

/-- `o.k = v` for such a value that is no primitive, on a state proxy or a user Proxy around one: a read of `o.k` gives `v` itself, now and
  after any operations that do not touch the property. -/
theorem stored_prop (hE : EnvFoot E) {v : XJ P} (hv : Kept E v) (hp : ∀ p, v ≠ .prim p) {eq : Nat → SV P → SV P → Bool}
    (hEq : ∀ s v w, eq s v w = svEq E.O v w) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {h : H P} {σ : Nat → SV P} (hw : WF E h) (hf : Fresh h σ)
    {r : PR P} (hr : prxAt h i = some r) {k : PKey} (hk : Settable E h.objs r k) (hl : ¬ (r.isArray = true ∧ k = .length)) (hm : MayWrite r.version h) :
    Holds ((setVal E o k v h).exec eq σ).1.mem ((setVal E o k v h).exec eq σ).2.2 i k v := by
  obtain ⟨pv, s, ⟨h0, h1, e, _⟩, hs⟩ := set_holds hE hEq ho hw hf hr hk hl hm hp
  rw [proxify_kept hv h0] at e; cases e
  exact ⟨s, hs.src, hs.val⟩

end SvelteReactivity.Pkg04State07
