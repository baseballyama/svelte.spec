/-
  Annex D.1, package 04-state-07: the footprint of the operations on state proxies.

  * `Area`: a part of the memory: proxies, properties of proxies, variables, and ordinary objects.
  * `Foot E A h p`: whatever the reads answer, the run `p` from `h` writes only sources of the area `A` and new ones
    (`Area.Has`), changes only the records of the proxies of `A` and the objects of `A`, keeps every property source, its
    initial value, and the target of every proxy, and stores no proxy that is neither in `A` nor new.
  * `foot_vGet`, `foot_setVal`, `foot_delVal`, `foot_pushVal`, `foot_setVarX`, `foot_stateVar`, `foot_alloc`: the footprint of
    each operation: [[Set]] of a property touches the property, the `length` of an array and, for `length`, the indices
    (`touches`), of the one proxy that is written.

  Clause references: sec-state-proxy-records, sec-createstateproxy, sec-createpropertysource, sec-stateproxyget,
  sec-stateproxyset, sec-stateproxydelete, sec-set.
-/
import SvelteReactivity.Pkg04State07Kinds

namespace SvelteReactivity.Pkg04State07

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type}

/-- Every Set of a program, whatever the reads answer, has a source and a value that satisfy `Q`. -/
def Wr {S α : Type} (Q : Nat → S → Prop) : Prg S α → Prop
  | .ret _ => True
  | .get _ k => ∀ v, Wr Q (k v)
  | .peek _ k => ∀ v, Wr Q (k v)
  | .set s v k => Q s v ∧ Wr Q k

theorem Wr.imp {S α : Type} {Q R : Nat → S → Prop} (h : ∀ s v, Q s v → R s v) : ∀ (p : Prg S α), Wr Q p → Wr R p
  | .ret _, _ => trivial
  | .get _ k, hp => fun v => Wr.imp h (k v) (hp v)
  | .peek _ k, hp => fun v => Wr.imp h (k v) (hp v)
  | .set _ _ k, hp => ⟨h _ _ hp.1, Wr.imp h k hp.2⟩

theorem Wr.bind {S α β : Type} {Q : Nat → S → Prop} {R : α → Prop} {f : α → Prg S β} (hf : ∀ a, R a → Wr Q (f a)) :
    ∀ (p : Prg S α), Wr Q p → p.All R → Wr Q (p.bind f)
  | .ret a, _, ha => hf a ha
  | .get _ k, hp, ha => fun v => Wr.bind hf (k v) (hp v) (ha v)
  | .peek _ k, hp, ha => fun v => Wr.bind hf (k v) (hp v) (ha v)
  | .set _ _ k, hp, ha => ⟨hp.1, Wr.bind hf k hp.2 ha⟩

theorem Wr.of_all {S α : Type} {Q : Nat → S → Prop} {p : Prg S α} (h : ∃ a, p = .ret a) : Wr Q p := by
  obtain ⟨a, rfl⟩ := h; trivial

/-- A Set that a run performs has the property. -/
theorem Wr.exec {S α : Type} {Q : Nat → S → Prop} (eq : Nat → S → S → Bool) :
    ∀ (p : Prg S α) (σ : Nat → S), Wr Q p → ∀ s, (p.exec eq σ).2.2 s = σ s ∨ Q s ((p.exec eq σ).2.2 s)
  | .ret _, _, _, _ => .inl rfl
  | .get _ k, σ, h, s => Wr.exec eq (k _) σ (h _) s
  | .peek _ k, σ, h, s => Wr.exec eq (k _) σ (h _) s
  | .set t v k, σ, h, s => by
    simp only [Prg.exec]
    by_cases hq : eq t v (σ t) = true
    · simp only [hq, ite_true]; exact Wr.exec eq k σ h.2 s
    · simp only [hq, Bool.false_eq_true, ite_false]
      rcases Wr.exec eq k (fset σ t v) h.2 s with h1 | h1
      · by_cases hs : s = t
        · subst hs; right; rw [h1]; simpa [fset] using h.1
        · left; rw [h1]; simp [fset, hs]
      · exact .inr h1

/-- A source of which no Set has the property is not changed. -/
theorem Wr.quiet {S α : Type} {Q : Nat → S → Prop} (eq : Nat → S → S → Bool) {s : Nat} (hs : ∀ v, ¬ Q s v) :
    ∀ (p : Prg S α) (σ : Nat → S), Wr Q p → ¬ p.Changes eq s σ
  | .ret _, _, _, hc => hc
  | .get _ k, σ, h, hc => Wr.quiet eq hs (k _) σ (h _) hc
  | .peek _ k, σ, h, hc => Wr.quiet eq hs (k _) σ (h _) hc
  | .set t v k, σ, h, hc => by
    rcases hc with ⟨rfl, _⟩ | hc
    · exact hs v h.1
    · exact Wr.quiet eq hs k _ h.2 hc

/-! ### Areas -/

/-- A part of the memory: state proxies, properties of state proxies, the sources of variables, and ordinary objects. -/
structure Area where
  prx : Nat → Prop
  key : Nat → PKey → Prop
  var : Nat → Prop
  obj : Nat → Prop

/-- The sources of an area: the [[Version]] of its proxies, the property sources of its properties, and its variables. -/
def Area.Has (A : Area) (h : H P) (s : Nat) : Prop :=
  (∃ j r, prxAt h j = some r ∧ ((A.prx j ∧ s = r.version) ∨ ∃ k, A.key j k ∧ (k, s) ∈ r.sources)) ∨ A.var s

variable [DecidableEq P] (E : Env P)

/-- The value is no state proxy, or one of the area. -/
def In (A : Area) (v : XJ P) : Prop := ∀ m, proxyOf E v = some m → A.prx m

/-- The same for the value of a source. -/
def InS (A : Area) (v : SV P) : Prop := ∀ x, v = .js x → In E A x

/-- The own data properties of the objects that a state proxy may have as its target hold no state proxy. -/
def Clean (os : List (HObj P)) : Prop := ∀ t k v w e c, tGop E os t k = some (.data v w e c) → proxyOf E v = none

/-- The area has the proxies that are created from now on, and either it has every proxy, or no object holds a proxy. -/
def Pre (A : Area) (h : H P) : Prop := (∀ j, h.prx.length ≤ j → A.prx j) ∧ ((∀ j, A.prx j) ∨ Clean E h.objs)

/-- What the operations of an area keep of the memory. -/
structure Grow (A : Area) (h h' : H P) : Prop where
  nsrc : h.nsrc ≤ h'.nsrc
  len : h.prx.length ≤ h'.prx.length
  inits : ∃ l, h'.inits = h.inits ++ l ∧ ∀ q ∈ l, h.nsrc ≤ q.1 ∧ InS E A q.2
  objs : ∀ i o, h.objs[i]? = some o → ¬ A.obj i → h'.objs[i]? = some o
  keep : ∀ j r, prxAt h j = some r → ∃ r', prxAt h' j = some r' ∧ r'.target = r.target ∧ r'.version = r.version ∧
    r'.isArray = r.isArray ∧ r'.born = r.born ∧ (∀ k s, srcOf r.sources k = some s → srcOf r'.sources k = some s) ∧
    ∀ k s, (k, s) ∈ r.sources → (k, s) ∈ r'.sources
  other : ∀ j r, prxAt h j = some r → ¬ A.prx j → prxAt h' j = some r
  new : ∀ j r', prxAt h' j = some r' → (h.prx.length ≤ j → h.nsrc ≤ r'.version) ∧ ∀ k s, (k, s) ∈ r'.sources →
    (∃ r, prxAt h j = some r ∧ (k, s) ∈ r.sources) ∨ h.nsrc ≤ s
  pre : Pre E A h → Pre E A h'

variable {E} {A : Area}

theorem lset_length {α : Type} : ∀ (l : List α) (i : Nat) (a : α), (lset l i a).length = l.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: l, n + 1, a => congrArg (· + 1) (lset_length l n a)

theorem prxAt_lt {h : H P} {j : Nat} {r : PR P} (hr : prxAt h j = some r) : j < h.prx.length := lt_of_getElem?_some hr

theorem Grow.of {h h' : H P} (hp : h'.prx = h.prx) (hn : h.nsrc ≤ h'.nsrc)
    (hi : ∃ l, h'.inits = h.inits ++ l ∧ ∀ q ∈ l, h.nsrc ≤ q.1 ∧ InS E A q.2)
    (ho : ∀ i o, h.objs[i]? = some o → ¬ A.obj i → h'.objs[i]? = some o) (hc : Pre E A h → Pre E A h') : Grow E A h h' := by
  have hx : ∀ j, prxAt h' j = prxAt h j := fun j => by simp only [prxAt, hp]
  refine ⟨hn, by rw [hp]; exact Nat.le_refl _, hi, ho, fun j r hr => ⟨r, by rw [hx]; exact hr, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h⟩,
    fun j r hr _ => by rw [hx]; exact hr, fun j r hr => ⟨fun hj => ?_, fun k s hs => .inl ⟨r, by rw [← hx]; exact hr, hs⟩⟩, hc⟩
  rw [hx] at hr; exact absurd (prxAt_lt hr) (Nat.not_lt.2 hj)

theorem Grow.refl (h : H P) : Grow E A h h :=
  .of rfl (Nat.le_refl _) ⟨[], (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩ (fun _ _ h _ => h) id

theorem Grow.trans {h1 h2 h3 : H P} (a : Grow E A h1 h2) (b : Grow E A h2 h3) : Grow E A h1 h3 := by
  obtain ⟨l1, a1, a2⟩ := a.inits
  obtain ⟨l2, b1, b2⟩ := b.inits
  refine ⟨Nat.le_trans a.nsrc b.nsrc, Nat.le_trans a.len b.len, ⟨l1 ++ l2, by rw [b1, a1, List.append_assoc], fun q hq => ?_⟩,
    fun i o ho hn => b.objs i o (a.objs i o ho hn) hn, fun j r hr => ?_, fun j r hr hn => b.other j r (a.other j r hr hn) hn,
    fun j r hr => ⟨fun hj => ?_, fun k s hs => ?_⟩, fun h => b.pre (a.pre h)⟩
  · rcases List.mem_append.1 hq with hq | hq
    · exact a2 q hq
    · exact ⟨Nat.le_trans a.nsrc (b2 q hq).1, (b2 q hq).2⟩
  · obtain ⟨r2, c1, c2, c3, c4, c5, c6, c7⟩ := a.keep j r hr
    obtain ⟨r3, d1, d2, d3, d4, d5, d6, d7⟩ := b.keep j r2 c1
    exact ⟨r3, d1, d2.trans c2, d3.trans c3, d4.trans c4, d5.trans c5, fun k s h => d6 k s (c6 k s h), fun k s h => d7 k s (c7 k s h)⟩
  · by_cases hj2 : h2.prx.length ≤ j
    · exact Nat.le_trans a.nsrc ((b.new j r hr).1 hj2)
    · have : ∃ r2, prxAt h2 j = some r2 := ⟨_, List.getElem?_eq_getElem (Nat.lt_of_not_le hj2)⟩
      obtain ⟨r2, e⟩ := this
      obtain ⟨r3, d1, _, d3, _⟩ := b.keep j r2 e
      rw [hr] at d1; cases d1
      rw [d3]; exact (a.new j r2 e).1 hj
  · rcases (b.new j r hr).2 k s hs with ⟨r2, e1, e2⟩ | e
    · exact (a.new j r2 e1).2 k s e2
    · exact .inr (Nat.le_trans a.nsrc e)

/-- A source of the area later is a source of the area before, or a new one. -/
theorem Grow.has {h h' : H P} (g : Grow E A h h') {s : Nat} (hs : A.Has h' s) : A.Has h s ∨ h.nsrc ≤ s := by
  rcases hs with ⟨j, r', hr', hs⟩ | hs
  · rcases hs with ⟨hj, rfl⟩ | ⟨k, hk, hs⟩
    · by_cases hl : h.prx.length ≤ j
      · exact .inr ((g.new j r' hr').1 hl)
      · have : ∃ r, prxAt h j = some r := ⟨_, List.getElem?_eq_getElem (Nat.lt_of_not_le hl)⟩
        obtain ⟨r, e⟩ := this
        obtain ⟨r2, d1, _, d3, _⟩ := g.keep j r e
        rw [hr'] at d1; cases d1
        exact .inl (.inl ⟨j, r, e, .inl ⟨hj, d3⟩⟩)
    · rcases (g.new j r' hr').2 k s hs with ⟨r, e1, e2⟩ | e
      · exact .inl (.inl ⟨j, r, e1, .inr ⟨k, hk, e2⟩⟩)
      · exact .inr e
  · exact .inl (.inr hs)

theorem Grow.has' {h h' : H P} (g : Grow E A h h') {s : Nat} (hs : A.Has h s) : A.Has h' s := by
  rcases hs with ⟨j, r, hr, hs⟩ | hs
  · obtain ⟨r', c1, _, c3, _, _, _, c7⟩ := g.keep j r hr
    rcases hs with ⟨hj, rfl⟩ | ⟨k, hk, hs⟩
    · exact .inl ⟨j, r', c1, .inl ⟨hj, c3.symm⟩⟩
    · exact .inl ⟨j, r', c1, .inr ⟨k, hk, c7 k s hs⟩⟩
  · exact .inr hs

/-- The footprint of a run. -/
def Foot (E : Env P) (A : Area) {α : Type} (h : H P) (p : Prg (SV P) (Res P α)) : Prop :=
  Pre E A h → Wr (fun s v => (A.Has h s ∨ h.nsrc ≤ s) ∧ InS E A v) p ∧ p.All (fun r => Grow E A h r.mem)

/-- An operation has the footprint from every memory. -/
abbrev FootOp (E : Env P) (A : Area) {α : Type} (m : M P α) : Prop := ∀ h, Foot E A h (m h)

namespace Foot
variable {α β : Type} {h : H P}

theorem ret {r : Res P α} (hr : Grow E A h r.mem) : Foot E A h (.ret r) := fun _ => ⟨trivial, hr⟩

theorem pure (a : α) : Foot E A h (M.pure a h) := ret (.refl h)

theorem throw (e : Err) : Foot E A h (M.throw e h : Prg (SV P) (Res P α)) := ret (.refl h)

theorem bind {m : M P α} {f : α → M P β} (hm : Foot E A h (m h)) (hf : ∀ a h', Grow E A h h' → Foot E A h' (f a h')) :
    Foot E A h (M.bind m f h) := by
  intro hp
  obtain ⟨h1, h2⟩ := hm hp
  have key : ∀ r : Res P α, Grow E A h r.mem → Foot E A r.mem (match r with
      | .ok a h' => f a h' | .err e h' => .ret (.err e h')) := fun r g => by
    cases r with
    | ok a h' => exact hf a h' g
    | err e h' => exact ret (.refl h')
  constructor
  · refine Wr.bind (R := fun r => Grow E A h r.mem) (fun r g => ?_) _ h1 h2
    exact Wr.imp (fun s v ⟨b1, b2⟩ => ⟨b1.elim g.has (fun h3 => .inr (Nat.le_trans g.nsrc h3)), b2⟩) _ (key r g (g.pre hp)).1
  · refine Prg.All.bind (Q := fun r => Grow E A h r.mem) (fun r g => ?_) _ h2
    exact Prg.All.imp (fun r' g' => g.trans g') _ (key r g (g.pre hp)).2

theorem getS (s : Nat) : Foot E A h (M.getS s h) := by
  intro _; unfold M.getS; split <;> exact ⟨fun _ => trivial, fun _ => .refl h⟩

theorem peekS (s : Nat) : Foot E A h (M.peekS s h) := fun _ => ⟨fun _ => trivial, fun _ => .refl h⟩

theorem getH : Foot E A h (M.getH h) := ret (.refl h)

theorem setS {s : Nat} {v : SV P} (hs : A.Has h s) (hv : InS E A v) : Foot E A h (M.setS s v h) := by
  intro _; unfold M.setS
  refine ⟨fun c => ?_, fun c => ?_⟩ <;> dsimp only <;> split
  · exact ⟨⟨.inl hs, hv⟩, trivial⟩
  · trivial
  · exact Grow.refl h
  · exact Grow.refl h

theorem setSrc {s : Nat} {v : SV P} (hs : A.Has h s) (hv : InS E A v) : Foot E A h (setSrc E.O s v h) := by
  intro _; unfold Pkg04State05.setSrc
  refine ⟨fun c => ?_, fun c => ?_⟩ <;> dsimp only <;> split
  · exact ⟨⟨.inl hs, hv⟩, trivial⟩
  · trivial
  · exact Grow.refl h
  · exact Grow.refl h

theorem check (s : Nat) : Foot E A h (checkMutation s h) := by
  unfold checkMutation; split <;> (try split) <;> (try split) <;> exact ret (.refl h)

theorem newSrc {v : SV P} (own : Bool) (hv : InS E A v) : Foot E A h (M.newSrc v own h) :=
  ret (.of rfl (Nat.le_succ _) ⟨[_], rfl, fun q hq => by simp at hq; subst hq; exact ⟨Nat.le_refl _, hv⟩⟩ (fun _ _ h _ => h) id)

/-- A step that returns. -/
theorem step {m : M P α} {f : α → M P β} {a : α} {h1 : H P} (hm : m h = .ret (.ok a h1)) (g : Pre E A h → Grow E A h h1)
    (hf : Pre E A h → Foot E A h1 (f a h1)) : Foot E A h (M.bind m f h) := fun hp =>
  by
    have g := g hp
    obtain ⟨h1, h2⟩ := hf hp (g.pre hp)
    unfold M.bind
    rw [hm]
    exact ⟨Wr.imp (fun s v ⟨b1, b2⟩ => ⟨b1.elim g.has (fun h3 => .inr (Nat.le_trans g.nsrc h3)), b2⟩) _ h1,
      Prg.All.imp (fun r' g' => g.trans g') _ h2⟩

end Foot

/-- CreatePropertySource (sec-createpropertysource) adds the next source for the key to the record of the proxy. -/
theorem createProp_grow {i : Nat} {k : PKey} {v : SV P} {h : H P} {r : PR P} (hr : prxAt h i = some r) (hi : A.prx i) (hv : InS E A v) :
    ∃ h', createProp i k v h = .ret (.ok h.nsrc h') ∧ prxAt h' i = some { r with sources := r.sources ++ [(k, h.nsrc)] } ∧ h'.objs = h.objs ∧
      h'.prx.length = h.prx.length ∧ Grow E A h h' := by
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
  have hself : prxAt (addSrcH i k h.nsrc h1) i = some { r with sources := r.sources ++ [(k, h.nsrc)] } := by
    rw [hp]; exact lset_self h.prx i _ r hr
  have hne : ∀ j, j ≠ i → prxAt (addSrcH i k h.nsrc h1) j = prxAt h j := fun j hj => by
    rw [hp]; exact lset_getElem?_ne h.prx i j _ hj
  have hlen : (addSrcH i k h.nsrc h1).prx.length = h.prx.length := by
    rw [hp]; exact lset_length _ _ _
  have ho : (addSrcH i k h.nsrc h1).objs = h.objs := by rw [hp]
  refine ⟨_, e, hself, ho, hlen, ⟨by rw [hp]; exact Nat.le_succ _, by rw [hlen]; exact Nat.le_refl _, ⟨[(h.nsrc, v)], by rw [hp], fun q hq => ?_⟩,
    fun i o hh _ => by rw [ho]; exact hh, fun j r0 hj => ?_, fun j r0 hj hn => ?_, fun j r0 hj => ⟨fun hl => ?_, fun k' s hs => ?_⟩,
    fun hh => ⟨fun j hj => hh.1 j (by rw [hlen] at hj; exact hj), hh.2.imp id (fun hc => by unfold Clean at hc ⊢; rw [ho]; exact hc)⟩⟩⟩
  · simp at hq; subst hq; exact ⟨Nat.le_refl _, hv⟩
  · by_cases hji : j = i
    · subst hji; rw [hr] at hj; cases hj
      exact ⟨_, hself, rfl, rfl, rfl, rfl, fun k' s hs => Pkg04State06.srcOf_append_some _ _ _ _ _ hs,
        fun k' s hs => List.mem_append_left _ hs⟩
    · exact ⟨r0, by rw [hne j hji]; exact hj, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h⟩
  · have hji : j ≠ i := fun hh => hn (hh ▸ hi)
    rw [hne j hji]; exact hj
  · by_cases hji : j = i
    · subst hji; exact absurd (prxAt_lt hr) (Nat.not_lt.2 hl)
    · rw [hne j hji] at hj; exact absurd (prxAt_lt hj) (Nat.not_lt.2 hl)
  · by_cases hji : j = i
    · subst hji; rw [hself] at hj; cases hj
      rcases List.mem_append.1 hs with hs | hs
      · exact .inl ⟨r, hr, hs⟩
      · simp at hs; exact .inr (Nat.le_of_eq hs.2.symm)
    · rw [hne j hji] at hj; exact .inl ⟨r0, hj, hs⟩

/-- CreateStateProxy (sec-createstateproxy) adds a proxy to the memory, or returns its argument. -/
theorem proxifyO_grow (own : Bool) {v : XJ P} {h : H P} (hv : In E A v) (hn : A.prx h.prx.length) :
    ∃ pv h', proxifyO E own v h = .ret (.ok pv h') ∧ h'.objs = h.objs ∧ In E A pv ∧ Grow E A h h' := by
  have hin : ∀ (h' : H P) (r : PR P), (mkProxyO E own v r.isArray h = .ret (.ok (.prx h.prx.length) h')) → h'.objs = h.objs →
      h'.prx = h.prx ++ [r] → r.version = h.nsrc → (∀ k s, (k, s) ∈ r.sources → h.nsrc ≤ s) → h.nsrc ≤ h'.nsrc →
      (∃ l, h'.inits = h.inits ++ l ∧ ∀ q ∈ l, h.nsrc ≤ q.1 ∧ InS E A q.2) →
      ∃ pv h', mkProxyO E own v r.isArray h = .ret (.ok pv h') ∧ h'.objs = h.objs ∧ In E A pv ∧ Grow E A h h' := by
    intro h' r e ho hp hver hsrc hn' hi
    refine ⟨_, h', e, ho, fun m hm => by simp only [proxyOf, Option.some.injEq] at hm; subst hm; exact hn, ?_⟩
    have hold : ∀ j r0, prxAt h j = some r0 → prxAt h' j = some r0 := fun j r0 hj => by
      simp only [prxAt] at hj ⊢; rw [hp, List.getElem?_append_left (lt_of_getElem?_some hj)]; exact hj
    refine ⟨hn', by rw [hp]; simp, hi, fun i o hh _ => by rw [ho]; exact hh,
      fun j r0 hj => ⟨r0, hold j r0 hj, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h⟩, fun j r0 hj _ => hold j r0 hj, fun j r0 hj => ?_,
      fun hh => ⟨fun j hj => hh.1 j (Nat.le_trans (by rw [hp]; simp) hj), hh.2.imp id (fun hc => by unfold Clean at hc ⊢; rw [ho]; exact hc)⟩⟩
    by_cases hl : j < h.prx.length
    · have : prxAt h j = some r0 := by
        simp only [prxAt] at hj ⊢; rw [hp, List.getElem?_append_left hl] at hj; exact hj
      exact ⟨fun h1 => absurd hl (Nat.not_lt.2 h1), fun k s hs => .inl ⟨r0, this, hs⟩⟩
    · have hj' : r0 = r := by
        simp only [prxAt] at hj; rw [hp, List.getElem?_append_right (Nat.le_of_not_lt hl)] at hj
        have := lt_of_getElem?_some hj
        simp only [List.length_singleton, Nat.lt_one_iff] at this
        rw [this] at hj; simp at hj; exact hj.symm
      subst hj'
      exact ⟨fun _ => Nat.le_of_eq hver.symm, fun k s hs => .inr (hsrc k s hs)⟩
  unfold proxifyO
  split
  · exact ⟨v, h, rfl, rfl, hv, .refl h⟩
  · split
    · refine hin _ ⟨v, [], h.nsrc, false, if own then h.run else 0⟩ rfl rfl rfl rfl (fun k s hs => by cases hs) (Nat.le_succ _) ⟨[_], rfl, ?_⟩
      intro q hq; simp at hq; subst hq; exact ⟨Nat.le_refl _, fun x hx => by cases hx⟩
    · refine hin _ ⟨v, [(PKey.length, h.nsrc + 1)], h.nsrc, true, if own then h.run else 0⟩ rfl rfl rfl rfl (fun k s hs => ?_)
        (Nat.le_succ_of_le (Nat.le_succ _)) ⟨[(h.nsrc, .ver 0), (h.nsrc + 1, .js (.prim (E.O.ofNat (tLen E h.objs v))))], List.append_assoc _ _ _, ?_⟩
      · simp at hs; rw [hs.2]; exact Nat.le_succ _
      · intro q hq; simp at hq
        rcases hq with rfl | rfl
        · exact ⟨Nat.le_refl _, fun x hx => by cases hx⟩
        · exact ⟨Nat.le_succ _, fun x hx => by cases hx; intro m hm; cases hm⟩
    · exact ⟨v, h, rfl, rfl, hv, .refl h⟩

theorem Foot.proxify {β : Type} {v : XJ P} {h : H P} {f : XJ P → M P β} (hv : In E A v)
    (hf : ∀ pv h', Grow E A h h' → In E A pv → Foot E A h' (f pv h')) : Foot E A h (M.bind (proxify E v) f h) := by
  intro hp
  obtain ⟨pv, h', e, _, h2, g⟩ := proxifyO_grow (E := E) (A := A) (inReaction h) hv (hp.1 _ (Nat.le_refl _))
  exact Foot.step e (fun _ => g) (fun _ => hf pv h' g h2) hp

/-! ### What an operation touches -/

/-- The properties whose sources [[Set]] of the property `k` may write (steps 5 to 10 of sec-stateproxyset): `k`; the `length`
  of an array for an index; the indices for `length`. -/
inductive touches (k : PKey) : PKey → Prop
  | self : touches k k
  | grow {n : Nat} : k = .idx n → touches k .length
  | cut (n : Nat) : k = .length → touches k (.idx n)

/-- The user functions that an operation calls (accessors of a target, ToPrimitive of an object) do not write state. A
  hypothesis about the program. -/
structure EnvFoot (E : Env P) : Prop where
  fns : ∀ (A : Area) f t args, FootOp E A (E.fns f t args)
  toPrim : ∀ (A : Area) v, FootOp E A (E.toPrim v)

/-- The record that an operation has read is still that of the proxy, up to new sources. -/
def Hd (i : Nat) (r : PR P) (h : H P) : Prop := ∃ r', prxAt h i = some r' ∧ r'.target = r.target ∧ r'.version = r.version ∧
  r'.isArray = r.isArray ∧ ∀ k s, srcOf r.sources k = some s → srcOf r'.sources k = some s

theorem Hd.of {i : Nat} {r : PR P} {h : H P} (hr : prxAt h i = some r) : Hd i r h := ⟨r, hr, rfl, rfl, rfl, fun _ _ h => h⟩

theorem Hd.grow {i : Nat} {r : PR P} {h h' : H P} (hr : Hd i r h) (g : Grow E A h h') : Hd i r h' := by
  obtain ⟨r1, a1, a2, a3, a4, a5⟩ := hr
  obtain ⟨r2, b1, b2, b3, b4, _, b5, _⟩ := g.keep i r1 a1
  exact ⟨r2, b1, b2.trans a2, b3.trans a3, b4.trans a4, fun k s h => b5 k s (a5 k s h)⟩

theorem Hd.ver {i : Nat} {r : PR P} {h : H P} (hr : Hd i r h) (hi : A.prx i) : A.Has h r.version := by
  obtain ⟨r1, a1, _, a3, _⟩ := hr
  exact .inl ⟨i, r1, a1, .inl ⟨hi, a3.symm⟩⟩

theorem Hd.src {i : Nat} {r : PR P} {h : H P} (hr : Hd i r h) {k : PKey} {s : Nat} (hs : srcOf r.sources k = some s) (hk : A.key i k) :
    A.Has h s := by
  obtain ⟨r1, a1, _, _, _, a5⟩ := hr
  exact .inl ⟨i, r1, a1, .inr ⟨k, hk, Rows46Gap.srcOf_mem _ _ _ (a5 k s hs)⟩⟩

namespace Foot
variable {β : Type} {h : H P} {i : Nat} {r : PR P}

theorem inS_ver (m : Nat) : InS E A (.ver m : SV P) := fun x hx => by cases hx
theorem inS_missing : InS E A (.missing : SV P) := fun x hx => by cases hx
theorem in_prim (p : P) : In E A (.prim p) := fun m hm => by cases hm
theorem inS_js {v : XJ P} (h : In E A v) : InS E A (.js v) := fun x hx => by cases hx; exact h
theorem inS_bump (v : SV P) : InS E A (bumpV v) := fun x hx => by cases v <;> cases hx

theorem bumpVersion (hr : Hd i r h) (hi : A.prx i) : Foot E A h (bumpVersion r h) := by
  unfold StateExt.bumpVersion
  exact bind (peekS _) (fun v h' g => setS ((hr.grow g).ver hi) (inS_bump _))

theorem extendLen {k : PKey} (hr : Hd i r h) (hk : ∀ n, k = .idx n → A.key i .length) : Foot E A h (extendLen E r k h) := by
  unfold StateExt.extendLen
  cases k with
  | idx n =>
    cases hs : srcOf r.sources PKey.length with
    | none => exact pure _
    | some ls =>
      dsimp only
      split
      · refine bind (m := M.peekS _) (peekS _) (fun v h' g => ?_)
        split
        · exact setS ((hr.grow g).src hs (hk n rfl)) (inS_js (in_prim _))
        · exact pure _
      · exact pure _
  | _ => exact pure _

theorem createProp {k : PKey} {v : SV P} {f : Nat → M P β} (hr : Hd i r h) (hi : A.prx i) (hk : A.key i k) (hv : InS E A v)
    (hf : ∀ s h', Grow E A h h' → A.Has h' s → Foot E A h' (f s h')) : Foot E A h (M.bind (createProp i k v) f h) := by
  obtain ⟨r1, a1, _⟩ := hr
  obtain ⟨h', e, e1, _, _, g⟩ := createProp_grow (E := E) (A := A) (k := k) a1 hi hv
  refine step e (fun _ => g) (fun _ => hf _ h' g (.inl ⟨i, _, e1, .inr ⟨k, hk, ?_⟩⟩))
  exact List.mem_append_right _ List.mem_cons_self

theorem truncOne (n : Nat) (hi : A.prx i) (hk : A.key i (.idx n)) : Foot E A h (truncOne E i n h) := by
  unfold StateExt.truncOne
  split
  · exact pure _
  · rename_i r hr
    split
    · rename_i s hs
      exact bind (peekS _) (fun v h' g => bind (setS (((Hd.of hr).grow g).src hs hk) inS_missing) (fun _ _ _ => pure _))
    · split
      · exact createProp (.of hr) hi hk inS_missing (fun _ _ _ _ => pure _)
      · exact pure _

theorem truncate (hi : A.prx i) (hk : ∀ n, A.key i (.idx n)) : ∀ (ns : List Nat) (h : H P), Foot E A h (truncate E i ns h)
  | [], h => pure _
  | n :: ns, h => bind (truncOne n hi (hk n)) (fun a h' _ => bind (truncate hi hk ns h') (fun b h'' _ => pure _))

theorem toLen (hE : EnvFoot E) (v : XJ P) : Foot E A h (toLen E v h) := by
  unfold StateExt.toLen
  split
  · split
    · exact pure _
    · exact throw _
  · exact throw _
  · refine bind (hE.toPrim A v h) (fun p1 h1 _ => bind (hE.toPrim A v h1) (fun p2 h2 _ => ?_))
    split
    · exact pure _
    · exact throw _

/-- Steps 10 and 11 of sec-stateproxyset. -/
theorem added {k : PKey} (hi : A.prx i) (hk : ∀ n, k = .idx n → A.key i .length) : Foot E A h (M.bind M.getH (fun h => match prxAt h i with
    | some r' => M.bind (StateExt.extendLen E r' k) (fun _ => StateExt.bumpVersion r')
    | none => M.pure ()) h) := by
  refine step rfl (fun _ => .refl h) (fun _ => ?_)
  cases hr' : prxAt h i with
  | some r' => exact bind (extendLen (.of hr') hk) (fun _ h' g => bumpVersion ((Hd.of hr').grow g) hi)
  | none => exact pure _

theorem callSetter (hE : EnvFoot E) (k : PKey) (v : XJ P) (os : List (HObj P)) : Foot E A h (callSetter E i r k v os h) := by
  unfold Pkg04State05.callSetter
  rcases tGop E os r.target k with _ | ⟨v, w, e, c⟩ | ⟨g, _ | f, e, c⟩
  · exact pure _
  · exact pure _
  · exact pure _
  · exact bind (hE.fns A _ _ _ h) (fun _ _ _ => pure _)

/-- Steps 8 to 11 of sec-stateproxyset. -/
theorem psetRest (hE : EnvFoot E) {k : PKey} {v : XJ P} (hi : A.prx i) (hk : ∀ n, k = .idx n → A.key i .length) (has : Bool) (h : H P) :
    Foot E A h (M.bind M.getH (fun h => match tGop E h.objs r.target k with
      | some (.acc _ (some f) _ _) => M.bind (E.fns f (.prx i) [v]) (fun _ => if (!has) = true then M.bind M.getH (fun h => match prxAt h i with
          | some r' => M.bind (StateExt.extendLen E r' k) (fun _ => StateExt.bumpVersion r')
          | none => M.pure ()) else M.pure ())
      | _ => if (!has) = true then M.bind M.getH (fun h => match prxAt h i with
          | some r' => M.bind (StateExt.extendLen E r' k) (fun _ => StateExt.bumpVersion r')
          | none => M.pure ()) else M.pure ()) h) := by
  have last : ∀ h2, Foot E A h2 ((if (!has) = true then M.bind M.getH (fun h => match prxAt h i with
          | some r' => M.bind (StateExt.extendLen E r' k) (fun _ => StateExt.bumpVersion r')
          | none => M.pure ()) else M.pure () : M P Unit) h2) := fun h2 => by
    cases has
    · exact added hi hk
    · exact pure _
  refine step rfl (fun _ => .refl h) (fun _ => ?_)
  rcases tGop E h.objs r.target k with _ | ⟨v, w, e, c⟩ | ⟨g, _ | f, e, c⟩
  · exact last h
  · exact last h
  · exact last h
  · exact bind (hE.fns A _ _ _ h) (fun _ h' _ => last h')

theorem psetTail (hE : EnvFoot E) {k : PKey} {v : XJ P} {has0 : Bool} (hr : Hd i r h) (hi : A.prx i) (hk : ∀ k', touches k k' → A.key i k')
    (hv : In E A v) : Foot E A h (psetTail E i r k v has0 h) := by
  have store : ∀ (s : Nat) (h1 : H P) (f : Unit → M P Unit), A.Has h1 s → (∀ h2, Grow E A h1 h2 → Foot E A h2 (f () h2)) →
      Foot E A h1 (M.bind (StateExt.proxify E v) (fun pv => M.bind (M.setS s (.js pv)) f) h1) := fun s h1 f hs hf =>
    proxify hv (fun pv h2 g hpv => bind (setS (g.has' hs) (inS_js hpv)) (fun _ h3 g' => hf h3 (g.trans g')))
  unfold StateExt.psetTail
  simp only [M.bind_eq, M.pure_eq]
  cases hs : srcOf r.sources k with
  | none =>
    dsimp only
    refine step rfl (fun _ => .refl h) (fun _ => ?_)
    split
    · exact createProp hr hi (hk k .self) (inS_js (fun m hm => by cases hm)) (fun s h1 g hs => store s h1 _ hs (fun h2 _ => psetRest hE hi (fun n hn => hk _ (.grow hn)) has0 h2))
    · exact psetRest hE hi (fun n hn => hk _ (.grow hn)) has0 h
  | some s =>
    dsimp only
    exact bind (peekS _) (fun old h1 g => store s h1 _ ((hr.grow g).src hs (hk k .self)) (fun h2 _ => psetRest hE hi (fun n hn => hk _ (.grow hn)) _ h2))

theorem psetHit (hE : EnvFoot E) {k : PKey} {v : XJ P} {s : Nat} (hs : srcOf r.sources k = some s) (hr : Hd i r h) (hi : A.prx i)
    (hk : ∀ k', touches k k' → A.key i k') (hv : In E A v) : Foot E A h (psetHit E i r k s v h) := by
  unfold Pkg04State05.psetHit
  refine bind (peekS _) (fun old h1 g => proxify hv (fun pv h2 g2 hpv => bind (setSrc ((hr.grow (g.trans g2)).src hs (hk k .self)) (inS_js hpv))
    (fun _ h3 _ => bind getH (fun _ h4 _ => bind (callSetter hE k v _) (fun _ h5 _ => ?_)))))
  split
  · exact added hi (fun n hn => hk _ (.grow hn))
  · exact pure _

theorem pset (hE : EnvFoot E) {k : PKey} {v : XJ P} (hi : A.prx i) (hk : ∀ k', touches k k' → A.key i k') (hv : In E A v) :
    Foot E A h (pset E i k v h) := by
  unfold StateExt.pset
  cases hr' : prxAt h i with
  | none => exact pure _
  | some r =>
    simp only [M.bind_eq, M.pure_eq]
    refine bind (check _) (fun _ h1 g1 => bind getH (fun _ h2 g2 => ?_))
    have h2r : Hd i r h2 := (Hd.of hr').grow (g1.trans g2)
    split
    · rename_i hl
      have hk' : ∀ n, A.key i (.idx n) := fun n => hk _ (.cut n hl.2)
      refine bind (toLen hE v) (fun n h3 g3 => ?_)
      have h3r := h2r.grow g3
      have key : ∀ (l : SV P) (has0 : Bool) (h4 : H P), Hd i r h4 → Foot E A h4 (M.bind (StateExt.truncate E i (List.range' n (lenOfSV E l - n)))
          (fun removed => if removed = true then M.bind (StateExt.bumpVersion r) (fun _ => StateExt.psetTail E i r k (.prim (E.O.ofNat n)) has0)
            else StateExt.psetTail E i r k (.prim (E.O.ofNat n)) has0) h4) := fun l has0 h4 hr4 =>
        bind (truncate hi hk' _ h4) (fun b h5 g5 => by
          cases b
          · exact psetTail hE (hr4.grow g5) hi hk (in_prim _)
          · exact bind (bumpVersion (hr4.grow g5) hi) (fun _ h6 g6 => psetTail hE ((hr4.grow g5).grow g6) hi hk (in_prim _)))
      cases srcOf r.sources PKey.length with
      | none => exact key .missing _ h3 h3r
      | some ls => exact bind (peekS ls) (fun l h4 g4 => key l _ h4 (h3r.grow g4))
    · exact psetTail hE h2r hi hk hv

theorem psetX (hE : EnvFoot E) {k : PKey} {v : XJ P} (hi : A.prx i) (hk : ∀ k', touches k k' → A.key i k') (hv : In E A v) :
    Foot E A h (psetX E i k v h) := by
  unfold Pkg04State05.psetX
  cases hr : prxAt h i with
  | none => exact pure _
  | some r =>
    dsimp only
    cases hs : srcOf r.sources k with
    | none => exact pset hE hi hk hv
    | some s =>
      dsimp only
      split
      · exact pset hE hi hk hv
      · exact bind (check _) (fun _ h1 g1 => psetHit hE hs ((Hd.of hr).grow g1) hi hk hv)

theorem proxySetX (hE : EnvFoot E) {k : PKey} {v : XJ P} (hi : A.prx i) (hk : ∀ k', touches k k' → A.key i k') (hv : In E A v) :
    Foot E A h (proxySetX E i k v h) := by
  unfold Pkg04State05.proxySetX
  refine bind (psetX hE hi hk hv) (fun _ h1 _ => step rfl (fun _ => .refl h1) (fun _ => ?_))
  cases prxAt h1 i with
  | none => exact pure _
  | some r => dsimp only; split; exact pure _; exact throw _

theorem objs_lset {i : Nat} {o : HObj P} (hi : A.obj i) (ha : ∀ j, A.prx j) : Grow E A h { h with objs := lset h.objs i o } :=
  .of rfl (Nat.le_refl _) ⟨[], (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩ (fun j o' hj hn => by
    show (lset h.objs i o)[j]? = some o'
    rw [lset_getElem?_ne h.objs i j o (fun hh => hn (by rw [hh]; exact hi))]; exact hj) (fun hp => ⟨hp.1, .inl ha⟩)

theorem objSet {k : PKey} {v : XJ P} (hi : A.obj i) (ha : ∀ j, A.prx j) : Foot E A h (objSet E i k v h) := by
  unfold Pkg04State05.objSet
  split
  · exact ret (objs_lset hi ha)
  · exact ret (.refl h)

theorem objDel {k : PKey} (hi : A.obj i) (ha : ∀ j, A.prx j) : Foot E A h (objDel i k h) := by
  unfold Pkg04State05.objDel
  split
  · exact ret (objs_lset hi ha)
  · exact ret (.refl h)

theorem pdelete (hE : EnvFoot E) {k : PKey} (hi : A.prx i) (hk : A.key i k) : Foot E A h (pdelete E i k h) := by
  unfold StateExt.pdelete
  cases hr : prxAt h i with
  | none => exact pure _
  | some r =>
    simp only [M.bind_eq, M.pure_eq]
    have last : ∀ h2, Foot E A h2 (M.bind M.getH (fun h => if E.inv.del (tExt E r.target) (tGop E h.objs r.target k) = true then M.pure () else M.throw .typeError) h2) :=
      fun h2 => bind getH (fun _ _ _ => by split; exact pure _; exact throw _)
    refine bind (check _) (fun _ h1 g1 => ?_)
    have h1r := (Hd.of hr).grow g1
    cases hs : srcOf r.sources k with
    | none =>
      refine bind getH (fun _ h2 g2 => ?_)
      split
      · exact createProp (h1r.grow g2) hi hk inS_missing (fun s h3 g3 _ => bind (bumpVersion ((h1r.grow g2).grow g3) hi) (fun _ h4 _ => last h4))
      · exact last h2
    | some s =>
      exact bind (setS (h1r.src hs hk) inS_missing) (fun _ h2 g2 => bind (bumpVersion (h1r.grow g2) hi) (fun _ h3 _ => last h3))

theorem tGet (hE : EnvFoot E) (t : XJ P) (k : PKey) (recv : XJ P) : Foot E A h (tGet E t k recv h) := by
  have hc : ∀ d : Option (Desc P), Foot E A h ((match d with
      | some (.data v _ _ _) => M.pure v
      | some (.acc (some g) _ _ _) => E.fns g recv []
      | _ => M.pure .undef : M P (XJ P)) h) := by
    intro d
    rcases d with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩
    · exact pure _
    · exact pure _
    · exact pure _
    · exact hE.fns _ _ _ _ _
  simp only [StateExt.tGet]
  split
  · exact hc _
  · exact hc _

end Foot

/-- The value that step 4.a of sec-stateproxyget stores: CreateStateProxy of the value of an own data property of the target, or
  `~missing~`. -/
theorem initial_grow {h : H P} (hp : Pre E A h) (born : Nat) (t : XJ P) (k : PKey)
    (hk : tHas E h.objs t k = false ∨ tracked E h.objs t k = true) :
    ∃ v h', initial E born t k (tHas E h.objs t k) h = .ret (.ok v h') ∧ h'.objs = h.objs ∧ InS E A v ∧ Grow E A h h' ∧
      ((tHas E h.objs t k = false ∧ v = .missing) ∨ ∃ x w e c, tGop E h.objs t k = some (.data x w e c) ∧ ∃ y, v = .js y ∧ proxifyO E (ownAs h born) x h = .ret (.ok y h')) := by
  unfold initial
  by_cases hh : tHas E h.objs t k = true
  · have ht : tracked E h.objs t k = true := hk.resolve_left (by rw [hh]; simp)
    have hd : ∃ v e c, tGop E h.objs t k = some (.data v true e c) := by
      unfold tracked at ht
      split at ht
      · rename_i v e c hd; exact ⟨v, e, c, hd⟩
      · cases ht
    obtain ⟨v, e, c, hd⟩ := hd
    have hg : StateExt.tGet E t k t h = .ret (.ok v h) := by simp only [StateExt.tGet, hd]; rfl
    have hv : In E A v := fun m hm => by
      rcases hp.2 with ha | hc
      · exact ha m
      · rw [hc t k v _ _ _ hd] at hm; cases hm
    obtain ⟨pv, h', h1, h2, h3, h4⟩ := proxifyO_grow (E := E) (A := A) (ownAs h born) hv (hp.1 _ (Nat.le_refl _))
    refine ⟨.js pv, h', ?_, h2, Foot.inS_js h3, h4, .inr ⟨v, _, _, _, hd, pv, rfl, h1⟩⟩
    simp only [hh, ite_true, M.bind_eq, M.pure_eq, M.bind, hg, Prg.bind, h1, M.pure]
    rfl
  · refine ⟨.missing, h, ?_, rfl, Foot.inS_missing, .refl h, .inl ⟨by simpa using hh, rfl⟩⟩
    simp only [hh, Bool.false_eq_true, ite_false]; rfl

namespace Foot
variable {β : Type} {h : H P} {i : Nat} {r : PR P}

theorem pget (hE : EnvFoot E) {k : PKey} (hi : A.prx i) (hk : A.key i k) : Foot E A h (pget E i k h) := by
  intro hp
  unfold StateExt.pget
  cases hr : prxAt h i with
  | none => exact pure _ hp
  | some r =>
    dsimp only
    cases hs : srcOf r.sources k with
    | some s => exact bind (getS _) (fun _ _ _ => pure _) hp
    | none =>
      dsimp only
      split
      · rename_i hc
        obtain ⟨v, h1, e1, _, h3, g, _⟩ := initial_grow (A := A) hp r.born r.target k (by
          cases h1 : tHas E h.objs r.target k <;> cases h2 : tracked E h.objs r.target k <;> simp_all)
        exact step e1 (fun _ => g) (fun _ => createProp ((Hd.of hr).grow g) hi hk h3 (fun _ _ _ _ => bind (getS _) (fun _ _ _ => pure _))) hp
      · exact tGet hE _ _ _ hp

theorem vGet (hE : EnvFoot E) {o : XJ P} {k : PKey} (ho : In E A o) (hk : ∀ i, proxyOf E o = some i → A.key i k) : Foot E A h (vGet E o k h) := by
  unfold StateExt.vGet
  cases hp : proxyOf E o with
  | some i => exact pget hE (ho i hp) (hk i hp)
  | none =>
    cases o with
    | ext a => exact tGet hE _ _ _
    | ho a => exact tGet hE _ _ _
    | _ => exact pure _

theorem setVal (hE : EnvFoot E) {o v : XJ P} {k : PKey} (ho : In E A o) (hk : ∀ i, proxyOf E o = some i → ∀ k', touches k k' → A.key i k')
    (hv : In E A v) (hb : ∀ i, o = .ho i → A.obj i ∧ ∀ j, A.prx j) : Foot E A h (setVal E o k v h) := by
  unfold Pkg04State05.setVal
  cases hp : proxyOf E o with
  | some i => exact proxySetX hE (ho i hp) (hk i hp) hv
  | none =>
    cases o with
    | ho a => exact objSet (hb a rfl).1 (hb a rfl).2
    | _ => exact pure _

theorem delVal (hE : EnvFoot E) {o : XJ P} {k : PKey} (ho : In E A o) (hk : ∀ i, proxyOf E o = some i → A.key i k)
    (hb : ∀ i, o = .ho i → A.obj i ∧ ∀ j, A.prx j) : Foot E A h (delVal E o k h) := by
  unfold Pkg04State05.delVal
  cases hp : proxyOf E o with
  | some i => exact pdelete hE (ho i hp) (hk i hp)
  | none =>
    cases o with
    | ho a => exact objDel (hb a rfl).1 (hb a rfl).2
    | _ => exact pure _

/-- `push` may touch every index and the length. -/
theorem pushVal (hE : EnvFoot E) {o v : XJ P} (ho : In E A o) (hk : ∀ i, proxyOf E o = some i → A.key i .length ∧ ∀ n, A.key i (.idx n))
    (hv : In E A v) (hb : ∀ i, o = .ho i → A.obj i ∧ ∀ j, A.prx j) : Foot E A h (pushVal E o v h) := by
  unfold Pkg04State05.pushVal
  refine bind (vGet hE ho (fun i hi => (hk i hi).1)) (fun l h1 _ => ?_)
  refine bind (setVal hE ho (fun i hi k' ht => ?_) hv hb) (fun _ h2 _ => bind (setVal hE ho (fun i hi k' ht => ?_) (in_prim _) hb) (fun _ _ _ => pure _))
  · cases ht with
    | self => exact (hk i hi).2 _
    | grow _ => exact (hk i hi).1
    | cut n _ => exact (hk i hi).2 n
  · cases ht with
    | self => exact (hk i hi).1
    | grow _ => exact (hk i hi).1
    | cut n _ => exact (hk i hi).2 n

theorem conv {raw : Bool} {v : XJ P} {f : XJ P → M P β} (hv : In E A v) (hf : ∀ pv h', Grow E A h h' → In E A pv → Foot E A h' (f pv h')) :
    Foot E A h (M.bind (conv E raw v) f h) := by
  cases raw
  · exact proxify hv hf
  · exact step rfl (fun _ => .refl h) (fun _ => hf v h (.refl h) hv)

theorem setVarX {s : Nat} {raw : Bool} {v : XJ P} (hs : A.var s) (hv : In E A v) : Foot E A h (setVarX E s raw v h) :=
  bind (check _) (fun _ h1 _ => conv hv (fun pv h2 _ hpv => bind (setSrc (.inr hs) (inS_js hpv)) (fun _ _ _ => pure _)))

theorem stateVar {raw : Bool} {v : XJ P} (hv : In E A v) : Foot E A h (stateVar E raw v h) := by
  have : StateExt.stateVar E raw v = M.bind (Pkg04State05.conv E raw v) (fun pv => M.bind M.getH (fun h => M.newSrc (P := P) (.js pv) (inReaction h))) := by
    cases raw <;> rfl
  rw [this]
  exact conv hv (fun pv h' _ hpv => bind getH (fun _ _ _ => newSrc _ (inS_js hpv)))

theorem getVar (s : Nat) : Foot E A h (getVar s h : Prg (SV P) (Res P (XJ P))) := bind (getS s) (fun _ _ _ => pure _)

/-- A new ordinary object. -/
theorem alloc {o : HObj P} (ha : ∀ j, A.prx j) : Foot E A h (allocObj o h) :=
  ret (.of rfl (Nat.le_refl _) ⟨[], (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩ (fun j o' hj _ => by
    show (h.objs ++ [o])[j]? = some o'
    rw [List.getElem?_append_left (lt_of_getElem?_some hj)]; exact hj) (fun hp => ⟨hp.1, .inl ha⟩))

/-- `try { m } catch {}`. -/
theorem attempt {m : M P β} (hm : Foot E A h (m h)) : Foot E A h ((m h).bind (fun r => .ret (.ok () r.mem))) := by
  intro hp
  obtain ⟨h1, h2⟩ := hm hp
  exact ⟨Wr.bind (f := fun r => Prg.ret (Res.ok () r.mem)) (fun _ _ => trivial) _ h1 h2, Prg.All.bind (fun _ g => g) _ h2⟩

end Foot

end SvelteReactivity.Pkg04State07
