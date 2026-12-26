/-
  Annex D.1, package 04-state-06: a derived may write the state that it creates (state.unsafe-mutation.local).

  * `Region`: the state that a run creates. The variables that it owns, the properties of the proxies that it
    creates and the objects that it creates hold primitives and state of the run only, and the property sources of
    its proxies are owned by it (step 1 of sec-createpropertysource).
  * `At`: a run from a memory with a region ends with a region and without `state_unsafe_mutation`; the operations of
    the runtime on state of the region satisfy it (`setVarX_at`, `setVal_at`, `delVal_at`, `pushVal_at`,
    `vGet_at`).
  * `Has`: the programs that write only state that they create, as typing rules: a variable declared in the function,
    a proxy created in it, and what is read from it (`own`), also through functions with parameters; all other
    values (`val`) are only read.
  * `local_ok` (req state.unsafe-mutation.local): the evaluation of such a program in a derived, from every memory,
    never ends with `state_unsafe_mutation`.

  Clause references: sec-state-unsafe-mutation, sec-reactivity-owned-sources, sec-createsource,
  sec-createpropertysource, sec-stateproxyset, sec-stateproxydelete.
-/
import SvelteReactivity.Pkg04State06Unsafe

namespace SvelteReactivity.Pkg04State06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {J : JS P} {loaded : Bool}

/-! ### The state of a run -/

/-- A value that is no state: a primitive, or an object outside the runtime that CreateStateProxy does not proxy and
  that is no wrapper of a proxy (a function of `%Array.prototype%`). -/
def Plain (E : Env P) : XJ P → Prop
  | .undef | .prim _ => True
  | .ext a => E.T.kind a ≠ .plain ∧ E.T.kind a ≠ .array ∧ ∀ i, E.T.kind a ≠ .wrapper i
  | _ => False

/-- A value of the run: no state, a state proxy that the run created, or an object that it created (`b` is the
  number of objects at the start of the run). -/
def OwnV (E : Env P) (b : Nat) (h : H P) : XJ P → Prop
  | .prx i => ∃ r, prxAt h i = some r ∧ r.born = h.run
  | .ho j => b ≤ j
  | v => Plain E v

/-- The same for the value of a source. -/
def OwnS (E : Env P) (b : Nat) (h : H P) : SV P → Prop
  | .js v => OwnV E b h v
  | _ => True

/-- The state of the run is closed: what the owned sources, the proxies and the objects of the run hold is of the
  run, and the property sources of its proxies are owned. -/
structure Region (E : Env P) (b : Nat) (h : H P) (σ : Nat → SV P) : Prop where
  fresh : Fresh h σ
  inv : OwnInv h
  rx : h.rx.isSome = true
  len : b ≤ h.objs.length
  src : ∀ s ∈ h.owned, OwnS E b h (cur h σ s)
  prx : ∀ i r, prxAt h i = some r → r.born = h.run → (∃ j, r.target = .ho j ∧ b ≤ j) ∧ ∀ ks ∈ r.sources, ks.2 ∈ h.owned
  obj : ∀ j arr props len, b ≤ j → h.objs[j]? = some (.ord arr props len) → ∀ p ∈ props, OwnV E b h p.2

/-- The objects outside the runtime hold no state (the functions of the built-in prototypes), and the user functions
  that the runtime calls create a value that is no state and keep the region. A hypothesis about the program. -/
structure EnvPlain (E : Env P) : Prop where
  gop : ∀ a k v w e c, E.T.gop a k = some (.data v w e c) → Plain E v
  inh : ∀ a k v w e c, E.T.inh a k = some (.data v w e c) → Plain E v
  fns : ∀ f t args eq σ h b, Region E b h σ → Region E b ((E.fns f t args h).exec eq σ).1.mem ((E.fns f t args h).exec eq σ).2.2 ∧
    SameRun h ((E.fns f t args h).exec eq σ).1.mem ∧ NotUnsafe ((E.fns f t args h).exec eq σ).1 ∧
    ∀ a h', ((E.fns f t args h).exec eq σ).1 = .ok a h' → Plain E a
  toPrim : ∀ v eq σ h b, Region E b h σ → Region E b ((E.toPrim v h).exec eq σ).1.mem ((E.toPrim v h).exec eq σ).2.2 ∧
    SameRun h ((E.toPrim v h).exec eq σ).1.mem ∧ NotUnsafe ((E.toPrim v h).exec eq σ).1

theorem Plain.own {b : Nat} {h : H P} {v : XJ P} (hv : Plain E v) : OwnV E b h v := by
  cases v <;> simp_all [OwnV, Plain]

theorem Region.version {b : Nat} {h : H P} {σ : Nat → SV P} (hw : Region E b h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r)
    (hb : r.born = h.run) : r.version ∈ h.owned := ((hw.inv.own hw.rx).2 i r hr).mpr hb

theorem Region.runs {b : Nat} {h : H P} {σ : Nat → SV P} (hw : Region E b h σ) : h.run ≠ 0 := (hw.inv.own hw.rx).1

/-- A value of the run stays one for the rest of the run. -/
theorem OwnV.same {b : Nat} {h h' : H P} {σ' : Nat → SV P} (hi : OwnInv h) (hrx : h.rx.isSome = true) (hi' : OwnInv h')
    (hs : SameRun h h') {v : XJ P} (hv : OwnV E b h v) : OwnV E b h' v := by
  cases v with
  | prx i =>
    obtain ⟨r, hr, hb⟩ := hv
    obtain ⟨r', hr', hv'⟩ := hs.ver i r hr
    refine ⟨r', hr', ((hi'.own (by rw [hs.rx]; exact hrx)).2 i r' hr').mp ?_⟩
    rw [hv']; exact hs.owned _ (((hi.own hrx).2 i r hr).mpr hb)
  | _ => exact hv

theorem Region.keepV {b : Nat} {h h' : H P} {σ σ' : Nat → SV P} (hw : Region E b h σ) (hw' : Region E b h' σ') (hs : SameRun h h')
    {v : XJ P} (hv : OwnV E b h v) : OwnV E b h' v := OwnV.same (σ' := σ') hw.inv hw.rx hw'.inv hs hv

/-- From a memory with a region, every run ends with a region, in the same run, and without `state_unsafe_mutation`;
  a value `a` that it returns satisfies `R a`. -/
def At (E : Env P) (b : Nat) {α : Type} (h : H P) (σ : Nat → SV P) (p : Prg (SV P) (Res P α)) (R : α → H P → Prop) : Prop :=
  ∀ eq, Region E b (p.exec eq σ).1.mem (p.exec eq σ).2.2 ∧ SameRun h (p.exec eq σ).1.mem ∧ NotUnsafe (p.exec eq σ).1 ∧
    ∀ a h', (p.exec eq σ).1 = .ok a h' → R a h'

namespace At
variable {b : Nat} {α β : Type} {h : H P} {σ : Nat → SV P}

theorem ret {a : α} {h' : H P} (hw : Region E b h' σ) (hs : SameRun h h') {R : α → H P → Prop} (hr : R a h') :
    At E b h σ (.ret (.ok a h')) R := fun _ => ⟨hw, hs, (fun h1 he => by cases he), fun _ _ he => by cases he; exact hr⟩

theorem pure {a : α} (hw : Region E b h σ) {R : α → H P → Prop} (hr : R a h) : At E b h σ (M.pure a h) R := ret hw (.refl h) hr

theorem typeError (hw : Region E b h σ) {R : α → H P → Prop} : At E b h σ (M.throw .typeError h) R :=
  fun _ => ⟨hw, .refl h, (fun h1 he => by cases he), fun _ _ he => by cases he⟩

theorem rangeError (hw : Region E b h σ) {R : α → H P → Prop} : At E b h σ (M.throw .rangeError h) R :=
  fun _ => ⟨hw, .refl h, (fun h1 he => by cases he), fun _ _ he => by cases he⟩

theorem imp {p : Prg (SV P) (Res P α)} {R S : α → H P → Prop} (hp : At E b h σ p R) (hrs : ∀ a h', R a h' → S a h') :
    At E b h σ p S := fun eq => by
  obtain ⟨a, c, d, e⟩ := hp eq
  exact ⟨a, c, d, fun x h' he => hrs _ _ (e x h' he)⟩

theorem bind {m : M P α} {f : α → M P β} {R : α → H P → Prop} {S : β → H P → Prop} (hm : At E b h σ (m h) R)
    (hf : ∀ a h' σ', Region E b h' σ' → SameRun h h' → R a h' → At E b h' σ' (f a h') S) : At E b h σ (M.bind m f h) S := by
  intro eq
  obtain ⟨a1, a2, a3, a4⟩ := hm eq
  unfold M.bind
  rw [Prg.exec_bind]
  revert a1 a2 a3 a4
  generalize (m h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  intro a1 a2 a3 a4
  cases res with
  | ok a h' =>
    obtain ⟨b1, b2, b3, b4⟩ := hf a h' σ1 a1 a2 (a4 a h' rfl) eq
    exact ⟨b1, a2.trans b2, b3, b4⟩
  | err e h' => exact ⟨a1, a2, fun h2 he => a3 h2 (by cases he; rfl), fun _ _ he => by cases he⟩

/-- `At` of an operation at a memory. The tactic `ats` splits a `match` or an `if` between operations. -/
def Op {α : Type} (E : Env P) (b : Nat) (h : H P) (σ : Nat → SV P) (m : M P α) (R : α → H P → Prop) : Prop := At E b h σ (m h) R

theorem of {m : M P α} {R : α → H P → Prop} (hm : Op E b h σ m R) : At E b h σ (m h) R := hm

end At

/-- Splits a `match` or an `if` between operations (sec-annex-d-lean). -/
macro "ats" : tactic => `(tactic| first | (refine At.of ?_; split) | split)

section ops
variable {b : Nat} {h : H P} {σ : Nat → SV P} (hw : Region E b h σ)
include hw

theorem getH_at : At E b h σ (M.getH h) (fun a h' => a = h ∧ h' = h) := .ret hw (.refl h) ⟨rfl, rfl⟩

theorem peekS_at (s : Nat) : At E b h σ (M.peekS s h) (fun v h' => h' = h ∧ v = cur h σ s) :=
  fun eq => ⟨hw, .refl h, (fun h1 he => by cases he), fun _ _ he => by cases he; exact ⟨rfl, rfl⟩⟩

theorem getS_at (s : Nat) : At E b h σ (M.getS s h) (fun v h' => h' = h ∧ v = cur h σ s) := by
  intro eq
  unfold M.getS
  split <;> exact ⟨hw, .refl h, (fun h1 he => by cases he), fun _ _ he => by cases he; exact ⟨rfl, rfl⟩⟩

theorem getVar_at (s : Nat) : At E b h σ (getVar s h) (fun v _ => s ∈ h.owned → OwnV E b h v) := by
  refine .bind (getS_at hw s) (fun v h' σ' hw' hs ⟨e1, e2⟩ => ?_)
  subst e1; subst e2
  refine .pure hw' (fun ho => ?_)
  have := hw.src s ho
  revert this
  cases cur h' σ s <;> intro h1 <;> first | exact h1 | trivial

/-- A Set of an owned source with a value of the run. -/
theorem region_set {s : Nat} {v : SV P} (hs : s ∈ h.owned) (hv : OwnS E b h v) (hu : v ≠ .unset) : Region E b h (fset σ s v) := by
  have hlt := hw.inv.owned s hs
  refine ⟨⟨fun t ht => ?_, hw.fresh.inits, hw.fresh.owned, hw.fresh.pos⟩, hw.inv, hw.rx, hw.len, fun t ht => ?_, hw.prx, hw.obj⟩
  · rw [fset_ne _ _ (by omega)]; exact hw.fresh.unset t ht
  · by_cases hts : t = s
    · subst hts
      have : cur h (fset σ t v) t = v := by
        unfold cur; rw [fset_same]; cases v <;> simp_all [M.resolve]
      rw [this]; exact hv
    · have : cur h (fset σ s v) t = cur h σ t := by unfold cur; rw [fset_ne _ _ hts]
      rw [this]; exact hw.src t ht

theorem setS_at {s : Nat} {v : SV P} (hs : s ∈ h.owned) (hv : OwnS E b h v) (hu : v ≠ .unset) :
    At E b h σ (M.setS s v h) (fun _ h' => h' = h) := by
  intro eq
  have hw' := region_set hw hs hv hu
  simp only [M.setS, Prg.exec]
  split
  · simp only [Prg.exec, Res.mem]
    split
    · exact ⟨hw, .refl h, (fun h1 he => by cases he), fun _ _ he => by cases he; rfl⟩
    · exact ⟨hw', .refl h, (fun h1 he => by cases he), fun _ _ he => by cases he; rfl⟩
  · exact ⟨hw, .refl h, (fun h1 he => by cases he), fun _ _ he => by cases he; rfl⟩

theorem setSrc_at {s : Nat} {v : SV P} (hs : s ∈ h.owned) (hv : OwnS E b h v) (hu : v ≠ .unset) :
    At E b h σ (setSrc E.O s v h) (fun _ h' => h' = h) := by
  intro eq
  have hw' := region_set hw hs hv hu
  simp only [setSrc, Prg.exec]
  split
  · simp only [Prg.exec, Res.mem]
    split
    · exact ⟨hw, .refl h, (fun h1 he => by cases he), fun _ _ he => by cases he; rfl⟩
    · exact ⟨hw', .refl h, (fun h1 he => by cases he), fun _ _ he => by cases he; rfl⟩
  · exact ⟨hw, .refl h, (fun h1 he => by cases he), fun _ _ he => by cases he; rfl⟩

/-- CheckMutation passes for an owned source. -/
theorem check_at {s : Nat} (hs : s ∈ h.owned) : At E b h σ (checkMutation s h) (fun _ h' => h' = h) := by
  have : checkMutation s h = .ret (.ok () h) := by
    unfold checkMutation
    split
    · rfl
    · split
      · rfl
      · split
        · rename_i hc; exact absurd hs hc.2
        · rfl
  rw [this]; exact .ret hw (.refl h) rfl

/-- The region after an operation that keeps the run, leaves the values of the sources, and adds sources, proxies
  and objects. -/
theorem region_grow {h' : H P} (hf : Fresh h' σ) (hi : OwnInv h') (hs : SameRun h h') (hl : h.objs.length ≤ h'.objs.length)
    (hsrc : ∀ s ∈ h'.owned, (s ∈ h.owned ∧ cur h' σ s = cur h σ s) ∨ OwnS E b h' (cur h' σ s))
    (hprx : ∀ i r', prxAt h' i = some r' → r'.born = h'.run → (∃ r, prxAt h i = some r ∧ r.born = h.run ∧ r'.target = r.target ∧
        ∀ ks ∈ r'.sources, ks ∈ r.sources ∨ ks.2 ∈ h'.owned) ∨
      ((∃ j, r'.target = .ho j ∧ b ≤ j) ∧ ∀ ks ∈ r'.sources, ks.2 ∈ h'.owned))
    (hobj : ∀ j arr props len, b ≤ j → h'.objs[j]? = some (.ord arr props len) → ∀ p ∈ props, OwnV E b h p.2) :
    Region E b h' σ := by
  have kv : ∀ {v}, OwnV E b h v → OwnV E b h' v := fun hv => OwnV.same (σ' := σ) hw.inv hw.rx hi hs hv
  refine ⟨hf, hi, by rw [hs.rx]; exact hw.rx, Nat.le_trans hw.len hl, fun s ho => ?_, fun i r' hr hb => ?_, fun j arr props len hj ho p hp => kv (hobj j arr props len hj ho p hp)⟩
  · rcases hsrc s ho with ⟨h1, h2⟩ | h1
    · rw [h2]
      have := hw.src s h1
      revert this
      cases cur h σ s <;> intro h3 <;> first | exact kv h3 | trivial
    · exact h1
  · rcases hprx i r' hr hb with ⟨r, h1, h2, h3, h4⟩ | h1
    · obtain ⟨⟨j, a1, a2⟩, a3⟩ := hw.prx i r h1 h2
      refine ⟨⟨j, by rw [h3]; exact a1, a2⟩, fun ks hk => ?_⟩
      rcases h4 ks hk with h5 | h5
      · exact hs.owned _ (a3 ks h5)
      · exact h5
    · exact h1

/-- The value of a source that exists does not change when the memory records initial values of new ones. -/
theorem cur_new {h' : H P} (l : List (Nat × SV P)) (hl : ∀ q ∈ l, h.nsrc ≤ q.1) (he : h'.inits = h.inits ++ l) {s : Nat} (hs : s < h.nsrc) :
    cur h' σ s = cur h σ s := by
  unfold cur M.resolve
  cases σ s <;> simp only [he]
  rw [initOf_append s h.nsrc hs h.inits l hl]

theorem newSrc_at (v : SV P) (own : Bool) (hv : own = true → OwnS E b h v) :
    At E b h σ (M.newSrc v own h) (fun s h' => (s ∈ h'.owned ↔ own = true) ∧ s < h'.nsrc ∧ h'.prx = h.prx ∧ h'.objs = h.objs ∧
      h'.run = h.run) := by
  have hf := FreshOp.newSrc v own (fun _ _ _ => false) σ h hw.fresh
  have ho := Prg.All.exec (fun _ _ _ => false) σ _ (OwnAt.newSrc v own h hw.inv)
  have hn : h.nsrc ∉ h.owned := fun h1 => absurd (hw.inv.owned _ h1) (Nat.lt_irrefl _)
  simp only [M.newSrc, Prg.exec, Res.mem] at hf ho
  refine .ret (region_grow hw hf ho.1 ho.2.2 (Nat.le_refl _) (fun s hs => ?_) (fun i r' hr hb => .inl ⟨r', hr, hb, rfl, fun ks hk => .inl hk⟩)
    (fun j arr props len hj hoj => hw.obj j arr props len hj hoj)) ho.2.2 ⟨by cases own <;> simp [hn], Nat.lt_succ_self _, rfl, rfl, rfl⟩
  by_cases h1 : s ∈ h.owned
  · exact .inl ⟨h1, cur_new hw [(h.nsrc, v)] (by simp) rfl (hw.inv.owned s h1)⟩
  · have h2 : own = true ∧ s = h.nsrc := by
      cases own
      · exact absurd hs h1
      · simpa [h1] using hs
    obtain ⟨hown, rfl⟩ := h2
    refine .inr ?_
    have hc : M.initOf (h.inits ++ [(h.nsrc, v)]) h.nsrc = v :=
      initOf_append_fresh _ _ _ (fun q hq => Nat.ne_of_lt (hw.fresh.inits q hq))
    unfold cur M.resolve
    rw [hw.fresh.unset _ (Nat.le_refl _)]
    simp only [hc]
    have := hv hown
    cases v <;> first | exact OwnV.same (σ' := σ) hw.inv hw.rx ho.1 ho.2.2 this | trivial

theorem addSource_at (i : Nat) (k : PKey) (s : Nat) (ho : ∀ r, prxAt h i = some r → r.born = h.run → s ∈ h.owned) :
    At E b h σ (addSource i k s h) (fun _ h' => h'.owned = h.owned) := by
  have hf := fresh_addSource i k s (fun _ _ _ => false) σ h hw.fresh
  have h1 := Prg.All.exec (fun _ _ _ => false) σ _ (OwnAt.addSource i k s h hw.inv)
  rw [addSource_eq] at hf h1 ⊢
  simp only [Prg.exec, Res.mem] at hf h1
  have hsame : (addSrcH i k s h).inits = h.inits ∧ (addSrcH i k s h).objs = h.objs ∧ (addSrcH i k s h).owned = h.owned := by
    unfold addSrcH; split <;> exact ⟨rfl, rfl, rfl⟩
  refine .ret (region_grow hw hf h1.1 h1.2.2 (by rw [hsame.2.1]; exact Nat.le_refl _) (fun t ht => .inl ?_) (fun j r' hj hb => .inl ?_)
    (fun j arr props len hj ho => by rw [hsame.2.1] at ho; exact hw.obj j arr props len hj ho)) h1.2.2 hsame.2.2
  · rw [hsame.2.2] at ht
    exact ⟨ht, by unfold cur M.resolve; rw [hsame.1]⟩
  · have hrun : (addSrcH i k s h).run = h.run := h1.2.2.run
    rw [hrun] at hb
    unfold addSrcH at hj
    cases hr : prxAt h i with
    | none => rw [hr] at hj; exact ⟨r', hj, hb, rfl, fun ks hk => .inl hk⟩
    | some r =>
      rw [hr] at hj
      by_cases hji : j = i
      · subst hji
        have := lset_self h.prx j { r with sources := r.sources ++ [(k, s)] } r hr
        simp only [prxAt] at hj this
        rw [this] at hj; cases hj
        refine ⟨r, hr, hb, rfl, fun ks hk => ?_⟩
        rcases List.mem_append.mp hk with hk | hk
        · exact .inl hk
        · simp only [List.mem_singleton] at hk; subst hk
          exact .inr (by rw [hsame.2.2]; exact ho r hr hb)
      · simp only [prxAt, lset_getElem?_ne _ _ _ _ hji] at hj
        exact ⟨r', hj, hb, rfl, fun ks hk => .inl hk⟩

/-- CreatePropertySource (sec-createpropertysource): the source belongs to the run that created the proxy. -/
theorem createProp_at (i : Nat) (k : PKey) (v : SV P) (hv : ∀ r, prxAt h i = some r → r.born = h.run → OwnS E b h v) :
    At E b h σ (createProp i k v h) (fun s h' => ∀ r, prxAt h i = some r → r.born = h.run → s ∈ h'.owned) := by
  have hrun := hw.runs
  have hin : inReaction h = true := hw.rx
  have hown : ∀ r, prxAt h i = some r → (ownAs h r.born = true ↔ r.born = h.run) := by
    intro r _
    simp only [ownAs, hin, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, by rw [h1]; exact hrun⟩⟩
  unfold createProp
  refine .bind (newSrc_at hw v _ (fun ho => ?_)) (fun s h1 σ1 hw1 s1 ⟨a1, _, a2, a3, a4⟩ => ?_)
  · cases hr : prxAt h i with
    | none => rw [hr] at ho; cases ho
    | some r => rw [hr] at ho; exact hv r hr ((hown r hr).mp ho)
  · have hs : ∀ r, prxAt h i = some r → r.born = h.run → s ∈ h1.owned := fun r hr hb => a1.mpr (by rw [hr]; exact (hown r hr).mpr hb)
    refine .bind (addSource_at hw1 i k s (fun r hr hb => ?_)) (fun _ h2 σ2 hw2 s2 e2 => .pure hw2 (fun r hr hb => by rw [e2]; exact hs r hr hb))
    have hr : prxAt h i = some r := by unfold prxAt at hr ⊢; rw [← a2]; exact hr
    exact hs r hr (by rw [← a4]; exact hb)

/-- The new proxy of CreateStateProxy. -/
theorem addPrx_at (own : Bool) (r : PR P) (hrb : r.born = if own then h.run else 0) (hver : r.version < h.nsrc)
    (hown : r.version ∈ h.owned ↔ own = true) (ht : own = true → (∃ j, r.target = .ho j ∧ b ≤ j) ∧ ∀ ks ∈ r.sources, ks.2 ∈ h.owned) :
    At E b h σ (.ret (.ok (XJ.prx h.prx.length) { h with prx := h.prx ++ [r] })) (fun v h' => own = true → OwnV E b h' v) := by
  have hrun := hw.runs
  have key : ∀ (j : Nat) (r' : PR P), (h.prx ++ [r])[j]? = some r' → h.prx[j]? = some r' ∨ r' = r := by
    intro j r' hj
    by_cases hlt : j < h.prx.length
    · rw [List.getElem?_append_left hlt] at hj; exact .inl hj
    · rw [List.getElem?_append_right (by omega)] at hj
      have := lt_of_getElem?_some hj
      simp only [List.length_singleton] at this
      have h0 : j - h.prx.length = 0 := by omega
      rw [h0] at hj
      exact .inr (by simpa using hj.symm)
  have hborn : own = true ↔ r.born = h.run := by
    rw [hrb]; cases own
    · simp [Ne.symm hrun]
    · simp
  have hi : OwnInv { h with prx := h.prx ++ [r] } := by
    refine ⟨hw.inv.owned, fun j r' hj => ?_, fun _ => ⟨hrun, fun j r' hj => ?_⟩⟩
    · rcases key j r' hj with h1 | rfl
      · exact hw.inv.ver j r' h1
      · exact hver
    · rcases key j r' hj with h1 | rfl
      · exact (hw.inv.own hw.rx).2 j r' h1
      · exact hown.trans hborn
  have hs : SameRun h { h with prx := h.prx ++ [r] } :=
    ⟨rfl, rfl, rfl, fun _ hs => hs, fun j r' hr => ⟨r', by simp only [prxAt] at hr ⊢; rw [List.getElem?_append_left (lt_of_getElem?_some hr)]; exact hr, rfl⟩,
      Nat.le_refl _, fun _ hs => .inl hs⟩
  refine .ret (region_grow (h' := { h with prx := h.prx ++ [r] }) hw ⟨hw.fresh.unset, hw.fresh.inits, hw.fresh.owned, hw.fresh.pos⟩ hi hs (Nat.le_refl _) (fun s h1 => .inl ⟨h1, rfl⟩)
    (fun j r' hj hb => ?_) hw.obj) hs (fun ho => ⟨r, ?_, hborn.mp ho⟩)
  · rcases key j r' hj with h1 | rfl
    · exact .inl ⟨r', h1, hb, rfl, fun ks hk => .inl hk⟩
    · exact .inr (ht (hborn.mpr hb))
  · simp only [prxAt]; rw [List.getElem?_append_right (Nat.le_refl _)]; simp

omit hw in
theorem mkProxyO_eq (own : Bool) (t : XJ P) (arr : Bool) : mkProxyO E own t arr h =
    M.bind (M.newSrc (.ver 0) own) (fun ver => M.bind (if arr = true then M.bind
      (M.newSrc (.js (.prim (E.O.ofNat (tLen E h.objs t)))) own) (fun ls => M.pure [(PKey.length, ls)]) else M.pure []) (fun srcs h' =>
        .ret (.ok (XJ.prx h'.prx.length) { h' with prx := h'.prx ++ [⟨t, srcs, ver, arr, if own = true then h'.run else 0⟩] }))) h := by
  cases arr <;> rfl

/-- Steps 6 and 7 of CreateStateProxy. -/
theorem mkProxyO_at (own : Bool) (t : XJ P) (arr : Bool) (ht : own = true → ∃ j, t = .ho j ∧ b ≤ j) :
    At E b h σ (mkProxyO E own t arr h) (fun v h' => own = true → OwnV E b h' v) := by
  rw [mkProxyO_eq]
  refine .bind (newSrc_at hw _ own (fun _ => trivial)) (fun ver h1 σ1 hw1 s1 ⟨a1, a2, _, _, _⟩ => ?_)
  refine .bind (R := fun srcs h2 => own = true → ∀ ks ∈ srcs, ks.2 ∈ h2.owned) ?_ (fun srcs h2 σ2 hw2 s2 a3 => ?_)
  · split
    · refine .bind (newSrc_at hw1 _ own (fun _ => trivial)) (fun ls h2 σ2 hw2 s2 ⟨c1, _⟩ => .pure hw2 (fun ho ks hk => ?_))
      simp only [List.mem_singleton] at hk; subst hk
      exact c1.mpr ho
    · exact .pure hw1 (fun _ ks hk => absurd hk List.not_mem_nil)
  · refine addPrx_at hw2 own _ rfl (Nat.lt_of_lt_of_le a2 s2.nsrc) ⟨fun hin => ?_, fun ho => s2.owned _ (a1.mpr ho)⟩
      (fun ho => ⟨ht ho, a3 ho⟩)
    rcases s2.newOwned _ hin with h3 | h3
    · exact a1.mp h3
    · have : ver < h1.nsrc := a2
      have h3 : h1.nsrc ≤ ver := h3
      omega

/-- CreateStateProxy (sec-createstateproxy) of a value of the run, by the run, gives a value of the run. -/
theorem proxifyO_at (own : Bool) (v : XJ P) (hv : own = true → OwnV E b h v) :
    At E b h σ (proxifyO E own v h) (fun v h' => own = true → OwnV E b h' v) := by
  unfold proxifyO
  split
  · exact .pure hw hv
  · have ht : ∀ k, kindOf E h.objs v = some k → (k = .plain ∨ k = .array) → own = true → ∃ j, v = .ho j ∧ b ≤ j := by
      intro k hk hk' ho
      have h1 := hv ho
      cases v with
      | ho j => exact ⟨j, rfl, h1⟩
      | ext a =>
        simp only [kindOf, Option.some.injEq] at hk
        have h1 : E.T.kind a ≠ .plain ∧ E.T.kind a ≠ .array ∧ ∀ i, E.T.kind a ≠ .wrapper i := h1
        rcases hk' with rfl | rfl
        · exact absurd hk h1.1
        · exact absurd hk h1.2.1
      | _ => simp [kindOf] at hk
    split
    · rename_i hk; exact mkProxyO_at hw _ _ _ (ht _ hk (.inl rfl))
    · rename_i hk; exact mkProxyO_at hw _ _ _ (ht _ hk (.inr rfl))
    · exact .pure hw hv

theorem proxify_at {v : XJ P} (hv : OwnV E b h v) : At E b h σ (proxify E v h) (fun v h' => OwnV E b h' v) :=
  .imp (proxifyO_at hw _ v (fun _ => hv)) (fun _ _ h1 => h1 hw.rx)

theorem objs_at {os : List (HObj P)} (hl : h.objs.length ≤ os.length)
    (ho : ∀ j arr props len, b ≤ j → os[j]? = some (.ord arr props len) → ∀ p ∈ props, OwnV E b h p.2) {α : Type} {a : α}
    {R : α → H P → Prop} (hr : R a { h with objs := os }) : At E b h σ (.ret (.ok a { h with objs := os })) R := by
  have hs : SameRun h { h with objs := os } :=
    ⟨rfl, rfl, rfl, fun _ hs => hs, fun j r hr => ⟨r, hr, rfl⟩, Nat.le_refl _, fun _ hs => .inl hs⟩
  refine .ret (region_grow (h' := { h with objs := os }) hw ⟨hw.fresh.unset, hw.fresh.inits, hw.fresh.owned, hw.fresh.pos⟩ ⟨hw.inv.owned, hw.inv.ver, hw.inv.own⟩ hs hl
    (fun s h1 => .inl ⟨h1, rfl⟩) (fun i r' h1 h2 => .inl ⟨r', h1, h2, rfl, fun ks hk => .inl hk⟩) ho) hs hr

theorem alloc_at (arr : Bool) : At E b h σ (allocObj (.ord arr [] 0) h) (fun v h' => OwnV E b h' v) := by
  unfold allocObj
  refine objs_at hw (by simp) (fun j a props len hj ho p hp => ?_) hw.len
  by_cases hlt : j < h.objs.length
  · rw [List.getElem?_append_left hlt] at ho; exact hw.obj j a props len hj ho p hp
  · rw [List.getElem?_append_right (by omega)] at ho
    have := lt_of_getElem?_some ho
    simp only [List.length_singleton] at this
    have h0 : j - h.objs.length = 0 := by omega
    rw [h0] at ho
    simp at ho
    rw [ho.2.1] at hp
    exact absurd hp List.not_mem_nil

omit hw in
theorem mem_putKey : ∀ (l : List (PKey × XJ P)) (k : PKey) (v : XJ P) (p : PKey × XJ P), p ∈ putKey l k v → p ∈ l ∨ p.2 = v
  | [], k, v, p, h => by simp [putKey] at h; exact .inr (by rw [h])
  | (k', w) :: l, k, v, p, h => by
    unfold putKey at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr rfl
      · exact .inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inl List.mem_cons_self
      · rcases mem_putKey l k v p h with h1 | h1
        · exact .inl (List.mem_cons_of_mem _ h1)
        · exact .inr h1

omit hw [DecidableEq P] in
theorem lset_length {α : Type} : ∀ (l : List α) (i : Nat) (a : α), (lset l i a).length = l.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, a => by simp [lset, lset_length l i a]

/-- A write of an object of the run (or of any ordinary object, with a value of the run). -/
theorem objWrite_at {i : Nat} {o o' : HObj P} (hi : h.objs[i]? = some o)
    (ho : ∀ arr props len, o' = .ord arr props len → ∃ props' len', o = .ord arr props' len' ∧ ∀ p ∈ props, p ∈ props' ∨ OwnV E b h p.2) :
    At E b h σ (.ret (.ok () { h with objs := lset h.objs i o' }) : Prg (SV P) (Res P Unit)) (fun _ _ => True) := by
  refine objs_at hw (by rw [lset_length]; exact Nat.le_refl _) (fun j arr props len hj h1 p hp => ?_) trivial
  by_cases hji : j = i
  · subst hji
    rw [lset_self _ _ _ _ hi] at h1
    obtain ⟨props', len', h2, h3⟩ := ho arr props len (by simpa using h1)
    rcases h3 p hp with h4 | h4
    · exact hw.obj j arr props' len' hj (by rw [hi, h2]) p h4
    · exact h4
  · rw [lset_getElem?_ne _ _ _ _ hji] at h1
    exact hw.obj j arr props len hj h1 p hp

theorem objSet_at (i : Nat) (k : PKey) {v : XJ P} (hv : OwnV E b h v) : At E b h σ (objSet E i k v h) (fun _ _ => True) := by
  unfold objSet
  split
  · rename_i o hi
    refine objWrite_at hw hi (fun arr props len he => ?_)
    cases o with
    | ord a ps l =>
      simp only [ordSet] at he
      split at he
      · split at he
        · cases he; exact ⟨_, _, rfl, fun p hp => .inl ((List.mem_filter.mp hp).1)⟩
        · cases he; exact ⟨_, _, rfl, fun p hp => .inl hp⟩
      · cases he
        refine ⟨_, _, rfl, fun p hp => ?_⟩
        rcases mem_putKey _ _ _ _ hp with h1 | h1
        · exact .inl h1
        · exact .inr (by rw [h1]; exact hv)
    | _ => simp [ordSet] at he
  · exact .ret hw (.refl h) trivial

theorem objDel_at (i : Nat) (k : PKey) : At E b h σ (objDel i k h) (fun _ _ => True) := by
  unfold objDel
  split
  · rename_i o hi
    refine objWrite_at hw hi (fun arr props len he => ?_)
    cases o with
    | ord a ps l =>
      simp only [ordDel] at he
      split at he
      · cases he; exact ⟨_, _, rfl, fun p hp => .inl hp⟩
      · cases he; exact ⟨_, _, rfl, fun p hp => .inl ((List.mem_filter.mp hp).1)⟩
    | _ => simp [ordDel] at he
  · exact .ret hw (.refl h) trivial

end ops

section programs
variable {b : Nat} {h : H P} {σ : Nat → SV P}

theorem srcOf_mem' : ∀ {l : List (PKey × Nat)} {k : PKey} {s : Nat}, srcOf l k = some s → (k, s) ∈ l
  | (k', s') :: l, k, s, h => by
    unfold srcOf at h
    split at h
    · rename_i hk; cases h; subst hk; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (srcOf_mem' h)

theorem propOf_mem' : ∀ {l : List (PKey × XJ P)} {k : PKey} {v : XJ P}, propOf l k = some v → (k, v) ∈ l
  | (k', s') :: l, k, s, h => by
    unfold propOf at h
    split at h
    · rename_i hk; cases h; subst hk; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (propOf_mem' h)

/-- A list of property sources that the run owns. -/
def SrcsOwned (h : H P) (l : List (PKey × Nat)) : Prop := ∀ ks ∈ l, ks.2 ∈ h.owned

theorem SrcsOwned.of {l : List (PKey × Nat)} (hl : SrcsOwned h l) {k : PKey} {s : Nat} (hs : srcOf l k = some s) : s ∈ h.owned :=
  hl _ (srcOf_mem' hs)

theorem SrcsOwned.same {h' : H P} {l : List (PKey × Nat)} (hl : SrcsOwned h l) (hs : SameRun h h') : SrcsOwned h' l :=
  fun ks hk => hs.owned _ (hl ks hk)

theorem Region.keepPrx {h' : H P} {σ' : Nat → SV P} (hw : Region E b h σ) (hw' : Region E b h' σ') (hs : SameRun h h') {i : Nat}
    (ho : OwnV E b h (.prx i)) : OwnV E b h' (.prx i) := hw.keepV hw' hs ho

theorem Region.srcs (hw : Region E b h σ) {i : Nat} {r : PR P} (ho : OwnV E b h (.prx i)) (hr : prxAt h i = some r) :
    r.born = h.run ∧ (∃ j, r.target = .ho j ∧ b ≤ j) ∧ SrcsOwned h r.sources ∧ r.version ∈ h.owned := by
  obtain ⟨r', hr', hb⟩ := ho
  rw [hr] at hr'; cases hr'
  obtain ⟨h1, h2⟩ := hw.prx i r hr hb
  exact ⟨hb, h1, h2, hw.version hr hb⟩

theorem decode_own {v : SV P} (hv : OwnS E b h v) : OwnV E b h (decode v) := by cases v <;> first | exact hv | trivial

variable (hE : EnvPlain E)
include hE

theorem fns_at (hw : Region E b h σ) (f : Nat) (t : XJ P) (args : List (XJ P)) :
    At E b h σ (E.fns f t args h) (fun v h' => OwnV E b h' v) := fun eq => by
  obtain ⟨a1, a2, a3, a4⟩ := hE.fns f t args eq σ h b hw
  exact ⟨a1, a2, a3, fun a h' he => (a4 a h' he).own⟩

theorem toPrim_at (hw : Region E b h σ) (v : XJ P) : At E b h σ (E.toPrim v h) (fun _ _ => True) := fun eq => by
  obtain ⟨a1, a2, a3⟩ := hE.toPrim v eq σ h b hw
  exact ⟨a1, a2, a3, fun _ _ _ => trivial⟩

/-- A property of an object of the run, or of an object outside the runtime, holds a value of the run. -/
theorem tGet_at (hw : Region E b h σ) (t : XJ P) (k : PKey) (recv : XJ P) :
    At E b h σ (tGet E t k recv h) (fun v h' => (∀ i, t ≠ .prx i) → (∀ j, t = .ho j → b ≤ j) → OwnV E b h' v) := by
  have call : ∀ d : Option (Desc P), (∀ v w e c, d = some (.data v w e c) → (∀ i, t ≠ .prx i) → (∀ j, t = .ho j → b ≤ j) → OwnV E b h v) →
      At E b h σ ((match d with
        | some (.data v _ _ _) => M.pure v
        | some (.acc (some g) _ _ _) => E.fns g recv []
        | _ => M.pure .undef : M P (XJ P)) h) (fun v h' => (∀ i, t ≠ .prx i) → (∀ j, t = .ho j → b ≤ j) → OwnV E b h' v) := by
    intro d hd
    rcases d with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩
    · exact .pure hw (fun _ _ => trivial)
    · exact .pure hw (hd v w e c rfl)
    · exact .pure hw (fun _ _ => trivial)
    · exact .imp (fns_at hE hw _ _ _) (fun _ _ h1 _ _ => h1)
  unfold tGet
  dsimp only
  split
  · rename_i d hd
    refine call _ (fun v w e c he _ hb => ?_)
    cases he
    cases t with
    | ext a => exact (hE.gop a k v w e c hd).own
    | ho j =>
      simp only [tGop] at hd
      split at hd
      · rename_i arr props len ho
        split at hd
        · simp only [Option.some.injEq, Desc.data.injEq] at hd; rw [← hd.1]; trivial
        · simp only [Option.map_eq_some_iff, Desc.data.injEq] at hd
          obtain ⟨v', h1, h2, _⟩ := hd
          subst h2
          exact hw.obj j arr props len (hb j rfl) ho _ (propOf_mem' h1)
      · cases hd
    | _ => simp [tGop] at hd
  · refine call _ (fun v w e c he _ _ => ?_)
    cases t with
    | ext a => exact (hE.inh a k v w e c he).own
    | ho j =>
      simp only [tInh] at he
      split at he
      · cases he
      · split at he
        · rename_i d hd; cases he; exact (hE.gop _ k v w e c hd).own
        · exact (hE.inh _ k v w e c he).own
    | _ => simp [tInh] at he

theorem initial_at (hw : Region E b h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) (k : PKey) (has : Bool) :
    At E b h σ (initial E r.born r.target k has h) (fun v h' => r.born = h.run → OwnS E b h' v) := by
  unfold initial
  simp only [M.bind_eq, M.pure_eq]
  split
  · refine .bind (tGet_at hE hw r.target k r.target) (fun x h1 σ1 hw1 s1 a1 => ?_)
    refine .bind (R := fun v h' => r.born = h.run → OwnV E b h' v)
      (.imp (proxifyO_at hw1 (ownAs h1 r.born) x (fun ho => ?_)) (fun v h' h2 hb => h2 ?_)) (fun v h2 σ2 hw2 s2 a2 => .pure hw2 a2)
    · have hb : r.born = h.run := by
        simp only [ownAs, Bool.and_eq_true, decide_eq_true_eq] at ho; rw [ho.1.2, s1.run]
      obtain ⟨j, h3, h4⟩ := (hw.prx i r hr hb).1
      exact a1 (fun i hi => by rw [h3] at hi; cases hi) (fun j' hj => by rw [h3] at hj; cases hj; exact h4)
    · have h3 : inReaction h1 = true := hw1.rx
      have h4 := hw1.runs
      simp only [ownAs, h3, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      rw [s1.run] at h4 ⊢
      exact ⟨hb, by rw [hb]; exact h4⟩
  · exact .pure hw (fun _ => trivial)

/-- StateProxyGet (sec-stateproxyget): the value that a proxy of the run gives is of the run. -/
theorem pget_at (hw : Region E b h σ) (i : Nat) (k : PKey) :
    At E b h σ (pget E i k h) (fun v h' => OwnV E b h (.prx i) → OwnV E b h' v) := by
  unfold pget
  split
  · exact .pure hw (fun _ => trivial)
  · rename_i r hr
    have rb : OwnV E b h (.prx i) → r.born = h.run := fun ho => (hw.srcs ho hr).1
    dsimp only
    split
    · rename_i s hs
      refine .bind (getS_at hw s) (fun v h1 σ1 hw1 s1 ⟨e1, e2⟩ => ?_)
      subst e1; subst e2
      exact .pure hw1 (fun ho => decode_own (hw.src s ((hw.srcs ho hr).2.2.1.of hs)))
    · split
      · refine .bind (initial_at hE hw hr k _) (fun init h1 σ1 hw1 s1 a1 => ?_)
        refine .bind (R := fun s h' => OwnV E b h (.prx i) → s ∈ h'.owned) (.imp (createProp_at hw1 i k init (fun r1 hr1 hb1 => a1 ?_)) (fun s h' h2 ho => ?_)) (fun s h2 σ2 hw2 s2 a2 => ?_)
        · obtain ⟨r2, h2, h3⟩ := s1.ver i r hr
          rw [hr1] at h2; cases h2
          have := hw1.version hr1 hb1
          rw [h3] at this
          rcases s1.newOwned _ this with h4 | h4
          · exact ((hw.inv.own hw.rx).2 i r hr).mp h4
          · have := hw.inv.ver i r hr; omega
        · obtain ⟨r1, h3, h4⟩ := hw.keepPrx hw1 s1 ho
          exact h2 r1 h3 h4
        · refine .bind (getS_at hw2 s) (fun v h3 σ3 hw3 s3 ⟨e1, e2⟩ => ?_)
          subst e1; subst e2
          exact .pure hw3 (fun ho => decode_own (hw2.src s (a2 ho)))
      · refine .imp (tGet_at hE hw r.target k _) (fun v h' h1 ho => ?_)
        obtain ⟨j, h3, h4⟩ := (hw.srcs ho hr).2.1
        exact h1 (fun i hi => by rw [h3] at hi; cases hi) (fun j' hj => by rw [h3] at hj; cases hj; exact h4)

omit hE in
theorem kind_wrapper {a i : Nat} (hi : (match E.T.kind a with | .wrapper i => some i | _ => none) = some i) :
    E.T.kind a = .wrapper i := by
  split at hi
  · rename_i j hk; cases hi; exact hk
  · cases hi

/-- [[Get]] of a value of the run gives a value of the run. -/
theorem vGet_at (hw : Region E b h σ) (v : XJ P) (k : PKey) : At E b h σ (vGet E v k h) (fun w h' => OwnV E b h v → OwnV E b h' w) := by
  unfold vGet
  cases v with
  | prx i => exact pget_at hE hw i k
  | ext a =>
    simp only [proxyOf]
    split
    · rename_i i hi
      refine .imp (pget_at hE hw i k) (fun w h' h1 ho => ?_)
      exact absurd hi (ho.2.2 i)
    · exact .imp (tGet_at hE hw _ k _) (fun w h' h1 _ => h1 (by simp) (by simp))
  | ho j => exact .imp (tGet_at hE hw _ k _) (fun w h' h1 ho => h1 (by simp) (fun j' hj => by cases hj; exact ho))
  | _ => exact .pure hw (fun _ => trivial)

omit hE in
theorem bumpV_ne (v : SV P) : bumpV v ≠ .unset := by cases v <;> simp [bumpV]
omit hE in
theorem bumpV_own (v : SV P) : OwnS E b h (bumpV v) := by cases v <;> trivial

omit hE in
theorem bumpVersion_at (hw : Region E b h σ) {r : PR P} (hr : r.version ∈ h.owned) : At E b h σ (bumpVersion r h) (fun _ _ => True) := by
  unfold bumpVersion
  simp only [M.bind_eq]
  refine .bind (peekS_at hw _) (fun v h1 σ1 hw1 s1 ⟨e1, _⟩ => ?_)
  subst e1
  exact .imp (setS_at hw1 hr (bumpV_own v) (bumpV_ne v)) (fun _ _ _ => trivial)

theorem toLen_at (hw : Region E b h σ) (v : XJ P) : At E b h σ (toLen E v h) (fun _ _ => True) := by
  unfold toLen
  simp only [M.bind_eq, M.pure_eq]
  ats
  · ats
    · exact .pure hw trivial
    · exact .rangeError hw
  · exact .rangeError hw
  · refine .bind (toPrim_at hE hw _) (fun p1 h1 σ1 hw1 s1 _ => .bind (toPrim_at hE hw1 _) (fun p2 h2 σ2 hw2 s2 _ => ?_))
    ats
    · exact .pure hw2 trivial
    · exact .rangeError hw2

omit hE in
theorem truncOne_at (hw : Region E b h σ) {i : Nat} (ho : OwnV E b h (.prx i)) (n : Nat) :
    At E b h σ (truncOne E i n h) (fun _ _ => True) := by
  unfold truncOne
  ats
  · exact .pure hw trivial
  · rename_i r hr
    ats
    · rename_i s hs
      refine .bind (peekS_at hw _) (fun v h1 σ1 hw1 s1 ⟨e1, _⟩ => ?_)
      subst e1
      exact .bind (setS_at hw1 ((hw.srcs ho hr).2.2.1.of hs) trivial (by simp)) (fun _ h2 σ2 hw2 s2 _ => .pure hw2 trivial)
    · ats
      · exact .bind (createProp_at hw i _ _ (fun _ _ _ => trivial)) (fun _ h2 σ2 hw2 s2 _ => .pure hw2 trivial)
      · exact .pure hw trivial

omit hE in
theorem truncate_at {i : Nat} : ∀ (ns : List Nat) {h : H P} {σ : Nat → SV P}, Region E b h σ → OwnV E b h (.prx i) →
    At E b h σ (truncate E i ns h) (fun _ _ => True)
  | [], h, σ, hw, _ => .pure hw trivial
  | n :: ns, h, σ, hw, ho => by
    unfold truncate
    simp only [M.bind_eq, M.pure_eq]
    exact .bind (truncOne_at hw ho n) (fun _ h1 σ1 hw1 s1 _ => .bind (truncate_at ns hw1 (hw.keepPrx hw1 s1 ho))
      (fun _ h2 σ2 hw2 s2 _ => .pure hw2 trivial))

omit hE in
theorem extendLen_at (hw : Region E b h σ) {r : PR P} (hr : SrcsOwned h r.sources) (k : PKey) :
    At E b h σ (extendLen E r k h) (fun _ _ => True) := by
  unfold extendLen
  simp only [M.bind_eq, M.pure_eq]
  ats
  · rename_i n ls hs
    ats
    · refine .bind (peekS_at hw _) (fun v h1 σ1 hw1 s1 ⟨e1, _⟩ => ?_)
      subst e1
      ats
      · exact .imp (setS_at hw1 (hr.of hs) trivial (by simp)) (fun _ _ _ => trivial)
      · exact .pure hw1 trivial
    · exact .pure hw trivial
  · exact .pure hw trivial

omit hE in
/-- Step 10 of StateProxySet. -/
theorem grow_at (hw : Region E b h σ) {i : Nat} (ho : OwnV E b h (.prx i)) (k : PKey) :
    At E b h σ (M.bind M.getH (fun h => match prxAt h i with
        | some r' => M.bind (extendLen E r' k) (fun _ => bumpVersion r')
        | none => M.pure ()) h) (fun _ _ => True) := by
  refine .bind (getH_at hw) (fun h0 h1 σ1 hw1 s1 ⟨e1, e2⟩ => ?_)
  subst e1; subst e2
  ats
  · rename_i r hr
    obtain ⟨_, _, h2, h3⟩ := hw1.srcs ho hr
    exact .bind (extendLen_at hw1 h2 k) (fun _ h2 σ2 hw2 s2 _ => bumpVersion_at hw2 (s2.owned _ h3))
  · exact .pure hw1 trivial

theorem callSetter_at (hw : Region E b h σ) (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (os : List (HObj P)) :
    At E b h σ (callSetter E i r k v os h) (fun _ _ => True) := by
  unfold callSetter
  ats
  · exact .bind (fns_at hE hw _ _ _) (fun _ h1 σ1 hw1 s1 _ => .pure hw1 trivial)
  · exact .pure hw trivial

theorem psetTail_at (hw : Region E b h σ) {i : Nat} (ho : OwnV E b h (.prx i)) {r : PR P} (hr : SrcsOwned h r.sources) (k : PKey)
    {v : XJ P} (hv : OwnV E b h v) (has0 : Bool) : At E b h σ (psetTail E i r k v has0 h) (fun _ _ => True) := by
  have last : ∀ (has : Bool) {h1 : H P} {σ1 : Nat → SV P}, Region E b h1 σ1 → OwnV E b h1 (.prx i) →
      At E b h1 σ1 ((if (!has) = true then M.bind M.getH (fun h => match prxAt h i with
        | some r' => M.bind (extendLen E r' k) (fun _ => bumpVersion r')
        | none => M.pure ()) else M.pure () : M P Unit) h1) (fun _ _ => True) := by
    intro has h1 σ1 hw1 ho1
    ats
    · exact grow_at hw1 ho1 k
    · exact .pure hw1 trivial
  have cont : ∀ (has : Bool) {h1 : H P} {σ1 : Nat → SV P}, Region E b h1 σ1 → OwnV E b h1 (.prx i) →
      At E b h1 σ1 ((M.bind M.getH (fun h => match tGop E h.objs r.target k with
        | some (.acc _ (some f) _ _) => M.bind (E.fns f (.prx i) [v]) (fun _ => if (!has) = true then M.bind M.getH (fun h => match prxAt h i with
          | some r' => M.bind (extendLen E r' k) (fun _ => bumpVersion r')
          | none => M.pure ()) else M.pure ())
        | _ => if (!has) = true then M.bind M.getH (fun h => match prxAt h i with
          | some r' => M.bind (extendLen E r' k) (fun _ => bumpVersion r')
          | none => M.pure ()) else M.pure ()) : M P Unit) h1) (fun _ _ => True) := by
    intro has h1 σ1 hw1 ho1
    refine .bind (getH_at hw1) (fun h0 h2 σ2 hw2 s2 ⟨e1, e2⟩ => ?_)
    subst e1; subst e2
    ats
    · exact .bind (fns_at hE hw2 _ _ _) (fun _ h3 σ3 hw3 s3 _ => last has hw3 (hw2.keepPrx hw3 s3 ho1))
    · exact last has hw2 ho1
  unfold psetTail
  simp only [M.bind_eq, M.pure_eq]
  ats
  · refine .bind (getH_at hw) (fun h0 h1 σ1 hw1 s1 ⟨e1, e2⟩ => ?_)
    subst e1; subst e2
    ats
    · refine .bind (createProp_at hw1 i k _ (fun _ _ _ => trivial)) (fun s h2 σ2 hw2 s2 a2 => ?_)
      refine .bind (proxify_at hw2 (hw1.keepV hw2 s2 hv)) (fun pv h3 σ3 hw3 s3 a3 => ?_)
      obtain ⟨r1, h5, h6⟩ := ho
      refine .bind (setS_at hw3 (s3.owned _ (a2 r1 h5 h6)) a3 (by simp)) (fun _ h4 σ4 hw4 s4 _ => ?_)
      exact cont has0 hw4 (hw1.keepPrx hw4 ((s2.trans s3).trans s4) ⟨r1, h5, h6⟩)
    · exact cont has0 hw1 ho
  · rename_i s hs
    refine .bind (peekS_at hw _) (fun old h1 σ1 hw1 s1 ⟨e1, _⟩ => ?_)
    subst e1
    refine .bind (proxify_at hw1 hv) (fun pv h3 σ3 hw3 s3 a3 => ?_)
    refine .bind (setS_at hw3 (s3.owned _ (hr.of hs)) a3 (by simp)) (fun _ h4 σ4 hw4 s4 _ => ?_)
    exact cont _ hw4 (hw1.keepPrx hw4 (s3.trans s4) ho)

theorem pset_at (hw : Region E b h σ) {i : Nat} (ho : OwnV E b h (.prx i)) (k : PKey) {v : XJ P} (hv : OwnV E b h v) :
    At E b h σ (pset E i k v h) (fun _ _ => True) := by
  unfold pset
  ats
  · exact .pure hw trivial
  · rename_i r hr
    obtain ⟨_, _, hs, hver⟩ := hw.srcs ho hr
    simp only [M.bind_eq, M.pure_eq]
    refine .bind (check_at hw hver) (fun _ h1 σ1 hw1 s1 e1 => ?_)
    subst e1
    refine .bind (getH_at hw1) (fun h0 h2 σ2 hw2 s2 ⟨e1, e2⟩ => ?_)
    subst e1; subst e2
    ats
    · refine .bind (toLen_at hE hw2 v) (fun n h3 σ3 hw3 s3 _ => ?_)
      have cont : ∀ (l : SV P) {h3 : H P} {σ3 : Nat → SV P}, Region E b h3 σ3 → SameRun h2 h3 → At E b h3 σ3 (M.bind (truncate E i (List.range' n (lenOfSV E l - n))) (fun removed =>
          if removed = true then M.bind (bumpVersion r) (fun _ => psetTail E i r k (.prim (E.O.ofNat n))
              ((tGop E h2.objs r.target k).isSome || inhIgnored E h2.objs r.target k))
          else psetTail E i r k (.prim (E.O.ofNat n)) ((tGop E h2.objs r.target k).isSome || inhIgnored E h2.objs r.target k)) h3)
          (fun _ _ => True) := by
        intro l h3 σ3 hw3 s3
        refine .bind (truncate_at _ hw3 (hw2.keepPrx hw3 s3 ho)) (fun rem h5 σ5 hw5 s6 _ => ?_)
        have s7 := s3.trans s6
        ats
        · exact .bind (bumpVersion_at hw5 (s7.owned _ hver)) (fun _ h6 σ6 hw6 s8 _ =>
            psetTail_at hE hw6 (hw2.keepPrx hw6 (s7.trans s8) ho) (hs.same (s7.trans s8)) k (v := .prim _) trivial _)
        · exact psetTail_at hE hw5 (hw2.keepPrx hw5 s7 ho) (hs.same s7) k (v := .prim _) trivial _
      ats
      · refine .bind (peekS_at hw3 _) (fun l h4 σ4 hw4 s4 ⟨e1, _⟩ => ?_)
        subst e1
        exact cont _ hw4 s3
      · exact cont _ hw3 s3
    · exact psetTail_at hE hw2 ho hs k hv _

/-- The assignment of a property of a proxy of the run. -/
theorem psetX_at (hw : Region E b h σ) {i : Nat} (ho : OwnV E b h (.prx i)) (k : PKey) {v : XJ P} (hv : OwnV E b h v) :
    At E b h σ (psetX E i k v h) (fun _ _ => True) := by
  unfold psetX
  ats
  · exact .pure hw trivial
  · rename_i r hr
    obtain ⟨_, _, hs, hver⟩ := hw.srcs ho hr
    ats
    · exact pset_at hE hw ho k hv
    · rename_i s hk
      ats
      · exact pset_at hE hw ho k hv
      · refine .bind (check_at hw hver) (fun _ h1 σ1 hw1 s1 e1 => ?_)
        subst e1
        unfold psetHit
        refine .bind (peekS_at hw1 _) (fun old h2 σ2 hw2 s2 ⟨e1, _⟩ => ?_)
        subst e1
        refine .bind (proxify_at hw2 hv) (fun pv h3 σ3 hw3 s3 a3 => ?_)
        refine .bind (setSrc_at hw3 (s3.owned _ (hs.of hk)) a3 (by simp)) (fun _ h4 σ4 hw4 s4 e4 => ?_)
        subst e4
        refine .bind (getH_at hw4) (fun h0 h5 σ5 hw5 s5 ⟨e1, e2⟩ => ?_)
        subst e1; subst e2
        refine .bind (callSetter_at hE hw5 i r k v _) (fun _ h6 σ6 hw6 s6 _ => ?_)
        ats
        · exact grow_at hw6 (hw2.keepPrx hw6 (s3.trans s6) ho) k
        · exact .pure hw6 trivial

theorem setVal_at (hw : Region E b h σ) {o : XJ P} (ho : OwnV E b h o) (k : PKey) {v : XJ P} (hv : OwnV E b h v) :
    At E b h σ (setVal E o k v h) (fun _ _ => True) := by
  unfold setVal
  cases o with
  | prx i =>
    simp only [proxyOf, proxySetX]
    refine .bind (psetX_at hE hw ho k hv) (fun _ h1 σ1 hw1 s1 _ => .bind (getH_at hw1) (fun h0 h2 σ2 hw2 s2 ⟨e1, e2⟩ => ?_))
    subst e1; subst e2
    ats
    · ats
      · exact .pure hw2 trivial
      · exact .typeError hw2
    · exact .pure hw2 trivial
  | ext a =>
    simp only [proxyOf]
    ats
    · rename_i i hi
      exact absurd (kind_wrapper hi) (ho.2.2 i)
    · exact .pure hw trivial
  | ho j => exact objSet_at hw j k hv
  | _ => exact .pure hw trivial

theorem pdelete_at (hw : Region E b h σ) {i : Nat} (ho : OwnV E b h (.prx i)) (k : PKey) :
    At E b h σ (pdelete E i k h) (fun _ _ => True) := by
  unfold pdelete
  ats
  · exact .pure hw trivial
  · rename_i r hr
    obtain ⟨_, _, hs, hver⟩ := hw.srcs ho hr
    simp only [M.bind_eq, M.pure_eq]
    refine .bind (check_at hw hver) (fun _ h1 σ1 hw1 s1 e1 => ?_)
    subst e1
    have cont : ∀ {h1 : H P} {σ1 : Nat → SV P}, Region E b h1 σ1 → At E b h1 σ1 (M.bind M.getH (fun h =>
        if E.inv.del (tExt E r.target) (tGop E h.objs r.target k) = true then M.pure () else M.throw .typeError) h1) (fun _ _ => True) := by
      intro h1 σ1 hw1
      refine .bind (getH_at hw1) (fun h0 h3 σ3 hw3 s3 ⟨e1, e2⟩ => ?_)
      ats
      · exact .pure hw3 trivial
      · exact .typeError hw3
    ats
    · refine .bind (getH_at hw1) (fun h0 h2 σ2 hw2 s2 ⟨e1, e2⟩ => ?_)
      subst e1; subst e2
      ats
      · exact .bind (createProp_at hw2 i k _ (fun _ _ _ => trivial)) (fun _ h3 σ3 hw3 s3 _ =>
          .bind (bumpVersion_at hw3 (s3.owned _ hver)) (fun _ h4 σ4 hw4 s4 _ => cont hw4))
      · exact cont hw2
    · rename_i s hk
      exact .bind (setS_at hw1 (hs.of hk) trivial (by simp)) (fun _ h3 σ3 hw3 s3 _ =>
        .bind (bumpVersion_at hw3 (s3.owned _ hver)) (fun _ h4 σ4 hw4 s4 _ => cont hw4))

theorem delVal_at (hw : Region E b h σ) {o : XJ P} (ho : OwnV E b h o) (k : PKey) : At E b h σ (delVal E o k h) (fun _ _ => True) := by
  unfold delVal
  cases o with
  | prx i => exact pdelete_at hE hw ho k
  | ext a =>
    simp only [proxyOf]
    ats
    · rename_i i hi
      exact absurd (kind_wrapper hi) (ho.2.2 i)
    · exact .pure hw trivial
  | ho j => exact objDel_at hw j k
  | _ => exact .pure hw trivial

theorem pushVal_at (hw : Region E b h σ) {o : XJ P} (ho : OwnV E b h o) {v : XJ P} (hv : OwnV E b h v) :
    At E b h σ (pushVal E o v h) (fun w h' => OwnV E b h' w) := by
  unfold pushVal
  refine .bind (vGet_at hE hw o _) (fun l h1 σ1 hw1 s1 _ => ?_)
  refine .bind (setVal_at hE hw1 (hw.keepV hw1 s1 ho) _ (hw.keepV hw1 s1 hv)) (fun _ h2 σ2 hw2 s2 _ => ?_)
  exact .bind (setVal_at hE hw2 (hw.keepV hw2 (s1.trans s2) ho) _ trivial) (fun _ h3 σ3 hw3 s3 _ => .pure hw3 trivial)

omit hE in
theorem conv_at (hw : Region E b h σ) (raw : Bool) {v : XJ P} (hv : OwnV E b h v) :
    At E b h σ (conv E raw v h) (fun w h' => OwnV E b h' w) := by
  unfold conv
  ats
  · exact .pure hw hv
  · exact proxify_at hw hv

omit hE in
theorem setVarX_at (hw : Region E b h σ) {s : Nat} (hs : s ∈ h.owned) (raw : Bool) {v : XJ P} (hv : OwnV E b h v) :
    At E b h σ (setVarX E s raw v h) (fun w h' => OwnV E b h' w) := by
  unfold setVarX
  refine .bind (check_at hw hs) (fun _ h1 σ1 hw1 s1 e1 => ?_)
  subst e1
  refine .bind (conv_at hw1 raw hv) (fun pv h2 σ2 hw2 s2 a2 => ?_)
  refine .bind (setSrc_at hw2 (s2.owned _ hs) a2 (by simp)) (fun _ h3 σ3 hw3 s3 e3 => ?_)
  subst e3
  exact .pure hw3 a2

omit hE in
/-- `$state(v)` in a run creates a source that the run owns. -/
theorem stateVar_at (hw : Region E b h σ) (raw : Bool) {v : XJ P} (hv : OwnV E b h v) :
    At E b h σ (stateVar E raw v h) (fun s h' => s ∈ h'.owned) := by
  have e : stateVar E raw v = M.bind (conv E raw v) (fun pv => M.bind M.getH (fun h => M.newSrc (.js pv) (inReaction h))) := by
    cases raw <;> rfl
  rw [e]
  refine .bind (conv_at hw raw hv) (fun pv h2 σ2 hw2 s2 a2 => ?_)
  refine .bind (getH_at hw2) (fun h0 h3 σ3 hw3 s3 ⟨e1, e2⟩ => ?_)
  subst e1; subst e2
  exact .imp (newSrc_at hw3 _ _ (fun _ => a2)) (fun s h' h4 => h4.1.mpr hw3.rx)

end programs

end SvelteReactivity.Pkg04State06
