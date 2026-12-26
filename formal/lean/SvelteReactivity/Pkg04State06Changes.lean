/-
  Annex D.1, package 04-state-06: `delete`, `push` and an assignment of `length` re-run the readers of the property that they
  change (state.module.import-reactive, state.passing.proxy).

  * `Stays`: the memory keeps the sources of the proxies and the initial values. Every operation of the runtime does
    (`prm_stays`), so an operation that has not changed a source leaves its value (`changes_or_same`), and a later Set
    of the same operation finds it.
  * `delVal_changes`, `length_changes`, `truncate_changes`, `push_changes`, `push_index_changes`: the Set of the source of the
    deleted property, of `length`, of an index that a smaller `length` removes, and of the index that `push` writes.
  * `delete_reruns`, `length_reruns`, `push_reruns` (req state.module.import-reactive, req state.passing.proxy): the same as
    `property_reruns` for these changes.

  Clause references: sec-state-passing, sec-state-modules-runtime, sec-stateproxyset, sec-stateproxydelete, sec-set,
  sec-scheduleeffect.
-/
import SvelteReactivity.Pkg04State06Reads

namespace SvelteReactivity.Pkg04State06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {J : JS P} {loaded : Bool} {eq : Nat → SV P → SV P → Bool}

/-! ### What every operation keeps -/

/-- The proxies keep their record and their sources, and the sources their initial values. -/
structure Stays (h h' : H P) : Prop where
  nsrc : h.nsrc ≤ h'.nsrc
  rx : h'.rx = h.rx
  inits : ∀ s, s < h.nsrc → M.initOf h'.inits s = M.initOf h.inits s
  prx : ∀ i r, prxAt h i = some r → ∃ r', prxAt h' i = some r' ∧ r'.version = r.version ∧ r'.isArray = r.isArray ∧
    ∀ k s, srcOf r.sources k = some s → srcOf r'.sources k = some s

theorem Stays.refl (h : H P) : Stays h h := ⟨Nat.le_refl _, rfl, fun _ _ => rfl, fun _ r hr => ⟨r, hr, rfl, rfl, fun _ _ h => h⟩⟩

theorem Stays.trans {h1 h2 h3 : H P} (a : Stays h1 h2) (b : Stays h2 h3) : Stays h1 h3 := by
  refine ⟨Nat.le_trans a.nsrc b.nsrc, b.rx.trans a.rx, fun s hs => (b.inits s (Nat.lt_of_lt_of_le hs a.nsrc)).trans (a.inits s hs),
    fun i r hr => ?_⟩
  obtain ⟨r2, c1, c2, c3, c4⟩ := a.prx i r hr
  obtain ⟨r3, d1, d2, d3, d4⟩ := b.prx i r2 c1
  exact ⟨r3, d1, d2.trans c2, d3.trans c3, fun k s h => d4 k s (c4 k s h)⟩

/-- Every end of the run keeps them. -/
def StaysAt {α : Type} (h : H P) (p : Prg (SV P) (Res P α)) : Prop := p.All (fun r => Stays h r.mem)

theorem initOf_append (l : List (Nat × SV P)) (n s : Nat) (v : SV P) (hn : n ≠ s) :
    M.initOf (l ++ [(n, v)]) s = M.initOf l s := by
  induction l with
  | nil => simp [M.initOf, hn]
  | cons a l ih => simp only [List.cons_append, M.initOf, ih]

theorem srcOf_append_some (l : List (PKey × Nat)) (k k' : PKey) (s s' : Nat) (hs : srcOf l k = some s) :
    srcOf (l ++ [(k', s')]) k = some s := by
  induction l with
  | nil => simp [srcOf] at hs
  | cons a l ih =>
    simp only [List.cons_append, srcOf] at hs ⊢
    split <;> simp_all

namespace StaysAt
variable {α β : Type}

theorem bind {m : M P α} {f : α → M P β} (hf : ∀ a, Ev StaysAt (f a)) (hm : Ev StaysAt m) : Ev StaysAt (M.bind m f) := by
  intro h
  unfold M.bind
  refine Prg.All.bind (fun r hr => ?_) _ (hm h)
  cases r with
  | ok a h' => exact Prg.All.imp (fun r a1 => Stays.trans hr a1) _ (hf a h')
  | err e h' => exact hr

theorem newSrc (v : SV P) (own : Bool) : Ev StaysAt (M.newSrc v own : M P Nat) := fun h =>
  ⟨Nat.le_succ _, rfl, fun s hs => initOf_append _ _ _ _ (Nat.ne_of_gt hs), fun _ r hr => ⟨r, hr, rfl, rfl, fun _ _ h => h⟩⟩

theorem addSource (i : Nat) (k : PKey) (s : Nat) : Ev StaysAt (addSource i k s : M P Unit) := by
  intro h
  unfold StateExt.addSource
  split
  · rename_i r hr
    refine ⟨Nat.le_refl _, rfl, fun _ _ => rfl, fun j r' hj => ?_⟩
    by_cases hji : j = i
    · subst hji
      rw [hr] at hj; cases hj
      exact ⟨_, lset_self h.prx j _ r hr, rfl, rfl, fun k s h => srcOf_append_some _ _ _ _ _ h⟩
    · exact ⟨r', by simp only [Res.mem, prxAt, lset_getElem?_ne _ _ _ _ hji]; exact hj, rfl, rfl, fun _ _ h => h⟩
  · exact .refl h

theorem createProp (i : Nat) (k : PKey) (v : SV P) : Ev StaysAt (createProp i k v : M P Nat) := by
  intro h
  unfold StateExt.createProp
  exact bind (m := M.newSrc v _) (f := fun s => M.bind (StateExt.addSource i k s) (fun _ => M.pure s))
    (fun s => bind (f := fun _ => M.pure s) (fun _ h => Stays.refl h) (addSource i k s)) (newSrc v _) h

theorem append {h : H P} (l : List (PR P)) {h' : H P} (hp : h'.prx = h.prx ++ l) (hn : h.nsrc ≤ h'.nsrc) (hr : h'.rx = h.rx)
    (hi : ∀ s, s < h.nsrc → M.initOf h'.inits s = M.initOf h.inits s) : Stays h h' :=
  ⟨hn, hr, hi, fun i r hr => ⟨r, by
    simp only [prxAt] at hr ⊢
    rw [hp, List.getElem?_append_left (lt_of_getElem?_some hr)]; exact hr, rfl, rfl, fun _ _ h => h⟩⟩

theorem mkProxyO (own : Bool) (t : XJ P) (arr : Bool) (h : H P) : StaysAt h (mkProxyO E own t arr h) := by
  cases arr with
  | false =>
    simp only [StaysAt, StateExt.mkProxyO, Pure.pure, Bind.bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All,
      Res.mem, Bool.false_eq_true, ↓reduceIte]
    exact append _ rfl (Nat.le_succ _) rfl (fun s hs => initOf_append _ _ _ _ (Nat.ne_of_gt hs))
  | true =>
    simp only [StaysAt, StateExt.mkProxyO, Pure.pure, Bind.bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All,
      Res.mem, ↓reduceIte]
    refine append _ rfl (Nat.le_succ_of_le (Nat.le_succ _)) rfl (fun s hs => ?_)
    exact (initOf_append _ _ _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hs))).trans (initOf_append _ _ _ _ (Nat.ne_of_gt hs))

theorem proxifyO (own : Bool) (v : XJ P) (h : H P) : StaysAt h (proxifyO E own v h) := by
  have hp : StaysAt h (M.pure v h : Prg (SV P) (Res P (XJ P))) := .refl h
  unfold StateExt.proxifyO
  split
  · exact hp
  · split
    · exact mkProxyO _ _ _ _
    · exact mkProxyO _ _ _ _
    · exact hp

end StaysAt

/-- The user functions keep the sources of the proxies. A hypothesis about the program. -/
structure EnvStays (E : Env P) : Prop where
  fns : ∀ f t args, Ev StaysAt (E.fns f t args)
  toPrim : ∀ v, Ev StaysAt (E.toPrim v)

theorem prm_stays (hE : EnvStays E) : Prm E StaysAt where
  pure := fun _ h => .refl h
  typeError := fun h => .refl h
  rangeError := fun h => .refl h
  bind := .bind
  getH := fun h => .refl h
  getS := fun s h => by unfold M.getS; split <;> exact fun _ => .refl h
  peekS := fun s h _ => .refl h
  setS := fun s v h _ => by dsimp only; split <;> exact .refl h
  setSrc := fun s v h _ => by dsimp only; split <;> exact .refl h
  createProp := .createProp
  check := fun s h => by unfold checkMutation; split <;> (try split) <;> (try split) <;> exact .refl h
  proxify := fun v h => .proxifyO _ _ _
  nested := fun born v h => .proxifyO _ _ _
  newVar := fun v h => .newSrc v _ h
  objSet := fun i k v h => by
    unfold objSet; split <;> exact ⟨Nat.le_refl _, rfl, fun _ _ => rfl, fun _ r hr => ⟨r, hr, rfl, rfl, fun _ _ h => h⟩⟩
  objDel := fun i k h => by
    unfold objDel; split <;> exact ⟨Nat.le_refl _, rfl, fun _ _ => rfl, fun _ r hr => ⟨r, hr, rfl, rfl, fun _ _ h => h⟩⟩
  fns := hE.fns
  toPrim := hE.toPrim

/-! ### A Set later in the operation -/

/-- A run that does not change a source leaves its value. -/
theorem changes_or_same (s : Nat) {α : Type} : ∀ (p : Prg (SV P) α) (σ : Nat → SV P),
    p.Changes eq s σ ∨ (p.exec eq σ).2.2 s = σ s
  | .ret _, _ => .inr rfl
  | .get t k, σ => changes_or_same s (k (σ t)) σ
  | .peek t k, σ => changes_or_same s (k (σ t)) σ
  | .set t v k, σ => by
    simp only [Prg.Changes, Prg.exec]
    by_cases hq : eq t v (σ t) = true
    · simp only [hq, ite_true]
      exact (changes_or_same s k σ).imp .inr id
    · by_cases ht : t = s
      · exact .inl (.inl ⟨ht, by simpa using hq⟩)
      · simp only [hq, Bool.false_eq_true, ite_false]
        refine (changes_or_same s k _).imp .inr (fun h => h.trans ?_)
        simp [fset, Ne.symm ht]

/-- The source `s` exists and its value differs from `w`, for [[Equals]] and as it is stored. -/
structure Old (eq : Nat → SV P → SV P → Bool) (s : Nat) (w : SV P) (h : H P) (σ : Nat → SV P) : Prop where
  lt : s < h.nsrc
  ne : eq s w (σ s) = false
  cur : M.resolve h s (σ s) ≠ w

theorem Old.stays {s : Nat} {w : SV P} {h h' : H P} {σ σ' : Nat → SV P} (ho : Old eq s w h σ) (hs : Stays h h') (hq : σ' s = σ s) :
    Old eq s w h' σ' := by
  refine ⟨Nat.lt_of_lt_of_le ho.lt hs.nsrc, by rw [hq]; exact ho.ne, ?_⟩
  have := ho.cur
  rw [hq]
  cases hx : σ s with
  | unset => rw [hx] at this; simpa only [M.resolve, hs.inits s ho.lt] using this
  | _ => rw [hx] at this; simpa only [M.resolve] using this

theorem Old.of {s : Nat} (hEq : ∀ v w, eq s v w = svEq E.O v w) {w : SV P} (hw : svEq E.O w w = true) {h : H P} {σ : Nat → SV P}
    (hs : s < h.nsrc) (hne : svEq E.O w (Pkg04State05.cur h σ s) = false) : Old eq s w h σ := by
  refine ⟨hs, ?_, fun he => ?_⟩
  · rw [hEq]
    cases hx : σ s with
    | unset => exact svEq_unset E.O _
    | _ => simpa [Pkg04State05.cur, M.resolve, hx] using hne
  · unfold Pkg04State05.cur at hne
    rw [he, hw] at hne; cases hne

/-- The run completes. -/
def Done {α : Type} (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (p : Prg (SV P) (Res P α)) : Prop := ∃ a h', (p.exec eq σ).1 = .ok a h'

theorem Done.split {α β : Type} {m : M P α} {f : α → M P β} {h : H P} {σ : Nat → SV P} (hd : Done eq σ (M.bind m f h)) :
    ∃ a h1 A σ1, (m h).exec eq σ = (.ok a h1, A, σ1) ∧ Done eq σ1 (f a h1) := by
  obtain ⟨b, h', hd⟩ := hd
  cases hm : (m h).exec eq σ with
  | mk r p =>
    obtain ⟨A, σ1⟩ := p
    cases r with
    | ok a h1 => exact ⟨a, h1, A, σ1, rfl, b, h', by rw [bind_ok hm] at hd; exact hd⟩
    | err x h1 => rw [bind_err (x := x) (h1 := h1) (by rw [hm])] at hd; cases hd

/-- If the rest of an operation changes `s` whenever its value is still the old one, the operation changes `s`. -/
theorem Old.bind {α β : Type} {m : M P α} {f : α → M P β} {s : Nat} {w : SV P} {h : H P} {σ : Nat → SV P} (ho : Old eq s w h σ)
    (hm : Ev StaysAt m) (hd : Done eq σ (M.bind m f h))
    (hf : ∀ a h1 A σ1, (m h).exec eq σ = (.ok a h1, A, σ1) → Stays h h1 → Old eq s w h1 σ1 → Done eq σ1 (f a h1) →
      (f a h1).Changes eq s σ1) : (M.bind m f h).Changes eq s σ := by
  obtain ⟨a, h1, A, σ1, e1, e2⟩ := hd.split
  have hs := Prg.All.exec eq σ _ (hm h)
  rw [e1] at hs
  rcases changes_or_same (eq := eq) s (m h) σ with hc | hc
  · exact (mono_changes (eq := eq) s).bindFirst hc
  · rw [e1] at hc
    exact (mono_changes (eq := eq) s).bindAfter e1 (hf a h1 A σ1 e1 hs (ho.stays hs hc) e2)

theorem Old.setS {s : Nat} {w : SV P} {h : H P} {σ : Nat → SV P} (ho : Old eq s w h σ) : (M.setS s w h).Changes eq s σ := by
  have : ¬ (σ s = .unset ∧ M.resolve h s (σ s) = w) := fun hh => ho.cur hh.2
  simp only [M.setS, Prg.Changes, ho.lt, this, not_false_eq_true, and_self, ite_true]
  exact .inl ⟨trivial, ho.ne⟩

/-! ### The changes -/

/-- `delete o.k` sets the source of the property (step 4 of sec-stateproxydelete). -/
theorem delVal_changes {h : H P} {σ : Nat → SV P} {ov : XJ P} {i : Nat} (hp : proxyOf E ov = some i) {r : PR P} (hr : prxAt h i = some r)
    {k : PKey} {s : Nat} (hk : srcOf r.sources k = some s) (hw : MayWrite r.version h) (ho : Old eq s .missing h σ) :
    (delVal E ov k h).Changes eq s σ := by
  have hw : checkMutation r.version h = .ret (.ok () h) := hw
  simp only [delVal, hp, pdelete, hr, hk]
  refine (mono_changes (eq := eq) s).bindAfter (A := []) (h1 := h) (σ1 := σ) (a := ()) (by rw [hw]; rfl) ?_
  exact (mono_changes (eq := eq) s).bindFirst ho.setS

/-- The removal of the indices of a list sets the source of each of them (step 5.g of sec-stateproxyset). -/
theorem truncate_changes (hE : EnvStays E) {i n s : Nat} : ∀ (ns : List Nat) {h : H P} {r : PR P}, prxAt h i = some r →
    srcOf r.sources (.idx n) = some s → n ∈ ns → ∀ {σ : Nat → SV P}, Old eq s .missing h σ → Done eq σ (truncate E i ns h) →
    (truncate E i ns h).Changes eq s σ
  | [], _, _, _, _, hn, _, _, _ => absurd hn List.not_mem_nil
  | m :: ns, h, r, hr, hk, hn, σ, ho, hd => by
    by_cases hm : m = n
    · subst hm
      refine (mono_changes (eq := eq) s).bindFirst (?_ : (truncOne E i m h).Changes eq s σ)
      simp only [truncOne, hr, hk]
      exact (mono_changes (eq := eq) s).bindAfter (A := [.peek s]) (h1 := h) (σ1 := σ) (a := Pkg04State05.cur h σ s) rfl
        ((mono_changes (eq := eq) s).bindFirst ho.setS)
    · have hn : n ∈ ns := by simpa [Ne.symm hm] using hn
      have L := prm_stays hE
      have ht : Ev StaysAt (truncOne E i m) := L.truncOne i m
      refine ho.bind (m := truncOne E i m) (f := fun a => truncate E i ns >>= fun b => Pure.pure (a || b)) ht hd (fun a h1 A σ1 _ hs ho1 hd1 => ?_)
      obtain ⟨r1, c1, _, _, c4⟩ := hs.prx i r hr
      obtain ⟨b, h2, B, σ2, d1, _⟩ := Done.split (m := truncate E i ns) (f := fun b => M.pure (a || b)) hd1
      exact (mono_changes (eq := eq) s).bindFirst (m := truncate E i ns) (f := fun b => M.pure (a || b))
        (truncate_changes hE ns c1 (c4 _ _ hk) hn ho1 ⟨b, h2, by rw [d1]⟩)

/-- The steps of StateProxySet for the `length` of an array, before step 6. -/
def lenSteps (E : Env P) (i : Nat) (r : PR P) (ls : Nat) (has0 : Bool) (n : Nat) : M P Unit :=
  M.bind (M.peekS ls) (fun l => M.bind (truncate E i (List.range' n (lenOfSV E l - n))) (fun removed =>
    if removed then M.bind (bumpVersion r) (fun _ => psetTail E i r PKey.length (.prim (E.O.ofNat n)) has0)
    else psetTail E i r PKey.length (.prim (E.O.ofNat n)) has0))

theorem pset_length {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) (ha : r.isArray = true) {ls : Nat}
    (hl : srcOf r.sources PKey.length = some ls) (hw : MayWrite r.version h) (v : XJ P) :
    psetX E i PKey.length v h = M.bind (toLen E v) (lenSteps E i r ls
      ((tGop E h.objs r.target PKey.length).isSome || inhIgnored E h.objs r.target PKey.length)) h := by
  have hw : checkMutation r.version h = .ret (.ok () h) := hw
  simp only [psetX, pset, hr, hl, ha, and_self, ite_true, Bind.bind, M.bind, hw, Prg.bind, M.getH, lenSteps]

/-- `o.length = v` of an array sets the source of `length` to the new length (steps 5, 6.b and 7 of sec-stateproxyset). -/
theorem length_changes (hE : EnvStays E) {h h1 : H P} {σ σ1 : Nat → SV P} {ov : XJ P} {i : Nat} (hp : proxyOf E ov = some i) {r : PR P}
    (hr : prxAt h i = some r) (ha : r.isArray = true) {s : Nat} (hl : srcOf r.sources PKey.length = some s) (hw : MayWrite r.version h)
    {v : XJ P} {n : Nat} {A : List (Prg.Act (SV P))} (hn : (toLen E v h).exec eq σ = (.ok n h1, A, σ1))
    (ho : Old eq s (.js (.prim (E.O.ofNat n))) h σ) (hd : Done eq σ (setVal E ov PKey.length v h)) :
    (setVal E ov PKey.length v h).Changes eq s σ := by
  have L := prm_stays hE
  simp only [setVal, hp, proxySetX] at hd ⊢
  obtain ⟨a, h2, B, σ2, d1, _⟩ := hd.split
  refine (mono_changes (eq := eq) s).bindFirst ?_
  have hd : Done eq σ (psetX E i PKey.length v h) := ⟨a, h2, by rw [d1]⟩
  rw [pset_length hr ha hl hw] at hd ⊢
  refine ho.bind (L.toLen v) hd (fun n' h1' A' σ1' e1 _ ho hd => ?_)
  rw [hn] at e1; cases e1
  refine ho.bind (L.peekS s) hd (fun l h3 _ σ3 _ _ ho hd => ?_)
  refine ho.bind (L.truncate i _) hd (fun b h4 _ σ4 _ _ ho hd => ?_)
  have key : ∀ (h : H P) (σ : Nat → SV P) has0, Old eq s (.js (.prim (E.O.ofNat n))) h σ →
      (psetTail E i r PKey.length (.prim (E.O.ofNat n)) has0 h).Changes eq s σ := fun h5 σ5 has0 ho => by
    unfold psetTail
    rw [hl]
    refine (mono_changes (eq := eq) s).bindAfter (A := [.peek s]) (h1 := h5) (σ1 := σ5) (a := Pkg04State05.cur h5 σ5 s) rfl ?_
    exact (mono_changes (eq := eq) s).bindAfter (A := []) (h1 := h5) (σ1 := σ5) (a := .prim (E.O.ofNat n)) rfl
      ((mono_changes (eq := eq) s).bindFirst ho.setS)
  cases b with
  | true => exact Old.bind (m := bumpVersion r) ho (L.bumpVersion r) hd (fun _ h5 _ σ5 _ _ ho _ => key h5 σ5 _ ho)
  | false => exact key h4 σ4 _ ho

/-- `o.length = v` of an array sets the source of each index that it removes to `~missing~` (step 5.g of sec-stateproxyset). -/
theorem length_removes (hE : EnvStays E) {h h1 : H P} {σ σ1 : Nat → SV P} {ov : XJ P} {i : Nat} (hp : proxyOf E ov = some i) {r : PR P}
    (hr : prxAt h i = some r) (ha : r.isArray = true) {ls s m : Nat} (hl : srcOf r.sources PKey.length = some ls)
    (hs : srcOf r.sources (.idx m) = some s) (hw : MayWrite r.version h)
    {v : XJ P} {n : Nat} {A : List (Prg.Act (SV P))} (hn : (toLen E v h).exec eq σ = (.ok n h1, A, σ1)) (hm : n ≤ m)
    (hm' : m < lenOfSV E (Pkg04State05.cur h1 σ1 ls)) (ho : Old eq s .missing h σ) (hd : Done eq σ (setVal E ov PKey.length v h)) :
    (setVal E ov PKey.length v h).Changes eq s σ := by
  have L := prm_stays hE
  simp only [setVal, hp, proxySetX] at hd ⊢
  obtain ⟨a, h2, B, σ2, d1, _⟩ := hd.split
  refine (mono_changes (eq := eq) s).bindFirst ?_
  have hd : Done eq σ (psetX E i PKey.length v h) := ⟨a, h2, by rw [d1]⟩
  rw [pset_length hr ha hl hw] at hd ⊢
  refine ho.bind (L.toLen v) hd (fun n' h1' A' σ1' e1 st ho hd => ?_)
  rw [hn] at e1; cases e1
  refine ho.bind (L.peekS ls) hd (fun l h3 _ σ3 e _ ho hd => ?_)
  have e : ((Res.ok (Pkg04State05.cur h1 σ1 ls) h1 : Res P (SV P)), [Prg.Act.peek ls], σ1) = (Res.ok l h3, _, σ3) := e
  cases e
  obtain ⟨r1, c1, _, _, c4⟩ := st.prx i r hr
  obtain ⟨b, h4, _, _, d2, _⟩ := hd.split
  refine (mono_changes (eq := eq) s).bindFirst (truncate_changes hE _ c1 (c4 _ _ hs) ?_ ho ⟨b, h4, by rw [d2]⟩)
  simp only [List.mem_range'_1]
  omega

/-- A read of `length` with a source gives its value. -/
theorem vGet_source {h : H P} (σ : Nat → SV P) {ov : XJ P} {i : Nat} (hp : proxyOf E ov = some i) {r : PR P} (hr : prxAt h i = some r) {k : PKey}
    {s : Nat} (hk : srcOf r.sources k = some s) : ∃ A, (vGet E ov k h).exec eq σ = (.ok (val h σ s) h, A, σ) := by
  obtain ⟨h1, h2, _⟩ := getVar_run (eq := eq) h σ s
  refine ⟨((getVar s h).exec eq σ).2.1, ?_⟩
  have : vGet E ov k h = getVar s h := by
    unfold vGet; rw [hp]; simp only [pget, hr, hk]; rfl
  rw [this]
  exact Prod.ext h1 (Prod.ext rfl h2)

/-- What the lengths of the oracle of primitives satisfy: StrictEquals tells apart the numbers of different lengths, and
  ToUint32 and ToNumber give back a length below 2^32. -/
structure Lengths (O : POracle P) : Prop where
  eq : ∀ a b, O.strictEq (O.ofNat a) (O.ofNat b) = decide (a = b)
  toU32 : ∀ n, n < 2 ^ 32 → O.toU32 (O.ofNat n) = n
  numIs : ∀ n, n < 2 ^ 32 → O.numIs (O.ofNat n) n = true

theorem Lengths.old {O : POracle P} (hO : Lengths O) (n : Nat) : svEq O (.js (.prim (O.ofNat n))) (.js (.prim (O.ofNat n))) = true := by
  show O.strictEq _ _ = true
  rw [hO.eq]; simp

/-- `o.push(v)` sets the source of `length` (ECMA-262 23.1.3.23 on a state proxy). `m` is the length of the array. -/
theorem push_changes (hE : EnvStays E) (hO : Lengths E.O) (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} {ov : XJ P}
    {i : Nat} (hp : proxyOf E ov = some i) {r : PR P} (hr : prxAt h i = some r) (ha : r.isArray = true) {s : Nat}
    (hl : srcOf r.sources PKey.length = some s) (hrx : h.rx = none ∨ h.rx = some .effect) (hs : s < h.nsrc) {m : Nat} (hm : m + 1 < 2 ^ 32)
    (hv : Pkg04State05.cur h σ s = .js (.prim (E.O.ofNat m))) {v : XJ P} (hd : Done eq σ (pushVal E ov v h)) :
    (pushVal E ov v h).Changes eq s σ := by
  have L := prm_stays hE
  have ho : Old eq s (.js (.prim (E.O.ofNat (m + 1)))) h σ :=
    .of (hEq s) (hO.old _) hs (by rw [hv]; show E.O.strictEq _ _ = false; rw [hO.eq]; simp)
  obtain ⟨A, hg⟩ := vGet_source (eq := eq) σ hp hr hl
  have hval : val h σ s = .prim (E.O.ofNat m) := by unfold val; rw [hv]; rfl
  unfold pushVal at hd ⊢
  refine ho.bind (L.vGet ov _) hd (fun l h1 _ σ1 e st ho hd => ?_)
  rw [hg] at e; cases e
  simp only [hval, hO.toU32 m (by omega)] at hd ⊢
  refine ho.bind (L.setVal ov _ v) hd (fun _ h2 _ σ2 _ st ho hd => ?_)
  obtain ⟨r2, c1, c2, c3, c4⟩ := st.prx i r hr
  obtain ⟨_, h3, _, _, d1, _⟩ := hd.split
  refine (mono_changes (eq := eq) s).bindFirst (length_changes hE hp c1 (c3.trans ha) (c4 _ _ hl) (mayWrite_of _ _ (hrx.imp st.rx.trans st.rx.trans))
    (n := m + 1) (h1 := h2) (σ1 := σ2) (A := []) ?_ ho ⟨_, h3, by rw [d1]⟩)
  simp only [toLen, hO.toU32 _ hm, hO.numIs _ hm, ite_true]
  rfl

/-- `o.push(v)` sets the source of the index that it writes, when a reaction has read that index before. -/
theorem push_index_changes (hO : Lengths E.O) {h h1 : H P} {σ : Nat → SV P} {ov : XJ P}
    {i : Nat} (hp : proxyOf E ov = some i) {r : PR P} (hr : prxAt h i = some r) {ls s : Nat} (hl : srcOf r.sources PKey.length = some ls)
    (hrx : h.rx = none ∨ h.rx = some .effect) (hs : s < h.nsrc) {m : Nat} (hm : m < 2 ^ 32) (hv : Pkg04State05.cur h σ ls = .js (.prim (E.O.ofNat m)))
    (hk : srcOf r.sources (.idx m) = some s) (hEq : ∀ v w, eq s v w = svEq E.O v w) {v pv : XJ P}
    (hc : proxify E v h = .ret (.ok pv h1)) (hne : svEq E.O (.js pv) (Pkg04State05.cur h σ s) = false) :
    (pushVal E ov v h).Changes eq s σ := by
  obtain ⟨A, hg⟩ := vGet_source (eq := eq) σ hp hr hl
  have hval : val h σ ls = .prim (E.O.ofNat m) := by unfold val; rw [hv]; rfl
  unfold pushVal
  refine (mono_changes (eq := eq) s).bindAfter hg ?_
  simp only [hval, hO.toU32 m hm]
  exact (mono_changes (eq := eq) s).bindFirst
    (setVal_changes hp hr hk (by rintro ⟨_, h⟩; cases h) v hs (mayWrite_of _ _ hrx) hEq hc hne)

/-! ### The changes re-run the readers -/

section machine
variable {g : Graph (SV P)} {st : St (SV P)} {h : H P} {n n' s i e : Nat} {t o a : Tm P} {ρ ρ' : Rho P} {h' h1 h2 : H P} {σ' σ1 σ2 : Nat → SV P}
  {ov v : XJ P} {r : PR P}

/-- **Deleting a property re-runs the reactions that depend on it** (req state.module.import-reactive, req
  state.passing.proxy), from whichever module it is deleted: `property_reruns` for `delete o.key`, when the property
  is present. -/
theorem delete_reruns (hO : EnvOwn E) (hgr : g.Acyclic) (hrm : g.Std) (hx : SReach g st) (hm : st.src.val cell = .mem h) (hver : Versions h)
    {key : PKey} (hr : Reaches E J loaded g.srcEquals (n' + 1) (.del o key) ρ' h' σ' n t ρ (endRun h) st.src.val)
    (ho : Runs E J loaded g.srcEquals n' o ρ' h' σ' (.js ov) h1 σ1) (hp : proxyOf E ov = some i) (hpr : prxAt h1 i = some r)
    (hk : srcOf r.sources key = some s) (hlt : s < h1.nsrc) (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w)
    (hne : Pkg04State05.cur h1 σ1 s ≠ .missing) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : ∃ d ∈ st.effDeps e, d.sig = .src s) : e ∈ (topRun g (top (handler E J loaded n t ρ)) st).sched := by
  have hi : OwnInv (endRun h) := ⟨fun _ hs => absurd hs List.not_mem_nil, hver, fun hrx => by cases hrx⟩
  obtain ⟨i1, _, s1⟩ := reaches_own hO hr hi
  obtain ⟨_, _, s2⟩ := runs_own hO i1 ho
  obtain ⟨A, ho⟩ := ho
  refine handler_reruns hgr hrm hx hm hr ?_ he hl hh hd
  refine (mono_changes (eq := g.srcEquals) s).bindAfter ho ((mono_changes (eq := g.srcEquals) s).bindFirst ?_)
  refine delVal_changes hp hpr hk (handler_may (s1.trans s2) _) (.of hEq rfl hlt ?_)
  cases hc : Pkg04State05.cur h1 σ1 s with
  | missing => exact absurd hc hne
  | _ => rfl

/-- **Assigning the `length` of an array re-runs the reactions that depend on it, and those that depend on an index that the
  assignment removes** (req state.module.import-reactive, req state.passing.proxy). `m` is the new length, and `w` the
  value that the assignment gives to the source: the new length, or `~missing~` for a removed index. The hypothesis
  `hdone` is that the assignment completes. -/
theorem length_reruns (hE : EnvStays E) (hO : EnvOwn E) (hL : Lengths E.O) (hgr : g.Acyclic) (hrm : g.Std) (hx : SReach g st) (hm : st.src.val cell = .mem h)
    (hver : Versions h) (hr : Reaches E J loaded g.srcEquals (n' + 1) (.set o PKey.length a) ρ' h' σ' n t ρ (endRun h) st.src.val)
    (ho : Runs E J loaded g.srcEquals n' o ρ' h' σ' (.js ov) h1 σ1) (hp : proxyOf E ov = some i)
    (ha : Runs E J loaded g.srcEquals n' a ρ' h1 σ1 (.js v) h2 σ2) (hpr : prxAt h2 i = some r) (har : r.isArray = true)
    {ls m : Nat} (hls : srcOf r.sources PKey.length = some ls) {h3 : H P} {σ3 : Nat → SV P} {A : List (Prg.Act (SV P))}
    (hv : (toLen E v h2).exec g.srcEquals σ2 = (.ok m h3, A, σ3)) {w : SV P}
    (hs : (s = ls ∧ w = .js (.prim (E.O.ofNat m))) ∨
      (∃ k, m ≤ k ∧ k < lenOfSV E (Pkg04State05.cur h3 σ3 ls) ∧ srcOf r.sources (.idx k) = some s ∧ w = .missing))
    (hlt : s < h2.nsrc) (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) (hne : svEq E.O w (Pkg04State05.cur h2 σ2 s) = false)
    (hdone : Done g.srcEquals σ2 (setVal E ov PKey.length v h2)) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : ∃ d ∈ st.effDeps e, d.sig = .src s) : e ∈ (topRun g (top (handler E J loaded n t ρ)) st).sched := by
  have hi : OwnInv (endRun h) := ⟨fun _ hs => absurd hs List.not_mem_nil, hver, fun hrx => by cases hrx⟩
  obtain ⟨i1, _, s1⟩ := reaches_own hO hr hi
  obtain ⟨i2, _, s2⟩ := runs_own hO i1 ho
  obtain ⟨_, _, s3⟩ := runs_own hO i2 ha
  have hw := handler_may ((s1.trans s2).trans s3) r.version
  obtain ⟨A, ho⟩ := ho; obtain ⟨B, ha⟩ := ha
  refine handler_reruns hgr hrm hx hm hr ?_ he hl hh hd
  refine (mono_changes (eq := g.srcEquals) s).bindAfter ho ((mono_changes (eq := g.srcEquals) s).bindAfter ha
    ((mono_changes (eq := g.srcEquals) s).bindAfter (A := []) (h1 := h2) (σ1 := σ2) (a := v) rfl
      ((mono_changes (eq := g.srcEquals) s).bindFirst ?_)))
  rcases hs with ⟨rfl, rfl⟩ | ⟨k, h4, h5, h6, rfl⟩
  · exact length_changes hE hp hpr har hls hw hv (.of hEq (hL.old m) hlt hne) hdone
  · exact length_removes hE hp hpr har hls h6 hw hv h4 h5 (.of hEq rfl hlt hne) hdone

/-- **`push` re-runs the reactions that depend on `length`, and those that depend on the index that it writes** (req
  state.module.import-reactive, req state.passing.proxy). `m` is the length of the array; for the index, the new
  value differs from the current one, which is `undefined` for an index beyond the length. The hypothesis `hdone` is
  that `push` completes. -/
theorem push_reruns (hE : EnvStays E) (hO : EnvOwn E) (hL : Lengths E.O) (hgr : g.Acyclic) (hrm : g.Std) (hx : SReach g st) (hm : st.src.val cell = .mem h)
    (hver : Versions h) (hr : Reaches E J loaded g.srcEquals (n' + 1) (.push o a) ρ' h' σ' n t ρ (endRun h) st.src.val)
    (ho : Runs E J loaded g.srcEquals n' o ρ' h' σ' (.js ov) h1 σ1) (hp : proxyOf E ov = some i)
    (ha : Runs E J loaded g.srcEquals n' a ρ' h1 σ1 (.js v) h2 σ2) (hpr : prxAt h2 i = some r) (har : r.isArray = true)
    {ls m : Nat} (hls : srcOf r.sources PKey.length = some ls) (hv : Pkg04State05.cur h2 σ2 ls = .js (.prim (E.O.ofNat m))) (hm' : m + 1 < 2 ^ 32)
    (hs : s = ls ∨ (srcOf r.sources (.idx m) = some s ∧ ∃ pv h3, proxify E v h2 = .ret (.ok pv h3) ∧
      svEq E.O (.js pv) (Pkg04State05.cur h2 σ2 s) = false))
    (hlt : s < h2.nsrc) (hEq : ∀ s v w, g.srcEquals s v w = svEq E.O v w)
    (hdone : Done g.srcEquals σ2 (pushVal E ov v h2)) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : ∃ d ∈ st.effDeps e, d.sig = .src s) : e ∈ (topRun g (top (handler E J loaded n t ρ)) st).sched := by
  have hi : OwnInv (endRun h) := ⟨fun _ hs => absurd hs List.not_mem_nil, hver, fun hrx => by cases hrx⟩
  obtain ⟨i1, _, s1⟩ := reaches_own hO hr hi
  obtain ⟨i2, _, s2⟩ := runs_own hO i1 ho
  obtain ⟨_, _, s3⟩ := runs_own hO i2 ha
  have hrx : h2.rx = none := ((s1.trans s2).trans s3).rx
  obtain ⟨A, ho⟩ := ho; obtain ⟨B, ha⟩ := ha
  refine handler_reruns hgr hrm hx hm hr ?_ he hl hh hd
  refine (mono_changes (eq := g.srcEquals) s).bindAfter ho ((mono_changes (eq := g.srcEquals) s).bindAfter ha
    ((mono_changes (eq := g.srcEquals) s).bindAfter (A := []) (h1 := h2) (σ1 := σ2) (a := ov) rfl
      ((mono_changes (eq := g.srcEquals) s).bindAfter (A := []) (h1 := h2) (σ1 := σ2) (a := v) rfl
        ((mono_changes (eq := g.srcEquals) s).bindFirst ?_))))
  rcases hs with rfl | ⟨h4, pv, h3, h5, h6⟩
  · exact push_changes hE hL hEq hp hpr har hls (.inl hrx) hlt hm' hv hdone
  · exact push_index_changes hL hp hpr hls (.inl hrx) hlt (Nat.lt_of_succ_lt hm') hv h4 (hEq s) h5 h6

end machine

end SvelteReactivity.Pkg04State06
