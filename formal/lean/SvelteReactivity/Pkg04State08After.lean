/-
  Annex D.1, package 04-state-08: what a program sees of a state proxy after a write.

  * `set_run`, `define_run`, `delete_run`: the runs of `o[k] = v`, `Object.defineProperty(o, k, d)` and `delete o[k]`, with the
    invariant that the Proxy object checks.
  * `Wrote.get`, `Wrote.has`, `Wrote.desc`, `Wrote.keys`, `Gone.get`, `Gone.has`, `Gone.keys`: the reads after them.
  * `keysNow`: how each write changes the list of keys, and that [[Version]] changes with it.
  * `Uniq`: [[Sources]] has each key once; it holds of a new proxy and is kept.

  Clause references: sec-stateproxyset, sec-stateproxydefineownproperty, sec-stateproxydelete, sec-stateproxyget,
  sec-stateproxyhas, sec-stateproxygetownproperty, sec-stateproxyownkeys.
-/
import SvelteReactivity.Pkg04State08Ops

namespace SvelteReactivity.Pkg04State08

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.StateExt.Rows46Gap (srcOf_mem srcOf_lt)
open SvelteReactivity.Pkg04State06 (bind_ok bind_err Mono mono_changes changes_or_same srcOf_append srcOf_append_some addSrc_at)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {eq : Nat → SV P → SV P → Bool}

/-! ### The operations of a program -/

/-- The run of an operation ends with the memory `h'` and the values `σ'`, normally or, when `b` is false, with a `TypeError`, and
  performs Set only on the sources `W`. -/
def Ends (eq : Nat → SV P → SV P → Bool) (m : M P Unit) (h : H P) (σ : Nat → SV P) (b : Bool) (h' : H P) (σ' : Nat → SV P) (W : Nat → Prop) : Prop :=
  ∃ A, (m h).exec eq σ = (if b = true then .ok () h' else .err .typeError h', A, σ') ∧ ∀ x ∈ Prg.Act.written A, W x

namespace Ends
variable {m : M P Unit} {h h' : H P} {σ σ' : Nat → SV P} {b : Bool} {W : Nat → Prop}

theorem mem (he : Ends eq m h σ b h' σ' W) : ((m h).exec eq σ).1.mem = h' := by obtain ⟨A, e, _⟩ := he; rw [e]; split <;> rfl
theorem vals (he : Ends eq m h σ b h' σ' W) : ((m h).exec eq σ).2.2 = σ' := by obtain ⟨A, e, _⟩ := he; rw [e]
theorem ok (he : Ends eq m h σ true h' σ' W) : ((m h).exec eq σ).1 = .ok () h' := by obtain ⟨A, e, _⟩ := he; rw [e]; rfl

theorem quiet (he : Ends eq m h σ b h' σ' W) {x : Nat} (hx : ¬ W x) : ¬ (m h).Changes eq x σ := by
  obtain ⟨A, e, w⟩ := he
  intro hc
  have := Rows46Fin.changes_written eq x σ _ hc
  rw [e] at this
  exact hx (w x this)

theorem changes (he : Ends eq m h σ b h' σ' W) {x : Nat} (hx : σ' x ≠ σ x) : (m h).Changes eq x σ := by
  obtain ⟨A, e, w⟩ := he
  refine (changes_or_same (eq := eq) x (m h) σ).resolve_right (fun h3 => hx ?_)
  rw [e] at h3; exact h3

end Ends

/-- `o[k] = v` for a state proxy `o` (sec-stateproxyset) and a property that is stored. -/
theorem set_run (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i)
    {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) {k : PKey} (hl : ¬ (r.isArray = true ∧ k = .length)) (hs : Settable E h r k)
    (hn : NoSetter E h r k) (v : XJ P) :
    ∃ s pv h' σ', Ends eq (setValY E o k v) h σ (E.inv.set (tGop E h.objs r.target k) v) h' σ' (Touch E h σ r k) ∧ Wrote E h σ i r k v s pv h' σ' := by
  obtain ⟨s, pv, h', σ', d, w⟩ := set_does (eq := eq) hEq hk hr hw hl hs hn v
  refine ⟨s, pv, h', σ', ?_, w⟩
  have hb := d.verified (fun h1 => match prxAt h1 i with | some r => E.inv.set (tGop E h1.objs r.target k) v | none => true)
  simp only [w.slot.rec_, w.slot.objs] at hb
  have e : setValY E o k v = M.bind (setY E i k v) (fun _ => M.bind M.getH (fun h1 => verify (match prxAt h1 i with | some r => E.inv.set (tGop E h1.objs r.target k) v | none => true))) := by
    unfold setValY proxySetY
    simp only [ho]
    congr 1
    funext _
    congr 1
    funext h1
    cases prxAt h1 i <;> rfl
  rw [e]; exact hb

/-- `Object.defineProperty(o, k, d)` for a descriptor that step 1 of sec-stateproxydefineownproperty accepts, and every property but the `length` of
  an array. -/
theorem define_run (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat}
    {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) {k : PKey} (hl : ¬ (r.isArray = true ∧ k = .length)) {d : DIn P} (hd : fixed d = false)
    {v : XJ P} (hv : d.value = some v) :
    ∃ s pv h' σ', Ends eq (defineY E i k d) h σ (defineOk E.O (tExt E r.target) d v (tGop E h.objs r.target k)) h' σ' (Touch E h σ r k) ∧ Wrote E h σ i r k v s pv h' σ' := by
  obtain ⟨s, pv, h', σ', dd, w⟩ := defineTail_does (eq := eq) hEq hk hr hw k v
  refine ⟨s, pv, h', σ', ?_, w⟩
  have hb := dd.verified (fun h1 => defineOk E.O (tExt E r.target) d v (tGop E h1.objs r.target k))
  simp only [w.slot.objs] at hb
  obtain ⟨A, e, c⟩ := hb
  refine ⟨A, ?_, c⟩
  rw [← e]
  simp only [defineY, hr, hd, hv, hl, Bool.false_eq_true, ite_false, Option.getD_some]

/-- `delete o[k]` for a state proxy `o` and a property that has a source or that the target has, also by inheritance (sec-stateproxydelete). -/
theorem delete_run (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i)
    {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) {k : PKey} (hs : (srcOf r.sources k).isSome = true ∨ tHas E h.objs r.target k = true) :
    ∃ s h' σ', Ends eq (delVal E o k) h σ (E.inv.del (tExt E r.target) (tGop E h.objs r.target k)) h' σ' (fun x => x = (srcOf r.sources k).getD h.nsrc ∨ x = r.version) ∧
      Gone E h σ i r k s h' σ' := by
  obtain ⟨s, h', σ', d, g⟩ := delete_does (eq := eq) hEq hk hr hs
  refine ⟨s, h', σ', ?_, g⟩
  have hb := d.verified (fun h1 => E.inv.del (tExt E r.target) (tGop E h1.objs r.target k))
  simp only [g.slot.objs] at hb
  obtain ⟨A, e, c⟩ := hb
  refine ⟨A, ?_, c⟩
  rw [← e]
  simp only [delVal, ho, pdelete_eq hr]
  exact (bind_ok (show (checkMutation r.version h).exec eq σ = (.ok () h, [], σ) by rw [show checkMutation r.version h = _ from hw]; rfl)).trans (by simp)

/-! ### The reads after a write -/

theorem vGet_eq {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) (k : PKey) : vGet E o k = pget E i k := by unfold vGet; simp only [ho]
theorem vHas_eq {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) (k : PKey) : vHas E o k = phas E i k := by funext h; unfold vHas; simp only [ho]
theorem vGop_eq {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) (k : PKey) : vGop E o k = pgop E i k := by funext h; unfold vGop; simp only [ho]
theorem vOwnKeys_eq {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) : vOwnKeys E o = pownKeys E i := by funext h; unfold vOwnKeys; simp only [ho]

/-- A property that has a source, read in any run: its value. -/
theorem get_source {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} {s : Nat} (hs : srcOf r.sources k = some s)
    {o : XJ P} (ho : proxyOf E o = some i) (σ : Nat → SV P) : ∃ l, Reads eq (vGet E o k) h σ (decode (cur h σ s)) h l := by
  rw [vGet_eq ho]
  obtain ⟨l, hl⟩ := Reads.getAny (eq := eq) s h σ
  obtain ⟨A, e, c⟩ := hl.bind (f := fun v => M.pure (decode v)) (.ret rfl σ)
  exact ⟨_, A, by simp only [pget, hr, hs]; exact e, c⟩

/-- `k in o` for a property that has a source, in any run. -/
theorem has_source {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} {s : Nat} (hs : srcOf r.sources k = some s)
    {o : XJ P} (ho : proxyOf E o = some i) (σ : Nat → SV P) : ∃ l, Reads eq (vHas E o k) h σ (decide (cur h σ s ≠ .missing)) h l := by
  rw [vHas_eq ho]
  obtain ⟨l, hl⟩ := Reads.getAny (eq := eq) s h σ
  have := Reads.bind (.bind (f := fun v => M.pure (decide (v ≠ .missing) || tHas E h.objs r.target k)) (.peek s h σ) (.ret rfl σ))
    (f := fun has => M.bind (M.pure s) (fun s => M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else has)))) (.bind (.ret rfl σ) (.bind hl (.ret rfl σ)))
  obtain ⟨A, e, c⟩ := this
  refine ⟨_, A, ?_, c⟩
  have e1 : (if cur h σ s = .missing then false else (decide (cur h σ s ≠ .missing) || tHas E h.objs r.target k)) = decide (cur h σ s ≠ .missing) := by
    by_cases hm : cur h σ s = .missing <;> simp [hm]
  rw [← e1, ← e]
  simp only [phas, hr, hs, Option.isSome_some, Bool.true_or, ite_true]

/-- The keys of a list of properties that is split by a test, with other keys between the two parts. -/
theorem mem_parts {α : Type} (l : List (PKey × α)) (m : List PKey) (q q' : PKey × α → Bool) (hq : ∀ p, q p = true ∨ q' p = true) {k : PKey} :
    k ∈ (l.filter q).map (·.1) ++ m ++ (l.filter q').map (·.1) ↔ (∃ v, (k, v) ∈ l) ∨ k ∈ m := by
  simp only [List.mem_append, List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ((⟨a, v, ⟨h, _⟩, rfl⟩ | h) | ⟨a, v, ⟨h, _⟩, rfl⟩)
    · exact .inl ⟨v, h⟩
    · exact .inr h
    · exact .inl ⟨v, h⟩
  · rintro (⟨v, h⟩ | h)
    · rcases hq (k, v) with h1 | h1
      · exact .inl (.inl ⟨k, v, ⟨h, h1⟩, rfl⟩)
      · exact .inr ⟨k, v, ⟨h, h1⟩, rfl⟩
    · exact .inl (.inr h)

/-- `o` has the property `k` as its own exactly when `had` says so: [[GetOwnProperty]] and the keys agree. -/
theorem mem_tKeys (hT : TLaws E.T) (os : List (HObj P)) (t : XJ P) (k : PKey) : k ∈ tKeys E os t ↔ (tGop E os t k).isSome = true := by
  cases t with
  | ext a => exact hT.keys_iff a k
  | ho i =>
    have hp : ∀ props : List (PKey × XJ P), (propOf props k).isSome = true ↔ ∃ v, (k, v) ∈ props := by
      intro props
      induction props with
      | nil => simp [propOf]
      | cons a l ih =>
        obtain ⟨k', w⟩ := a
        unfold propOf
        by_cases hq : k' = k
        · subst hq; simp
        · simp only [hq, ite_false, ih, List.mem_cons, Prod.mk.injEq]
          constructor
          · rintro ⟨v, hv⟩; exact ⟨v, .inr hv⟩
          · rintro ⟨v, hv | hv⟩
            · exact absurd hv.1.symm hq
            · exact ⟨v, hv⟩
    simp only [tKeys, tGop]
    cases os[i]? with
    | none => simp
    | some ob =>
      cases ob with
      | ord arr props len =>
        simp only
        rw [mem_parts props _ _ _ (fun p => by rcases p with ⟨k | k | k, w⟩ <;> simp)]
        have h2 : k ∈ (if arr = true then [PKey.length] else []) ↔ (arr = true ∧ k = PKey.length) := by cases arr <;> simp
        rw [h2]
        by_cases hq : arr = true ∧ k = PKey.length
        · simp [hq]
        · simp only [hq, ite_false, or_false, Option.isSome_map]
          exact (hp props).symm
      | _ => simp
  | _ => simp [tKeys, tGop]

/-- [[Sources]] has each key once: it is a map (sec-state-proxy-records). -/
def Uniq (r : PR P) : Prop := (r.sources.map (·.1)).Nodup

theorem srcOf_none_iff : ∀ {l : List (PKey × Nat)} {k : PKey}, srcOf l k = none ↔ k ∉ l.map (·.1)
  | [], k => by simp [srcOf]
  | (k', s) :: l, k => by
    simp only [srcOf, List.map_cons, List.mem_cons]
    by_cases hk : k' = k
    · simp [hk]
    · simp [hk, Ne.symm hk, srcOf_none_iff (l := l)]

theorem uniq_src {l : List (PKey × Nat)} (hu : (l.map (·.1)).Nodup) {k : PKey} {s : Nat} (hs : (k, s) ∈ l) : srcOf l k = some s := by
  induction l with
  | nil => cases hs
  | cons a l ih =>
    obtain ⟨k', s'⟩ := a
    simp only [List.map_cons, List.nodup_cons] at hu
    unfold srcOf
    rcases List.mem_cons.1 hs with h1 | h1
    · cases h1; simp
    · have : k' ≠ k := fun h2 => hu.1 (h2 ▸ List.mem_map_of_mem h1)
      simp only [this, ite_false]; exact ih hu.2 h1

/-- `Uniq` is kept by every operation on the proxy: the record of the proxy after a write (`Slot.rec_`) and after a read (`Seen.rec_`) has the
  sources `addKey r.sources k s`. -/
theorem Uniq.add {r : PR P} (hu : Uniq r) (k : PKey) (s : Nat) : Uniq { r with sources := addKey r.sources k s } := by
  unfold Uniq addKey
  dsimp only
  split
  · exact hu
  · rename_i h
    have hn : srcOf r.sources k = none := by simpa using h
    rw [List.map_append, List.nodup_append]
    refine ⟨hu, by simp, fun a ha b hb => ?_⟩
    simp at hb; subst hb
    rintro rfl
    exact srcOf_none_iff.1 hn ha

/-- A new state proxy has `Uniq` (steps 6 and 7 of sec-createstateproxy). -/
theorem uniq_new (own : Bool) (t : XJ P) (arr : Bool) (h : H P) : ∃ h' r, mkProxyO E own t arr h = .ret (.ok (.prx h.prx.length) h') ∧
    prxAt h' h.prx.length = some r ∧ Uniq r := by
  have at_ : ∀ (l : List (PR P)) (x : PR P), (l ++ [x])[l.length]? = some x := fun l x => by simp
  cases arr
  · exact ⟨_, _, rfl, at_ _ _, by simp [Uniq]⟩
  · exact ⟨_, _, rfl, at_ _ _, by simp [Uniq]⟩

theorem mem_keysNow (hT : TLaws E.T) {h : H P} {σ : Nat → SV P} {r : PR P} (hu : Uniq r) (k : PKey) : k ∈ keysNow E h σ r ↔ had E h σ r k = true := by
  unfold keysNow had kept extra
  simp only [List.mem_append, List.mem_filter, mem_tKeys hT, List.mem_map, Prod.exists, exists_and_right, exists_eq_right, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none]
  cases hs : srcOf r.sources k with
  | none =>
    have h1 : ∀ s, (k, s) ∉ r.sources := fun s h2 => srcOf_none_iff.1 hs (List.mem_map_of_mem h2)
    simp [h1]
  | some s =>
    have h1 : ∀ t, (k, t) ∈ r.sources ↔ t = s := fun t => ⟨fun h2 => by have := uniq_src hu h2; rw [hs] at this; exact (Option.some.inj this).symm, fun h2 => h2 ▸ srcOf_mem _ _ _ hs⟩
    simp only [h1, decide_eq_true_eq]
    cases tGop E h.objs r.target k <;> simp

section wrote
variable {h h' : H P} {σ σ' : Nat → SV P} {i : Nat} {r : PR P} {k : PKey} {v pv : XJ P} {s : Nat}

/-- The value that an assignment gives when it is read: the state proxy for a plain object or an array, and otherwise the value, or one that StrictEquals finds
  equal to it (`0` and `-0`). -/
def Same (O : POracle P) (w v : XJ P) : Prop := w = v ∨ xjEq O v w = true

theorem Holds.same {O : POracle P} {w : SV P} {v : XJ P} (hw : Holds O w v) : ∃ u, w = .js u ∧ Same O u v := by
  rcases hw with rfl | hw
  · exact ⟨v, rfl, .inl rfl⟩
  · cases w with
    | js u => exact ⟨u, rfl, .inr hw⟩
    | _ => cases hw

theorem Same.obj {O : POracle P} {w v : XJ P} (h : Same O w v) (hv : ∀ p, v ≠ .prim p) : w = v := by
  rcases h with rfl | h
  · rfl
  · exact SV.js.inj (svEq_obj (O := O) (w := .js w) hv h)

theorem Wrote.get (w : Wrote E h σ i r k v s pv h' σ') {o : XJ P} (ho : proxyOf E o = some i) :
    ∃ u l, Same E.O u pv ∧ Reads eq (vGet E o k) h' σ' u h' l := by
  obtain ⟨u, e, hu⟩ := w.holds.same
  obtain ⟨l, hl⟩ := get_source (eq := eq) w.slot.rec_ w.slot.srcOf ho σ'
  rw [e] at hl
  exact ⟨u, l, hu, hl⟩

theorem Wrote.has (w : Wrote E h σ i r k v s pv h' σ') {o : XJ P} (ho : proxyOf E o = some i) : ∃ l, Reads eq (vHas E o k) h' σ' true h' l := by
  obtain ⟨l, hl⟩ := has_source (eq := eq) w.slot.rec_ w.slot.srcOf ho σ'
  have : decide (cur h' σ' s ≠ .missing) = true := by simp [w.holds.not_missing]
  rw [this] at hl; exact ⟨l, hl⟩

theorem Gone.has (w : Gone E h σ i r k s h' σ') {o : XJ P} (ho : proxyOf E o = some i) : ∃ l, Reads eq (vHas E o k) h' σ' false h' l := by
  obtain ⟨l, hl⟩ := has_source (eq := eq) w.slot.rec_ w.slot.srcOf ho σ'
  have : decide (cur h' σ' s ≠ .missing) = false := by simp [w.gone]
  rw [this] at hl; exact ⟨l, hl⟩

theorem Gone.get (w : Gone E h σ i r k s h' σ') {o : XJ P} (ho : proxyOf E o = some i) : ∃ l, Reads eq (vGet E o k) h' σ' .undef h' l := by
  obtain ⟨l, hl⟩ := get_source (eq := eq) w.slot.rec_ w.slot.srcOf ho σ'
  rw [w.gone] at hl; exact ⟨l, hl⟩

/-! ### The keys after a write -/

/-- After the write, a key other than `k` is present exactly when it was before. -/
theorem Slot.had_ne (sl : Slot E h i r k s h') (hk : Ok E h σ) (hr : prxAt h i = some r) (hv : ∀ k' x, k' ≠ k → StateExt.srcOf r.sources k' = some x → decide (Pkg04State05.cur h' σ' x ≠ .missing) = decide (Pkg04State05.cur h σ x ≠ .missing))
    {k' : PKey} (hk' : k' ≠ k) : had E h' σ' { r with sources := addKey r.sources k s } k' = had E h σ r k' := by
  unfold had
  simp only [addKey_ne hk', sl.objs]
  cases hs : StateExt.srcOf r.sources k' with
  | none => rfl
  | some x => exact hv k' x hk' hs

/-- The keys after a write that keeps the presence of the other keys: those of the target in the same order, and the others with `k` at the end if it is new. -/
theorem Slot.keys (sl : Slot E h i r k s h') (hu : Uniq r)
    (hv : ∀ k' x, k' ≠ k → StateExt.srcOf r.sources k' = some x → decide (Pkg04State05.cur h' σ' x ≠ .missing) = decide (Pkg04State05.cur h σ x ≠ .missing)) :
    (∀ k' ∈ tKeys E h.objs r.target, k' ≠ k → kept h' σ' { r with sources := addKey r.sources k s } k' = kept h σ r k') ∧
    ∀ ks ∈ r.sources, ks.1 ≠ k → extra E h' σ' { r with sources := addKey r.sources k s } ks = extra E h σ r ks := by
  constructor
  · intro k' _ hk'
    unfold kept
    simp only [addKey_ne hk']
    cases hs : StateExt.srcOf r.sources k' with
    | none => rfl
    | some x => exact hv k' x hk' hs
  · intro ks hks hne
    unfold extra
    simp only [sl.objs]
    rw [hv ks.1 ks.2 hne (uniq_src hu (by exact hks))]

theorem filter_ne_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.filter p = l.filter q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filter_cons, List.filter_cons, h a List.mem_cons_self, filter_ne_congr (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- **An assignment or a definition of a property that the proxy has does not change its keys** (sec-stateproxyownkeys). -/
theorem Wrote.keys_same (w : Wrote E h σ i r k v s pv h' σ') (hk : Ok E h σ) (hr : prxAt h i = some r) (hu : Uniq r) (hh : had E h σ r k = true) :
    keysNow E h' σ' { r with sources := addKey r.sources k s } = keysNow E h σ r := by
  have hv : ∀ x, x < h.nsrc → decide (cur h' σ' x ≠ .missing) = decide (cur h σ x ≠ .missing) := by
    intro x hx
    by_cases hs : x = s
    · subst hs
      have h1 : StateExt.srcOf r.sources k = some x := by
        rcases w.slot.src with h1 | ⟨_, h1⟩
        · exact h1
        · rw [h1] at hx; exact absurd hx (Nat.lt_irrefl _)
      simp only [had, h1] at hh
      rw [hh]; simp [w.holds.not_missing]
    · rw [w.slot.cur hx (w.same hh x hs)]
  have hp := w.slot.keys (E := E) (σ := σ) (σ' := σ') hu (fun k' x _ hs => hv x (hk.src hr hs))
  have e1 : ∀ k' ∈ tKeys E h.objs r.target, Pkg04State08.kept h' σ' { r with sources := addKey r.sources k s } k' = Pkg04State08.kept h σ r k' := by
    intro k' hm
    by_cases hq : k' = k
    · subst hq
      have : Pkg04State08.kept h σ r k' = true := by
        unfold Pkg04State08.kept; unfold had at hh
        cases hs : StateExt.srcOf r.sources k' with
        | none => rfl
        | some x => rw [hs] at hh; exact hh
      rw [this]
      unfold Pkg04State08.kept
      simp only [w.slot.srcOf]
      simp [w.holds.not_missing]
    · exact hp.1 k' hm hq
  have e2 : ∀ ks ∈ r.sources, extra E h' σ' { r with sources := addKey r.sources k s } ks = extra E h σ r ks := by
    intro ks hks
    unfold extra
    simp only [w.slot.objs]
    rw [hv ks.2 (hk.src hr (uniq_src hu (by exact hks)))]
  unfold keysNow
  simp only [w.slot.objs]
  rw [filter_ne_congr e1]
  congr 1
  rcases w.slot.src with h1 | ⟨h1, h2⟩
  · rw [addKey_some h1]
    rw [addKey_some h1] at e2
    rw [filter_ne_congr e2]
  · rw [addKey_none h1] at e2 ⊢
    rw [List.filter_append, filter_ne_congr e2, List.map_append]
    have : (List.filter (extra E h' σ' { r with sources := r.sources ++ [(k, s)] }) [(k, s)]) = [] := by
      have hd : (tGop E h.objs r.target k).isSome = true := by simpa only [had, h1] using hh
      have hq : extra E h' σ' { r with sources := r.sources ++ [(k, s)] } (k, s) = false := by
        unfold extra
        simp only [w.slot.objs]
        cases hc : tGop E h.objs r.target k with
        | none => rw [hc] at hd; cases hd
        | some d => simp
      simp [List.filter, hq]
    rw [this]; simp

/-- **A deletion removes the key and keeps the order of the others** (sec-stateproxyownkeys). -/
theorem Gone.keys (w : Gone E h σ i r k s h' σ') (hk : Ok E h σ) (hr : prxAt h i = some r) (hu : Uniq r) :
    keysNow E h' σ' { r with sources := addKey r.sources k s } = (keysNow E h σ r).filter (fun k' => decide (k' ≠ k)) := by
  have hsk : ∀ k' x, k' ≠ k → StateExt.srcOf r.sources k' = some x → x ≠ s := by
    intro k' x hne hs hx
    subst hx
    rcases w.slot.src with h1 | ⟨_, h1⟩
    · exact hne (hk.inj hr hs h1)
    · have := hk.src hr hs; rw [h1] at this; exact Nat.lt_irrefl _ this
  have hp := w.slot.keys (E := E) (σ := σ) (σ' := σ') hu (fun k' x hne hs => by
    rw [w.slot.cur (hk.src hr hs) (w.vals x (hsk k' x hne hs) (Ne.symm (hk.ver_ne hr hs)))])
  have hkk : kept h' σ' { r with sources := addKey r.sources k s } k = false := by
    unfold kept; simp only [w.slot.srcOf]; simp [w.gone]
  unfold keysNow
  simp only [w.slot.objs]
  rw [List.filter_append, List.filter_filter]
  congr 1
  · refine filter_ne_congr (fun k' hm => ?_)
    by_cases hq : k' = k
    · subst hq; rw [hkk]; simp
    · rw [hp.1 k' hm hq]; simp [hq]
  · rw [List.filter_map, List.filter_filter]
    congr 1
    have hq : ∀ ks ∈ addKey r.sources k s, extra E h' σ' { r with sources := addKey r.sources k s } ks = (((fun k' => decide (k' ≠ k)) ∘ (fun x : PKey × Nat => x.1)) ks && extra E h σ r ks) := by
      intro ks hks
      by_cases hq : ks.1 = k
      · have h1 : StateExt.srcOf (addKey r.sources k s) ks.1 = some ks.2 := uniq_src (hu.add k s) (by exact hks)
        rw [hq, w.slot.srcOf] at h1
        have h2 : ks.2 = s := (Option.some.inj h1).symm
        unfold extra
        rw [h2]; simp [w.gone, hq]
      · have hks' : ks ∈ r.sources := by
          unfold addKey at hks
          split at hks
          · exact hks
          · rcases List.mem_append.1 hks with h1 | h1
            · exact h1
            · simp at h1; rw [h1] at hq; exact absurd rfl hq
        rw [hp.2 ks hks' hq]; simp [hq]
    rw [filter_ne_congr hq]
    rcases w.slot.src with h1 | ⟨h1, _⟩
    · rw [addKey_some h1]
    · rw [addKey_none h1, List.filter_append]; simp

/-- [[Version]] after an assignment or a definition that adds the property, and after a deletion: a value that the machine did not have. -/
theorem ver_moved (hEq : ∀ s v w, eq s v w = svEq E.O v w) (sl : Slot E h i r k s h') (hv : r.version < h.nsrc) (hm : cur h' σ' r.version = bumpV (cur h σ r.version)) : σ' r.version ≠ σ r.version := by
  intro he
  rw [sl.cur hv he] at hm
  exact Rows46.bumpV_ne _ hm.symm

end wrote

end SvelteReactivity.Pkg04State08
