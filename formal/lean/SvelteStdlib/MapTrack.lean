/-
  Annex D (SvelteStdlib): a reaction that read a `SvelteMap` is notified of every observable
  change of what it read (sec-sveltemap, sec-reactive-builtins).
-/
import SvelteStdlib.MapProofs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib

theorem not_valid_of_bumped {β : Type} {h h' : Heap β} {D : List Dep} {s n : Nat} (hd : (⟨s, n⟩ : Dep) ∈ D)
    (hv : Valid h D) (hb : h.ver s < h'.ver s) : ¬ Valid h' D := fun hv' => by
  have a := hv _ hd; have b := hv' _ hd; simp at a b; omega

theorem bumped_of_le {h h' : Heap Int} {s : Nat} (hl : Heap.Le (incr h s) h') (hs : s < h.next) :
    h.ver s < h'.ver s := by
  have := (hl.2 s (by simpa using hs)).1
  rw [incr_ver] at this; omega

namespace SMap

variable {K V : Type} [DecidableEq K]

/-- Two lists of entries are equal up to `veq` on values. -/
def ERel (seq : V → V → Bool) : List (K × V) → List (K × V) → Prop
  | [], [] => True
  | (k, a) :: l, (k', b) :: l' => k = k' ∧ veq seq a b ∧ ERel seq l l'
  | _, _ => False

/-- Two optional values are equal up to `veq`. -/
def ORel (seq : V → V → Bool) : Option V → Option V → Prop
  | none, none => True
  | some a, some b => veq seq a b
  | _, _ => False

/-- Two results of a read are equal, up to IsStrictlyEqual on values (`veq`). A reaction whose
    read would now give a result that is not related to the result it got has missed a change. -/
def ResRel (seq : V → V → Bool) : Res K V → Res K V → Prop
  | .opt a, .opt b => ORel seq a b
  | .entries a, .entries b => ERel seq a b
  | .bool a, .bool b => a = b
  | .keys a, .keys b => a = b
  | .num a, .num b => a = b
  | _, _ => False

theorem ERel_refl (seq : V → V → Bool) (l : List (K × V)) : ERel seq l l := by
  induction l with
  | nil => trivial
  | cons p l ih => obtain ⟨k, a⟩ := p; exact ⟨rfl, veq_refl seq a, ih⟩

theorem ORel_refl (seq : V → V → Bool) (o : Option V) : ORel seq o o := by
  cases o <;> simp [ORel, veq_refl]

theorem ResRel_refl (seq : V → V → Bool) (x : Res K V) : ResRel seq x x := by
  cases x <;> simp [ResRel, ORel_refl, ERel_refl]

theorem ERel_trans {seq : V → V → Bool} (htr : ∀ a b c, seq a b → seq b c → seq a c) :
    ∀ {a b c : List (K × V)}, ERel seq a b → ERel seq b c → ERel seq a c
  | [], [], [], _, _ => trivial
  | (_, _) :: _, (_, _) :: _, (_, _) :: _, ⟨e1, v1, r1⟩, ⟨e2, v2, r2⟩ =>
    ⟨e1.trans e2, veq_trans htr v1 v2, ERel_trans htr r1 r2⟩
  | [], (_, _) :: _, _, h, _ => nomatch h
  | (_, _) :: _, [], _, h, _ => nomatch h
  | [], [], (_, _) :: _, _, h => nomatch h
  | (_, _) :: _, (_, _) :: _, [], _, h => nomatch h

theorem ORel_trans {seq : V → V → Bool} (htr : ∀ a b c, seq a b → seq b c → seq a c) :
    ∀ {a b c : Option V}, ORel seq a b → ORel seq b c → ORel seq a c
  | none, none, none, _, _ => trivial
  | some _, some _, some _, h1, h2 => veq_trans htr h1 h2
  | none, some _, _, h, _ => nomatch h
  | some _, none, _, h, _ => nomatch h
  | none, none, some _, _, h => nomatch h
  | some _, some _, none, _, h => nomatch h

theorem ResRel_trans {seq : V → V → Bool} (htr : ∀ a b c, seq a b → seq b c → seq a c)
    {a b c : Res K V} (h1 : ResRel seq a b) (h2 : ResRel seq b c) : ResRel seq a c := by
  cases a <;> cases b <;> cases c <;> simp [ResRel] at h1 h2 ⊢ <;>
    first | exact ORel_trans htr h1 h2 | exact ERel_trans htr h1 h2 | exact h1.trans h2

/-- Replacing a value by an IsStrictlyEqual one keeps the entries related. -/
theorem ERel_aset {seq : V → V → Bool} (htr : ∀ a b c, seq a b → seq b c → seq a c) :
    ∀ (x d : List (K × V)) (k : K) (p v : V), ERel seq x d → alookup d k = some p → seq p v = true →
      ERel seq x (aset d k v)
  | [], [], _, _, _, _, h, _ => by cases h
  | (j, a) :: x, (j', b) :: d, k, p, v, ⟨e, hv, hr⟩, hl, hs => by
    by_cases hk : j' = k
    · subst hk; simp [alookup_cons] at hl; subst hl
      simp only [aset, ite_true]
      exact ⟨e, veq_trans htr hv (Or.inr hs), hr⟩
    · simp [alookup_cons, hk] at hl
      simp only [aset, hk, ite_false]
      exact ⟨e, hv, ERel_aset htr x d k p v hr hl hs⟩
  | [], (_, _) :: _, _, _, _, h, _, _ => nomatch h
  | (_, _) :: _, [], _, _, _, h, _, _ => nomatch h

/-- What a read records, in terms of the state: which sources its dependencies are, and what it
    returned. `Facts r x D m` holds right after the read, and keeps holding, as long as its
    dependencies are valid, after every later operation (`facts_step`). -/
def Facts (seq : V → V → Bool) : Read K → Res K V → List Dep → St K V → Prop
  | .get k, x, D, m =>
    (∃ s n, D = [⟨s, n⟩] ∧ alookup m.ks k = some s ∧ ResRel seq x (.opt (alookup m.data k))) ∨
    (∃ n, D = [⟨m.verS, n⟩] ∧ alookup m.data k = none ∧ x = .opt none)
  | .has k, x, D, m =>
    (∃ s n, D = [⟨s, n⟩] ∧ alookup m.ks k = some s ∧ x = .bool true) ∨
    (∃ n, D = [⟨m.verS, n⟩] ∧ alookup m.data k = none ∧ x = .bool false)
  | .keys, x, D, m => ∃ n, D = [⟨m.verS, n⟩] ∧ x = .keys (akeys m.data)
  | .values, x, D, m => ∃ n D', D = ⟨m.verS, n⟩ :: D' ∧
      (∀ k ∈ akeys m.data, ∃ s, alookup m.ks k = some s ∧ ∃ n', (⟨s, n'⟩ : Dep) ∈ D') ∧
      ResRel seq x (.entries m.data)
  | .size, x, D, m => ∃ n, D = [⟨m.sizeS, n⟩] ∧ x = .num m.data.length

/-! ### Which sources each write changes -/

section bumps
variable (seq : V → V → Bool) (m : St K V) (hi : Inv m)
include hi

theorem set_new_bumps (k : K) (v : V) (b : Bool) (hn : alookup m.ks k = none) (hk : k ∉ akeys m.data) :
    m.heap.ver m.verS < (write seq m (.set k v b)).heap.ver m.verS ∧
    m.heap.ver m.sizeS < (write seq m (.set k v b)).heap.ver m.sizeS := by
  have hvn : m.verS ≠ m.heap.next := Nat.ne_of_lt hi.verA
  have hsn : m.sizeS ≠ m.heap.next := Nat.ne_of_lt hi.sizeA
  have hsz := hi.sizeVal
  have hlen := length_aset_not_mem m.data v hk
  simp only [write, hn, hk, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
  have hl1 : ((m.data.length : Int) ≠ m.data.length + 1) := by omega
  constructor
  · simp [hvn, hi.vs]
  · simp [hsn, Ne.symm hi.vs, hsz, hlen, hl1]

theorem set_src_bumps (k : K) (v : V) (b : Bool) (s : Nat) (hs : alookup m.ks k = some s)
    (hne : sameVal seq m.data k v = false) :
    m.heap.ver s < (write seq m (.set k v b)).heap.ver s := by
  simp only [write, hs, hne, Bool.false_eq_true, ite_false]
  have := (hi.ksV k s hs).1
  split <;> simp [this]

theorem delete_bumps (k : K) (hk : k ∈ akeys m.data) :
    m.heap.ver m.verS < (write seq m (.delete k)).heap.ver m.verS ∧
    m.heap.ver m.sizeS < (write seq m (.delete k)).heap.ver m.sizeS ∧
    (∀ s, alookup m.ks k = some s → m.heap.ver s < (write seq m (.delete k)).heap.ver s) := by
  have hlen := length_aerase_mem m.data hk hi.nodup
  have hsz := hi.sizeVal
  cases hs : alookup m.ks k with
  | none =>
    simp only [write, hs, hk, decide_true, ite_true]
    have hl1 : ((m.data.length : Int) ≠ (aerase m.data k).length) := by omega
    refine ⟨by simp [hi.vs], ?_, fun _ h => by cases h⟩
    simp [Ne.symm hi.vs, hsz, hl1]
  | some s =>
    simp only [write, hs, hk, decide_true, ite_true]
    have ⟨a, b⟩ := hi.ksV k s hs
    have hnn := hi.keyNonneg k s hs
    have hl1 : ((m.data.length : Int) ≠ (aerase m.data k).length) := by omega
    have hm1 : m.heap.val s ≠ -1 := by omega
    refine ⟨by simp [hi.vs, Ne.symm a], ?_, fun s' h => ?_⟩
    · simp [Ne.symm hi.vs, hsz, Ne.symm b, hl1]
    · cases h; simp [a, b, hm1]

theorem clear_bumps (hne : m.data ≠ []) :
    m.heap.ver m.verS < (write seq m .clear).heap.ver m.verS ∧
    m.heap.ver m.sizeS < (write seq m .clear).heap.ver m.sizeS ∧
    (∀ k s, alookup m.ks k = some s → m.heap.ver s < (write seq m .clear).heap.ver s) := by
  simp only [write, hne, ite_false]
  have hle := isetAll_le (m.heap.iset m.sizeS 0) (m.ks.map Prod.snd) (-1)
  refine ⟨?_, ?_, fun k s hs => ?_⟩
  · have h1 := ((Heap.iset_le m.heap m.sizeS 0).2 m.verS hi.verA).1
    have h2 := (hle.2 m.verS (by simpa using hi.verA)).1
    simp; omega
  · have hsz := hi.sizeVal
    have hl : (m.data.length : Int) ≠ 0 := by
      intro e; apply hne; cases h : m.data with
      | nil => rfl
      | cons _ _ => simp [h] at e; omega
    have h1 : m.heap.ver m.sizeS < (m.heap.iset m.sizeS 0).ver m.sizeS := by simp [hsz, hl, hne]
    have h2 := (hle.2 m.sizeS (by simpa using hi.sizeA)).1
    have h3 := (incr_le (isetAll (m.heap.iset m.sizeS 0) (m.ks.map Prod.snd) (-1)) m.verS).2 m.sizeS
      (by simpa using hi.sizeA)
    omega
  · have ⟨a, b⟩ := hi.ksV k s hs
    have hnn := hi.keyNonneg k s hs
    have h1 : (m.heap.iset m.sizeS 0).ver s = m.heap.ver s := by simp [b]
    have h2 := isetAll_changes (m.heap.iset m.sizeS 0) (m.ks.map Prod.snd) (-1) s (ks_ids_mem hs)
      (by simpa using hi.ksA k s hs) (by simp [b]; omega)
    have h3 := (incr_le (isetAll (m.heap.iset m.sizeS 0) (m.ks.map Prod.snd) (-1)) m.verS).2 s
      (by simpa using hi.ksA k s hs)
    omega

end bumps

/-! ### Facts after reads, after other operations, and what they imply -/

theorem facts_read (seq : V → V → Bool) (m : St K V) (hi : Inv m) (r : Read K) :
    Facts seq r (read m r).1 (read m r).2.1 (read m r).2.2 := by
  cases r with
  | get k =>
    simp only [read]
    split
    · rename_i s m' heq
      have h1 := keySource_some m k s (by rw [heq])
      rw [heq] at h1
      exact Or.inl ⟨s, _, rfl, h1, ResRel_refl seq _⟩
    · rename_i m' heq
      have := keySource_none m k (by rw [heq])
      rw [heq] at this; obtain ⟨h1, h2⟩ := this; subst h2
      exact Or.inr ⟨_, rfl, alookup_eq_none.mpr h1, rfl⟩
  | has k =>
    simp only [read]
    split
    · rename_i s m' heq
      have h1 := keySource_some m k s (by rw [heq])
      rw [heq] at h1
      exact Or.inl ⟨s, _, rfl, h1, rfl⟩
    · rename_i m' heq
      have := keySource_none m k (by rw [heq])
      rw [heq] at this; obtain ⟨h1, h2⟩ := this; subst h2
      exact Or.inr ⟨_, rfl, alookup_eq_none.mpr h1, rfl⟩
  | keys => exact ⟨_, rfl, rfl⟩
  | size => exact ⟨_, rfl, rfl⟩
  | values =>
    simp only [read]
    have ⟨a, b, _, _, _⟩ := ensureKeys_props m (akeys m.data)
    refine ⟨_, _, by rw [b]; rfl, fun k hk => ?_, ResRel_refl seq _⟩
    rw [a] at hk
    obtain ⟨s, hs⟩ := ensureKeys_covers m hi (akeys m.data) k hk hk
    exact ⟨s, hs, _, List.mem_map.mpr ⟨(k, s), alookup_mem hs, rfl⟩⟩

/-- Facts survive an operation that keeps the data and the sources of the map (a read). -/
theorem facts_mono (seq : V → V → Bool) {m m' : St K V} (r : Read K) (x : Res K V) (D : List Dep)
    (hd : m'.data = m.data) (hv : m'.verS = m.verS) (hs : m'.sizeS = m.sizeS)
    (hk : ∀ j s, alookup m.ks j = some s → alookup m'.ks j = some s)
    (hf : Facts seq r x D m) : Facts seq r x D m' := by
  cases r with
  | get k =>
    rcases hf with ⟨s, n, h1, h2, h3⟩ | ⟨n, h1, h2, h3⟩
    · exact Or.inl ⟨s, n, h1, hk _ _ h2, hd ▸ h3⟩
    · exact Or.inr ⟨n, hv ▸ h1, hd ▸ h2, h3⟩
  | has k =>
    rcases hf with ⟨s, n, h1, h2, h3⟩ | ⟨n, h1, h2, h3⟩
    · exact Or.inl ⟨s, n, h1, hk _ _ h2, h3⟩
    · exact Or.inr ⟨n, hv ▸ h1, hd ▸ h2, h3⟩
  | keys => obtain ⟨n, h1, h2⟩ := hf; exact ⟨n, hv ▸ h1, hd ▸ h2⟩
  | size => obtain ⟨n, h1, h2⟩ := hf; exact ⟨n, hs ▸ h1, hd ▸ h2⟩
  | values =>
    obtain ⟨n, D', h1, h2, h3⟩ := hf
    refine ⟨n, D', hv ▸ h1, fun k hk' => ?_, hd ▸ h3⟩
    rw [hd] at hk'
    obtain ⟨s, hs', n', hm⟩ := h2 k hk'
    exact ⟨s, hk _ _ hs', n', hm⟩

theorem mem_single {d e : Dep} : d ∈ [e] ↔ d = e := by simp

/-- Facts survive every write after which the dependencies are still valid. -/
theorem facts_write {seq : V → V → Bool} (htr : ∀ a b c, seq a b → seq b c → seq a c)
    (m : St K V) (hi : Inv m) (w : Write K V) (r : Read K) (x : Res K V) (D : List Dep)
    (hf : Facts seq r x D m) (hv : Valid m.heap D) (hv' : Valid (write seq m w).heap D) :
    Facts seq r x D (write seq m w) := by
  -- the dependency on [[VersionSource]] or [[SizeSource]] or a key source is current
  have nb : ∀ s n, (⟨s, n⟩ : Dep) ∈ D → ¬ m.heap.ver s < (write seq m w).heap.ver s :=
    fun s n hd hb => not_valid_of_bumped hd hv hb hv'
  cases w with
  | set k v b =>
    cases hn : alookup m.ks k with
    | none =>
      have wd : (write seq m (.set k v b)).data = aset m.data k v := by simp only [write, hn]
      have wv : (write seq m (.set k v b)).verS = m.verS := by simp only [write, hn]
      have ws : (write seq m (.set k v b)).sizeS = m.sizeS := by simp only [write, hn]
      have wk : ∀ j s, alookup m.ks j = some s → alookup (write seq m (.set k v b)).ks j = some s := by
        intro j s h; simp only [write, hn]; simp [alookup_append, h, Option.or]
      by_cases hk : k ∈ akeys m.data
      · -- the key exists but has no key source
        have hkeys : akeys (aset m.data k v) = akeys m.data := akeys_aset_mem _ _ hk
        cases r with
        | get j =>
          rcases hf with ⟨s, n, h1, h2, h3⟩ | ⟨n, h1, h2, h3⟩
          · have hj : j ≠ k := by intro e; subst e; rw [hn] at h2; cases h2
            exact Or.inl ⟨s, n, h1, wk _ _ h2, by rw [wd, alookup_aset_other _ _ hj]; exact h3⟩
          · have hj : j ≠ k := by intro e; subst e; exact absurd hk (alookup_eq_none.mp h2)
            exact Or.inr ⟨n, by rw [wv]; exact h1, by rw [wd, alookup_aset_other _ _ hj]; exact h2, h3⟩
        | has j =>
          rcases hf with ⟨s, n, h1, h2, h3⟩ | ⟨n, h1, h2, h3⟩
          · exact Or.inl ⟨s, n, h1, wk _ _ h2, h3⟩
          · have hj : j ≠ k := by intro e; subst e; exact absurd hk (alookup_eq_none.mp h2)
            exact Or.inr ⟨n, by rw [wv]; exact h1, by rw [wd, alookup_aset_other _ _ hj]; exact h2, h3⟩
        | keys => obtain ⟨n, h1, h2⟩ := hf; exact ⟨n, by rw [wv]; exact h1, by rw [wd, hkeys]; exact h2⟩
        | size =>
          obtain ⟨n, h1, h2⟩ := hf
          exact ⟨n, by rw [ws]; exact h1, by rw [wd, length_aset_mem _ _ hk]; exact h2⟩
        | values =>
          obtain ⟨n, D', h1, h2, h3⟩ := hf
          obtain ⟨s, hs, _⟩ := h2 k hk
          rw [hn] at hs; cases hs
      · -- a new key: [[VersionSource]] and [[SizeSource]] change
        have ⟨bv, bs⟩ := set_new_bumps seq m hi k v b hn hk
        cases r with
        | get j =>
          rcases hf with ⟨s, n, h1, h2, h3⟩ | ⟨n, h1, h2, h3⟩
          · have hj : j ≠ k := by intro e; subst e; rw [hn] at h2; cases h2
            exact Or.inl ⟨s, n, h1, wk _ _ h2, by rw [wd, alookup_aset_other _ _ hj]; exact h3⟩
          · exact absurd bv (nb _ n (by rw [h1]; simp))
        | has j =>
          rcases hf with ⟨s, n, h1, h2, h3⟩ | ⟨n, h1, h2, h3⟩
          · exact Or.inl ⟨s, n, h1, wk _ _ h2, h3⟩
          · exact absurd bv (nb _ n (by rw [h1]; simp))
        | keys => obtain ⟨n, h1, h2⟩ := hf; exact absurd bv (nb _ n (by rw [h1]; simp))
        | size => obtain ⟨n, h1, h2⟩ := hf; exact absurd bs (nb _ n (by rw [h1]; simp))
        | values => obtain ⟨n, D', h1, h2, h3⟩ := hf; exact absurd bv (nb _ n (by rw [h1]; simp))
    | some s0 =>
      have hk : k ∈ akeys m.data := hi.ksSub k s0 hn
      have hkeys : akeys (aset m.data k v) = akeys m.data := akeys_aset_mem _ _ hk
      cases hsame : sameVal seq m.data k v with
      | true =>
        have wm : write seq m (.set k v b) = { m with data := aset m.data k v } := by
          simp only [write, hn, hsame, ite_true]
        rw [wm]
        obtain ⟨p, hp⟩ := alookup_isSome.mpr hk
        have hpv : seq p v = true := by simp [sameVal, hp] at hsame; exact hsame
        cases r with
        | get j =>
          rcases hf with ⟨s, n, h1, h2, h3⟩ | ⟨n, h1, h2, h3⟩
          · refine Or.inl ⟨s, n, h1, h2, ?_⟩
            by_cases hj : j = k
            · subst hj
              simp only [alookup_aset_self]; rw [hp] at h3
              cases x with
              | opt o =>
                cases o with
                | none => exact absurd h3 (by simp [ResRel, ORel])
                | some a => exact veq_trans htr h3 (Or.inr hpv)
              | _ => exact absurd h3 (by simp [ResRel])
            · simp only; rw [alookup_aset_other _ _ hj]; exact h3
          · have hj : j ≠ k := by intro e; subst e; exact absurd hk (alookup_eq_none.mp h2)
            exact Or.inr ⟨n, h1, by simp only; rw [alookup_aset_other _ _ hj]; exact h2, h3⟩
        | has j =>
          rcases hf with ⟨s, n, h1, h2, h3⟩ | ⟨n, h1, h2, h3⟩
          · exact Or.inl ⟨s, n, h1, h2, h3⟩
          · have hj : j ≠ k := by intro e; subst e; exact absurd hk (alookup_eq_none.mp h2)
            exact Or.inr ⟨n, h1, by simp only; rw [alookup_aset_other _ _ hj]; exact h2, h3⟩
        | keys => obtain ⟨n, h1, h2⟩ := hf; exact ⟨n, h1, by simp only; rw [hkeys]; exact h2⟩
        | size => obtain ⟨n, h1, h2⟩ := hf; exact ⟨n, h1, by simp only; rw [length_aset_mem _ _ hk]; exact h2⟩
        | values =>
          obtain ⟨n, D', h1, h2, h3⟩ := hf
          refine ⟨n, D', h1, fun j hj => ?_, ?_⟩
          · simp only at hj; rw [hkeys] at hj; exact h2 j hj
          · cases x with
            | entries l => exact ERel_aset htr l m.data k p v h3 hp hpv
            | _ => exact absurd h3 (by simp [ResRel])
      | false =>
        have bk := set_src_bumps seq m hi k v b s0 hn hsame
        have wd : (write seq m (.set k v b)).data = aset m.data k v := by
          simp only [write, hn, hsame]; rfl
        have wv : (write seq m (.set k v b)).verS = m.verS := by simp only [write, hn, hsame]; rfl
        have ws : (write seq m (.set k v b)).sizeS = m.sizeS := by simp only [write, hn, hsame]; rfl
        have wks : (write seq m (.set k v b)).ks = m.ks := by simp only [write, hn, hsame]; rfl
        cases r with
        | get j =>
          rcases hf with ⟨s, n, h1, h2, h3⟩ | ⟨n, h1, h2, h3⟩
          · by_cases hj : j = k
            · subst hj; rw [hn] at h2; cases h2; exact absurd bk (nb _ n (by rw [h1]; simp))
            · exact Or.inl ⟨s, n, h1, by rw [wks]; exact h2, by rw [wd, alookup_aset_other _ _ hj]; exact h3⟩
          · have hj : j ≠ k := by intro e; subst e; exact absurd hk (alookup_eq_none.mp h2)
            exact Or.inr ⟨n, by rw [wv]; exact h1, by rw [wd, alookup_aset_other _ _ hj]; exact h2, h3⟩
        | has j =>
          rcases hf with ⟨s, n, h1, h2, h3⟩ | ⟨n, h1, h2, h3⟩
          · exact Or.inl ⟨s, n, h1, by rw [wks]; exact h2, h3⟩
          · have hj : j ≠ k := by intro e; subst e; exact absurd hk (alookup_eq_none.mp h2)
            exact Or.inr ⟨n, by rw [wv]; exact h1, by rw [wd, alookup_aset_other _ _ hj]; exact h2, h3⟩
        | keys => obtain ⟨n, h1, h2⟩ := hf; exact ⟨n, by rw [wv]; exact h1, by rw [wd, hkeys]; exact h2⟩
        | size =>
          obtain ⟨n, h1, h2⟩ := hf
          exact ⟨n, by rw [ws]; exact h1, by rw [wd, length_aset_mem _ _ hk]; exact h2⟩
        | values =>
          obtain ⟨n, D', h1, h2, h3⟩ := hf
          obtain ⟨s, hs, n', hm⟩ := h2 k hk
          rw [hn] at hs; cases hs
          exact absurd bk (nb _ n' (by rw [h1]; exact List.mem_cons_of_mem _ hm))
  | delete k =>
    by_cases hk : k ∈ akeys m.data
    · have ⟨bv, bs, bk⟩ := delete_bumps seq m hi k hk
      have wd : (write seq m (.delete k)).data = aerase m.data k := rfl
      have wv : (write seq m (.delete k)).verS = m.verS := rfl
      have wk : ∀ j s, j ≠ k → alookup m.ks j = some s → alookup (write seq m (.delete k)).ks j = some s := by
        intro j s hj h
        simp only [write]
        split
        · simp only; rw [alookup_aerase_other _ hj]; exact h
        · exact h
      cases r with
      | get j =>
        rcases hf with ⟨s, n, h1, h2, h3⟩ | ⟨n, h1, h2, h3⟩
        · by_cases hj : j = k
          · subst hj; exact absurd (bk s h2) (nb _ n (by rw [h1]; simp))
          · exact Or.inl ⟨s, n, h1, wk _ _ hj h2, by rw [wd, alookup_aerase_other _ hj]; exact h3⟩
        · exact absurd bv (nb _ n (by rw [h1]; simp))
      | has j =>
        rcases hf with ⟨s, n, h1, h2, h3⟩ | ⟨n, h1, h2, h3⟩
        · by_cases hj : j = k
          · subst hj; exact absurd (bk s h2) (nb _ n (by rw [h1]; simp))
          · exact Or.inl ⟨s, n, h1, wk _ _ hj h2, h3⟩
        · exact absurd bv (nb _ n (by rw [h1]; simp))
      | keys => obtain ⟨n, h1, h2⟩ := hf; exact absurd bv (nb _ n (by rw [h1]; simp))
      | size => obtain ⟨n, h1, h2⟩ := hf; exact absurd bs (nb _ n (by rw [h1]; simp))
      | values => obtain ⟨n, D', h1, h2, h3⟩ := hf; exact absurd bv (nb _ n (by rw [h1]; simp))
    · have hs : alookup m.ks k = none := by
        cases h : alookup m.ks k with
        | none => rfl
        | some s => exact absurd (hi.ksSub k s h) hk
      have wm : write seq m (.delete k) = m := by
        simp only [write, hs, hk, decide_false, Bool.false_eq_true, ite_false]
        rw [aerase_not_mem _ hk]
      rw [wm]; exact hf
  | clear =>
    by_cases he : m.data = []
    · have wm : write seq m .clear = m := by simp only [write, he, ite_true]
      rw [wm]; exact hf
    · have ⟨bv, bs, bk⟩ := clear_bumps seq m hi he
      cases r with
      | get j =>
        rcases hf with ⟨s, n, h1, h2, h3⟩ | ⟨n, h1, h2, h3⟩
        · exact absurd (bk j s h2) (nb _ n (by rw [h1]; simp))
        · exact absurd bv (nb _ n (by rw [h1]; simp))
      | has j =>
        rcases hf with ⟨s, n, h1, h2, h3⟩ | ⟨n, h1, h2, h3⟩
        · exact absurd (bk j s h2) (nb _ n (by rw [h1]; simp))
        · exact absurd bv (nb _ n (by rw [h1]; simp))
      | keys => obtain ⟨n, h1, h2⟩ := hf; exact absurd bv (nb _ n (by rw [h1]; simp))
      | size => obtain ⟨n, h1, h2⟩ := hf; exact absurd bs (nb _ n (by rw [h1]; simp))
      | values => obtain ⟨n, D', h1, h2, h3⟩ := hf; exact absurd bv (nb _ n (by rw [h1]; simp))

/-- The facts of a read imply that the read, made again now, gives a related result. -/
theorem facts_res (seq : V → V → Bool) (m : St K V) (hi : Inv m) (r : Read K) (x : Res K V) (D : List Dep)
    (hf : Facts seq r x D m) : ResRel seq x (builtin r m.data) := by
  cases r with
  | get k =>
    rcases hf with ⟨s, n, h1, h2, h3⟩ | ⟨n, h1, h2, h3⟩
    · exact h3
    · subst h3; simp [builtin, h2, ResRel, ORel]
  | has k =>
    rcases hf with ⟨s, n, h1, h2, h3⟩ | ⟨n, h1, h2, h3⟩
    · subst h3; simp [builtin, ResRel, hi.ksSub k s h2]
    · subst h3; simp [builtin, ResRel, alookup_eq_none.mp h2]
  | keys => obtain ⟨n, h1, h2⟩ := hf; subst h2; simp [builtin, ResRel]
  | size => obtain ⟨n, h1, h2⟩ := hf; subst h2; simp [builtin, ResRel]
  | values => obtain ⟨n, D', h1, h2, h3⟩ := hf; exact h3

/-- The tracking invariant of a read: its dependencies were recorded in this heap or an earlier
    one, and, if they are all still current, its facts hold. -/
def Track (seq : V → V → Bool) (r : Read K) (x : Res K V) (D : List Dep) (m : St K V) : Prop :=
  Recorded m.heap D ∧ (Valid m.heap D → Facts seq r x D m)

theorem track_read (seq : V → V → Bool) (m : St K V) (hi : Inv m) (r : Read K) :
    Track seq r (read m r).1 (read m r).2.1 (read m r).2.2 := by
  refine ⟨?_, fun _ => facts_read seq m hi r⟩
  intro d hd
  have hl := (read_props m r).2.2.2.1
  cases r with
  | get k | has k =>
    simp only [read] at hd ⊢
    split at hd
    · rename_i s m' heq
      simp at hd; subst hd
      have h1 := keySource_some m k s (by rw [heq])
      have hi' := keySource_inv m hi k
      rw [heq] at h1 hi'
      exact ⟨hi'.ksA k s h1, Nat.le_refl _⟩
    · rename_i m' heq
      simp at hd; subst hd
      have hi' := keySource_inv m hi k
      rw [heq] at hi'
      exact ⟨hi'.verA, Nat.le_refl _⟩
  | keys => simp only [read] at hd ⊢; simp at hd; subst hd; exact ⟨hi.verA, Nat.le_refl _⟩
  | size => simp only [read] at hd ⊢; simp at hd; subst hd; exact ⟨hi.sizeA, Nat.le_refl _⟩
  | values =>
    simp only [read] at hd ⊢
    have ⟨_, hv, _, hle, _⟩ := ensureKeys_props m (akeys m.data)
    have hi' := ensureKeys_inv m hi (akeys m.data)
    rcases List.mem_cons.mp hd with e | hd
    · subst e
      exact ⟨Nat.lt_of_lt_of_le hi.verA hle.1, (hle.2 _ hi.verA).1⟩
    · obtain ⟨⟨k, s⟩, hm, e⟩ := List.mem_map.mp hd
      subst e
      exact ⟨hi'.ksA k s (alookup_of_mem hi'.ksNodup hm), Nat.le_refl _⟩

theorem track_step {seq : V → V → Bool} (htr : ∀ a b c, seq a b → seq b c → seq a c)
    (m : St K V) (hi : Inv m) (o : Op K V) (r : Read K) (x : Res K V) (D : List Dep)
    (ht : Track seq r x D m) : Track seq r x D (step seq m o) := by
  have hl := step_le seq m o
  refine ⟨ht.1.mono hl, fun hv' => ?_⟩
  have hv := Valid.back ht.1 hl hv'
  have hf := ht.2 hv
  cases o with
  | read r' =>
    have ⟨a, b, c, _, e⟩ := read_props m r'
    exact facts_mono seq r x D a b c e hf
  | write w => exact facts_write htr m hi w r x D hf hv hv'

theorem track_run {seq : V → V → Bool} (htr : ∀ a b c, seq a b → seq b c → seq a c)
    (m : St K V) (hi : Inv m) (ops : List (Op K V)) (r : Read K) (x : Res K V) (D : List Dep)
    (ht : Track seq r x D m) : Inv (run seq m ops) ∧ Track seq r x D (run seq m ops) := by
  induction ops generalizing m with
  | nil => exact ⟨hi, ht⟩
  | cons o os ih => exact ih _ (step_inv seq m hi o) (track_step htr m hi o r x D ht)

/-- **No lost change** (lib.reactivity.map.get-present, lib.reactivity.map.get-absent,
    lib.reactivity.map.keys, lib.reactivity.map.values, lib.reactivity.map.size,
    sec-reactive-builtins). A reaction reads a `SvelteMap` (any read `r`), and then any sequence
    of reads and writes runs. If none of the dependencies that the read recorded has a new
    version, so that the reaction is not notified, then the read made again now returns the
    same result, up to IsStrictlyEqual on values (`ResRel`). Equivalently, every write that
    changes what a reaction read notifies it. -/
theorem no_lost_change {seq : V → V → Bool} (htr : ∀ a b c, seq a b → seq b c → seq a c)
    (m : St K V) (hi : Inv m) (r : Read K) (ops : List (Op K V))
    (hv : Valid (run seq (read m r).2.2 ops).heap (read m r).2.1) :
    ResRel seq (read m r).1 (builtin r (run seq (read m r).2.2 ops).data) := by
  have ⟨hi', ht⟩ := track_run htr _ (read_inv m hi r) ops r _ _ (track_read seq m hi r)
  exact facts_res seq _ hi' r _ _ (ht.2 hv)

end SMap
end SvelteStdlib
