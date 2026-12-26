/-
  Annex D.1, package 04-state-08: the runs of the reads of a state proxy.

  * `Reads`: a run that completes and performs no Set, with the sources that it reads with a Get.
  * `Seen`: the memory after a read that found or created the source of a property (step 4 of sec-stateproxyget, step 4.a of
    sec-stateproxyhas).
  * `get_reads`, `has_reads`, `has_untracked`, `desc_reads`, `keys_run`: what each internal method returns and reads.

  Clause references: sec-stateproxyget, sec-stateproxyhas, sec-stateproxygetownproperty, sec-stateproxyownkeys, sec-get,
  sec-istrackedownproperty.
-/
import SvelteReactivity.Pkg04State08Runs

namespace SvelteReactivity.Pkg04State08

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.StateExt.Rows46Gap (srcOf_mem srcOf_lt)
open SvelteReactivity.Pkg04State06 (bind_ok bind_err Mono mono_changes changes_or_same srcOf_append srcOf_append_some addSrc_at)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {eq : Nat → SV P → SV P → Bool}

/-- The run of `m` from `h` and `σ` completes with `a` and `h'`, changes no source, and reads the sources `l` with a Get. -/
def Reads (eq : Nat → SV P → SV P → Bool) {α : Type} (m : M P α) (h : H P) (σ : Nat → SV P) (a : α) (h' : H P) (l : List Nat) : Prop :=
  ∃ A, (m h).exec eq σ = (.ok a h', A, σ) ∧ Prg.Act.tracked A = l ∧ Prg.Act.written A = []

namespace Reads
variable {α β : Type} {m : M P α} {f : α → M P β} {h h1 h2 : H P} {σ : Nat → SV P} {a : α} {b : β} {l l' : List Nat}

theorem ret (hm : m h = .ret (.ok a h1)) (σ : Nat → SV P) : Reads eq m h σ a h1 [] := ⟨[], by rw [hm]; rfl, rfl, rfl⟩

theorem peek (s : Nat) (h : H P) (σ : Nat → SV P) : Reads eq (M.peekS s) h σ (cur h σ s) h [] := ⟨[.peek s], rfl, rfl, rfl⟩

theorem bind (h1' : Reads eq m h σ a h1 l) (h2' : Reads eq (f a) h1 σ b h2 l') : Reads eq (M.bind m f) h σ b h2 (l ++ l') := by
  obtain ⟨A, e1, t1, w1⟩ := h1'
  obtain ⟨B, e2, t2, w2⟩ := h2'
  exact ⟨A ++ B, by rw [bind_ok e1, e2], by rw [tracked_append, t1, t2], by rw [written_append, w1, w2]; rfl⟩

theorem get {s : Nat} {h : H P} (σ : Nat → SV P) (hu : h.untrack = false) (ho : s ∉ h.owned) : Reads eq (M.getS s) h σ (cur h σ s) h [s] := by
  refine ⟨[.get s], ?_, rfl, rfl⟩
  simp [M.getS, hu, ho, Prg.exec, cur]

/-- A Get in any run: the source is read with a Get, or with a look (step 1 of sec-get). -/
theorem getAny (s : Nat) (h : H P) (σ : Nat → SV P) : ∃ l, Reads eq (M.getS s) h σ (cur h σ s) h l := by
  by_cases hc : h.untrack = true ∨ s ∈ h.owned
  · exact ⟨[], [.peek s], by simp [M.getS, hc, Prg.exec, cur], rfl, rfl⟩
  · exact ⟨[s], [.get s], by simp [M.getS, hc, Prg.exec, cur], rfl, rfl⟩

theorem does (hr : Reads eq m h σ a h1 l) (W : Nat → Prop) : Does eq m h σ a h1 σ W := by
  obtain ⟨A, e, _, w⟩ := hr; exact ⟨A, e, fun x hx => by rw [w] at hx; cases hx⟩

theorem value (hr : Reads eq m h σ a h1 l) : ((m h).exec eq σ).1 = .ok a h1 := by obtain ⟨A, e, _⟩ := hr; rw [e]

end Reads

theorem prg_assoc {S α β γ : Type} (f : α → Prg S β) (g : β → Prg S γ) : ∀ p : Prg S α, (p.bind f).bind g = p.bind (fun a => (f a).bind g)
  | .ret _ => rfl
  | .get s k => congrArg (Prg.get s) (funext fun v => prg_assoc f g (k v))
  | .peek s k => congrArg (Prg.peek s) (funext fun v => prg_assoc f g (k v))
  | .set s w k => congrArg (Prg.set s w) (prg_assoc f g k)

theorem bind_assoc {α β γ : Type} (m : M P α) (f : α → M P β) (g : β → M P γ) (h : H P) :
    M.bind (M.bind m f) g h = M.bind m (fun a => M.bind (f a) g) h := by
  unfold M.bind
  rw [prg_assoc]
  congr 1
  funext r
  cases r <;> rfl

/-! ### The source of a property that is read -/

/-- A run, outside `untrack`, that did not create the proxy `r`: it owns none of its sources (sec-reactivity-owned-sources). -/
structure Watch (h : H P) (r : PR P) : Prop where
  untrack : h.untrack = false
  born : ownAs h r.born = false
  srcs : ∀ ks ∈ r.sources, ks.2 ∉ h.owned
  ver : r.version ∉ h.owned

/-- The memory after the source `s` of the key `k` was found or created. -/
structure Seen (E : Env P) (h : H P) (σ : Nat → SV P) (i : Nat) (r : PR P) (k : PKey) (s : Nat) (h' : H P) : Prop where
  rec_ : prxAt h' i = some { r with sources := addKey r.sources k s }
  src : (srcOf r.sources k = some s ∧ h' = h) ∨ (srcOf r.sources k = none ∧ h.nsrc ≤ s)
  others : ∀ j r', j ≠ i → prxAt h j = some r' → prxAt h' j = some r'
  objs : h'.objs = h.objs
  rx : h'.rx = h.rx
  untrack : h'.untrack = h.untrack
  run : h'.run = h.run
  nsrc : h.nsrc ≤ h'.nsrc
  cur : ∀ x, x < h.nsrc → cur h' σ x = cur h σ x
  own : ownAs h r.born = false → srcOf r.sources k = none → s ∉ h'.owned
  val : srcOf r.sources k = none → (Pkg04State05.cur h' σ s = .missing ↔ tHas E h.objs r.target k = false)
  first : srcOf r.sources k = none → ∀ v e c, tGop E h.objs r.target k = some (.data v true e c) → ∃ pv, Pkg04State05.cur h' σ s = .js pv ∧ (¬ Proxyable E h v → pv = v)

theorem Seen.srcOf {h h' : H P} {σ : Nat → SV P} {i : Nat} {r : PR P} {k : PKey} {s : Nat} (hs : Seen E h σ i r k s h') : srcOf (addKey r.sources k s) k = some s := by
  rcases hs.src with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [addKey_some h1]; exact h1
  · rw [addKey_none h1]; exact srcOf_append h1

theorem Seen.refl {h : H P} {σ : Nat → SV P} {i : Nat} {r : PR P} {k : PKey} {s : Nat} (hr : prxAt h i = some r) (hs : StateExt.srcOf r.sources k = some s) : Seen E h σ i r k s h :=
  ⟨by rw [addKey_some hs]; exact hr, .inl ⟨hs, rfl⟩, fun _ _ _ h => h, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl,
    fun _ hn => (by rw [hs] at hn; cases hn), fun hn => (by rw [hs] at hn; cases hn), fun hn => (by rw [hs] at hn; cases hn)⟩

theorem Seen.watched {h h' : H P} {σ : Nat → SV P} {i : Nat} {r : PR P} {k : PKey} {s : Nat} (hs : Seen E h σ i r k s h') (hw : Watch h r) :
    h'.untrack = false ∧ s ∉ h'.owned := by
  refine ⟨hs.untrack.trans hw.untrack, ?_⟩
  rcases hs.src with ⟨h1, h2⟩ | ⟨h1, _⟩
  · rw [h2]; exact hw.srcs _ (srcOf_mem _ _ _ h1)
  · exact hs.own hw.born h1

/-- The data property of the target that `tracked` finds. -/
theorem tracked_data {os : List (HObj P)} {t : XJ P} {k : PKey} (h : tracked E os t k = true) : ∃ v e c, tGop E os t k = some (.data v true e c) := by
  unfold tracked at h
  split at h
  · rename_i v e c hd; exact ⟨v, e, c, hd⟩
  · cases h

/-- Step 4.a of sec-stateproxyget and step 4.a of sec-stateproxyhas: the initial value and the new source. -/
theorem first_seen (hT : TLaws E.T) {h : H P} {σ : Nat → SV P} (hf : Fresh h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey}
    (hs : srcOf r.sources k = none) (hk : tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true) :
    ∃ s h', M.bind (initial E r.born r.target k (tHas E h.objs r.target k)) (fun init => createProp i k init) h = .ret (.ok s h') ∧ Seen E h σ i r k s h' := by
  by_cases hh : tHas E h.objs r.target k = true
  · obtain ⟨v, e, c, hd⟩ := tracked_data (hk.resolve_left (by rw [hh]; exact Bool.noConfusion))
    have hg : tGet E r.target k r.target h = .ret (.ok v h) := by simp only [tGet, hd]; rfl
    obtain ⟨pv, h1, e1, ht⟩ := proxifyO_took (E := E) (ownAs h r.born) v h
    have hf1 : Fresh h1 σ := by
      have := fresh_proxifyO E (ownAs h r.born) v (fun _ _ _ => true) σ h hf
      rw [e1] at this; exact this
    obtain ⟨h2, e2, hm⟩ := createProp_made (P := P) k (.js pv) (ht.prx i r hr)
    have hown : ownAs h1 r.born = ownAs h r.born := by simp only [ownAs, inReaction, ht.rx, ht.run]
    refine ⟨h1.nsrc, h2, ?_, ⟨by rw [addKey_none hs]; exact hm.rec_, .inr ⟨hs, ht.nsrc⟩, fun j r' hj hr' => by rw [hm.others j hj]; exact ht.prx j r' hr',
      hm.objs.trans ht.objs, hm.rx.trans ht.rx, hm.untrack.trans ht.untrack, hm.run.trans ht.run, by rw [hm.nsrc]; exact Nat.le_succ_of_le ht.nsrc,
      fun x hx => (hm.cur σ (Nat.lt_of_lt_of_le hx ht.nsrc)).trans (ht.cur σ hx), fun ho _ => ?_, fun _ => ?_, fun _ v' e' c' hd' => ?_⟩⟩
    · simp only [initial, hh, ite_true, M.bind_eq, M.pure_eq, M.bind, hg, Prg.bind, e1, M.pure]
      exact e2
    · rw [hm.owned, hown, ho]
      exact fun h3 => Nat.lt_irrefl _ (hf1.owned _ h3)
    · rw [hm.new hf1, hh]; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · rw [hd] at hd'; cases hd'
      exact ⟨pv, hm.new hf1, ht.kept⟩
  · have hh' : tHas E h.objs r.target k = false := by simpa using hh
    obtain ⟨h2, e2, hm⟩ := createProp_made (P := P) k .missing hr
    refine ⟨h.nsrc, h2, ?_, ⟨by rw [addKey_none hs]; exact hm.rec_, .inr ⟨hs, Nat.le_refl _⟩, fun j r' hj hr' => by rw [hm.others j hj]; exact hr',
      hm.objs, hm.rx, hm.untrack, hm.run, by rw [hm.nsrc]; exact Nat.le_succ _, fun x hx => hm.cur σ hx, fun ho _ => ?_, fun _ => ?_, fun _ v' e' c' hd' => ?_⟩⟩
    · simp only [initial, hh', Bool.false_eq_true, ite_false, M.pure_eq, M.bind, Prg.bind, M.pure]
      exact e2
    · rw [hm.owned, ho]
      exact fun h3 => Nat.lt_irrefl _ (hf.owned _ h3)
    · rw [hm.new hf, hh']; simp
    · rw [tHas_of_gop E hT h _ _ _ hd'] at hh'; cases hh'

/-! ### Get -/

/-- **StateProxyGet of a property that is read through a source** (sec-stateproxyget): the property has a source, or the
  target has it as an own writable data property, or no object has it. In a run that did not create the proxy the read
  performs exactly one Get, of the source of that property. -/
theorem get_reads (hT : TLaws E.T) {h : H P} {σ : Nat → SV P} (hf : Fresh h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey}
    (hk : (srcOf r.sources k).isSome = true ∨ tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true) :
    ∃ s h' l, Seen E h σ i r k s h' ∧ Reads eq (pget E i k) h σ (decode (cur h' σ s)) h' l ∧ (Watch h r → l = [s]) := by
  have fin : ∀ {s h'}, Seen E h σ i r k s h' → ∃ l, Reads eq (M.bind (M.getS s) (fun v => M.pure (decode v))) h' σ (decode (cur h' σ s)) h' l ∧ (Watch h r → l = [s]) := by
    intro s h' hs
    by_cases hw : Watch h r
    · obtain ⟨a, b⟩ := hs.watched hw
      exact ⟨[s] ++ [], .bind (.get σ a b) (.ret rfl σ), fun _ => rfl⟩
    · obtain ⟨l, hl⟩ := Reads.getAny (eq := eq) s h' σ
      exact ⟨l ++ [], .bind hl (.ret rfl σ), fun h => absurd h hw⟩
  cases hs : srcOf r.sources k with
  | some s =>
    obtain ⟨l, a, b⟩ := fin (.refl hr hs)
    refine ⟨s, h, l, .refl hr hs, ?_, b⟩
    obtain ⟨A, e, c⟩ := a
    exact ⟨A, by simp only [pget, hr, hs]; exact e, c⟩
  | none =>
    have hk : tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true := by simpa [hs] using hk
    obtain ⟨s, h', e1, h1⟩ := first_seen (E := E) hT hf hr hs hk
    have hc : (!(tHas E h.objs r.target k) || tracked E h.objs r.target k) = true := by rcases hk with h | h <;> simp [h]
    obtain ⟨l, a, b⟩ := fin h1
    refine ⟨s, h', l, h1, ?_, b⟩
    obtain ⟨A, e, c⟩ := a
    refine ⟨A, ?_, c⟩
    rw [← e]
    have : pget E i k h = M.bind (M.bind (initial E r.born r.target k (tHas E h.objs r.target k)) (fun init => createProp i k init))
        (fun s => M.bind (M.getS s) (fun v => M.pure (decode v))) h := by
      rw [bind_assoc]
      simp only [pget, hr, hs, hc, ite_true]
    rw [this]
    unfold M.bind at e1 ⊢
    rw [e1]; rfl

/-! ### `in` -/

/-- **StateProxyHas of a property that is read through a source, in a reaction** (sec-stateproxyhas): one Get, of the source of
  that property, and the answer is whether its value is `~missing~`. -/
theorem has_reads (hT : TLaws E.T) {h : H P} {σ : Nat → SV P} (hf : Fresh h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey}
    (hk : (srcOf r.sources k).isSome = true ∨ (h.rx.isSome = true ∧ (tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true))) :
    ∃ s h' l, Seen E h σ i r k s h' ∧ Reads eq (phas E i k) h σ (decide (cur h' σ s ≠ .missing)) h' l ∧ (Watch h r → l = [s]) := by
  have fin : ∀ {s h'} (has : Bool), Seen E h σ i r k s h' → (cur h' σ s ≠ .missing → has = true) →
      ∃ l, Reads eq (M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else has))) h' σ (decide (cur h' σ s ≠ .missing)) h' l ∧ (Watch h r → l = [s]) := by
    intro s h' has hs hh
    have e : (if cur h' σ s = .missing then false else has) = decide (cur h' σ s ≠ .missing) := by
      by_cases hm : cur h' σ s = .missing
      · simp [hm]
      · simp [hm, hh hm]
    rw [← e]
    by_cases hw : Watch h r
    · obtain ⟨a, b⟩ := hs.watched hw
      exact ⟨[s] ++ [], .bind (.get σ a b) (.ret rfl σ), fun _ => rfl⟩
    · obtain ⟨l, hl⟩ := Reads.getAny (eq := eq) s h' σ
      exact ⟨l ++ [], .bind hl (.ret rfl σ), fun h => absurd h hw⟩
  cases hs : srcOf r.sources k with
  | some s =>
    obtain ⟨l, a, b⟩ := fin (decide (cur h σ s ≠ .missing) || tHas E h.objs r.target k) (.refl hr hs) (fun hh => by simp [hh])
    refine ⟨s, h, l, .refl hr hs, ?_, b⟩
    have : Reads eq (M.bind (M.bind (M.peekS s) (fun v => M.pure (decide (v ≠ .missing) || tHas E h.objs r.target k)))
        (fun has => M.bind (M.pure s) (fun s => M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else has))))) h σ
        (decide (cur h σ s ≠ .missing)) h (([] ++ []) ++ ([] ++ l)) := .bind (.bind (.peek s h σ) (.ret rfl σ)) (.bind (.ret rfl σ) a)
    obtain ⟨A, e, c⟩ := this
    exact ⟨A, by rw [← e]; simp only [phas, hr, hs, Option.isSome_some, Bool.true_or, ite_true], by simpa using c⟩
  | none =>
    have hk : h.rx.isSome = true ∧ (tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true) := by simpa [hs] using hk
    obtain ⟨s, h', e1, h1⟩ := first_seen (E := E) hT hf hr hs hk.2
    have hc : (inReaction h && (!(tHas E h.objs r.target k) || tracked E h.objs r.target k)) = true := by
      unfold inReaction; rcases hk with ⟨h0, h | h⟩ <;> simp [h, h0]
    obtain ⟨l, a, b⟩ := fin (tHas E h.objs r.target k) h1 (fun hh => by
      cases hb : tHas E h.objs r.target k
      · exact absurd ((h1.val hs).2 hb) hh
      · rfl)
    refine ⟨s, h', l, h1, ?_, b⟩
    have : Reads eq (M.bind (M.pure (tHas E h.objs r.target k)) (fun has => M.bind (M.bind (initial E r.born r.target k (tHas E h.objs r.target k)) (fun init => createProp i k init))
        (fun s => M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else (tHas E h.objs r.target k)))))) h σ (decide (cur h' σ s ≠ .missing)) h' ([] ++ ([] ++ l)) :=
      .bind (.ret rfl σ) (.bind (.ret e1 σ) a)
    obtain ⟨A, e, c⟩ := this
    refine ⟨A, ?_, by simpa using c⟩
    rw [← e]
    simp only [phas, hr, hs, Option.isSome_none, Bool.false_or, M.bind, M.pure, Prg.bind, hc, ite_true]

/-- **StateProxyHas of a property that is not tracked** (sec-stateproxyhas): an accessor or a non-writable property of the target, or
  an inherited one, without a source; and any property without a source outside reactions. The answer is that of the target, and
  nothing is read. -/
theorem has_untracked {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} (hs : srcOf r.sources k = none)
    (hk : h.rx = none ∨ (tHas E h.objs r.target k = true ∧ tracked E h.objs r.target k = false)) (σ : Nat → SV P) :
    Reads eq (phas E i k) h σ (tHas E h.objs r.target k) h [] := by
  have hc : (inReaction h && (!(tHas E h.objs r.target k) || tracked E h.objs r.target k)) = false := by
    unfold inReaction; rcases hk with h | ⟨h, h'⟩ <;> simp [h, *]
  refine .ret ?_ σ
  simp only [phas, hr, hs, Option.isSome_none, Bool.false_or, M.bind, M.pure, Prg.bind, hc, Bool.false_eq_true, ite_false]

/-! ### Property descriptors -/

theorem pgop_eq (i : Nat) (k : PKey) : pgop E i k = gopX E false i k := by
  funext h
  unfold pgop gopX descOf
  simp only [M.bind_eq, M.pure_eq]
  congr 1
  funext _
  congr 1
  funext h1
  cases hr : prxAt h1 i with
  | none => rfl
  | some r =>
    simp only [Bool.not_false, Bool.true_and]
    cases hs : srcOf r.sources k with
    | none => rfl
    | some s =>
      funext h2
      dsimp only
      rw [bind_assoc]
      congr 1
      funext v
      cases v <;> first | rfl | (cases tGop E h1.objs r.target k with
        | none => rfl
        | some d => cases d <;> rfl)

/-- **StateProxyGetOwnProperty of a property that the target does not have, and that has a source** (sec-stateproxygetownproperty). -/
theorem desc_reads (hI : E.inv = ecma E.O) {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} {s : Nat} (hs : srcOf r.sources k = some s)
    (hd : tGop E h.objs r.target k = none) (hx : tExt E r.target = true) (σ : Nat → SV P) :
    ∃ l, Reads eq (pgop E i k) h σ (if cur h σ s = .missing then none else some (.data (decode (cur h σ s)) true true true)) h l := by
  obtain ⟨l1, h1⟩ := Reads.getAny (eq := eq) s h σ
  have hhas : ∃ b l, Reads eq (phas E i k) h σ b h l := by
    have := (Reads.bind (h1 := h) (f := fun has => M.bind (M.pure s) (fun s => M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else has))))
      (.bind (f := fun v => M.pure (decide (v ≠ .missing) || tHas E h.objs r.target k)) (.peek s h σ) (.ret rfl σ)) (.bind (.ret rfl σ) (.bind h1 (.ret rfl σ))))
    obtain ⟨A, e, c⟩ := this
    exact ⟨_, _, A, by rw [← e]; simp only [phas, hr, hs, Option.isSome_some, Bool.true_or, ite_true], c⟩
  obtain ⟨b, l2, h2⟩ := hhas
  have hv : E.inv.gop true none (if cur h σ s = .missing then none else some (.data (decode (cur h σ s)) true true true)) = true := by
    rw [hI]; split <;> simp [ecma, compatible, conf]
  refine ⟨l2 ++ ([] ++ ((l1 ++ []) ++ [])), ?_⟩
  rw [pgop_eq]
  unfold gopX
  refine .bind h2 (.bind (.ret rfl σ) ?_)
  simp only [hr]
  refine .bind (h1 := h) (a := if cur h σ s = .missing then none else some (.data (decode (cur h σ s)) true true true)) ?_ ?_
  · simp only [descOf, hs, hd]
    exact .bind h1 (.ret rfl σ)
  · simp only [Bool.not_false, Bool.true_and, hd, hx, hv, ite_true]
    exact .ret rfl σ

/-! ### The keys -/

/-- Whether the target key `k` has not been deleted (step 3.a of sec-stateproxyownkeys). -/
def kept (h : H P) (σ : Nat → SV P) (r : PR P) (k : PKey) : Bool :=
  match srcOf r.sources k with
  | none => true
  | some s => decide (cur h σ s ≠ .missing)

/-- Whether an entry of [[Sources]] is a property that the target does not have (step 4.a of sec-stateproxyownkeys). -/
def extra (E : Env P) (h : H P) (σ : Nat → SV P) (r : PR P) (ks : PKey × Nat) : Bool :=
  decide (cur h σ ks.2 ≠ .missing) && (tGop E h.objs r.target ks.1).isNone

/-- The keys of a state proxy in the memory `h` with the values `σ`: those of its target that have not been deleted, in the
  order of the target, and then those that were added through the proxy. -/
def keysNow (E : Env P) (h : H P) (σ : Nat → SV P) (r : PR P) : List PKey :=
  (tKeys E h.objs r.target).filter (kept h σ r) ++ (r.sources.filter (extra E h σ r)).map (·.1)

theorem presentKeys_reads (r : PR P) (h0 h : H P) (σ : Nat → SV P) : ∀ ks, Reads eq (presentKeys r h0 ks) h σ (ks.filter (kept h σ r)) h []
  | [] => .ret rfl σ
  | k :: ks => by
    have ih := presentKeys_reads r h0 h σ ks
    unfold presentKeys
    simp only [M.bind_eq, M.pure_eq]
    rw [List.filter_cons]
    cases hs : srcOf r.sources k with
    | none =>
      have hq : kept h σ r k = true := by simp only [kept, hs]
      rw [hq]
      exact .bind (l := []) (.ret rfl σ) (.bind (l := []) ih (.ret rfl σ))
    | some s =>
      have hq : kept h σ r k = decide (cur h σ s ≠ .missing) := by simp only [kept, hs]
      rw [hq]
      exact .bind (l := []) (.peek s h σ) (.bind (l := []) (.ret rfl σ) (.bind (l := []) ih (.ret rfl σ)))

theorem addedKeys_reads (h : H P) (σ : Nat → SV P) (r : PR P) : ∀ l, Reads eq (addedKeys E h r.target l) h σ ((l.filter (extra E h σ r)).map (·.1)) h []
  | [] => .ret rfl σ
  | (k, s) :: l => by
    have ih := addedKeys_reads h σ r l
    unfold addedKeys
    simp only [M.bind_eq, M.pure_eq]
    have := Reads.bind (.peek s h σ) (f := fun v => M.bind (addedKeys E h r.target l) (fun rest =>
      M.pure (if v ≠ .missing ∧ (tGop E h.objs r.target k).isNone then k :: rest else rest))) (.bind ih (.ret rfl σ))
    have e : ((List.filter (extra E h σ r) ((k, s) :: l)).map (·.1)) = if cur h σ s ≠ .missing ∧ (tGop E h.objs r.target k).isNone = true then k :: (l.filter (extra E h σ r)).map (·.1) else (l.filter (extra E h σ r)).map (·.1) := by
      rw [List.filter_cons]
      unfold extra
      by_cases h1 : cur h σ s = .missing <;> by_cases h2 : (tGop E h.objs r.target k).isNone = true <;> simp [h1, h2]
    rw [e]
    exact this

/-- **StateProxyOwnKeys** (sec-stateproxyownkeys): the keys, in the order of the algorithm, when they satisfy the invariant of
  [[OwnPropertyKeys]], and a `TypeError` when they do not. The only Get is that of [[Version]]. -/
theorem keys_run (fz : Bool) {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) (σ : Nat → SV P) :
    ∃ A, (keysX E fz i h).exec eq σ = (if E.inv.keys (!fz && tExt E r.target) (tDescs E h.objs r.target) (keysNow E h σ r) = true then .ok (keysNow E h σ r) h
        else .err .typeError h, A, σ) ∧ (Watch h r → Prg.Act.tracked A = [r.version]) ∧ Prg.Act.written A = [] := by
  have hv : ∃ l, Reads eq (M.getS r.version) h σ (cur h σ r.version) h l ∧ (Watch h r → l = [r.version]) := by
    by_cases hw : Watch h r
    · exact ⟨_, .get σ hw.untrack hw.ver, fun _ => rfl⟩
    · obtain ⟨l, hl⟩ := Reads.getAny (eq := eq) r.version h σ
      exact ⟨l, hl, fun h => absurd h hw⟩
  obtain ⟨l, ⟨A1, e1, t1, w1⟩, hl⟩ := hv
  obtain ⟨A2, e2, t2, w2⟩ := presentKeys_reads (eq := eq) r h h σ (tKeys E h.objs r.target)
  obtain ⟨A3, e3, t3, w3⟩ := addedKeys_reads (E := E) (eq := eq) h σ r r.sources
  unfold keysX
  simp only [hr]
  rw [bind_ok e1, bind_ok e2, bind_ok e3]
  show ∃ A, ((if E.inv.keys (!fz && tExt E r.target) (tDescs E h.objs r.target) (keysNow E h σ r) = true then M.pure (keysNow E h σ r) else M.throw .typeError) h : Prg _ _).exec eq σ |> fun x => (x.1, A1 ++ (A2 ++ (A3 ++ x.2.1)), x.2.2) = _ ∧ _
  split
  · exact ⟨_, rfl, fun hw => by simp [tracked_append, t1, t2, t3, hl hw, M.pure, Prg.exec, Prg.Act.tracked],
      by simp [written_append, w1, w2, w3, M.pure, Prg.exec, Prg.Act.written]⟩
  · exact ⟨_, rfl, fun hw => by simp [tracked_append, t1, t2, t3, hl hw, M.throw, Prg.exec, Prg.Act.tracked],
      by simp [written_append, w1, w2, w3, M.throw, Prg.exec, Prg.Act.written]⟩

theorem pownKeys_eq (i : Nat) : pownKeys E i = keysX E false i := by
  funext h
  unfold pownKeys keysX
  cases prxAt h i with
  | none => rfl
  | some r => simp only [Bool.not_false, Bool.true_and]; rfl

end SvelteReactivity.Pkg04State08
