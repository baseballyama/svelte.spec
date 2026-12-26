/-
  Annex D.1, package 04-state-09: `sort` with a comparison that reads state (req state.array.methods).

  `run_sim` covers the comparisons that answer for a state proxy as for its target (`CmpOk`), which `(a, b) => a.k - b.k` does not: a property of a state proxy may have another value than that of its target.

  * `sort_known`: `sort` with any comparison that only reads, and answers for the values of the state proxy as `le` does for the elements that they stand for.
  * `sort_key`: `sort((a, b) => f(a.k, b.k))` for elements that are state proxies, or that become state proxies when `sort` reads them for the first time; `sort_key_reruns`.

  Clause references: sec-state-proxy-arrays, sec-stateproxyget; ECMA-262 23.1.3.30.
-/
import SvelteReactivity.Pkg04State09Reqs

namespace SvelteReactivity.Pkg04State09

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State08
open SvelteReactivity.Pkg04State05 (cur MayWrite mayWrite_of)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {eq : Nat → SV P → SV P → Bool}

/-! ### Any comparison that only reads -/

/-- After the memory `h0`, while the sources hold `σ`, the comparison `cmp` completes, writes nothing, keeps the contents and what is known (`K`) of the values, and answers for values of which `K` is known as `le` does. -/
def Answers (E : Env P) (eq : Nat → SV P → SV P → Bool) (i : Nat) (σ : Nat → SV P) (A : Arr (XJ P)) (h0 : H P) (K : H P → XJ P → XJ P → Prop) (cmp : XJ P → XJ P → M P Bool) (le : XJ P → XJ P → Bool) : Prop :=
  ∀ h a b a' b', Later h0 h → Holding E i h σ A → K h a a' → K h b b' →
    ∃ h' l, Reads eq (cmp a b) h σ (le a' b') h' l ∧ Later h h' ∧ Holding E i h' σ A ∧ ∀ c c', K h c c' → K h' c c'

section known
variable {i : Nat} {σ : Nat → SV P} {A : Arr (XJ P)} {h0 : H P} {K : H P → XJ P → XJ P → Prop} {o : XJ P} {cmp : XJ P → XJ P → M P Bool} {le : XJ P → XJ P → Bool}

theorem insertM_known (hC : Answers E eq i σ A h0 K cmp le) {x y : XJ P} : ∀ {l l' : List (XJ P)} {h : H P}, Later h0 h → Holding E i h σ A → K h x y → LR (K h) l l' →
    ∃ r h' lg, Reads eq (insertM (proxyOps E o cmp) x l) h σ r h' lg ∧ Later h h' ∧ Holding E i h' σ A ∧ LR (K h') r (ins le y l') ∧ ∀ c c', K h c c' → K h' c c'
  | [], [], h, _, hS, hx, _ => ⟨[x], h, [], .ret rfl σ, .refl h, hS, ⟨hx, trivial⟩, fun _ _ h => h⟩
  | a :: l, b :: l', h, hl, hS, hx, hr => by
    obtain ⟨h1, l1, a1, a2, a3, a4⟩ := hC h x a y b hl hS hx hr.1
    cases hc : le y b with
    | true =>
      rw [hc] at a1
      refine ⟨x :: a :: l, h1, l1 ++ [], .bind a1 (.ret rfl σ), a2, a3, ?_, a4⟩
      simp only [ins, hc, ite_true]
      exact ⟨a4 _ _ hx, a4 _ _ hr.1, hr.2.imp a4⟩
    | false =>
      rw [hc] at a1
      obtain ⟨r, h2, l2, b1, b2, b3, b4, b5⟩ := insertM_known hC (hl.trans a2) a3 (a4 _ _ hx) (hr.2.imp a4)
      refine ⟨a :: r, h2, l1 ++ (l2 ++ []), .bind a1 (.bind b1 (.ret rfl σ)), a2.trans b2, b3, ?_, fun c c' h => b5 _ _ (a4 _ _ h)⟩
      simp only [ins, hc, Bool.false_eq_true, ite_false]
      exact ⟨b5 _ _ (a4 _ _ hr.1), b4⟩
  | [], _ :: _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, h => h.elim

theorem sortM_known (hC : Answers E eq i σ A h0 K cmp le) : ∀ {l l' : List (XJ P)} {h : H P}, Later h0 h → Holding E i h σ A → LR (K h) l l' →
    ∃ r h' lg, Reads eq (sortM (proxyOps E o cmp) l) h σ r h' lg ∧ Later h h' ∧ Holding E i h' σ A ∧ LR (K h') r (isort le l') ∧ ∀ c c', K h c c' → K h' c c'
  | [], [], h, _, hS, _ => ⟨[], h, [], .ret rfl σ, .refl h, hS, trivial, fun _ _ h => h⟩
  | a :: l, b :: l', h, hl, hS, hr => by
    obtain ⟨r, h1, l1, a1, a2, a3, a4, a5⟩ := sortM_known hC hl hS hr.2
    obtain ⟨r2, h2, l2, b1, b2, b3, b4, b5⟩ := insertM_known (o := o) hC (hl.trans a2) a3 (a5 _ _ hr.1) a4
    exact ⟨r2, h2, l1 ++ l2, .bind a1 b1, a2.trans b2, b3, b4, fun c c' h => b5 _ _ (a5 _ _ h)⟩
  | [], _ :: _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, h => h.elim

/-- **`sort` with a comparison that reads state** (req state.array.methods): `us` are the values that the first reads of the elements give. When the comparison answers for them as `le` does for the elements `A`, the call completes, its
  result is the state proxy, and the state proxy then holds what `sort` with `le` leaves in the ordinary array (`sort_eq`). -/
theorem sort_known (hB : Base E eq) (ho : proxyOf E o = some i) {h h1 : H P} (hS : Holding E i h σ A) {us : List (Option (XJ P))} {lg : List Nat} (hg : Reads eq (gets (proxyOps E o cmp) (List.range A.len)) h σ us h1 lg)
    (h1l : Later h h1) (h1S : Holding E i h1 σ A) (hu : LR (OptR (fun u v => Img E.O h1 u v ∧ (isU v = false → K h1 u v))) us ((List.range A.len).map A.el)) (hK : ∀ h u v, Later h1 h → K h u v → Img E.O h u v)
    (hC : Answers E eq i σ A h1 K cmp le) {b : Out (XJ P)} {A' : Arr (XJ P)} (hrun : sort (valOps le) A = some (b, A')) :
    ∃ h' σ', Runs eq (sort (proxyOps E o cmp)) h σ .self h' σ' ∧ b = .self ∧ Holding E i h' σ' A' ∧ Later h h' := by
  obtain ⟨r, R, hw⟩ := hS.rep
  obtain ⟨ls, ll, _, e1, _⟩ := len_read hB ho R
  -- the elements that are present
  have hp := hu.present
  have hsplit : ∀ {l l' : List (XJ P)}, LR (fun u v => Img E.O h1 u v ∧ (isU v = false → K h1 u v)) l l' →
      LR (K h1) (l.filter (fun x => !isU x)) (l'.filter (fun x => !isU x)) ∧ LR (Img E.O h1) (l.filter isU) (l'.filter isU) ∧ l.length = l'.length := by
    intro l
    induction l with
    | nil => intro l' h; cases l' with
      | nil => exact ⟨trivial, trivial, rfl⟩
      | cons => exact h.elim
    | cons u l ih => intro l' h; cases l' with
      | nil => exact h.elim
      | cons v l' =>
        obtain ⟨a1, a2, a3⟩ := ih h.2
        have hi := h.1.1.isU
        cases hv : isU v with
        | true => rw [hv] at hi; simp only [List.filter_cons, hi, hv, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, List.length_cons]; exact ⟨a1, ⟨h.1.1, a2⟩, by rw [a3]⟩
        | false => rw [hv] at hi; simp only [List.filter_cons, hi, hv, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, List.length_cons]; exact ⟨⟨h.1.2 hv, a1⟩, a2, by rw [a3]⟩
  obtain ⟨p1, p2, p3⟩ := hsplit hp
  obtain ⟨ys, h2, l2, s1, s2, s3, s4, _⟩ := sortM_known (o := o) hC (.refl h1) h1S p1
  have hys : LR (Img E.O h2) (ys ++ (us.filterMap _root_.id).filter isU) (isort le ((((List.range A.len).map A.el).filterMap _root_.id).filter (fun x => !isU x)) ++ (((List.range A.len).map A.el).filterMap _root_.id).filter isU) :=
    (s4.imp (fun u v h => hK h2 u v s2 h)).append (p2.imp (fun _ _ h => h.later s2))
  -- the writes
  have rest : Sim E eq i h2 (OutR E) (do setAll (proxyOps E o cmp) 0 (ys ++ (us.filterMap _root_.id).filter isU); each (proxyOps E o cmp).del (List.range' (us.filterMap _root_.id).length (A.len - (us.filterMap _root_.id).length)); pure .self)
      (do setAll (valOps le) 0 (isort le ((((List.range A.len).map A.el).filterMap _root_.id).filter (fun x => !isU x)) ++ (((List.range A.len).map A.el).filterMap _root_.id).filter isU)
          each (valOps le).del (List.range' (((List.range A.len).map A.el).filterMap _root_.id).length (A.len - (((List.range A.len).map A.el).filterMap _root_.id).length)); pure .self) := by
    rw [p3]
    exact .bind (setAll_sim hB ho 0 hys) (fun _ _ _ _ _ => .bind (each_sim (fun k => del_sim hB ho le cmp k) _) (fun _ _ _ _ _ => .pure (fun _ _ => trivial)))
  have hrun' : (do setAll (valOps le) 0 (isort le ((((List.range A.len).map A.el).filterMap _root_.id).filter (fun x => !isU x)) ++ (((List.range A.len).map A.el).filterMap _root_.id).filter isU)
                   each (valOps le).del (List.range' (((List.range A.len).map A.el).filterMap _root_.id).length (A.len - (((List.range A.len).map A.el).filterMap _root_.id).length)); pure .self : OM (XJ P) (Out (XJ P))) A = some (b, A') := by
    rw [← hrun]
    exact ((run_bind (q := (valOps le).len) rfl).trans ((run_bind (gets_run _ A)).trans (run_bind (sortM_run _ A)))).symm
  obtain ⟨a, h3, σ3, c1, c2, c3, c4⟩ := rest h2 σ A (.refl h2) s3 b A' hrun'
  have ha : a = .self ∧ b = .self := by
    have : b = .self := by
      have := hrun'
      rw [om_bind] at this
      split at this
      · rw [om_bind] at this
        split at this
        · cases this; rfl
        · cases this
      · cases this
    subst this
    cases a <;> first | exact ⟨rfl, rfl⟩ | exact c4.elim
  obtain ⟨rfl, rfl⟩ := ha
  exact ⟨h3, σ3, .bind (.of_reads e1) (.bind (.of_reads hg) (.bind (.of_reads s1) c1)), rfl, c2, h1l.trans (s2.trans c3)⟩

end known

/-! ### A comparison of a property of the elements -/

/-- The value `a` is a state proxy other than `i` whose property `k` is `v`: its source holds `v`, or it has none yet and the target has `v`, which is no plain object or array. -/
def KV (E : Env P) (σ : Nat → SV P) (i : Nat) (k : PKey) (h : H P) (a v : XJ P) : Prop :=
  ∃ j r, a = .prx j ∧ j ≠ i ∧ prxAt h j = some r ∧
    ((∃ s, srcOf r.sources k = some s ∧ cur h σ s = .js v) ∨ (srcOf r.sources k = none ∧ (∃ e c, tGop E h.objs r.target k = some (.data v true e c)) ∧ ¬ Proxyable E h v))

/-- The element `n` of the state proxy with the record `r` has the property `k` with the value `v`: it is such a state proxy, or nothing has read it yet and it is a plain object or an array with this data property. -/
def ElK (E : Env P) (σ : Nat → SV P) (i : Nat) (k : PKey) (h : H P) (r : PR P) (n : Nat) (v : XJ P) : Prop :=
  match srcOf r.sources (.idx n) with
  | some s => ∃ a, cur h σ s = .js a ∧ KV E σ i k h a v
  | none => ∃ t, tGop E h.objs r.target (.idx n) = some (.data t true true true) ∧
      (KV E σ i k h t v ∨ (Proxyable E h t ∧ (∃ e c, tGop E h.objs t k = some (.data v true e c)) ∧ ¬ Proxyable E h v))

section keyed
variable {i : Nat} {σ : Nat → SV P} {k : PKey}

theorem proxyable_objs {h h' : H P} (ho : h'.objs = h.objs) (w : XJ P) : Proxyable E h' w ↔ Proxyable E h w := by unfold Proxyable; rw [ho]

/-- What is known of a state proxy is kept by a read of a property of another one. -/
theorem KV.seen {h h' : H P} (hk : Ok E h σ) {j0 : Nat} {r0 : PR P} {k0 : PKey} {s0 : Nat} (hs : Seen E h σ j0 r0 k0 s0 h') {a v : XJ P} (hv : KV E σ i k h a v) (hne : ∀ j, a = .prx j → j ≠ j0) : KV E σ i k h' a v := by
  obtain ⟨j, r, rfl, h1, h2, h3⟩ := hv
  refine ⟨j, r, rfl, h1, hs.others j r (hne j rfl) h2, ?_⟩
  rcases h3 with ⟨s, h4, h5⟩ | ⟨h4, h5, h6⟩
  · exact .inl ⟨s, h4, by rw [hs.cur s (hk.src h2 h4)]; exact h5⟩
  · exact .inr ⟨h4, by rw [hs.objs]; exact h5, by rw [proxyable_objs hs.objs]; exact h6⟩

/-- A new state proxy has no source but that of `length`. -/
theorem proxifyO_bare (own : Bool) (v : XJ P) (h : H P) (hp : Proxyable E h v) {pv : XJ P} {h1 : H P} (e : proxifyO E own v h = .ret (.ok pv h1)) :
    ∃ r', prxAt h1 h.prx.length = some r' ∧ ∀ k, k ≠ .length → srcOf r'.sources k = none := by
  obtain ⟨hs, hk⟩ := hp
  have go : ∀ arr, mkProxyO E own v arr h = .ret (.ok pv h1) → ∃ r', prxAt h1 h.prx.length = some r' ∧ ∀ k, k ≠ .length → srcOf r'.sources k = none := by
    intro arr e
    cases arr
    · simp only [mkProxyO, M.bind_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, Bool.false_eq_true, ite_false] at e
      cases e
      exact ⟨_, by simp [prxAt]; rfl, fun k _ => rfl⟩
    · simp only [mkProxyO, M.bind_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, ite_true] at e
      cases e
      exact ⟨_, by simp [prxAt]; rfl, fun k hk => by simp [srcOf, Ne.symm hk]⟩
  rcases hk with hk | hk
  · refine go false ?_
    rw [← e]; simp [proxifyO, hs, hk, M.getH, M.bind, Prg.bind]
  · refine go true ?_
    rw [← e]; simp [proxifyO, hs, hk, M.getH, M.bind, Prg.bind]

/-- The first read of an element makes its value one with the property. -/
theorem first_key (hT : TLaws E.T) (hk' : k ≠ .length) {h h' : H P} (hk : Ok E h σ) {r : PR P} (hr : prxAt h i = some r) {n s : Nat} (hs : Read1 E h σ i r n s h') (hn : srcOf r.sources (.idx n) = none) {t v : XJ P}
    (hd : tGop E h.objs r.target (.idx n) = some (.data t true true true))
    (hK : KV E σ i k h t v ∨ (Proxyable E h t ∧ (∃ e c, tGop E h.objs t k = some (.data v true e c)) ∧ ¬ Proxyable E h v)) : ∃ pv, cur h' σ s = .js pv ∧ KV E σ i k h' pv v := by
  obtain ⟨pv, c1, w⟩ := hs.wrap hn t _ _ hd
  refine ⟨pv, c1, ?_⟩
  rcases hK with h1 | ⟨h1, h2, h3⟩
  · have hnp : ¬ Proxyable E h t := by obtain ⟨j, _, rfl, _⟩ := h1; exact fun h => absurd h.1 (by simp [isStateProxy])
    rw [w.kept hnp]
    refine h1.seen hk hs.seen (fun j hj => ?_)
    obtain ⟨j', _, h4, h5, _⟩ := h1; rw [hj] at h4; cases h4; exact h5
  · have hh : tHas E h.objs r.target (.idx n) = true := tHas_of_gop E hT h _ _ _ hd
    have he := hs.made hn
    have hg : tGet E r.target (.idx n) r.target h = .ret (.ok t h) := by simp only [tGet, hd]; rfl
    obtain ⟨pv', h1', e1, ht⟩ := proxifyO_took (E := E) (ownAs h r.born) t h
    obtain ⟨h2', e2, hm⟩ := createProp_made (P := P) (.idx n) (.js pv') (ht.prx i r hr)
    have : createProp i (.idx n) (.js pv') h1' = .ret (.ok s h') := by
      simp only [initial, hh, ite_true, M.bind_eq, M.pure_eq, M.bind, hg, Prg.bind, e1, M.pure] at he
      exact he
    rw [e2] at this
    injection this with this
    injection this with h4 h5
    subst h4 h5
    obtain ⟨r', b1, b2⟩ := proxifyO_bare _ _ _ h1 e1
    obtain ⟨b3, b4, r2, b5, b6, _⟩ := ht.made h1
    rw [b1] at b5; cases b5
    have hf1 : Fresh h1' σ := by
      have := fresh_proxifyO E (ownAs h r.born) t (fun _ _ _ => true) σ h hk.fresh
      rw [e1] at this; exact this
    have : pv = pv' := by have := hm.new hf1; rw [c1] at this; cases this; rfl
    subst this
    have hne : h.prx.length ≠ i := by rintro h9; rw [h9, hr] at b4; cases b4
    exact ⟨_, r', b3, hne, by rw [hm.others _ hne]; exact b1, .inr ⟨b2 k hk', by rw [hs.seen.objs, b6]; exact h2, by rw [proxyable_objs hs.seen.objs]; exact h3⟩⟩

/-- Every element that is present and not undefined has the property `k` with the value that `key` gives for it. -/
def Keyed (E : Env P) (σ : Nat → SV P) (i : Nat) (k : PKey) (A : Arr (XJ P)) (key : XJ P → XJ P) (h : H P) (r : PR P) : Prop := ∀ n v, A.el n = some v → isU v = false → ElK E σ i k h r n (key v)

variable {A : Arr (XJ P)} {key : XJ P → XJ P}

theorem KV.other {h h' : H P} (hk : Ok E h σ) {r0 : PR P} {k0 : PKey} {s0 : Nat} (hs : Seen E h σ i r0 k0 s0 h') {a v : XJ P} (hv : KV E σ i k h a v) : KV E σ i k h' a v :=
  hv.seen hk hs (fun j hj => by obtain ⟨j', _, h4, h5, _⟩ := hv; rw [hj] at h4; cases h4; exact h5)

theorem Keyed.read (hT : TLaws E.T) (hk' : k ≠ .length) {h h' : H P} (hk : Ok E h σ) {r : PR P} (R : RepR E h σ i r A) {n s : Nat} (hs : Read1 E h σ i r n s h') (hK : Keyed E σ i k A key h r) :
    Keyed E σ i k A key h' { r with sources := addKey r.sources (.idx n) s } ∧ ∀ v, A.el n = some v → isU v = false → ∃ pv, cur h' σ s = .js pv ∧ KV E σ i k h' pv (key v) := by
  have one : ∀ v, A.el n = some v → isU v = false → ∃ pv, cur h' σ s = .js pv ∧ KV E σ i k h' pv (key v) := by
    intro v hv hu
    have h1 := hK n v hv hu
    unfold ElK at h1
    cases hc : srcOf r.sources (.idx n) with
    | some s1 =>
      simp only [hc] at h1
      obtain ⟨a, h2, h3⟩ := h1
      have : s1 = s := by have := hs.seen.srcOf; rw [addKey_some hc, hc] at this; exact Option.some.inj this
      subst this
      exact ⟨a, by rw [hs.seen.cur _ (hk.src R.rec_ hc)]; exact h2, h3.other hk hs.seen⟩
    | none =>
      simp only [hc] at h1
      obtain ⟨t, h2, h3⟩ := h1
      exact first_key hT hk' hk R.rec_ hs hc h2 h3
  refine ⟨fun m v hv hu => ?_, one⟩
  by_cases hm : m = n
  · subst hm
    obtain ⟨pv, h1, h2⟩ := one v hv hu
    unfold ElK
    simp only [hs.seen.srcOf]
    exact ⟨pv, h1, h2⟩
  · have h1 := hK m v hv hu
    have hkey : (PKey.idx m) ≠ .idx n := fun h3 => hm (by cases h3; rfl)
    unfold ElK at h1 ⊢
    simp only [addKey_ne hkey]
    cases hc : srcOf r.sources (.idx m) with
    | some s1 =>
      simp only [hc] at h1 ⊢
      obtain ⟨a, h2, h3⟩ := h1
      exact ⟨a, by rw [hs.seen.cur _ (hk.src R.rec_ hc)]; exact h2, h3.other hk hs.seen⟩
    | none =>
      simp only [hc] at h1 ⊢
      obtain ⟨t, h2, h3⟩ := h1
      refine ⟨t, by rw [hs.seen.objs]; exact h2, h3.imp (fun h => h.other hk hs.seen) (fun ⟨h4, h5, h6⟩ => ⟨?_, ?_, ?_⟩)⟩
      · rw [proxyable_objs hs.seen.objs]; exact h4
      · rw [hs.seen.objs]; exact h5
      · rw [proxyable_objs hs.seen.objs]; exact h6

variable (hB : Base E eq) {o : XJ P} (ho : proxyOf E o = some i) {cmp : XJ P → XJ P → M P Bool}
include hB

/-- The reads of `sort`: the values that they give are state proxies with the property. -/
theorem gets_key (ho : proxyOf E o = some i) (hk' : k ≠ .length) : ∀ (ns : List Nat) {h : H P} {r : PR P}, Ok E h σ → RepR E h σ i r A → Keyed E σ i k A key h r →
    ∃ us h1 lg r1, Reads eq (gets (proxyOps E o cmp) ns) h σ us h1 lg ∧ Later h h1 ∧ Ok E h1 σ ∧ RepR E h1 σ i r1 A ∧ r1.version = r.version ∧ (∀ a v, KV E σ i k h a v → KV E σ i k h1 a v) ∧
      LR (OptR (fun u v => Img E.O h1 u v ∧ (isU v = false → KV E σ i k h1 u (key v)))) us (ns.map A.el)
  | [], h, r, hk, R, _ => ⟨[], h, [], r, .ret rfl σ, .refl h, hk, R, rfl, fun _ _ h => h, trivial⟩
  | n :: ns, h, r, hk, R, hK => by
    obtain ⟨h1, l1, r1, a1, a2, a3, a4, a5, a6⟩ := has_read hB ho hk R n
    have a7 : Keyed E σ i k A key h1 r1 ∧ ∀ a v, KV E σ i k h a v → KV E σ i k h1 a v := by
      rcases a6 with ⟨s, b1, rfl, _⟩ | ⟨_, rfl, rfl⟩
      · exact ⟨(hK.read hB.laws hk' hk R b1).1, fun _ _ h => h.other hk b1.seen⟩
      · exact ⟨hK, fun _ _ h => h⟩
    cases hv : A.el n with
    | none =>
      rw [hv] at a1
      obtain ⟨us, h2, l2, r2, c1, c2, c3, c4, c5, c6, c7⟩ := gets_key ho hk' ns a3 a4 a7.1
      exact ⟨none :: us, h2, l1 ++ (l2 ++ []), r2, .bind a1 (.bind c1 (.ret rfl σ)), a2.trans c2, c3, c4, c5.trans a5, fun a v h => c6 a v (a7.2 a v h), by
        rw [List.map_cons, hv]; exact ⟨trivial, c7⟩⟩
    | some v =>
      rw [hv] at a1
      obtain ⟨u, s, h2, l2, b1, b2, b3, b4, b5, _, b6, _, b7⟩ := get_read hB ho a3 a4 n
      obtain ⟨d1, d2⟩ := a7.1.read hB.laws hk' a3 a4 b4
      obtain ⟨us, h3, l3, r3, c1, c2, c3, c4, c5, c6, c7⟩ := gets_key ho hk' ns b3 b5 d1
      refine ⟨some u :: us, h3, l1 ++ (l2 ++ (l3 ++ [])), r3, .bind a1 (.bind b1 (.bind c1 (.ret rfl σ))), a2.trans (b2.trans c2), c3, c4, c5.trans a5, fun a v h => c6 a v ((a7.2 a v h).other a3 b4.seen), ?_⟩
      rw [List.map_cons, hv]
      refine ⟨⟨by rw [hv] at b6; exact b6.later c2, fun hu => ?_⟩, c7⟩
      obtain ⟨pv, e1, e2⟩ := d2 v hv hu
      have : u = pv := by rw [b7, e1]; rfl
      rw [this]; exact c6 _ _ e2

/-- The read of the property of such a value gives its value and keeps what is known. -/
theorem KV.read {h : H P} (hS : Holding E i h σ A) {a v : XJ P} (hv : KV E σ i k h a v) :
    ∃ h' l, Reads eq (vGet E a k) h σ v h' l ∧ Later h h' ∧ Holding E i h' σ A ∧ ∀ c w, KV E σ i k h c w → KV E σ i k h' c w := by
  obtain ⟨j, r, rfl, hij, hr, hv⟩ := hv
  have hk := hS.ok
  have ht : (srcOf r.sources k).isSome = true ∨ tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true := by
    rcases hv with ⟨s, h1, _⟩ | ⟨_, ⟨e, c, h1⟩, _⟩
    · exact .inl (by rw [h1]; rfl)
    · exact .inr (.inr (by simp [tracked, h1]))
  obtain ⟨s, h', l, a1, a2, _⟩ := get_reads (eq := eq) hB.laws hk.fresh hr ht
  have val : ∀ w, ((∃ s, srcOf r.sources k = some s ∧ cur h σ s = .js w) ∨ (srcOf r.sources k = none ∧ (∃ e c, tGop E h.objs r.target k = some (.data w true e c)) ∧ ¬ Proxyable E h w)) → cur h' σ s = .js w := by
    rintro w (⟨s1, h1, h2⟩ | ⟨h1, ⟨e, c, h2⟩, h3⟩)
    · rcases a1.src with ⟨h4, rfl⟩ | ⟨h4, _⟩
      · rw [h1] at h4; cases h4; exact h2
      · rw [h1] at h4; cases h4
    · obtain ⟨pv, h4, h5⟩ := a1.first h1 w e c h2; rw [h4, h5 h3]
  have a2' : Reads eq (vGet E (.prx j) k) h σ v h' l := by
    rw [vGet_eq (i := j) rfl]; have := val v hv; rw [this] at a2; exact a2
  obtain ⟨hl, hk2⟩ := (Runs.of_reads a2').later (vGet_fit hB _ _) hk a1.objs
  obtain ⟨r0, R, hw⟩ := hS.rep
  refine ⟨h', l, a2', hl, ⟨hk2, r0, R.other hk hl (a1.others i r0 (Ne.symm hij) R.rec_), hl.may hw⟩, fun c w hc => ?_⟩
  obtain ⟨j2, r2, rfl, h1, h2, h3⟩ := hc
  by_cases hj : j2 = j
  · subst hj
    rw [hr] at h2; cases h2
    exact ⟨j2, _, rfl, h1, a1.rec_, .inl ⟨s, a1.srcOf, val w h3⟩⟩
  · exact KV.seen hk a1 ⟨j2, r2, rfl, h1, h2, h3⟩ (fun j3 h4 => by cases h4; exact hj)

/-- The comparison `(a, b) => f(a.k, b.k)`. -/
def byKey (E : Env P) (k : PKey) (f : XJ P → XJ P → Bool) (a b : XJ P) : M P Bool := M.bind (vGet E a k) (fun x => M.bind (vGet E b k) (fun y => M.pure (f x y)))

/-- **`sort((a, b) => f(a.k, b.k))`** (req state.array.methods), for example with `a.k - b.k`: when every element that is not undefined is a state proxy, or an object of the target that nothing has read yet, and its property `k` now has the
  value `key v`, the call completes, its result is the state proxy, and the state proxy then holds the elements sorted by these values (`sort_eq`), whatever the property of a target of a state proxy is. The property is read here for the first
  time or not, outside reactions or in one. -/
theorem sort_key (ho : proxyOf E o = some i) (hk' : k ≠ .length) {h : H P} (hS : Holding E i h σ A) (hK : ∀ r, prxAt h i = some r → Keyed E σ i k A key h r) (f : XJ P → XJ P → Bool) {b : Out (XJ P)} {A' : Arr (XJ P)}
    (hrun : sort (valOps (fun u v => f (key u) (key v))) A = some (b, A')) :
    ∃ h' σ', Runs eq (sort (proxyOps E o (byKey E k f))) h σ .self h' σ' ∧ b = .self ∧ Holding E i h' σ' A' ∧ Shows E eq o h' σ' A' ∧ Later h h' := by
  obtain ⟨r, R, hw⟩ := hS.rep
  obtain ⟨us, h1, lg, r1, a1, a2, a3, a4, a5, _, a6⟩ := gets_key (cmp := byKey E k f) hB ho hk' (List.range A.len) hS.ok R (hK r R.rec_)
  have h1S : Holding E i h1 σ A := ⟨a3, r1, a4, by rw [a5]; exact a2.may hw⟩
  obtain ⟨h', σ', b1, b2, b3, b4⟩ := sort_known (K := fun h u v => Img E.O h u v ∧ KV E σ i k h u (key v)) hB ho hS a1 a2 h1S
    (LR.imp (fun u v h => OptR.imp h (fun u v h => ⟨h.1, fun hu => ⟨h.1, h.2 hu⟩⟩)) a6) (fun _ _ _ _ h => h.1) (fun h a b a' b' _ hS ha hb => by
      obtain ⟨h2, l2, c1, c2, c3, c4⟩ := ha.2.read hB hS
      obtain ⟨h3, l3, d1, d2, d3, d4⟩ := (c4 _ _ hb.2).read hB c3
      exact ⟨h3, l2 ++ (l3 ++ []), .bind c1 (.bind d1 (.ret rfl σ)), c2.trans d2, d3, fun c c' h => ⟨h.1.later (c2.trans d2), d4 _ _ (c4 _ _ h.2)⟩⟩) hrun
  exact ⟨h', σ', b1, b2, b3, b3.shows hB ho, b4⟩

end keyed

/-- **Such a `sort` runs again every effect that read an element that it changes** (req state.array.methods). -/
theorem sort_key_reruns {g : Graph (SV P)} {st : St (SV P)} {h : H P} {e i s : Nat} {o : XJ P} {r : PR P} {A A' : Arr (XJ P)} {k q : PKey} {key : XJ P → XJ P} (hB : Base E g.srcEquals) (W : World E g st h) (Aw : Awake g st e)
    (hd : Reader st e i (some q) s) (ho : proxyOf E o = some i) (R : RepR E h st.src.val i r A) (hk' : k ≠ .length) (hK : Keyed E st.src.val i k A key (endRun h) r) (f : XJ P → XJ P → Bool) {b : Out (XJ P)}
    (hrun : sort (valOps (fun u v => f (key u) (key v))) A = some (b, A')) (hx : Affected E.O q A A') :
    e ∈ (topRun g (top (M.bind (sort (proxyOps E o (byKey E k f))) (fun _ => M.pure ()))) st).sched := by
  obtain ⟨h', σ', a1, _, ⟨_, r', R', _⟩, _, a3⟩ := sort_key hB ho hk' (holding_top W R) (fun r2 hr => by have := R.finish.rec_; rw [this] at hr; cases hr; exact hK) f hrun
  exact change_reruns hB.prim W Aw hd R (a1.bind (.pure _ _ _)) a3 R' hx

end SvelteReactivity.Pkg04State09
