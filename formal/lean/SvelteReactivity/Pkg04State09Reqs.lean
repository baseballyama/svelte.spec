/-
  Annex D.1, package 04-state-09: the requirements of sec-state-proxy-arrays.

  * `index_length`, `index_reruns`: req state.array.length.
  * `truncates`, `truncate_reruns`: req state.array.truncate.
  * `length_coercion`, `length_fails`, `length_converts`: req state.array.length-coercion.
  * `methods_contents`, `methods_rerun`: req state.array.methods.
  * `map_depends`, `filter_depends`, `slice_depends`, `join_depends`, `iterate_depends`, `search_depends`, `find_depends`, `at_depends`: req state.array.non-mutating.
  * `index_proxied`, `methods_proxied`: req state.array.elements-proxied.
-/
import SvelteReactivity.Pkg04State09Contents
import SvelteReactivity.Pkg04State09Reads

namespace SvelteReactivity.Pkg04State09

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State08
open SvelteReactivity.Pkg04State05 (cur MayWrite mayWrite_of)
open SvelteReactivity.StateExt.Rows46 (aLen)
open SvelteReactivity.Pkg04State06 (Ev StaysAt bind_ok changes_or_same)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P] {E : Env P} {eq : Nat → SV P → SV P → Bool}

/-! ### What the program sees of the contents -/

/-- What a program reads from the array state proxy `o` when it holds the contents `A`: the Number of the length, whether each index is present, and values that stand for the elements. -/
structure Shows (E : Env P) (eq : Nat → SV P → SV P → Bool) (o : XJ P) (h : H P) (σ : Nat → SV P) (A : Arr (XJ P)) : Prop where
  length : ∃ q l, Reads eq (vGet E o .length) h σ (.prim q) h l ∧ LenIs E.O q A.len
  has : ∀ n, ∃ h' l, Reads eq (vHas E o (.idx n)) h σ (A.el n).isSome h' l
  get : ∀ n, ∃ u h' l, Reads eq (vGet E o (.idx n)) h σ u h' l ∧ Img E.O h' u ((A.el n).getD .undef)

theorem Holding.shows (hB : Base E eq) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {h : H P} {σ : Nat → SV P} {A : Arr (XJ P)} (hS : Holding E i h σ A) : Shows E eq o h σ A := by
  obtain ⟨r, R, _⟩ := hS.rep
  refine ⟨?_, fun n => ?_, fun n => ?_⟩
  · obtain ⟨_, l, q, _, a, b, _⟩ := length_value hB ho R; exact ⟨q, l, a, b⟩
  · obtain ⟨h', l, _, a, _⟩ := has_read hB ho hS.ok R n; exact ⟨h', l, a⟩
  · obtain ⟨u, _, h', l, a, _, _, _, _, _, b, _⟩ := get_read hB ho hS.ok R n; exact ⟨u, h', l, a, b⟩

/-! ### Reactions -/

/-- Two elements of ordinary arrays, or holes, that no value of a state proxy stands for at the same time. -/
def Apart (O : POracle P) (a b : Option (XJ P)) : Prop := ∀ h : H P, ¬ ∃ u, OptR (Img O h) u a ∧ OptR (Img O h) u b

/-- An element and a hole. -/
theorem Apart.hole (O : POracle P) {a b : Option (XJ P)} (h : a.isSome ≠ b.isSome) : Apart O a b := fun _ ⟨u, h1, h2⟩ => h (h1.isSome.symm.trans h2.isSome)

/-- Two values that StrictEquals tells apart, unless one is a state proxy and the other an object that is not (which may be its target). -/
theorem Apart.ne {O : POracle P} (hO : PLaws O) {v w : XJ P} (hne : ¬ Pkg04State08.Same O v w) (hv : ∀ n, v = .prx n → ¬ IsObj w) (hw : ∀ n, w = .prx n → ¬ IsObj v) : Apart O (some v) (some w) := by
  rintro h ⟨u, h1, h2⟩
  cases u with
  | none => exact h1
  | some u =>
    have flip : ∀ {a b : XJ P}, Pkg04State08.Same O a b → Pkg04State08.Same O b a := by
      intro a b h
      rcases h with rfl | h
      · exact .inl rfl
      · refine .inr ?_
        cases a <;> cases b <;> simp_all [xjEq]
        exact hO.symm _ _ h
    rcases h1 with h1 | ⟨n, r, rfl, a1, a2, a3⟩ <;> rcases h2 with h2 | ⟨m, r', b0, b1, b2, b3⟩
    · exact hne (same_trans hO (flip h1) h2)
    · subst b0; exact hv m (same_obj_left h1 (by intro p h; cases h)).symm b3
    · exact hw n (same_obj_left h2 (by intro p h; cases h)).symm a3
    · cases b0; rw [a1] at b1; cases b1; exact hne (.inl (a2.symm.trans b2))

/-- The element at an index, or the length, differs between two contents. -/
def Affected (O : POracle P) (k : PKey) (A A' : Arr (XJ P)) : Prop := (∃ n, k = .idx n ∧ Apart O (A.el n) (A'.el n)) ∨ (k = .length ∧ A.len ≠ A'.len)

section reactions
variable {g : Graph (SV P)} {st : St (SV P)} {h : H P} {e i s : Nat} {o : XJ P} {r : PR P} {A A' : Arr (XJ P)} {k : PKey}

theorem RepR.finish {σ : Nat → SV P} (R : RepR E h σ i r A) : RepR E (endRun h) σ i r A := ⟨R.rec_, R.arr, R.tgt, R.len, R.small, R.els, R.wf, R.vals⟩

/-- The state in which an event handler starts. -/
theorem holding_top (W : World E g st h) (R : RepR E h st.src.val i r A) : Holding E i (endRun h) st.src.val A := ⟨W.ok.finish, r, R.finish, mayWrite_of _ _ (.inl rfl)⟩

/-- **An operation outside reactions that changes the contents runs again every effect that read an element that it changes, or the length if it changes** (sec-set, sec-state-proxy-arrays). -/
theorem change_reruns (hO : PLaws E.O) (W : World E g st h) (Aw : Awake g st e) (hd : Reader st e i (some k) s) (R : RepR E h st.src.val i r A) {m : M P Unit} {h' : H P} {σ' : Nat → SV P}
    (hr : Runs g.srcEquals m (endRun h) st.src.val () h' σ') (hl : Later (endRun h) h') {r' : PR P} (R' : RepR E h' σ' i r' A') (hx : Affected E.O k A A') : e ∈ (topRun g (top m) st).sched := by
  have hdep : ∃ d ∈ st.effDeps e, d.sig = .src s := by
    have := hd.1
    simpa [sigs] using this
  have hs : srcOf r.sources k = some s := hd.at_ W.mem R.rec_
  obtain ⟨r2, a1, _, _, a2⟩ := hl.stays.prx i r R.rec_
  rw [R'.rec_] at a1; cases a1
  have hs' := a2 _ _ hs
  refine top_write_schedules W.acyclic W.std W.reach W.mem _ s e Aw.lt Aw.live Aw.held hdep ?_
  refine (changes_or_same (eq := g.srcEquals) s (m (endRun h)) st.src.val).resolve_right (fun h3 => ?_)
  obtain ⟨B, e1⟩ := hr
  rw [e1] at h3
  have hc : cur h' σ' s = cur (endRun h) st.src.val s := hl.cur (W.ok.src R.rec_ hs) h3
  rcases hx with ⟨n, rfl, hx⟩ | ⟨rfl, hx⟩
  · refine hx h' ⟨slotV (cur h' σ' s), ?_, ?_⟩
    · have h4 := (R.finish.els n).imp (fun _ _ h => h.later hl)
      unfold elem at h4
      simp only [hs] at h4
      rw [hc]; exact h4
    · have h4 := R'.els n
      unfold elem at h4
      simp only [hs'] at h4
      exact h4
  · obtain ⟨ls, q, b1, b2, b3⟩ := R.finish.len
    obtain ⟨ls', q', c1, c2, c3⟩ := R'.len
    rw [hs] at b1; cases b1
    rw [hs'] at c1; cases c1
    rw [c2, b2] at hc; cases hc
    exact hx ((b3.u32 hO R.small).symm.trans (c3.u32 hO R'.small))

/-- **An operation outside reactions after which an element is read with another value runs again every effect that read the element.** This also tells apart two state proxies with the same target, and a state proxy and its
  target, which `Affected` does not: `a.fill(o)` where `a[0]` is a state proxy of `o` stores a new state proxy. -/
theorem change_seen {n : Nat} (hB : Base E g.srcEquals) (W : World E g st h) (Aw : Awake g st e) (hd : Reader st e i (some (.idx n)) s) (ho : proxyOf E o = some i) (R : RepR E h st.src.val i r A)
    {m : M P Unit} {h' : H P} {σ' : Nat → SV P} (hr : Runs g.srcEquals m (endRun h) st.src.val () h' σ') (hl : Later (endRun h) h') (hk' : Ok E h' σ') {r' : PR P} (R' : RepR E h' σ' i r' A')
    {u u' : XJ P} {h1 h2 : H P} {l1 l2 : List Nat} (h3 : Reads g.srcEquals (vGet E o (.idx n)) (endRun h) st.src.val u h1 l1) (h4 : Reads g.srcEquals (vGet E o (.idx n)) h' σ' u' h2 l2) (hne : u ≠ u') :
    e ∈ (topRun g (top m) st).sched := by
  have hdep : ∃ d ∈ st.effDeps e, d.sig = .src s := by
    have := hd.1
    simpa [sigs] using this
  have hs : srcOf r.sources (.idx n) = some s := hd.at_ W.mem R.rec_
  obtain ⟨r2, a1, _, _, a2⟩ := hl.stays.prx i r R.rec_
  rw [R'.rec_] at a1; cases a1
  have hs' := a2 _ _ hs
  refine top_write_schedules W.acyclic W.std W.reach W.mem _ s e Aw.lt Aw.live Aw.held hdep ?_
  refine (changes_or_same (eq := g.srcEquals) s (m (endRun h)) st.src.val).resolve_right (fun h5 => hne ?_)
  obtain ⟨B, e1⟩ := hr
  rw [e1] at h5
  have hc : cur h' σ' s = cur (endRun h) st.src.val s := hl.cur (W.ok.src R.rec_ hs) h5
  have val : ∀ {h0 h9 : H P} {σ0 : Nat → SV P} {r0 : PR P} {A0 : Arr (XJ P)} {v : XJ P} {l : List Nat}, Ok E h0 σ0 → RepR E h0 σ0 i r0 A0 → srcOf r0.sources (.idx n) = some s →
      Reads g.srcEquals (vGet E o (.idx n)) h0 σ0 v h9 l → v = decode (cur h0 σ0 s) := by
    intro h0 h9 σ0 r0 A0 v l b1 b2 b3 b4
    obtain ⟨w, s1, h8, l8, c1, _, _, c2, _, _, _, _, c3⟩ := get_read hB ho b1 b2 n
    obtain ⟨c4, _, _⟩ := (Runs.of_reads c1).unique (.of_reads b4)
    rcases c2.seen.src with ⟨c5, rfl⟩ | ⟨c5, _⟩
    · rw [b3] at c5; cases c5; rw [c4, c3]
    · rw [b3] at c5; cases c5
  rw [val W.ok.finish R.finish hs h3, val hk' R' hs' h4, hc]

/-! ### Assignment of an index -/

/-- **The length after the assignment of an index** (req state.array.length): assigning the index `n`, an array index at or beyond the length, makes `length` the Number `n + 1`; the element is present, and the others are
  unchanged. For an index below the length the length is unchanged. -/
theorem index_length (hB : Base E eq) (ho : proxyOf E o = some i) {σ : Nat → SV P} (hS : Holding E i h σ A) {n : Nat} (hn : n + 1 < 2 ^ 32) (v : XJ P) :
    ∃ h' σ', Runs eq (setValY E o (.idx n) v) h σ () h' σ' ∧ Holding E i h' σ' (A.set n v) ∧ (A.len ≤ n → ∃ q l, Reads eq (vGet E o .length) h' σ' (.prim q) h' l ∧ LenIs E.O q (n + 1)) ∧
      (n < A.len → ∃ q l, Reads eq (vGet E o .length) h' σ' (.prim q) h' l ∧ LenIs E.O q A.len) := by
  obtain ⟨r, R, hw⟩ := hS.rep
  obtain ⟨h', σ', s, a, b, c, d, _⟩ := set_index hB ho hS.ok R hw hn (.refl E.O h v)
  have hS' : Holding E i h' σ' (A.set n v) := ⟨c, _, d, b.may hw⟩
  obtain ⟨q, l, e1, e2⟩ := (hS'.shows hB ho).length
  refine ⟨h', σ', a, hS', fun h1 => ⟨q, l, e1, ?_⟩, fun h1 => ⟨q, l, e1, ?_⟩⟩
  · rw [show n + 1 = (A.set n v).len from (Nat.max_eq_right (by omega)).symm]; exact e2
  · rw [show A.len = (A.set n v).len from (Nat.max_eq_left (by omega)).symm]; exact e2

variable (hB : Base E g.srcEquals) (W : World E g st h) (Aw : Awake g st e) (hd : Reader st e i (some k) s) (ho : proxyOf E o = some i) (R : RepR E h st.src.val i r A)
include hB W Aw hd ho R

/-- **The effects that read `length` run again when an index at or beyond it is assigned** (req state.array.length), and so do those that read the element or tested for it. -/
theorem index_reruns {n : Nat} (hn : n + 1 < 2 ^ 32) (hle : A.len ≤ n) (hk : k = .length ∨ k = .idx n) (v : XJ P) : e ∈ (topRun g (top (setValY E o (.idx n) v)) st).sched := by
  obtain ⟨h', σ', s', a, b, c, d, _⟩ := set_index hB ho W.ok.finish R.finish (mayWrite_of _ _ (.inl rfl)) hn (.refl E.O (endRun h) v)
  refine change_reruns hB.prim W Aw hd R a b d ?_
  rcases hk with rfl | rfl
  · exact .inr ⟨rfl, by simp only [Arr.set]; omega⟩
  · exact .inl ⟨n, rfl, .hole _ (by rw [R.wf n hle]; simp [Arr.set])⟩

/-! ### Assignment of `length` -/

/-- **Truncation runs again the effects that read `length` or a removed element, or tested for it** (req state.array.truncate). -/
theorem truncate_reruns {n : Nat} (hn : n < A.len) (hk : k = .length ∨ ∃ m, k = .idx m ∧ n ≤ m ∧ (A.el m).isSome = true) :
    e ∈ (topRun g (top (setValY E o .length (.prim (E.O.ofNat n)))) st).sched := by
  have hn' : n < 2 ^ 32 := Nat.lt_trans hn R.small
  obtain ⟨h', σ', r', a, b, c, _, d, _⟩ := set_length hB ho W.ok.finish R.finish (mayWrite_of _ _ (.inl rfl)) hn' ⟨[], by rw [toLen_nat hB.prim hn']; rfl⟩ rfl R.finish
  refine change_reruns hB.prim W Aw hd R a b d ?_
  rcases hk with rfl | ⟨m, rfl, h1, h2⟩
  · exact .inr ⟨rfl, by simp only [Arr.setLen]; omega⟩
  · exact .inl ⟨m, rfl, .hole _ (by rw [h2]; simp [Arr.setLen, Nat.not_lt.2 h1])⟩

/-! ### Methods -/

/-- **A mutating method runs again the effects that read an element that it changes, or the length if it changes** (req state.array.methods): `b` and `A'` are the result and the contents that the method gives for an
  ordinary array with the same contents. -/
theorem methods_rerun {cmp : XJ P → XJ P → M P Bool} {le : XJ P → XJ P → Bool} (hC : CmpOk E g.srcEquals i cmp le) (f : Meth (XJ P)) {b : Out (XJ P)} (hrun : f.run (valOps le) A = some (b, A'))
    (hx : Affected E.O k A A') : e ∈ (topRun g (top (M.bind (f.run (proxyOps E o cmp)) (fun _ => M.pure ()))) st).sched := by
  obtain ⟨a, h', σ', a1, ⟨_, r', R', _⟩, a3, _⟩ := run_sim hB ho hC (.refl (endRun h) f) (endRun h) st.src.val A (.refl _) (holding_top W R) b A' hrun
  exact change_reruns hB.prim W Aw hd R (a1.bind (.pure _ _ _)) a3 R' hx

/-- **The same for the values that a program reads** (req state.array.methods): if `o[n]` has another value after the method than before, also when both are state proxies with the same target, every effect that read it is
  scheduled. -/
theorem methods_rerun_seen {n : Nat} (hk : k = .idx n) {cmp : XJ P → XJ P → M P Bool} {le : XJ P → XJ P → Bool} (hC : CmpOk E g.srcEquals i cmp le) (f : Meth (XJ P)) {b : Out (XJ P)}
    (hrun : f.run (valOps le) A = some (b, A')) :
    ∃ a h' σ', Runs g.srcEquals (f.run (proxyOps E o cmp)) (endRun h) st.src.val a h' σ' ∧ ∀ u u' h1 h2 l1 l2, Reads g.srcEquals (vGet E o (.idx n)) (endRun h) st.src.val u h1 l1 →
      Reads g.srcEquals (vGet E o (.idx n)) h' σ' u' h2 l2 → u ≠ u' → e ∈ (topRun g (top (M.bind (f.run (proxyOps E o cmp)) (fun _ => M.pure ()))) st).sched := by
  subst hk
  obtain ⟨a, h', σ', a1, ⟨a0, r', R', _⟩, a3, _⟩ := run_sim hB ho hC (.refl (endRun h) f) (endRun h) st.src.val A (.refl _) (holding_top W R) b A' hrun
  exact ⟨a, h', σ', a1, fun u u' h1 h2 l1 l2 h3 h4 hne => change_seen hB W Aw hd ho R (a1.bind (.pure _ _ _)) a3 a0 R' h3 h4 hne⟩

end reactions

section ops
variable {h : H P} {σ : Nat → SV P} {i : Nat} {o : XJ P} {A : Arr (XJ P)} (hB : Base E eq) (ho : proxyOf E o = some i) (hS : Holding E i h σ A)
include hB ho hS

/-- **Truncation** (req state.array.truncate): after the assignment of a length `n` that is not larger, `length` is `n`, every index from `n` on is absent and reads as `undefined`, and the elements before it are the same. -/
theorem truncates {n : Nat} (hn : n ≤ A.len) :
    ∃ h' σ', Runs eq (setValY E o .length (.prim (E.O.ofNat n))) h σ () h' σ' ∧ Holding E i h' σ' (A.setLen n) ∧ (∃ q l, Reads eq (vGet E o .length) h' σ' (.prim q) h' l ∧ LenIs E.O q n) ∧
      ∀ m, n ≤ m → (∃ h2 l, Reads eq (vHas E o (.idx m)) h' σ' false h2 l) ∧ ∃ h2 l, Reads eq (vGet E o (.idx m)) h' σ' .undef h2 l := by
  obtain ⟨r, R, hw⟩ := hS.rep
  have hn' : n < 2 ^ 32 := Nat.lt_of_le_of_lt hn R.small
  obtain ⟨h', σ', r', a, b, c, _, d, f⟩ := set_length hB ho hS.ok R hw hn' ⟨[], by rw [toLen_nat hB.prim hn']; rfl⟩ rfl R
  have hS' : Holding E i h' σ' (A.setLen n) := ⟨c, r', d, by rw [f]; exact b.may hw⟩
  have hsh := hS'.shows hB ho
  refine ⟨h', σ', a, hS', by obtain ⟨q, l, h1, h2⟩ := hsh.length; exact ⟨q, l, h1, h2⟩, fun m hm => ?_⟩
  have he : (A.setLen n).el m = none := by simp only [Arr.setLen]; rw [ite_eq_right (Nat.not_lt.2 hm)]
  obtain ⟨h2, l2, e2⟩ := hsh.has m
  obtain ⟨u, h3, l3, e3, e4⟩ := hsh.get m
  rw [he] at e2 e4
  refine ⟨⟨h2, l2, e2⟩, h3, l3, ?_⟩
  have : u = .undef := by
    rcases e4 with h5 | ⟨_, _, _, _, _, h5⟩
    · rcases h5 with h5 | h5
      · exact h5
      · cases u <;> first | rfl | cases h5
    · exact h5.elim
  rw [this] at e3; exact e3

/-- **An assignment of `length` whose conversion throws does nothing else** (req state.array.length-coercion): it throws what the conversion throws, and the memory and all sources are those after the conversion. -/
theorem length_fails {v : XJ P} {x : Err} {h1 : H P} {σ1 : Nat → SV P} {B : List (Prg.Act (SV P))} (hv : (toLen E v h).exec eq σ = (.err x h1, B, σ1)) : (setValY E o .length v h).exec eq σ = (.err x h1, B, σ1) := by
  obtain ⟨r, R, hw⟩ := hS.rep
  have e1 : setValY E o .length v = proxySetY E i .length v := by unfold setValY; simp only [ho]
  rw [e1]
  unfold proxySetY
  refine bind_err_run ?_
  have e2 : setY E i .length v h = M.bind (checkMutation r.version) (fun _ => M.bind M.getH (fun h =>
      M.bind (toLen E v) (fun n => M.bind (cut E i r n) (fun _ => setTail E i r .length (.prim (E.O.ofNat n)) (hasOwn E h r .length))))) h := by
    simp only [setY, R.rec_, R.arr, and_self, ite_true]
  rw [e2]
  have e3 : (checkMutation r.version h).exec eq σ = (.ok () h, [], σ) := by rw [show checkMutation r.version h = _ from hw]; rfl
  rw [bind_ok e3]
  have e4 := bind_err_run (f := fun n => M.bind (cut E i r n) (fun _ => setTail E i r .length (.prim (E.O.ofNat n)) (hasOwn E h r .length))) hv
  have e5 : (M.bind M.getH (fun h => M.bind (toLen E v) (fun n => M.bind (cut E i r n) (fun _ => setTail E i r .length (.prim (E.O.ofNat n)) (hasOwn E h r .length)))) h).exec eq σ = (.err x h1, B, σ1) := e4
  rw [e5]; rfl

/-- **An assignment of `length` whose conversion gives the length `n`** (req state.array.length-coercion): the length is then the Number `n`, and the contents are those of the ordinary array after `length = n`. The conversion may
  run functions of the program, which may change the array: `A1` are its contents then. -/
theorem length_converts {v : XJ P} {n : Nat} {h1 : H P} {σ1 : Nat → SV P} (hn : n < 2 ^ 32) (hv : Runs eq (toLen E v) h σ n h1 σ1) (hobj : h1.objs = h.objs) {A1 : Arr (XJ P)} (h1S : Holding E i h1 σ1 A1) :
    ∃ h' σ', Runs eq (setValY E o .length v) h σ () h' σ' ∧ Holding E i h' σ' (A1.setLen n) ∧ ∃ q l, Reads eq (vGet E o .length) h' σ' (.prim q) h' l ∧ LenIs E.O q n := by
  obtain ⟨r, R, hw⟩ := hS.rep
  obtain ⟨r1, R1, _⟩ := h1S.rep
  obtain ⟨h', σ', r', a, b, c, _, d, f⟩ := set_length hB ho hS.ok R hw hn hv hobj R1
  have hS' : Holding E i h' σ' (A1.setLen n) := ⟨c, r', d, by rw [f]; exact b.may hw⟩
  obtain ⟨q, l, h1, h2⟩ := (hS'.shows hB ho).length
  exact ⟨h', σ', a, hS', q, l, h1, h2⟩

/-- **The assignment of a primitive to `length`** (req state.array.length-coercion): if the Number of the primitive is an array length `n` (as for `'0'`, `true` or `null`), the length is then the Number `n`, and the elements from `n` on are
  removed; otherwise (as for `1.5`, `-1`, `NaN` or `undefined`) a `RangeError` is thrown, and the memory and all sources are as before. -/
theorem length_coercion (p : P) :
    (E.O.numIs p (E.O.toU32 p) = true → ∃ h' σ', Runs eq (setValY E o .length (.prim p)) h σ () h' σ' ∧ Holding E i h' σ' (A.setLen (E.O.toU32 p)) ∧
      ∃ q l, Reads eq (vGet E o .length) h' σ' (.prim q) h' l ∧ LenIs E.O q (E.O.toU32 p)) ∧
    (E.O.numIs p (E.O.toU32 p) = false → (setValY E o .length (.prim p) h).exec eq σ = (.err .rangeError h, [], σ)) ∧
    (setValY E o .length .undef h).exec eq σ = (.err .rangeError h, [], σ) := by
  refine ⟨fun hp => ?_, fun hp => ?_, length_fails hB ho hS rfl⟩
  · exact length_converts hB ho hS (hB.prim.u32 p) ⟨[], by simp only [toLen, hp, ite_true]; rfl⟩ rfl hS
  · exact length_fails hB ho hS (by simp only [toLen, hp, Bool.false_eq_true, ite_false]; rfl)

/-- `a.length = '0'` (req state.array.length-coercion): for every primitive whose Number is `0`, the length is the Number `0`, and no element is left. -/
theorem length_zero {p : P} (h0 : E.O.toU32 p = 0) (h1 : E.O.numIs p 0 = true) :
    ∃ h' σ', Runs eq (setValY E o .length (.prim p)) h σ () h' σ' ∧ (∃ q l, Reads eq (vGet E o .length) h' σ' (.prim q) h' l ∧ LenIs E.O q 0) ∧ ∀ m, ∃ h2 l, Reads eq (vHas E o (.idx m)) h' σ' false h2 l := by
  obtain ⟨h', σ', a, b, q, l, c, d⟩ := (length_coercion hB ho hS p).1 (by rw [h0]; exact h1)
  rw [h0] at b d
  exact ⟨h', σ', a, ⟨q, l, c, d⟩, fun m => (b.shows hB ho).has m⟩

/-- **The mutating methods** (req state.array.methods): when `push`, `pop`, `shift`, `unshift`, `splice`, `sort`, `reverse`, `fill` or `copyWithin`, called with any arguments on an ordinary array with the contents `A`, gives `b` and leaves `A'`
  (`push_eq` and the other theorems of `Pkg04State09Contents.lean` say what these are), the same call on the state proxy completes, its result stands for `b`, and a program then reads `A'` from the state proxy. -/
theorem methods_contents {cmp : XJ P → XJ P → M P Bool} {le : XJ P → XJ P → Bool} (hC : CmpOk E eq i cmp le) (f : Meth (XJ P)) {b : Out (XJ P)} {A' : Arr (XJ P)} (hrun : f.run (valOps le) A = some (b, A')) :
    ∃ a h' σ', Runs eq (f.run (proxyOps E o cmp)) h σ a h' σ' ∧ OutR E h' a b ∧ Holding E i h' σ' A' ∧ Shows E eq o h' σ' A' ∧ Later h h' := by
  obtain ⟨a, h', σ', a1, a2, a3, a4⟩ := run_sim hB ho hC (.refl h f) h σ A (.refl _) hS b A' hrun
  exact ⟨a, h', σ', a1, a4, a2, a2.shows hB ho, a3⟩

/-! ### Elements that are state proxies -/

/-- **An element that is a plain object or an array is read as a state proxy with that target** (req state.array.elements-proxied), and its source, if it has one, holds this state proxy. -/
theorem element_proxied {n : Nat} {v : XJ P} (hv : A.el n = some v) (hp : Proxyable E h v) :
    (∃ m h' l r', Reads eq (vGet E o (.idx n)) h σ (.prx m) h' l ∧ prxAt h' m = some r' ∧ r'.target = v) ∧
    ∀ r s, prxAt h i = some r → srcOf r.sources (.idx n) = some s → ∃ m r', cur h σ s = .js (.prx m) ∧ prxAt h m = some r' ∧ r'.target = v := by
  obtain ⟨r, R, hw⟩ := hS.rep
  constructor
  · obtain ⟨u, s, h', l, a, b, _, _, _, _, c, d, _⟩ := get_read hB ho hS.ok R n
    rw [hv] at c
    rcases c with c | ⟨m, r', rfl, c1, c2, _⟩
    · refine absurd ?_ d
      have hp' : Proxyable E h' v := by unfold Proxyable at hp ⊢; rw [b.objs]; exact hp
      rw [show u = v from c.obj (not_prim hp)]; exact hp'
    · exact ⟨m, h', l, r', a, c1, c2⟩
  · intro r1 s h1 h2
    rw [R.rec_] at h1; cases h1
    have h3 := R.els n
    unfold elem at h3
    simp only [h2, hv] at h3
    rcases R.vals n s h2 with h4 | ⟨u, h4, h5⟩
    · rw [h4] at h3; exact h3.elim
    · rw [h4] at h3
      rcases (h3 : Img E.O h u v) with c | ⟨m, r', rfl, c1, c2, _⟩
      · exact absurd (by rw [show u = v from c.obj (not_prim hp)]; exact hp) h5
      · exact ⟨m, r', h4, c1, c2⟩

/-- **A plain object or an array that is assigned to an index is stored as a state proxy** (req state.array.elements-proxied): the source of the index holds a state proxy whose target it is. -/
theorem index_proxied {n : Nat} (hn : n + 1 < 2 ^ 32) {v : XJ P} (hp : Proxyable E h v) :
    ∃ h' σ', Runs eq (setValY E o (.idx n) v) h σ () h' σ' ∧ ∃ r s m r', prxAt h' i = some r ∧ srcOf r.sources (.idx n) = some s ∧ cur h' σ' s = .js (.prx m) ∧ prxAt h' m = some r' ∧ r'.target = v := by
  obtain ⟨r, R, hw⟩ := hS.rep
  obtain ⟨h', σ', s, a, b, c, d, hs⟩ := set_index hB ho hS.ok R hw hn (.refl E.O h v)
  have hS' : Holding E i h' σ' (A.set n v) := ⟨c, _, d, b.may hw⟩
  obtain ⟨m, r', e1, e2, e3⟩ := (element_proxied hB ho hS' (n := n) (v := v) (by simp [Arr.set]) (by unfold Proxyable at hp ⊢; rw [b.objs]; exact hp)).2 _ s d.rec_ hs
  exact ⟨h', σ', a, _, s, m, r', d.rec_, hs, e1, e2, e3⟩

/-- **A plain object or an array that a method adds is stored as a state proxy** (req state.array.elements-proxied): every element of the resulting contents that is a plain object or an array is read as a state proxy whose target
  it is, and the source of its index, if it has one, holds this state proxy. -/
theorem methods_proxied {cmp : XJ P → XJ P → M P Bool} {le : XJ P → XJ P → Bool} (hC : CmpOk E eq i cmp le) (f : Meth (XJ P)) {b : Out (XJ P)} {A' : Arr (XJ P)} (hrun : f.run (valOps le) A = some (b, A')) :
    ∃ a h' σ', Runs eq (f.run (proxyOps E o cmp)) h σ a h' σ' ∧ ∀ n v, A'.el n = some v → Proxyable E h v →
      (∃ m h2 l r', Reads eq (vGet E o (.idx n)) h' σ' (.prx m) h2 l ∧ prxAt h2 m = some r' ∧ r'.target = v) ∧
      ∀ r s, prxAt h' i = some r → srcOf r.sources (.idx n) = some s → ∃ m r', cur h' σ' s = .js (.prx m) ∧ prxAt h' m = some r' ∧ r'.target = v := by
  obtain ⟨a, h', σ', a1, _, a2, _, a3⟩ := methods_contents hB ho hS hC f hrun
  exact ⟨a, h', σ', a1, fun n v hv hp => element_proxied hB ho a2 hv (by unfold Proxyable at hp ⊢; rw [a3.objs]; exact hp)⟩

/-- For `push`: the items are the last elements. -/
theorem push_proxied {cmp : XJ P → XJ P → M P Bool} {le : XJ P → XJ P → Bool} (hC : CmpOk E eq i cmp le) {l : List (XJ P)} (hl : A.len + l.length < 2 ^ 32) :
    ∃ a h' σ', Runs eq ((Meth.push l).run (proxyOps E o cmp)) h σ a h' σ' ∧ ∀ j v, l[j]? = some v → Proxyable E h v →
      ∃ m h2 l' r', Reads eq (vGet E o (.idx (A.len + j))) h' σ' (.prx m) h2 l' ∧ prxAt h2 m = some r' ∧ r'.target = v := by
  obtain ⟨r, R, _⟩ := hS.rep
  obtain ⟨a, h', σ', a1, a2⟩ := methods_proxied hB ho hS hC (.push l) (push_eq (le := le) R.wf l hl)
  refine ⟨a, h', σ', a1, fun j v hj hp => (a2 (A.len + j) v ?_ hp).1⟩
  dsimp only
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]; exact hj

end ops

/-! ### Methods that do not mutate -/

/-- In the state `st`, the function of the effect `e` performs some steps, after which the memory is `h1` and the sources hold `σ1`, and then the program `p` on the array state proxy `i`, which this run did not create and
  which holds the contents `A` then. -/
structure Caller (E : Env P) (g : Graph (SV P)) (st : St (SV P)) (h1 : H P) (σ1 : Nat → SV P) (e i : Nat) (A : Arr (XJ P)) {α : Type} (p : RP P α) : Prop where
  base : Base E g.srcEquals
  spec : g.variant = .spec
  cell : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v
  body : ∃ (β : Type) (kd : RK) (h : H P) (m0 : M P β) (b : β) (o : XJ P) (f : β → α → M P Unit), st.src.val StateExt.cell = .mem h ∧ proxyOf E o = some i ∧ (∀ b a, Ev StaysAt (f b a)) ∧
    g.eff e = react kd (M.bind m0 (fun b => M.bind (p.on E o) (f b))) ∧ Runs g.srcEquals m0 (startRun kd h) st.src.val b h1 σ1
  reading : Reading E i σ1 A h1

section callers
variable {g : Graph (SV P)} {st : St (SV P)} {h1 : H P} {σ1 : Nat → SV P} {e i : Nat} {A : Arr (XJ P)}

theorem Caller.depends {α : Type} {p : RP P α} (hc : Caller E g st h1 σ1 e i A p) (hC : Calls E g.srcEquals i σ1 A h1 p) :
    ∃ ks a, Path E A p ks a ∧ ∀ k ∈ ks, ∃ s, Reader (runEff g e st) e i (some k) s := by
  obtain ⟨β, kd, h, m0, b, o, f, a1, a2, a3, a4, a5⟩ := hc.body
  exact Pkg04State09.depends hc.base hc.spec rfl hc.cell a2 a3 a4 a1 a5 hc.reading hC

/-- After its run the effect depends on `length` and on the indices of a list. -/
def DependsOn (g : Graph (SV P)) (st : St (SV P)) (e i : Nat) (ns : List Nat) : Prop := (∃ s, Reader (runEff g e st) e i (some .length) s) ∧ ∀ n ∈ ns, ∃ s, Reader (runEff g e st) e i (some (.idx n)) s

theorem Caller.reads_all {α : Type} {p : RP P α} (hc : Caller E g st h1 σ1 e i A p) (hC : Calls E g.srcEquals i σ1 A h1 p) {ns : List Nat} (hr : ReadsAll E A p ns) : DependsOn g st e i ns := by
  obtain ⟨ks, a, h1, h2⟩ := hc.depends hC
  exact ⟨h2 _ ((hr ks a h1 _).2 (.inl rfl)), fun n hn => h2 _ ((hr ks a h1 _).2 (.inr ⟨n, hn, rfl⟩))⟩

/-- The function that is given to a method: for every element it is `Calm`, that is, it completes and writes no state; it may read state. -/
def CalmFn (E : Env P) (g : Graph (SV P)) (h1 : H P) (σ1 : Nat → SV P) (i : Nat) (A : Arr (XJ P)) (f : XJ P → M P (XJ P)) : Prop :=
  ∀ h2 n u v, n < A.len → Later h1 h2 → A.el n = some v → Img E.O h2 u v → Calm E g.srcEquals i σ1 A h2 (f u)

/-- **`map`** (req state.array.non-mutating): an effect that calls it depends on `length` and on every element. `forEach`, `reduce`, `some` and `every` without a hit read the same. -/
theorem map_depends {f : XJ P → M P (XJ P)} (hc : Caller E g st h1 σ1 e i A (mapR f)) (hf : CalmFn E g h1 σ1 i A f) : DependsOn g st e i (List.range A.len) :=
  hc.reads_all (map_calls _ (fun h1 n u v hn => hf h1 n u v (List.mem_range.1 hn))) (methods_read f (fun _ => true) 0 none).1

/-- **`filter`** (req state.array.non-mutating). -/
theorem filter_depends {truthy : XJ P → Bool} {f : XJ P → M P (XJ P)} (hc : Caller E g st h1 σ1 e i A (filterR truthy f)) (hf : CalmFn E g h1 σ1 i A f) : DependsOn g st e i (List.range A.len) :=
  hc.reads_all (filter_calls _ (fun h1 n u v hn => hf h1 n u v (List.mem_range.1 hn))) (methods_read f truthy 0 none).2.1

/-- **`join`**, and `toSorted`, `toReversed` and the others that read every index without a test (req state.array.non-mutating). -/
theorem join_depends (hc : Caller E g st h1 σ1 e i A gatherR) : DependsOn g st e i (List.range A.len) :=
  hc.reads_all (gather_calls _ _) (methods_read (fun _ => M.pure .undef) (fun _ => true) 0 none).2.2.1

/-- **Iteration to the end**, `for...of` and spread (req state.array.non-mutating). -/
theorem iterate_depends (hc : Caller E g st h1 σ1 e i A iterR) : DependsOn g st e i (List.range A.len) :=
  hc.reads_all (iter_calls _ _ _ _) (methods_read (fun _ => M.pure .undef) (fun _ => true) 0 none).2.2.2.1

/-- **`slice`**: `length` and the elements between its bounds (req state.array.non-mutating). -/
theorem slice_depends {start : Int} {fin : Option Int} (hc : Caller E g st h1 σ1 e i A (sliceR start fin)) : DependsOn g st e i (List.range' (rel A.len start) (relEnd A.len fin - rel A.len start)) :=
  hc.reads_all (slice_calls _ _) (methods_read (fun _ => M.pure .undef) (fun _ => true) start fin).2.2.2.2

/-- **`includes` and `indexOf`** (req state.array.non-mutating): `length` and the elements from the start up to the index `a` that they find, or up to the end when they find nothing. -/
theorem search_depends {holes : Bool} {p : XJ P → Bool} {start : Int} (hc : Caller E g st h1 σ1 e i A (scanR holes p start)) :
    ∃ a : Option Nat, (∃ ks, Path E A (scanR holes p start) ks a) ∧ (∃ s, Reader (runEff g e st) e i (some .length) s) ∧
      ∀ n, rel A.len start ≤ n → n < A.len → (∀ m, a = some m → n ≤ m) → ∃ s, Reader (runEff g e st) e i (some (.idx n)) s := by
  obtain ⟨ks, a, h1, h2⟩ := hc.depends (scan_calls holes p _ _)
  exact ⟨a, ⟨ks, h1⟩, h2 _ ((search_reads holes p start h1 _).2 (.inl rfl)), fun n h3 h4 h5 => h2 _ ((search_reads holes p start h1 _).2 (.inr ⟨n, h3, h4, h5, rfl⟩))⟩

/-- **`find`, `findIndex`, `some`, `every`, `findLast` and `findLastIndex` with any function** (req state.array.non-mutating) that writes no state and may read state: the effect depends on `length` and on the elements in the
  order of the method up to the index `a` where it stops, or on all of them when it does not stop. `find` reads a hole as `undefined`. -/
theorem find_depends {holes last : Bool} {stop : XJ P → Bool} {f : XJ P → M P (XJ P)} (hc : Caller E g st h1 σ1 e i A (findR holes last stop f))
    (hf : ∀ h2 n u, n < A.len → Later h1 h2 → Img E.O h2 u ((A.el n).getD .undef) → Calm E g.srcEquals i σ1 A h2 (f u)) :
    ∃ a : Option Nat, (∃ ks, Path E A (findR holes last stop f) ks a) ∧ (∃ s, Reader (runEff g e st) e i (some .length) s) ∧
      ∀ n, n < A.len → (∀ m, a = some m → if last then m ≤ n else n ≤ m) → ∃ s, Reader (runEff g e st) e i (some (.idx n)) s := by
  have hm : ∀ n, n ∈ visits last A.len → n < A.len := fun n => by unfold visits; split <;> simp
  obtain ⟨ks, a, h1, h2⟩ := hc.depends (find_calls _ (fun h1 n u hn => hf h1 n u (hm n hn)))
  exact ⟨a, ⟨ks, h1⟩, h2 _ ((find_reads holes last stop f h1 _).2 (.inl rfl)), fun n h3 h4 => h2 _ ((find_reads holes last stop f h1 _).2 (.inr ⟨n, h3, h4, rfl⟩))⟩

/-- **`at`** (req state.array.non-mutating): `length` and the element. -/
theorem at_depends {j : Int} (hc : Caller E g st h1 σ1 e i A (atR j)) :
    (∃ s, Reader (runEff g e st) e i (some .length) s) ∧ ∀ n : Nat, n < A.len → (n : Int) = (if j < 0 then A.len + j else j) → ∃ s, Reader (runEff g e st) e i (some (.idx n)) s := by
  obtain ⟨ks, a, h1, h2⟩ := hc.depends (at_calls j _)
  exact ⟨h2 _ ((at_reads j h1 _).2 (.inl rfl)), fun n h3 h4 => h2 _ ((at_reads j h1 _).2 (.inr ⟨n, h3, h4, rfl⟩))⟩

end callers

end SvelteReactivity.Pkg04State09
