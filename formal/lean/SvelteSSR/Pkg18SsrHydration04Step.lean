/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-04: what every step of an instantiation keeps.

  * `Good`: the state is well formed: a child of a node is a node with a larger handle (so the
    document is a forest), and what is recorded in the lists speaks about nodes and containers that
    exist.
  * `Step e S st st'`: between `st` and `st'`, an instantiation in the container `e`, over the server
    nodes `S` (none for a mount), made everything in `e` or in new containers under `e`, inserted
    only new nodes, each of them owned by such a container, and changed no other node than those of
    `S`.
  * `inst_step`, `instL_step`: every instantiation, successful or not, is such a step.
  * `destroy_step`: destroying the container of an instantiation gives back the lists as they were
    before it, and removes every node that it had inserted.
-/
import SvelteSSR.Pkg18SsrHydration04

namespace SvelteSSR.Pkg18SsrHydration04

set_option autoImplicit false

/-! ## Well-formed states -/

mutual
/-- A tree whose handles are above `lo`, below `hi`, and larger than those of the parents. -/
def okT (lo hi : Nat) : DT → Prop
  | .el i _ ks => lo < i ∧ i < hi ∧ okL i hi ks
  | .text i _ | .start i _ | .stop i | .other i => lo < i ∧ i < hi
/-- `okT` of each tree. -/
def okL (lo hi : Nat) : List DT → Prop
  | [] => True
  | t :: ts => okT lo hi t ∧ okL lo hi ts
end

/-- The handles that a cursor speaks about. -/
def ids : Cur → List Nat
  | none => []
  | some S => deepL S

/-- `okL` for a cursor. -/
def okC (lo hi : Nat) : Cur → Prop
  | none => True
  | some S => okL lo hi S

/-- A well-formed state. -/
structure Good (st : St) : Prop where
  kids : ∀ q n, n ∈ st.kids q → q < n ∧ n < st.len
  conts : ∀ c ∈ st.conts, c.1 < st.nextE ∧ c.2 < st.nextE
  own : ∀ o ∈ st.own, o.1 < st.nextE ∧ o.2 < st.len
  binds : ∀ o ∈ st.binds, o.1 < st.nextE ∧ o.2.1 < st.len
  lis : ∀ o ∈ st.lis, o.1 < st.nextE
  queue : ∀ o ∈ st.queue, o.1 < st.nextE
  tasks : ∀ o ∈ st.tasks, o.1 < st.nextE ∧ o.2.env.e < st.nextE ∧ o.2.env.p < st.len ∧
    (∀ j, o.2.env.before = some j → j < st.len) ∧ okC o.2.env.p st.len o.2.cur

theorem good_init : Good {} :=
  ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

mutual
theorem okT_mono {lo lo' hi hi' : Nat} (hl : lo' ≤ lo) (hh : hi ≤ hi') : ∀ (t : DT), okT lo hi t → okT lo' hi' t
  | .el i _ ks, h => by
    simp only [okT] at h ⊢
    exact ⟨by omega, by omega, okL_mono (Nat.le_refl i) hh ks h.2.2⟩
  | .text i _, h | .start i _, h | .stop i, h | .other i, h => by simp only [okT] at h ⊢; omega
theorem okL_mono {lo lo' hi hi' : Nat} (hl : lo' ≤ lo) (hh : hi ≤ hi') : ∀ (ts : List DT), okL lo hi ts → okL lo' hi' ts
  | [], _ => trivial
  | t :: ts, h => by
    simp only [okL] at h ⊢
    exact ⟨okT_mono hl hh t h.1, okL_mono hl hh ts h.2⟩
end

theorem okC_mono {lo hi hi' : Nat} (hh : hi ≤ hi') : ∀ (c : Cur), okC lo hi c → okC lo hi' c
  | none, _ => trivial
  | some S, h => okL_mono (Nat.le_refl _) hh S h

mutual
theorem okT_deep {lo hi : Nat} : ∀ (t : DT), okT lo hi t → ∀ n ∈ deep t, lo < n ∧ n < hi
  | .el i _ ks, h, n, hn => by
    simp only [okT] at h
    simp only [deep, List.mem_cons] at hn
    rcases hn with rfl | hn
    · exact ⟨h.1, h.2.1⟩
    · have := okL_deep ks h.2.2 n hn; omega
  | .text i _, h, n, hn | .start i _, h, n, hn | .stop i, h, n, hn | .other i, h, n, hn => by
    simp only [deep, List.mem_singleton] at hn; subst hn; simpa only [okT] using h
theorem okL_deep {lo hi : Nat} : ∀ (ts : List DT), okL lo hi ts → ∀ n ∈ deepL ts, lo < n ∧ n < hi
  | [], _, n, hn => by simp [deepL] at hn
  | t :: ts, h, n, hn => by
    simp only [okL] at h
    simp only [deepL, List.mem_append] at hn
    rcases hn with hn | hn
    · exact okT_deep t h.1 n hn
    · exact okL_deep ts h.2 n hn
end

theorem okC_ids {lo hi : Nat} : ∀ (c : Cur), okC lo hi c → ∀ n ∈ ids c, lo < n ∧ n < hi
  | none, _, n, hn => by simp [ids] at hn
  | some S, h, n, hn => okL_deep S h n hn

theorem id_mem_deep : ∀ (t : DT), t.id ∈ deep t
  | .text _ _ | .el _ _ _ | .start _ _ | .stop _ | .other _ => by simp [DT.id, deep]

theorem okL_append {lo hi : Nat} : ∀ (a b : List DT), okL lo hi (a ++ b) ↔ okL lo hi a ∧ okL lo hi b
  | [], b => by simp [okL]
  | t :: a, b => by simp [okL, okL_append a b, and_assoc]

theorem deepL_append : ∀ (a b : List DT), deepL (a ++ b) = deepL a ++ deepL b
  | [], b => rfl
  | t :: a, b => by simp [deepL, deepL_append a b]

mutual
theorem okT_tight {lo hi hi' : Nat} : ∀ (t : DT), okT lo hi t → (∀ n ∈ deep t, n < hi') → okT lo hi' t
  | .el i _ ks, h, hn => by
    simp only [okT] at h ⊢
    exact ⟨h.1, hn i (by simp [deep]), okL_tight ks h.2.2 (fun n h => hn n (by simp [deep, h]))⟩
  | .text i _, h, hn | .start i _, h, hn | .stop i, h, hn | .other i, h, hn => by
    simp only [okT] at h ⊢; exact ⟨h.1, hn i (by simp [deep])⟩
theorem okL_tight {lo hi hi' : Nat} : ∀ (ts : List DT), okL lo hi ts → (∀ n ∈ deepL ts, n < hi') → okL lo hi' ts
  | [], _, _ => trivial
  | t :: ts, h, hn => by
    simp only [okL] at h ⊢
    exact ⟨okT_tight t h.1 (fun n h => hn n (by simp [deepL, h])),
      okL_tight ts h.2 (fun n h => hn n (by simp [deepL, h]))⟩
end

/-- What `skip` gives is a decomposition of the nodes. -/
theorem skip_eq : ∀ (d : Nat) (l S r : List DT) (j : Nat), skip d l = some (S, j, r) →
    l = S ++ .stop j :: r
  | _, [], _, _, _, h => by simp [skip] at h
  | d, .start i b :: l, S, r, j, h => by
    simp only [skip, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨S', j', r'⟩, h, rfl, rfl, rfl⟩ := h
    rw [skip_eq _ l _ _ _ h]; rfl
  | 0, .stop j' :: l, S, r, j, h => by
    simp only [skip, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | d + 1, .stop j' :: l, S, r, j, h => by
    simp only [skip, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨S', j', r'⟩, h, rfl, rfl, rfl⟩ := h
    rw [skip_eq _ l _ _ _ h]; rfl
  | d, .text _ _ :: l, S, r, j, h | d, .el _ _ _ :: l, S, r, j, h | d, .other _ :: l, S, r, j, h => by
    simp only [skip, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨S', j', r'⟩, h, rfl, rfl, rfl⟩ := h
    rw [skip_eq _ l _ _ _ h]; rfl

/-! ## The tree of containers -/

/-- `desc` from any set of containers. -/
def descF (conts : List (Nat × Nat)) (D : List Nat) : List Nat :=
  conts.foldl (fun D c => if D.contains c.2 then D ++ [c.1] else D) D

/-- Each container of `nc` was made in `e` or in an earlier one of `nc`. -/
def Under (e : Nat) (nc : List (Nat × Nat)) : Prop :=
  ∀ D : List Nat, e ∈ D → descF nc D = D ++ nc.map (·.1)

theorem descF_append (a b : List (Nat × Nat)) (D : List Nat) : descF (a ++ b) D = descF b (descF a D) := by
  simp [descF, List.foldl_append]

theorem under_nil (e : Nat) : Under e [] := fun D _ => by simp [descF]

theorem under_append {e : Nat} {a b : List (Nat × Nat)} (ha : Under e a) (hb : Under e b) :
    Under e (a ++ b) := fun D hD => by
  rw [descF_append, ha D hD, hb _ (by simp [hD])]; simp

theorem under_cons {e e' : Nat} {a : List (Nat × Nat)} (ha : Under e' a) : Under e ((e', e) :: a) :=
  fun D hD => by
    have h1 : descF ((e', e) :: a) D = descF a (D ++ [e']) := by simp [descF, hD]
    rw [h1, ha _ (by simp)]; simp

/-- The containers that existed before `r` are not under `r`. -/
theorem descF_old (r : Nat) : ∀ (l : List (Nat × Nat)), (∀ c ∈ l, c.2 < r) → descF l [r] = [r]
  | [], _ => rfl
  | c :: l, h => by
    have hc := h c (by simp)
    have h1 : descF (c :: l) [r] = descF l [r] := by
      have : ¬ c.2 = r := by omega
      simp [descF, this]
    rw [h1, descF_old r l (fun c hc => h c (by simp [hc]))]

/-! ## Steps -/

/-- What an instantiation in the container `e` over the server nodes `S` does, whether it fails or
    not. -/
structure Step (e : Nat) (S : List Nat) (st st' : St) : Prop where
  len : st.len ≤ st'.len
  nextE : st.nextE ≤ st'.nextE
  cells : st'.cells = st.cells
  lists : ∃ nc no nb nl nq nt,
    st'.conts = st.conts ++ nc ∧ st'.own = st.own ++ no ∧ st'.binds = st.binds ++ nb ∧
    st'.lis = st.lis ++ nl ∧ st'.queue = st.queue ++ nq ∧ st'.tasks = st.tasks ++ nt ∧
    Under e nc ∧ (∀ c ∈ nc, st.nextE ≤ c.1) ∧
    (∀ o ∈ no, (o.1 = e ∨ o.1 ∈ nc.map (·.1)) ∧ (st.len ≤ o.2 ∨ o.2 ∈ S)) ∧
    (∀ o ∈ nb, (o.1 = e ∨ o.1 ∈ nc.map (·.1)) ∧ (st.len ≤ o.2.1 ∨ o.2.1 ∈ S)) ∧
    (∀ o ∈ nl, o.1 = e ∨ o.1 ∈ nc.map (·.1)) ∧ (∀ o ∈ nq, o.1 = e ∨ o.1 ∈ nc.map (·.1)) ∧
    (∀ o ∈ nt, o.1 = e ∨ o.1 ∈ nc.map (·.1))
  kind : ∀ q, q < st.len → q ∉ S → st'.kind q = st.kind q
  kids : ∀ q, q < st.len → q ∉ S →
    (st'.kids q).filter (fun n => decide (n < st.len ∧ n ∉ S)) = (st.kids q).filter (fun n => decide (n ∉ S))
  fresh : ∀ q n, n ∈ st'.kids q → n ∈ st.kids q ∨ (st.len ≤ n ∧ ∃ o, (o, n) ∈ st'.own)
  good : Good st'

theorem filter_lt {st : St} (hg : Good st) (S : List Nat) (q : Nat) :
    (st.kids q).filter (fun n => decide (n < st.len ∧ n ∉ S)) = (st.kids q).filter (fun n => decide (n ∉ S)) :=
  List.filter_congr fun n hn => by simp [(hg.kids q n hn).2]

/-- A step that changes no list except by adding entries of `e`, and no node. -/
theorem Step.refl {st : St} (e : Nat) (S : List Nat) (hg : Good st) : Step e S st st :=
  ⟨Nat.le_refl _, Nat.le_refl _, rfl,
    ⟨[], [], [], [], [], [], by simp, by simp, by simp, by simp, by simp, by simp, under_nil e, by simp,
      by simp, by simp, by simp, by simp, by simp⟩,
    fun _ _ _ => rfl, fun q _ _ => filter_lt hg S q, fun _ _ h => .inl h, hg⟩

theorem Step.trans {e : Nat} {S S1 : List Nat} {a b c : St} (h : Step e S a b) (g : Step e S1 b c)
    (hS : ∀ n ∈ S1, n ∈ S) : Step e S a c := by
  obtain ⟨nc, no, nb, nl, nq, nt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h.lists
  obtain ⟨nc', no', nb', nl', nq', nt', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := g.lists
  have hlen := h.len
  have hE := h.nextE
  have ow : ∀ o, (o = e ∨ o ∈ nc.map (·.1)) → (o = e ∨ o ∈ (nc ++ nc').map (·.1)) := by
    intro o ho; rcases ho with ho | ho
    · exact .inl ho
    · exact .inr (by rw [List.map_append]; exact List.mem_append_left _ ho)
  have ow' : ∀ o, (o = e ∨ o ∈ nc'.map (·.1)) → (o = e ∨ o ∈ (nc ++ nc').map (·.1)) := by
    intro o ho; rcases ho with ho | ho
    · exact .inl ho
    · exact .inr (by rw [List.map_append]; exact List.mem_append_right _ ho)
  refine ⟨Nat.le_trans hlen g.len, Nat.le_trans hE g.nextE, g.cells.trans h.cells,
    ⟨nc ++ nc', no ++ no', nb ++ nb', nl ++ nl', nq ++ nq', nt ++ nt', by rw [g1, h1, List.append_assoc],
      by rw [g2, h2, List.append_assoc], by rw [g3, h3, List.append_assoc],
      by rw [g4, h4, List.append_assoc], by rw [g5, h5, List.append_assoc],
      by rw [g6, h6, List.append_assoc], under_append h7 g7, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, g.good⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h8 c hc
    · exact Nat.le_trans hE (g8 c hc)
  · intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact ⟨ow _ (h9 o ho).1, (h9 o ho).2⟩
    · refine ⟨ow' _ (g9 o ho).1, ?_⟩
      rcases (g9 o ho).2 with hx | hx
      · exact .inl (by omega)
      · exact .inr (hS _ hx)
  · intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact ⟨ow _ (h10 o ho).1, (h10 o ho).2⟩
    · refine ⟨ow' _ (g10 o ho).1, ?_⟩
      rcases (g10 o ho).2 with hx | hx
      · exact .inl (by omega)
      · exact .inr (hS _ hx)
  · intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact ow _ (h11 o ho)
    · exact ow' _ (g11 o ho)
  · intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact ow _ (h12 o ho)
    · exact ow' _ (g12 o ho)
  · intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact ow _ (h13 o ho)
    · exact ow' _ (g13 o ho)
  · intro q hq hqS
    rw [g.kind q (by omega) (fun hm => hqS (hS q hm)), h.kind q hq hqS]
  · intro q hq hqS
    have e1 := g.kids q (by omega) (fun hm => hqS (hS q hm))
    have e2 := h.kids q hq hqS
    have e3 := congrArg (List.filter (fun n => decide (n < a.len ∧ n ∉ S))) e1
    rw [List.filter_filter, List.filter_filter] at e3
    rw [← e2]
    refine Eq.trans ?_ (e3.trans ?_)
    · refine List.filter_congr fun n _ => ?_
      by_cases h1 : n < a.len <;> by_cases h2 : n ∈ S <;> simp [h1, h2]
      exact ⟨by omega, fun hm => h2 (hS n hm)⟩
    · refine List.filter_congr fun n _ => ?_
      by_cases h1 : n < a.len <;> by_cases h2 : n ∈ S <;> simp [h1, h2]
      exact fun hm => h2 (hS n hm)
  · intro q n hn
    rcases g.fresh q n hn with hn | ⟨hn, o, ho⟩
    · rcases h.fresh q n hn with hn | ⟨hn, o, ho⟩
      · exact .inl hn
      · exact .inr ⟨hn, o, by rw [g2]; exact List.mem_append_left _ ho⟩
    · exact .inr ⟨by omega, o, ho⟩

/-- A step over fewer server nodes is one over more. -/
theorem Step.mono {e : Nat} {S S1 : List Nat} {a b : St} (hg : Good a) (g : Step e S1 a b)
    (hS : ∀ n ∈ S1, n ∈ S) : Step e S a b :=
  (Step.refl e S hg).trans g hS

/-- What is made in a new container of `e` is made under `e`. -/
theorem Step.wrap {S : List Nat} {st st' : St} {x : Env}
    (h : Step st.nextE S (st.cont x) st') : Step x.e S st st' := by
  obtain ⟨nc, no, nb, nl, nq, nt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h.lists
  have hE := h.nextE
  simp only [St.cont] at h1 h2 h3 h4 h5 h6 h8 h9 h10 hE
  have ow : ∀ o, (o = st.nextE ∨ o ∈ nc.map (·.1)) → (o = x.e ∨ o ∈ ((st.nextE, x.e) :: nc).map (·.1)) := by
    intro o ho
    rcases ho with ho | ho
    · exact .inr (by simp [ho])
    · exact .inr (List.mem_cons_of_mem _ ho)
  exact ⟨h.len, by omega, h.cells,
    ⟨(st.nextE, x.e) :: nc, no, nb, nl, nq, nt, by rw [h1]; simp, h2, h3, h4, h5, h6, under_cons h7,
      by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Nat.le_refl _
        · have := h8 c hc; omega,
      fun o ho => ⟨ow _ (h9 o ho).1, (h9 o ho).2⟩, fun o ho => ⟨ow _ (h10 o ho).1, (h10 o ho).2⟩,
      fun o ho => ow _ (h11 o ho), fun o ho => ow _ (h12 o ho), fun o ho => ow _ (h13 o ho)⟩,
    h.kind, h.kids, h.fresh, h.good⟩

/-! ## The primitive steps -/

theorem good_cont {st : St} {x : Env} (hg : Good st) (he : x.e < st.nextE) : Good (st.cont x) := by
  refine ⟨hg.kids, ?_, fun o ho => ?_, fun o ho => ?_, fun o ho => ?_, fun o ho => ?_, fun o ho => ?_⟩
  · intro c hc
    simp only [St.cont, List.mem_append, List.mem_singleton] at hc ⊢
    rcases hc with hc | rfl
    · have := hg.conts c hc; omega
    · exact ⟨by simp, by simp; omega⟩
  · have := hg.own o ho; exact ⟨by simp only [St.cont]; omega, this.2⟩
  · have := hg.binds o ho; exact ⟨by simp only [St.cont]; omega, this.2⟩
  · have := hg.lis o ho; simp only [St.cont]; omega
  · have := hg.queue o ho; simp only [St.cont]; omega
  · have := hg.tasks o ho; exact ⟨by simp only [St.cont]; omega, by simp only [St.cont]; omega, this.2.2⟩

theorem good_root {st : St} (hg : Good st) : Good st.root := by
  refine ⟨hg.kids, ?_, fun o ho => ?_, fun o ho => ?_, fun o ho => ?_, fun o ho => ?_, fun o ho => ?_⟩
  · intro c hc
    simp only [St.root, List.mem_append, List.mem_singleton] at hc ⊢
    rcases hc with hc | rfl
    · have := hg.conts c hc; omega
    · simp
  · have := hg.own o ho; exact ⟨by simp only [St.root]; omega, this.2⟩
  · have := hg.binds o ho; exact ⟨by simp only [St.root]; omega, this.2⟩
  · have := hg.lis o ho; simp only [St.root]; omega
  · have := hg.queue o ho; simp only [St.root]; omega
  · have := hg.tasks o ho; exact ⟨by simp only [St.root]; omega, by simp only [St.root]; omega, this.2.2⟩

theorem mem_insB {a : Option Nat} {n m : Nat} {l : List Nat} : m ∈ insB a n l ↔ m = n ∨ m ∈ l := by
  cases a with
  | none => simp [insB, or_comm]
  | some j =>
    have h : m ∈ l ↔ m ∈ l.takeWhile (· != j) ∨ m ∈ l.dropWhile (· != j) := by
      rw [← List.mem_append, List.takeWhile_append_dropWhile]
    simp only [insB, List.mem_append, List.mem_cons, h]
    constructor
    · rintro (h | h | h) <;> simp [h]
    · rintro (h | h | h) <;> simp [h]

theorem filter_insB {a : Option Nat} {n : Nat} {l : List Nat} {f : Nat → Bool} (h : f n = false) :
    (insB a n l).filter f = l.filter f := by
  cases a with
  | none => simp [insB, h]
  | some j =>
    simp only [insB, List.filter_append, List.filter_cons, h]
    rw [ite_eq_right (by simp), ← List.filter_append, List.takeWhile_append_dropWhile]

theorem add_step {st : St} {x : Env} (S : List Nat) (at_ : Option Nat) (k : NK) (hg : Good st)
    (he : x.e < st.nextE) (hp : x.p < st.len) : Step x.e S st (st.add x at_ k) := by
  have hkid : ∀ q n, n ∈ (st.add x at_ k).kids q → n ∈ st.kids q ∨ (q = x.p ∧ n = st.len) := by
    intro q n hn
    simp only [St.add, upd] at hn
    split at hn
    · rename_i hq; subst hq
      rcases mem_insB.mp hn with rfl | hn
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl hn
    · exact .inl hn
  refine ⟨Nat.le_succ _, Nat.le_refl _, rfl,
    ⟨[], [(x.e, st.len)], [], [], [], [], by simp [St.add], by simp [St.add], by simp [St.add],
      by simp [St.add], by simp [St.add], by simp [St.add], under_nil _, by simp, by simp, by simp,
      by simp, by simp, by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro q hq _
    have : q ≠ st.len := by omega
    simp [St.add, upd, this]
  · intro q hq _
    rw [← filter_lt hg]
    simp only [St.add, upd]
    split
    · rename_i hq; subst hq
      exact filter_insB (by simp)
    · rfl
  · intro q n hn
    rcases hkid q n hn with hn | ⟨_, rfl⟩
    · exact .inl hn
    · exact .inr ⟨Nat.le_refl _, x.e, by simp [St.add]⟩
  · refine ⟨?_, hg.conts, ?_, fun o ho => ?_, hg.lis, hg.queue, fun o ho => ?_⟩
    · intro q n hn
      rcases hkid q n hn with hn | ⟨rfl, rfl⟩
      · have := hg.kids q n hn; exact ⟨this.1, by simp only [St.add]; omega⟩
      · exact ⟨hp, by simp only [St.add]; omega⟩
    · intro o ho
      simp only [St.add, List.mem_append, List.mem_singleton] at ho ⊢
      rcases ho with ho | rfl
      · have := hg.own o ho; omega
      · exact ⟨he, by simp⟩
    · have := hg.binds o ho; exact ⟨this.1, by simp only [St.add]; omega⟩
    · have := hg.tasks o ho
      exact ⟨this.1, this.2.1, by simp only [St.add]; omega,
        fun j hj => by have := this.2.2.2.1 j hj; simp only [St.add]; omega,
        okC_mono (Nat.le_succ _) _ this.2.2.2.2⟩

/-- The owned nodes `ns` of `S` are recorded. -/
theorem claims_step {st : St} {x : Env} (S ns : List Nat) (hg : Good st) (he : x.e < st.nextE)
    (hS : ∀ n ∈ ns, n ∈ S) (hl : ∀ n ∈ S, n < st.len) :
    Step x.e S st { st with own := st.own ++ ns.map (x.e, ·) } := by
  refine ⟨Nat.le_refl _, Nat.le_refl _, rfl,
    ⟨[], ns.map (x.e, ·), [], [], [], [], by simp, rfl, by simp, by simp, by simp, by simp, under_nil _,
      by simp, ?_, by simp, by simp, by simp, by simp⟩, fun _ _ _ => rfl, fun q _ _ => filter_lt hg S q,
    fun _ _ h => .inl h, ⟨hg.kids, hg.conts, ?_, hg.binds, hg.lis, hg.queue, hg.tasks⟩⟩
  · intro o ho
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ho
    exact ⟨.inl rfl, .inr (hS n hn)⟩
  · intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact hg.own o ho
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ho
      exact ⟨he, hl n (hS n hn)⟩

theorem claim_step {st : St} {x : Env} (S : List Nat) (n : Nat) (hg : Good st) (he : x.e < st.nextE)
    (hS : n ∈ S) (hl : ∀ n ∈ S, n < st.len) : Step x.e S st (st.claim x n) :=
  claims_step S [n] hg he (by simpa using hS) hl

theorem setText_step {st : St} (e : Nat) (S : List Nat) (i : Nat) (k : NK) (hg : Good st) (hS : i ∈ S) :
    Step e S st { st with kind := upd st.kind i k } := by
  have r := Step.refl e S hg
  refine ⟨r.len, r.nextE, rfl, r.lists, ?_, r.kids, r.fresh,
    ⟨hg.kids, hg.conts, hg.own, hg.binds, hg.lis, hg.queue, hg.tasks⟩⟩
  intro q _ hq
  have : q ≠ i := fun h => hq (h ▸ hS)
  simp [upd, this]

theorem bind_step {st : St} {x : Env} (S : List Nat) (n : Nat) (e : Ex) (hg : Good st)
    (he : x.e < st.nextE) (hn : n < st.len) (hS : n ∈ S) : Step x.e S st (st.bind x n e) := by
  cases e with
  | lit s => exact Step.refl _ _ hg
  | cell c =>
    refine ⟨Nat.le_refl _, Nat.le_refl _, rfl,
      ⟨[], [], [(x.e, n, c)], [], [], [], by simp [St.bind], by simp [St.bind], rfl, by simp [St.bind],
        by simp [St.bind], by simp [St.bind], under_nil _, by simp, by simp, by simp [hS], by simp, by simp,
        by simp⟩, fun _ _ _ => rfl, fun q _ _ => filter_lt hg S q, fun _ _ h => .inl h,
      ⟨hg.kids, hg.conts, hg.own, ?_, hg.lis, hg.queue, hg.tasks⟩⟩
    intro o ho
    simp only [St.bind, List.mem_append, List.mem_singleton] at ho ⊢
    rcases ho with ho | rfl
    · exact hg.binds o ho
    · exact ⟨he, hn⟩

/-- A new text node with its text effect. -/
theorem addText_step {st : St} {x : Env} (S : List Nat) (at_ : Option Nat) (v : String) (e : Ex)
    (hg : Good st) (he : x.e < st.nextE) (hp : x.p < st.len) :
    Step x.e S st ((st.add x at_ (.text v)).bind x st.len e) := by
  have h := add_step S at_ (.text v) hg he hp
  cases e with
  | lit s => exact h
  | cell c =>
    obtain ⟨nc, no, nb, nl, nq, nt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h.lists
    refine ⟨h.len, h.nextE, h.cells,
      ⟨nc, no, nb ++ [(x.e, st.len, c)], nl, nq, nt, h1, h2, ?_, h4, h5, h6, h7, h8, h9, ?_, h11, h12, h13⟩,
      h.kind, h.kids, h.fresh, ⟨h.good.kids, h.good.conts, h.good.own, ?_, h.good.lis, h.good.queue,
        h.good.tasks⟩⟩
    · simp only [St.bind, h3, List.append_assoc]
    · intro o ho
      rcases List.mem_append.mp ho with ho | ho
      · exact h10 o ho
      · simp only [List.mem_singleton] at ho; subst ho
        exact ⟨.inl rfl, .inl (Nat.le_refl _)⟩
    · intro o ho
      simp only [St.bind, List.mem_append, List.mem_singleton] at ho ⊢
      rcases ho with ho | rfl
      · exact h.good.binds o ho
      · exact ⟨he, by simp [St.add]⟩

theorem lis_step {st : St} {x : Env} (S : List Nat) (l : Glob × String × String) (hg : Good st)
    (he : x.e < st.nextE) : Step x.e S st { st with lis := st.lis ++ [(x.e, l)] } := by
  refine ⟨Nat.le_refl _, Nat.le_refl _, rfl,
    ⟨[], [], [], [(x.e, l)], [], [], by simp, by simp, by simp, rfl, by simp, by simp, under_nil _,
      by simp, by simp, by simp, by simp, by simp, by simp⟩, fun _ _ _ => rfl,
    fun q _ _ => filter_lt hg S q, fun _ _ h => .inl h,
    ⟨hg.kids, hg.conts, hg.own, hg.binds, ?_, hg.queue, hg.tasks⟩⟩
  intro o ho
  rcases List.mem_append.mp ho with ho | ho
  · exact hg.lis o ho
  · simp only [List.mem_singleton] at ho; subst ho; exact he

theorem queue_step {st : St} {x : Env} (S : List Nat) (l : Q) (hg : Good st)
    (he : x.e < st.nextE) : Step x.e S st { st with queue := st.queue ++ [(x.e, l)] } := by
  refine ⟨Nat.le_refl _, Nat.le_refl _, rfl,
    ⟨[], [], [], [], [(x.e, l)], [], by simp, by simp, by simp, by simp, rfl, by simp, under_nil _,
      by simp, by simp, by simp, by simp, by simp, by simp⟩, fun _ _ _ => rfl,
    fun q _ _ => filter_lt hg S q, fun _ _ h => .inl h,
    ⟨hg.kids, hg.conts, hg.own, hg.binds, hg.lis, ?_, hg.tasks⟩⟩
  intro o ho
  rcases List.mem_append.mp ho with ho | ho
  · exact hg.queue o ho
  · simp only [List.mem_singleton] at ho; subst ho; exact he

theorem sched_step {st : St} {x : Env} (S : List Nat) (tag : String) (tr : Option Bool) (hg : Good st)
    (he : x.e < st.nextE) : Step x.e S st (st.sched x tag tr) := by
  unfold St.sched
  split
  · split
    · exact queue_step S _ hg he
    · exact Step.refl _ _ hg
  · exact Step.refl _ _ hg

theorem task_step {st : St} {x : Env} (S : List Nat) (t : Task) (hg : Good st) (he : x.e < st.nextE)
    (ht : t.env.e < st.nextE ∧ t.env.p < st.len ∧ (∀ j, t.env.before = some j → j < st.len) ∧
      okC t.env.p st.len t.cur) : Step x.e S st { st with tasks := st.tasks ++ [(x.e, t)] } := by
  refine ⟨Nat.le_refl _, Nat.le_refl _, rfl,
    ⟨[], [], [], [], [], [(x.e, t)], by simp, by simp, by simp, by simp, by simp, rfl, under_nil _,
      by simp, by simp, by simp, by simp, by simp, by simp⟩, fun _ _ _ => rfl,
    fun q _ _ => filter_lt hg S q, fun _ _ h => .inl h,
    ⟨hg.kids, hg.conts, hg.own, hg.binds, hg.lis, hg.queue, ?_⟩⟩
  intro o ho
  rcases List.mem_append.mp ho with ho | ho
  · exact hg.tasks o ho
  · simp only [List.mem_singleton] at ho; subst ho; exact ⟨he, ht⟩

theorem good_detach {st : St} (ns : List Nat) (hg : Good st) : Good (st.detach ns) :=
  ⟨fun q n hn => hg.kids q n (List.mem_filter.mp hn).1, hg.conts, hg.own, hg.binds, hg.lis, hg.queue, hg.tasks⟩

theorem detach_step {st : St} (e : Nat) (S ns : List Nat) (hg : Good st) (hS : ∀ n ∈ ns, n ∈ S) :
    Step e S st (st.detach ns) := by
  have r := Step.refl e S hg
  refine ⟨r.len, r.nextE, rfl, r.lists, r.kind, ?_, fun q n hn => .inl (List.mem_filter.mp hn).1,
    good_detach ns hg⟩
  intro q _ _
  rw [← filter_lt hg]
  simp only [St.detach, List.filter_filter]
  refine List.filter_congr fun n _ => ?_
  by_cases h1 : n ∈ S
  · simp [h1]
  · have : n ∉ ns := fun h => h1 (hS n h)
    simp [h1, this]

/-- The warnings and the log are not part of a step. -/
theorem Step.warnLog {e : Nat} {S : List Nat} {a b : St} (h : Step e S a b) (w l : List String) :
    Step e S a { b with warns := w, log := l } :=
  ⟨h.len, h.nextE, h.cells, h.lists, h.kind, h.kids, h.fresh,
    ⟨h.good.kids, h.good.conts, h.good.own, h.good.binds, h.good.lis, h.good.queue, h.good.tasks⟩⟩

theorem failed_step {st : St} {x : Env} (S : List Nat) (at_ : Option Nat) (f : String) (hg : Good st)
    (he : x.e < st.nextE) (hp : x.p < st.len) :
    Step x.e S st (st.failed x at_ f) := by
  have h1 := add_step S at_ (.el "em") hg he hp
  exact h1.trans (add_step (x := { x with p := st.len }) S none (.text f) h1.good he (by simp [St.add]))
    (fun _ h => h)

/-! ## DestroyEffect -/

theorem filter_owned {α : Type} (D : List Nat) (l nl : List (Nat × α))
    (h : ∀ o ∈ l, o.1 ∉ D) (h' : ∀ o ∈ nl, o.1 ∈ D) :
    (l ++ nl).filter (fun o => !D.contains o.1) = l := by
  rw [List.filter_append, List.filter_eq_self.mpr (fun o ho => by simp [h o ho]),
    List.filter_eq_nil_iff.mpr (fun o ho => by simp [h' o ho]), List.append_nil]

/-- **Destroying the container of an instantiation** (api.mount.throw, api.mount.throw-cleanup,
    api.hydrate.recover-cleanup): when `st'` comes from `st` by making the container `st.nextE`
    (in an existing one, or as a root) and an instantiation in it, then after `destroy` the lists of
    containers, owned nodes, text effects, listeners, callbacks, intros and waiting content are those
    of `st`; every node that the instantiation inserted is removed; and what is left of the
    children of a node is what `st'` had without the nodes that were owned by the
    instantiation. -/
theorem destroy_step {S : List Nat} {st st' : St} {par : Nat} (hg : Good st)
   
    (h : Step st.nextE S { st with nextE := st.nextE + 1, conts := st.conts ++ [(st.nextE, par)] } st') :
    ((st'.destroy st.nextE).conts = st.conts ∧ (st'.destroy st.nextE).own = st.own ∧
      (st'.destroy st.nextE).binds = st.binds ∧ (st'.destroy st.nextE).lis = st.lis ∧
      (st'.destroy st.nextE).queue = st.queue ∧ (st'.destroy st.nextE).tasks = st.tasks) ∧
    ∃ N : List Nat, (∀ q, (st'.destroy st.nextE).kids q = (st'.kids q).filter (fun n => !N.contains n)) ∧
      (∀ n ∈ N, st.len ≤ n ∨ n ∈ S) ∧ (∀ q n, n ∈ st'.kids q → st.len ≤ n → n ∈ N) := by
  obtain ⟨nc, no, nb, nl, nq, nt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h.lists
  simp only at h1 h2 h3 h4 h5 h6 h8 h9
  generalize hD : desc st'.conts st.nextE = D
  have hdesc : ∃ D0, D = D0 ++ nc.map (·.1) ∧ st.nextE ∈ D0 ∧ ∀ n ∈ D0, n = st.nextE := by
    have e : desc st'.conts st.nextE = descF nc (descF [(st.nextE, par)] (descF st.conts [st.nextE])) := by
      rw [h1, ← descF_append, ← descF_append, ← List.append_assoc]; rfl
    rw [descF_old _ _ (fun c hc => (hg.conts c hc).2)] at e
    rw [hD] at e
    by_cases hpe : par = st.nextE
    · refine ⟨[st.nextE, st.nextE], ?_, by simp, by simp⟩
      rw [e, show descF [(st.nextE, par)] [st.nextE] = [st.nextE, st.nextE] by simp [descF, hpe],
        h7 _ (by simp)]
    · refine ⟨[st.nextE], ?_, by simp, by simp⟩
      rw [e, show descF [(st.nextE, par)] [st.nextE] = [st.nextE] by simp [descF, hpe], h7 _ (by simp)]
  obtain ⟨D0, hDe, hD0, hD1⟩ := hdesc
  have hin : ∀ o, (o = st.nextE ∨ o ∈ nc.map (·.1)) → o ∈ D := by
    intro o ho
    rw [hDe]
    rcases ho with rfl | ho
    · exact List.mem_append_left _ hD0
    · exact List.mem_append_right _ ho
  have hout : ∀ o, o < st.nextE → o ∉ D := by
    intro o ho hm
    rw [hDe] at hm
    rcases List.mem_append.mp hm with hm | hm
    · have := hD1 o hm; omega
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      have := h8 c hc; omega
  have ho : st'.own.filter (fun o => D.contains o.1) = no := by
    rw [h2, List.filter_append, List.filter_eq_nil_iff.mpr (fun o ho => by simp [hout _ (hg.own o ho).1]),
      List.filter_eq_self.mpr (fun o ho => by simp [hin _ (h9 o ho).1]), List.nil_append]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, no.map (·.2), ?_, ?_, ?_⟩
  · simp only [St.destroy, hD]
    rw [h1, List.append_assoc]
    refine filter_owned D _ _ (fun o ho => hout _ (hg.conts o ho).1) (fun o ho => ?_)
    rcases List.mem_append.mp ho with ho | ho
    · simp only [List.mem_singleton] at ho; subst ho; exact hin _ (.inl rfl)
    · exact hin _ (.inr (List.mem_map_of_mem ho))
  · simp only [St.destroy, hD, h2]
    exact filter_owned D _ _ (fun o ho => hout _ (hg.own o ho).1) (fun o ho => hin _ (h9 o ho).1)
  · simp only [St.destroy, hD, h3]
    exact filter_owned D _ _ (fun o ho => hout _ (hg.binds o ho).1) (fun o ho => hin _ (h10 o ho).1)
  · simp only [St.destroy, hD, h4]
    exact filter_owned D _ _ (fun o ho => hout _ (hg.lis o ho)) (fun o ho => hin _ (h11 o ho))
  · simp only [St.destroy, hD, h5]
    exact filter_owned D _ _ (fun o ho => hout _ (hg.queue o ho)) (fun o ho => hin _ (h12 o ho))
  · simp only [St.destroy, hD, h6]
    exact filter_owned D _ _ (fun o ho => hout _ (hg.tasks o ho).1) (fun o ho => hin _ (h13 o ho))
  · intro q
    simp only [St.destroy, hD, ho, St.detach]
  · intro n hn
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hn
    exact (h9 o ho).2
  · intro q n hn hlen
    rcases h.fresh q n hn with hn | ⟨_, o, ho⟩
    · exact absurd (hg.kids q n hn).2 (by omega)
    · rw [h2] at ho
      rcases List.mem_append.mp ho with ho | ho
      · exact absurd (hg.own _ ho).2 (by simp; omega)
      · exact List.mem_map.mpr ⟨_, ho, rfl⟩

/-- After `destroy`, the state is well formed. -/
theorem destroy_good {S : List Nat} {st st' : St} {par : Nat}
    (h : Step st.nextE S { st with nextE := st.nextE + 1, conts := st.conts ++ [(st.nextE, par)] } st') :
    Good (st'.destroy st.nextE) := by
  have g := h.good
  refine ⟨fun q n hn => g.kids q n (List.mem_filter.mp hn).1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro o ho <;> have ho := (List.mem_filter.mp ho).1
  · exact g.conts o ho
  · exact g.own o ho
  · exact g.binds o ho
  · exact g.lis o ho
  · exact g.queue o ho
  · exact g.tasks o ho

/-- An instantiation in a new container that is destroyed is a step that makes nothing. -/
theorem destroyed_step {S : List Nat} {st st' : St} {par : Nat} (e : Nat) (hg : Good st)
   
    (h : Step st.nextE S { st with nextE := st.nextE + 1, conts := st.conts ++ [(st.nextE, par)] } st') :
    Step e S st (st'.destroy st.nextE) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, N, h7, h8, h9⟩ := destroy_step hg h
  have hE := h.nextE
  simp only at hE
  refine ⟨h.len, by simp only [St.destroy, St.detach]; omega, h.cells,
    ⟨[], [], [], [], [], [], by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
      by simp [h6], under_nil e, by simp, by simp, by simp, by simp, by simp, by simp⟩, h.kind, ?_, ?_,
    destroy_good h⟩
  · intro q hq hqS
    rw [← h.kids q hq hqS, h7, List.filter_filter]
    refine List.filter_congr fun n _ => ?_
    by_cases ha : n < st.len <;> by_cases hb : n ∈ S <;> simp [ha, hb]
    intro hm
    rcases h8 n hm with h | h
    · omega
    · exact hb h
  · intro q n hn
    rw [h7] at hn
    obtain ⟨hn, hN⟩ := List.mem_filter.mp hn
    rcases h.fresh q n hn with hn' | ⟨hn', _⟩
    · exact .inl hn'
    · simp [h9 q n hn hn'] at hN

/-! ## Every instantiation is a step -/

/-- The cursor after a step: the rest of the cursor before it. -/
def Rest (lo hi : Nat) (c c' : Cur) : Prop :=
  (∀ n ∈ ids c', n ∈ ids c) ∧ okC lo hi c' ∧ (c = none ↔ c' = none)

theorem Rest.refl {lo hi : Nat} {c : Cur} (h : okC lo hi c) : Rest lo hi c c :=
  ⟨fun _ h => h, h, Iff.rfl⟩

theorem Rest.tail {lo hi : Nat} {t : DT} {r : List DT} (h : okC lo hi (some (t :: r))) :
    Rest lo hi (some (t :: r)) (some r) :=
  ⟨fun n hn => by simp only [ids, deepL, List.mem_append] at hn ⊢; exact .inr hn, h.2, by simp⟩

theorem Rest.skipped {lo hi : Nat} {t : DT} {r S r' : List DT} {j : Nat}
    (h : okC lo hi (some (t :: r))) (hs : skip 0 r = some (S, j, r')) :
    Rest lo hi (some (t :: r)) (some r') ∧ (∀ n ∈ deepL S, n ∈ ids (some (t :: r))) ∧
      j ∈ ids (some (t :: r)) ∧ okL lo hi S := by
  have e := skip_eq _ _ _ _ _ hs
  subst e
  simp only [okC, okL, okL_append] at h
  refine ⟨⟨?_, h.2.2.2, by simp⟩, ?_, ?_, h.2.1⟩
  · intro n hn; simp only [ids, deepL, deepL_append, List.mem_append] at hn ⊢; simp [hn]
  · intro n hn; simp only [ids, deepL, deepL_append, List.mem_append] at hn ⊢; simp [hn]
  · simp [ids, deepL, deepL_append, deep]

/-- The state after a mismatch differs in the warnings only. -/
theorem mism_step {e : Nat} {S : List Nat} {a b : St} (h : Step e S a b) : Step e S a (mism b).1 :=
  h.warnLog _ _

/-- What the induction says about a result. -/
def Fine (x : Env) (c : Cur) (st : St) (r : R) : Prop :=
  Step x.e (ids c) st r.1 ∧ ∀ c', r.2 = .ok c' → Rest x.p st.len c c'

theorem fine_mism {x : Env} {c : Cur} {a b : St} (h : Step x.e (ids c) a b) : Fine x c a (mism b) :=
  ⟨mism_step h, fun _ h => by simp [mism] at h⟩

theorem close_fine {x : Env} {c : Cur} {a : St} {r : R} (hl : ∀ n ∈ ids c, n < a.len)
    (he : x.e < a.nextE) (h : Fine x c a r) : Fine x c a (close x r) := by
  obtain ⟨b, o⟩ := r
  obtain ⟨h1, h2⟩ := h
  cases o with
  | error e => exact ⟨h1, fun _ h => by simp [close, R.next] at h⟩
  | ok c' =>
    have hr := h2 c' rfl
    have hE : a.nextE ≤ b.nextE := h1.nextE
    have hL : a.len ≤ b.len := h1.len
    simp only [close, R.next]
    split
    · rename_i j r'
      refine ⟨h1.trans (claim_step _ j h1.good (Nat.lt_of_lt_of_le he hE) (hr.1 j (by simp [ids, deepL, deep]))
        (fun n hn => ?_)) (fun _ h => h), fun c'' hc => ?_⟩
      · exact Nat.lt_of_lt_of_le (hl n hn) hL
      · simp only [Except.ok.injEq] at hc; subst hc
        exact ⟨fun n hn => hr.1 n (by simp only [ids, deepL, List.mem_append] at hn ⊢; exact .inr hn),
          hr.2.1.2, by have := hr.2.2; simp at this ⊢; exact this⟩
    · refine ⟨h1, fun c'' hc => ?_⟩
      simp only [Except.ok.injEq] at hc; subst hc; exact hr
    · exact fine_mism h1

mutual
/-- **Every instantiation of a node is a step**, whether it creates or claims, succeeds or fails. -/
theorem inst_step : ∀ (t : Tm) (x : Env) (c : Cur) (st : St), Good st → x.e < st.nextE → x.p < st.len →
    (∀ j, x.before = some j → j < st.len) → okC x.p st.len c → Fine x c st (inst x t c st)
  | .text e, x, c, st, hg, he, hp, hb, hc => by
    have hl := fun n hn => (okC_ids c hc n hn).2
    simp only [inst]
    split
    · rename_i i s r
      have hi : i ∈ ids (some (.text i s :: r)) := by simp [ids, deepL, deep]
      have s1 := setText_step x.e (ids (some (.text i s :: r))) i (.text (e.val st.cells)) hg hi
      have s2 := claim_step (x := x) (ids (some (.text i s :: r))) i s1.good he hi hl
      have s3 := bind_step (x := x) (ids (some (.text i s :: r))) i e s2.good he (hl i hi) hi
      refine ⟨(s1.trans s2 (fun _ h => h)).trans s3 (fun _ h => h), fun c' h => ?_⟩
      simp only [Except.ok.injEq] at h; subst h; exact Rest.tail hc
    · refine ⟨addText_step _ _ _ _ hg he hp, fun c' h => ?_⟩
      simp only [Except.ok.injEq] at h; subst h; exact Rest.refl hc
  | .html s, x, c, st, hg, he, hp, hb, hc => by
    have hl := fun n hn => (okC_ids c hc n hn).2
    simp only [inst]
    split
    · refine ⟨add_step _ _ _ hg he hp, fun c' h => ?_⟩
      simp only [Except.ok.injEq] at h; subst h; exact Rest.refl hc
    · rename_i i r
      split
      · rename_i S j r' hs
        obtain ⟨h1, h2, h3, h4⟩ := Rest.skipped hc hs
        have s1 := claim_step (x := x) _ i hg he (by simp [ids, deepL, deep]) hl
        have s2 := claim_step (x := x) _ j s1.good he h3 hl
        have s3 := claims_step (x := x) _ (deepL S) s2.good he h2 hl
        refine ⟨((s1.trans s2 (fun _ h => h)).trans s3 (fun _ h => h)).warnLog _ _, fun c' h => ?_⟩
        simp only [Except.ok.injEq] at h; subst h; exact h1
      · exact fine_mism (Step.refl _ _ hg)
    · exact fine_mism (Step.refl _ _ hg)
  | .el tag tr kids, x, c, st, hg, he, hp, hb, hc => by
    have hl := fun n hn => (okC_ids c hc n hn).2
    simp only [inst]
    split
    · have s1 := add_step (x := x) (ids none) x.before (.el tag) hg he hp
      have s2 := sched_step (x := x) (ids none) tag tr s1.good he
      have s12 := s1.trans s2 (fun _ h => h)
      have hlen : st.len < ((st.add x x.before (.el tag)).sched x tag tr).len := by
        have := s2.len; simp only [St.add] at this ⊢; omega
      have ih := instL_step kids { x with p := st.len, before := none } none _ s2.good
        (Nat.lt_of_lt_of_le he s12.nextE) hlen (by simp) trivial
      cases hr : instL { x with p := st.len, before := none } kids none
          ((st.add x x.before (.el tag)).sched x tag tr) with
      | mk b o =>
        rw [hr] at ih
        cases o with
        | error e => exact ⟨s12.trans ih.1 (fun _ h => h), fun _ h => by simp [R.next] at h⟩
        | ok c' =>
          refine ⟨s12.trans ih.1 (fun _ h => h), fun c' h => ?_⟩
          simp only [R.next, Except.ok.injEq] at h; subst h; exact Rest.refl trivial
    · rename_i i tg S r
      have hi : i ∈ ids (some (.el i tg S :: r)) := by simp [ids, deepL, deep]
      have s1 := claim_step (x := x) _ i hg he hi hl
      have s2 := sched_step (x := x) (ids (some (.el i tg S :: r))) tag tr s1.good he
      have s12 := s1.trans s2 (fun _ h => h)
      have hlen : st.len ≤ ((st.claim x i).sched x tag tr).len := s12.len
      have hS : okL i st.len S := hc.1.2.2
      have ih := instL_step kids { x with p := i, before := none } (some S) _ s2.good
        (Nat.lt_of_lt_of_le he s12.nextE) (Nat.lt_of_lt_of_le (hl i hi) hlen) (by simp)
        (okL_mono (Nat.le_refl i) hlen S hS)
      have hsub : ∀ n ∈ ids (some S), n ∈ ids (some (.el i tg S :: r)) := by
        intro n hn; simp only [ids, deepL, deep, List.mem_append, List.mem_cons] at hn ⊢; simp [hn]
      cases hr : instL { x with p := i, before := none } kids (some S) ((st.claim x i).sched x tag tr) with
      | mk b o =>
        rw [hr] at ih
        have s3 := s12.trans ih.1 hsub
        cases o with
        | error e => exact ⟨s3, fun _ h => by simp [R.next] at h⟩
        | ok c' =>
          simp only [R.next]
          split
          · refine ⟨s3, fun c' h => ?_⟩
            simp only [Except.ok.injEq] at h; subst h; exact Rest.tail hc
          · exact fine_mism s3
    · exact fine_mism (Step.refl _ _ hg)
  | .on g t h, x, c, st, hg, he, hp, hb, hc => by
    simp only [inst]
    refine ⟨lis_step _ _ hg he, fun c' h => ?_⟩
    simp only [Except.ok.injEq] at h; subst h; exact Rest.refl hc
  | .eff h, x, c, st, hg, he, hp, hb, hc => by
    simp only [inst]
    refine ⟨queue_step _ _ hg he, fun c' h => ?_⟩
    simp only [Except.ok.injEq] at h; subst h; exact Rest.refl hc
  | .say s, x, c, st, hg, he, hp, hb, hc => by
    simp only [inst]
    refine ⟨(Step.refl _ _ hg).warnLog _ _, fun c' h => ?_⟩
    simp only [Except.ok.injEq] at h; subst h; exact Rest.refl hc
  | .throws e, x, c, st, hg, he, hp, hb, hc => by
    simp only [inst]
    exact ⟨Step.refl _ _ hg, fun c' h => by simp at h⟩
  | .keys ks, x, c, st, hg, he, hp, hb, hc => by
    simp only [inst]
    split
    · refine ⟨Step.refl _ _ hg, fun c' h => ?_⟩
      simp only [Except.ok.injEq] at h; subst h; exact Rest.refl hc
    · exact ⟨Step.refl _ _ hg, fun c' h => by simp at h⟩
  | .block b kids, x, c, st, hg, he, hp, hb, hc => by
    have hl := fun n hn => (okC_ids c hc n hn).2
    simp only [inst]
    split
    · have ih := instL_step kids { x with e := st.nextE, inner := some false } none (st.cont x)
        (good_cont hg he) (by simp [St.cont]) hp hb trivial
      exact ⟨ih.1.wrap, ih.2⟩
    · rename_i i b' r
      have hi : i ∈ ids (some (.start i b' :: r)) := by simp [ids, deepL, deep]
      have s1 := claim_step (x := x) _ i hg he hi hl
      split
      · have ih := instL_step kids { x with e := (st.claim x i).nextE, inner := some false } (some r)
          ((st.claim x i).cont x) (good_cont s1.good he) (by simp [St.cont]) hp hb hc.2
        have hsub : ∀ n ∈ ids (some r), n ∈ ids (some (.start i b' :: r)) := (Rest.tail hc).1
        refine close_fine hl he ⟨s1.trans ih.1.wrap hsub, fun c' h => ?_⟩
        have := ih.2 c' h
        exact ⟨fun n hn => hsub n (this.1 n hn), this.2.1, by simpa using this.2.2⟩
      · split
        · rename_i S j r' hs
          obtain ⟨h1, h2, h3, h4⟩ := Rest.skipped hc hs
          have s2 := claim_step (x := x) _ j s1.good he h3 hl
          have s3 := detach_step x.e (ids (some (.start i b' :: r))) (deepL S) s2.good h2
          have s123 := (s1.trans s2 (fun _ h => h)).trans s3 (fun _ h => h)
          have ih := instL_step kids { x with e := st.nextE, inner := some false, before := some j } none
            ((((st.claim x i).claim x j).detach (deepL S)).cont x) (good_cont s3.good he) (by simp [St.cont, St.detach, St.claim]) hp
            (fun j' hj => by simp only [Option.some.injEq] at hj; subst hj; exact hl j h3) trivial
          have s4 := s123.trans (Step.wrap (x := x) ih.1) (by simp [ids])
          cases hr : instL { x with e := st.nextE, inner := some false, before := some j } kids none
              ((((st.claim x i).claim x j).detach (deepL S)).cont x) with
          | mk b o =>
            rw [hr] at s4
            cases o with
            | error e => exact ⟨s4, fun _ h => by simp [R.next] at h⟩
            | ok c' =>
              refine ⟨s4, fun c' h => ?_⟩
              simp only [R.next, Except.ok.injEq] at h; subst h; exact h1
        · exact fine_mism (Step.refl _ _ hg)
    · exact fine_mism (Step.refl _ _ hg)
  | .comp kids, x, c, st, hg, he, hp, hb, hc => by
    simp only [inst]
    exact instL_step kids x c st hg he hp hb hc
  | .bound kids f, x, c, st, hg, he, hp, hb, hc => by
    have hl := fun n hn => (okC_ids c hc n hn).2
    simp only [inst]
    split
    · have ih := instL_step kids { x with e := st.nextE } none (st.cont x) (good_cont hg he)
        (by simp [St.cont]) hp hb trivial
      split
      · rename_i st' e hr
        rw [hr] at ih
        have s1 := destroyed_step x.e hg ih.1
        refine ⟨s1.trans (failed_step _ _ _ s1.good (Nat.lt_of_lt_of_le he s1.nextE)
          (Nat.lt_of_lt_of_le hp s1.len)) (fun _ h => h), fun c' h => ?_⟩
        simp only [Except.ok.injEq] at h; subst h; exact Rest.refl trivial
      · exact ⟨ih.1.wrap, ih.2⟩
    · rename_i i r
      have hi : i ∈ ids (some (.start i 0 :: r)) := by simp [ids, deepL, deep]
      have s1 := claim_step (x := x) _ i hg he hi hl
      have ih := instL_step kids { x with e := (st.claim x i).nextE } (some r)
        ((st.claim x i).cont x) (good_cont s1.good he) (by simp [St.cont]) hp hb hc.2
      have hsub : ∀ n ∈ ids (some r), n ∈ ids (some (.start i 0 :: r)) := (Rest.tail hc).1
      split
      · rename_i st' e hr
        change instL { x with e := (st.claim x i).nextE } _ _ _ = _ at hr
        rw [hr] at ih
        split
        · rename_i S j r' hs
          obtain ⟨h1, h2, h3, h4⟩ := Rest.skipped hc hs
          have s2 := destroyed_step x.e s1.good ih.1
          have s12 := s1.trans s2 hsub
          have hE := s12.nextE
          have hL := s12.len
          have s3 := detach_step x.e (ids (some (.start i 0 :: r))) (deepL S) s12.good h2
          have s4 := claim_step (x := x) _ j s3.good (Nat.lt_of_lt_of_le he hE) h3
            (fun n hn => Nat.lt_of_lt_of_le (hl n hn) hL)
          have s5 := failed_step (x := x) (ids (some (.start i 0 :: r))) (some j) f s4.good (Nat.lt_of_lt_of_le he hE)
            (Nat.lt_of_lt_of_le hp hL)
          refine ⟨((s12.trans s3 (fun _ h => h)).trans s4 (fun _ h => h)).trans s5 (fun _ h => h),
            fun c' h => ?_⟩
          simp only [Except.ok.injEq] at h; subst h; exact h1
        · exact fine_mism (s1.trans ih.1.wrap hsub)
      · refine close_fine hl he ⟨s1.trans ih.1.wrap hsub, fun c' h => ?_⟩
        have := ih.2 c' h
        exact ⟨fun n hn => hsub n (this.1 n hn), this.2.1, by simpa using this.2.2⟩
    · exact fine_mism (Step.refl _ _ hg)
  | .wait a b, x, c, st, hg, he, hp, hb, hc => by
    have hl := fun n hn => (okC_ids c hc n hn).2
    simp only [inst]
    split
    · have s1 := add_step (x := x) (ids none) x.before .stop hg he hp
      refine ⟨s1.trans (task_step _ ⟨{ x with before := some st.len }, none, a, b⟩ s1.good he
        ⟨he, Nat.lt_of_lt_of_le hp s1.len, fun j hj => ?_, trivial⟩) (fun _ h => h), fun c' h => ?_⟩
      · simp only [Option.some.injEq] at hj; subst hj; simp [St.add]
      · simp only [Except.ok.injEq] at h; subst h; exact Rest.refl trivial
    · rename_i i r
      split
      · rename_i S j r' hs
        obtain ⟨h1, h2, h3, h4⟩ := Rest.skipped hc hs
        have s1 := claim_step (x := x) _ i hg he (by simp [ids, deepL, deep]) hl
        have s2 := claim_step (x := x) _ j s1.good he h3 hl
        have s3 := claims_step (x := x) _ (deepL S) s2.good he h2 hl
        have s4 := task_step (x := x) (ids (some (.start i 0 :: r))) ⟨{ x with before := some j }, some S, a, b⟩
          s3.good he ⟨he, hp, fun j' hj => by simp only [Option.some.injEq] at hj; subst hj; exact hl j h3, h4⟩
        refine ⟨((s1.trans s2 (fun _ h => h)).trans s3 (fun _ h => h)).trans s4 (fun _ h => h), fun c' h => ?_⟩
        simp only [Except.ok.injEq] at h; subst h; exact h1
      · exact fine_mism (Step.refl _ _ hg)
    · exact fine_mism (Step.refl _ _ hg)

/-- `inst_step` for a fragment. -/
theorem instL_step : ∀ (ts : List Tm) (x : Env) (c : Cur) (st : St), Good st → x.e < st.nextE →
    x.p < st.len → (∀ j, x.before = some j → j < st.len) → okC x.p st.len c → Fine x c st (instL x ts c st)
  | [], x, c, st, hg, he, hp, hb, hc => by
    simp only [instL]
    refine ⟨Step.refl _ _ hg, fun c' h => ?_⟩
    simp only [Except.ok.injEq] at h; subst h; exact Rest.refl hc
  | t :: ts, x, c, st, hg, he, hp, hb, hc => by
    have hl := fun n hn => (okC_ids c hc n hn).2
    have h1 := inst_step t x c st hg he hp hb hc
    simp only [instL]
    cases hr : inst x t c st with
    | mk b o =>
      rw [hr] at h1
      cases o with
      | error e => exact ⟨h1.1, fun _ h => by simp [R.next] at h⟩
      | ok c1 =>
        have r1 := h1.2 c1 rfl
        have hE := h1.1.nextE
        have hL := h1.1.len
        have h2 := instL_step ts x c1 b h1.1.good (Nat.lt_of_lt_of_le he hE) (Nat.lt_of_lt_of_le hp hL)
          (fun j hj => Nat.lt_of_lt_of_le (hb j hj) hL) (okC_mono hL c1 r1.2.1)
        refine ⟨h1.1.trans h2.1 r1.1, fun c' h => ?_⟩
        have r2 := h2.2 c' h
        refine ⟨fun n hn => r1.1 n (r2.1 n hn), ?_, r1.2.2.trans r2.2.2⟩
        cases c' with
        | none => trivial
        | some S' =>
          exact okL_tight S' r2.2.1 (fun n hn => hl n (r1.1 n (r2.1 n hn)))
end

end SvelteSSR.Pkg18SsrHydration04
