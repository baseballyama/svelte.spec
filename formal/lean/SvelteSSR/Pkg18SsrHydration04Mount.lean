/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-04: what an instantiation that creates its nodes
  does, and `mount` (sec-mount).

  The meaning of a template is given by recursion on the template, without a state: `evL` (what the
  user code logs up to its first exception, and that exception), `trL` (the tree that is shown),
  `lisL` (the listeners of the global targets), `qL` (the callbacks and the intros that the next
  flush runs), `cellsL` (the state variables that the text effects read), `waitsL` (the content that
  waits). The theorems say that the steps of `inst` on the store have this meaning:

  * `inst_out`, `instL_out`: the outcome and the log;
  * `inst_made`, `instL_made`: after a successful instantiation, the new nodes are one after the
    other at their place, they show the tree, and the lists have what the template says, once;
  * `mount_throw`, `mount_throw_cleanup` (api.mount.throw, api.mount.throw-cleanup): after a mount
    that fails, for every template, at whatever step the exception is thrown, every node has the
    children and the kind that it had, and the lists are those before the call;
  * `mount_ok`: a mount that does not fail.
-/
import SvelteSSR.Pkg18SsrHydration04Step

namespace SvelteSSR.Pkg18SsrHydration04

set_option autoImplicit false

/-! ## The meaning of a template -/

/-- What is logged up to the first exception, and that exception. -/
abbrev Ev := List String × Option Exc

/-- `a`, and then `b` unless `a` ends with an exception. -/
def Ev.seq (a b : Ev) : Ev :=
  match a.2 with
  | some e => (a.1, some e)
  | none => (a.1 ++ b.1, b.2)

mutual
/-- The evaluation of a node: a boundary takes the exceptions of its content. -/
def ev : Tm → Ev
  | .say s => ([s], none)
  | .throws e => ([], some e)
  | .keys ks => ([], if ks.Nodup then none else some dupKey)
  | .el _ _ kids | .block _ kids | .comp kids => evL kids
  | .bound kids _ => ((evL kids).1, none)
  | .text _ | .html _ | .on _ _ _ | .eff _ | .wait _ _ => ([], none)
/-- The evaluation of a fragment. -/
def evL : List Tm → Ev
  | [] => ([], none)
  | t :: ts => (ev t).seq (evL ts)
end

/-- A shown tree: a text, the text of a state variable, an element, a marker. -/
inductive Tr where
  | text (s : String)
  | cell (c : String)
  | el (tag : String) (kids : List Tr)
  | mark
deriving Repr, Inhabited

/-- The tree of a text run. -/
def Ex.tr : Ex → Tr
  | .lit s => .text s
  | .cell c => .cell c

mutual
/-- The trees that a node shows. -/
def trT : Tm → List Tr
  | .text e => [e.tr]
  | .html s => [.text s]
  | .el tag _ kids => [.el tag (trL kids)]
  | .block _ kids | .comp kids => trL kids
  | .bound kids f => if (evL kids).2 = none then trL kids else [.el "em" [.text f]]
  | .wait _ _ => [.mark]
  | .on _ _ _ | .eff _ | .say _ | .throws _ | .keys _ => []
/-- `trT` of each node. -/
def trL : List Tm → List Tr
  | [] => []
  | t :: ts => trT t ++ trL ts
end

mutual
/-- The listeners that a node adds to the global targets. -/
def lisT : Tm → List (Glob × String × String)
  | .on g t h => [(g, t, h)]
  | .el _ _ kids | .block _ kids | .comp kids => lisL kids
  | .bound kids _ => if (evL kids).2 = none then lisL kids else []
  | .text _ | .html _ | .wait _ _ | .eff _ | .say _ | .throws _ | .keys _ => []
/-- `lisT` of each node. -/
def lisL : List Tm → List (Glob × String × String)
  | [] => []
  | t :: ts => lisT t ++ lisL ts
end

/-- `plays` for IntrosEnabled and the innermost scoping block (sec-maybescheduleintro). -/
def playsI (intro : Bool) (inner : Option Bool) (g : Bool) : Bool :=
  SvelteRender.Motion.schedulesIntro intro ⟨true, false, g, 0⟩ inner

/-- The intro of an element, if it has one that plays. -/
def introQ (intro : Bool) (inner : Option Bool) (tag : String) : Option Bool → List Q
  | some g => if playsI intro inner g then [.intro tag] else []
  | none => []

mutual
/-- What the next flush runs for a node: the callbacks of its `$effect`s and the intros that play. -/
def qT (intro : Bool) : Option Bool → Tm → List Q
  | _, .eff h => [.user h]
  | inn, .el tag tr kids =>
    introQ intro inn tag tr ++ qL intro inn kids
  | _, .block _ kids => qL intro (some false) kids
  | inn, .comp kids => qL intro inn kids
  | inn, .bound kids _ => if (evL kids).2 = none then qL intro inn kids else []
  | _, .text _ | _, .html _ | _, .wait _ _ | _, .on _ _ _ | _, .say _ | _, .throws _ | _, .keys _ => []
/-- `qT` of each node. -/
def qL (intro : Bool) : Option Bool → List Tm → List Q
  | _, [] => []
  | inn, t :: ts => qT intro inn t ++ qL intro inn ts
end

/-- The state variable of an expression. -/
def Ex.cells : Ex → List String
  | .lit _ => []
  | .cell c => [c]

mutual
/-- The state variables that the text effects of a node read. -/
def cellsT : Tm → List String
  | .text e => e.cells
  | .el _ _ kids | .block _ kids | .comp kids => cellsL kids
  | .bound kids _ => if (evL kids).2 = none then cellsL kids else []
  | .html _ | .wait _ _ | .on _ _ _ | .eff _ | .say _ | .throws _ | .keys _ => []
/-- `cellsT` of each node. -/
def cellsL : List Tm → List String
  | [] => []
  | t :: ts => cellsT t ++ cellsL ts
end

mutual
/-- The content of a node that waits for async work. -/
def waitsT : Tm → List (List Tm × List Tm)
  | .wait a b => [(a, b)]
  | .el _ _ kids | .block _ kids | .comp kids => waitsL kids
  | .bound kids _ => if (evL kids).2 = none then waitsL kids else []
  | .text _ | .html _ | .on _ _ _ | .eff _ | .say _ | .throws _ | .keys _ => []
/-- `waitsT` of each node. -/
def waitsL : List Tm → List (List Tm × List Tm)
  | [] => []
  | t :: ts => waitsT t ++ waitsL ts
end

/-! ## The outcome -/

/-- The outcome `o` of the evaluation `e`, where a success gives `c`. -/
def outcome (e : Ev) (c : Cur) : Except Fail Cur :=
  match e.2 with
  | none => .ok c
  | some x => .error (.exc x)

/-- A result has the outcome and the log of the evaluation `e`, and no warning. -/
def Out (e : Ev) (c : Cur) (st : St) (r : R) : Prop :=
  r.2 = outcome e c ∧ r.1.log = st.log ++ e.1 ∧ r.1.warns = st.warns

theorem Out.seq {e1 e2 : Ev} {c1 c2 : Cur} {st : St} {r : R} {f : Cur → St → R} (h : Out e1 c1 st r)
    (hf : e1.2 = none → r.2 = .ok c1 → Out e2 c2 r.1 (f c1 r.1)) : Out (e1.seq e2) c2 st (r.next f) := by
  obtain ⟨b, o⟩ := r
  obtain ⟨l1, x⟩ := e1
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  cases x with
  | some y => subst h1; exact ⟨rfl, h2, h3⟩
  | none =>
    subst h1
    obtain ⟨g1, g2, g3⟩ := hf rfl rfl
    exact ⟨g1, by simp only [outcome, R.next] at g2 ⊢; rw [g2, h2, List.append_assoc]; rfl,
      by simp only [outcome, R.next] at g3 ⊢; rw [g3, h3]⟩

theorem Out.ok {e : Ev} {c c' : Cur} {st : St} {r : R} (h : Out e c st r) :
    Out e c' st (r.next fun _ st => (st, .ok c')) := by
  obtain ⟨b, o⟩ := r
  obtain ⟨l1, x⟩ := e
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  cases x <;> subst h1 <;> exact ⟨rfl, h2, h3⟩

theorem sched_log (st : St) (x : Env) (tag : String) (tr : Option Bool) :
    (st.sched x tag tr).log = st.log ∧ (st.sched x tag tr).warns = st.warns := by
  unfold St.sched; repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem bind_log (st : St) (x : Env) (n : Nat) (e : Ex) :
    (st.bind x n e).log = st.log ∧ (st.bind x n e).warns = st.warns := by
  cases e <;> exact ⟨rfl, rfl⟩

mutual
/-- **The outcome of creating a node** is that of its evaluation: it fails with the first exception
    that no boundary takes, and never with a mismatch. -/
theorem inst_out : ∀ (t : Tm) (x : Env) (st : St), Out (ev t) none st (inst x t none st)
  | .text e, x, st => by
    simp only [inst]; exact ⟨rfl, by rw [(bind_log _ _ _ _).1]; simp [St.add, ev], (bind_log _ _ _ _).2⟩
  | .html s, x, st => by simp only [inst]; exact ⟨rfl, by simp [St.add, ev], rfl⟩
  | .on _ _ _, x, st => by simp only [inst]; exact ⟨rfl, by simp [ev], rfl⟩
  | .eff _, x, st => by simp only [inst]; exact ⟨rfl, by simp [ev], rfl⟩
  | .say s, x, st => by simp only [inst]; exact ⟨rfl, by simp [ev], rfl⟩
  | .throws e, x, st => by simp only [inst]; exact ⟨rfl, by simp [ev], rfl⟩
  | .keys ks, x, st => by
    simp only [inst]; split
    · rename_i h; exact ⟨by simp [ev, h, outcome], by simp [ev], rfl⟩
    · rename_i h; exact ⟨by simp [ev, h, outcome], by simp [ev], rfl⟩
  | .wait a b, x, st => by simp only [inst]; exact ⟨rfl, by simp [St.add, ev], rfl⟩
  | .el tag tr kids, x, st => by
    have ih := instL_out kids { x with p := st.len, before := none }
      ((st.add x x.before (.el tag)).sched x tag tr)
    simp only [inst]
    refine Out.ok ⟨ih.1, ?_, ?_⟩
    · rw [ih.2.1, (sched_log _ _ _ _).1]; rfl
    · rw [ih.2.2, (sched_log _ _ _ _).2]; rfl
  | .block b kids, x, st => by
    simp only [inst]
    exact instL_out kids { x with e := st.nextE, inner := some false } (st.cont x)
  | .comp kids, x, st => by simp only [inst]; exact instL_out kids x st
  | .bound kids f, x, st => by
    have ih := instL_out kids { x with e := st.nextE } (st.cont x)
    simp only [inst]
    cases hr : instL { x with e := st.nextE } kids none (st.cont x) with
    | mk b o =>
      rw [hr] at ih
      obtain ⟨h1, h2, h3⟩ := ih
      cases he : (evL kids).2 with
      | none =>
        rw [outcome, he] at h1
        simp only at h1; subst h1
        exact ⟨rfl, h2, h3⟩
      | some e =>
        rw [outcome, he] at h1
        simp only at h1; subst h1
        exact ⟨rfl, h2, h3⟩
/-- `inst_out` for a fragment. -/
theorem instL_out : ∀ (ts : List Tm) (x : Env) (st : St), Out (evL ts) none st (instL x ts none st)
  | [], x, st => by simp only [instL]; exact ⟨rfl, by simp [evL], rfl⟩
  | t :: ts, x, st => by
    simp only [instL]
    exact (inst_out t x st).seq fun _ _ => instL_out ts x _
end

/-! ## What is shown -/

mutual
/-- The node `n` shows a tree: the text of a state variable is its value now, and a text effect, the
    only one of the node, keeps it so (`shown_assign`). -/
def Shown (st : St) : Tr → Nat → Prop
  | .text s, n => st.kind n = .text s ∧ ∀ b ∈ st.binds, b.2.1 ≠ n
  | .cell c, n => st.kind n = .text (st.cells c) ∧ (∃ b ∈ st.binds, b.2 = (n, c)) ∧
      ∀ b ∈ st.binds, b.2.1 = n → b.2.2 = c
  | .el tag ks, n => st.kind n = .el tag ∧ ShownL st ks (st.kids n)
  | .mark, n => st.kind n = .stop
/-- The nodes show the trees, one by one. -/
def ShownL (st : St) : List Tr → List Nat → Prop
  | [], ns => ns = []
  | t :: ts, ns => ∃ n ns', ns = n :: ns' ∧ Shown st t n ∧ ShownL st ts ns'
end

theorem shownL_append {st : St} : ∀ {a b : List Tr} {n m : List Nat}, ShownL st a n → ShownL st b m →
    ShownL st (a ++ b) (n ++ m)
  | [], b, n, m, h, g => by simp only [ShownL] at h; subst h; exact g
  | t :: a, b, n, m, h, g => by
    simp only [ShownL] at h
    obtain ⟨n1, n2, rfl, h1, h2⟩ := h
    exact ⟨n1, n2 ++ m, rfl, h1, shownL_append h2 g⟩

mutual
/-- What a node shows does not change when its nodes stay as they are and later text effects are
    those of new nodes. -/
theorem shown_keep {st st' : St} {lo : Nat} (hg : Good st)
    (hk : ∀ q, lo ≤ q → q < st.len → st'.kind q = st.kind q ∧ st'.kids q = st.kids q)
    (hc : st'.cells = st.cells) {nb : List (Nat × Nat × String)} (hb : st'.binds = st.binds ++ nb)
    (hn : ∀ b ∈ nb, st.len ≤ b.2.1) : ∀ (t : Tr) (n : Nat), lo ≤ n → n < st.len → Shown st t n → Shown st' t n
  | .text s, n, h1, h2, h => by
    simp only [Shown] at h ⊢
    refine ⟨by rw [(hk n h1 h2).1]; exact h.1, fun b hb' => ?_⟩
    rw [hb] at hb'
    rcases List.mem_append.mp hb' with hb' | hb'
    · exact h.2 b hb'
    · have := hn b hb'; omega
  | .cell c, n, h1, h2, h => by
    simp only [Shown] at h ⊢
    refine ⟨by rw [(hk n h1 h2).1, hc]; exact h.1, ?_, fun b hb' hn' => ?_⟩
    · obtain ⟨b, hb', e⟩ := h.2.1; exact ⟨b, by rw [hb]; exact List.mem_append_left _ hb', e⟩
    · rw [hb] at hb'
      rcases List.mem_append.mp hb' with hb' | hb'
      · exact h.2.2 b hb' hn'
      · have := hn b hb'; omega
  | .el tag ks, n, h1, h2, h => by
    simp only [Shown] at h ⊢
    refine ⟨by rw [(hk n h1 h2).1]; exact h.1, ?_⟩
    rw [(hk n h1 h2).2]
    exact shownL_keep hg hk hc hb hn ks _
      (fun m hm => by have := hg.kids n m hm; omega) h.2
  | .mark, n, h1, h2, h => by
    simp only [Shown] at h ⊢
    rw [(hk n h1 h2).1]; exact h
/-- `shown_keep` for a list. -/
theorem shownL_keep {st st' : St} {lo : Nat} (hg : Good st)
    (hk : ∀ q, lo ≤ q → q < st.len → st'.kind q = st.kind q ∧ st'.kids q = st.kids q)
    (hc : st'.cells = st.cells) {nb : List (Nat × Nat × String)} (hb : st'.binds = st.binds ++ nb)
    (hn : ∀ b ∈ nb, st.len ≤ b.2.1) : ∀ (ts : List Tr) (ns : List Nat), (∀ n ∈ ns, lo ≤ n ∧ n < st.len) →
      ShownL st ts ns → ShownL st' ts ns
  | [], ns, _, h => h
  | t :: ts, ns, hl, h => by
    simp only [ShownL] at h ⊢
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    exact ⟨n, ns', rfl, shown_keep hg hk hc hb hn t n (hl n (by simp)).1 (hl n (by simp)).2 h1,
      shownL_keep hg hk hc hb hn ts ns' (fun m hm => hl m (by simp [hm])) h2⟩
end

/-- Insert the nodes `N` before the child `a`, or at the end. -/
def insN (a : Option Nat) (N l : List Nat) : List Nat :=
  match a with
  | none => l ++ N
  | some j => l.takeWhile (· != j) ++ N ++ l.dropWhile (· != j)

theorem insB_eq (a : Option Nat) (n : Nat) (l : List Nat) : insB a n l = insN a [n] l := by
  cases a <;> simp [insB, insN]

theorem insN_nil (a : Option Nat) (l : List Nat) : insN a [] l = l := by
  cases a <;> simp [insN]

theorem insN_insN {a : Option Nat} {N M l : List Nat} (h : ∀ j, a = some j → j ∉ N) :
    insN a M (insN a N l) = insN a (N ++ M) l := by
  cases a with
  | none => simp [insN]
  | some j =>
    have hj := h j rfl
    have h1 : ∀ x ∈ l.takeWhile (· != j) ++ N, (x != j) = true := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.all_eq_true.mp List.all_takeWhile x hx
      · have : x ≠ j := fun e => hj (e ▸ hx)
        simp [this]
    have h2 : (l.dropWhile (· != j)).takeWhile (· != j) = [] ∧
        (l.dropWhile (· != j)).dropWhile (· != j) = l.dropWhile (· != j) := by
      cases hd : l.dropWhile (· != j) with
      | nil => simp
      | cons y ys =>
        have : (y != j) = false := by
          have := List.head?_dropWhile_not (· != j) l
          simp only [hd, List.head?_cons] at this
          simpa using this
        simp [this]
    simp only [insN]
    rw [List.takeWhile_append_of_pos h1, List.dropWhile_append_of_pos h1, h2.1, h2.2]
    simp

theorem mem_insN {a : Option Nat} {N l : List Nat} {m : Nat} : m ∈ insN a N l ↔ m ∈ N ∨ m ∈ l := by
  cases a with
  | none => simp [insN, or_comm]
  | some j =>
    have h : m ∈ l ↔ m ∈ l.takeWhile (· != j) ∨ m ∈ l.dropWhile (· != j) := by
      rw [← List.mem_append, List.takeWhile_append_dropWhile]
    simp only [insN, List.mem_append, h]
    constructor
    · rintro ((h | h) | h) <;> simp [h]
    · rintro (h | h | h) <;> simp [h]

/-- **What a template makes** (sec-mount): the nodes `N`, created now, are at their place among the
    children of the parent and show the trees `ts`; the children of the other nodes that existed
    are the same; and the listeners `l`, what the next flush runs `q`, the text effects of `cs` and
    the waiting content `w` are added once, in this order, to those that existed. -/
structure Made (p : Nat) (before : Option Nat) (ts : List Tr) (l : List (Glob × String × String)) (q : List Q)
    (cs : List String) (w : List (List Tm × List Tm)) (st st' : St) (N : List Nat) : Prop where
  place : st'.kids p = insN before N (st.kids p)
  others : ∀ q, q < st.len → q ≠ p → st'.kids q = st.kids q
  new : ∀ n ∈ N, st.len ≤ n
  shown : ShownL st' ts N
  lis : st'.lis.map (·.2) = st.lis.map (·.2) ++ l
  queue : st'.queue.map (·.2) = st.queue.map (·.2) ++ q
  binds : st'.binds.map (·.2.2) = st.binds.map (·.2.2) ++ cs
  tasks : st'.tasks.map (fun o => (o.2.first, o.2.again)) = st.tasks.map (fun o => (o.2.first, o.2.again)) ++ w

theorem Made.trans {p : Nat} {before : Option Nat} {t1 t2 l1 l2 q1 q2 c1 c2 w1 w2} {e : Nat} {a b c : St}
    {N M : List Nat} (h : Made p before t1 l1 q1 c1 w1 a b N) (g : Made p before t2 l2 q2 c2 w2 b c M)
    (hb : ∀ j, before = some j → j < a.len) (hp : p < a.len) (hs : Step e [] b c) (hl : a.len ≤ b.len)
    (hgb : Good b) :
    Made p before (t1 ++ t2) (l1 ++ l2) (q1 ++ q2) (c1 ++ c2) (w1 ++ w2) a c (N ++ M) := by
  obtain ⟨nc, no, nb, nl, nq, nt, -, -, h3, -, -, -, -, -, -, h10, -⟩ := hs.lists
  refine ⟨?_, ?_, ?_, ?_, by rw [g.lis, h.lis, List.append_assoc], by rw [g.queue, h.queue, List.append_assoc],
    by rw [g.binds, h.binds, List.append_assoc], by rw [g.tasks, h.tasks, List.append_assoc]⟩
  · rw [g.place, h.place, insN_insN]
    intro j hj hm
    have := hb j hj; have := h.new j hm; omega
  · intro q hq hqp
    rw [g.others q (by omega) hqp, h.others q hq hqp]
  · intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact h.new n hn
    · have := g.new n hn; omega
  · refine shownL_append ?_ g.shown
    refine shownL_keep (lo := a.len) hgb (fun q h1 h2 => ⟨hs.kind q h2 (by simp), g.others q h2 (by omega)⟩)
      hs.cells h3 (fun b hb => by simpa using (h10 b hb).2) t1 N (fun n hn => ⟨h.new n hn, ?_⟩) h.shown
    exact (hgb.kids p n (by rw [h.place]; exact mem_insN.mpr (.inl hn))).2

/-- A failed instantiation over no server nodes, and `destroy`: every node that existed has its
    children and its kind (api.mount.throw). -/
theorem destroy_exact {st st' : St} {par : Nat} (hg : Good st)
    (h : Step st.nextE [] { st with nextE := st.nextE + 1, conts := st.conts ++ [(st.nextE, par)] } st') :
    ∀ q, q < st.len → (st'.destroy st.nextE).kids q = st.kids q ∧ (st'.destroy st.nextE).kind q = st.kind q := by
  intro q hq
  obtain ⟨-, N, h1, h2, h3⟩ := destroy_step hg h
  refine ⟨?_, h.kind q hq (by simp)⟩
  have e : (st'.kids q).filter (fun n => decide (n < st.len)) = st.kids q := by
    have := h.kids q hq (by simp)
    have e2 : (st.kids q).filter (fun _ => true) = st.kids q := List.filter_eq_self.mpr (by simp)
    simpa [e2] using this
  rw [h1, ← e]
  refine List.filter_congr fun n hn => ?_
  by_cases hN : n ∈ N
  · have := h2 n hN
    simp only [List.not_mem_nil, or_false] at this
    simp [hN, this]
  · have : n < st.len := Nat.lt_of_not_le fun hh => hN (h3 q n hn hh)
    simp [hN, this]

theorem fresh_kids {st : St} (hg : Good st) : st.kids st.len = [] := by
  cases h : st.kids st.len with
  | nil => rfl
  | cons n l => have := hg.kids st.len n (by simp [h]); omega

/-- One new node. -/
theorem add_made {st : St} {x : Env} (at_ : Option Nat) (k : NK) (t : Tr)
    (hs : Shown (st.add x at_ k) t st.len) :
    Made x.p at_ [t] [] [] [] [] st (st.add x at_ k) [st.len] := by
  refine ⟨by simp [St.add, upd, insB_eq], fun q _ hq => by simp [St.add, upd, hq], by simp, ⟨_, _, rfl, hs, rfl⟩,
    by simp [St.add], by simp [St.add], by simp [St.add], by simp [St.add]⟩

theorem addText_made {st : St} {x : Env} (hg : Good st) (at_ : Option Nat) (e : Ex) :
    Made x.p at_ [e.tr] [] [] e.cells [] st ((st.add x at_ (.text (e.val st.cells))).bind x st.len e) [st.len] := by
  have hb : ∀ b ∈ st.binds, b.2.1 ≠ st.len := fun b hb => by have := (hg.binds b hb).2; omega
  cases e with
  | lit s => exact add_made _ _ _ ⟨by simp [St.add, upd, Ex.val], hb⟩
  | cell c =>
    refine ⟨by simp [St.add, St.bind, upd, insB_eq], fun q _ hq => by simp [St.add, St.bind, upd, hq], by simp,
      ⟨_, _, rfl, ⟨by simp [St.add, St.bind, upd, Ex.val], ⟨(x.e, st.len, c), by simp [St.bind], rfl⟩, ?_⟩, rfl⟩,
      by simp [St.add, St.bind], by simp [St.add, St.bind], by simp [St.add, St.bind, Ex.cells],
      by simp [St.add, St.bind]⟩
    intro b hb' hn
    simp only [St.bind, St.add, List.mem_append, List.mem_singleton] at hb'
    rcases hb' with hb' | rfl
    · exact absurd hn (hb b hb')
    · rfl

theorem Made.skip {p : Nat} {before : Option Nat} {st st' : St} {l q c w}
    (h1 : st'.kids = st.kids) (h2 : st'.lis.map (·.2) = st.lis.map (·.2) ++ l)
    (h3 : st'.queue.map (·.2) = st.queue.map (·.2) ++ q) (h4 : st'.binds.map (·.2.2) = st.binds.map (·.2.2) ++ c)
    (h5 : st'.tasks.map (fun o => (o.2.first, o.2.again)) = st.tasks.map (fun o => (o.2.first, o.2.again)) ++ w) :
    Made p before [] l q c w st st' [] :=
  ⟨by rw [h1, insN_nil], fun q _ _ => by rw [h1], by simp, rfl, h2, h3, h4, h5⟩

/-- An element that was just created, and its content. -/
theorem el_made {st st1 st2 : St} {x : Env} {at_ : Option Nat} {tag : String} {e : Nat} {ts l q q0 c w N}
    (hg1 : Good st1) (hx : x.p < st.len) (h1 : st1.len = st.len + 1)
    (hk : st1.kids = (st.add x at_ (.el tag)).kids) (hg : Good st)
    (hd : st1.kind = (st.add x at_ (.el tag)).kind)
    (hl : st1.lis = st.lis) (hq : st1.queue.map (·.2) = st.queue.map (·.2) ++ q0) (hb : st1.binds = st.binds)
    (ht : st1.tasks = st.tasks) (hs : Step e [] st1 st2) (h : Made st.len none ts l q c w st1 st2 N) :
    Made x.p at_ [.el tag ts] l (q0 ++ q) c w st st2 [st.len] := by
  have _ := hg1
  have hn : st.len < st1.len := by omega
  refine ⟨?_, ?_, by simp, ⟨_, _, rfl, ⟨?_, ?_⟩, rfl⟩, by rw [h.lis, hl], by rw [h.queue, hq, List.append_assoc],
    by rw [h.binds, hb], by rw [h.tasks, ht]⟩
  · rw [h.others x.p (by omega) (by omega), hk]; simp [St.add, upd, insB_eq]
  · intro q' hq' hp
    rw [h.others q' (by omega) (by omega), hk]; simp [St.add, upd, hp]
  · rw [hs.kind _ hn (by simp), hd]; simp [St.add, upd]
  · have : st2.kids st.len = N := by
      rw [h.place, hk]
      have hne : ¬ st.len = x.p := by omega
      simp [St.add, upd, hne, insN, fresh_kids hg]
    rw [this]; exact h.shown

mutual
/-- **A successful creation of a node** (sec-mount): `Made` with the meaning of the template. -/
theorem inst_made : ∀ (t : Tm) (x : Env) (st : St), Good st → x.e < st.nextE → x.p < st.len →
    (∀ j, x.before = some j → j < st.len) → (ev t).2 = none →
    ∃ N, Made x.p x.before (trT t) (lisT t) (qT x.intro x.inner t) (cellsT t) (waitsT t) st (inst x t none st).1 N
  | .text e, x, st, hg, he, hp, hb, _ => by
    simp only [inst, trT, lisT, qT, cellsT, waitsT]
    exact ⟨_, addText_made hg x.before e⟩
  | .html s, x, st, hg, he, hp, hb, _ => by
    simp only [inst, trT, lisT, qT, cellsT, waitsT]
    exact ⟨_, add_made _ _ _ ⟨by simp [St.add, upd],
      fun b hb => by have := (hg.binds b hb).2; omega⟩⟩
  | .on g t h, x, st, hg, he, hp, hb, _ => by
    simp only [inst, trT, lisT, qT, cellsT, waitsT]
    exact ⟨[], .skip rfl (by simp) (by simp) (by simp) (by simp)⟩
  | .eff h, x, st, hg, he, hp, hb, _ => by
    simp only [inst, trT, lisT, qT, cellsT, waitsT]
    exact ⟨[], .skip rfl (by simp) (by simp) (by simp) (by simp)⟩
  | .say s, x, st, hg, he, hp, hb, _ => by
    simp only [inst, trT, lisT, qT, cellsT, waitsT]
    exact ⟨[], .skip rfl (by simp) (by simp) (by simp) (by simp)⟩
  | .throws e, x, st, hg, he, hp, hb, h => by simp [ev] at h
  | .keys ks, x, st, hg, he, hp, hb, h => by
    have : ks.Nodup := by
      by_cases hk : ks.Nodup
      · exact hk
      · simp [ev, hk] at h
    simp only [inst, trT, lisT, qT, cellsT, waitsT, this, ite_true]
    exact ⟨[], .skip rfl (by simp) (by simp) (by simp) (by simp)⟩
  | .wait a b, x, st, hg, he, hp, hb, _ => by
    simp only [inst, trT, lisT, qT, cellsT, waitsT]
    have h := add_made (st := st) (x := x) x.before .stop .mark (by simp [Shown, St.add, upd])
    exact ⟨_, h.place, h.others, h.new, h.shown, h.lis, h.queue, h.binds, by simp [St.add]⟩
  | .el tag tr kids, x, st, hg, he, hp, hb, h => by
    have s1 := add_step (x := x) [] x.before (.el tag) hg he hp
    have s2 := sched_step (x := x) [] tag tr s1.good he
    have hs : ((st.add x x.before (.el tag)).sched x tag tr).len = st.len + 1 ∧
        ((st.add x x.before (.el tag)).sched x tag tr).kids = (st.add x x.before (.el tag)).kids ∧
        ((st.add x x.before (.el tag)).sched x tag tr).kind = (st.add x x.before (.el tag)).kind ∧
        ((st.add x x.before (.el tag)).sched x tag tr).lis = st.lis ∧
        ((st.add x x.before (.el tag)).sched x tag tr).binds = st.binds ∧
        ((st.add x x.before (.el tag)).sched x tag tr).tasks = st.tasks ∧
        ((st.add x x.before (.el tag)).sched x tag tr).nextE = st.nextE ∧
        ((st.add x x.before (.el tag)).sched x tag tr).queue.map (·.2) = st.queue.map (·.2) ++
          introQ x.intro x.inner tag tr := by
      unfold St.sched
      cases tr with
      | none => simp [St.add, introQ]
      | some g =>
        simp only [show plays x g = playsI x.intro x.inner g from rfl]
        split <;> rename_i hh <;> simp [St.add, introQ, hh]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hs
    simp only [ev] at h
    have ih := instL_made kids { x with p := st.len, before := none }
      ((st.add x x.before (.el tag)).sched x tag tr) s2.good (by rw [e7]; exact he) (by simp only; omega)
      (by simp) h
    obtain ⟨N, hN⟩ := ih
    have hstep := (instL_step kids { x with p := st.len, before := none } none
      ((st.add x x.before (.el tag)).sched x tag tr) s2.good (by rw [e7]; exact he) (by simp only; omega)
      (by simp) trivial).1
    have hout := (instL_out kids { x with p := st.len, before := none }
      ((st.add x x.before (.el tag)).sched x tag tr)).1
    simp only [outcome, h] at hout
    refine ⟨[st.len], ?_⟩
    simp only [inst, trT, lisT, qT, cellsT, waitsT]
    cases hr : instL { x with p := st.len, before := none } kids none
        ((st.add x x.before (.el tag)).sched x tag tr) with
    | mk b o =>
      rw [hr] at hN hstep hout
      simp only at hout; subst hout
      exact el_made s2.good hp e1 e2 hg e3 e4 e8 e5 e6 hstep hN
  | .block b kids, x, st, hg, he, hp, hb, h => by
    simp only [ev] at h
    obtain ⟨N, hN⟩ := instL_made kids { x with e := st.nextE, inner := some false } (st.cont x)
      (good_cont hg he) (by simp [St.cont]) hp hb h
    simp only [inst, trT, lisT, qT, cellsT, waitsT]
    exact ⟨N, hN.place, hN.others, hN.new, hN.shown, hN.lis, hN.queue, hN.binds, hN.tasks⟩
  | .comp kids, x, st, hg, he, hp, hb, h => by
    simp only [ev] at h
    simp only [inst, trT, lisT, qT, cellsT, waitsT]
    exact instL_made kids x st hg he hp hb h
  | .bound kids f, x, st, hg, he, hp, hb, _ => by
    have hout := (instL_out kids { x with e := st.nextE } (st.cont x)).1
    have hstep := (instL_step kids { x with e := st.nextE } none (st.cont x) (good_cont hg he)
      (by simp [St.cont]) hp hb trivial).1
    simp only [inst, trT, lisT, qT, cellsT, waitsT]
    by_cases h : (evL kids).2 = none
    · obtain ⟨N, hN⟩ := instL_made kids { x with e := st.nextE } (st.cont x)
        (good_cont hg he) (by simp [St.cont]) hp hb h
      simp only [outcome, h] at hout
      simp only [h, ite_true]
      cases hr : instL { x with e := st.nextE } kids none (st.cont x) with
      | mk b o =>
        rw [hr] at hN hout
        simp only at hout; subst hout
        exact ⟨N, hN.place, hN.others, hN.new, hN.shown, hN.lis, hN.queue, hN.binds, hN.tasks⟩
    · simp only [h, ite_false]
      cases he' : (evL kids).2 with
      | none => exact absurd he' h
      | some e =>
        simp only [outcome, he'] at hout
        cases hr : instL { x with e := st.nextE } kids none (st.cont x) with
        | mk b o =>
          rw [hr] at hout hstep
          simp only at hout; subst hout
          simp only
          have hx := destroy_exact hg hstep
          have sd := destroyed_step x.e hg hstep
          obtain ⟨⟨d1, d2, d3, d4, d5, d6⟩, -⟩ := destroy_step hg hstep
          have hL := sd.len
          have hE := sd.nextE
          generalize b.destroy st.nextE = st1 at hx sd d1 d2 d3 d4 d5 d6 hL hE
          have a1 := add_step (x := x) [] x.before (.el "em") sd.good (Nat.lt_of_lt_of_le he hE) (Nat.lt_of_lt_of_le hp hL)
          have a2 := add_step (x := { x with p := st1.len }) [] none (.text f) a1.good (Nat.lt_of_lt_of_le he hE)
            (by simp [St.add])
          have m2 : Made st1.len none [.text f] [] [] [] [] (st1.add x x.before (.el "em"))
              ((st1.add x x.before (.el "em")).add { x with p := st1.len } none (.text f)) _ :=
            add_made (x := { x with p := st1.len }) none (.text f) (.text f)
              ⟨by simp [St.add, upd], fun b hb => by have := (sd.good.binds b hb).2; simp only [St.add]; omega⟩
          have m := el_made (q0 := []) a1.good (Nat.lt_of_lt_of_le hp hL) rfl rfl sd.good rfl rfl (by simp [St.add]) rfl rfl a2 m2
          refine ⟨[st1.len], ?_, ?_, ?_, m.shown, ?_, ?_, ?_, ?_⟩
          · rw [← (hx x.p hp).1]; exact m.place
          · intro q hq hqp; rw [← (hx q hq).1]; exact m.others q (by omega) hqp
          · simpa using hL
          · have := m.lis; rw [d4] at this; exact this
          · have := m.queue; rw [d5] at this; exact this
          · have := m.binds; rw [d3] at this; exact this
          · have := m.tasks; rw [d6] at this; exact this
/-- `inst_made` for a fragment. -/
theorem instL_made : ∀ (ts : List Tm) (x : Env) (st : St), Good st → x.e < st.nextE → x.p < st.len →
    (∀ j, x.before = some j → j < st.len) → (evL ts).2 = none →
    ∃ N, Made x.p x.before (trL ts) (lisL ts) (qL x.intro x.inner ts) (cellsL ts) (waitsL ts) st
      (instL x ts none st).1 N
  | [], x, st, _, _, _, _, _ => by
    simp only [instL, trL, lisL, qL, cellsL, waitsL]
    exact ⟨[], .skip rfl (by simp) (by simp) (by simp) (by simp)⟩
  | t :: ts, x, st, hg, he, hp, hb, h => by
    simp only [evL, Ev.seq] at h
    cases h1 : (ev t).2 with
    | some e => rw [h1] at h; simp at h
    | none =>
      rw [h1] at h
      simp only at h
      obtain ⟨N, hN⟩ := inst_made t x st hg he hp hb h1
      have s1 := (inst_step t x none st hg he hp hb trivial).1
      have hout := (inst_out t x st).1
      simp only [outcome, h1] at hout
      simp only [instL, trL, lisL, qL, cellsL, waitsL]
      cases hr : inst x t none st with
      | mk b o =>
        rw [hr] at hN s1 hout
        simp only at hout; subst hout
        have he' : x.e < b.nextE := Nat.lt_of_lt_of_le he s1.nextE
        have hp' : x.p < b.len := Nat.lt_of_lt_of_le hp s1.len
        have hb' : ∀ j, x.before = some j → j < b.len := fun j hj => Nat.lt_of_lt_of_le (hb j hj) s1.len
        obtain ⟨M, hM⟩ := instL_made ts x b s1.good he' hp' hb' h
        have s2 := (instL_step ts x none b s1.good he' hp' hb' trivial).1
        exact ⟨N ++ M, hN.trans hM hb hp s2 s1.len s1.good⟩
end

/-! ## mount -/

/-- What the lists of a state are, for the comparison of two states: the owned nodes, the text
    effects, the listeners, what the next flush runs, the waiting content. -/
def St.lists (st : St) := (st.conts, st.own, st.binds, st.lis, st.queue, st.tasks)

/-- **A mount that throws** (api.mount.throw): for every template, target, anchor and state, when
    the evaluation of the component ends with an exception that no boundary takes, at whatever step,
    `mount` throws that exception, and every node that existed, the target included, has exactly the
    children and the content that it had: nothing of what was inserted is left. -/
theorem mount_throw (m : Mode) (p : Nat) (before : Option Nat) (b : List Tm) (st : St) (e : Exc)
    (hg : Good st) (hp : p < st.len) (hb : ∀ j, before = some j → j < st.len) (he : (evL b).2 = some e) :
    (mount m p before b st).2 = .error e ∧
      ∀ q, q < st.len → (mount m p before b st).1.kids q = st.kids q ∧
        (mount m p before b st).1.kind q = st.kind q := by
  have h1 := (instL_out b ⟨p, st.nextE, before, m.intro, m.dev, none⟩ st.root).1
  have h2 := (instL_step b ⟨p, st.nextE, before, m.intro, m.dev, none⟩ none st.root (good_root hg)
    (by simp [St.root]) hp hb trivial).1
  simp only [outcome, he] at h1
  unfold mount
  cases hr : instL ⟨p, st.nextE, before, m.intro, m.dev, none⟩ b none st.root with
  | mk b' o =>
    rw [hr] at h1 h2
    simp only at h1; subst h1
    exact ⟨rfl, destroy_exact hg h2⟩

/-- **The cleanup of a mount that throws** (api.mount.throw-cleanup): in the same situation, the
    listeners of the window, the document and the body are those before the call, so an event runs
    the handlers that it would have run; no text effect, no callback, no intro and no waiting
    content of the failed instance is left either. -/
theorem mount_throw_cleanup (m : Mode) (p : Nat) (before : Option Nat) (b : List Tm) (st : St) (e : Exc)
    (hg : Good st) (hp : p < st.len) (hb : ∀ j, before = some j → j < st.len) (he : (evL b).2 = some e) :
    (mount m p before b st).1.lists = st.lists ∧
      ∀ g type, dispatch g type (mount m p before b st).1 = dispatch g type st := by
  have h1 := (instL_out b ⟨p, st.nextE, before, m.intro, m.dev, none⟩ st.root).1
  have h2 := (instL_step b ⟨p, st.nextE, before, m.intro, m.dev, none⟩ none st.root (good_root hg)
    (by simp [St.root]) hp hb trivial).1
  simp only [outcome, he] at h1
  have : (mount m p before b st).1.lists = st.lists := by
    unfold mount
    cases hr : instL ⟨p, st.nextE, before, m.intro, m.dev, none⟩ b none st.root with
    | mk b' o =>
      rw [hr] at h1 h2
      simp only at h1; subst h1
      obtain ⟨⟨d1, d2, d3, d4, d5, d6⟩, -⟩ := destroy_step hg h2
      simp only [St.lists, d1, d2, d3, d4, d5, d6]
  refine ⟨this, fun g type => ?_⟩
  simp only [St.lists, Prod.mk.injEq] at this
  simp only [dispatch, this.2.2.2.1]

/-- **A mount that does not throw** (sec-mount): the root container of the new instance is returned,
    and `Made` holds with the meaning of the template. -/
theorem mount_ok (m : Mode) (p : Nat) (before : Option Nat) (b : List Tm) (st : St)
    (hg : Good st) (hp : p < st.len) (hb : ∀ j, before = some j → j < st.len) (he : (evL b).2 = none) :
    (mount m p before b st).2 = .ok st.nextE ∧
      ∃ N, Made p before (trL b) (lisL b) (qL m.intro none b) (cellsL b) (waitsL b) st
        (mount m p before b st).1 N := by
  have h1 := (instL_out b ⟨p, st.nextE, before, m.intro, m.dev, none⟩ st.root).1
  obtain ⟨N, hN⟩ := instL_made b ⟨p, st.nextE, before, m.intro, m.dev, none⟩ st.root (good_root hg)
    (by simp [St.root]) hp hb he
  simp only [outcome, he] at h1
  unfold mount
  cases hr : instL ⟨p, st.nextE, before, m.intro, m.dev, none⟩ b none st.root with
  | mk b' o =>
    rw [hr] at h1 hN
    simp only at h1; subst h1
    exact ⟨rfl, N, hN.place, hN.others, hN.new, hN.shown, hN.lis, hN.queue, hN.binds, hN.tasks⟩

/-- What a mount logs is what the evaluation logs, whether it throws or not, and it emits no
    warning. -/
theorem mount_log (m : Mode) (p : Nat) (before : Option Nat) (b : List Tm) (st : St) :
    (mount m p before b st).1.log = st.log ++ (evL b).1 ∧ (mount m p before b st).1.warns = st.warns := by
  have h := instL_out b ⟨p, st.nextE, before, m.intro, m.dev, none⟩ st.root
  unfold mount
  split <;> rename_i hr <;> rw [hr] at h <;> exact h.2

/-- `mount` keeps states well formed. -/
theorem mount_good (m : Mode) (p : Nat) (before : Option Nat) (b : List Tm) (st : St)
    (hg : Good st) (hp : p < st.len) (hb : ∀ j, before = some j → j < st.len) :
    Good (mount m p before b st).1 ∧ st.len ≤ (mount m p before b st).1.len := by
  have h2 := (instL_step b ⟨p, st.nextE, before, m.intro, m.dev, none⟩ none st.root (good_root hg)
    (by simp [St.root]) hp hb trivial).1
  unfold mount
  split <;> rename_i hr <;> rw [hr] at h2
  · exact ⟨h2.good, h2.len⟩
  · exact ⟨destroy_good h2, h2.len⟩
  · exact ⟨destroy_good h2, h2.len⟩

/-! ## Updates -/

mutual
/-- An assignment changes the text of what reads the variable, and nothing else: what was shown is
    shown with the new value. -/
theorem shown_assign (c v : String) (st : St) : ∀ (t : Tr) (n : Nat), Shown st t n → Shown (assign c v st) t n
  | .text s, n, h => by
    simp only [Shown, assign] at h ⊢
    refine ⟨?_, h.2⟩
    have : st.binds.any (fun b => b.2.1 == n && b.2.2 == c) = false := by
      rw [List.any_eq_false]; intro b hb; simp [h.2 b hb]
    simp [h.1, this]
  | .cell k, n, h => by
    simp only [Shown, assign] at h ⊢
    obtain ⟨h1, ⟨b, hb, e⟩, h3⟩ := h
    refine ⟨?_, ⟨b, hb, e⟩, h3⟩
    by_cases hk : k = c
    · subst hk
      have : st.binds.any (fun b => b.2.1 == n && b.2.2 == k) = true :=
        List.any_eq_true.mpr ⟨b, hb, by simp [e]⟩
      simp [h1, this]
    · have : st.binds.any (fun b => b.2.1 == n && b.2.2 == c) = false := by
        rw [List.any_eq_false]
        intro b hb hm
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        exact hk ((h3 b hb hm.1).symm.trans hm.2)
      simp [h1, this, hk]
  | .el tag ks, n, h => by
    simp only [Shown] at h ⊢
    exact ⟨by simp [assign, h.1], shownL_assign c v st ks _ h.2⟩
  | .mark, n, h => by
    simp only [Shown] at h ⊢
    simp [assign, h]
/-- `shown_assign` for a list. -/
theorem shownL_assign (c v : String) (st : St) : ∀ (ts : List Tr) (ns : List Nat), ShownL st ts ns →
    ShownL (assign c v st) ts ns
  | [], ns, h => h
  | t :: ts, ns, h => by
    simp only [ShownL] at h ⊢
    obtain ⟨n, ns', e, h1, h2⟩ := h
    exact ⟨n, ns', e, shown_assign c v st t n h1, shownL_assign c v st ts ns' h2⟩
end

end SvelteSSR.Pkg18SsrHydration04
