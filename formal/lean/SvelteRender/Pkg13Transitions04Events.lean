/-
  Annex D.6 (SvelteRender), work package 13-transitions-04: the calls of the dispatch of a transition
  event (transition.events.handlers). The dispatch is `Pkg12Events01.dispatch`; for an event that does
  not bubble it calls the capture listeners along the path, from the outermost node, and then the other
  listeners of the target (`callsOf_eq`). See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions04Reach

namespace SvelteRender.Pkg13Transitions04

open SvelteRender.BindEvents (Lis Call)
open SvelteRender.Pkg12Events01 (PEntry Env)

/-- The handler that a listener calls in the phase `cap` of an event of type `t`. -/
def handlerIn (t : String) (cap : Bool) : Lis HD → Option HD
  | .native u c h | .managed u c h => if u = t ∧ c = cap then some h else none
  | .root _ => none

/-- The calls of the listeners of one node in one phase. -/
def callsAt (t : String) (cap : Bool) (p : Nat × List (Lis HD)) : List (HD × Nat) :=
  (p.2.filterMap (handlerIn t cap)).map (·, p.1)

/-- A dispatch in which nothing has stopped the event. -/
def Free (st : Pkg12Events01.St HD) : Prop := st.stop = false ∧ st.imm = false ∧ st.stoppedAt = none

/-- The calls of a dispatch, as pairs of a handler and a node. -/
def logOf (st : Pkg12Events01.St HD) : List (HD × Nat) := st.log.map (fun c => (c.h, c.node))

variable {E : Env HD}

theorem walk_free (hd : ∀ x, (E.nd x).dels = []) (tgt : Option Nat) (b : Nat) :
    ∀ (xs : List Nat) (st : Pkg12Events01.St HD), Pkg12Events01.walk E tgt b xs st = st
  | [], _ => rfl
  | x :: xs, st => by
    have h : Pkg12Events01.dstep E tgt b x st = st := by
      simp [Pkg12Events01.dstep, Env.deleg, hd]
    simp only [Pkg12Events01.walk, h, walk_free hd tgt b xs st, ite_self]

theorem dgo_free (hd : ∀ x, (E.nd x).dels = []) (tgt : Option Nat) (cp : List Nat) (b : Nat) (was : Bool)
    {st : Pkg12Events01.St HD} (h : Free st) (s : Nat) : let r := Pkg12Events01.dgo E tgt cp b was st s
    Free r ∧ r.log = st.log ∧ r.threw = st.threw := by
  unfold Pkg12Events01.dgo
  dsimp only
  split
  · exact ⟨h, rfl, rfl⟩
  · rw [walk_free hd]
    exact ⟨⟨h.1, h.2.1, by simp [h.1, h.2.2]⟩, rfl, rfl⟩

theorem ddel_free (hd : ∀ x, (E.nd x).dels = []) (j b : Nat) {st : Pkg12Events01.St HD} (h : Free st) :
    let r := Pkg12Events01.ddel E j b st
    Free r ∧ r.log = st.log ∧ r.threw = st.threw := by
  obtain ⟨lg, stop, imm, threw, hA, sA⟩ := st
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  have h0 : Free ⟨lg, false, false, threw, hA, none⟩ := ⟨rfl, rfl, rfl⟩
  unfold Pkg12Events01.ddel
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  split
  · exact dgo_free hd _ _ _ _ h0 _
  · split
    · exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    split
    · exact ⟨h0, rfl, rfl⟩
    · exact dgo_free hd _ _ _ _ h0 _

theorem call_free (hf : ∀ h, E.fx h = {}) {st : Pkg12Events01.St HD} (h : Free st) (c : Call HD) :
    Free (Pkg12Events01.call E st c) ∧ logOf (Pkg12Events01.call E st c) = logOf st ++ [(c.h, c.node)] := by
  simp only [Pkg12Events01.call, hf, Free, logOf]
  exact ⟨⟨by simp [h.1], by simp [h.2.1], h.2.2⟩, by simp⟩

theorem invokeI_free (hf : ∀ h, E.fx h = {}) (hd : ∀ x, (E.nd x).dels = []) (j b : Nat) (cap : Bool)
    {st : Pkg12Events01.St HD} (h : Free st) (l : Lis HD) :
    Free (Pkg12Events01.invokeI E j b cap st l) ∧ logOf (Pkg12Events01.invokeI E j b cap st l) =
      logOf st ++ (handlerIn E.type cap l).toList.map (·, b) := by
  simp only [Pkg12Events01.invokeI, h.2.1, Bool.false_eq_true, ite_false]
  cases l with
  | native u c g =>
    simp only [Pkg12Events01.invoke, handlerIn]
    split
    · exact call_free hf h _
    · exact ⟨h, by simp⟩
  | managed u c g =>
    simp only [Pkg12Events01.invoke, handlerIn]
    split
    · split
      · exact call_free hf h _
      · obtain ⟨a, b', c'⟩ := ddel_free hd j b (st := { st with threw := false }) h
        dsimp only at a b' c' ⊢
        rw [ite_eq_right (by simp [c', a.2.2])]
        obtain ⟨x, y⟩ := call_free hf a ⟨g, b, b, .managed, c⟩
        exact ⟨x, by rw [y]; simp [logOf, b']⟩
    · exact ⟨h, by simp⟩
  | root u =>
    simp only [Pkg12Events01.invoke, handlerIn]
    split
    · obtain ⟨a, b', _⟩ := ddel_free hd j b h
      exact ⟨a, by simp [logOf, b']⟩
    · exact ⟨h, by simp⟩

theorem invokeAll_free (hf : ∀ h, E.fx h = {}) (hd : ∀ x, (E.nd x).dels = []) (j b : Nat) (cap : Bool) :
    ∀ (ls : List (Lis HD)) {st : Pkg12Events01.St HD}, Free st →
      Free (ls.foldl (Pkg12Events01.invokeI E j b cap) st) ∧
      logOf (ls.foldl (Pkg12Events01.invokeI E j b cap) st) =
        logOf st ++ callsAt E.type cap (b, ls)
  | [], _, h => ⟨h, by simp [callsAt]⟩
  | l :: ls, st, h => by
    obtain ⟨a, b'⟩ := invokeI_free hf hd j b cap h l
    obtain ⟨c, d⟩ := invokeAll_free hf hd j b cap ls a
    refine ⟨c, ?_⟩
    rw [List.foldl_cons, d, b']
    cases e : handlerIn E.type cap l <;> simp [callsAt, e]

theorem invokeNode_free (hf : ∀ h, E.fx h = {}) (hd : ∀ x, (E.nd x).dels = []) (cap : Bool)
    {st : Pkg12Events01.St HD} (h : Free st) {j : Nat} {p : Nat × List (Lis HD)} {t : Bool}
    (hj : E.path[j]? = some { node := p.1, isTarget := t }) (hl : (E.nd p.1).listeners = p.2) :
    Free (Pkg12Events01.invokeNode E cap st j) ∧
      logOf (Pkg12Events01.invokeNode E cap st j) = logOf st ++ callsAt E.type cap p := by
  simp only [Pkg12Events01.invokeNode, h.1, hj, hl, Bool.false_eq_true, ite_false]
  exact invokeAll_free hf hd j p.1 cap p.2 h

/-- The capture phase: from the outermost node inwards. -/
theorem capture_free (hf : ∀ h, E.fx h = {}) (hd : ∀ x, (E.nd x).dels = []) (path : List (Nat × List (Lis HD)))
    (hj : ∀ (j : Nat) (p : Nat × List (Lis HD)), path[j]? = some p → ∃ t, E.path[j]? = some { node := p.1, isTarget := t } ∧
      (E.nd p.1).listeners = p.2) :
    ∀ (n : Nat), n ≤ path.length → ∀ {st : Pkg12Events01.St HD}, Free st →
      Free ((List.range n).reverse.foldl (Pkg12Events01.invokeNode E true) st) ∧
      logOf ((List.range n).reverse.foldl (Pkg12Events01.invokeNode E true) st) =
        logOf st ++ (path.take n).reverse.flatMap (callsAt E.type true)
  | 0, _, _, h => ⟨h, by simp⟩
  | n + 1, hn, st, h => by
    have hp : path[n]? = some path[n] := List.getElem?_eq_getElem hn
    obtain ⟨t, a, b⟩ := hj n _ hp
    obtain ⟨c, d⟩ := invokeNode_free hf hd true h a b
    obtain ⟨e, f⟩ := capture_free hf hd path hj n (by omega) c
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons]
    refine ⟨e, ?_⟩
    rw [f, d, List.take_add_one, hp]
    simp only [Option.toList_some, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons, List.append_assoc]

/-- **The calls of a transition event** (transition.events.handlers): the event does not bubble, so its
    dispatch calls the capture listeners for its type along the path, from the outermost node to the
    target, and then the other listeners of the target; each listener once, on each node in the order in
    which the listeners were added. `L` are the listeners of the nodes, `x` is the target. -/
theorem callsOf_eq (r : EvRec) (hb : r.bubbles = false) (L : Nat → List (Lis HD)) (x : Nat) (xs : List Nat) :
    callsOf r ((x :: xs).map (fun n => (n, L n))) =
      ((x :: xs).map (fun n => (n, L n))).reverse.flatMap (callsAt r.type true) ++
        callsAt r.type false (x, L x) := by
  have look : ∀ (ns : List Nat) n, n ∈ ns → (ns.map (fun n => (n, L n))).lookup n = some (L n) := by
    intro ns n
    induction ns with
    | nil => simp
    | cons m ns ih =>
      intro hm
      simp only [List.map_cons, List.lookup_cons]
      by_cases e : n = m
      · subst e; simp
      · rw [show (n == m) = false by simpa using e]
        exact ih ((List.mem_cons.mp hm).resolve_left e)
  have hf : ∀ h, (envOf r.type ((x :: xs).map (fun n => (n, L n)))).fx h = {} := fun _ => rfl
  have hd : ∀ y, ((envOf r.type ((x :: xs).map (fun n => (n, L n)))).nd y).dels = [] := fun _ => rfl
  have hj : ∀ (j : Nat) (p : Nat × List (Lis HD)), ((x :: xs).map (fun n => (n, L n)))[j]? = some p →
      ∃ t, (envOf r.type ((x :: xs).map (fun n => (n, L n)))).path[j]? =
        some { node := p.1, isTarget := t } ∧
        ((envOf r.type ((x :: xs).map (fun n => (n, L n)))).nd p.1).listeners = p.2 := by
    intro j p h
    have hp : ((envOf r.type ((x :: xs).map (fun n => (n, L n)))).nd p.1).listeners = p.2 := by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      simp only [envOf, look (x :: xs) n hn, Option.getD_some]
    cases j with
    | zero =>
      simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at h
      exact ⟨true, by rw [← h]; rfl, hp⟩
    | succ j =>
      simp only [List.map_cons, List.getElem?_cons_succ] at h
      refine ⟨false, ?_, hp⟩
      simp only [envOf, List.map_cons, List.getElem?_cons_succ, List.getElem?_map] at h ⊢
      cases e : xs[j]? <;> simp_all
  have len : (envOf r.type ((x :: xs).map (fun n => (n, L n)))).path.length =
      ((x :: xs).map (fun n => (n, L n))).length := by simp [envOf]
  have be : Pkg12Events01.bubbleEntries (envOf r.type ((x :: xs).map (fun n => (n, L n)))).path r.bubbles =
      [0] := by
    rw [hb]
    simp only [Pkg12Events01.bubbleEntries, envOf, List.map_cons, List.length_cons, List.range_succ_eq_map,
      Bool.false_or]
    rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.mpr]
    intro j hj
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hj
    simp only [List.getElem?_cons_succ, List.getElem?_map]
    cases xs[n]? <;> simp
  have s0 : Free (Pkg12Events01.St.start {}) := ⟨rfl, rfl, rfl⟩
  obtain ⟨a, b⟩ := capture_free hf hd _ hj _ (Nat.le_refl _) s0
  obtain ⟨t, c, d⟩ := hj 0 (x, L x) rfl
  obtain ⟨_, f⟩ := invokeNode_free hf hd false a c d
  unfold callsOf Pkg12Events01.dispatch
  rw [be, len]
  refine f.trans ?_
  rw [b, List.take_length]
  rfl

end SvelteRender.Pkg13Transitions04
