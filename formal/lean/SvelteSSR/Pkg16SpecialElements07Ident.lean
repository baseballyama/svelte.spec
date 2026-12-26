/-
  Annex D.7 (SvelteSSR), package 16-special-elements-07: head content that is missing for any of the instances
  (svelte-head.hydrate.missing).

  `svelte_head_hydrate_missing` is about markers that identify the component, as those of the reference do: then an instance
  cannot know that the block it finds is that of a later instance, and the blocks that are there have to be those of the first
  instances. The markers are implementation-defined (Annex E). `label` gives each component element of a template the place where it is as its
  identity, with the keys of the blocks around it, so that a marker identifies the instance. It changes nothing of what the
  template renders (`label_out`), the identities of a render are different (`label_nodup`), and the requirement holds for every
  choice of the blocks that are there (`svelte_head_hydrate_missing_any`).
-/
import SvelteSSR.Pkg16SpecialElements07Reqs

namespace SvelteSSR.Pkg16SpecialElements07

/-- A number as a text; no such text is the start of another one. -/
def code : Nat → Str
  | 0 => ['b']
  | n + 1 => 'a' :: code n

theorem code_inj : ∀ {i j : Nat} {x y : Str}, code i ++ x = code j ++ y → i = j
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, _, h => by simp [code] at h
  | _ + 1, 0, _, _, h => by simp [code] at h
  | i + 1, j + 1, _, _, h => by
    simp only [code, List.cons_append, List.cons.injEq, true_and] at h
    rw [code_inj h]

mutual
/-- A node whose component elements have the identity of their place; `p` is that of the node. -/
def labN (p : Str) : Node → Node
  | .el tag ats cs => .el tag ats (labL p cs)
  | .block e body => .block e fun k => labL (p ++ code k) (body k)
  | .comp _ body => .comp p (labL p body)
  | .head content => .head (labL p content)
  | n => n
/-- `labN` for a list. -/
def labL (p : Str) : List Node → List Node
  | [] => []
  | n :: ns => labN (p ++ ['b']) n :: labL (p ++ ['a']) ns
end

/-- The template of a component whose component elements have the identity of their place. The component itself has the empty one. -/
def label (body : List Node) : List Node := labL [] body

/-- The number of `svelte:head` elements at the top level of a template. -/
def nHeads : List Node → Nat
  | [] => 0
  | .head _ :: ns => nHeads ns + 1
  | _ :: ns => nHeads ns

mutual
/-- Each component has at most one `svelte:head` element (svelte-head.duplicate). -/
def OneN : Node → Prop
  | .el _ _ cs => OneL cs
  | .block _ body => ∀ k, OneL (body k)
  | .comp _ body => nHeads body ≤ 1 ∧ OneL body
  | .head content => OneL content
  | _ => True
/-- `OneN` for a list. -/
def OneL : List Node → Prop
  | [] => True
  | n :: ns => OneN n ∧ OneL ns
end

/-! ## A labelled template renders the same -/

/-- Two outputs differ at most in the identities of the components. -/
def Alike (a b : Out) : Prop := a.here = b.here ∧ a.heads.map (·.2) = b.heads.map (·.2) ∧ a.titles = b.titles

theorem Alike.refl (a : Out) : Alike a a := ⟨rfl, rfl, rfl⟩

theorem Alike.add {a b c d : Out} (h : Alike a b) (g : Alike c d) : Alike (a.add c) (b.add d) := by
  simp only [Alike, Out.add, List.map_append, h.1, h.2.1, h.2.2, g.1, g.2.1, g.2.2, and_self]

theorem Alike.keys {f g : Nat → Out} (h : ∀ k, Alike (f k) (g k)) : ∀ ks, Alike (outKeys f ks) (outKeys g ks)
  | [] => .refl _
  | k :: ks => by
    refine Alike.add ?_ (Alike.keys h ks)
    exact ⟨by simp only [Out.branch, (h k).1], (h k).2.1, (h k).2.2⟩

theorem outTitles_lab (E : Env) : ∀ (ns : List Node) (p : Str), outTitles E (labL p ns) = outTitles E ns
  | [], _ => rfl
  | n :: ns, p => by cases n <;> simp [labL, labN, outTitles, outTitles_lab E ns]

mutual
theorem outN_lab (E : Env) : ∀ (n : Node) (p : Str), Alike (outN E (labN p n)) (outN E n)
  | .text _, _ | .html _, _ | .title _, _ | .head _, _ | .glob _ _, _ => .refl _
  | .el tag ats cs, p => by
    have h := outL_lab E cs p
    exact ⟨by simp only [labN, outN, h.1], h.2.1, h.2.2⟩
  | .block e body, p => by
    have h := Alike.keys (f := fun k => (outL E (labL (p ++ code k) (body k))).add { titles := outTitles E (labL (p ++ code k) (body k)) })
      (g := fun k => (outL E (body k)).add { titles := outTitles E (body k) })
      (fun k => (outL_lab E (body k) _).add (by rw [outTitles_lab]; exact .refl _)) (keys E e)
    exact ⟨by simp only [labN, outN, Out.between, h.1], h.2.1, h.2.2⟩
  | .comp g body, p => by
    have h := (outH_lab E p g body p).add (outL_lab E body p)
    exact ⟨by simp only [labN, outN, Out.between, h.1], h.2.1, h.2.2⟩
theorem outL_lab (E : Env) : ∀ (ns : List Node) (p : Str), Alike (outL E (labL p ns)) (outL E ns)
  | [], _ => .refl _
  | n :: ns, _ => (outN_lab E n _).add (outL_lab E ns _)
theorem outH_lab (E : Env) (g h : Str) : ∀ (ns : List Node) (p : Str), Alike (outH E g (labL p ns)) (outH E h ns)
  | [], _ => .refl _
  | .head content :: ns, p => by
    have h1 := outL_lab E content (p ++ ['b'])
    refine Alike.add ?_ (outH_lab E g h ns _)
    refine ⟨rfl, ?_, ?_⟩
    · simp only [Out.asHead, Out.add, List.append_nil, List.map_cons, h1.1, h1.2.1]
    · simp only [Out.asHead, Out.add, h1.2.2, outTitles_lab]
  | .text _ :: ns, _ | .el .. :: ns, _ | .html _ :: ns, _ | .title _ :: ns, _ | .block .. :: ns, _ | .comp .. :: ns, _ | .glob .. :: ns, _ =>
    outH_lab E g h ns _
end

/-- **The identities change nothing of what a template renders**: the nodes, the head contents in their order, and the titles. -/
theorem label_out (E : Env) (h : Str) (body : List Node) : Alike (outN E (.comp [] (label body))) (outN E (.comp h body)) :=
  outN_lab E (.comp h body) []

/-! ## The identities are different -/

/-- The identities of the components of the head contents of an output. -/
def Out.names (o : Out) : List Str := o.heads.map (·.1)

theorem names_add (a b : Out) : (a.add b).names = a.names ++ b.names := by simp [Out.names, Out.add]

theorem no_fork {p x y s : Str} {c d : Char} (h1 : p ++ c :: x = s) (h2 : p ++ d :: y = s) : c = d := by
  have := List.append_cancel_left (h1.trans h2.symm)
  exact (List.cons.inj this).1

theorem keys_names {f : Nat → Out} {p s : Str} (h : ∀ k, (f k).names.count s ≤ 1 ∧ (0 < (f k).names.count s → ∃ x, p ++ (code k ++ x) = s)) :
    ∀ {ks : List Nat}, ks.Nodup → (outKeys f ks).names.count s ≤ 1 ∧ (0 < (outKeys f ks).names.count s → ∃ k ∈ ks, ∃ x, p ++ (code k ++ x) = s)
  | [], _ => by simp [outKeys, Out.names]
  | k :: ks, nd => by
    rw [List.nodup_cons] at nd
    have ih := keys_names h nd.2
    have e : (outKeys f (k :: ks)).names.count s = (f k).names.count s + (outKeys f ks).names.count s := by
      simp only [outKeys, names_add, List.count_append]; rfl
    rw [e]
    constructor
    · refine Classical.byContradiction fun hn => ?_
      have h1 := (h k).1
      have h2 := ih.1
      obtain ⟨x, hx⟩ := (h k).2 (by omega)
      obtain ⟨j, hj, y, hy⟩ := ih.2 (by omega)
      have := code_inj (List.append_cancel_left (hx.trans hy.symm))
      exact nd.1 (this ▸ hj)
    · intro hp
      by_cases h0 : 0 < (f k).names.count s
      · exact ⟨k, .head _, (h k).2 h0⟩
      · obtain ⟨j, hj, r⟩ := ih.2 (by omega)
        exact ⟨j, .tail _ hj, r⟩

theorem labL_step (E : Env) (s : Str) (n : Node) (ns : List Node) (p g : Str) (hn : nHeads (n :: ns) = nHeads ns)
    (hh : outH E g (labL p (n :: ns)) = outH E g (labL (p ++ ['a']) ns))
    (h1 : (outN E (labN (p ++ ['b']) n)).names.count s ≤ 1 ∧ (0 < (outN E (labN (p ++ ['b']) n)).names.count s → ∃ x, p ++ ['b'] ++ x = s))
    (h2 : ∃ r, (outL E (labL (p ++ ['a']) ns)).names.count s + (outH E g (labL (p ++ ['a']) ns)).names.count s = (if s = g then nHeads ns else 0) + r ∧
      r ≤ 1 ∧ (0 < r → ∃ c x, p ++ ['a'] ++ c :: x = s)) :
    ∃ r, (outL E (labL p (n :: ns))).names.count s + (outH E g (labL p (n :: ns))).names.count s = (if s = g then nHeads (n :: ns) else 0) + r ∧
      r ≤ 1 ∧ (0 < r → ∃ c x, p ++ c :: x = s) := by
  obtain ⟨r, e, l, k⟩ := h2
  have a1 : (outL E (labL p (n :: ns))).names = (outN E (labN (p ++ ['b']) n)).names ++ (outL E (labL (p ++ ['a']) ns)).names := by
    simp only [labL, outL, names_add]
  refine ⟨(outN E (labN (p ++ ['b']) n)).names.count s + r, ?_, ?_, ?_⟩
  · rw [a1, hh, hn, List.count_append]; omega
  · refine Classical.byContradiction fun h => ?_
    obtain ⟨x, f1⟩ := h1.2 (by omega)
    obtain ⟨d, y, f2⟩ := k (by omega)
    rw [List.append_assoc] at f1 f2
    exact absurd (no_fork f1 f2) (by decide)
  · intro h
    by_cases h0 : 0 < r
    · obtain ⟨d, y, f2⟩ := k h0
      rw [List.append_assoc] at f2; exact ⟨_, _, f2⟩
    · obtain ⟨x, f1⟩ := h1.2 (by omega)
      rw [List.append_assoc] at f1; exact ⟨_, _, f1⟩

mutual
theorem labN_names (E : Env) (s : Str) : ∀ (n : Node) (p : Str), OneN n →
    (outN E (labN p n)).names.count s ≤ 1 ∧ (0 < (outN E (labN p n)).names.count s → ∃ x, p ++ x = s)
  | .text _, _, _ | .html _, _, _ | .title _, _, _ | .head _, _, _ | .glob _ _, _, _ => by simp [labN, outN, Out.names]
  | .el tag ats cs, p, o => by
    obtain ⟨r, e, h1, h2⟩ := labL_names E s cs p ('x' :: s) o
    have hs : s ≠ 'x' :: s := fun h => by simpa using congrArg List.length h
    rw [ite_eq_right hs] at e
    have e0 : (outN E (labN p (.el tag ats cs))).names = (outL E (labL p cs)).names := rfl
    rw [e0]
    refine ⟨by omega, fun h => ?_⟩
    obtain ⟨c, x, h⟩ := h2 (by omega)
    exact ⟨c :: x, h⟩
  | .block e body, p, o => by
    have h : ∀ k, ((outL E (labL (p ++ code k) (body k))).add { titles := outTitles E (labL (p ++ code k) (body k)) }).names.count s ≤ 1 ∧
        (0 < ((outL E (labL (p ++ code k) (body k))).add { titles := outTitles E (labL (p ++ code k) (body k)) }).names.count s →
          ∃ x, p ++ (code k ++ x) = s) := by
      intro k
      obtain ⟨r, e, h1, h2⟩ := labL_names E s (body k) (p ++ code k) ('x' :: s) (o k)
      have hs : s ≠ 'x' :: s := fun h => by simpa using congrArg List.length h
      rw [ite_eq_right hs] at e
      have e0 : ((outL E (labL (p ++ code k) (body k))).add { titles := outTitles E (labL (p ++ code k) (body k)) }).names =
        (outL E (labL (p ++ code k) (body k))).names := by rw [names_add]; exact List.append_nil _
      rw [e0]
      refine ⟨by omega, fun h => ?_⟩
      obtain ⟨c, x, h⟩ := h2 (by omega)
      exact ⟨c :: x, by rw [← h, List.append_assoc]⟩
    have := keys_names h (keys_nodup E e)
    exact ⟨this.1, fun h => (this.2 h).elim fun k h => h.2.elim fun x h => ⟨_, h⟩⟩
  | .comp g body, p, o => by
    obtain ⟨r, e, h1, h2⟩ := labL_names E s body p p o.2
    have e0 : (outN E (labN p (.comp g body))).names.count s = (outL E (labL p body)).names.count s + (outH E p (labL p body)).names.count s := by
      have : (outN E (labN p (.comp g body))).names = ((outH E p (labL p body)).add (outL E (labL p body))).names := rfl
      rw [this, names_add, List.count_append, Nat.add_comm]
    rw [e0, e]
    by_cases hs : s = p
    · have h0 : ¬ 0 < r := fun h => by
        obtain ⟨c, x, h⟩ := h2 h
        rw [hs] at h
        simpa using congrArg List.length h
      have := o.1
      rw [ite_eq_left hs]
      exact ⟨by omega, fun _ => ⟨[], by simp [hs]⟩⟩
    · rw [ite_eq_right hs]
      refine ⟨by omega, fun h => ?_⟩
      obtain ⟨c, x, h⟩ := h2 (by omega)
      exact ⟨c :: x, h⟩
/-- The identity `s` in the output of a list: as often as there are `svelte:head` elements if it is that of the component, and otherwise at most once,
    and only if it is that of a place in the list. -/
theorem labL_names (E : Env) (s : Str) : ∀ (ns : List Node) (p g : Str), OneL ns →
    ∃ r, (outL E (labL p ns)).names.count s + (outH E g (labL p ns)).names.count s = (if s = g then nHeads ns else 0) + r ∧ r ≤ 1 ∧
      (0 < r → ∃ c x, p ++ c :: x = s)
  | [], _, _, _ => ⟨0, by simp [labL, outL, outH, Out.names, nHeads], by omega, by omega⟩
  | .head content :: ns, p, g, o => by
    obtain ⟨r1, e1, h1, k1⟩ := labL_names E s content (p ++ ['b']) ('x' :: s) o.1
    obtain ⟨r2, e2, h2, k2⟩ := labL_names E s ns (p ++ ['a']) g o.2
    have hs : s ≠ 'x' :: s := fun h => by simpa using congrArg List.length h
    rw [ite_eq_right hs] at e1
    have a1 : (outL E (labL p (.head content :: ns))).names = (outL E (labL (p ++ ['a']) ns)).names := by
      simp [labL, labN, outL, outN, Out.add, Out.names]
    have a2 : (outH E g (labL p (.head content :: ns))).names =
        g :: ((outL E (labL (p ++ ['b']) content)).names ++ (outH E g (labL (p ++ ['a']) ns)).names) := by
      simp [labL, labN, outH, Out.asHead, Out.add, Out.names]
    refine ⟨(outL E (labL (p ++ ['b']) content)).names.count s + r2, ?_, ?_, ?_⟩
    · rw [a1, a2, List.count_cons, List.count_append]
      by_cases h : s = g
      · simp only [h, ite_true, beq_self_eq_true, nHeads] at e2 ⊢; omega
      · have h' : ¬ g = s := fun e => h e.symm
        simp only [h, ite_false, beq_iff_eq, h'] at e2 ⊢; omega
    · refine Classical.byContradiction fun hn => ?_
      obtain ⟨c, x, f1⟩ := k1 (by omega)
      obtain ⟨d, y, f2⟩ := k2 (by omega)
      rw [List.append_assoc] at f1 f2
      exact absurd (no_fork f1 f2) (by decide)
    · intro h
      by_cases h0 : 0 < r2
      · obtain ⟨d, y, f2⟩ := k2 h0
        rw [List.append_assoc] at f2; exact ⟨_, _, f2⟩
      · obtain ⟨c, x, f1⟩ := k1 (by omega)
        rw [List.append_assoc] at f1; exact ⟨_, _, f1⟩
  | .text a :: ns, p, g, o => labL_step E s (.text a) ns p g (by simp [nHeads]) rfl (labN_names E s (.text a) _ o.1) (labL_names E s ns _ g o.2)
  | .el a b c :: ns, p, g, o => labL_step E s (.el a b c) ns p g (by simp [nHeads]) rfl (labN_names E s (.el a b c) _ o.1) (labL_names E s ns _ g o.2)
  | .html a :: ns, p, g, o => labL_step E s (.html a) ns p g (by simp [nHeads]) rfl (labN_names E s (.html a) _ o.1) (labL_names E s ns _ g o.2)
  | .title a :: ns, p, g, o => labL_step E s (.title a) ns p g (by simp [nHeads]) rfl (labN_names E s (.title a) _ o.1) (labL_names E s ns _ g o.2)
  | .block a b :: ns, p, g, o => labL_step E s (.block a b) ns p g (by simp [nHeads]) rfl (labN_names E s (.block a b) _ o.1) (labL_names E s ns _ g o.2)
  | .comp a b :: ns, p, g, o => labL_step E s (.comp a b) ns p g (by simp [nHeads]) rfl (labN_names E s (.comp a b) _ o.1) (labL_names E s ns _ g o.2)
  | .glob a b :: ns, p, g, o => labL_step E s (.glob a b) ns p g (by simp [nHeads]) rfl (labN_names E s (.glob a b) _ o.1) (labL_names E s ns _ g o.2)
end

/-- **The head contents of a render of a labelled template have different identities.** -/
theorem label_nodup (E : Env) {body : List Node} (h1 : nHeads body ≤ 1) (h2 : OneL body) :
    ((outN E (.comp [] (label body))).heads.map (·.1)).Nodup := by
  rw [List.nodup_iff_count]
  exact fun s => (labN_names E s (.comp [] body) [] ⟨h1, h2⟩).1

/-! ## Any head content may be missing -/

/-- With different identities, any choice of the blocks of the server output is one of the first instances. -/
theorem holds_any {K : List Chunk} {hs : List (Str × List D)} (nd : (hs.map (·.1)).Nodup) (once : ((opens K).map Blk.h).Nodup)
    (sub : ∀ b ∈ opens K, (b.h, erL b.B) ∈ hs) : Holds false K hs := by
  intro h
  simp only [Bool.false_eq_true, ite_false]
  have one : ∀ {α : Type} (f : α → Str) (l : List α), (l.map f).Nodup → ∀ a ∈ l, (l.filter fun x => f x = f a) = [a] := by
    intro α f l
    induction l with
    | nil => intro _ a ha; cases ha
    | cons x l ih =>
      intro nd a ha
      rw [List.map_cons, List.nodup_cons] at nd
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [List.filter_cons]
        simp only [decide_true, ite_true, List.cons.injEq, true_and, List.filter_eq_nil_iff, decide_eq_true_eq]
        exact fun y hy e => nd.1 (e ▸ List.mem_map_of_mem hy)
      · rw [List.filter_cons]
        have : ¬ f x = f a := fun e => nd.1 (e ▸ List.mem_map_of_mem ha)
        simp only [this, decide_false, Bool.false_eq_true, ite_false]
        exact ih nd.2 a ha
  cases e : ofH h (opens K) with
  | nil => exact List.nil_prefix
  | cons b L =>
    have hb : b ∈ opens K ∧ b.h = h := by
      have : b ∈ ofH h (opens K) := e ▸ .head _
      simpa [ofH] using this
    obtain ⟨hb, rfl⟩ := hb
    have e1 := one Blk.h (opens K) once b hb
    have e2 := one (fun p : Str × List D => p.1) hs nd _ (sub b hb)
    have e3 : b :: L = [b] := by rw [← e]; exact e1
    rw [e3]
    simp only at e2
    rw [e2]
    exact List.prefix_refl _

/-- The document before hydration when any head content may be missing: as `Page`, with any of the head blocks of the server output, in any order,
    each at most once. -/
structure PageAny (E : Env) (h : Str) (body : List Node) (P : Doc) (n : Nat) (a F b : List DN) (K : List Chunk) : Prop where
  out : ∃ r s, render E.orc h body () = (.ok r, s) ∧ erL F = r.out.here ∧ ∀ x ∈ opens K, (x.h, erL x.B) ∈ r.out.heads
  once : ((opens K).map Blk.h).Nodup
  head : P.head = curK K
  target : P.target = a ++ F ++ b
  free : ∀ x ∈ a, ∀ i, x ≠ .com i cO
  other : ∀ x, .host x ∈ K → ∀ p ∈ (outN E (.comp h body)).heads, ∀ i, x ≠ .com i (sO p.1)
  raw : ∀ b, .done b ∉ K
  nd : (idsF P.head ++ idsF P.target).Nodup
  lt : ∀ x ∈ idsF P.head ++ idsF P.target, x < n

theorem PageAny.page {E : Env} {h : Str} {body : List Node} {P : Doc} {n : Nat} {a F b : List DN} {K : List Chunk} (g : PageAny E h body P n a F b K)
    (nd : ((outN E (.comp h body)).heads.map (·.1)).Nodup) : Page false E h body P n a F b K := by
  obtain ⟨r, s, hr, hF, hK⟩ := g.out
  obtain ⟨r', s', hr', hout, -⟩ := title_server_values E h body
  rw [hr] at hr'
  simp only [Prod.mk.injEq, Except.ok.injEq] at hr'
  obtain ⟨rfl, rfl⟩ := hr'
  refine ⟨⟨r, s, hr, hF, holds_any ?_ g.once hK⟩, g.head, g.target, g.free, g.other, g.raw, g.nd, g.lt⟩
  rw [hout]
  simpa [Out.srv, List.map_map, Function.comp_def] using nd

/-- **svelte-head.hydrate.missing for any instances**: with markers that identify the instance (`label`), whatever head content of the server output is
    in `document.head`, and in whatever order, hydration emits no warning and keeps the nodes of the target and of `document.head`; the missing
    content is created once, after all nodes of `document.head`; flushes change it in place, and `unmount` removes the nodes of the instance and no others. -/
theorem svelte_head_hydrate_missing_any {E : Env} {body : List Node} (h1 : nHeads body ≤ 1) (h2 : OneL body) {P : Doc} {n : Nat} {a F b : List DN}
    {K : List Chunk} (g : PageAny E [] (label body) P n a F b K) : ∃ ns : List Nat, (∀ x ∈ ns, n ≤ x) ∧
    (hydrate E [] (label body) P n).warned = false ∧
    Live [] (label body) (slots K ++ ns.map .seg) a b E (hydrate E [] (label body) P n) ∧
    (hydrate E [] (label body) P n).doc.head.Perm (hosts (slots K) ++ (segsL (hydrate E [] (label body) P n).inst).flatMap (·.2)) ∧
    leaveF (dropped K n) (hydrate E [] (label body) P n).doc.head = leaveF (dropped K n) P.head ∧
    leaveF (dropped K n) (hydrate E [] (label body) P n).doc.target = leaveF (dropped K n) P.target ∧
    ∀ Es : List Env, (∃ ms : List Nat, Live [] (label body) (slots K ++ ns.map .seg ++ ms.map .seg) a b (Es.getLast?.getD E)
        ((hydrate E [] (label body) P n).updates Es)) ∧
      ((hydrate E [] (label body) P n).updates Es).unmount.doc.head = hosts (slots K) ∧
      ((hydrate E [] (label body) P n).updates Es).unmount.doc.target = a ++ b :=
  svelte_head_hydrate_missing (g.page (label_nodup E h1 h2))

end SvelteSSR.Pkg16SpecialElements07
