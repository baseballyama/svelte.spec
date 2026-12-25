/-
  Annex D.6 (SvelteRender), work package 12-events-01: the requirements of
  `SvelteRender/Pkg12Events01Reqs.lean` without the hypothesis that no handler stops propagation.

  `dispatch_cut` compares a dispatch with the one in which the same handlers stop nothing: the logs are
  equal up to and including the first call that stops propagation. A delegated handler that does not run
  is therefore preceded by such a call:

  * `once_or_stopped`, `outside_root_any`, `late_registration_any`, `shadow_root_any`
    (event.delegate.nested-roots, event.delegate.outside-root, event.delegate.late-registration,
    event.delegate.shadow-root);
  * `once_in_document` (event.delegate.late-registration): a component whose mount target is the global
    document;
  * `user_after`, `user_before` (event.delegate.root-listener-order): the order at the mount target,
    whatever the handlers do.
-/
import SvelteRender.Pkg12Events01Reqs

namespace SvelteRender.Pkg12Events01

open SvelteRender.BindEvents (Lis Call CallKind)

variable {V : Type}

/-! ## The dispatch up to the first stop -/

/-- The same handlers without `stopPropagation()` and `stopImmediatePropagation()`
    (event.delegate.stop). -/
def hush (fx : V → Eff) : V → Eff := fun h => { throws := (fx h).throws }

/-- The dispatch with `hush`. -/
def Env.quiet (E : Env V) : Env V := { E with fx := hush E.fx }

/-- The called handler stops propagation (event.delegate.stop). -/
def Stops (fx : V → Eff) (c : Call V) : Prop := (fx c.h).stop = true ∨ (fx c.h).imm = true

/-- Two logs that agree up to and including the first call that stops propagation. -/
def Cut (fx : V → Eff) (a b : List (Call V)) : Prop := ∃ p c q q', a = p ++ c :: q ∧ b = p ++ c :: q' ∧
  Stops fx c ∧ ∀ x ∈ p, ¬ Stops fx x

/-- The states of a dispatch and of its quiet version: equal, and nothing stopped, or cut. -/
def Sim (E : Env V) (a b : St V) : Prop :=
  (b = a ∧ NS a ∧ ∀ x ∈ a.log, ¬ Stops E.fx x) ∨ Cut E.fx a.log b.log

theorem Cut.grow {fx : V → Eff} {a b a' b' : List (Call V)} (h : Cut fx a b)
    (ha : ∃ cs, a' = a ++ cs) (hb : ∃ cs, b' = b ++ cs) : Cut fx a' b' := by
  obtain ⟨p, c, q, q', rfl, rfl, h1, h2⟩ := h
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨p, c, q ++ x, q' ++ y, by simp, by simp, h1, h2⟩

theorem call_sim (E : Env V) {st : St V} (hn : NS st) (hl : ∀ x ∈ st.log, ¬ Stops E.fx x) (c : Call V) :
    Sim E (call E st c) (call E.quiet st c) := by
  by_cases hc : Stops E.fx c
  · exact .inr ⟨st.log, c, [], [], rfl, rfl, hc, hl⟩
  · simp only [Stops, not_or, Bool.not_eq_true] at hc
    refine .inl ⟨?_, call_ns hn hc, fun x hx => ?_⟩
    · simp [call, Env.quiet, hush, hc.1, hc.2]
    · rcases List.mem_append.mp hx with hx | hx
      · exact hl x hx
      · simp only [List.mem_singleton] at hx; subst hx
        simp [Stops, hc.1, hc.2]

theorem dstep_grow (E : Env V) (tgt : Option Nat) (b x : Nat) (st : St V) :
    ∃ cs, (dstep E tgt b x st).log = st.log ++ cs := by
  rcases dstep_spec E tgt b x st with ⟨e, _⟩ | ⟨h, _, e⟩
  · exact ⟨[], by simp [e]⟩
  · exact ⟨[_], by rw [e]; rfl⟩

theorem walk_grow (E : Env V) (tgt : Option Nat) (b : Nat) : ∀ (l : List Nat) (st : St V),
    ∃ cs, (walk E tgt b l st).log = st.log ++ cs
  | [], st => ⟨[], by simp [walk]⟩
  | x :: xs, st => by
    obtain ⟨c1, e1⟩ := dstep_grow E tgt b x st
    simp only [walk]
    split
    · exact ⟨[], by simp⟩
    · split
      · exact ⟨c1, e1⟩
      · obtain ⟨c2, e2⟩ := walk_grow E tgt b xs (dstep E tgt b x st)
        exact ⟨c1 ++ c2, by rw [e2, e1, List.append_assoc]⟩

theorem dstep_sim (E : Env V) (tgt : Option Nat) (b x : Nat) {st : St V} (hn : NS st)
    (hl : ∀ x ∈ st.log, ¬ Stops E.fx x) : Sim E (dstep E tgt b x st) (dstep E.quiet tgt b x st) := by
  unfold dstep
  have hd : E.quiet.deleg x = E.deleg x := rfl
  rw [hd]
  cases E.deleg x with
  | none => exact .inl ⟨rfl, hn, hl⟩
  | some h =>
    simp only [show E.quiet.nd = E.nd from rfl]
    split
    · exact call_sim E hn hl _
    · exact .inl ⟨rfl, hn, hl⟩

theorem walk_sim (E : Env V) (tgt : Option Nat) (b : Nat) : ∀ (l : List Nat) {st : St V}, NS st →
    (∀ x ∈ st.log, ¬ Stops E.fx x) → Sim E (walk E tgt b l st) (walk E.quiet tgt b l st)
  | [], _, hn, hl => .inl ⟨rfl, hn, hl⟩
  | x :: xs, st, hn, hl => by
    simp only [walk]
    split
    · exact .inl ⟨rfl, hn, hl⟩
    · rcases dstep_sim E tgt b x hn hl with ⟨e, h1, h2⟩ | hc
      · rw [e, h1.1]
        simp only [Bool.false_eq_true, ite_false]
        exact walk_sim E tgt b xs h1 h2
      · refine .inr (hc.grow ?_ ?_)
        · split
          · exact ⟨[], by simp⟩
          · exact walk_grow ..
        · split
          · exact ⟨[], by simp⟩
          · exact walk_grow ..

theorem dgo_sim (E : Env V) (tgt : Option Nat) (cp : List Nat) (b s : Nat) {st : St V} (hn : NS st)
    (hl : ∀ x ∈ st.log, ¬ Stops E.fx x) :
    Sim E (dgo E tgt cp b false st s) (dgo E.quiet tgt cp b false st s) := by
  unfold dgo
  split
  · exact .inl ⟨rfl, hn, hl⟩
  · rcases walk_sim E tgt b (cp.drop s) hn hl with ⟨e, h1, h2⟩ | hc
    · rw [e]; exact .inl ⟨rfl, h1, h2⟩
    · exact .inr hc

theorem ddel_sim (E : Env V) (j b : Nat) {st : St V} (hn : NS st)
    (hl : ∀ x ∈ st.log, ¬ Stops E.fx x) : Sim E (ddel E j b st) (ddel E.quiet j b st) := by
  obtain ⟨log, stop, imm, threw, ha, sa⟩ := st
  obtain ⟨h1, h2⟩ := hn
  simp only at h1 h2 hl
  subst h1; subst h2
  unfold ddel
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, show E.quiet.path = E.path from rfl]
  cases ha with
  | none => exact dgo_sim E _ _ b 0 ⟨rfl, rfl⟩ hl
  | some a =>
    simp only
    split
    · exact .inl ⟨rfl, ⟨rfl, rfl⟩, hl⟩
    · split
      · exact .inl ⟨rfl, ⟨rfl, rfl⟩, hl⟩
      · exact dgo_sim E _ _ b _ ⟨rfl, rfl⟩ hl

theorem invokeI_sim (E : Env V) (j b : Nat) (cap : Bool) {st : St V} (hn : NS st) (hl : ∀ x ∈ st.log, ¬ Stops E.fx x) (l : Lis V) :
    Sim E (invokeI E j b cap st l) (invokeI E.quiet j b cap st l) := by
  have hsame : Sim E st st := .inl ⟨rfl, hn, hl⟩
  unfold invokeI
  rw [hn.2]
  simp only [Bool.false_eq_true, ite_false]
  cases l with
  | native t c h' =>
    simp only [invoke, show E.quiet.type = E.type from rfl]
    split
    · exact call_sim E hn hl _
    · exact hsame
  | root t =>
    simp only [invoke, show E.quiet.type = E.type from rfl]
    split
    · exact ddel_sim E j b hn hl
    · exact hsame
  | managed t c h' =>
    simp only [invoke, show E.quiet.type = E.type from rfl]
    split
    · split
      · exact call_sim E hn hl _
      · have hn' : NS ({ st with threw := false } : St V) := hn
        rcases ddel_sim E j b hn' hl with ⟨e, h1, h2⟩ | hc
        · rw [e]
          split
          · exact .inl ⟨rfl, h1, h2⟩
          · exact call_sim E h1 h2 _
        · refine .inr (hc.grow ?_ ?_)
          · split
            · exact ⟨[], by simp⟩
            · exact ⟨[_], rfl⟩
          · split
            · exact ⟨[], by simp⟩
            · exact ⟨[_], rfl⟩
    · exact hsame

/-- A fold of steps that keep `Sim` and only add calls. -/
theorem fold_sim (E : Env V) {α : Type} (f g : St V → α → St V)
    (hf : ∀ st a, ∃ cs, (f st a).log = st.log ++ cs) (hg : ∀ st a, ∃ cs, (g st a).log = st.log ++ cs)
    (hs : ∀ st a, NS st → (∀ x ∈ st.log, ¬ Stops E.fx x) → Sim E (f st a) (g st a)) :
    ∀ (l : List α) (a b : St V), Sim E a b → Sim E (l.foldl f a) (l.foldl g b)
  | [], _, _, h => h
  | x :: xs, a, b, h => by
    refine fold_sim E f g hf hg hs xs _ _ ?_
    rcases h with ⟨rfl, h1, h2⟩ | hc
    · exact hs _ x h1 h2
    · exact .inr (hc.grow (hf a x) (hg b x))

theorem invokeNode_sim (E : Env V) (h : PathOK E.path) (cap : Bool) {st : St V} (j : Nat) (hn : NS st)
    (hl : ∀ x ∈ st.log, ¬ Stops E.fx x) :
    Sim E (invokeNode E cap st j) (invokeNode E.quiet cap st j) := by
  unfold invokeNode
  rw [hn.1]
  simp only [Bool.false_eq_true, ite_false, show E.quiet.path = E.path from rfl]
  cases he : E.path[j]? with
  | none => exact .inl ⟨rfl, hn, hl⟩
  | some e =>
    refine fold_sim E _ _ (fun st l => ?_) (fun st l => ?_) (fun st l h1 h2 => ?_) _ _ _
      (.inl ⟨rfl, hn, hl⟩)
    · obtain ⟨cs, e, _⟩ := invokeI_log E h (node_at he) cap st l; exact ⟨cs, e⟩
    · obtain ⟨cs, e, _⟩ := invokeI_log E.quiet h (node_at he) cap st l; exact ⟨cs, e⟩
    · exact invokeI_sim E j _ cap h1 h2 l

/-- **A dispatch runs the calls of the dispatch without stops up to and including the first handler that
    stops propagation** (event.delegate.stop, sec-dispatchdelegated): the two logs are equal and nothing
    stops, or they agree up to that call. -/
theorem dispatch_cut (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) :
    ((dispatch E.quiet bubbles s).log = (dispatch E bubbles s).log ∧
      ∀ x ∈ (dispatch E bubbles s).log, ¬ Stops E.fx x) ∨
    Cut E.fx (dispatch E bubbles s).log (dispatch E.quiet bubbles s).log := by
  have hf : ∀ (E' : Env V), PathOK E'.path → ∀ (cap : Bool) (st : St V) (j : Nat),
      ∃ cs, (invokeNode E' cap st j).log = st.log ++ cs := fun E' h' cap st j => by
    obtain ⟨cs, e, _⟩ := invokeNode_log E' h' cap st j; exact ⟨cs, e⟩
  have key : Sim E (dispatch E bubbles s) (dispatch E.quiet bubbles s) := by
    unfold dispatch
    refine fold_sim E _ _ (hf E h false) (hf E.quiet h false) (fun st j => invokeNode_sim E h false j) _ _ _ ?_
    exact fold_sim E _ _ (hf E h true) (hf E.quiet h true) (fun st j => invokeNode_sim E h true j) _ _ _
      (.inl ⟨rfl, ⟨rfl, rfl⟩, fun _ hx => by cases hx⟩)
  rcases key with ⟨e, _, h2⟩ | hc
  · exact .inl ⟨by rw [e], h2⟩
  · exact .inr hc

theorem noStop_hush (d : Doc V) (fx : V → Eff) (ty : String) (c : Bool) (t : Nat) :
    NoStop (d.env (hush fx) ty c t) := fun _ _ => ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The delegated handler of `x` was not called, and a handler that was called stopped propagation: a
    native or managed listener, or the delegated handler of a node nearer to the target than `x`
    (event.delegate.stop, event.delegate.native-stop). -/
def StoppedBefore (fx : V → Eff) (path : List PEntry) (log : List (Call V)) (x : Nat) : Prop :=
  ¬ Called log x ∧ ∃ c ∈ log, Stops fx c ∧ (c.kind = .delegated →
    ∃ i k : Nat, i < k ∧ (nodesOf path)[i]? = some c.node ∧ (nodesOf path)[k]? = some x)

/-- A handler that runs when nothing stops propagation runs exactly once, or it was stopped before. -/
theorem of_quiet (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) {x : Nat} {g : V}
    (hd : E.deleg x = some g) (hq : ran (dispatch E.quiet bubbles s).log x = [g]) :
    ran (dispatch E bubbles s).log x = [g] ∨ StoppedBefore E.fx E.path (dispatch E bubbles s).log x := by
  by_cases hc : Called (dispatch E bubbles s).log x
  · exact .inl (ran_eq E h bubbles s hd hc)
  refine .inr ⟨hc, ?_⟩
  have hqc : Called (dispatch E.quiet bubbles s).log x := by
    cases hf : (dcalls (dispatch E.quiet bubbles s).log).filter (fun c => c.node == x) with
    | nil => unfold ran at hq; rw [hf] at hq; cases hq
    | cons c cs =>
      have hm : c ∈ (dcalls (dispatch E.quiet bubbles s).log).filter (fun c => c.node == x) := by
        rw [hf]; simp
      obtain ⟨m1, m2⟩ := List.mem_filter.mp hm
      exact List.mem_map.mpr ⟨c, m1, by simpa using m2⟩
  rcases dispatch_cut E h bubbles s with ⟨e, _⟩ | ⟨p, c, q, q', e1, e2, h1, _⟩
  · rw [e] at hqc; exact absurd hqc hc
  refine ⟨c, by rw [e1]; simp, h1, fun hk => ?_⟩
  -- in the quiet dispatch `c` precedes the handler of `x`, and both are in the order of the path
  have hsub := path_order E.quiet h bubbles s
  have hdc : dn (p ++ c :: q') = dn p ++ c.node :: dn q' := by simp [dn, dcalls, hk]
  have hxq : x ∈ dn q' := by
    unfold Called at hqc hc
    rw [e2, hdc] at hqc
    have hdc' : dn (p ++ c :: q) = dn p ++ c.node :: dn q := by simp [dn, dcalls, hk]
    rw [e1, hdc'] at hc
    simp only [List.mem_append, List.mem_cons, not_or] at hqc hc
    rcases hqc with h' | h' | h'
    · exact absurd h' hc.1
    · exact absurd h' hc.2.1
    · exact h'
  rw [e2, hdc] at hsub
  have hs2 : [c.node, x].Sublist (nodesOf E.path) :=
    ((List.singleton_sublist.mpr hxq).cons_cons c.node |>.trans (List.sublist_append_right _ _)).trans hsub
  -- indices of a sublist of two elements
  have key : ∀ (N : List Nat) (a b : Nat), [a, b].Sublist N → ∃ i k : Nat, i < k ∧ N[i]? = some a ∧ N[k]? = some b := by
    intro N a b hs
    induction N with
    | nil => cases hs
    | cons y N ih =>
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, hs⟩
      · obtain ⟨i, k, h1, h2, h3⟩ := ih hs
        exact ⟨i + 1, k + 1, by omega, by simpa using h2, by simpa using h3⟩
      · cases hr
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (List.singleton_sublist.mp hs)
        exact ⟨0, k + 1, by omega, by simp, by simpa using hk⟩
  exact key _ _ _ hs2

/-! ## The requirements about running once -/

/-- **`once_below_root` for handlers that may stop propagation** (event.delegate.nested-roots,
    event.delegate.late-registration): the delegated handler of an element that lies in the mount target
    of a mounted component runs exactly once, unless a listener, or the delegated handler of an element
    nearer to the target, that ran stopped propagation. In particular, the handler itself and those of
    the elements further out may stop it. -/
theorem once_or_stopped {d : Doc V} (h : Reach d) (fx : V → Eff) (ty : String) (composed : Bool)
    {t x r : Nat} (ht : t < d.size) (s : Slots) (hs : Clean s.handledAt) {g : V}
    (hdel : (d.nd x).dels.lookup ty = some g) (hr : Runs (d.env fx ty composed t) x)
    (hin : InTarget d x r) (hr0 : r ≠ 0) (hx : x ∈ nodesOf (eventPath d composed t)) :
    ran (d.log fx ty composed true t s) x = [g] ∨
      StoppedBefore fx (eventPath d composed t) (d.log fx ty composed true t s) x :=
  of_quiet (d.env fx ty composed t) (eventPath_ok h.inv composed t) true s hdel
    (once_below_root h (hush fx) ty composed ht s hs hdel hr hin hr0 hx (noStop_hush _ _ _ _ _))

/-- **`outside_root` for handlers that may stop propagation** (event.delegate.outside-root): the
    delegated handler of an element anywhere in the tree of the global document runs exactly once for a
    new bubbling event dispatched on it, as long as a component is mounted, unless a native or managed
    listener that ran stopped propagation (event.delegate.native-stop). No delegated handler prevents it. -/
theorem outside_root_any {d : Doc V} (h : Reach d) (fx : V → Eff) (ty : String) (composed : Bool)
    (hroots : d.roots ≠ []) {x : Nat} {l : List Nat} (hb : Below d x l 0) (hx0 : x ≠ 0) {g : V}
    (hdel : (d.nd x).dels.lookup ty = some g) :
    ran (d.log fx ty composed true x {}) x = [g] ∨
      ∃ c ∈ d.log fx ty composed true x {}, c.kind ≠ .delegated ∧ Stops fx c := by
  have hp := eventPath_ok h.inv composed x
  rcases of_quiet (d.env fx ty composed x) hp true {} hdel
    (outside_root h (hush fx) ty composed hroots hb hx0 hdel (noStop_hush _ _ _ _ _)) with h1 | ⟨_, c, hc, h2, h3⟩
  · exact .inl h1
  · refine .inr ⟨c, hc, fun hk => ?_, h2⟩
    obtain ⟨i, k, hik, _, hkx⟩ := h3 hk
    have := inj_of hp.nodup hkx (path_target d h.inv composed x)
    omega

/-- **`shadow_root` for handlers that may stop propagation** (event.delegate.shadow-root). -/
theorem shadow_root_any {d : Doc V} (h : Reach d) (fx : V → Eff) (ty : String) (composed : Bool)
    {t r : Nat} {l : List Nat} (hroot : r ∈ d.roots) (hsr : (d.nd r).host.isSome = true)
    (ht : Below d t l r) {x : Nat} (hx : x ∈ l) {hd : V} (hdel : (d.nd x).dels.lookup ty = some hd)
    (hr : Runs (d.env fx ty composed t) x) :
    ran (d.log fx ty composed true t {}) x = [hd] ∨
      StoppedBefore fx (eventPath d composed t) (d.log fx ty composed true t {}) x :=
  of_quiet (d.env fx ty composed t) (eventPath_ok h.inv composed t) true {} hdel
    (shadow_root h (hush fx) ty composed hroot hsr ht hx hdel hr (noStop_hush _ _ _ _ _))

/-- **`late_registration` for handlers that may stop propagation** (event.delegate.late-registration). -/
theorem late_registration_any {d : Doc V} (h : Reach d) (fx : V → Eff) (ty : String) (composed : Bool)
    {r x t : Nat} {l : List Nat} (hroot : r ∈ d.roots) (hr0 : r ≠ 0) (hb : Below d t l r) (hx : x ∈ l)
    (hdis : (d.nd x).disabled = false) (g : V) :
    ran ((step d (.delegate x ty (some g))).log fx ty composed true t {}) x = [g] ∨
      StoppedBefore fx (eventPath (step d (.delegate x ty (some g))) composed t)
        ((step d (.delegate x ty (some g))).log fx ty composed true t {}) x := by
  have hq := late_registration h (hush fx) ty composed hroot hr0 hb hx hdis g (noStop_hush _ _ _ _ _)
  have hp := eventPath_ok (h.step (.delegate x ty (some g))).inv composed t
  refine of_quiet ((step d (.delegate x ty (some g))).env fx ty composed t) hp true {} ?_ hq
  obtain ⟨l', hl', hb'⟩ := below_mem hb x hx
  obtain ⟨hx2, hxl, hxh⟩ : 2 ≤ x ∧ x < d.size ∧ (d.nd x).host = none := by
    cases hb' with
    | here => exact absurd rfl hl'
    | up a b _ => exact ⟨(h.inv.parent b).1, (h.inv.parent b).2.1, a⟩
  have hst : step d (.delegate x ty (some g)) =
      (d.upd x fun n => { n with dels := setDel n.dels ty (some g) }).register ty := by
    unfold step; rw [ite_eq_left (by simp [Op.ok, hx2, hxl, hxh])]; rfl
  show ((step d (.delegate x ty (some g))).nd x).dels.lookup ty = some g
  rw [hst, (register_nd (d.upd x fun n => { n with dels := setDel n.dels ty (some g) }) ty x).2.2.1, upd_self]
  exact lookup_setDel_self _ ty g

/-! ## The global document as the mount target -/

/-- A listener that does not perform DispatchDelegated leaves [[DelegationHandledAt]]. -/
theorem invokeI_slot (E : Env V) (j b : Nat) (st : St V) {l : Lis V} (hl : ¬ isBoundary E.type l) :
    (invokeI E j b false st l).handledAt = st.handledAt := by
  unfold invokeI; split
  · rfl
  cases l with
  | native t c h => simp only [invoke]; split <;> rfl
  | root t => simp only [invoke]; rw [ite_eq_right (fun e => hl e.1)]
  | managed t c h => simp only [invoke]; rw [ite_eq_right (fun e => hl ⟨e.1, e.2⟩)]

theorem foldN_slot (E : Env V) : ∀ (js : List Nat) (st : St V),
    (∀ j ∈ js, ∀ y, (nodesOf E.path)[j]? = some y → ∀ l ∈ (E.nd y).listeners, ¬ isBoundary E.type l) →
    (js.foldl (invokeNode E false) st).handledAt = st.handledAt
  | [], _, _ => rfl
  | j :: js, st, h => by
    rw [List.foldl_cons, foldN_slot E js _ (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    unfold invokeNode; split
    · rfl
    · rename_i hstop
      clear hstop
      split
      · rename_i e he
        have hb := h j (by simp) _ (node_at he)
        generalize (E.nd e.node).listeners = ls at hb
        induction ls generalizing st with
        | nil => rfl
        | cons l ls ih =>
          rw [List.foldl_cons, ih _ (fun x hx => hb x (List.mem_cons_of_mem _ hx)),
            invokeI_slot E j _ st (hb l (by simp))]
      · rfl

/-- The document runs the handlers of all the nodes that it sees when no node before it has a listener
    that performs DispatchDelegated. -/
theorem doc_called (E : Env V) (h : PathOK E.path) (hs : NoStop E) {i j x : Nat}
    (hj : (nodesOf E.path)[j]? = some 0) (hl : ∃ l ∈ (E.nd 0).listeners, isBoundary E.type l)
    (hnb : ∀ k < j, ∀ y, (nodesOf E.path)[k]? = some y → ∀ l ∈ (E.nd y).listeners, ¬ isBoundary E.type l)
    (hij : i < j) (hv : cstart E.path j ≤ i) (hx : (nodesOf E.path)[i]? = some x) (hr : Runs E x) :
    Called (dispatch E true {}).log x := by
  have hjl : j < E.path.length := by simpa [nodesOf] using lt_of_get hj
  have hslot : (beforeNode E {} j).handledAt = none := by
    unfold beforeNode
    rw [foldN_slot E _ _ (fun k hk => hnb k (List.mem_range.mp hk)), afterCapture_slot]
  have hn : NS (beforeNode E {} j) := foldN_ns E h hs false _ _ (afterCapture_ns E h hs {})
  rw [dispatch_split E {} hjl]
  obtain ⟨cs, e, _⟩ := foldN_log E h false (List.range' (j + 1) (E.path.length - (j + 1)))
    (invokeNode E false (beforeNode E {} j) j)
  rw [e, invokeNode_eq E false hn hj]
  refine Called.append ?_ cs
  generalize beforeNode E {} j = st at hslot hn
  have key : ∀ (ls : List (Lis V)) (st : St V), (∀ l ∈ ls, l ∈ (E.nd 0).listeners) → NS st →
      st.handledAt = none → (∃ l ∈ ls, isBoundary E.type l) →
      Called (ls.foldl (invokeI E j 0 false) st).log x := by
    intro ls
    induction ls with
    | nil => intro _ _ _ _ ⟨_, hx, _⟩; cases hx
    | cons l ls ih =>
      intro st hl' hn hslot hex
      obtain ⟨hns, hc⟩ := invokeI_cases E h hs hj false (hl' l (by simp)) st hn
      rcases hc with ⟨a1, a2⟩ | ⟨_, _, st0, cs, a1, a2, _, a4⟩
      · refine ih _ (fun x hx => hl' x (List.mem_cons_of_mem _ hx)) hns (a1.trans hslot) ?_
        obtain ⟨y, hy, hby⟩ := hex
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd ⟨rfl, hby⟩ a2
        · exact ⟨y, hy, hby⟩
      · obtain ⟨cs', e, _⟩ := foldL_log E h hj false ls (invokeI E j 0 false st l)
        rw [List.foldl_cons, e, a4]
        refine Called.append (Called.append ?_ cs) cs'
        have h0 : st0.handledAt = none := a2.trans hslot
        have hs0 : st0.stop = false := a1.stop.trans hn.1
        rcases ddel_cases E h hj st0 with ⟨_, _, hor⟩ | ⟨_, _, _, a, r, e1, _⟩ | ⟨st1, a, hlt, c, _, _⟩
        · exfalso
          rcases hor with h' | h'
          · rw [hs0] at h'; cases h'.1
          · rw [h0] at h'; simp only [absStart] at h'; omega
        · rw [h0] at e1; cases e1
        · rw [h0] at c
          exact ddel_walk_done E hs hjl ⟨a.stop.trans hs0, a.imm.trans (a1.imm.trans hn.2)⟩ c i x hv hij hx hr
  exact key _ st (fun _ x => x) hn hslot hl

/-- **A component whose mount target is the global document** (event.delegate.late-registration,
    sec-createdelegationroot): the delegated handler of an element `x` of the tree of the document runs
    exactly once for a new bubbling event dispatched on `x` or below it, when no node inside the document
    up to it listens for delegated events or has a managed listener for the type (then step 7.b of
    sec-dispatchdelegated applies, `Examples.document_target`), unless it was stopped before. The type may
    be registered at any time: `h` admits any order of operations. -/
theorem once_in_document {d : Doc V} (h : Reach d) (fx : V → Eff) (ty : String) (composed : Bool)
    (hroots : d.roots ≠ []) {t x : Nat} {l : List Nat} (hb : Below d t l 0) (hx : x ∈ l) {g : V}
    (hdel : (d.nd x).dels.lookup ty = some g) (hr : Runs (d.env fx ty composed t) x)
    (hnb : ∀ y ∈ l, ∀ a ∈ (d.nd y).listeners, ¬ isBoundary ty a) :
    ran (d.log fx ty composed true t {}) x = [g] ∨
      StoppedBefore fx (eventPath d composed t) (d.log fx ty composed true t {}) x := by
  have hi := h.inv
  have hl : l ≠ [] := fun e => by rw [e] at hx; cases hx
  have htl := below_lt hi hb hl
  have hlen : l.length < d.size := by
    have := chain_length hi htl (l.length + 1)
    rw [below_chain hb] at this; simp at this; omega
  obtain ⟨p1, p2⟩ := below_path hb composed d.size true hlen
  obtain ⟨i, hxi⟩ := List.mem_iff_getElem?.mp hx
  have hil := (List.getElem?_eq_some_iff.mp hxi).1
  obtain ⟨r, rs, hrs⟩ : ∃ r rs, d.roots = r :: rs := by
    cases hc : d.roots with
    | nil => exact absurd hc hroots
    | cons r rs => exact ⟨r, rs, rfl⟩
  have hp := eventPath_ok hi composed t
  refine of_quiet (d.env fx ty composed t) hp true {} hdel (ran_eq _ hp true {} hdel ?_)
  exact doc_called (d.env (hush fx) ty composed t) hp (noStop_hush _ _ _ _ _) p2
    ⟨_, (late_listens h (r := r) (by rw [hrs]; simp) (hi.dels hdel)).2, rfl⟩
    (fun k hk y hy a ha => hnb y (List.mem_of_getElem? ((p1 k hk).1.symm.trans hy)) a ha) hil
    (cstart_le_of _ (by omega) (fun k e _ h2 h3 => (p1 k h2).2 e h3)) ((p1 i hil).1.trans hxi) hr

/-! ## The order at the mount target -/

/-- A call of a native listener comes from a listener of the node with that handler. -/
theorem foldL_native (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (cap : Bool) : ∀ (ls : List (Lis V)) (st : St V),
    ∃ cs, (ls.foldl (invokeI E j b cap) st).log = st.log ++ cs ∧
      ∀ c ∈ cs, c.kind = .native → c.capture = cap ∧ .native E.type cap c.h ∈ ls
  | [], st => ⟨[], by simp, by simp⟩
  | l :: ls, st => by
    have h1 : ∃ cs, (invokeI E j b cap st l).log = st.log ++ cs ∧
        ∀ c ∈ cs, c.kind = .native → c.capture = cap ∧ .native E.type cap c.h = l := by
      unfold invokeI; split
      · exact ⟨[], by simp, by simp⟩
      cases l with
      | native t c h' =>
        simp only [invoke]; split
        · rename_i hc; obtain ⟨rfl, rfl⟩ := hc; exact ⟨[_], rfl, by simp⟩
        · exact ⟨[], by simp, by simp⟩
      | root t =>
        simp only [invoke]; split
        · obtain ⟨cs, e, p⟩ := ddel_log E h hj st
          exact ⟨cs, e, fun c hc k => by rw [(p c hc).1] at k; cases k⟩
        · exact ⟨[], by simp, by simp⟩
      | managed t c h' =>
        simp only [invoke]; split
        · split
          · exact ⟨[_], rfl, by simp⟩
          · obtain ⟨cs, e, p⟩ := ddel_log E h hj { st with threw := false }
            split
            · exact ⟨cs, e, fun c hc k => by rw [(p c hc).1] at k; cases k⟩
            · refine ⟨cs ++ [_], by rw [call, e, List.append_assoc], fun c hc k => ?_⟩
              rcases List.mem_append.mp hc with hc | hc
              · rw [(p c hc).1] at k; cases k
              · simp only [List.mem_singleton] at hc; subst hc; cases k
        · exact ⟨[], by simp, by simp⟩
    obtain ⟨c1, e1, p1⟩ := h1
    obtain ⟨c2, e2, p2⟩ := foldL_native E h hj cap ls (invokeI E j b cap st l)
    refine ⟨c1 ++ c2, by rw [List.foldl_cons, e2, e1, List.append_assoc], fun c hc k => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨a, b⟩ := p1 c hc k; exact ⟨a, by rw [b]; simp⟩
    · obtain ⟨a, b⟩ := p2 c hc k; exact ⟨a, List.mem_cons_of_mem _ b⟩

/-- No listener runs once propagation was stopped before the node. -/
theorem foldN_stopped (E : Env V) (cap : Bool) : ∀ (js : List Nat) (st : St V), st.stop = true →
    js.foldl (invokeNode E cap) st = st
  | [], _, _ => rfl
  | j :: js, st, h => by
    have : invokeNode E cap st j = st := by unfold invokeNode; rw [h]; rfl
    rw [List.foldl_cons, this]; exact foldN_stopped E cap js st h

theorem foldL_imm (E : Env V) (j b : Nat) (cap : Bool) : ∀ (ls : List (Lis V)) (st : St V),
    st.imm = true → ls.foldl (invokeI E j b cap) st = st
  | [], _, _ => rfl
  | l :: ls, st, h => by
    have : invokeI E j b cap st l = st := by unfold invokeI; rw [h]; rfl
    rw [List.foldl_cons, this]; exact foldL_imm E j b cap ls st h

/-- The node `b` at the entry `j` runs no delegated handler of an entry before it any more: it has been a
    boundary (`Past`), or propagation was stopped by one of its delegated handlers or immediately. -/
def Over (E : Env V) (j b : Nat) (st : St V) : Prop :=
  Past E.path j j st ∨ (st.stop = true ∧ (st.imm = true ∨ st.stoppedAt = some b))

theorem ddel_stopped (E : Env V) (j b : Nat) {st : St V} (h1 : st.stop = true)
    (h2 : st.stoppedAt = some b) : ddel E j b st = st := by
  unfold ddel; rw [h1, h2]; simp

theorem invokeI_over (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (st : St V) (l : Lis V) (ho : Over E j b st) :
    Over E j b (invokeI E j b false st l) ∧
      ∃ cs, (invokeI E j b false st l).log = st.log ++ cs ∧ From E.path j cs := by
  rcases ho with hp | ⟨h1, h2⟩
  · obtain ⟨a, b⟩ := invokeI_past E h (Nat.le_refl _) hj st l hp
    exact ⟨.inl a, b⟩
  · have hsame : Over E j b st ∧ ∃ cs, st.log = st.log ++ cs ∧ From E.path j cs :=
      ⟨.inr ⟨h1, h2⟩, [], by simp, by simp [From]⟩
    unfold invokeI
    split
    · exact hsame
    rename_i hi
    have h3 : st.stoppedAt = some b := h2.resolve_left hi
    cases l with
    | native t c h' =>
      simp only [invoke]; split
      · exact ⟨.inr ⟨by simp [call, h1], .inr h3⟩, [_], rfl, by simp [From]⟩
      · exact hsame
    | root t =>
      simp only [invoke]; split
      · rw [ddel_stopped E j b h1 h3]; exact hsame
      · exact hsame
    | managed t c h' =>
      simp only [invoke]; split
      · rename_i hc
        simp only [hc.2, Bool.false_eq_true, ite_false]
        rw [ddel_stopped E j b (st := { st with threw := false }) h1 h3]
        simp only [h3, beq_self_eq_true, Bool.or_true, ite_true]
        exact ⟨.inr ⟨h1, .inr rfl⟩, [], by simp, by simp [From]⟩
      · exact hsame

theorem foldL_over (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b) :
    ∀ (ls : List (Lis V)) (st : St V), Over E j b st → Over E j b (ls.foldl (invokeI E j b false) st) ∧
      ∃ cs, (ls.foldl (invokeI E j b false) st).log = st.log ++ cs ∧ From E.path j cs
  | [], st, hp => ⟨hp, [], by simp, by simp [From]⟩
  | l :: ls, st, hp => by
    obtain ⟨a1, c1, e1, f1⟩ := invokeI_over E h hj st l hp
    obtain ⟨a2, c2, e2, f2⟩ := foldL_over E h hj ls _ a1
    exact ⟨a2, c1 ++ c2, by rw [List.foldl_cons, e2, e1, List.append_assoc], f1.append f2⟩

/-- A listener that performs DispatchDelegated ends the part of its node, whatever the handlers do. -/
theorem invokeI_becomes_over (E : Env V) (h : PathOK E.path) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) {l : Lis V} (hb : isBoundary E.type l) (st : St V)
    (hi : ImmStop st) : Over E j b (invokeI E j b false st l) := by
  -- DispatchDelegated from a state with the same slots
  have hd : ∀ st0 : St V, Over E j b (ddel E j b st0) := by
    intro st0
    by_cases hsb : st0.stop = true ∧ st0.stoppedAt = some b
    · rw [ddel_stopped E j b hsb.1 hsb.2]; exact .inr ⟨hsb.1, .inr hsb.2⟩
    · refine .inl ?_
      unfold Past
      rcases ddel_cases E h hj st0 with ⟨_, hh, hor⟩ | ⟨_, hh, _⟩ | ⟨_, _, _, _, hh, _⟩
      · rw [hh]
        have hab := hor.resolve_left hsb
        cases ha : st0.handledAt with
        | none => rw [ha] at hab; exact .inl hab
        | some a =>
          rw [ha] at hab
          simp only [absStart] at hab
          split at hab
          · refine .inr ⟨a, j, rfl, ?_, Nat.le_refl _, Nat.le_refl _⟩
            have hlt : (nodesOf E.path).idxOf a < (nodesOf E.path).length := by
              have := lt_of_get hj; omega
            have hga := List.getElem?_eq_some_iff.mpr ⟨hlt, List.getElem_idxOf hlt⟩
            rwa [hab] at hga
          · exact .inl hab
      · exact .inr ⟨b, j, hh, hj, Nat.le_refl _, Nat.le_refl _⟩
      · exact .inr ⟨b, j, hh, hj, Nat.le_refl _, Nat.le_refl _⟩
  unfold invokeI
  split
  · rename_i him; exact .inr ⟨hi him, .inl him⟩
  cases l with
  | native => exact hb.elim
  | root t => simp only [invoke]; rw [ite_eq_left ⟨hb, trivial⟩]; exact hd st
  | managed t c h' =>
    obtain ⟨rfl, rfl⟩ := hb
    simp only [invoke, true_and, ite_true, Bool.false_eq_true, ite_false]
    have := hd { st with threw := false }
    split
    · exact this
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
      rcases this with hp | ⟨h1, h2⟩
      · exact .inl hp
      · exact .inr ⟨by simp [call, h1], .inl (by simp [call, h2.resolve_right hc.2])⟩

/-- The calls before the listeners of the entry `j` in the bubble phase: no call of a bubble-phase native
    listener of its node, and delegated calls only for the entries before it. -/
theorem beforeNode_calls (E : Env V) (h : PathOK E.path) (s : Slots) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) : ∀ c ∈ (beforeNode E s j).log,
      (c.kind = .native → c.capture = false → c.at_ ≠ b) ∧
      (c.kind = .delegated → ∃ i < j, (nodesOf E.path)[i]? = some c.at_ ∧
        ∃ l ∈ (E.nd c.at_).listeners, isBoundary E.type l) := by
  -- a call of the capture phase is not a bubble-phase call
  have hcap : ∀ (js : List Nat) (st : St V), ∃ cs, (js.foldl (invokeNode E true) st).log = st.log ++ cs ∧
      ∀ c ∈ cs, c.kind = .native → c.capture = true := by
    intro js
    induction js with
    | nil => intro st; exact ⟨[], by simp, by simp⟩
    | cons k js ih =>
      intro st
      have h1 : ∃ cs, (invokeNode E true st k).log = st.log ++ cs ∧
          ∀ c ∈ cs, c.kind = .native → c.capture = true := by
        unfold invokeNode; split
        · exact ⟨[], by simp, by simp⟩
        · split
          · rename_i e he
            obtain ⟨cs, a, p⟩ := foldL_native E h (node_at he) true (E.nd e.node).listeners st
            exact ⟨cs, a, fun c hc k => (p c hc k).1⟩
          · exact ⟨[], by simp, by simp⟩
      obtain ⟨c1, e1, p1⟩ := h1
      obtain ⟨c2, e2, p2⟩ := ih (invokeNode E true st k)
      refine ⟨c1 ++ c2, by rw [List.foldl_cons, e2, e1, List.append_assoc], fun c hc => ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · exact p1 c hc
      · exact p2 c hc
  obtain ⟨c0, e0, p0⟩ := hcap (List.range E.path.length).reverse (St.start s)
  obtain ⟨c1, e1, p1⟩ := foldN_log E h false (List.range j) (afterCapture E s)
  have e0' : (afterCapture E s).log = c0 := by unfold afterCapture; rw [e0]; rfl
  have e1' : (beforeNode E s j).log = c0 ++ c1 := by rw [← e0']; exact e1
  intro c hc
  rw [e1'] at hc
  rcases List.mem_append.mp hc with hc | hc
  · refine ⟨fun k1 k2 => ?_, fun k => ?_⟩
    · rw [p0 c hc k1] at k2; cases k2
    · have : c ∈ dcalls (afterCapture E s).log := by
        simp only [dcalls, List.mem_filter, beq_iff_eq]; exact ⟨by rw [e0']; exact hc, k⟩
      have h0 := afterCapture_dn E h s
      unfold dn at h0
      rw [List.map_eq_nil_iff.mp h0] at this; cases this
  · obtain ⟨⟨i, hi, ha⟩, _, hg⟩ := p1 c hc
    refine ⟨fun _ _ e => ?_, fun k => ⟨i, List.mem_range.mp hi, ha, (hg k).2⟩⟩
    rw [e] at ha
    have := inj_of h.nodup ha hj
    have := List.mem_range.mp hi
    omega

/-- **After a native listener that follows a listener performing DispatchDelegated, no delegated handler
    of an entry before the node runs** (event.delegate.root-listener-order, first sentence), whatever the
    handlers do. The listener is identified by its handler, so no earlier native listener of the node may
    have the same one. -/
theorem after_root_any (E : Env V) (h : PathOK E.path) (s : Slots) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) {l1 l2 : List (Lis V)} {hu : V}
    (hls : (E.nd b).listeners = l1 ++ .native E.type false hu :: l2)
    (hr : ∃ l ∈ l1, isBoundary E.type l) (hfresh : .native E.type false hu ∉ l1)
    {pre post : List (Call V)} (hlog : (dispatch E true s).log = pre ++ ⟨hu, b, b, .native, false⟩ :: post) :
    From E.path j post := by
  have hjl : j < E.path.length := by simpa [nodesOf] using lt_of_get hj
  -- the log up to the listener, without its call, and the rest
  have key : ∃ P Q, (dispatch E true s).log = P ++ Q ∧
      (∀ c ∈ P, c ≠ (⟨hu, b, b, .native, false⟩ : Call V)) ∧ From E.path j Q := by
    have hbc := beforeNode_calls E h s hj
    have hib : ImmStop (beforeNode E s j) :=
      (foldN_stop E h false _ _).2 ((foldN_stop E h true _ _).2 (fun e => by cases e))
    rw [dispatch_split E s hjl]
    cases hst : (beforeNode E s j).stop with
    | true =>
      have : invokeNode E false (beforeNode E s j) j = beforeNode E s j := by
        unfold invokeNode; rw [hst]; rfl
      rw [this, foldN_stopped E false _ _ hst]
      exact ⟨_, [], (List.append_nil _).symm, fun c hc e => by subst e; exact (hbc _ hc).1 rfl rfl rfl,
        by simp [From]⟩
    | false =>
      have hnb : NS (beforeNode E s j) := ⟨hst, by
        cases he : (beforeNode E s j).imm with
        | false => rfl
        | true => rw [hib he] at hst; cases hst⟩
      rw [invokeNode_eq E false hnb hj, hls, List.foldl_append]
      obtain ⟨c1, e1, p1⟩ := foldL_native E h hj false l1 (beforeNode E s j)
      have ho : Over E j b (l1.foldl (invokeI E j b false) (beforeNode E s j)) := by
        obtain ⟨l, hl, hbl⟩ := hr
        obtain ⟨m1, m2, rfl⟩ := List.append_of_mem hl
        rw [List.foldl_append, List.foldl_cons]
        exact (foldL_over E h hj m2 _ (invokeI_becomes_over E h hj hbl _
          ((foldL_stop E h hj false m1 _).2 hib))).1
      have him := (foldL_stop E h hj false l1 _).2 hib
      obtain ⟨o2, c2, e2, f2⟩ := foldL_over E h hj (.native E.type false hu :: l2) _ ho
      have hrest : ∃ c3, ((List.range' (j + 1) (E.path.length - (j + 1))).foldl (invokeNode E false)
          ((Lis.native E.type false hu :: l2).foldl (invokeI E j b false)
            (l1.foldl (invokeI E j b false) (beforeNode E s j)))).log =
          ((Lis.native E.type false hu :: l2).foldl (invokeI E j b false)
            (l1.foldl (invokeI E j b false) (beforeNode E s j))).log ++ c3 ∧ From E.path j c3 := by
        rcases o2 with hp | ⟨h1, _⟩
        · exact foldN_past E h _ j _ (Nat.le_refl _) hp
        · rw [foldN_stopped E false _ _ h1]; exact ⟨[], by simp, by simp [From]⟩
      obtain ⟨c3, e3, f3⟩ := hrest
      refine ⟨(l1.foldl (invokeI E j b false) (beforeNode E s j)).log, c2 ++ c3, ?_, ?_, f2.append f3⟩
      · rw [e3, e2, List.append_assoc]
      · intro c hc e
        rw [e1] at hc
        rcases List.mem_append.mp hc with hc | hc
        · subst e; exact (hbc _ hc).1 rfl rfl rfl
        · subst e; exact hfresh (p1 _ hc rfl).2
  obtain ⟨P, Q, e, hP, hQ⟩ := key
  rw [e] at hlog
  rcases List.append_eq_append_iff.mp hlog with ⟨a, _, h2⟩ | ⟨a, h1, h2⟩
  · intro c hc; exact hQ c (by rw [h2]; simp [hc])
  · cases a with
    | nil => intro c hc; exact hQ c (by rw [show Q = ⟨hu, b, b, .native, false⟩ :: post from by simpa using h2.symm]; simp [hc])
    | cons y a =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact absurd h2.1.symm (hP y (by rw [h1]; simp))

/-- **Before a native listener that no listener performing DispatchDelegated precedes on its node, only
    nodes further in have run delegated handlers** (event.delegate.root-listener-order, second sentence),
    whatever the handlers do. `pre` ends at the first call of the handler. -/
theorem before_root_any (E : Env V) (h : PathOK E.path) (s : Slots) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) {l1 l2 : List (Lis V)} {hu : V}
    (hls : (E.nd b).listeners = l1 ++ .native E.type false hu :: l2)
    (hr : ∀ l ∈ l1, ¬ isBoundary E.type l) {pre post : List (Call V)}
    (hlog : (dispatch E true s).log = pre ++ ⟨hu, b, b, .native, false⟩ :: post)
    (hfirst : (⟨hu, b, b, .native, false⟩ : Call V) ∉ pre) :
    ∀ c ∈ pre, c.kind = .delegated → ∃ i < j, (nodesOf E.path)[i]? = some c.at_ ∧
      ∃ l ∈ (E.nd c.at_).listeners, isBoundary E.type l := by
  have hjl : j < E.path.length := by simpa [nodesOf] using lt_of_get hj
  have hbc := beforeNode_calls E h s hj
  have hib : ImmStop (beforeNode E s j) :=
    (foldN_stop E h false _ _).2 ((foldN_stop E h true _ _).2 (fun e => by cases e))
  have key : ∃ P Q, (dispatch E true s).log = P ++ Q ∧
      (Q = [] ∨ ∃ Q', Q = (⟨hu, b, b, .native, false⟩ : Call V) :: Q') ∧
      ∀ c ∈ P, c.kind = .delegated → ∃ i < j, (nodesOf E.path)[i]? = some c.at_ ∧
        ∃ l ∈ (E.nd c.at_).listeners, isBoundary E.type l := by
    rw [dispatch_split E s hjl]
    cases hst : (beforeNode E s j).stop with
    | true =>
      have : invokeNode E false (beforeNode E s j) j = beforeNode E s j := by
        unfold invokeNode; rw [hst]; rfl
      rw [this, foldN_stopped E false _ _ hst]
      exact ⟨_, [], (List.append_nil _).symm, .inl rfl, fun c hc => (hbc c hc).2⟩
    | false =>
      have hnb : NS (beforeNode E s j) := ⟨hst, by
        cases he : (beforeNode E s j).imm with
        | false => rfl
        | true => rw [hib he] at hst; cases hst⟩
      rw [invokeNode_eq E false hnb hj, hls, List.foldl_append]
      obtain ⟨c1, e1, p1⟩ := foldL_log E h hj false l1 (beforeNode E s j)
      have him := (foldL_stop E h hj false l1 _).2 hib
      have hP : ∀ c ∈ (l1.foldl (invokeI E j b false) (beforeNode E s j)).log, c.kind = .delegated →
          ∃ i < j, (nodesOf E.path)[i]? = some c.at_ ∧
            ∃ l ∈ (E.nd c.at_).listeners, isBoundary E.type l := by
        intro c hc k
        rw [e1] at hc
        rcases List.mem_append.mp hc with hc | hc
        · exact (hbc c hc).2 k
        · obtain ⟨l, hl, hbl⟩ := ((p1 c hc).2 k).2.1
          exact absurd hbl (hr l hl)
      generalize l1.foldl (invokeI E j b false) (beforeNode E s j) = st1 at him hP
      cases hi1 : st1.imm with
      | true =>
        rw [foldL_imm E j b false _ st1 hi1, foldN_stopped E false _ _ (him hi1)]
        exact ⟨_, [], (List.append_nil _).symm, .inl rfl, hP⟩
      | false =>
        have hcall : invokeI E j b false st1 (.native E.type false hu) =
            call E st1 ⟨hu, b, b, .native, false⟩ := by
          unfold invokeI; rw [hi1]; simp [invoke]
        rw [List.foldl_cons, hcall]
        obtain ⟨c2, e2, _⟩ := foldL_log E h hj false l2 (call E st1 ⟨hu, b, b, .native, false⟩)
        obtain ⟨c3, e3, _⟩ := foldN_log E h false (List.range' (j + 1) (E.path.length - (j + 1)))
          (l2.foldl (invokeI E j b false) (call E st1 ⟨hu, b, b, .native, false⟩))
        exact ⟨st1.log, ⟨hu, b, b, .native, false⟩ :: (c2 ++ c3), by rw [e3, e2]; simp [call],
          .inr ⟨_, rfl⟩, hP⟩
  obtain ⟨P, Q, e, hQ, hP⟩ := key
  rw [e] at hlog
  have hsub : ∀ c ∈ pre, c ∈ P := by
    rcases List.append_eq_append_iff.mp hlog with ⟨a, h1, h2⟩ | ⟨a, h1, _⟩
    · cases a with
      | nil => intro c hc; rw [h1] at hc; simpa using hc
      | cons y a =>
        rcases hQ with hQ | ⟨Q', hQ⟩
        · rw [hQ] at h2; cases h2
        · rw [hQ] at h2
          simp only [List.cons_append, List.cons.injEq] at h2
          exact absurd (by rw [h1, ← h2.1]; simp) hfirst
    · intro c hc; rw [h1]; exact List.mem_append_left _ hc
  exact fun c hc => hP c (hsub c hc)

/-- **User listeners at the mount target run after the delegated handlers**, whatever the handlers do
    (event.delegate.root-listener-order, first sentence): `root_listener_after` for handlers that may stop
    propagation. User code adds the bubble-phase listener `hu`, whose function was not yet added to the
    target `r`, after the type was registered; then any operations follow, during which `r` stays a mount
    target. After a call of `hu`, no delegated handler of a node before `r` on the path runs. -/
theorem user_after {d : Doc V} (h : Reach d) (fx : V → Eff) {ty : String} (composed : Bool)
    {r : Nat} (hroot : r ∈ d.roots) (hreg : ty ∈ d.registered) (hu : V)
    (hfresh : .native ty false hu ∉ (d.nd r).listeners) (os : List (Op V))
    (hstay : Stays r (step d (.native r ty false hu)) os) {t j : Nat} (s : Slots) (d2 : Doc V)
    (hd2 : d2 = steps (step d (.native r ty false hu)) os)
    (hj : (nodesOf (eventPath d2 composed t))[j]? = some r) {pre post : List (Call V)}
    (hlog : d2.log fx ty composed true t s = pre ++ ⟨hu, r, r, .native, false⟩ :: post) :
    From (eventPath d2 composed t) j post := by
  have hi := h.inv
  have h2 : Reach d2 := by rw [hd2]; exact (h.step _).steps os
  obtain ⟨more, e⟩ := steps_listeners os (dinv_step hi (.native r ty false hu)) hstay
  rw [← hd2, (native_step hi hroot ty hu).1, List.append_assoc, List.singleton_append] at e
  exact after_root_any (d2.env fx ty composed t) (eventPath_ok h2.inv composed t) s hj e
    ⟨_, (late_listens h hroot hreg).1, rfl⟩ hfresh hlog

/-- **A user listener added before the type is registered runs before the delegated handlers that the
    mount target runs**, whatever the handlers do (event.delegate.root-listener-order, second sentence):
    `root_listener_before` for handlers that may stop propagation. Every delegated handler that runs
    before the first call of `hu` was run by a listener of a node further in than `r`: an inner delegation
    root or a managed listener. -/
theorem user_before {d : Doc V} (h : Reach d) (fx : V → Eff) {ty : String} (composed : Bool)
    {r : Nat} (hroot : r ∈ d.roots) (hreg : ty ∉ d.registered)
    (hman : ∀ l ∈ (d.nd r).listeners, ∀ g, l ≠ .managed ty false g) (hu : V) (os : List (Op V))
    (hstay : Stays r (step d (.native r ty false hu)) os) {t j : Nat} (s : Slots) (d2 : Doc V)
    (hd2 : d2 = steps (step d (.native r ty false hu)) os)
    (hj : (nodesOf (eventPath d2 composed t))[j]? = some r) {pre post : List (Call V)}
    (hlog : d2.log fx ty composed true t s = pre ++ ⟨hu, r, r, .native, false⟩ :: post)
    (hfirst : (⟨hu, r, r, .native, false⟩ : Call V) ∉ pre) :
    ∀ c ∈ pre, c.kind = .delegated → ∃ i < j, (nodesOf (eventPath d2 composed t))[i]? = some c.at_ ∧
      ∃ l ∈ (d2.nd c.at_).listeners, isBoundary ty l := by
  have hi := h.inv
  have h2 : Reach d2 := by rw [hd2]; exact (h.step _).steps os
  obtain ⟨more, e⟩ := steps_listeners os (dinv_step hi (.native r ty false hu)) hstay
  rw [← hd2, (native_step hi hroot ty hu).1, List.append_assoc, List.singleton_append] at e
  exact before_root_any (d2.env fx ty composed t) (eventPath_ok h2.inv composed t) s hj e
    (fun l hl hb => by
      cases l with
      | native => exact hb
      | root u => simp only [isBoundary] at hb; subst hb; exact hreg (hi.only hl).2
      | managed u c g =>
        simp only [isBoundary] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact hman _ hl g rfl) hlog hfirst

end SvelteRender.Pkg12Events01
