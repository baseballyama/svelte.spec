/-
  Annex D.12 (SvelteElements), package 18-ssr-hydration-06: the event handlers of a component that is
  mounted into a node of another document (api.mount.other-document: "its event handlers run").

  `mount_other_document` compares the handlers that run with those of another document. Here
  `handlers_run` says which handlers run: for every element that the client model shows after a mount
  and any updates, every handler of the template node for which the element was created. It follows from

  * `exec_calls`: a program of `mount` and of updates registers exactly the listeners of its
    `addEventListener` calls (`calls`);
  * `mount_calls`, `upd_calls`, `chain_calls`: what these calls are, for the nodes that the program
    creates;
  * `lays_up`: every node that a layout shows is below the target.
-/
import SvelteElements.Pkg18SsrHydration06Doc

namespace SvelteElements.Pkg18SsrHydration06Doc

open SvelteElements SvelteElements.Ext SvelteElements.Ext.Blk

set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {E : Type}

/-- The `addEventListener` calls of a program of `mount` and of updates (`Upd`), in order
    (sec-delegation-roots). -/
def calls : XProg String E → List (Reg Nat)
  | .create _ next => calls next
  | .setText _ _ next => calls next
  | .setAttribute _ _ _ next => calls next
  | .removeAttribute _ _ next => calls next
  | .insert _ _ _ next => calls next
  | .remove _ next => calls next
  | .addListener x t c l next => (x, t, c, l) :: calls next
  | _ => []

/-- A run of such a program registers these listeners, and removes none. -/
theorem exec_calls {b : Nat} : ∀ (p : XProg String E) (B : XRef String) (len : Nat) (τ : List (Out String E))
    (B' : XRef String) (len' : Nat) (e : Option E) (τ' : List (Out String E)), Upd b p →
    (∀ o ∈ τ, o = .ok) → execRefX p B len τ = some (B', len', e, τ') → B'.2 = B.2 ++ calls p := by
  intro p
  induction p with
  | done =>
    intro B len τ B' len' e τ' _ _ h
    simp only [execRefX, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    simp [calls]
  | create k next ih =>
    intro B len τ B' len' e τ' hu hτ h
    simp only [execRefX] at h
    have := ih _ _ _ _ _ _ _ hu.2 hτ h; exact this
  | setText x t next ih =>
    intro B len τ B' len' e τ' hu hτ h
    simp only [execRefX] at h
    split at h
    · have := ih _ _ _ _ _ _ _ hu hτ h; exact this
    · cases h
  | setAttribute x k v next ih =>
    intro B len τ B' len' e τ' hu hτ h
    simp only [execRefX] at h
    split at h
    · have := ih _ _ _ _ _ _ _ hu hτ h; exact this
    · cases h
  | removeAttribute x k next ih =>
    intro B len τ B' len' e τ' hu hτ h
    simp only [execRefX] at h
    split at h
    · have := ih _ _ _ _ _ _ _ hu hτ h; exact this
    · cases h
  | insert q x a next ih =>
    intro B len τ B' len' e τ' hu hτ h
    simp only [execRefX] at h
    split at h
    · have := ih _ _ _ _ _ _ _ hu.2.2 hτ h; exact this
    · cases h
  | remove x next ih =>
    intro B len τ B' len' e τ' hu hτ h
    simp only [execRefX] at h
    split at h
    · have := ih _ _ _ _ _ _ _ hu hτ h; exact this
    · cases h
  | addListener x t c l next ih =>
    intro B len τ B' len' e τ' hu hτ h
    simp only [execRefX] at h
    split at h
    · split at h
      · rename_i τ1
        have := ih _ _ _ _ _ _ _ hu (fun o ho => hτ o (List.mem_cons_of_mem _ ho)) h
        rw [this]
        simp [calls]
      · exact absurd (hτ _ (List.mem_cons_self ..)) (by simp)
      · cases h
    · cases h
  | _ => intro B len τ B' len' e τ' hu; exact hu.elim

/-! ## The listeners of a layout and of a template -/

mutual
/-- The elements that a layout shows: identity and node. -/
def elsT : PN → List (SvelteRender.NodeId × Nat)
  | .text _ _ _ => []
  | .elem id x _ _ _ cs => (id, x) :: elsL cs
/-- `elsT` of each node. -/
def elsL : List PN → List (SvelteRender.NodeId × Nat)
  | [] => []
  | t :: ts => elsT t ++ elsL ts
end

mutual
/-- The elements of a template with their event attributes: identity, listeners. -/
def evsI : INode → List (SvelteRender.NodeId × List (String × Bool × Nat))
  | .text _ _ => []
  | .elem id _ _ evs cs => (id, evs) :: evsIL cs
/-- `evsI` of each node. -/
def evsIL : List INode → List (SvelteRender.NodeId × List (String × Bool × Nat))
  | [] => []
  | t :: ts => evsI t ++ evsIL ts
end

/-- The element `q` has, among the listeners `R`, those of an element of `T` with its identity. -/
def Has (T : List (SvelteRender.NodeId × List (String × Bool × Nat))) (R : List (Reg Nat))
    (q : SvelteRender.NodeId × Nat) : Prop :=
  ∃ evs, (q.1, evs) ∈ T ∧ ∀ e ∈ evs, (q.2, e) ∈ R

theorem Has.mono {T T' : List (SvelteRender.NodeId × List (String × Bool × Nat))} {R R' : List (Reg Nat)}
    {q : SvelteRender.NodeId × Nat} (h : Has T R q) (ht : ∀ x ∈ T, x ∈ T') (hr : ∀ x ∈ R, x ∈ R') : Has T' R' q := by
  obtain ⟨evs, h1, h2⟩ := h
  exact ⟨evs, ht _ h1, fun e he => hr _ (h2 e he)⟩

theorem calls_attrs (x : Nat) : ∀ (as : List (String × String)) (next : XProg String E),
    calls (attrsProg x as next) = calls next
  | [], _ => rfl
  | _ :: as, next => calls_attrs x as next

theorem calls_evs (x : Nat) : ∀ (evs : List (String × Bool × Nat)) (next : XProg String E),
    calls (evsProg x evs next) = evs.map (x, ·) ++ calls next
  | [], _ => rfl
  | _ :: evs, next => by simp [evsProg, calls, calls_evs x evs next]

theorem calls_attrPatch (x : Nat) (old new : List (String × String)) (next : XProg String E) :
    calls (attrPatch x old new next) = calls next := by
  unfold attrPatch
  rw [calls_attrs]
  generalize old.filter _ = l
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

theorem calls_removeAll : ∀ (xs : List Nat) (k : XProg String E), calls (removeAll xs k) = calls k
  | [], _ => rfl
  | _ :: xs, k => calls_removeAll xs k

mutual
/-- **The mount of a node registers all its listeners**, and the rest of the program runs. -/
theorem mount_calls (p : Nat) : ∀ (t : INode) (len : Nat) (k : Nat → XProg String E),
    (∀ q ∈ elsT (pnOf t len), Has (evsI t) (calls (mountNode p (strip t) len k)) q) ∧
      ∀ r ∈ calls (k (len + sizeT (strip t))), r ∈ calls (mountNode p (strip t) len k)
  | .text id s, len, k => by simp [pnOf, elsT, strip, mountNode, calls, sizeT]
  | .elem id name as evs cs, len, k => by
    obtain ⟨h1, h2⟩ := mountL_calls len cs (len + 1) (fun len' => .insert p len none (k len'))
    have e : calls (mountNode p (strip (.elem id name as evs cs)) len k) = evs.map (len, ·) ++
        calls (mountList len (stripL cs) (len + 1) (fun len' => .insert p len none (k len'))) := by
      simp [strip, mountNode, calls, calls_attrs, calls_evs]
    rw [e]
    constructor
    · intro q hq
      simp only [pnOf, elsT, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨evs, by simp [evsI], fun e he => List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e, he, rfl⟩))⟩
      · exact (h1 q hq).mono (fun x hx => by simp [evsI, hx]) (fun x hx => List.mem_append.mpr (.inr hx))
    · intro r hr
      refine List.mem_append.mpr (.inr (h2 r ?_))
      have : len + sizeT (strip (.elem id name as evs cs)) = len + 1 + sizeL (stripL cs) := by
        simp [strip, sizeT]; omega
      rw [this] at hr
      simpa [calls] using hr
theorem mountL_calls (p : Nat) : ∀ (ts : List INode) (len : Nat) (k : Nat → XProg String E),
    (∀ q ∈ elsL (pnOfL ts len), Has (evsIL ts) (calls (mountList p (stripL ts) len k)) q) ∧
      ∀ r ∈ calls (k (len + sizeL (stripL ts))), r ∈ calls (mountList p (stripL ts) len k)
  | [], len, k => by simp [pnOfL, elsL, stripL, mountList, sizeL]
  | t :: ts, len, k => by
    obtain ⟨h1, h2⟩ := mount_calls p t len (fun len' => mountList p (stripL ts) len' k)
    obtain ⟨g1, g2⟩ := mountL_calls p ts (len + sizeT (strip t)) k
    simp only [stripL, mountList]
    constructor
    · intro q hq
      simp only [pnOfL, elsL, List.mem_append] at hq
      rcases hq with hq | hq
      · exact (h1 q hq).mono (fun x hx => by simp [evsIL, hx]) (fun _ h => h)
      · exact (g1 q hq).mono (fun x hx => by simp [evsIL, hx]) h2
    · intro r hr
      refine h2 r (g2 r ?_)
      simpa [sizeL, Nat.add_assoc] using hr
end

theorem elsL_append : ∀ (a c : List PN), elsL (a ++ c) = elsL a ++ elsL c
  | [], _ => rfl
  | t :: a, c => by simp [elsL, elsL_append a c]

theorem pick_els {t : INode} {avail : List PN} {o : PN} {rest : List PN} (h : pick t avail = some (o, rest)) :
    compat o t = true ∧ (∀ q ∈ elsT o, q ∈ elsL avail) ∧ ∀ q ∈ elsL rest, q ∈ elsL avail := by
  obtain ⟨x, z, rfl, rfl, hc⟩ := pick_some t avail o rest h
  simp only [elsL_append, elsL, List.mem_append]
  exact ⟨hc, fun q hq => .inr (.inl hq), fun q hq => hq.imp id .inr⟩

mutual
/-- **An update registers the listeners of the elements that it creates**, and the others are elements
    that were there. -/
theorem patch_calls : ∀ (t : INode) (o : PN) (len : Nat) (k : Nat → XProg String E), compat o t = true →
    (∀ q ∈ elsT (resP o t len).1, q ∈ elsT o ∨ Has (evsI t) (calls (patchP o t len k)) q) ∧
      ∀ r ∈ calls (k (resP o t len).2), r ∈ calls (patchP o t len k)
  | .text _ s, .text _ x _, len, k, _ => by simp [resP, elsT, patchP, calls]
  | .elem id n as' evs cs', .elem id0 x n0 as evs0 cs, len, k, hc => by
    obtain ⟨h1, h2⟩ := upd_calls cs' x cs len k
    simp only [compat, Bool.and_eq_true, beq_iff_eq] at hc
    simp only [resP, patchP, calls_attrPatch]
    refine ⟨fun q hq => ?_, h2⟩
    simp only [elsT, List.mem_cons] at hq ⊢
    rcases hq with rfl | hq
    · exact .inl (.inl (by rw [hc.1]))
    · exact (h1 q hq).imp .inr (fun h => h.mono (fun x hx => by simp [evsI, hx]) (fun _ h => h))
  | .text _ _, .elem _ _ _ _ _ _, _, _, hc => by simp [compat] at hc
  | .elem _ _ _ _ _, .text _ _ _, _, _, hc => by simp [compat] at hc
theorem upd_calls : ∀ (news : List INode) (p : Nat) (avail : List PN) (len : Nat) (k : Nat → XProg String E),
    (∀ q ∈ elsL (resL avail news len).1, q ∈ elsL avail ∨ Has (evsIL news) (calls (updL p avail news len k)) q) ∧
      ∀ r ∈ calls (k (resL avail news len).2), r ∈ calls (updL p avail news len k)
  | [], p, avail, len, k => by simp [resL, elsL, updL, calls_removeAll]
  | t :: ts, p, avail, len, k => by
    simp only [resL, updL]
    split
    · rename_i o rest hp
      obtain ⟨hc, e1, e2⟩ := pick_els hp
      obtain ⟨h1, h2⟩ := patch_calls t o len (fun len' => .insert p o.pos none (updL p rest ts len' k)) hc
      obtain ⟨g1, g2⟩ := upd_calls ts p rest (resP o t len).2 k
      simp only [calls] at h2
      constructor
      · intro q hq
        simp only [elsL, List.mem_append] at hq
        rcases hq with hq | hq
        · exact (h1 q hq).imp (e1 q) (fun h => h.mono (fun x hx => by simp [evsIL, hx]) (fun _ h => h))
        · exact (g1 q hq).imp (e2 q) (fun h => h.mono (fun x hx => by simp [evsIL, hx]) h2)
      · exact fun r hr => h2 r (g2 r hr)
    · obtain ⟨h1, h2⟩ := mount_calls p t len (fun len' => updL p avail ts len' k)
      obtain ⟨g1, g2⟩ := upd_calls ts p avail (len + sizeT (strip t)) k
      constructor
      · intro q hq
        simp only [elsL, List.mem_append] at hq
        rcases hq with hq | hq
        · exact .inr ((h1 q hq).mono (fun x hx => by simp [evsIL, hx]) (fun _ h => h))
        · exact (g1 q hq).imp id (fun h => h.mono (fun x hx => by simp [evsIL, hx]) h2)
      · exact fun r hr => h2 r (g2 r hr)
end

theorem chain_calls (p : Nat) : ∀ (rest : List (List INode)) (pns : List PN) (len : Nat) (k : Nat → XProg String E),
    ∀ q ∈ elsL (resChain pns rest len).1,
      q ∈ elsL pns ∨ ∃ news ∈ rest, Has (evsIL news) (calls (updChain p pns rest len k)) q
  | [], pns, len, k, q, hq => .inl hq
  | news :: rest, pns, len, k, q, hq => by
    obtain ⟨h1, h2⟩ := upd_calls news p pns len (fun len' => updChain p (resL pns news len).1 rest len' k)
    rcases chain_calls p rest (resL pns news len).1 (resL pns news len).2 k q hq with h | ⟨n, hn, h⟩
    · exact (h1 q h).imp id (fun h => ⟨news, List.mem_cons_self .., h⟩)
    · exact .inr ⟨n, List.mem_cons_of_mem _ hn, h.mono (fun _ h => h) h2⟩

/-- Every element of the last layout of a run has the listeners of the template node, of the mount or
    of an update, for which it was created. -/
theorem run_calls (p : Nat) (first : List INode) (rest : List (List INode)) (len : Nat) (k : Nat → XProg String E) :
    ∀ q ∈ elsL (resChain (pnOfL first len) rest (len + sizeL (stripL first))).1,
      ∃ news ∈ first :: rest, Has (evsIL news) (calls (runProg p first rest len k)) q := by
  intro q hq
  obtain ⟨h1, h2⟩ := mountL_calls p first len (fun len' => updChain p (pnOfL first len) rest len' k)
  rcases chain_calls p rest (pnOfL first len) _ k q hq with h | ⟨n, hn, h⟩
  · exact ⟨first, List.mem_cons_self .., h1 q h⟩
  · exact ⟨n, List.mem_cons_of_mem _ hn, h.mono (fun _ h => h) h2⟩

/-! ## Every node that is shown is below the target -/

mutual
theorem lays_up {st : Store Nat String} : ∀ (t : PN) (par : Nat), LaysP st par t →
    ∀ q ∈ elsT t, ∃ i, up st i q.2 = some par
  | .text _ _ _, _, _, q, hq => by simp [elsT] at hq
  | .elem id x n as evs cs, par, h, q, hq => by
    simp only [LaysP] at h
    obtain ⟨r, as0, h1, _, _, _, h5, h6⟩ := h
    have hx : up st 1 x = some par := by simp [up, parentOf, h1, h5]
    simp only [elsT, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨1, hx⟩
    · obtain ⟨i, hi⟩ := laysL_up cs x h6 q hq
      exact ⟨i + 1, by rw [up_add, hi]; exact hx⟩
theorem laysL_up {st : Store Nat String} : ∀ (ts : List PN) (par : Nat), LaysPL st par ts →
    ∀ q ∈ elsL ts, ∃ i, up st i q.2 = some par
  | [], _, _, q, hq => by simp [elsL] at hq
  | t :: ts, par, h, q, hq => by
    simp only [LaysPL] at h
    simp only [elsL, List.mem_append] at hq
    exact hq.elim (lays_up t par h.1 q) (laysL_up ts par h.2 q)
end

/-! ## The requirement -/

/-- **The event handlers run** (api.mount.other-document). Under the hypotheses of
    `mount_other_document` (the client model mounts a component and updates it any number of times,
    and the target `p` is in any document), the nodes that the target shows are the layout `pns` of the
    last instances `cur`, and for each element of it, at any depth, there is a step (the mount or an
    update) whose instances have this element, such that an event of type `t` at its node runs
    every handler for `t` that the element has in that step: the step that created the node. -/
theorem handlers_run {W : Type} (P : SvelteRender.Prog) (C : SvelteRender.RCtx W) (n : Nat)
    (path : List Nat) (ns : List SvelteRender.RNode) (g : Nat) (first cur : List (SvelteRender.Inst W))
    (ups : List (List (SvelteRender.Inst W))) (hr : CRun P C n path ns g first ups cur)
    (mk : Nat → Nat) (s : DSt) (p : Nat) (rp : Rec Nat String) (pre : List Nat)
    (hs : DocInv s) (hp : s.st.toStore p = some { rp with children := pre })
    (hk : rp.kind.type = .element ∨ rp.kind.type = .fragment) (hpre : pre.Nodup)
    (hprel : ∀ c ∈ pre, c < s.next) :
    let r := docRun mk s p (iOfInstL first) (ups.map iOfInstL)
    ∃ pns : List PN, iOfL pns = iOfInstL cur ∧
      r.st.st.toStore p = some { rp with children := pre ++ pns.map PN.pos } ∧
      ∀ q ∈ elsL pns, ∃ is ∈ first :: ups, ∃ evs, (q.1, evs) ∈ evsIL (iOfInstL is) ∧
        ∀ t c l, (t, c, l) ∈ evs → (q.2, l) ∈ dispatch r.st p q.2 t := by
  have hpl : p < s.next := by
    apply Classical.byContradiction
    intro hc; rw [hs.bound p (by omega)] at hp; cases hp
  let first' := iOfInstL first
  let rest' := ups.map iOfInstL
  obtain ⟨B1, h1, h2, _⟩ := inv_mount (E := Empty) p first' s.next
    (fun len' => updChain p (pnOfL first' s.next) rest' len' (fun _ => .done)) (s.st.toStore, s.regs)
    (List.replicate (evChain (pnOfL first' s.next) rest' (s.next + sizeL (stripL first'))) .ok ++ []) rp pre hp hk hpl
    hpre hprel hs.bound
  obtain ⟨B2, g1, g2, g3, _⟩ := chain_ref (E := Empty) p rest' (pnOfL first' s.next) s.next
    (s.next + sizeL (stripL first')) (fun _ => .done) B1 [] rp pre h2
  rw [iOfL_pnOfL] at g3
  have hrun : execRefX (runProg p first' rest' s.next (fun _ => .done) : XProg String Empty) (s.st.toStore, s.regs)
      s.next (List.replicate (evRun first' rest' s.next) .ok) = some (B2, (resChain (pnOfL first' s.next) rest' (s.next + sizeL (stripL first'))).2, none, []) := by
    have : List.replicate (evRun first' rest' s.next) (Out.ok : Out String Empty) =
        List.replicate (evNT.evNL (stripL first')) .ok ++
          (List.replicate (evChain (pnOfL first' s.next) rest' (s.next + sizeL (stripL first'))) .ok ++ []) := by
      rw [List.append_nil, evRun]
      exact (List.replicate_append_replicate ..).symm
    rw [this]
    simp only [runProg]
    rw [h1, g1]
    rfl
  have hU : Upd s.next (runProg p first' rest' s.next (fun _ => .done) : XProg String Empty) :=
    upd_runProg p _ _ _ (fun _ _ => trivial)
  have hH : Host s.next s := ⟨fun m q _ hq => hs.par m q hq, fun m r hm hr => by
    rw [hs.bound m hm] at hr; cases hr⟩
  have hok : ∀ o ∈ List.replicate (evRun first' rest' s.next) (Out.ok : Out String Empty), o = .ok :=
    fun o ho => (List.mem_replicate.mp ho).2
  obtain ⟨_, x2, x3, _⟩ := exec_ref mk s.next _ s _ B2 _ none [] hU hs hH (Nat.le_refl _) hok hrun
  have hc := exec_calls _ _ _ _ _ _ _ _ hU hok hrun
  have hinv := exec_docInv mk (runProg p first' rest' s.next (fun _ => .done) : XProg String Empty) s
    (List.range s.next) hs
  have hl : lastOr first' rest' = iOfInstL cur := by
    simp only [first', rest']; rw [lastOr_map, cRun_last hr]
  refine ⟨_, by rw [g3, hl], by rw [docRun, x2]; exact g2.parent, fun q hq => ?_⟩
  obtain ⟨news, hn, evs, he, hreg⟩ := run_calls (E := Empty) p first' rest' s.next (fun _ => .done) q hq
  obtain ⟨is, his, rfl⟩ : ∃ is ∈ first :: ups, iOfInstL is = news := by
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨first, List.mem_cons_self .., rfl⟩
    · obtain ⟨is, h, e⟩ := List.mem_map.mp hn
      exact ⟨is, List.mem_cons_of_mem _ h, e⟩
  refine ⟨is, his, evs, he, fun t c l hm => ?_⟩
  obtain ⟨i, hi⟩ := laysL_up _ p g2.lays q hq
  refine dispatch_path (c := c) hinv (i := i) (by rw [x2]; exact hi) ?_
  rw [x3, hc]
  exact List.mem_append.mpr (.inr (hreg _ hm))

end SvelteElements.Pkg18SsrHydration06Doc
