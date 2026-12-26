/-
  Annex D.6 (SvelteRender), work package 12-events-05: the calls of one dispatch on a page that satisfies
  the invariant.

  * `attr_reached`: the handler of an event attribute of a live unit is called when its listener is on the
    node, or a call made before prevented it.
  * `attr_call`, `user_call`, `bind_call`: where a call comes from.
  * `log_order`: the calls of the listeners of one node, in one phase, are in the order in which the
    listeners were added.
-/
import SvelteRender.Pkg12Events05World
import SvelteRender.Pkg12Events03Dispatch

namespace SvelteRender.Pkg12Events05

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01
open SvelteRender.Pkg12Events02 (eventAttributeTarget startsWithOn isDelegatedEventType ownCall)
open SvelteRender.Pkg12Events03 (delegates noncapture_inj ownCalls own sel dispatch_sel dispatch_own Prevented
  PreventedAt managed_or_prevented delegated_once)

/-- The event path of a not composed event dispatched on the node `z` (sec-event-delegation). -/
def M.path (m : M) (z : Nat) : List PEntry := Pkg12Events01.eventPath m.doc false z

/-- The call `c` is that of the handler of the event attribute `k` of the unit `u`. -/
def ByAttr (u k : Nat) (c : Call H) : Prop := c.h.src = .deleg u k ∨ ∃ tr, c.h.src = .attr u k tr

/-- The event reached the handler of the event attribute `a`, the `k`-th of the unit `u`, on the node `x`:
    its handler was called, or a call that was made before prevented it: `Prevented` for a managed listener
    and `PreventedAt` for a delegated handler (event.delegate.stop, sec-addmanagedlistener). -/
def Reached (path : List PEntry) (log : List (Call H)) (u k x : Nat) (a : At) : Prop :=
  (∃ c ∈ log, ByAttr u k c ∧ c.node = x ∧ c.capture = a.cap ∧ c.h.lab = a.lab ∧ c.h.eff = a.eff) ∨
  ∃ j, (nodesOf path)[j]? = some x ∧
    (Prevented H.eff path a.cap j log ∨ ∃ i, PreventedAt H.eff path i log x)

theorem M.log_eq (m : M) (x : Nat) (t : String) (bub : Bool) :
    m.log x t bub = (Pkg12Events01.dispatch (m.doc.env H.eff t false x) bub {}).log := rfl

theorem target_entry {m : M} (hd : DInv m.doc) (z : Nat) (bub : Bool) :
    0 ∈ bubbleEntries (m.path z) bub ∧ (nodesOf (m.path z))[0]? = some z := by
  have h0 := path_target m.doc hd false z
  refine ⟨?_, h0⟩
  have hs := hd.size
  obtain ⟨n, hn⟩ : ∃ n, m.doc.size = n + 1 := ⟨m.doc.size - 1, by omega⟩
  unfold bubbleEntries M.path Pkg12Events01.eventPath
  rw [hn]
  simp only [pathFrom, List.length_cons, List.mem_filter, List.mem_range]
  exact ⟨Nat.succ_pos _, by simp⟩

/-- **An event attribute of a live unit, whose listener has been added, is reached** by an event of its type
    whose path contains its node `x`: in the capture phase, when the event bubbles, or when it is dispatched
    on `x`. A delegated type needs a bubbling event (event.delegate.bubbles-only). -/
theorem attr_reached {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) (hr : Rooted m E) {it : It}
    (hi : it ∈ E) {k x : Nat} {a : At} (hk : it.ats[k]? = some (x, a))
    (hq : ∀ e ∈ m.ms x a.type, (∃ tr, e.2.src = .attr it.u k tr) → .managed a.type e.1 e.2 ∈ (m.doc.nd x).listeners)
    {z : Nat} (hz : z < m.doc.size) (hx : x ∈ nodesOf (m.path z)) {bub : Bool}
    (hb : a.cap = true ∨ bub = true ∨ z = x) (hd : it.reg = true → delegates a.name = true → bub = true) :
    Reached (m.path z) (m.log z a.type bub) it.u k x a := by
  have hp := eventPath_ok h.dinv false z
  have h0 := h.pres it hi k x a hk
  unfold Has at h0
  split at h0
  · rename_i hc
    obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨i, h0⟩ := h0
    obtain ⟨⟨x', hx', ha⟩, _⟩ := h.reg it hi hc1
    have : x = x' := (ha _ (List.mem_of_getElem? hk)).1
    subst this
    obtain ⟨r, r0, hin⟩ := hr it hi x hx'
    have hbt := hd hc1 hc2
    subst hbt
    have hrun : Runs (m.doc.env H.eff a.type false z) x := ⟨by
      show ((m.doc.nd x).dels.lookup a.type).isSome = true; rw [h0]; rfl, .inl (h.tree it hi x hx').2.2.2.2⟩
    rcases delegated_once h.dinv H.eff a.type false hz h0 hrun hin r0 hx with hran | ⟨_, i, _, hpv⟩
    · left
      have hm : (⟨i, .deleg it.u k, a.lab, a.eff⟩ : H) ∈
          ran (Pkg12Events01.dispatch (m.doc.env H.eff a.type false z) true {}).log x := by rw [hran]; simp
      obtain ⟨c, hc, he⟩ := List.mem_map.mp hm
      obtain ⟨hc, hn⟩ := List.mem_filter.mp hc
      obtain ⟨hc, hkd⟩ := List.mem_filter.mp hc
      have hkd : c.kind = .delegated := by simpa using hkd
      refine ⟨c, hc, .inl (by rw [he]), by simpa using hn, ?_, by rw [he], by rw [he]⟩
      rw [show a.cap = false from (noncap_of_delegates hc2).1]
      rcases dispatch_own _ hp true {} c hc with ⟨_, e, _⟩ | ho
      · exact e
      · unfold ownCalls at ho
        exfalso
        have : ∀ (js : List Nat) (cap : Bool), c ∈ own (m.doc.env H.eff a.type false z) js cap →
            c.kind ≠ .delegated := by
          intro js cap hc
          obtain ⟨j, _, hc⟩ := List.mem_flatMap.mp hc
          split at hc
          · obtain ⟨l, _, hc⟩ := List.mem_flatMap.mp hc
            cases l <;> simp only [ownCall] at hc <;> (try split at hc) <;> simp at hc <;> rw [hc] <;> simp
          · cases hc
        rcases List.mem_append.mp ho with ho | ho <;> exact this _ _ ho hkd
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      exact .inr ⟨j, hj, .inr ⟨i, hpv⟩⟩
  · obtain ⟨i, h0⟩ := h0
    have hl := hq _ h0 ⟨_, rfl⟩
    have key : ∀ j, (nodesOf (m.path z))[j]? = some x → (a.cap = true ∨ j ∈ bubbleEntries (m.path z) bub) →
        Reached (m.path z) (m.log z a.type bub) it.u k x a := by
      intro j hj hph
      rcases managed_or_prevented (m.doc.env H.eff a.type false z) hp bub {} (cap := a.cap) hj hl hph with hm | hm
      · exact .inl ⟨_, hm, .inr ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩
      · exact .inr ⟨j, hj, .inl hm⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
    rcases hb with hb | hb | hb
    · exact key j hj (.inl hb)
    · refine key j hj (.inr ?_)
      subst hb
      have : j < (m.path z).length := by simpa [nodesOf] using lt_of_get hj
      simp [bubbleEntries, this]
    · subst hb
      have := target_entry h.dinv z bub
      exact key 0 this.2 (.inr this.1)

/-! ## Where a call comes from -/

theorem mem_own {E : Env H} {js : List Nat} {cap : Bool} {c : Call H} (h : c ∈ own E js cap) :
    c.capture = cap ∧ c.node = c.at_ ∧ c.node ∈ nodesOf E.path ∧
      ((c.kind = .managed ∧ .managed E.type cap c.h ∈ (E.nd c.node).listeners) ∨
        (c.kind = .native ∧ .native E.type cap c.h ∈ (E.nd c.node).listeners)) := by
  obtain ⟨j, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · rename_i b hb
    obtain ⟨l, hl, h⟩ := List.mem_flatMap.mp h
    cases l with
    | root t => cases h
    | native t c' g =>
      simp only [ownCall] at h
      split at h
      · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
        rw [List.mem_singleton.mp h]
        exact ⟨rfl, rfl, List.mem_of_getElem? hb, .inr ⟨rfl, hl⟩⟩
      · cases h
    | managed t c' g =>
      simp only [ownCall] at h
      split at h
      · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
        rw [List.mem_singleton.mp h]
        exact ⟨rfl, rfl, List.mem_of_getElem? hb, .inl ⟨rfl, hl⟩⟩
      · cases h
  · cases h

/-- The origin of a delegated handler. -/
def Src.isDeleg : Src → Bool
  | .deleg .. => true
  | _ => false

theorem deleg_src {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) {x : Nat} {t : String} {g : H}
    (hg : (m.doc.nd x).dels.lookup t = some g) : g.src.isDeleg = true := by
  obtain ⟨_, u, k, e⟩ := h.dels x t g hg
  rw [e]; rfl

/-- A call of a dispatch is that of a delegated handler, or that of a listener of the node. -/
theorem call_cases {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) {z : Nat} {t : String} {bub : Bool}
    {c : Call H} (hc : c ∈ m.log z t bub) :
    (c.kind = .delegated ∧ c.h.src.isDeleg = true ∧ c.capture = false ∧ c.node ≠ c.at_) ∨
    (c.node = c.at_ ∧ ((c.kind = .managed ∧ .managed t c.capture c.h ∈ (m.doc.nd c.node).listeners ∧
        (c.capture, c.h) ∈ m.ms c.node t ∧ c.h.src.isDeleg = false) ∨
      (c.kind = .native ∧ .native t c.capture c.h ∈ (m.doc.nd c.node).listeners ∧ c.capture = false ∧
        ∃ u s, c.h.src = .bind u s))) := by
  rcases dispatch_own _ (eventPath_ok h.dinv false z) bub {} c hc with ⟨a, b, d, e, _⟩ | ho
  · exact .inl ⟨a, deleg_src h d, b, e⟩
  · right
    have : ∃ js cap, c ∈ own (m.doc.env H.eff t false z) js cap := by
      rcases List.mem_append.mp ho with ho | ho
      · exact ⟨_, _, ho⟩
      · exact ⟨_, _, ho⟩
    obtain ⟨js, cap, ho⟩ := this
    obtain ⟨rfl, a, _, b⟩ := mem_own ho
    refine ⟨a, b.imp (fun ⟨b1, b2⟩ => ?_) (fun ⟨b1, b2⟩ => ?_)⟩
    · have hm : (c.capture, c.h) ∈ m.ms c.node t := mem_ms.mpr (.inl b2)
      refine ⟨b1, b2, hm, ?_⟩
      rcases h.src _ _ _ hm with hs | ⟨_, _, _, hs, _⟩ <;> simp only at hs <;> rw [hs] <;> rfl
    · obtain ⟨b3, b4⟩ := h.binds _ _ _ _ (mem_lis.mpr ⟨b2, rfl⟩)
      exact ⟨b1, b2, b3, b4⟩

/-- A call of a managed listener of an event attribute that the destruction of its unit removes: the unit is
    live (event.attach.teardown-media). -/
theorem attr_live {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) {z : Nat} {t : String} {bub : Bool}
    {c : Call H} (hc : c ∈ m.log z t bub) {u k : Nat} (hs : c.h.src = .attr u k true) : ∃ it ∈ E, it.u = u := by
  rcases call_cases h hc with ⟨_, hd, _⟩ | ⟨_, ⟨_, _, hm, _⟩ | ⟨_, _, _, _, _, hb⟩⟩
  · rw [hs] at hd; cases hd
  · rcases h.src _ _ _ hm with e | ⟨u', k', tr, e, _, h3, _⟩
    · rw [hs] at e; cases e
    · simp only at e; rw [hs] at e; cases e; exact h3 rfl
  · rw [hs] at hb; cases hb

/-! ## The order of the calls of one node -/

theorem own_pairwise (E : Env H) (h : PathOK E.path) (cap : Bool) {js : List Nat} (hj : js.Nodup) :
    (own E js cap).Pairwise fun c1 c2 => c1.at_ = c2.at_ → ∃ l1 l2, [l1, l2].Sublist (E.nd c1.at_).listeners ∧
      c1 ∈ ownCall E c1.at_ cap l1 ∧ c2 ∈ ownCall E c1.at_ cap l2 := by
  unfold own
  rw [List.pairwise_flatMap]
  have at_eq : ∀ {b l c}, c ∈ ownCall E b cap l → c.at_ = b := by
    intro b l c hc
    cases l <;> simp only [ownCall] at hc <;> (try split at hc) <;> simp at hc <;> rw [hc]
  refine ⟨fun j _ => ?_, hj.imp ?_⟩
  · split
    · rename_i b hb
      rw [List.pairwise_flatMap]
      refine ⟨fun l _ => ?_, List.pairwise_iff_forall_sublist.mpr fun {l1 l2} hs c1 h1 c2 h2 _ => ?_⟩
      · cases l <;> simp only [ownCall] <;> (try split) <;> simp
      · rw [at_eq h1]; exact ⟨l1, l2, hs, h1, h2⟩
    · exact .nil
  · intro i j hij c1 h1 c2 h2 e
    split at h1
    · rename_i b hb
      split at h2
      · rename_i b' hb'
        obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp h1
        obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h2
        rw [at_eq h1, at_eq h2] at e
        subst e
        exact absurd (inj_of h.nodup hb hb') hij
      · cases h2
    · cases h1

/-- **The calls of the listeners of one node, in one phase, are made in the order in which the listeners were
    added** (event.special.parent-first): when `c1` is made before `c2`, the listener of `c1` was added
    before that of `c2`. -/
theorem log_order {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) (z : Nat) (t : String) (bub : Bool) :
    (m.log z t bub).Pairwise fun c1 c2 => c1.h.src.isDeleg = false → c2.h.src.isDeleg = false →
      c1.node = c2.node → c1.capture = c2.capture →
      ∃ l1 l2, [l1, l2].Sublist (lis m.doc c1.node) ∧
        c1 ∈ ownCall (m.doc.env H.eff t false z) c1.node c1.capture l1 ∧
        c2 ∈ ownCall (m.doc.env H.eff t false z) c1.node c1.capture l2 := by
  have hp := eventPath_ok h.dinv false z
  rw [List.pairwise_iff_forall_sublist]
  intro c1 c2 hs h1 h2 hn hcap
  have hsel := dispatch_sel (m.doc.env H.eff t false z) hp (p := fun g => !g.src.isDeleg)
    (fun x g hg => by rw [deleg_src h hg]; rfl) bub {}
  have hs' : [c1, c2].Sublist (ownCalls (m.doc.env H.eff t false z) bub) := by
    have : [c1, c2].Sublist (sel (fun g => !g.src.isDeleg) (m.log z t bub)) := by
      have := hs.filter (fun c => !c.h.src.isDeleg)
      rwa [List.filter_cons, List.filter_cons, h1, h2] at this
    exact (this.trans hsel).trans List.filter_sublist
  have hat : ∀ c ∈ ownCalls (m.doc.env H.eff t false z) bub, c.node = c.at_ := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc <;> exact (mem_own hc).2.1
  have hpw : (ownCalls (m.doc.env H.eff t false z) bub).Pairwise fun c1 c2 => c1.at_ = c2.at_ →
      c1.capture = c2.capture → ∃ l1 l2, [l1, l2].Sublist (m.doc.nd c1.at_).listeners ∧
        c1 ∈ ownCall (m.doc.env H.eff t false z) c1.at_ c1.capture l1 ∧
        c2 ∈ ownCall (m.doc.env H.eff t false z) c1.at_ c1.capture l2 := by
    unfold ownCalls
    rw [List.pairwise_append]
    refine ⟨(own_pairwise _ hp true ?_).imp_of_mem fun {a b} ha _ hab e _ => ?_,
      (own_pairwise _ hp false ?_).imp_of_mem fun {a b} ha _ hab e _ => ?_, fun a ha b hb _ e => ?_⟩
    · exact List.pairwise_reverse.mpr (List.nodup_range.imp Ne.symm)
    · rw [(mem_own ha).1]; exact hab e
    · exact List.nodup_range.sublist List.filter_sublist
    · rw [(mem_own ha).1]; exact hab e
    · rw [(mem_own ha).1, (mem_own hb).1] at e; cases e
  have hc1 := hs'.subset (List.mem_cons_self ..)
  have hc2 := hs'.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have e1 := hat c1 hc1
  obtain ⟨l1, l2, a, b, c⟩ := List.pairwise_iff_forall_sublist.mp hpw hs' (by rw [← e1, hn, hat c2 hc2]) hcap
  rw [← e1] at a b c
  refine ⟨l1, l2, ?_, b, c⟩
  have hnr : ∀ {c l}, c ∈ ownCall (m.doc.env H.eff t false z) c1.node c1.capture l → (!isRootAny l) = true := by
    intro c l hc; cases l <;> simp_all [ownCall, isRootAny]
  have := a.filter (fun l => !isRootAny l)
  rwa [List.filter_cons, List.filter_cons, hnr b, hnr c] at this

/-- The managed listeners called for one node, in one phase, were requested in the order of the calls. -/
theorem managed_order {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) (z : Nat) (t : String)
    (bub : Bool) : (m.log z t bub).Pairwise fun c1 c2 => c1.kind = .managed → c2.kind = .managed →
      c1.node = c2.node → c1.capture = c2.capture → c1.h.id < c2.h.id := by
  refine (log_order h z t bub).imp_of_mem fun {c1 c2} h1 h2 ho k1 k2 hn hc => ?_
  have hd : ∀ {c}, c ∈ m.log z t bub → c.kind = .managed → c.h.src.isDeleg = false := by
    intro c hm hk
    rcases call_cases h hm with ⟨e, _⟩ | ⟨_, ⟨_, _, _, e⟩ | ⟨e, _⟩⟩
    · rw [hk] at e; cases e
    · exact e
    · rw [hk] at e; cases e
  obtain ⟨l1, l2, hs, m1, m2⟩ := ho (hd h1 k1) (hd h2 k2) hn hc
  have el : ∀ {c l}, c ∈ ownCall (m.doc.env H.eff t false z) c1.node c1.capture l → c.kind = .managed →
      l = .managed t c1.capture c.h := by
    intro c l hc hk
    cases l with
    | root u => cases hc
    | native u c' g => 
      simp only [ownCall] at hc
      split at hc
      · rw [List.mem_singleton.mp hc] at hk; cases hk
      · cases hc
    | managed u c' g =>
      simp only [ownCall] at hc
      split at hc
      · rename_i e; obtain ⟨rfl, rfl⟩ := e
        rw [List.mem_singleton.mp hc]
      · cases hc
  rw [el m1 k1, el m2 k2] at hs
  have hs2 : [(c1.capture, c1.h), (c1.capture, c2.h)].Sublist (m.ms c1.node t) := by
    have := (hs.filterMap (mOf t)).trans (List.sublist_append_left _ (m.queue.filterMap (qOf c1.node t)))
    simpa [mOf, M.ms] using this
  have := (h.sorted c1.node t).sublist (hs2.map (·.2.id))
  simpa using this

end SvelteRender.Pkg12Events05
