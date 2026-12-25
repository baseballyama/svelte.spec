/-
  Annex D.6 (SvelteRender), work package 16-special-elements-04: the listeners of `svelte:window`,
  `svelte:document` and `svelte:body` on a page (sec-instantiatewindowelement steps 2 and 5).

  * `specials D z` are the listeners of the node `z` that come from event attributes of these elements.
    `pstep_specials`: no other operation on the page changes them.
  * `HOK D next hs`: they are, on every node and in order, the listeners of the handlers `hs`, whose cells are
    different and below `next`. `HOK.special` and `HOK.remove`: adding and removing one listener.
  * `reach_ok`: in every state that operations produce, the listeners of these elements are exactly those of
    the instances that are not destroyed.
-/
import SvelteRender.Pkg16SpecialElements04

namespace SvelteRender.Pkg16SpecialElements04

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02 SvelteRender.Pkg12Events03

variable {U : Type}

/-- The listener comes from an event attribute of a special element. -/
def isSpecial (l : PLis U) : Bool := match l.lis with
  | .managed _ _ h => match h.src with
    | .special _ _ => true
    | _ => false
  | _ => false

/-- The listeners of the node `z` that come from event attributes of special elements, in order. -/
def specials (D : Page U) (z : Nat) : List (PLis U) := (D.ls z).filter isSpecial

/-- The listener of a handler (sec-attacheventattribute): managed, on its target, with the type and the
    phase of EventAttributeTarget. -/
def Handler.lis (h : Handler) : PLis U :=
  let t := eventAttributeTarget h.name
  ⟨.managed t.type t.capture ⟨.special h.node h.name, .reread h.cell⟩, passiveOption t.type⟩

/-! ## Operations on the page -/

theorem addRootsP_specials : ∀ (ts : List String) (ls : List (PLis U)),
    (ts.foldl addRootP ls).filter isSpecial = ls.filter isSpecial
  | [], _ => rfl
  | t :: ts, ls => by
    rw [List.foldl_cons, addRootsP_specials ts]
    unfold addRootP; split
    · rfl
    · rw [List.filter_append]; simp [isSpecial]

theorem listenLs_specials (roots : List Nat) (ls : Nat → List (PLis U)) (ts : List String) (z : Nat) :
    (listenLs roots ls ts z).filter isSpecial = (ls z).filter isSpecial := by
  unfold listenLs; split
  · exact addRootsP_specials ts _
  · rfl

theorem register_specials (D : Page U) (t : String) (z : Nat) :
    specials (D.register t) z = specials D z := by
  unfold specials Page.register; simp only; split
  · rfl
  · exact listenLs_specials ..

theorem setDelegated_specials (D : Page U) (x : Nat) (t : String) (g : Option (H U)) (z : Nat) :
    specials (D.setDelegated x t g) z = specials D z := by
  unfold Page.setDelegated; split
  · exact register_specials D t z
  · rfl

/-- A listener added by AddManagedListener or by `addEventListener`. -/
theorem addListener_specials (D : Page U) (m : Bool) (x : Nat) (t : String) (c : Bool) (p : Option Bool)
    (g : H U) (z : Nat) (hx : x < D.doc.size) : specials (D.addListener m x t c p g) z =
      specials D z ++ if z = x then [(⟨if m then .managed t c g else .native t c g, p⟩ : PLis U)].filter isSpecial
        else [] := by
  unfold specials Page.addListener
  rw [ite_eq_left hx]
  simp only [updLs]
  split
  · rename_i e; subst e; simp only [List.filter_append]
  · simp

theorem addListener_other (D : Page U) (m : Bool) (x : Nat) (t : String) (c : Bool) (p : Option Bool)
    (g : H U) (z : Nat) (hg : ∀ y n, g.src ≠ .special y n) :
    specials (D.addListener m x t c p g) z = specials D z := by
  by_cases hx : x < D.doc.size
  · rw [addListener_specials D m x t c p g z hx]
    have : isSpecial (⟨if m then .managed t c g else .native t c g, p⟩ : PLis U) = false := by
      unfold isSpecial
      cases m with
      | false => rfl
      | true =>
        simp only [ite_true]
    simp [this]
  · unfold Page.addListener; rw [ite_eq_right hx]

/-- **No operation on the page but an event attribute of a special element changes the listeners of these
    elements** (svelte-window.event, svelte-document.event, svelte-body.event). -/
theorem pstep_specials {D : Page U} (hD : PInv D) (o : POp U) (ho : ∀ y n e, o ≠ .special y n e) (z : Nat) :
    specials (pstep D o) z = specials D z := by
  have hnew : (D.ls D.doc.size) = [] := by
    have := hD.sync D.doc.size
    rw [hD.doc.fresh (Nat.le_refl _)] at this
    exact List.map_eq_nil_iff.mp this
  have hcl : (updLs D.ls D.doc.size (fun _ => []) z).filter isSpecial = specials D z := by
    unfold updLs specials; split
    · rename_i e; rw [e, hnew]
    · rfl
  cases o with
  | create => exact hcl
  | attachShadow a c =>
    simp only [pstep]; split
    · exact hcl
    · rfl
  | insert => rfl
  | remove => rfl
  | disable => rfl
  | register t => exact register_specials D t z
  | mount r =>
    simp only [pstep]; split
    · exact listenLs_specials ..
    · rfl
  | unmount r =>
    simp only [pstep]; split
    · simp only [specials, unlistenLs]; split
      · rfl
      · rw [List.filter_filter]
        apply List.filter_congr
        intro l _
        unfold isSpecial isRootAny
        cases l.lis <;> simp
    · rfl
  | attr x n e =>
    simp only [pstep, Page.attach]; split
    · rfl
    · simp only [ite_true]; split
      · exact setDelegated_specials ..
      · exact addListener_other _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)
  | special y n e => exact absurd rfl (ho y n e)
  | spread x k v =>
    simp only [pstep, Page.applySpread]; split
    · rfl
    · split
      · exact setDelegated_specials ..
      · split
        · split
          · rfl
          · unfold Page.removeSpread; split
            · simp only [specials, updLs]; split
              · rename_i e; subst e
                rw [List.filter_filter]
                apply List.filter_congr
                intro l _
                unfold isSpecial isSpreadLis
                cases l.lis with
                | managed t c h => cases hs : h.src <;> simp [hs]
                | _ => simp
              · rfl
            · rfl
        · split
          · rfl
          · exact addListener_other _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)
  | on x t c p u => exact addListener_other _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)
  | listen x t c p u => exact addListener_other _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)

/-- No operation removes a node. -/
theorem size_le (D : Page U) (o : POp U) : D.doc.size ≤ (pstep D o).doc.size := by
  have hstep : ∀ o : Pkg12Events01.Op (H U), D.doc.size ≤ (Pkg12Events01.step D.doc o).size := by
    intro o
    unfold Pkg12Events01.step; split
    · cases o <;> simp only [Pkg12Events01.Op.run, Doc.upd, Doc.listen, Doc.register] <;> (try split) <;> simp
    · exact Nat.le_refl _
  have hreg : ∀ (d : Doc (H U)) t, (d.register t).size = d.size := by
    intro d t; unfold Doc.register; split <;> rfl
  have hdel : ∀ (D : Page U) x t g, (D.setDelegated x t g).doc.size = D.doc.size := by
    intro D x t g; unfold Page.setDelegated; split
    · simp only [Pkg12Events01.Op.run, hreg]; rfl
    · rfl
  have hadd : ∀ (D : Page U) m x t c p g, (D.addListener m x t c p g).doc.size = D.doc.size := by
    intro D m x t c p g; unfold Page.addListener; split
    · cases m <;> rfl
    · rfl
  have hatt : ∀ r x n e, (D.attach r x n e).doc.size = D.doc.size := by
    intro r x n e; unfold Page.attach; split
    · rfl
    · simp only; split
      · exact hdel ..
      · exact hadd ..
  cases o with
  | create => exact hstep .create
  | attachShadow a c =>
    simp only [pstep]; split
    · exact hstep _
    · exact Nat.le_refl _
  | insert x p => exact hstep _
  | remove x => exact hstep _
  | disable x b => exact hstep _
  | register t => exact Nat.le_of_eq (hreg _ t).symm
  | mount r =>
    simp only [pstep]; split
    · exact hstep _
    · exact Nat.le_refl _
  | unmount r =>
    simp only [pstep]; split
    · exact hstep _
    · exact Nat.le_refl _
  | attr x n e => exact Nat.le_of_eq (hatt ..).symm
  | special x n e => exact Nat.le_of_eq (hatt ..).symm
  | spread x k v =>
    simp only [pstep, Page.applySpread]; split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_of_eq (hdel ⟨D.doc, D.ls, fun y k' => if y = x ∧ k' = k then v else D.merged y k'⟩ ..).symm
      · split
        · split
          · exact Nat.le_refl _
          · unfold Page.removeSpread; split <;> exact Nat.le_refl _
        · split
          · exact Nat.le_refl _
          · exact Nat.le_of_eq (hadd ⟨D.doc, D.ls, fun y k' => if y = x ∧ k' = k then v else D.merged y k'⟩ ..).symm
  | on x t c p u => exact Nat.le_of_eq (hadd ..).symm
  | listen x t c p u => exact Nat.le_of_eq (hadd ..).symm

/-! ## The listeners of a list of handlers -/

/-- The listeners of special elements on the page are those of `hs` (sec-instantiatewindowelement). -/
structure HOK (D : Page U) (next : Nat) (hs : List Handler) : Prop where
  page : PInv D
  spec : ∀ z, specials D z = (hs.filter (·.node == z)).map Handler.lis
  nodup : (hs.map (·.cell)).Nodup
  lt : ∀ h ∈ hs, h.cell < next ∧ h.node < D.doc.size ∧ startsWithOn h.name = true

theorem HOK.other {D : Page U} {next : Nat} {hs : List Handler} (h : HOK D next hs) (o : POp U)
    (ho : ∀ y n e, o ≠ .special y n e) {next' : Nat} (hn : next ≤ next') : HOK (pstep D o) next' hs :=
  ⟨h.page.step o, fun z => (pstep_specials h.page o ho z).trans (h.spec z), h.nodup, fun g hg =>
    ⟨Nat.lt_of_lt_of_le (h.lt g hg).1 hn, Nat.lt_of_lt_of_le (h.lt g hg).2.1 (size_le D o), (h.lt g hg).2.2⟩⟩

/-- **An event attribute of a special element adds one listener to its target** (svelte-window.event,
    svelte-document.event, svelte-body.event), after those that are there. -/
theorem HOK.special {D : Page U} {next : Nat} {hs : List Handler} (h : HOK D next hs) {y : Nat} {n : String}
    (hy : y < D.doc.size) (hn : startsWithOn n = true) :
    HOK (pstep D (.special y n (.expr next))) (next + 1) (hs ++ [⟨y, n, next⟩]) := by
  have hz : ∀ z, specials (pstep D (.special y n (.expr next))) z =
      specials D z ++ if z = y then [Handler.lis ⟨y, n, next⟩] else [] := by
    intro z
    simp only [pstep, Page.attach, hn, Bool.not_true, Bool.false_eq_true, ite_false, Bool.false_and]
    rw [addListener_specials _ _ _ _ _ _ _ _ hy]
    congr 1
  refine ⟨h.page.step _, fun z => ?_, ?_, fun g hg => ?_⟩
  · rw [hz, h.spec z, List.filter_append, List.map_append]
    congr 1
    by_cases e : z = y
    · subst e; simp
    · have : ¬ y = z := fun h => e h.symm
      simp [e, this]
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨h.nodup, by simp, fun a ha b hb e => ?_⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    have := (h.lt g hg).1
    omega
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨a, b, c⟩ := h.lt g hg
      exact ⟨by omega, Nat.lt_of_lt_of_le b (size_le ..), c⟩
    · simp only [List.mem_singleton] at hg; subst hg
      exact ⟨Nat.lt_succ_self _, Nat.lt_of_lt_of_le hy (size_le ..), hn⟩

theorem isLis_special {t : String} {c : Bool} {k : Nat} {l : PLis U} (h : isLis t c k l.lis = true) :
    isSpecial l = true := by
  unfold isLis at h; unfold isSpecial
  split at h
  · rename_i u d g e
    simp only [Bool.and_eq_true] at h
    have h2 := h.2
    unfold isCellH at h2
    split at h2
    · rename_i a b _ _ e1 _; simp [e, e1]
    · cases h2
  · cases h

theorem isLis_lis (h g : Handler) : isLis (eventAttributeTarget h.name).type (eventAttributeTarget h.name).capture
    h.cell (g.lis : PLis U).lis = (g.cell == h.cell &&
      (eventAttributeTarget g.name).type == (eventAttributeTarget h.name).type &&
      (eventAttributeTarget g.name).capture == (eventAttributeTarget h.name).capture) := by
  unfold isLis Handler.lis isCellH
  simp only
  cases g.cell == h.cell <;> simp

/-- **The removal of one listener** (sec-addmanagedlistener step 3) removes exactly that listener
    (svelte-window.event.teardown, svelte-document.event.teardown, svelte-body.event.teardown). -/
theorem HOK.remove {D : Page U} {next : Nat} {hs : List Handler} (h : HOK D next hs) {g : Handler}
    (hg : g ∈ hs) : HOK (removeHandler D g) next (hs.filter fun a => a.cell != g.cell) := by
  have huniq : ∀ a ∈ hs, a.cell = g.cell → a = g := by
    intro a ha e
    have := h.nodup
    revert ha hg this
    clear h
    induction hs with
    | nil => intro hg; cases hg
    | cons b bs ih =>
      intro hg ha hn
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.mp hg with h1 | h1 <;> rcases List.mem_cons.mp ha with h2 | h2
      · rw [h1, h2]
      · exact absurd (List.mem_map.mpr ⟨a, h2, by rw [e, h1]⟩) hn.1
      · exact absurd (List.mem_map.mpr ⟨g, h1, by rw [← e, h2]⟩) hn.1
      · exact ih h1 h2 hn.2
  have hy := (h.lt g hg).2.1
  let t := eventAttributeTarget g.name
  have hD : removeHandler D g = { D with
      doc := D.doc.upd g.node fun n =>
        { n with listeners := n.listeners.filter (fun l => !isLis t.type t.capture g.cell l) }
      ls := updLs D.ls g.node (·.filter (fun l => !isLis t.type t.capture g.cell l.lis)) } := by
    unfold removeHandler; simp only [hy, ite_true, t]
  refine ⟨?_, fun z => ?_, ?_, fun a ha => ?_⟩
  · rw [hD]
    exact h.page.updListeners hy (·.filter (fun l => !isLis t.type t.capture g.cell l))
      (·.filter (fun l => !isLis t.type t.capture g.cell l.lis))
      (fun ls u => by simp [List.mem_filter, isLis]) (by simp only [List.filter_map]; rfl)
      (fun l hl => h.page.lis _ l (List.mem_filter.mp hl).1)
  · have key : ∀ as : List Handler, (∀ a ∈ as, a ∈ hs) →
        (as.map (Handler.lis (U := U))).filter (fun l => !isLis t.type t.capture g.cell l.lis) =
          (as.filter fun a => a.cell != g.cell).map Handler.lis := by
      intro as has
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro a ha
      simp only [Function.comp, t, isLis_lis]
      by_cases e : a.cell = g.cell
      · rw [huniq a (has a ha) e]; simp
      · have : (a.cell == g.cell) = false := beq_eq_false_iff_ne.mpr e
        simp only [this, Bool.false_and, bne, Bool.not_false]
    rw [hD]
    unfold specials
    simp only [updLs]
    by_cases e : z = g.node
    · subst e
      rw [ite_eq_left rfl, List.filter_filter]
      have hc : (D.ls g.node).filter (fun l => isSpecial l && !isLis t.type t.capture g.cell l.lis) =
          (specials D g.node).filter (fun l => !isLis t.type t.capture g.cell l.lis) := by
        unfold specials; rw [List.filter_filter]
        exact List.filter_congr fun l _ => Bool.and_comm ..
      rw [hc, h.spec, key _ (fun a ha => (List.mem_filter.mp ha).1), List.filter_filter, List.filter_filter]
      congr 1
      exact List.filter_congr fun a _ => Bool.and_comm ..
    · rw [ite_eq_right e]
      have := h.spec z
      unfold specials at this
      rw [this, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro a ha
      by_cases e1 : a.node = z
      · have : a.cell ≠ g.cell := fun e2 => e (by rw [← e1, huniq a ha e2])
        simp [e1, this]
      · simp [e1]
  · exact (List.filter_sublist.map _).nodup h.nodup
  · obtain ⟨a1, a2, a3⟩ := h.lt a (List.mem_filter.mp ha).1
    exact ⟨a1, by rw [hD]; exact a2, a3⟩

theorem HOK.removeAll {next : Nat} : ∀ (gs : List Handler) {D : Page U} {hs : List Handler}, HOK D next hs →
    (∀ g ∈ gs, g ∈ hs) → (gs.map (·.cell)).Nodup →
    HOK (gs.foldl removeHandler D) next (hs.filter fun a => !(gs.map (·.cell)).contains a.cell)
  | [], D, hs, h, _, _ => by
    have e : hs.filter (fun a => !(([] : List Handler).map (·.cell)).contains a.cell) = hs :=
      List.filter_eq_self.mpr fun a _ => rfl
    rw [e]; exact h
  | g :: gs, D, hs, h, hm, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    have h1 := h.remove (hm g (by simp))
    have h2 := HOK.removeAll gs h1 (fun a ha => List.mem_filter.mpr ⟨hm a (by simp [ha]), by
      simp only [bne_iff_ne]
      intro e
      exact hn.1 (List.mem_map.mpr ⟨a, ha, e⟩)⟩) hn.2
    rw [List.filter_filter] at h2
    rw [List.foldl_cons]
    refine cast (congrArg _ (List.filter_congr fun a _ => ?_)) h2
    simp only [List.map_cons, List.contains_cons, Bool.not_or]
    rw [Bool.and_comm]; rfl

/-! ## Instances -/

/-- The listeners of the instances, in the order in which they were added. -/
def World.handlers (W : World U) : List Handler := W.insts.flatMap (·.handlers)

/-- The invariant of a state. -/
structure WOK (W : World U) : Prop where
  ok : HOK W.page W.next W.handlers
  body : W.body < W.page.doc.size

theorem size2 {D : Page U} (h : PInv D) : 2 ≤ D.doc.size := h.doc.size

theorem host_lt {D : Page U} (h : PInv D) {b : Nat} (hb : b < D.doc.size) (t : Host) : t.node b < D.doc.size := by
  have := size2 h
  cases t <;> simp only [Host.node] <;> omega

theorem eventsOf_on {items : List (SpItem U)} : ∀ p ∈ eventsOf items, startsWithOn p.1 = true := by
  intro p hp
  obtain ⟨i, -, h⟩ := List.mem_filterMap.mp hp
  split at h
  · split at h
    · rename_i hn; cases h; exact hn
    · cases h
  · cases h

theorem addEvents_ok {y : Nat} : ∀ (es : List (String × HExpr U)) {W : World U} {hs : List Handler},
    HOK W.page W.next hs → y < W.page.doc.size → (∀ p ∈ es, startsWithOn p.1 = true) →
    let r := addEvents y es W
    HOK r.1.page r.1.next (hs ++ r.2) ∧ W.page.doc.size ≤ r.1.page.doc.size ∧ r.1.body = W.body ∧
      r.1.insts = W.insts ∧ r.1.vals = W.vals ∧ r.1.log = W.log
  | [], W, hs, h, _, _ => by
    exact ⟨by rw [show (addEvents y [] W).2 = [] from rfl, List.append_nil]; exact h, Nat.le_refl _, rfl, rfl, rfl, rfl⟩
  | (n, e) :: es, W, hs, h, hy, hn => by
    have h1 := h.special hy (hn (n, e) (by simp))
    have hs1 := size_le W.page (.special y n (.expr W.next))
    obtain ⟨a, b, c, d, f, g⟩ := addEvents_ok es (W := W.withCell e (.special y n)) h1 (Nat.lt_of_lt_of_le hy hs1)
      (fun p hp => hn p (by simp [hp]))
    simp only [addEvents]
    refine ⟨?_, Nat.le_trans hs1 b, c, d, f, g⟩
    simpa [List.append_assoc] using a

theorem addHosts_ok : ∀ (els : List (Host × List (SpItem U))) {W : World U} {hs : List Handler},
    HOK W.page W.next hs → W.body < W.page.doc.size →
    let r := addHosts els W
    HOK r.1.page r.1.next (hs ++ r.2.handlers) ∧ W.page.doc.size ≤ r.1.page.doc.size ∧ r.1.body = W.body ∧
      r.1.insts = W.insts ∧ r.1.vals = W.vals ∧ r.1.log = W.log
  | [], W, hs, h, _ => by
    exact ⟨by rw [show (addHosts [] W).2.handlers = [] from rfl, List.append_nil]; exact h, Nat.le_refl _, rfl, rfl, rfl, rfl⟩
  | (t, items) :: els, W, hs, h, hb => by
    obtain ⟨a, b, c, d, f, g⟩ := addEvents_ok (eventsOf items) h (host_lt h.page hb t) eventsOf_on
    obtain ⟨a', b', c', d', f', g'⟩ := addHosts_ok els a (by rw [c]; exact Nat.lt_of_lt_of_le hb b)
    simp only [addHosts]
    refine ⟨?_, Nat.le_trans b b', c'.trans c, d'.trans d, f'.trans f, g'.trans g⟩
    simpa [List.append_assoc] using a'

theorem travE_length (f : EffStep U) (i : Nat) : ∀ (es : List (DirEff U)) (j : Nat) (v : Nat → JS U),
    (travE f i j es v).1.length = es.length
  | [], _, _ => rfl
  | e :: es, j, v => by simp [travE, travE_length f i es]

theorem travI_handlers (f : EffStep U) : ∀ (Is : List (Inst U)) (i : Nat) (v : Nat → JS U),
    (travI f i Is v).1.map (·.handlers) = Is.map (·.handlers)
  | [], _, _ => rfl
  | I :: Is, i, v => by simp [travI, travI_handlers f Is]

theorem flush_handlers [DecidableEq U] (ret : U → List (JS U) → Option U) (W : World U) :
    (W.flush ret).insts.map (·.handlers) = W.insts.map (·.handlers) := by
  simp [World.flush, travI_handlers]

theorem handlers_eq {W W' : World U} (h : W'.insts.map (·.handlers) = W.insts.map (·.handlers)) :
    W'.handlers = W.handlers := by
  unfold World.handlers
  rw [List.flatMap_def, List.flatMap_def, h]

/-- What is left of the handlers when the instance `i` is destroyed: those of the other instances. -/
theorem set_handlers {Is : List (Inst U)} {i : Nat} {I : Inst U} (hi : Is[i]? = some I)
    (hn : ((Is.flatMap (·.handlers)).map (·.cell)).Nodup) :
    (Is.flatMap (·.handlers)).filter (fun a => !(I.handlers.map (·.cell)).contains a.cell) =
      (Is.set i {}).flatMap (·.handlers) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  have hsplit : Is = Is.take i ++ Is[i] :: Is.drop (i + 1) := by simp
  have hset : Is.set i {} = Is.take i ++ ({} : Inst U) :: Is.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left hlt]
  rw [hset]
  generalize Is[i] = I at hsplit ⊢
  generalize Is.take i = A at hsplit ⊢
  generalize Is.drop (i + 1) = B at hsplit ⊢
  subst hsplit
  simp only [List.flatMap_append, List.flatMap_cons, List.map_append] at hn ⊢
  rw [List.nodup_append] at hn
  obtain ⟨-, h2, h3⟩ := hn
  rw [List.nodup_append] at h2
  obtain ⟨-, -, h4⟩ := h2
  rw [List.filter_append, List.filter_append]
  have e1 : ∀ l : List Handler, (∀ a ∈ l, a.cell ∉ I.handlers.map (·.cell)) →
      l.filter (fun a => !(I.handlers.map (·.cell)).contains a.cell) = l := by
    intro l hl
    rw [List.filter_eq_self]
    intro a ha
    simpa using hl a ha
  rw [e1 (A.flatMap (·.handlers)) (fun a ha hm =>
      h3 _ (List.mem_map_of_mem ha) _ (List.mem_append_left _ hm) rfl),
    e1 (B.flatMap (·.handlers)) (fun a ha hm => h4 _ hm _ (List.mem_map_of_mem ha) rfl)]
  have : I.handlers.filter (fun a => !(I.handlers.map (·.cell)).contains a.cell) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.contains_iff_mem]
    exact List.mem_map_of_mem ha
  rw [this]

theorem mem_handlers {W : World U} {i : Nat} {I : Inst U} (hi : W.insts[i]? = some I) {h : Handler}
    (hh : h ∈ I.handlers) : h ∈ W.handlers :=
  List.mem_flatMap.mpr ⟨I, List.mem_of_getElem? hi, hh⟩

theorem inst_nodup {W : World U} (h : WOK W) {i : Nat} {I : Inst U} (hi : W.insts[i]? = some I) :
    (I.handlers.map (·.cell)).Nodup := by
  refine List.Sublist.nodup (List.Sublist.map _ ?_) h.ok.nodup
  obtain ⟨A, B, e⟩ := List.append_of_mem (List.mem_of_getElem? hi)
  unfold World.handlers
  rw [e, List.flatMap_append, List.flatMap_cons]
  exact (List.sublist_append_left ..).trans (List.sublist_append_right ..)

variable [DecidableEq U] (ret : U → List (JS U) → Option U)

omit [DecidableEq U] in
theorem WOK.init : WOK (World.init : World U) :=
  ⟨⟨PInv.init, fun _ => rfl, by simp [World.handlers, World.init], by simp [World.handlers, World.init]⟩,
    by simp [World.init, Page.init, Doc.init]⟩

theorem WOK.step {W : World U} (h : WOK W) (o : Op U) : WOK (step ret W o) := by
  cases o with
  | page o =>
    have hgen : ∀ o : POp U, (∀ y n e, o ≠ .special y n e) → WOK { W with page := pstep W.page o } :=
      fun o ho => ⟨h.ok.other o ho (Nat.le_refl _), Nat.lt_of_lt_of_le h.body (size_le ..)⟩
    cases o with
    | special => exact h
    | attr x n e =>
      exact ⟨h.ok.other (.attr x n (.expr W.next)) (fun _ _ _ h => by cases h) (Nat.le_succ _),
        Nat.lt_of_lt_of_le h.body (size_le ..)⟩
    | _ => exact hgen _ (fun _ _ _ h => by cases h)
  | body x =>
    simp only [Pkg16SpecialElements04.step]; split
    · rename_i hx; exact ⟨h.ok, hx.2⟩
    · exact h
  | set x v => exact ⟨h.ok, h.body⟩
  | mount els =>
    obtain ⟨a, b, c, d, -⟩ := addHosts_ok els h.ok h.body
    refine ⟨?_, by simp only [Pkg16SpecialElements04.step, World.mount, c]; exact Nat.lt_of_lt_of_le h.body b⟩
    show HOK _ _ ((addHosts els W).1.insts ++ [(addHosts els W).2] |>.flatMap (·.handlers))
    rw [d, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact a
  | flush =>
    refine ⟨?_, h.body⟩
    show HOK W.page W.next (W.flush ret).handlers
    rw [handlers_eq (flush_handlers ret W)]; exact h.ok
  | destroy i =>
    simp only [Pkg16SpecialElements04.step, World.destroy]
    split
    · rename_i I hi
      have hr := HOK.removeAll I.handlers h.ok (fun g hg => mem_handlers hi hg) (inst_nodup h hi)
      have hsz : ∀ (gs : List Handler) (D : Page U), (gs.foldl removeHandler D).doc.size = D.doc.size := by
        intro gs
        induction gs with
        | nil => exact fun _ => rfl
        | cons g gs ih =>
          intro D; rw [List.foldl_cons, ih]; unfold removeHandler; simp only; split <;> rfl
      refine ⟨?_, by simp only [hsz]; exact h.body⟩
      show HOK _ _ ((W.insts.set i {}).flatMap (·.handlers))
      rw [← set_handlers hi h.ok.nodup]; exact hr
    · exact h

theorem steps_ok {W : World U} (h : WOK W) (os : List (Op U)) : WOK (steps ret W os) := by
  unfold steps
  induction os generalizing W with
  | nil => exact h
  | cons o os ih => exact ih (h.step ret o)

theorem reach_ok {W : World U} (h : Reach ret W) : WOK W := by
  obtain ⟨os, rfl⟩ := h; exact steps_ok ret WOK.init os

theorem Reach.steps {W : World U} (h : Reach ret W) (os : List (Op U)) : Reach ret (steps ret W os) := by
  obtain ⟨os0, rfl⟩ := h
  exact ⟨os0 ++ os, by simp [Pkg16SpecialElements04.steps, List.foldl_append]⟩

end SvelteRender.Pkg16SpecialElements04
