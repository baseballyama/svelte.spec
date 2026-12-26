/-
  Annex D.6 (SvelteRender), work package 09-control-flow-07: the content of a branch during a flush.

  * `updS_sel`, `updS_out`, `updS_drop`: the selected branch is updated, another one with outros stays as it
    is, and another one without outros is destroyed (steps 2 and 4 of sec-updatebranchslot);
  * `parts`: the parts that a content owns (nodes, attributes, effects, component instances, and its nested
    blocks as a whole; the branches of a nested block are contents of their own);
  * `kept`: the parts of an updated content are the same as before, and exactly those are updated that read a
    signal that has changed;
  * `mount_deep`: what a mount does for each component and effect in it, at any depth.
-/
import SvelteRender.Pkg09ControlFlow07Steps

namespace SvelteRender.Pkg09ControlFlow07

open SvelteRender.Pkg09ControlFlow05 (JV toBool sameValueZero strictEq typeOf)

variable (σ : Store) (pol : Nat → Nat → Bool)

/-! ## The branches of a slot in a traversal -/

/-- The branch that `updS` updates: the selected one, or, without a run of the block, one that is not
    outroing. -/
def Br.sel (sel : Option Nat) (x : Br) : Bool := sel.elim (!x.out) (· == x.b)

/-- The selected branch is updated, with the same identity and key. -/
theorem updS_sel (sel : Option Nat) (x : Br) (hx : x.sel sel = true) : ∀ (s : Slot) (n : Nat), (idsS s).Nodup →
    (∀ y ∈ idsS s, y < n) → x ∈ s.list → ∃ n1, n ≤ n1 ∧ ⟨x.b, x.k, false, (upd σ pol x.c n1).i⟩ ∈ (updS σ pol sel s n).s.list ∧
      (∀ ev ∈ (updS σ pol sel s n).tears, ev.id ∉ ids x.c) ∧ Within (ids x.c) (upd σ pol x.c n1).log (updS σ pol sel s n).log
  | .nil, n => fun _ _ h => by simp [Slot.list] at h
  | .cons b k o c r, n => fun h hn hm => by
    simp only [idsS, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    have hd := List.nodup_append.1 h.2
    have hnc := fun x hx => hn.2 x (List.mem_append_left _ hx)
    have hnr := fun x hx => hn.2 x (List.mem_append_right _ hx)
    simp only [Slot.list, List.mem_cons] at hm
    simp only [updS]
    split
    · have h1 := upd_ids σ pol c n hd.1 hnc
      have hnr' : ∀ x ∈ idsS r, x < (upd σ pol c n).n := fun x hx => Nat.lt_of_lt_of_le (hnr x hx) h1.le
      have h2 := updS_ids σ pol r sel (upd σ pol c n).n hd.2.1 hnr'
      rcases hm with rfl | hm
      · refine ⟨n, Nat.le_refl n, by simp [Slot.list], fun ev he hx' => ?_, (Within.refl _ _).left fun ev he hx' => ?_⟩
        · exact (OldNew.ne hd.2.2 hn.2 h1.le (.inl hx') (h2.log ev (List.mem_append_left _ he))) rfl
        · exact (OldNew.ne hd.2.2 hn.2 h1.le (.inl hx') (h2.log ev (List.mem_append_right _ he))) rfl
      · obtain ⟨n1, a, b, c', d⟩ := updS_sel sel x hx r _ hd.2.1 hnr' hm
        exact ⟨n1, Nat.le_trans h1.le a, by simp only [Slot.list, List.mem_cons]; exact .inr b, c', d.right fun ev he hx' =>
          (OldNew.ne (n2 := 0) hd.2.2 hn.2 h1.le (h1.log ev he) (.inl ((list_ids r x hm).2 _ hx'))) rfl⟩
    · next hs =>
      rcases hm with rfl | hm
      · exact absurd hx hs
      · obtain ⟨n1, a, b, c', d⟩ := updS_sel sel x hx r n hd.2.1 hnr hm
        split
        · exact ⟨n1, a, by simp only [Slot.list, List.mem_cons]; exact .inr b, c', d⟩
        · split
          · exact ⟨n1, a, by simp only [Slot.list, List.mem_cons]; exact .inr b, c', d⟩
          · refine ⟨n1, a, b, fun ev he hx' => ?_, d⟩
            rcases List.mem_append.1 he with he | he
            · exact hd.2.2 _ (tears_ids c ev he) _ ((list_ids r x hm).2 _ hx') rfl
            · exact c' ev he hx'

/-- A branch that is not selected and has outros, or is outroing already, stays as it is: nothing in it is
    updated or destroyed. -/
theorem updS_out (sel : Option Nat) (x : Br) (hx : x.sel sel = false) (ho : (x.out || hasOut x.c) = true) :
    ∀ (s : Slot) (n : Nat), (idsS s).Nodup → (∀ y ∈ idsS s, y < n) → x ∈ s.list →
      ⟨x.b, x.k, true, x.c⟩ ∈ (updS σ pol sel s n).s.list ∧
      ∀ ev ∈ (updS σ pol sel s n).tears ++ (updS σ pol sel s n).log, ev.id ∉ ids x.c
  | .nil, n => fun _ _ h => by simp [Slot.list] at h
  | .cons b k o c r, n => fun h hn hm => by
    simp only [idsS, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    have hd := List.nodup_append.1 h.2
    have hnc := fun x hx => hn.2 x (List.mem_append_left _ hx)
    have hnr := fun x hx => hn.2 x (List.mem_append_right _ hx)
    simp only [Slot.list, List.mem_cons] at hm
    simp only [updS]
    split
    · next hs =>
      have h1 := upd_ids σ pol c n hd.1 hnc
      have hnr' : ∀ x ∈ idsS r, x < (upd σ pol c n).n := fun x hx => Nat.lt_of_lt_of_le (hnr x hx) h1.le
      rcases hm with rfl | hm
      · rw [show Br.sel sel ⟨b, k, o, c⟩ = _ from rfl] at hx
        simp only [Br.sel] at hx; rw [hx] at hs; cases hs
      · obtain ⟨a, d⟩ := updS_out sel x hx ho r _ hd.2.1 hnr' hm
        refine ⟨by simp only [Slot.list, List.mem_cons]; exact .inr a, fun ev he hx' => ?_⟩
        simp only [List.mem_append] at he d
        rcases he with he | he | he
        · exact d ev (.inl he) hx'
        · exact (OldNew.ne (n2 := 0) hd.2.2 hn.2 h1.le (h1.log ev he) (.inl ((list_ids r x hm).2 _ hx'))) rfl
        · exact d ev (.inr he) hx'
    · have h2 := updS_ids σ pol r sel n hd.2.1 hnr
      have self : x = ⟨b, k, o, c⟩ → ∀ ev ∈ (updS σ pol sel r n).tears ++ (updS σ pol sel r n).log, ev.id ∉ ids x.c := by
        rintro rfl ev he hx'
        exact (OldNew.ne hd.2.2 hn.2 (Nat.le_refl n) (.inl hx') (h2.log ev he)) rfl
      split
      · rcases hm with rfl | hm
        · exact ⟨by simp [Slot.list], self rfl⟩
        · obtain ⟨a, d⟩ := updS_out sel x hx ho r n hd.2.1 hnr hm
          exact ⟨by simp only [Slot.list, List.mem_cons]; exact .inr a, d⟩
      · next ho' =>
        split
        · rcases hm with rfl | hm
          · exact ⟨by simp [Slot.list], self rfl⟩
          · obtain ⟨a, d⟩ := updS_out sel x hx ho r n hd.2.1 hnr hm
            exact ⟨by simp only [Slot.list, List.mem_cons]; exact .inr a, d⟩
        · next hq =>
          rcases hm with rfl | hm
          · simp only [Bool.or_eq_true] at ho; exact absurd ho (not_or.2 ⟨ho', hq⟩)
          · obtain ⟨a, d⟩ := updS_out sel x hx ho r n hd.2.1 hnr hm
            refine ⟨a, fun ev he hx' => ?_⟩
            simp only [List.append_assoc, List.mem_append] at he d
            rcases he with he | he
            · exact hd.2.2 _ (tears_ids c ev he) _ ((list_ids r x hm).2 _ hx') rfl
            · exact d ev he hx'

/-- A branch that is not selected and has no outros is destroyed: its teardowns run, and nothing of it is in
    the slot any more. -/
theorem updS_drop (sel : Option Nat) (x : Br) (hx : x.sel sel = false) (ho : (x.out || hasOut x.c) = false) :
    ∀ (s : Slot) (n : Nat), (idsS s).Nodup → (∀ y ∈ idsS s, y < n) → x ∈ s.list →
      (∀ y ∈ x.b :: ids x.c, y ∉ idsS (updS σ pol sel s n).s) ∧ Within (ids x.c) (tears x.c) (updS σ pol sel s n).tears ∧
      ∀ ev ∈ (updS σ pol sel s n).log, ev.id ∉ ids x.c
  | .nil, n => fun _ _ h => by simp [Slot.list] at h
  | .cons b k o c r, n => fun h hn hm => by
    simp only [idsS, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    have hd := List.nodup_append.1 h.2
    have hnc := fun x hx => hn.2 x (List.mem_append_left _ hx)
    have hnr := fun x hx => hn.2 x (List.mem_append_right _ hx)
    simp only [Slot.list, List.mem_cons] at hm
    -- the identities of a branch in the rest are neither `b` nor in `c`
    have rest : x ∈ r.list → ∀ y ∈ x.b :: ids x.c, y ∈ idsS r := fun hm y hy =>
      (List.mem_cons.1 hy).elim (fun e => e ▸ (list_ids r x hm).1) (fun hy => (list_ids r x hm).2 y hy)
    simp only [updS]
    split
    · next hs =>
      have h1 := upd_ids σ pol c n hd.1 hnc
      have hnr' : ∀ x ∈ idsS r, x < (upd σ pol c n).n := fun x hx => Nat.lt_of_lt_of_le (hnr x hx) h1.le
      rcases hm with rfl | hm
      · simp only [Br.sel] at hx; rw [hx] at hs; cases hs
      · obtain ⟨a, d, e⟩ := updS_drop sel x hx ho r _ hd.2.1 hnr' hm
        refine ⟨fun y hy hi => ?_, d, fun ev he hx' => ?_⟩
        · have hr := rest hm y hy
          simp only [idsS, List.mem_cons, List.mem_append] at hi
          rcases hi with rfl | hi | hi
          · exact h.1 (List.mem_append_right _ hr)
          · exact (OldNew.ne (n2 := 0) hd.2.2 hn.2 h1.le (h1.mem _ hi) (.inl hr)) rfl
          · exact a y hy hi
        · rcases List.mem_append.1 he with he | he
          · exact (OldNew.ne (n2 := 0) hd.2.2 hn.2 h1.le (h1.log ev he) (.inl ((list_ids r x hm).2 _ hx'))) rfl
          · exact e ev he hx'
    · have h2 := updS_ids σ pol r sel n hd.2.1 hnr
      have go : x ∈ r.list → (∀ y ∈ x.b :: ids x.c, y ∉ idsS (.cons b k true c (updS σ pol sel r n).s)) ∧
          Within (ids x.c) (tears x.c) (updS σ pol sel r n).tears ∧ ∀ ev ∈ (updS σ pol sel r n).log, ev.id ∉ ids x.c := by
        intro hm
        obtain ⟨a, d, e⟩ := updS_drop sel x hx ho r n hd.2.1 hnr hm
        refine ⟨fun y hy hi => ?_, d, e⟩
        have hr := rest hm y hy
        simp only [idsS, List.mem_cons, List.mem_append] at hi
        rcases hi with rfl | hi | hi
        · exact h.1 (List.mem_append_right _ hr)
        · exact hd.2.2 _ hi _ hr rfl
        · exact a y hy hi
      split
      · next ho' =>
        rcases hm with rfl | hm
        · simp [ho'] at ho
        · exact go hm
      · split
        · next hq =>
          rcases hm with rfl | hm
          · simp [hq] at ho
          · exact go hm
        · rcases hm with rfl | hm
          · refine ⟨fun y hy hi => ?_, (Within.refl _ _).left fun ev he hx' => ?_, fun ev he hx' => ?_⟩
            · rcases List.mem_cons.1 hy with rfl | hy
              · rcases h2.mem _ hi with hi | hi
                · exact h.1 (List.mem_append_right _ hi)
                · have := hn.1; omega
              · exact (OldNew.ne hd.2.2 hn.2 (Nat.le_refl n) (.inl hy) (h2.mem _ hi)) rfl
            · exact (OldNew.ne hd.2.2 hn.2 (Nat.le_refl n) (.inl hx') (h2.log ev (List.mem_append_left _ he))) rfl
            · exact (OldNew.ne hd.2.2 hn.2 (Nat.le_refl n) (.inl hx') (h2.log ev (List.mem_append_right _ he))) rfl
          · obtain ⟨a, d, e⟩ := updS_drop sel x hx ho r n hd.2.1 hnr hm
            exact ⟨a, d.right fun ev he hx' => hd.2.2 _ (tears_ids c ev he) _ ((list_ids r x hm).2 _ hx') rfl, e⟩

/-- The user effects of a branch that is not outroing; an outroing one stays as it is. -/
theorem postS_br (x : Br) : ∀ (s : Slot), (idsS s).Nodup → x ∈ s.list →
    (x.out = false → ⟨x.b, x.k, false, (post σ x.c).1⟩ ∈ (postS σ s).1.list ∧ Within (ids x.c) (post σ x.c).2 (postS σ s).2) ∧
    (x.out = true → x ∈ (postS σ s).1.list ∧ ∀ ev ∈ (postS σ s).2, ev.id ∉ ids x.c)
  | .nil => fun _ h => by simp [Slot.list] at h
  | .cons b k o c r => fun h hm => by
    simp only [idsS, List.nodup_cons] at h
    have hd := List.nodup_append.1 h.2
    simp only [Slot.list, List.mem_cons] at hm
    rcases hm with rfl | hm
    · refine ⟨fun ho => ?_, fun ho => ?_⟩
      · dsimp only at ho; subst ho
        simp only [postS, Bool.false_eq_true, ite_false, Slot.list, List.mem_cons, true_or, true_and]
        exact (Within.refl _ _).left fun ev he hx => hd.2.2 _ hx _ ((postS_ids σ r).2 ev he) rfl
      · dsimp only at ho; subst ho
        simp only [postS, ite_true, Slot.list, List.mem_cons, true_or, true_and]
        exact fun ev he hx => hd.2.2 _ hx _ ((postS_ids σ r).2 ev he) rfl
    · have ih := postS_br x r hd.2.1 hm
      have hc : ∀ ev ∈ (post σ c).2, ev.id ∉ ids x.c := fun ev he hx =>
        hd.2.2 _ ((post_ids σ c).2 ev he) _ ((list_ids r x hm).2 _ hx) rfl
      cases o with
      | true =>
        simp only [postS, ite_true, Slot.list, List.mem_cons]
        exact ⟨fun ho => ⟨.inr (ih.1 ho).1, (ih.1 ho).2⟩, fun ho => ⟨.inr (ih.2 ho).1, (ih.2 ho).2⟩⟩
      | false =>
        simp only [postS, Bool.false_eq_true, ite_false, Slot.list, List.mem_cons]
        exact ⟨fun ho => ⟨.inr (ih.1 ho).1, (ih.1 ho).2.right hc⟩, fun ho => ⟨.inr (ih.2 ho).1, fun ev he =>
          (List.mem_append.1 he).elim (hc ev) ((ih.2 ho).2 ev)⟩⟩

/-! ## The parts of a content -/

/-- A part of a content: a text node or attribute, the begin and the end of an element, an effect, a component
    instance, or a nested block. -/
inductive Node where
  | dom (id : Nat) (attr : Option String) (e : Ex) (m : Memo)
  | elem (id : Nat) (tag : String)
  | close (id : Nat)
  | eff (id : Nat) (pre : Bool) (name : String) (e : Ex) (m : Option Memo)
  | comp (id : Nat) (name : String) (v : JV)
  | blk (id : Nat) (s : Src)

/-- The parts that a content owns, in tree order. The branches of a nested block are contents of their own, for
    which the requirements on blocks apply by themselves. -/
def parts : Inst → List Node
  | .nil => []
  | .seq a b => parts a ++ parts b
  | .dom id a e m => [.dom id a e m]
  | .elem id t _ k => .elem id t :: (parts k ++ [.close id])
  | .eff id p nm e m => [.eff id p nm e m]
  | .comp id nm v b => .comp id nm v :: parts b
  | .block id s _ _ _ _ => [.blk id s]

def Node.id : Node → Nat
  | .dom id _ _ _ | .elem id _ | .close id | .eff id _ _ _ _ | .comp id _ _ | .blk id _ => id

/-- What a part is, without the last evaluation. -/
def Node.shape : Node → Node
  | .dom id a e _ => .dom id a e ⟨.undef, []⟩
  | .eff id p nm e _ => .eff id p nm e none
  | x => x

/-- A part after a flush with the signals `σ`: evaluated again if what it read has changed; an `$effect` that has
    not run has run. -/
def Node.next (σ : Store) : Node → Node
  | .dom id a e m => .dom id a e (if m.stale σ then e.run σ else m)
  | .eff id p nm e (some m) => .eff id p nm e (some (if m.stale σ then e.run σ else m))
  | .eff id false nm e none => .eff id false nm e (some (e.run σ))
  | x => x

/-- The events of a flush about a part: one update, or one teardown and one run, if what it read has changed; the
    first run of an `$effect`; nothing otherwise. -/
def Node.events (σ : Store) : Node → List Ev
  | .dom id _ e m => if m.stale σ then [.write id (e.run σ)] else []
  | .eff id _ nm e (some m) => if m.stale σ then [.tear id nm, .run id nm (e.run σ)] else []
  | .eff id false nm e none => [.run id nm (e.run σ)]
  | _ => []

/-- The part is a nested block, whose events are its own (if.test-order, if.test-reevaluation). -/
def Node.isBlk : Node → Bool
  | .blk _ _ => true
  | _ => false

/-- The value of a part is the one that its expression has now. -/
def Node.current (σ : Store) : Node → Prop
  | .dom _ _ e m => m = e.run σ
  | .eff _ _ _ e m => ∀ m', m = some m' → m' = e.run σ
  | _ => True

theorem Node.next_shape (x : Node) : (x.next σ).shape = x.shape := by
  cases x with
  | eff id p nm e m => cases m <;> cases p <;> rfl
  | _ => rfl

theorem parts_ids : ∀ (i : Inst), ∀ p ∈ parts i, p.id ∈ ids i
  | .nil => by simp [parts]
  | .seq a b => by
    intro p h; simp only [parts, ids, List.mem_append] at h ⊢; exact h.imp (parts_ids a p) (parts_ids b p)
  | .dom .. => by simp [parts, ids, Node.id]
  | .elem id _ _ k => by
    intro p h
    simp only [parts, ids, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h ⊢
    rcases h with rfl | h | rfl
    · exact .inl rfl
    · exact .inr (parts_ids k p h)
    · exact .inl rfl
  | .eff .. => by simp [parts, ids, Node.id]
  | .comp id _ _ b => by
    intro p h
    simp only [parts, ids, List.mem_cons] at h ⊢
    exact h.imp (fun h => by rw [h]; rfl) (parts_ids b p)
  | .block .. => by simp [parts, ids, Node.id]

/-- The effect of the traversal on a part: text nodes, attributes and `$effect.pre`. -/
def Node.trav (σ : Store) : Node → Node
  | .eff id false nm e m => .eff id false nm e m
  | x => x.next σ

/-- The effect of the user effects on a part. -/
def Node.user (σ : Store) : Node → Node
  | .eff id false nm e m => (Node.eff id false nm e m).next σ
  | x => x

def Node.travE (σ : Store) : Node → List Ev
  | .eff _ false _ _ _ => []
  | x => x.events σ

def Node.userE (σ : Store) : Node → List Ev
  | .eff id false nm e m => (Node.eff id false nm e m).events σ
  | _ => []

theorem Node.next_eq (x : Node) : (x.trav σ).user σ = x.next σ := by
  cases x with
  | eff id p nm e m => cases p <;> cases m <;> rfl
  | _ => rfl

theorem Node.events_eq (x : Node) : x.travE σ ++ (x.trav σ).userE σ = x.events σ := by
  cases x with
  | eff id p nm e m => cases p <;> cases m <;> simp [Node.travE, Node.trav, Node.userE, Node.next, Node.events]
  | _ => simp [Node.travE, Node.trav, Node.userE, Node.next, Node.events]

theorem Node.trav_id (x : Node) : (x.trav σ).id = x.id := by
  cases x with
  | eff id p nm e m => cases p <;> cases m <;> rfl
  | _ => rfl

theorem Node.trav_blk (x : Node) : (x.trav σ).isBlk = x.isBlk := by
  cases x with
  | eff id p nm e m => cases p <;> cases m <;> rfl
  | _ => rfl

theorem parts_upd : ∀ (i : Inst) (n : Nat), parts (upd σ pol i n).i = (parts i).map (Node.trav σ)
  | .nil, n => rfl
  | .seq a b, n => by simp only [upd, parts, List.map_append, parts_upd a n, parts_upd b _]
  | .dom id a e m, n => by simp only [upd]; split <;> simp_all [parts, Node.trav, Node.next]
  | .elem id t o k, n => by simp [upd, parts, parts_upd k n, Node.trav, Node.next]
  | .eff id p nm e m, n => by
    cases p <;> cases m <;> simp only [upd]
    · rfl
    · rfl
    · rfl
    · split <;> simp_all [parts, Node.trav, Node.next]
  | .comp id nm v b, n => by simp [upd, parts, parts_upd b n, Node.trav, Node.next]
  | .block id s has frag ms slot, n => by
    simp only [upd]
    split
    · split
      · rfl
      · split <;> rfl
    · rfl

theorem parts_post : ∀ (i : Inst), parts (post σ i).1 = (parts i).map (Node.user σ)
  | .nil => rfl
  | .seq a b => by simp only [post, parts, List.map_append, parts_post a, parts_post b]
  | .dom id a e m => rfl
  | .elem id t o k => by simp [post, parts, parts_post k, Node.user]
  | .eff id p nm e m => by
    cases p <;> cases m <;> simp only [post]
    · rfl
    · split <;> simp_all [parts, Node.user, Node.next]
    · rfl
    · rfl
  | .comp id nm v b => by simp [post, parts, parts_post b, Node.user]
  | .block id s has frag ms slot => rfl

theorem about_upd : ∀ (i : Inst) (n : Nat), (ids i).Nodup → (∀ x ∈ ids i, x < n) →
    ∀ p ∈ parts i, p.isBlk = false → about p.id (upd σ pol i n).log = p.travE σ
  | .nil, n => fun _ _ p h => by simp [parts] at h
  | .seq a b, n => fun h hn p hp hb => by
    simp only [ids] at h hn
    have hd := List.nodup_append.1 h
    have hna := fun x hx => hn x (List.mem_append_left _ hx)
    have ha := upd_ids σ pol a n hd.1 hna
    have hnb : ∀ x ∈ ids b, x < (upd σ pol a n).n := fun x hx => Nat.lt_of_lt_of_le (hn x (List.mem_append_right _ hx)) ha.le
    have hb' := upd_ids σ pol b (upd σ pol a n).n hd.2.1 hnb
    simp only [parts, List.mem_append] at hp
    simp only [upd, about_append]
    rcases hp with hp | hp
    · rw [about_upd a n hd.1 hna p hp hb, about_nil fun ev he e =>
        (OldNew.ne hd.2.2 hn ha.le (.inl (parts_ids a p hp)) (hb'.log ev he)) e.symm, List.append_nil]
    · rw [about_upd b _ hd.2.1 hnb p hp hb, about_nil fun ev he e =>
        (OldNew.ne (n2 := 0) hd.2.2 hn ha.le (ha.log ev he) (.inl (parts_ids b p hp))) e, List.nil_append]
  | .dom id a e m, n => fun _ _ p hp _ => by
    simp only [parts, List.mem_singleton] at hp; subst hp
    simp only [upd]
    split <;> simp_all [about, Node.travE, Node.events, Node.id, Ev.id]
  | .elem id t o k, n => fun h hn p hp hb => by
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    have hk := upd_ids σ pol k n h.2 hn.2
    have : about id (upd σ pol k n).log = [] := about_nil fun ev he e => by
      rcases hk.log ev he with hx | hx
      · exact h.1 (e ▸ hx)
      · have := hn.1; omega
    simp only [parts, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp | rfl
    · exact this
    · exact about_upd k n h.2 hn.2 p hp hb
    · exact this
  | .eff id p nm e m, n => fun _ _ q hp _ => by
    simp only [parts, List.mem_singleton] at hp; subst hp
    cases p <;> cases m <;> simp only [upd]
    · simp [about, Node.travE]
    · simp [about, Node.travE]
    · simp [about, Node.travE, Node.events]
    · split <;> simp_all [about, Node.travE, Node.events, Node.id, Ev.id]
  | .comp id nm v b, n => fun h hn p hp hb => by
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    have hk := upd_ids σ pol b n h.2 hn.2
    simp only [parts, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact about_nil fun ev he e => by
        have e : ev.id = id := e
        rcases hk.log ev he with hx | hx
        · exact h.1 (e ▸ hx)
        · have := hn.1; omega
    · exact about_upd b n h.2 hn.2 p hp hb
  | .block .., n => fun _ _ p hp hb => by
    simp only [parts, List.mem_singleton] at hp; subst hp; cases hb

theorem about_post : ∀ (i : Inst), (ids i).Nodup →
    ∀ p ∈ parts i, p.isBlk = false → about p.id (post σ i).2 = p.userE σ
  | .nil => fun _ p h => by simp [parts] at h
  | .seq a b => fun h p hp hb => by
    have hd := List.nodup_append.1 h
    simp only [parts, List.mem_append] at hp
    simp only [post, about_append]
    rcases hp with hp | hp
    · rw [about_post a hd.1 p hp hb, about_nil fun ev he e => hd.2.2 _ (parts_ids a p hp) _ ((post_ids σ b).2 ev he) e.symm,
        List.append_nil]
    · rw [about_post b hd.2.1 p hp hb, about_nil fun ev he e => hd.2.2 _ ((post_ids σ a).2 ev he) _ (parts_ids b p hp) e,
        List.nil_append]
  | .dom id a e m => fun _ p hp _ => by
    simp only [parts, List.mem_singleton] at hp; subst hp; rfl
  | .elem id t o k => fun h p hp hb => by
    simp only [ids, List.nodup_cons] at h
    have : about id (post σ k).2 = [] := about_nil fun ev he e => h.1 (e ▸ (post_ids σ k).2 ev he)
    simp only [parts, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp | rfl
    · exact this
    · exact about_post k h.2 p hp hb
    · exact this
  | .eff id p nm e m => fun _ q hp _ => by
    simp only [parts, List.mem_singleton] at hp; subst hp
    cases p <;> cases m <;> simp only [post]
    · simp [about, Node.userE, Node.events, Node.id, Ev.id]
    · split <;> simp_all [about, Node.userE, Node.events, Node.id, Ev.id]
    · simp [about, Node.userE]
    · simp [about, Node.userE]
  | .comp id nm v b => fun h p hp hb => by
    simp only [ids, List.nodup_cons] at h
    simp only [parts, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact about_nil fun ev he e => h.1 (by have e : ev.id = id := e; exact e ▸ (post_ids σ b).2 ev he)
    · exact about_post b h.2 p hp hb
  | .block .. => fun _ p hp hb => by
    simp only [parts, List.mem_singleton] at hp; subst hp; cases hb

/-- **What a flush does with a content that is kept** (if.update.same-branch, key.same): `c'` has the same
    parts as `c` (the same nodes in the same tree, the same effects, component instances and nested blocks);
    the events `l` of the flush about a part are one update if a signal that it read has changed, and none
    otherwise; and the value of every part is then the one of its expression. -/
structure Kept (σ : Store) (c c' : Inst) (l : List Ev) : Prop where
  same : (parts c').map Node.shape = (parts c).map Node.shape
  next : parts c' = (parts c).map (Node.next σ)
  events : ∀ p ∈ parts c, p.isBlk = false → about p.id l = p.events σ
  current : ∀ p ∈ parts c', p.current σ

/-- The evaluations of the parts of a content are among those that it keeps. -/
theorem parts_mems : ∀ (i : Inst), (∀ id a e m, Node.dom id a e m ∈ parts i → (e, m) ∈ mems i) ∧
    ∀ id p nm e m, Node.eff id p nm e (some m) ∈ parts i → (e, m) ∈ mems i
  | .nil => by simp [parts]
  | .seq a b => by
    have ha := parts_mems a; have hb := parts_mems b
    simp only [parts, mems, List.mem_append]
    exact ⟨fun id x e m h => h.imp (ha.1 id x e m) (hb.1 id x e m), fun id p nm e m h => h.imp (ha.2 id p nm e m) (hb.2 id p nm e m)⟩
  | .dom .. => by simp [parts, mems]
  | .elem _ _ _ k => by simpa [parts, mems] using parts_mems k
  | .eff .. => by
    simp only [parts, mems, List.mem_singleton, Node.eff.injEq, reduceCtorEq, false_implies, implies_true, true_and]
    rintro _ _ _ _ _ ⟨_, _, _, rfl, rfl⟩; simp
  | .comp _ _ _ b => by simpa [parts, mems] using parts_mems b
  | .block .. => by simp [parts]

theorem kept {c : Inst} {n : Nat} {l : List Ev} (hd : (ids c).Nodup) (hn : ∀ x ∈ ids c, x < n) (hm : ∀ p ∈ mems c, MemoOk σ p.1 p.2)
    (hl : ∀ p ∈ parts c, about p.id l = about p.id (upd σ pol c n).log ++ about p.id (post σ (upd σ pol c n).i).2) :
    Kept σ c (post σ (upd σ pol c n).i).1 l := by
  have hp : parts (post σ (upd σ pol c n).i).1 = (parts c).map (Node.next σ) := by
    rw [parts_post, parts_upd, List.map_map]; congr 1; funext x; exact Node.next_eq σ x
  refine ⟨?_, hp, ?_, ?_⟩
  · rw [hp, List.map_map]; congr 1; funext x; exact Node.next_shape σ x
  · intro p h hb
    rw [hl p h, about_upd σ pol c n hd hn p h hb, ← Node.trav_id σ p,
      about_post σ _ (upd_ids σ pol c n hd hn).nd (p.trav σ) (by rw [parts_upd]; exact List.mem_map_of_mem h) (by rw [Node.trav_blk]; exact hb),
      Node.events_eq]
  · intro p h
    rw [hp, List.mem_map] at h
    obtain ⟨q, hq, rfl⟩ := h
    have hc := parts_mems c
    cases q with
    | dom id a e m =>
      have := (hm _ (hc.1 id a e m hq)).2
      simp only [Node.next, Node.current]
      cases hs : m.stale σ with
      | true => simp
      | false => simpa using (this hs).symm
    | eff id p nm e m =>
      cases m with
      | none => cases p <;> simp [Node.next, Node.current]
      | some m =>
        have := (hm _ (hc.2 id p nm e m hq)).2
        simp only [Node.next, Node.current, Option.some.injEq, forall_eq']
        cases hs : m.stale σ with
        | true => simp
        | false => simpa using (this hs).symm
    | _ => trivial

mutual
theorem blks_mems : ∀ (i : Inst), ∀ R ∈ blks true i, ∀ p ∈ memsS R.slot, p ∈ mems i
  | .nil => by simp [blks]
  | .seq a b => by
    intro R h p hp; simp only [blks, mems, List.mem_append] at h ⊢
    exact h.imp (fun h => blks_mems a R h p hp) (fun h => blks_mems b R h p hp)
  | .dom .. => by simp [blks]
  | .elem _ _ _ k => blks_mems k
  | .eff .. => by simp [blks]
  | .comp _ _ _ b => blks_mems b
  | .block id s has frag ms slot => by
    intro R h p hp
    simp only [blks, List.mem_cons] at h
    rcases h with rfl | h
    · exact hp
    · exact blksS_mems slot R h p hp
theorem blksS_mems : ∀ (s : Slot), ∀ R ∈ blksS true s, ∀ p ∈ memsS R.slot, p ∈ memsS s
  | .nil => by simp [blksS]
  | .cons b k o c r => by
    intro R h p hp; simp only [blksS, Bool.true_or, ite_true, memsS, List.mem_append] at h ⊢
    exact h.imp (fun h => blks_mems c R h p hp) (fun h => blksS_mems r R h p hp)
end

theorem list_mems : ∀ (s : Slot), ∀ x ∈ s.list, ∀ p ∈ mems x.c, p ∈ memsS s
  | .nil => by simp [Slot.list]
  | .cons b k o c r => by
    intro x h p hp; simp only [Slot.list, List.mem_cons, memsS, List.mem_append] at h ⊢
    rcases h with rfl | h
    · exact .inl hp
    · exact .inr (list_mems r x h p hp)

theorem list_nodup : ∀ (s : Slot), (idsS s).Nodup → ∀ x ∈ s.list, (ids x.c).Nodup
  | .nil => by simp [Slot.list]
  | .cons b k o c r => by
    intro h x hx
    simp only [idsS, List.nodup_cons] at h
    have hd := List.nodup_append.1 h.2
    simp only [Slot.list, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hd.1
    · exact list_nodup r hd.2.1 x hx

/-! ## A new content -/

mutual
/-- All parts of a fragment, those in the branches of its blocks included. -/
def deep : Inst → List Node
  | .nil => []
  | .seq a b => deep a ++ deep b
  | .dom id a e m => [.dom id a e m]
  | .elem id t _ k => .elem id t :: (deep k ++ [.close id])
  | .eff id p nm e m => [.eff id p nm e m]
  | .comp id nm v b => .comp id nm v :: deep b
  | .block id s _ _ _ slot => .blk id s :: deepS slot
def deepS : Slot → List Node
  | .nil => []
  | .cons _ _ _ c r => deep c ++ deepS r
end

mutual
theorem deep_ids : ∀ (i : Inst), ∀ p ∈ deep i, p.id ∈ ids i
  | .nil => by simp [deep]
  | .seq a b => by
    intro p h; simp only [deep, ids, List.mem_append] at h ⊢; exact h.imp (deep_ids a p) (deep_ids b p)
  | .dom .. => by simp [deep, ids, Node.id]
  | .elem id _ _ k => by
    intro p h
    simp only [deep, ids, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h ⊢
    rcases h with rfl | h | rfl
    · exact .inl rfl
    · exact .inr (deep_ids k p h)
    · exact .inl rfl
  | .eff .. => by simp [deep, ids, Node.id]
  | .comp id _ _ b => by
    intro p h
    simp only [deep, ids, List.mem_cons] at h ⊢
    exact h.imp (fun h => by rw [h]; rfl) (deep_ids b p)
  | .block _ _ _ _ _ s => by
    intro p h
    simp only [deep, ids, List.mem_cons] at h ⊢
    exact h.imp (fun h => by rw [h]; rfl) (deepS_ids s p)
theorem deepS_ids : ∀ (s : Slot), ∀ p ∈ deepS s, p.id ∈ idsS s
  | .nil => by simp [deepS]
  | .cons b k o c r => by
    intro p h; simp only [deepS, idsS, List.mem_append, List.mem_cons] at h ⊢
    exact .inr (h.imp (deep_ids c p) (deepS_ids r p))
end

/-- What a mount does for a part of the new fragment, at any depth: `l` is its log, `l'` that of the user
    effects that follow. A component is instantiated; an `$effect.pre` runs at once; an `$effect` does not run
    during the mount, but afterwards. -/
def Node.fresh (σ : Store) (l l' : List Ev) : Node → Prop
  | .comp id nm v => .init id nm v ∈ l
  | .eff id true nm e _ => .run id nm (e.run σ) ∈ l
  | .eff id false nm e _ => (∀ ev ∈ l, ev.id ≠ id) ∧ .run id nm (e.run σ) ∈ l'
  | .dom id _ e _ => .write id (e.run σ) ∈ l
  | _ => True

theorem Node.fresh.mono {l l' g g' : List Ev} {p : Node} (h : p.fresh σ l l') (h1 : ∀ ev ∈ l, ev ∈ g)
    (h2 : ∀ ev ∈ g, ev ∈ l ∨ ev.id ≠ p.id) (h3 : ∀ ev ∈ l', ev ∈ g') : p.fresh σ g g' := by
  cases p with
  | comp id nm v => exact h1 _ h
  | dom id a e m => exact h1 _ h
  | eff id p nm e m =>
    cases p with
    | true => exact h1 _ h
    | false => exact ⟨fun ev he => (h2 ev he).elim (h.1 ev) (fun h => h), h3 _ h.2⟩
  | _ => trivial

/-- **Everything in a new content is created and run anew** (key.change). -/
theorem mount_deep : ∀ (t : Tpl) (n : Nat), ∀ p ∈ deep (mount σ t n).i,
    p.fresh σ (mount σ t n).log (post σ (mount σ t n).i).2 := by
  intro t
  induction t with
  | nil => intro n p h; simp [mount, deep] at h
  | seq a b iha ihb =>
    intro n p h
    have ha := mount_ids σ a n
    have hb := mount_ids σ b (mount σ a n).n
    simp only [mount, deep, post, List.mem_append] at h ⊢
    rcases h with h | h
    · refine (iha n p h).mono σ (fun ev he => List.mem_append_left _ he) (fun ev he => ?_) (fun ev he => List.mem_append_left _ he)
      refine (List.mem_append.1 he).imp id fun he e => ?_
      have := hb.log ev he; have := ha.mem _ (deep_ids _ p h); omega
    · refine (ihb _ p h).mono σ (fun ev he => List.mem_append_right _ he) (fun ev he => ?_) (fun ev he => List.mem_append_right _ he)
      refine (List.mem_append.1 he).symm.imp id fun he e => ?_
      have := ha.log ev he; have := hb.mem _ (deep_ids _ p h); omega
  | dom a e => intro n p h; simp only [mount, deep, List.mem_singleton] at h; subst h; simp [Node.fresh, mount]
  | elem t o k ih =>
    intro n p h
    simp only [mount, deep, post, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h ⊢
    rcases h with rfl | h | rfl
    · trivial
    · exact ih _ p h
    · trivial
  | eff pr nm e =>
    intro n p h
    cases pr <;> simp only [mount, deep, List.mem_singleton] at h <;> subst h <;> simp [Node.fresh, mount, post]
  | comp nm i body ih =>
    intro n p h
    have hb := mount_ids σ (body (i.run σ).val) (n + 1)
    simp only [mount, deep, post, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · simp [Node.fresh]
    · refine (ih _ _ p h).mono σ (fun ev he => List.mem_cons_of_mem _ he) (fun ev he => ?_) (fun ev he => he)
      refine (List.mem_cons.1 he).symm.imp id fun he e => ?_
      subst he; simp only [Ev.id] at e; have := hb.mem _ (deep_ids _ p h); omega
  | block s has frag ih =>
    intro n p h
    simp only [mount] at h ⊢
    split at h
    · next hh =>
      rw [ite_eq_left hh]
      have hb := mount_ids σ (frag (s.run σ (fun _ => false) [] (n + 1)).sel) (n + 2)
      simp only [deep, deepS, List.append_nil, List.mem_cons] at h
      simp only [post, postS, Bool.false_eq_true, ite_false, List.append_nil]
      rcases h with rfl | h
      · trivial
      · refine (ih _ _ p h).mono σ (fun ev he => List.mem_append_right _ he) (fun ev he => ?_) (fun ev he => he)
        refine (List.mem_append.1 he).symm.imp id fun he e => ?_
        rw [runLog_ids _ _ ev he] at e; have := hb.mem _ (deep_ids _ p h); omega
    · next hh =>
      rw [ite_eq_right hh]
      simp only [deep, deepS, List.mem_singleton] at h
      subst h; trivial

mutual
/-- Destroying a fragment runs the teardown of every effect in it that has run. -/
theorem tears_deep : ∀ (i : Inst), ∀ id p nm e m, Node.eff id p nm e (some m) ∈ deep i → .tear id nm ∈ tears i
  | .nil => by simp [deep]
  | .seq a b => by
    intro id p nm e m h; simp only [deep, tears, List.mem_append] at h ⊢
    exact h.imp (tears_deep a id p nm e m) (tears_deep b id p nm e m)
  | .dom .. => by simp [deep]
  | .elem _ _ _ k => by simpa [deep, tears] using tears_deep k
  | .eff .. => by
    simp only [deep, List.mem_singleton, Node.eff.injEq]
    rintro _ _ _ _ _ ⟨rfl, _, rfl, _, rfl⟩; simp [tears]
  | .comp _ _ _ b => by simpa [deep, tears] using tears_deep b
  | .block _ _ _ _ _ s => by simpa [deep, tears] using tearsS_deep s
theorem tearsS_deep : ∀ (s : Slot), ∀ id p nm e m, Node.eff id p nm e (some m) ∈ deepS s → .tear id nm ∈ tearsS s
  | .nil => by simp [deepS]
  | .cons _ _ _ c r => by
    intro id p nm e m h; simp only [deepS, tearsS, List.mem_append] at h ⊢
    exact h.imp (tears_deep c id p nm e m) (tearsS_deep r id p nm e m)
end

/-! ## The end of an outro -/

mutual
/-- **When the outros of a branch have finished, its content is destroyed** (step 4.b.ii of
    sec-updatebranchslot): its teardowns run, and none of its nodes is in the tree any more. -/
theorem fin_out (x : Br) (ho : x.out = true) : ∀ (i : Inst), (ids i).Nodup → ∀ R ∈ blks true i, x ∈ R.slot.list →
    (∀ y ∈ x.b :: ids x.c, y ∉ ids (fin x.b i).1) ∧ Within (ids x.c) (tears x.c) (fin x.b i).2
  | .nil => fun _ R h => by simp [blks] at h
  | .seq a b => fun h R hR hx => by
    simp only [ids] at h
    have hd := List.nodup_append.1 h
    have hin : ∀ i, R ∈ blks true i → ∀ y ∈ x.b :: ids x.c, y ∈ ids i := fun i hR y hy =>
      blks_ids true i R hR y (by
        simp only [Rec.inst, ids]
        exact List.mem_cons_of_mem _ ((List.mem_cons.1 hy).elim (fun e => e ▸ (list_ids _ x hx).1) ((list_ids _ x hx).2 y)))
    simp only [blks, List.mem_append] at hR
    simp only [fin, ids, List.mem_append]
    have fa := fin_ids x.b a
    have fb := fin_ids x.b b
    rcases hR with hR | hR
    · obtain ⟨h1, h2⟩ := fin_out x ho a hd.1 R hR hx
      refine ⟨fun y hy hi => hi.elim (h1 y hy) (fun hi => hd.2.2 _ (hin a hR y hy) _ (fb.1.subset hi) rfl), h2.left fun ev he hx' => ?_⟩
      exact hd.2.2 _ (hin a hR _ (List.mem_cons_of_mem _ hx')) _ (fb.2 ev he) rfl
    · obtain ⟨h1, h2⟩ := fin_out x ho b hd.2.1 R hR hx
      refine ⟨fun y hy hi => hi.elim (fun hi => hd.2.2 _ (fa.1.subset hi) _ (hin b hR y hy) rfl) (h1 y hy), h2.right fun ev he hx' => ?_⟩
      exact hd.2.2 _ (fa.2 ev he) _ (hin b hR _ (List.mem_cons_of_mem _ hx')) rfl
  | .dom .. => fun _ R h => by simp [blks] at h
  | .elem id _ _ k => fun h R hR hx => by
    simp only [ids, List.nodup_cons] at h
    obtain ⟨h1, h2⟩ := fin_out x ho k h.2 R hR hx
    refine ⟨fun y hy hi => ?_, h2⟩
    simp only [fin, ids, List.mem_cons] at hi
    rcases hi with rfl | hi
    · refine h.1 (blks_ids true k R hR _ ?_)
      simp only [Rec.inst, ids]
      exact List.mem_cons_of_mem _ ((List.mem_cons.1 hy).elim (fun e => e ▸ (list_ids _ x hx).1) ((list_ids _ x hx).2 _))
    · exact h1 y hy hi
  | .eff .. => fun _ R h => by simp [blks] at h
  | .comp id _ _ k => fun h R hR hx => by
    simp only [ids, List.nodup_cons] at h
    obtain ⟨h1, h2⟩ := fin_out x ho k h.2 R hR hx
    refine ⟨fun y hy hi => ?_, h2⟩
    simp only [fin, ids, List.mem_cons] at hi
    rcases hi with rfl | hi
    · refine h.1 (blks_ids true k R hR _ ?_)
      simp only [Rec.inst, ids]
      exact List.mem_cons_of_mem _ ((List.mem_cons.1 hy).elim (fun e => e ▸ (list_ids _ x hx).1) ((list_ids _ x hx).2 _))
    · exact h1 y hy hi
  | .block id s has frag ms slot => fun h R hR hx => by
    simp only [ids, List.nodup_cons] at h
    simp only [blks, List.mem_cons] at hR
    have hin : ∀ y ∈ x.b :: ids x.c, y ∈ idsS slot := by
      have h0 : ∀ y ∈ x.b :: ids x.c, y ∈ idsS R.slot := fun y hy =>
        (List.mem_cons.1 hy).elim (fun e => e ▸ (list_ids _ x hx).1) ((list_ids _ x hx).2 y)
      rcases hR with rfl | hR
      · exact h0
      · exact fun y hy => blksS_ids true slot R hR y (by simp only [Rec.inst, ids]; exact List.mem_cons_of_mem _ (h0 y hy))
    obtain ⟨h1, h2⟩ := finS_out x ho slot h.2 (hR.elim (fun e => .inl (by rw [e] at hx; exact hx)) (fun hR => .inr ⟨R, hR, hx⟩))
    refine ⟨fun y hy hi => ?_, h2⟩
    simp only [fin, ids, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact h.1 (hin _ hy)
    · exact h1 y hy hi
theorem finS_out (x : Br) (ho : x.out = true) : ∀ (s : Slot), (idsS s).Nodup →
    (x ∈ s.list ∨ ∃ R ∈ blksS true s, x ∈ R.slot.list) →
    (∀ y ∈ x.b :: ids x.c, y ∉ idsS (finS x.b s).1) ∧ Within (ids x.c) (tears x.c) (finS x.b s).2
  | .nil => fun _ h => by simp [Slot.list, blksS] at h
  | .cons b k o c r => fun h hx => by
    simp only [idsS, List.nodup_cons] at h
    have hd := List.nodup_append.1 h.2
    simp only [Slot.list, blksS, Bool.true_or, ite_true, List.mem_cons, List.mem_append] at hx
    have fc := fin_ids x.b c
    have fr := finS_ids x.b r
    -- where the branch is
    have deepIn : ∀ {l : List Nat} {R : Rec}, x ∈ R.slot.list → (∀ y ∈ ids R.inst, y ∈ l) → ∀ y ∈ x.b :: ids x.c, y ∈ l :=
      fun hx hl y hy => hl y (by
        simp only [Rec.inst, ids]
        exact List.mem_cons_of_mem _ ((List.mem_cons.1 hy).elim (fun e => e ▸ (list_ids _ x hx).1) ((list_ids _ x hx).2 y)))
    have rest : (x ∈ r.list ∨ ∃ R ∈ blksS true r, x ∈ R.slot.list) →
        (∀ y ∈ x.b :: ids x.c, y ∉ idsS (finS x.b (.cons b k o c r)).1) ∧
          Within (ids x.c) (tears x.c) (finS x.b (.cons b k o c r)).2 := by
      intro hx
      have hin : ∀ y ∈ x.b :: ids x.c, y ∈ idsS r := by
        rcases hx with hx | ⟨R, hR, hx⟩
        · exact fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ (list_ids _ x hx).1) ((list_ids _ x hx).2 y)
        · exact deepIn hx (blksS_ids true r R hR)
      obtain ⟨h1, h2⟩ := finS_out x ho r hd.2.1 hx
      have hb : b ≠ x.b := fun e => h.1 (List.mem_append_right _ (e ▸ hin _ List.mem_cons_self))
      have hc : (o && b == x.b) = false := by simp [hb]
      simp only [finS, hc, Bool.false_eq_true, ite_false]
      refine ⟨fun y hy hi => ?_, h2.right fun ev he hx' => ?_⟩
      · simp only [idsS, List.mem_cons, List.mem_append] at hi
        rcases hi with rfl | hi | hi
        · exact h.1 (List.mem_append_right _ (hin _ hy))
        · exact hd.2.2 _ (fc.1.subset hi) _ (hin y hy) rfl
        · exact h1 y hy hi
      · exact hd.2.2 _ (fc.2 ev he) _ (hin _ (List.mem_cons_of_mem _ hx')) rfl
    rcases hx with (rfl | hx) | ⟨R, hR | hR, hx⟩
    · simp only at ho; subst ho
      simp only [finS, Bool.true_and, beq_self_eq_true, ite_true]
      refine ⟨fun y hy hi => ?_, (Within.refl _ _).left fun ev he hx' => hd.2.2 _ hx' _ (fr.2 ev he) rfl⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h.1 (List.mem_append_right _ (fr.1.subset hi))
      · exact hd.2.2 _ hy _ (fr.1.subset hi) rfl
    · exact rest (.inl hx)
    · have hin := deepIn hx (blks_ids true c R hR)
      obtain ⟨h1, h2⟩ := fin_out x ho c hd.1 R hR hx
      have hb : b ≠ x.b := fun e => h.1 (List.mem_append_left _ (e ▸ hin _ List.mem_cons_self))
      have hc : (o && b == x.b) = false := by simp [hb]
      simp only [finS, hc, Bool.false_eq_true, ite_false]
      refine ⟨fun y hy hi => ?_, h2.left fun ev he hx' => ?_⟩
      · simp only [idsS, List.mem_cons, List.mem_append] at hi
        rcases hi with rfl | hi | hi
        · exact h.1 (List.mem_append_left _ (hin _ hy))
        · exact h1 y hy hi
        · exact hd.2.2 _ (hin y hy) _ (fr.1.subset hi) rfl
      · exact hd.2.2 _ (hin _ (List.mem_cons_of_mem _ hx')) _ (fr.2 ev he) rfl
    · exact rest (.inr ⟨R, hR, hx⟩)
end

end SvelteRender.Pkg09ControlFlow07
