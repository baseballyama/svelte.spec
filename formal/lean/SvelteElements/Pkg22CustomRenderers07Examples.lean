/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-07": the hypotheses of the theorems of `Reqs.lean`,
  `InPlace.lean`, `Uses.lean` and `Deep.lean` hold together in cases that are not trivial.
-/
import SvelteElements.Pkg22CustomRenderers07Deep

namespace SvelteElements.Pkg22CustomRenderers07.Examples

open SvelteElements

set_option autoImplicit false

/-- A custom renderer with `embed` and `host`, the host. -/
def rA : Rd := .custom 0 true true

/-- A target, the node 0 of `rA`, with the children 1 and 2. -/
def w0 : World where
  st := fun q => if q = rA then fun n => match n with
    | 0 => some ⟨.fragment, [1, 2], none⟩
    | 1 => some ⟨.text "old", [], some 0⟩
    | 2 => some ⟨.text "after", [], some 0⟩
    | _ => none else fun _ => none
  next := 3
  log := []
  calls := 0

/-- Each call returns a connection with a node and a container that has a node already. -/
def conn : Conn := ⟨some (.element "link"), .fragment, [.text "x"], true⟩

def P0 : Answers := fun _ => .ok conn

theorem connects : Connects P0 := fun _ => ⟨_, rfl⟩

/-- The target with the anchor 2. -/
theorem ready : Ready w0 rA 0 ([1] ++ 2 :: []) where
  ex := ⟨.fragment, none, rfl⟩
  par n hn := by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact ⟨.text "old", [], rfl⟩
    · exact ⟨.text "after", [], rfl⟩
  diff := by decide
  lt := by decide

/-- A mount with this anchor, and one without anchor. -/
example : At w0 rA 0 [1] (some 2) [] ∧ At w0 rA 0 [1, 2] none [] := ⟨ready, ready, rfl⟩

/-- The scope is a number: 0 and 1 are values, 2 is an exception. -/
def val : Nat → Except Err String := fun n => if n = 2 then .error (.user "e") else .ok (if n = 0 then "a" else "b")

/-- DOM content with the value. -/
def dom : Tm Nat := .place .dom (fun n => n) (.elem "p" (.text val))

/-- An each block with DOM content in each item: the items a and b in the scope 0, and b and a otherwise. -/
def rows : Nat → Except Err (List (String × Nat)) := fun n => .ok (if n = 0 then [("a", 0), ("b", 0)] else [("b", 1), ("a", 1)])

/-- A boundary with `failed` around it. -/
def guard : Tm Nat := .bnd ⟨true, true, true⟩ (fun _ n => n) (.text fun _ => .ok "failed") (.text fun _ => .ok "wait") dom

theorem linked : Linked rA dom ∧ Linked rA (.each rows dom) ∧ Linked rA guard :=
  ⟨⟨by decide, trivial⟩, ⟨by decide, trivial⟩, trivial, trivial, by decide, trivial⟩

/-- A mount and an update without an exception (`mount_anchor`, `updates_reactive`, `ups_of`), with a crossing, and with one that the
    boundary handles; without the boundary, it leaves the content. -/
example : (life P0 dom rA 0 0 (some 2) [1] w0).err = none ∧ (life P0 guard rA 0 0 (some 2) [2] w0).err = none ∧
    (life P0 dom rA 0 0 (some 2) [2] w0).err = some (.user "e") :=
  ⟨(life_pure connects linked.1 _ _ _ _ _).2.trans rfl, (life_pure connects linked.2.2 _ _ _ _ _).2.trans rfl,
    (life_pure connects linked.1 _ _ _ _ _).2.trans rfl⟩

/-- The hypotheses of `node_inserted` and `mk_crosses`. -/
example : Rd.dom ≠ rA ∧ place rA .dom ≠ .cannotCross ∧ ∃ c, P0 w0.calls = .ok c := ⟨nofun, by decide, _, rfl⟩

/-- The hypotheses of `cross_reactive`, `upd_unused` and `update_ends`: a rendered crossing, whose content does not use the
    renderer of the host, and an update without an exception. -/
example : ∃ (w : World) (c : Cr) (pre post : List Nat) (i : Inst Nat), c.host = rA ∧
    Reg w c.host 0 pre post (.cross c (fun n => n) i) ∧ Of c.host (.place c.guest (fun n => n) (.elem "p" (.text val))) 0 (.cross c (fun n => n) i) ∧
    WithoutI c.host i ∧ (upd P0 (.cross c (fun n => n) i) c.host 1 w).err = none := by
  have h0 := mk_crosses (E := Nat) (r := rA) (w := w0) (a := 2) P0 (g := .dom) (fun n => n) (.elem "p" (.text val)) 0 conn nofun (by decide) rfl
  have he : (mk P0 dom rA 0 2 w0).err = none := (mk_pure connects dom rA 2 0 w0 linked.1).2.trans rfl
  have hn := (mk_pure connects dom rA 2 0 w0 linked.1).1
  have hr := (mk_step P0 dom rA 0 [1] [] 2 0 w0 ready.reg ready.anc).reg ready.reg
  have hO := mk_of P0 dom rA 2 0 w0 he
  have hW := mk_unused P0 (.elem "p" (.text val)) .dom (crOf w0 rA .dom conn).stop 0 (w0.cross rA .dom conn 2) (q := rA) nofun trivial
  unfold dom at he hn hr hO
  rw [h0] at he hn hr hO
  refine ⟨_, crOf w0 rA .dom conn, _, _, _, rfl, hr, hO, hW.2, ?_⟩
  have hu := fun w => ((upd_pure_both connects _ rA (of_linked hO linked.1)).1 1 w).2
  rw [hn] at hu
  exact (hu _).trans rfl

theorem each_inv {r : Rd} {items : Nat → Except Err (List (String × Nat))} {k : Tm Nat} {σ : Nat} {i : Inst Nat} (h : Of r (.each items k) σ i) :
    ∃ m its l, items σ = .ok l ∧ i = .each m items k (ofL its) ∧ its.map (·.1) = l.map (·.1) := by
  cases h with
  | each _ _ _ _ m l its h1 _ h3 _ => exact ⟨m, its, l, h1, rfl, h3⟩

/-- The hypotheses of `node_moved`: a rendered each block with a crossing in each item, and an update that keeps the keys in another order. -/
example : ∃ (w : World) (m : Nat) (its : List (String × Inst Nat)) (pre post : List Nat), Reg w rA 0 pre post (.each m rows dom (ofL its)) ∧
    Of rA (.each rows dom) 0 (.each m rows dom (ofL its)) ∧ (upd P0 (.each m rows dom (ofL its)) rA 1 w).err = none ∧ its.map (·.1) = ["a", "b"] := by
  have he : (mk P0 (.each rows dom) rA 0 2 w0).err = none := (mk_pure connects _ rA 2 0 w0 linked.2.1).2.trans rfl
  have hn := (mk_pure connects (.each rows dom) rA 2 0 w0 linked.2.1).1
  have hr := (mk_step P0 (.each rows dom) rA 0 [1] [] 2 0 w0 ready.reg ready.anc).reg ready.reg
  have hO := mk_of P0 (.each rows dom) rA 2 0 w0 he
  have hu := (upd_pure_both connects _ rA (of_linked hO linked.2.1)).1 1 (mk P0 (.each rows dom) rA 0 2 w0).w
  rw [hn] at hu
  have hu := hu.2.trans (rfl : _ = none)
  generalize (mk P0 (.each rows dom) rA 0 2 w0).i = i at hr hO hu
  obtain ⟨m, its, l, h1, rfl, h3⟩ := each_inv hO
  refine ⟨_, m, its, _, _, hr, hO, hu, ?_⟩
  rw [h3]
  cases h1
  rfl

/-- The hypotheses of `boundary_mount` and `boundary_update`: content with a crossing that throws when it is rendered, also when the
    renderer throws, and when it is updated. -/
example : (mk P0 dom rA 2 w0.next (w0.add rA cm 2)).err = some (.user "e") ∧ (mk (fun _ => .error "c") dom rA 0 w0.next (w0.add rA cm 2)).err = some (.user "c") ∧
    ∃ (w : World) (m : Nat) (s : Shown) (k q : Inst Nat) (pre post : List Nat),
      Reg w rA 0 pre post (.bnd m ⟨true, true, true⟩ (fun _ n => n) (.text fun _ => .ok "failed") (.text fun _ => .ok "wait") dom s k q) ∧
        (upd P0 k rA (shownScope (fun _ n => n) 2 s) w).err = some (.user "e") := by
  refine ⟨(mk_pure connects dom rA _ 2 _ linked.1).2.trans rfl, rfl, ?_⟩
  have h1 := mk_pure connects dom rA w0.next 0 (w0.add rA cm 2) linked.1
  have he := h1.2.trans (rfl : _ = none)
  have hb : busy (mk P0 dom rA 0 w0.next (w0.add rA cm 2)).i = false := by rw [← busy_norm, h1.1]; rfl
  have hE : (mk P0 guard rA 0 2 w0).i = .bnd w0.next ⟨true, true, true⟩ (fun _ n => n) (.text fun _ => .ok "failed") (.text fun _ => .ok "wait") dom .ok
      (mk P0 dom rA 0 w0.next (w0.add rA cm 2)).i .nil := by
    unfold guard; simp only [mk, he, hb]; rfl
  have hr := (mk_step P0 guard rA 0 [1] [] 2 0 w0 ready.reg ready.anc).reg ready.reg
  rw [hE] at hr
  refine ⟨_, _, _, _, _, _, _, hr, ?_⟩
  rw [((upd_pure_both connects _ rA (of_linked (mk_of P0 dom rA _ 0 _ he) linked.1)).1 _ _).2, h1.1]
  rfl

/-- The hypotheses of `boundary_new`, with content that waits: the content and the `pending` snippet render, in any world. -/
example : (mk P0 (.wait fun _ => none : Tm Nat) rA 0 w0.next (w0.add rA cm 2)).err = none ∧
    ∀ w', (mk P0 (.text fun _ => .ok "wait" : Tm Nat) rA 0 w0.next w').err = none := ⟨rfl, fun _ => rfl⟩

/-- The hypotheses of `boundary_states`, `boundary_settles` and `updates_reactive` in a boundary that waits: the update gives the promise a value. -/
example : (upd P0 (.wait 5 "" true fun n => if n = 0 then none else some (.ok "v") : Inst Nat) rA 1 w0).err = none := rfl

/-- `kill_ends`: content with a crossing in a region. -/
example : ∃ (w : World) (i : Inst Nat) (pre post : List Nat), Reg w rA 0 pre post i ∧ crs i ≠ [] :=
  ⟨_, _, _, _, (cross_step ⟨none, .fragment, [], true⟩ (fun n => n) ready.reg ready.anc (gu := .dom) nofun).reg ready.reg, by simp [crs]⟩

/-- The hypotheses of `cross_stays`, `item_moved` and `upd_kept`: a crossing in an if block and a boundary in an item of an each block. -/
example (c : Cr) (m : Nat) (rest : Inst Nat) : Kept P0 rA 1
    (.each m rows dom (.item "a" (.cond 7 true (fun _ => .ok true) dom .nil (.bnd 8 ⟨true, true, true⟩ (fun _ n => n) .nil .nil dom .ok
      (.cross c (fun n => n) (.text 9 "a" val)) .nil)) rest)) c := by
  refine .each _ _ _ _ _ _ _ "a" _ 1 c rfl List.mem_cons_self rfl ?_
  refine .cond _ _ _ _ _ _ _ _ _ rfl ?_
  refine .bnd _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) ?_
  exact .self _ _ _ _ _

theorem bnds_norm (i : Inst Nat) : (bnds (norm i)).length = (bnds i).length := by
  induction i <;> simp_all [norm, bnds]

/-- `boundaries_drawn`: a mount without an exception that has a boundary, in the content of a crossing. -/
example : (life P0 (.place .dom (fun n => n) (.bnd ⟨true, true, true⟩ (fun _ n => n) .nil .nil (.text val))) rA 0 0 (some 2) [1] w0).err = none ∧
    bnds (life P0 (.place .dom (fun n => n) (.bnd ⟨true, true, true⟩ (fun _ n => n) .nil .nil (.text val))) rA 0 0 (some 2) [1] w0).i ≠ [] := by
  have hl : Linked rA (.place .dom (fun n => n) (.bnd ⟨true, true, true⟩ (fun _ n => n) .nil .nil (.text val)) : Tm Nat) := ⟨by decide, trivial, trivial, trivial⟩
  obtain ⟨h1, h2⟩ := life_pure connects hl 0 0 (some 2) [1] w0
  have h2 := h2.trans (rfl : _ = none)
  refine ⟨h2, fun h => ?_⟩
  have h3 := bnds_norm (life P0 (.place .dom (fun n => n) (.bnd ⟨true, true, true⟩ (fun _ n => n) .nil .nil (.text val))) rA 0 0 (some 2) [1] w0).i
  rw [h1, h] at h3
  cases h3

/-- The hypotheses of `pending_mount`: the content waits and the `pending` snippet throws. -/
example : (mk P0 (.wait fun _ => none : Tm Nat) rA 0 w0.next (w0.add rA cm 2)).err = none ∧
    busy (mk P0 (.wait fun _ => none : Tm Nat) rA 0 w0.next (w0.add rA cm 2)).i = true ∧
    ∀ w, (mk P0 (.text val) rA 2 w0.next w).err = some (.user "e") := ⟨rfl, rfl, fun _ => rfl⟩

/-- The hypotheses of `pending_update`. -/
example : (upd P0 (.wait 5 "" true fun _ => none : Inst Nat) rA 2 w0).err = none ∧ busy (upd P0 (.wait 5 "" true fun _ => none : Inst Nat) rA 2 w0).i = true ∧
    ∀ w, (upd P0 (.text 6 "a" val) rA 2 w).err = some (.user "e") := ⟨rfl, rfl, fun _ => rfl⟩

end SvelteElements.Pkg22CustomRenderers07.Examples
