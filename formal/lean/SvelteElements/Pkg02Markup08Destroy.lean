/-
  Annex D.9 (SvelteElements), package 02-markup-08: when the fragment that contains a regular element is
  destroyed, the DOM element is removed (markup.element.destroy).

  `Destroys x x' c` says that the update from the instance `x` to `x'` destroys the fragment instance `c`
  of `x`, at any depth of what is kept: the branch of an if block, the content of a key block, of an await
  block, of a render tag, of `svelte:element` or of a boundary that shows something else, an item whose key
  is gone, or an else fragment. `destroyed_removed`: along every run, no DOM node of `c` is a node of the
  instance after the update, so none is in the document. It needs that the nodes of an instance have
  distinct identities (`BlkKeep.reach_inv`), which is why it is in this library. `unmount_removes` is the
  case of the whole component.

  Clause references: sec-effects, sec-destroyeffect, sec-createifblock, sec-createeachblock,
  sec-createkeyblock, sec-createawaitblock, sec-unmount.
-/
import SvelteRender.Pkg02Markup08Made
import SvelteRender.ComponentsApi
import SvelteElements.RendererBlocksKeepUpdate

namespace SvelteElements.Pkg02Markup08

open SvelteCore SvelteRender SvelteRender.Pkg02Markup08

variable {V : Type}

/-! ## One step of an update -/

mutual
/-- `x'` is what an update of generation `g` makes of `x` (sec-effects): it is new (`fresh`), or it is the
    same node or the same block that shows the same content, updated in turn. -/
inductive Step (g : Nat) : Inst V → Inst V → Prop
  | fresh {x x' : Inst V} : NewIds g (Inst.ids x') → Step g x x'
  | text {id : NodeId} {s s' : String} : Step g (.text id s) (.text id s')
  | raw {id : NodeId} {v v' : V} {s s' : String} : Step g (.raw id v s) (.raw id v' s')
  | elem {id : NodeId} {ns ns' : Ns} {t t' : String} {d d' : EData V} {ks ks' : List (Inst V)} :
      StepL g ks ks' → Step g (.elem id ns t d ks) (.elem id ns' t' d' ks')
  | ifb {b : Bool} {k k' : List (Inst V)} : StepL g k k' → Step g (.ifb b k) (.ifb b k')
  | each {items items' fb fb' : List (Inst V)} {on on' : Bool} : StepI g items items' →
      StepF g on on' fb fb' → Step g (.each items on fb) (.each items' on' fb')
  | key {k : V} {c c' : List (Inst V)} : StepL g c c' → Step g (.key k c) (.key k c')
  | await {b : Nat} {c c' : List (Inst V)} : StepL g c c' → Step g (.await b c) (.await b c')
  | call {sid : Nat} {c c' : List (Inst V)} : StepL g c c' → Step g (.call sid c) (.call sid c')
  | comp {c c' : List (Inst V)} : StepL g c c' → Step g (.comp c) (.comp c')
  | dyn {t : Option String} {c c' : List (Inst V)} : StepL g c c' → Step g (.dyn t c) (.dyn t c')
  | boundary {f : Option V} {c c' : List (Inst V)} : StepL g c c' → Step g (.boundary f c) (.boundary f c')
/-- `Step` for the instances of a fragment, node by node (sec-effects). -/
inductive StepL (g : Nat) : List (Inst V) → List (Inst V) → Prop
  | nil : StepL g [] []
  | cons {x x' : Inst V} {xs xs' : List (Inst V)} : Step g x x' → StepL g xs xs' → StepL g (x :: xs) (x' :: xs')
/-- `Step` for the items of an each block (sec-createeachblock): each new item continues an item with its
    key, or is new. -/
inductive StepI (g : Nat) : List (Inst V) → List (Inst V) → Prop
  | nil {items : List (Inst V)} : StepI g items []
  | kept {items : List (Inst V)} {k : V} {c c' : List (Inst V)} {rest : List (Inst V)} : .item k c ∈ items →
      StepL g c c' → StepI g items rest → StepI g items (.item k c' :: rest)
  | fresh {items : List (Inst V)} {k : V} {c' : List (Inst V)} {rest : List (Inst V)} : NewIds g (Inst.idsL c') →
      StepI g items rest → StepI g items (.item k c' :: rest)
/-- `Step` for the else fragment of an each block (each.fallback). -/
inductive StepF (g : Nat) : Bool → Bool → List (Inst V) → List (Inst V) → Prop
  | kept {fb fb' : List (Inst V)} : StepL g fb fb' → StepF g true true fb fb'
  | fresh {on on' : Bool} {fb fb' : List (Inst V)} : NewIds g (Inst.idsL fb') → StepF g on on' fb fb'
end

section
variable {P : SvelteRender.Prog} {C : RCtx V}

theorem new_mList {g f : Nat} {p : List Nat} {i : Nat} {sc : Scope V} {ns : List RNode} {is : List (Inst V)}
    (h : mList P C g (mount P C g f) p i sc ns = .ok is) : NewIds g (Inst.idsL is) :=
  mList_gen P C g (mount P C g f) (fun p sc ns is h => mount_gen P C g f p sc ns is h) ns p i sc is h

theorem lookupKey_item (eq : V → V → Bool) (k : V) : ∀ {items : List (Inst V)} {k0 : V} {c : List (Inst V)},
    lookupKey eq k items = some (k0, c) → .item k0 c ∈ items
  | [], _, _, h => by simp [lookupKey] at h
  | x :: rest, k0, c, h => by
    cases x with
    | item k' c' =>
      simp only [lookupKey] at h
      split at h
      · cases h; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (lookupKey_item eq k h)
    | _ => simp only [lookupKey] at h; exact List.mem_cons_of_mem _ (lookupKey_item eq k h)

theorem reuse_item {keyed : Bool} {items : List (Inst V)} {k k0 : V} {j : Nat} {c : List (Inst V)}
    (h : reuse C keyed items k j = some (k0, c)) : .item k0 c ∈ items := by
  unfold reuse at h
  split at h
  · exact lookupKey_item _ _ h
  · unfold itemAt at h
    split at h
    · rename_i he; cases h; exact List.mem_of_getElem? he
    · cases h

theorem mapR_items {α : Type} {g : Nat} {items : List (Inst V)} {F : α → R V (Inst V)}
    (H : ∀ a x, F a = .ok x → ∃ k c', x = .item k c' ∧
      ((∃ c, .item k c ∈ items ∧ StepL g c c') ∨ NewIds g (Inst.idsL c'))) :
    ∀ {l : List α} {r : List (Inst V)}, mapR F l = .ok r → StepI g items r
  | [], _, h => by simp only [mapR] at h; cases E.pure_ok h; exact .nil
  | a :: l, _, h => by
    simp only [mapR] at h
    obtain ⟨x, hx, h⟩ := E.bind_ok h
    obtain ⟨r, hr, h⟩ := E.bind_ok h
    cases E.pure_ok h
    obtain ⟨k, c', rfl, ⟨c, hc, hs⟩ | hn⟩ := H a x hx
    · exact .kept hc hs (mapR_items H hr)
    · exact .fresh hn (mapR_items H hr)

section
variable {g f : Nat}
  (HU : ∀ p sc ns xs is, update P C g f p sc ns xs = .ok is → StepL g xs is)
include HU
set_option linter.unusedSectionVars false

mutual
theorem uNode_step (n : RNode) {p : List Nat} {sc : Scope V} {x x' : Inst V}
    (h : uNode P C g (mount P C g f) (update P C g f) p sc n x = .ok x') : Step g x x' := by
  cases n
  case text ps =>
    cases x <;> simp only [uNode] at h
    case text => peel h; cases E.pure_ok h; exact .text
    all_goals cases h
  case html e =>
    cases x <;> simp only [uNode] at h
    case raw =>
      peel h; peel h; split at h <;> cases E.pure_ok h
      · exact .raw
      · exact .fresh (by intro id hid; simp only [Inst.ids, List.mem_singleton] at hid; rw [hid])
    all_goals cases h
  case element ns t as cs =>
    cases x <;> simp only [uNode] at h
    case elem => peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .elem (uList_step cs hk)
    all_goals cases h
  case dynamic ns te as cs =>
    have fresh : ∀ {id : NodeId} {ns' : Ns} {t t' : String} {d : EData V} {k : List (Inst V)} {q : List Nat}
        {i : Nat} {s : Scope V}, id.1 = g → mList P C g (mount P C g f) q i s cs = .ok k →
          Step g x (.dyn (some t) [.elem id ns' t' d k]) := by
      intro id ns' t t' d k q i s hid hk
      refine .fresh (fun a ha => ?_)
      simp only [Inst.ids, Inst.idsL, List.append_nil, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hid
      · exact new_mList hk a ha
    cases x <;> simp only [uNode] at h
    case dyn cur c =>
      peel h
      split at h
      · split at h
        · split at h
          · split at h
            · rename_i he; subst he
              peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
              exact .dyn (.cons (.elem (uList_step cs hk)) .nil)
            · peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact fresh rfl hk
          · peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact fresh rfl hk
        · cases h
      · cases E.pure_ok h; exact .fresh (by intro id hid; simp [Inst.ids, Inst.idsL] at hid)
    all_goals cases h
  case ifb t c a =>
    cases x <;> simp only [uNode] at h
    case ifb b0 k0 =>
      peel h
      cases b0 <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> split at h <;>
      · peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
        first
          | exact .ifb (uList_step _ hk)
          | exact .fresh (new_mList (is := k) hk)
    all_goals cases h
  case each coll ctx idx key body fb =>
    cases x <;> simp only [uNode] at h
    case each items0 on0 fb0 =>
      peel h; peel h; peel h; peel h
      split at h
      · cases h
      · split at h
        · cases on0 <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;>
          · peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
            first
              | exact .each .nil (.kept (uList_step fb hk))
              | exact .each .nil (.fresh (new_mList hk))
        · obtain ⟨items, hi, h⟩ := E.bind_ok h; cases E.pure_ok h
          refine .each (mapR_items (fun a b hb => ?_) hi) (.fresh (by intro id hid; simp [Inst.idsL] at hid))
          peel hb
          split at hb
          · rename_i k0 c0 hr
            obtain ⟨c, hc, hb⟩ := E.bind_ok hb; cases E.pure_ok hb
            exact ⟨_, c, rfl, .inl ⟨c0, reuse_item hr, uList_step body hc⟩⟩
          · obtain ⟨c, hc, hb⟩ := E.bind_ok hb; cases E.pure_ok hb
            exact ⟨_, c, rfl, .inr (new_mList hc)⟩
    all_goals cases h
  case key e body =>
    cases x <;> simp only [uNode] at h
    case key k0 c0 =>
      peel h; peel h
      split at h
      · obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .key (uList_step body hk)
      · obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .fresh (new_mList (is := k) hk)
    all_goals cases h
  case await e pend tp tb cp cb hasCatch =>
    cases x <;> simp only [uNode] at h
    case await b0 c0 =>
      peel h
      obtain ⟨st, -, h⟩ := E.bind_ok h
      cases st <;> simp only at h
      · by_cases hb : b0 = 0
        · subst hb; simp only [ite_true] at h
          peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .await (uList_step pend hk)
        · simp only [hb, ite_false] at h
          peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .fresh (new_mList (is := k) hk)
      · cases tp <;>
        · by_cases hb : b0 = 1
          · subst hb; simp only [ite_true] at h
            peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .await (uList_step tb hk)
          · simp only [hb, ite_false] at h
            peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .fresh (new_mList (is := k) hk)
      · split at h
        · cases cp <;>
          · by_cases hb : b0 = 2
            · subst hb; simp only [ite_true] at h
              peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .await (uList_step cb hk)
            · simp only [hb, ite_false] at h
              peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .fresh (new_mList (is := k) hk)
        · cases h
    all_goals cases h
  case snippet a b =>
    cases x <;> simp only [uNode] at h
    case none => cases E.pure_ok h; exact .fresh (by intro id hid; simp [Inst.ids] at hid)
    all_goals cases h
  case constTag a b =>
    cases x <;> simp only [uNode] at h
    case none => cases E.pure_ok h; exact .fresh (by intro id hid; simp [Inst.ids] at hid)
    all_goals cases h
  case render fn args o =>
    simp only [uNode] at h
    split at h
    · peel h
      split at h
      · peel h
        split at h
        · split at h
          · rename_i hs; subst hs
            obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .call (HU _ _ _ _ _ hk)
          · obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .fresh (mount_gen P C g f _ _ _ k hk)
        · obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .fresh (mount_gen P C g f _ _ _ k hk)
      · cases h
    · split at h
      · cases E.pure_ok h; exact .fresh (by intro id hid; simp [Inst.ids] at hid)
      · cases h
    · split at h
      · cases E.pure_ok h; exact .fresh (by intro id hid; simp [Inst.ids] at hid)
      · cases h
  case comp name props sn =>
    cases x <;> simp only [uNode] at h
    case comp c0 =>
      peel h
      split at h
      · peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .comp (HU _ _ _ _ _ hk)
      · cases h
    all_goals cases h
  case boundary fl cs =>
    cases x
    case boundary f0 c0 =>
      cases f0 <;> simp only [uNode] at h
      · split at h
        · rename_i c hin
          cases E.pure_ok h
          peel hin
          exact .boundary (uList_step cs hin)
        · split at h
          · split at h
            · peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
              exact .fresh (mount_gen P C g f _ _ _ k hk)
            · cases h
          · cases h
        · cases h
      · split at h
        · split at h
          · peel h
            split at h
            · rename_i c hc
              cases E.pure_ok h
              exact .boundary (HU _ _ _ _ _ hc)
            · peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
              exact .fresh (mount_gen P C g f _ _ _ k hk)
            · cases h
          · cases h
        · cases h
    all_goals (simp only [uNode] at h; cases h)
termination_by sizeOf n
theorem uList_step (ns : List RNode) {p : List Nat} {i : Nat} {sc : Scope V} {is is' : List (Inst V)}
    (h : uList P C g (mount P C g f) (update P C g f) p i sc ns is = .ok is') : StepL g is is' := by
  cases ns with
  | nil =>
    cases is with
    | nil => simp only [uList] at h; cases E.pure_ok h; exact .nil
    | cons => simp only [uList] at h; cases h
  | cons n ns =>
    cases is with
    | nil => simp only [uList] at h; cases h
    | cons x xs =>
      simp only [uList] at h
      obtain ⟨a, ha, h⟩ := E.bind_ok h
      obtain ⟨b, hb, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact .cons (uNode_step n ha) (uList_step ns hb)
termination_by sizeOf ns
end

end

/-- Every update is a step (sec-effects). -/
theorem update_step (g : Nat) : ∀ (f : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode)
    (xs is : List (Inst V)), update P C g f p sc ns xs = .ok is → StepL g xs is
  | 0, _, _, _, _, _, h => by simp only [update] at h; cases h
  | f + 1, _, _, ns, _, _, h => by
    simp only [update] at h
    peel h
    exact uList_step (update_step g f) ns h

end

/-! ## The nodes of a step -/

mutual
theorem step_ids {g : Nat} {x x' : Inst V} : Step g x x' → FreshOr g (Inst.ids x) (Inst.ids x')
  | .fresh h => freshOr_of_new h
  | .text => fun _ h => .inr h
  | .raw => fun _ h => .inr h
  | .elem h => fun id hid => by
    simp only [Inst.ids, List.mem_cons] at hid ⊢
    rcases hid with rfl | hid
    · exact .inr (.inl rfl)
    · exact (stepL_ids h id hid).imp_right .inr
  | .ifb h => stepL_ids h
  | .each hi hf => fun id hid => by
    simp only [Inst.ids, List.mem_append] at hid ⊢
    rcases hid with hid | hid
    · exact (stepI_ids hi id hid).imp_right .inl
    · exact (stepF_ids hf id hid).imp_right .inr
  | .key h => stepL_ids h
  | .await h => stepL_ids h
  | .call h => stepL_ids h
  | .comp h => stepL_ids h
  | .dyn h => stepL_ids h
  | .boundary h => stepL_ids h
theorem stepL_ids {g : Nat} {xs xs' : List (Inst V)} : StepL g xs xs' → FreshOr g (Inst.idsL xs) (Inst.idsL xs')
  | .nil => fun _ h => .inr h
  | .cons h hr => fun id hid => by
    simp only [Inst.idsL, List.mem_append] at hid ⊢
    rcases hid with hid | hid
    · exact (step_ids h id hid).imp_right .inl
    · exact (stepL_ids hr id hid).imp_right .inr
theorem stepI_ids {g : Nat} {items items' : List (Inst V)} : StepI g items items' →
    FreshOr g (Inst.idsL items) (Inst.idsL items')
  | .nil => fun _ h => by cases h
  | .kept hm h hr => fun id hid => by
    simp only [Inst.idsL, Inst.ids, List.mem_append] at hid
    rcases hid with hid | hid
    · exact (stepL_ids h id hid).imp_right (fun h => mem_idsL.mpr ⟨_, hm, h⟩)
    · exact stepI_ids hr id hid
  | .fresh h hr => fun id hid => by
    simp only [Inst.idsL, Inst.ids, List.mem_append] at hid
    rcases hid with hid | hid
    · exact .inl (h id hid)
    · exact stepI_ids hr id hid
theorem stepF_ids {g : Nat} {on on' : Bool} {fb fb' : List (Inst V)} : StepF g on on' fb fb' →
    FreshOr g (Inst.idsL fb) (Inst.idsL fb')
  | .kept h => stepL_ids h
  | .fresh h => freshOr_of_new h
end

/-! ## Destroyed fragments -/

mutual
/-- The update from `x` to `x'` destroys the fragment instance `c` of `x` (markup.element.destroy,
    sec-destroyeffect): a block of `x` shows something else in `x'`, or this holds inside something that is
    kept. -/
inductive Destroys : Inst V → Inst V → List (Inst V) → Prop
  | ifb {b b' : Bool} {c c' : List (Inst V)} : b ≠ b' → Destroys (.ifb b c) (.ifb b' c') c
  | key {k k' : V} {c c' : List (Inst V)} : k ≠ k' → Destroys (.key k c) (.key k' c') c
  | await {b b' : Nat} {c c' : List (Inst V)} : b ≠ b' → Destroys (.await b c) (.await b' c') c
  | call {sid sid' : Nat} {c c' : List (Inst V)} : sid ≠ sid' → Destroys (.call sid c) (.call sid' c') c
  | callNone {sid : Nat} {c : List (Inst V)} : Destroys (.call sid c) .none c
  | dyn {t t' : Option String} {c c' : List (Inst V)} : t ≠ t' → Destroys (.dyn t c) (.dyn t' c') c
  | boundary {f f' : Option V} {c c' : List (Inst V)} : f ≠ f' → Destroys (.boundary f c) (.boundary f' c') c
  | item {items items' fb fb' : List (Inst V)} {on on' : Bool} {k : V} {c : List (Inst V)} : .item k c ∈ items →
      (∀ c', .item k c' ∉ items') → Destroys (.each items on fb) (.each items' on' fb') c
  | fallback {items items' fb fb' : List (Inst V)} : Destroys (.each items true fb) (.each items' false fb') fb
  | inElem {id id' : NodeId} {ns ns' : Ns} {t t' : String} {d d' : EData V} {ks ks' c : List (Inst V)} :
      DestroysL ks ks' c → Destroys (.elem id ns t d ks) (.elem id' ns' t' d' ks') c
  | inIf {b : Bool} {k k' c : List (Inst V)} : DestroysL k k' c → Destroys (.ifb b k) (.ifb b k') c
  | inKey {k : V} {a a' c : List (Inst V)} : DestroysL a a' c → Destroys (.key k a) (.key k a') c
  | inAwait {b : Nat} {a a' c : List (Inst V)} : DestroysL a a' c → Destroys (.await b a) (.await b a') c
  | inCall {sid : Nat} {a a' c : List (Inst V)} : DestroysL a a' c → Destroys (.call sid a) (.call sid a') c
  | inComp {a a' c : List (Inst V)} : DestroysL a a' c → Destroys (.comp a) (.comp a') c
  | inDyn {t : Option String} {a a' c : List (Inst V)} : DestroysL a a' c → Destroys (.dyn t a) (.dyn t a') c
  | inBoundary {f : Option V} {a a' c : List (Inst V)} : DestroysL a a' c →
      Destroys (.boundary f a) (.boundary f a') c
  | inItem {items items' fb fb' : List (Inst V)} {on on' : Bool} {k : V} {a a' c : List (Inst V)} :
      .item k a ∈ items → (∀ b, .item k b ∈ items → b = a) → (∀ b, .item k b ∈ items' → b = a') →
      DestroysL a a' c → Destroys (.each items on fb) (.each items' on' fb') c
  | inFallback {items items' fb fb' c : List (Inst V)} : DestroysL fb fb' c →
      Destroys (.each items true fb) (.each items' true fb') c
/-- `Destroys` in one node of a fragment (markup.element.destroy). -/
inductive DestroysL : List (Inst V) → List (Inst V) → List (Inst V) → Prop
  | here {x x' : Inst V} {xs xs' c : List (Inst V)} : Destroys x x' c → DestroysL (x :: xs) (x' :: xs') c
  | there {x x' : Inst V} {xs xs' c : List (Inst V)} : DestroysL xs xs' c → DestroysL (x :: xs) (x' :: xs') c
end

theorem ids_item {items : List (Inst V)} {k : V} {c : List (Inst V)} (hm : .item k c ∈ items) {id : NodeId}
    (h : id ∈ Inst.idsL c) : id ∈ Inst.idsL items := mem_idsL.mpr ⟨_, hm, h⟩

mutual
theorem destroys_sub {x x' : Inst V} {c : List (Inst V)} : Destroys x x' c → ∀ id ∈ Inst.idsL c, id ∈ Inst.ids x
  | .ifb _, _, h | .key _, _, h | .await _, _, h | .call _, _, h | .callNone, _, h | .dyn _, _, h
  | .boundary _, _, h => h
  | .item hm _, _, h => List.mem_append_left _ (ids_item hm h)
  | .fallback, _, h => List.mem_append_right _ h
  | .inElem hd, id, h => List.mem_cons_of_mem _ (destroysL_sub hd id h)
  | .inIf hd, id, h | .inKey hd, id, h | .inAwait hd, id, h | .inCall hd, id, h | .inComp hd, id, h
  | .inDyn hd, id, h | .inBoundary hd, id, h => destroysL_sub hd id h
  | .inItem hm _ _ hd, id, h => List.mem_append_left _ (ids_item hm (destroysL_sub hd id h))
  | .inFallback hd, id, h => List.mem_append_right _ (destroysL_sub hd id h)
theorem destroysL_sub {xs xs' c : List (Inst V)} : DestroysL xs xs' c → ∀ id ∈ Inst.idsL c, id ∈ Inst.idsL xs
  | .here h, id, hid => List.mem_append_left _ (destroys_sub h id hid)
  | .there h, id, hid => List.mem_append_right _ (destroysL_sub h id hid)
end

/-- Two items of a list with distinct identities that own the same node are the same. -/
theorem item_eq {k k' : V} {c c' : List (Inst V)} {id : NodeId} : ∀ {items : List (Inst V)},
    (Inst.idsL items).Nodup → .item k c ∈ items → .item k' c' ∈ items → id ∈ Inst.idsL c → id ∈ Inst.idsL c' →
      k = k' ∧ c = c'
  | [], _, h, _, _, _ => by cases h
  | x :: xs, hn, h1, h2, i1, i2 => by
    simp only [Inst.idsL, List.nodup_append] at hn
    obtain ⟨_, hx, hd⟩ := hn
    rcases List.mem_cons.mp h1 with e1 | m1 <;> rcases List.mem_cons.mp h2 with e2 | m2
    · rw [← e1] at e2; cases e2; exact ⟨rfl, rfl⟩
    · subst e1; exact absurd rfl (hd id i1 id (ids_item m2 i2))
    · subst e2; exact absurd rfl (hd id i2 id (ids_item m1 i1))
    · exact item_eq hx m1 m2 i1 i2

theorem item_nodup {k : V} {c : List (Inst V)} : ∀ {items : List (Inst V)}, (Inst.idsL items).Nodup →
    .item k c ∈ items → (Inst.idsL c).Nodup
  | [], _, h => by cases h
  | x :: xs, hn, h => by
    simp only [Inst.idsL, List.nodup_append] at hn
    rcases List.mem_cons.mp h with e | m
    · subst e; exact hn.1
    · exact item_nodup hn.2.1 m

/-- A node of an item after the step is new, or a node of the item that it continues. -/
theorem stepI_mem {g : Nat} {id : NodeId} : ∀ {items items' : List (Inst V)}, StepI g items items' →
    id ∈ Inst.idsL items' → id.1 = g ∨ ∃ k c c', .item k c ∈ items ∧ .item k c' ∈ items' ∧ StepL g c c' ∧
      id ∈ Inst.idsL c' ∧ id ∈ Inst.idsL c
  | _, _, .nil, h => by cases h
  | _, _, .kept (k := k) (c := c) (c' := c') hm hs hr, h => by
    simp only [Inst.idsL, Inst.ids, List.mem_append] at h
    rcases h with h | h
    · exact (stepL_ids hs id h).imp_right (fun h' => ⟨k, c, c', hm, List.mem_cons_self .., hs, h, h'⟩)
    · exact (stepI_mem hr h).imp_right (fun ⟨k, c, c', a, b, r⟩ => ⟨k, c, c', a, List.mem_cons_of_mem _ b, r⟩)
  | _, _, .fresh hn hr, h => by
    simp only [Inst.idsL, Inst.ids, List.mem_append] at h
    rcases h with h | h
    · exact .inl (hn id h)
    · exact (stepI_mem hr h).imp_right (fun ⟨k, c, c', a, b, r⟩ => ⟨k, c, c', a, List.mem_cons_of_mem _ b, r⟩)

/-- Proves that a part of an instance is smaller than the instance. -/
local macro "smaller" : tactic => `(tactic| (simp at *; omega))

mutual
theorem destroys_gone {g : Nat} : ∀ (N : Nat) {x x' : Inst V} {c : List (Inst V)}, sizeOf x < N →
    Destroys x x' c → Step g x x' → (Inst.ids x).Nodup → (∀ id ∈ Inst.ids x, id.1 ≠ g) →
      ∀ id ∈ Inst.idsL c, id ∉ Inst.ids x'
  | 0, _, _, _, hN, _, _, _, _, _, _, _ => by omega
  | N + 1, x, x', c, hN, hd, hs, hn, hg, id, hc, hx' => by
    have hx := destroys_sub hd id hc
    cases hs with
    | fresh h => exact hg id hx (h id hx')
    | text => cases hd
    | raw => cases hd
    | elem h =>
      cases hd with
      | inElem hd =>
        simp only [Inst.ids, List.nodup_cons] at hn
        have hk := destroysL_sub hd id hc
        simp only [Inst.ids, List.mem_cons] at hx'
        rcases hx' with rfl | hx'
        · exact hn.1 hk
        · exact destroysL_gone N (by smaller) hd h hn.2 (fun i hi => hg i (List.mem_cons_of_mem _ hi)) id hc hx'
    | ifb h =>
      cases hd with
      | ifb hne => exact hne rfl
      | inIf hd => exact destroysL_gone N (by smaller) hd h hn hg id hc hx'
    | key h =>
      cases hd with
      | key hne => exact hne rfl
      | inKey hd => exact destroysL_gone N (by smaller) hd h hn hg id hc hx'
    | await h =>
      cases hd with
      | await hne => exact hne rfl
      | inAwait hd => exact destroysL_gone N (by smaller) hd h hn hg id hc hx'
    | call h =>
      cases hd with
      | call hne => exact hne rfl
      | inCall hd => exact destroysL_gone N (by smaller) hd h hn hg id hc hx'
    | comp h => cases hd with | inComp hd => exact destroysL_gone N (by smaller) hd h hn hg id hc hx'
    | dyn h =>
      cases hd with
      | dyn hne => exact hne rfl
      | inDyn hd => exact destroysL_gone N (by smaller) hd h hn hg id hc hx'
    | boundary h =>
      cases hd with
      | boundary hne => exact hne rfl
      | inBoundary hd => exact destroysL_gone N (by smaller) hd h hn hg id hc hx'
    | each hi hf =>
      simp only [Inst.ids, List.nodup_append] at hn
      obtain ⟨n1, n2, n3⟩ := hn
      have hgI : ∀ i ∈ Inst.idsL _, i.1 ≠ g := fun i hi => hg i (List.mem_append_left _ hi)
      have hgF : ∀ i ∈ Inst.idsL _, i.1 ≠ g := fun i hi => hg i (List.mem_append_right _ hi)
      simp only [Inst.ids, List.mem_append] at hx'
      cases hd with
      | item hm hno =>
        rcases hx' with hx' | hx'
        · rcases stepI_mem hi hx' with h | ⟨k', a, a', m1, m2, _, _, i2⟩
          · exact hgI id (ids_item hm hc) h
          · obtain ⟨rfl, _⟩ := item_eq n1 hm m1 hc i2
            exact hno _ m2
        · rcases stepF_ids hf id hx' with h | h
          · exact hgI id (ids_item hm hc) h
          · exact n3 id (ids_item hm hc) id h rfl
      | fallback =>
        rcases hx' with hx' | hx'
        · rcases stepI_ids hi id hx' with h | h
          · exact hgF id hc h
          · exact n3 id h id hc rfl
        · cases hf with
          | fresh h => exact hgF id hc (h id hx')
      | inItem hm hu hu' hd =>
        have ha := destroysL_sub hd id hc
        rcases hx' with hx' | hx'
        · rcases stepI_mem hi hx' with h | ⟨k', b, b', m1, m2, hst, i1, i2⟩
          · exact hgI id (ids_item hm ha) h
          · obtain ⟨rfl, rfl⟩ := item_eq n1 hm m1 ha i2
            have := hu' _ m2; subst this
            have hna : (Inst.idsL _).Nodup := item_nodup n1 hm
            have hlt := List.sizeOf_lt_of_mem hm
            simp only [Inst.item.sizeOf_spec] at hlt
            exact destroysL_gone N (by smaller) hd hst hna (fun i hi => hgI i (ids_item hm hi)) id hc i1
        · rcases stepF_ids hf id hx' with h | h
          · exact hgI id (ids_item hm ha) h
          · exact n3 id (ids_item hm ha) id h rfl
      | inFallback hd =>
        have ha := destroysL_sub hd id hc
        rcases hx' with hx' | hx'
        · rcases stepI_ids hi id hx' with h | h
          · exact hgF id ha h
          · exact n3 id h id ha rfl
        · cases hf with
          | kept h => exact destroysL_gone N (by smaller) hd h n2 hgF id hc hx'
          | fresh h => exact hgF id ha (h id hx')
theorem destroysL_gone {g : Nat} : ∀ (N : Nat) {xs xs' c : List (Inst V)}, sizeOf xs < N →
    DestroysL xs xs' c → StepL g xs xs' → (Inst.idsL xs).Nodup → (∀ id ∈ Inst.idsL xs, id.1 ≠ g) →
      ∀ id ∈ Inst.idsL c, id ∉ Inst.idsL xs'
  | 0, _, _, _, hN, _, _, _, _, _, _, _ => by omega
  | N + 1, xs, xs', c, hN, hd, hs, hn, hg, id, hc, hx' => by
    cases hs with
    | nil => cases hd
    | cons h hr =>
      simp only [Inst.idsL, List.nodup_append] at hn
      obtain ⟨n1, n2, n3⟩ := hn
      simp only [Inst.idsL, List.mem_append] at hx'
      cases hd with
      | here hd =>
        have ha := destroys_sub hd id hc
        rcases hx' with hx' | hx'
        · exact destroys_gone N (by smaller) hd h n1 (fun i hi => hg i (List.mem_append_left _ hi)) id hc hx'
        · rcases stepL_ids hr id hx' with e | e
          · exact hg id (List.mem_append_left _ ha) e
          · exact n3 id ha id e rfl
      | there hd =>
        have ha := destroysL_sub hd id hc
        rcases hx' with hx' | hx'
        · rcases step_ids h id hx' with e | e
          · exact hg id (List.mem_append_right _ ha) e
          · exact n3 id e id ha rfl
        · exact destroysL_gone N (by smaller) hd hr n2 (fun i hi => hg i (List.mem_append_right _ hi)) id hc hx'
end

/-! ## The DOM nodes -/

mutual
/-- The identities of a DOM node and of what it contains, children and template contents
    (sec-annex-d-render-dom). -/
def nodeIds : DomNode V → List NodeId
  | .text id _ | .raw id _ | .comment id _ => [id]
  | .elem id _ _ _ _ cs ts => id :: (nodeIdsL cs ++ nodeIdsL ts)
/-- `nodeIds` for a list of nodes (sec-annex-d-render-dom). -/
def nodeIdsL : List (DomNode V) → List NodeId
  | [] => []
  | x :: xs => nodeIds x ++ nodeIdsL xs
end

theorem nodeIdsL_append (a b : List (DomNode V)) : nodeIdsL (a ++ b) = nodeIdsL a ++ nodeIdsL b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [nodeIdsL, ih, List.append_assoc]

theorem mkNode_ids {id : NodeId} {ns : Ns} {t : String} {d : EData V} {c : List (DomNode V)} :
    ∀ i ∈ nodeIds (mkNode id ns t d c), i = id ∨ i ∈ nodeIdsL c := by
  intro i h
  unfold mkNode at h
  split at h
  · simp only [nodeIds, List.mem_singleton] at h; exact .inl h
  · split at h <;> simpa [nodeIds, nodeIdsL] using h

mutual
theorem dom_ids : ∀ x : Inst V, ∀ i ∈ nodeIdsL (dom x), i ∈ Inst.ids x
  | .text .., i, h => by simpa [dom, nodeIdsL, nodeIds, Inst.ids] using h
  | .raw .., i, h => by simpa [dom, nodeIdsL, nodeIds, Inst.ids] using h
  | .none, i, h => by simp [dom, nodeIdsL] at h
  | .elem id ns t d cs, i, h => by
    simp only [dom, nodeIdsL, List.append_nil] at h
    rcases mkNode_ids i h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (domL_ids cs i h)
  | .ifb _ c, i, h | .key _ c, i, h | .await _ c, i, h | .call _ c, i, h | .comp c, i, h
  | .boundary _ c, i, h | .item _ c, i, h => domL_ids c i h
  | .each items _ fb, i, h => by
    simp only [dom, nodeIdsL_append, List.mem_append] at h
    simp only [Inst.ids, List.mem_append]
    exact h.imp (domL_ids items i) (domL_ids fb i)
  | .dyn t [], i, h => by simp [dom, nodeIdsL] at h
  | .dyn t (.elem id ns t' d cs :: []), i, h => by
    simp only [dom, nodeIdsL, nodeIds, List.append_nil, List.mem_cons] at h
    simp only [Inst.ids, Inst.idsL, List.append_nil, List.mem_cons]
    exact h.imp_right (domL_ids cs i)
  | .dyn t (x :: y :: r), i, h => by
    have e : dom (.dyn t (x :: y :: r)) = [] := by cases x <;> rfl
    rw [e] at h; cases h
  | .dyn t [.text ..], i, h => by simp [dom, nodeIdsL] at h
  | .dyn t [.raw ..], i, h => by simp [dom, nodeIdsL] at h
  | .dyn t [.none], i, h => by simp [dom, nodeIdsL] at h
  | .dyn t [.ifb ..], i, h => by simp [dom, nodeIdsL] at h
  | .dyn t [.each ..], i, h => by simp [dom, nodeIdsL] at h
  | .dyn t [.item ..], i, h => by simp [dom, nodeIdsL] at h
  | .dyn t [.key ..], i, h => by simp [dom, nodeIdsL] at h
  | .dyn t [.await ..], i, h => by simp [dom, nodeIdsL] at h
  | .dyn t [.call ..], i, h => by simp [dom, nodeIdsL] at h
  | .dyn t [.comp ..], i, h => by simp [dom, nodeIdsL] at h
  | .dyn t [.dyn ..], i, h => by simp [dom, nodeIdsL] at h
  | .dyn t [.boundary ..], i, h => by simp [dom, nodeIdsL] at h
theorem domL_ids : ∀ is : List (Inst V), ∀ i ∈ nodeIdsL (domL is), i ∈ Inst.idsL is
  | [], i, h => by simp [domL, nodeIdsL] at h
  | x :: xs, i, h => by
    simp only [domL, nodeIdsL_append, List.mem_append] at h
    simp only [Inst.idsL, List.mem_append]
    exact h.imp (dom_ids x i) (domL_ids xs i)
end

/-- **The elements of a destroyed fragment are removed from the document** (markup.element.destroy): for
    every instance that a run reaches and every later update of it, if the update destroys the fragment
    instance `c`, at any depth, then no DOM node of `c` (its elements, and every node below them) is a DOM
    node of the instance after the update, wherever in it. The hypotheses are those of ECMAScript's
    SameValueZero, which the keys of the each blocks need. -/
theorem destroyed_removed {P : SvelteRender.Prog} {C : RCtx V}
    (HSV : ∀ a b, C.sameValueZero a b = true → C.sameValueZero b a = true)
    (HTR : ∀ a b c, C.sameValueZero a b = true → C.sameValueZero b c = true → C.sameValueZero a c = true)
    {n : Nat} {p : List Nat} {ns : List RNode} {g g' : Nat} {is is' c : List (Inst V)} {sc : Scope V}
    (h : Reach P C n p ns g is) (hlt : g < g') (hu : update P C g' n p sc ns is = .ok is')
    (hd : DestroysL is is' c) : ∀ id ∈ nodeIdsL (domL c), id ∉ nodeIdsL (domL is') := by
  intro id hc hi
  have hn := (BlkKeep.reach_inv P C HSV HTR h).2
  refine destroysL_gone _ (Nat.lt_succ_self _) hd (update_step g' n p sc ns is is' hu) hn (fun i hi => ?_) id (domL_ids c id hc)
    (domL_ids is' id hi)
  have := reach_gen P C h i hi
  omega

/-- **Unmounting the component removes all its nodes** (markup.element.destroy, sec-unmount step 5): the
    target has exactly the nodes that it had before the mount, however many nodes the component has when it
    is unmounted. -/
theorem unmount_removes {α : Type} (target : List (Comp.TNode α)) (root : Nat) (is : List (Inst V))
    (anchor : Option Nat) (h : ∀ x ∈ target, x.of root = false) :
    Comp.unmountTarget (Comp.mountTarget target root (domL is).length anchor) root = target :=
  Comp.unmount_mount target root _ anchor h

end SvelteElements.Pkg02Markup08
