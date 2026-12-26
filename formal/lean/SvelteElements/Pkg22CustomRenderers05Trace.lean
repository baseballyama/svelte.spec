/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-05": what happens to each element in a run.

  `up_evo`: one update creates, updates or destroys each element at most once, and the elements of the new
  trees are those that it created or updated. `run_life`: in every run, what happened to an element is a
  *life*: a creation, updates, calls of the functions of `on`, and at most one destruction; the state of a
  mounted element is the one that this gives. The requirements are then theorems about lives
  (`Pkg22CustomRenderers05Life.lean`).
-/
import SvelteElements.Pkg22CustomRenderers05Call

namespace SvelteElements.Pkg22CustomRenderers05

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteElements (NewKind Rd place)
open SvelteElements.Pkg22CustomRenderers03
open SvelteElements.Pkg22CustomRenderers04

set_option autoImplicit false

variable {V : Type} (c : CfgE V)

/-! ## The elements in the steps of an update -/

/-- The element after a step that creates or updates it. -/
def after : Step V → Option (El V)
  | .el r (.new x ev) => some ⟨r, x, (elUpd c x ElSt.init ev).2⟩
  | .el r (.upd x st ev) => some ⟨r, x, (elUpd c x st ev).2⟩
  | _ => none

/-- The element before a step that updates or destroys it. -/
def before : Step V → Option (El V)
  | .el r (.upd x st _) | .el r (.del x st) => some ⟨r, x, st⟩
  | _ => none

/-- The element that a step creates. -/
def born : Step V → Option Nat
  | .el _ (.new x _) => some x
  | _ => none

/-- The element that a step is about. -/
def subj : Step V → Option Nat
  | .el _ (.new x _) | .el _ (.upd x _ _) | .el _ (.del x _) | .el _ (.off x _ _ _) => some x
  | .node _ _ => none

/-- A step of an update: no call of a function of `on`, and an update keeps the start tag. -/
def Good : Step V → Prop
  | .el _ (.off _ _ _ _) => False
  | .el _ (.upd _ st ev) => sameTag st.src ev = true
  | _ => True

mutual
/-- What the start tags of the elements of a tree in content of `r` say about listeners, in document
    order, with their renderers. -/
def tags (r : Rd) : T V (Evs V) → List (Rd × Evs V)
  | .text _ _ _ | .comment _ _ _ _ => []
  | .elem _ ev n _ cs => (r, ev) :: tagsL (under r n) cs
/-- `tags` for a list. -/
def tagsL (r : Rd) : List (T V (Evs V)) → List (Rd × Evs V)
  | [] => []
  | t :: ts => tags r t ++ tagsL r ts
end

/-- What an update does to the elements: from `old` to `new`. -/
structure Evo (old new : List (El V)) (tg : List (Rd × Evs V)) (ss : List (Step V)) (len len' : Nat) : Prop where
  le : len ≤ len'
  aft : ss.filterMap (after c) = new
  bef : (ss.filterMap before).Perm old
  nd : (ss.filterMap born).Nodup
  bd : ∀ x ∈ ss.filterMap born, len ≤ x ∧ x < len'
  good : ∀ s ∈ ss, Good s
  src : new.map (fun e => (e.r, e.st.src)) = tg

variable {c}

theorem Evo.append {o1 o2 n1 n2 : List (El V)} {t1 t2 : List (Rd × Evs V)} {s1 s2 : List (Step V)} {a b d : Nat}
    (h1 : Evo c o1 n1 t1 s1 a b) (h2 : Evo c o2 n2 t2 s2 b d) :
    Evo c (o1 ++ o2) (n1 ++ n2) (t1 ++ t2) (s1 ++ s2) a d where
  le := Nat.le_trans h1.le h2.le
  aft := by rw [List.filterMap_append, h1.aft, h2.aft]
  bef := by rw [List.filterMap_append]; exact h1.bef.append h2.bef
  nd := by
    rw [List.filterMap_append, List.nodup_append]
    refine ⟨h1.nd, h2.nd, fun x hx y hy hxy => ?_⟩
    have := h1.bd x hx; have := h2.bd y hy; omega
  bd := by
    intro x hx
    rw [List.filterMap_append, List.mem_append] at hx
    have := h1.le; have := h2.le
    rcases hx with hx | hx
    · have := h1.bd x hx; omega
    · have := h2.bd x hx; omega
  good := by
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact h1.good s h
    · exact h2.good s h
  src := by rw [List.map_append, h1.src, h2.src]

/-- Steps about nodes only. -/
theorem Evo.nodes {ss : List (Step V)} {a b : Nat} (h : ∀ s ∈ ss, ∃ r q, s = Step.node r q) (hl : a ≤ b) :
    Evo c [] [] [] ss a b := by
  have hf : ∀ {β : Type} (f : Step V → Option β), (∀ r q, f (.node r q) = none) → ss.filterMap f = [] := by
    intro β f hf
    rw [List.filterMap_eq_nil_iff]
    intro s hs; obtain ⟨r, q, rfl⟩ := h s hs; exact hf r q
  refine ⟨hl, hf _ fun _ _ => rfl, by rw [hf _ fun _ _ => rfl], by rw [hf _ fun _ _ => rfl]; exact List.nodup_nil, ?_, ?_, rfl⟩
  · rw [hf _ fun _ _ => rfl]; intro x hx; cases hx
  · intro s hs; obtain ⟨r, q, rfl⟩ := h s hs; trivial

theorem destroy_evo (r : Rd) (avail : List (M V)) (len : Nat) :
    Evo c (eltsL r avail) [] [] (avail.flatMap (destroy r)) len len := by
  induction avail with
  | nil => exact Evo.nodes (by simp) (Nat.le_refl _)
  | cons o os ih =>
    have h1 : Evo c (elts r o) [] [] (destroy r o) len len := by
      have h2 : Evo c (elts r o) [] [] ((elts r o).map fun e => Step.el e.r (.del e.x e.st)) len len := by
        have hb : ((elts r o).map fun e => Step.el e.r (.del e.x e.st)).filterMap born = [] := by
          rw [List.filterMap_map, List.filterMap_eq_nil_iff]; intro _ _; rfl
        refine ⟨Nat.le_refl _, ?_, ?_, by rw [hb]; exact List.nodup_nil, (by rw [hb]; intro _ h; cases h), ?_, rfl⟩
        · rw [List.filterMap_map, List.filterMap_eq_nil_iff]; intro _ _; rfl
        · rw [List.filterMap_map]
          have : (before ∘ fun e : El V => Step.el e.r (.del e.x e.st)) = some := by funext e; rfl
          rw [this, List.filterMap_some]
        · intro s hs; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hs; trivial
      have h3 := h2.append (Evo.nodes (c := c) (ss := [.node r (.remove o.at.1)]) (a := len) (b := len) (by simp) (Nat.le_refl _))
      simpa [destroy] using h3
    simpa [eltsL] using h1.append ih

/-- A step that creates or updates an element. -/
theorem Evo.one_new (r : Rd) (ev : Evs V) (len : Nat) :
    Evo c [] [⟨r, len, (elUpd c len ElSt.init ev).2⟩] [(r, ev)] [.el r (.new len ev)] len (len + 1) :=
  ⟨by omega, rfl, .refl _, by simp [born], by simp [born], by simp [Good], rfl⟩

theorem Evo.one_upd (r : Rd) (x : Nat) (st : ElSt V) (ev : Evs V) (h : sameTag st.src ev = true) (len : Nat) :
    Evo c [⟨r, x, st⟩] [⟨r, x, (elUpd c x st ev).2⟩] [(r, ev)] [.el r (.upd x st ev)] len len :=
  ⟨by omega, rfl, .refl _, List.nodup_nil, (by intro _ hx; cases hx), by simpa [Good] using h, rfl⟩

theorem pickE_perm (t : T V (Evs V)) : ∀ (os : List (M V)),
    (((pickE c t os).1).toList ++ (pickE c t os).2).Perm os ∧ ∀ o, (pickE c t os).1 = some o → compatE c o t = true
  | [] => by simp [pickE]
  | o :: os => by
    unfold pickE
    split
    · rename_i h; exact ⟨by simp, by rintro o' ⟨⟩; exact h⟩
    · obtain ⟨h1, h2⟩ := pickE_perm t os
      exact ⟨List.perm_middle.trans (h1.cons o), h2⟩

theorem eltsL_append (r : Rd) (a b : List (M V)) : eltsL r (a ++ b) = eltsL r a ++ eltsL r b := by
  induction a with
  | nil => rfl
  | cons t ts ih => simp [eltsL, ih]

theorem eltsL_perm (r : Rd) {a b : List (M V)} (h : a.Perm b) : (eltsL r a).Perm (eltsL r b) := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih => exact ih.append_left _
  | swap x y l =>
    simp only [eltsL, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ h1 h2 => exact h1.trans h2

/-- The attribute calls of an element are about nodes. -/
theorem ops_nodes (r : Rd) (x : Nat) (l : List (AOp V)) : ∀ s ∈ l.map (fun b => Step.node r (b.call x)), ∃ r q, s = Step.node r q := by
  intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; exact ⟨_, _, rfl⟩

theorem Evo.perm {o o' n : List (El V)} {t : List (Rd × Evs V)} {s : List (Step V)} {a b : Nat}
    (h : Evo c o n t s a b) (hp : o.Perm o') : Evo c o' n t s a b :=
  ⟨h.le, h.aft, h.bef.trans hp, h.nd, h.bd, h.good, h.src⟩

mutual
/-- **One update and the elements** (`Evo`): of a node, … -/
theorem upT_evo (r : Rd) (p : Nat) (o : Option (M V)) (t : T V (Evs V)) (len : Nat)
    (hc : ∀ o', o = some o' → compatE c o' t = true) :
    Evo c (eltsL r o.toList) (elts r (upT c r p o t len).lay) (tags r t) (upT c r p o t len).steps len (upT c r p o t len).len := by
  cases t with
  | text k ev s =>
    cases o with
    | none => exact Evo.nodes (by simp [upT]) (by simp [upT])
    | some o =>
      cases o with
      | text k0 a s0 =>
        refine Evo.nodes (fun s hs => ?_) (by simp [upT])
        simp only [upT] at hs
        split at hs <;> simp at hs
        · exact ⟨_, _, hs⟩
        · rcases hs with rfl | rfl <;> exact ⟨_, _, rfl⟩
      | comment => have := hc _ rfl; simp [compatE, compat, shell] at this
      | elem => have := hc _ rfl; simp [compatE, compat, shell] at this
  | comment k ev m d =>
    cases o with
    | none => exact Evo.nodes (by simp [upT]) (by simp [upT])
    | some o =>
      cases o with
      | comment k0 a m0 d0 => exact Evo.nodes (by simp [upT]) (by simp [upT])
      | text => have := hc _ rfl; simp [compatE, compat, shell] at this
      | elem => have := hc _ rfl; simp [compatE, compat, shell] at this
  | elem k ev n as cs =>
    cases o with
    | none =>
      have h := ((Evo.nodes (c := c) (ss := Step.node r (.create false (.element n)) ::
          (ops c.x.base [] as).map fun b => .node r (b.call len)) (a := len) (b := len) (by
            intro s hs
            rcases List.mem_cons.mp hs with rfl | hs
            · exact ⟨_, _, rfl⟩
            · exact ops_nodes r len _ s hs) (Nat.le_refl _)).append (Evo.one_new r ev len)).append
        ((upL_evo (under r n) len [] cs (len + 1)).append
          (Evo.nodes (c := c) (ss := [.node r (.insert p len)]) (by simp) (Nat.le_refl _)))
      simpa [upT, elts, eltsL, tags] using h
    | some o =>
      cases o with
      | text => have := hc _ rfl; simp [compatE, compat, shell] at this
      | comment => have := hc _ rfl; simp [compatE, compat, shell] at this
      | elem k0 a n0 as0 cs0 =>
        have hc := hc _ rfl
        simp only [compatE, compat, shell, T.at, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨_, rfl⟩, htag⟩ := hc
        have h := ((Evo.nodes (c := c) (ss := (ops c.x.base as0 as).map fun b => .node r (b.call a.1))
            (a := len) (b := len) (ops_nodes r a.1 _) (Nat.le_refl _)).append (Evo.one_upd r a.1 a.2 ev htag len)).append
          ((upL_evo (under r n0) a.1 cs0 cs len).append
            (Evo.nodes (c := c) (ss := [.node r (.insert p a.1)]) (by simp) (Nat.le_refl _)))
        simpa [upT, elts, eltsL, tags] using h
/-- … and of the children of a node. -/
theorem upL_evo (r : Rd) (p : Nat) (avail : List (M V)) (ts : List (T V (Evs V))) (len : Nat) :
    Evo c (eltsL r avail) (eltsL r (upL c r p avail ts len).lay) (tagsL r ts) (upL c r p avail ts len).steps len
      (upL c r p avail ts len).len := by
  cases ts with
  | nil => simpa [upL, eltsL, tagsL] using destroy_evo r avail len
  | cons t ts =>
    obtain ⟨h1, h2⟩ := pickE_perm (c := c) t avail
    have h := (upT_evo r p (pickE c t avail).1 t len h2).append (upL_evo r p (pickE c t avail).2 ts _)
    rw [← eltsL_append] at h
    simpa [upL, eltsL, tagsL] using h.perm (eltsL_perm r h1)
end

/-! ## Lives -/

/-- What happened to the element `x` in a list of steps, with the renderers. -/
def onEl (x : Nat) (ss : List (Step V)) : List (Rd × ElEv V) := ss.filterMap fun s => match s with
  | .el r e => if subj s = some x then some (r, e) else none
  | .node _ _ => none

variable (c)

/-- **A life of the element `x`** of the renderer `r`: what can happen to it, the state of its listeners, and
    whether it is mounted. -/
inductive Life (r : Rd) (x : Nat) : List (Rd × ElEv V) → ElSt V → Bool → Prop where
  | new (ev : Evs V) : Life r x [(r, .new x ev)] (elUpd c x ElSt.init ev).2 true
  | upd {l : List (Rd × ElEv V)} {st : ElSt V} (ev : Evs V) (h : Life r x l st true) (hs : sameTag st.src ev = true) :
      Life r x (l ++ [(r, .upd x st ev)]) (elUpd c x st ev).2 true
  | del {l : List (Rd × ElEv V)} {st : ElSt V} (h : Life r x l st true) : Life r x (l ++ [(r, .del x st)]) st false
  | off {l : List (Rd × ElEv V)} {st : ElSt V} {b : Bool} (g i : Nat) (h : Life r x l st b) :
      Life r x (l ++ [(r, .off x st g i)]) st b

/-- What holds in every state of a run: the elements that are mounted or were destroyed are distinct, and
    each has a life; nothing happened to any other variable. -/
structure Lives (r : Rd) (s : RunSt V) : Prop where
  alive : ∀ e ∈ eltsL r s.lay, Life c e.r e.x (onEl e.x s.tr) e.st true
  dead : ∀ e ∈ s.dead, Life c e.r e.x (onEl e.x s.tr) e.st false
  nodup : ((eltsL r s.lay ++ s.dead).map (·.x)).Nodup
  below : ∀ e ∈ eltsL r s.lay ++ s.dead, e.x < s.len
  only : ∀ x, onEl x s.tr ≠ [] → ∃ e ∈ eltsL r s.lay ++ s.dead, e.x = x

variable {c}

theorem onEl_append (x : Nat) (a b : List (Step V)) : onEl x (a ++ b) = onEl x a ++ onEl x b :=
  List.filterMap_append ..

/-- With distinct subjects, exactly one thing happens to the subject of a step. -/
theorem onEl_one : ∀ {ss : List (Step V)} {r : Rd} {e : ElEv V} {x : Nat}, (ss.filterMap subj).Nodup →
    Step.el r e ∈ ss → subj (Step.el r e) = some x → onEl x ss = [(r, e)]
  | s :: ss, r, e, x, hn, hm, hx => by
    have hnil : ∀ {ss : List (Step V)}, x ∉ ss.filterMap subj → onEl x ss = [] := by
      intro ss h
      rw [onEl, List.filterMap_eq_nil_iff]
      intro s hs
      cases s with
      | node => rfl
      | el r' e' =>
        have : subj (Step.el r' e') ≠ some x := fun h' => h (List.mem_filterMap.mpr ⟨_, hs, h'⟩)
        simp [this]
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp only [List.filterMap_cons, hx, List.nodup_cons] at hn
      have := hnil hn.1
      unfold onEl at this ⊢
      simp only [List.filterMap_cons, hx, ite_true, this]
    · have hx' : x ∈ ss.filterMap subj := List.mem_filterMap.mpr ⟨_, hm', hx⟩
      clear hm
      cases s with
      | node => exact onEl_one (ss := ss) (by simpa [List.filterMap_cons, subj] using hn) hm' hx
      | el r' e' =>
        cases hs : subj (Step.el r' e') with
        | none =>
          rw [List.filterMap_cons, hs] at hn
          have := onEl_one hn hm' hx
          unfold onEl at this ⊢
          simp only [List.filterMap_cons, hs]
          simpa using this
        | some y =>
          rw [List.filterMap_cons, hs, List.nodup_cons] at hn
          have hy : y ≠ x := fun h => hn.1 (h ▸ hx')
          have := onEl_one hn.2 hm' hx
          unfold onEl at this ⊢
          simp only [List.filterMap_cons, hs, Option.some.injEq, hy, ite_false]
          exact this

theorem onEl_nil {ss : List (Step V)} {x : Nat} (h : x ∉ ss.filterMap subj) : onEl x ss = [] := by
  rw [onEl, List.filterMap_eq_nil_iff]
  intro s hs
  cases s with
  | node => rfl
  | el r' e' =>
    have : subj (Step.el r' e') ≠ some x := fun h' => h (List.mem_filterMap.mpr ⟨_, hs, h'⟩)
    simp [this]

/-- The subjects of an update: the elements before it and the created ones. -/
theorem subj_perm : ∀ (ss : List (Step V)), (∀ s ∈ ss, Good s) →
    (ss.filterMap subj).Perm ((ss.filterMap before).map (·.x) ++ ss.filterMap born)
  | [], _ => .refl _
  | s :: ss, hg => by
    have ih := subj_perm ss fun s hs => hg s (List.mem_cons_of_mem _ hs)
    have h1 := hg s List.mem_cons_self
    cases s with
    | node r a => simpa [List.filterMap_cons, subj, before, born] using ih
    | el r e =>
      cases e with
      | new x ev =>
        simp only [List.filterMap_cons, subj, before, born]
        exact (ih.cons x).trans List.perm_middle.symm
      | upd x st ev => simpa [List.filterMap_cons, subj, before, born] using ih
      | del x st => simpa [List.filterMap_cons, subj, before, born] using ih
      | off => exact absurd h1 id

theorem mem_deadOf {ss : List (Step V)} {e : El V} : e ∈ deadOf ss ↔ Step.el e.r (.del e.x e.st) ∈ ss := by
  induction ss with
  | nil => simp [deadOf]
  | cons s ss ih =>
    cases s with
    | node r a => simp [deadOf, ih]
    | el r e' =>
      cases e' with
      | del x st =>
        simp only [deadOf, List.mem_cons, ih, Step.el.injEq, ElEv.del.injEq]
        constructor
        · rintro (rfl | h)
          · exact .inl ⟨rfl, rfl, rfl⟩
          · exact .inr h
        · rintro (⟨h1, h2, h3⟩ | h)
          · exact .inl (by cases e; simp_all)
          · exact .inr h
      | _ => simp [deadOf, ih]

theorem deadOf_ids (ss : List (Step V)) :
    ((ss.filterMap (after c) ++ deadOf ss).map (·.x)).Perm (ss.filterMap fun s => match s with
      | .el _ (.off _ _ _ _) => none
      | s => subj s) := by
  induction ss with
  | nil => exact .refl _
  | cons s ss ih =>
    cases s with
    | node r a => simpa [List.filterMap_cons, after, subj, deadOf] using ih
    | el r e =>
      cases e with
      | new x ev => simpa [List.filterMap_cons, after, subj, deadOf] using ih
      | upd x st ev => simpa [List.filterMap_cons, after, subj, deadOf] using ih
      | del x st =>
        simp only [List.filterMap_cons, after, subj, deadOf, List.map_append, List.map_cons] at ih ⊢
        exact List.perm_middle.trans (ih.cons x)
      | off => simpa [List.filterMap_cons, after, subj, deadOf] using ih

theorem ids_unique {l : List (El V)} (h : (l.map (·.x)).Nodup) {a b : El V} (ha : a ∈ l) (hb : b ∈ l) (hx : a.x = b.x) :
    a = b := by
  induction l with
  | nil => cases ha
  | cons e l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
    · rw [h1, h2]
    · exact absurd (h1 ▸ hx).symm (h.1 b h2)
    · exact absurd (h2 ▸ hx) (h.1 a h1)
    · exact ih h.2 h1 h2

theorem step_lives (r : Rd) (p : Nat) {s : RunSt V} (h : Lives c r s) (i : Inp V) : Lives c r (stepR c r p s i) := by
  cases i with
  | off x g i =>
    simp only [stepR]
    cases he : findEl x (eltsL r s.lay ++ s.dead) with
    | none => exact h
    | some e =>
      dsimp only
      have hm := List.mem_of_find?_eq_some he
      have hsame : ∀ e' ∈ eltsL r s.lay ++ s.dead, ∀ {b}, Life c e'.r e'.x (onEl e'.x s.tr) e'.st b →
          Life c e'.r e'.x (onEl e'.x (s.tr ++ [.el e.r (.off e.x e.st g i)])) e'.st b := by
        intro e' he' b hl
        rw [onEl_append]
        by_cases hx : e.x = e'.x
        · cases ids_unique h.nodup hm he' hx
          have : onEl e.x [Step.el e.r (.off e.x e.st g i)] = [(e.r, .off e.x e.st g i)] := by simp [onEl, subj]
          rw [this]
          exact hl.off g i
        · have : onEl e'.x [Step.el e.r (.off e.x e.st g i)] = [] := by simp [onEl, subj, hx]
          rw [this, List.append_nil]
          exact hl
      refine ⟨fun e' he' => hsame e' (List.mem_append_left _ he') (h.alive e' he'),
        fun e' he' => hsame e' (List.mem_append_right _ he') (h.dead e' he'), h.nodup, h.below, fun y hy => ?_⟩
      rw [onEl_append] at hy
      by_cases h1 : onEl y s.tr = []
      · have : e.x = y := by
          rw [h1, List.nil_append] at hy
          by_cases hx : e.x = y
          · exact hx
          · exact absurd (by simp [onEl, subj, hx]) hy
        exact ⟨e, hm, this⟩
      · exact h.only y h1
  | «show» ts =>
    have E := upL_evo (c := c) r p s.lay ts s.len
    have hlay : (stepR c r p s (.show ts)).lay = (upL c r p s.lay ts s.len).lay := rfl
    simp only [stepR]
    generalize upL c r p s.lay ts s.len = u at E hlay
    have hnd := h.nodup
    rw [List.map_append, List.nodup_append] at hnd
    obtain ⟨n1, n2, n3⟩ := hnd
    have hbef : ∀ x, x ∈ (u.steps.filterMap before).map (·.x) → ∃ e ∈ eltsL r s.lay, e.x = x := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact ⟨e, E.bef.mem_iff.mp he, rfl⟩
    have hs := subj_perm u.steps E.good
    have hsubj : (u.steps.filterMap subj).Nodup := by
      rw [hs.nodup_iff, List.nodup_append]
      refine ⟨(E.bef.map _).nodup_iff.mpr n1, E.nd, fun x hx y hy hxy => ?_⟩
      obtain ⟨e, he, rfl⟩ := hbef x hx
      have := h.below e (List.mem_append_left _ he)
      have := (E.bd y hy).1
      omega
    -- the elements that exist have a life before
    have hold : ∀ e : El V, e ∈ u.steps.filterMap before → Life c e.r e.x (onEl e.x s.tr) e.st true :=
      fun e he => h.alive e (E.bef.mem_iff.mp he)
    have hfresh : ∀ x ∈ u.steps.filterMap born, onEl x s.tr = [] := by
      intro x hx
      by_cases h1 : onEl x s.tr = []
      · exact h1
      · obtain ⟨e, he, rfl⟩ := h.only x h1
        have := h.below e he; have := (E.bd _ hx).1; omega
    have hcase : ∀ y, y ∈ u.steps.filterMap subj → y ∈ (eltsL r s.lay).map (·.x) ∨ s.len ≤ y ∧ y < u.len := by
      intro y hy
      rcases List.mem_append.mp (hs.mem_iff.mp hy) with hy | hy
      · obtain ⟨e, he, rfl⟩ := hbef y hy; exact .inl (List.mem_map_of_mem he)
      · exact .inr (E.bd y hy)
    have hids := deadOf_ids (c := c) u.steps
    have hf : (u.steps.filterMap fun s => match s with
      | .el _ (.off _ _ _ _) => none
      | s => subj s) = u.steps.filterMap subj := by
      have hg := E.good
      revert hg
      generalize u.steps = l
      intro hg
      induction l with
      | nil => rfl
      | cons a l ih =>
        have ih := ih fun s hs => hg s (List.mem_cons_of_mem _ hs)
        rw [List.filterMap_cons, List.filterMap_cons, ih]
        cases a with
        | node => rfl
        | el r e =>
          cases e with
          | off => exact absurd (hg _ List.mem_cons_self) id
          | _ => rfl
    rw [hf, E.aft] at hids
    refine ⟨fun e he => ?_, fun e he => ?_, ?_, fun e he => ?_, fun y hy => ?_⟩
    · dsimp only at he ⊢
      rw [← E.aft] at he
      obtain ⟨st, h1, h2⟩ := List.mem_filterMap.mp he
      rw [onEl_append]
      cases st with
      | node => cases h2
      | el r' e' =>
        cases e' with
        | new x ev =>
          cases h2
          rw [onEl_one hsubj h1 rfl, hfresh x (List.mem_filterMap.mpr ⟨_, h1, rfl⟩)]
          exact .new ev
        | upd x st ev =>
          cases h2
          rw [onEl_one hsubj h1 rfl]
          exact (hold ⟨r', x, st⟩ (List.mem_filterMap.mpr ⟨_, h1, rfl⟩)).upd ev (E.good _ h1)
        | del => cases h2
        | off => cases h2
    · dsimp only at he ⊢
      rw [onEl_append]
      rcases List.mem_append.mp he with he | he
      · have : onEl e.x u.steps = [] := onEl_nil fun hx => by
          rcases hcase _ hx with hx | hx
          · exact n3 _ hx _ (List.mem_map_of_mem he) rfl
          · have := h.below e (List.mem_append_right _ he); omega
        rw [this, List.append_nil]
        exact h.dead e he
      · have h1 := mem_deadOf.mp he
        rw [onEl_one hsubj h1 rfl]
        exact (hold e (List.mem_filterMap.mpr ⟨_, h1, rfl⟩)).del
    · dsimp only
      have h1 : ((eltsL r u.lay ++ (s.dead ++ deadOf u.steps)).map (·.x)).Perm
          (s.dead.map (·.x) ++ (eltsL r u.lay ++ deadOf u.steps).map (·.x)) := by
        simp only [List.map_append, ← List.append_assoc]
        exact List.perm_append_comm.append_right _
      rw [h1.nodup_iff, List.nodup_append]
      refine ⟨n2, hids.nodup_iff.mpr hsubj, fun x hx y hy hxy => ?_⟩
      subst hxy
      rcases hcase _ (hids.mem_iff.mp hy) with hy | hy
      · exact n3 _ hy _ hx rfl
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        have := h.below e (List.mem_append_right _ he); omega
    · dsimp only at he ⊢
      have hle := E.le
      have hin : ∀ e : El V, e ∈ eltsL r u.lay ++ deadOf u.steps → e.x < u.len := by
        intro e he
        rcases hcase _ (hids.mem_iff.mp (List.mem_map_of_mem he)) with hy | hy
        · obtain ⟨e', he', hx⟩ := List.mem_map.mp hy
          have := h.below e' (List.mem_append_left _ he')
          omega
        · exact hy.2
      rcases List.mem_append.mp he with he | he
      · exact hin e (List.mem_append_left _ he)
      · rcases List.mem_append.mp he with he | he
        · have := h.below e (List.mem_append_right _ he); omega
        · exact hin e (List.mem_append_right _ he)
    · dsimp only at hy
      rw [onEl_append] at hy
      by_cases h2 : y ∈ u.steps.filterMap subj
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hids.mem_iff.mpr h2)
        refine ⟨e, ?_, rfl⟩
        rcases List.mem_append.mp he with he | he
        · exact List.mem_append_left _ he
        · exact List.mem_append_right _ (List.mem_append_right _ he)
      · rw [onEl_nil h2, List.append_nil] at hy
        obtain ⟨e, he, rfl⟩ := h.only y hy
        rcases List.mem_append.mp he with he | he
        · -- a mounted element is the subject of a step
          refine absurd (hs.mem_iff.mpr (List.mem_append_left _ ?_)) h2
          exact List.mem_map_of_mem (E.bef.mem_iff.mpr he)
        · exact ⟨e, List.mem_append_right _ (List.mem_append_left _ he), rfl⟩

/-- **Every element of a run has a life** (sec-custom-renderer-events): for every sequence of inputs. -/
theorem run_life (r : Rd) (p len : Nat) (is : List (Inp V)) : Lives c r (runR c r p len is) := by
  have h : ∀ (is : List (Inp V)) (s : RunSt V), Lives c r s → Lives c r (is.foldl (stepR c r p) s) := by
    intro is
    induction is with
    | nil => intro s hs; exact hs
    | cons i is ih => intro s hs; exact ih _ (step_lives r p hs i)
  refine h is _ ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [eltsL, onEl]

/-- The mounted elements have the listeners of the start tags of the trees that are shown: the last ones of
    the run, in document order and with their renderers. -/
theorem shown_tags (r : Rd) (p len : Nat) (is : List (Inp V)) (ts : List (T V (Evs V))) :
    (eltsL r (runR c r p len (is ++ [.show ts])).lay).map (fun e => (e.r, e.st.src)) = tagsL r ts := by
  simp only [runR, List.foldl_append, List.foldl_cons, List.foldl_nil, stepR]
  exact (upL_evo r p _ ts _).src

/-! ## The calls about one element -/

/-- The element of a listener call. -/
def LOp.x : LOp V → Nat
  | .add x _ _ _ | .rem x _ _ _ => x

variable (c)

/-- The listener calls about the element `x` in a list of calls, with their renderers. -/
def lisOn (x : Nat) (cs : List (Rd × Cl V)) : List (Rd × LOp V) := cs.filterMap fun a => match a.2 with
  | .lis op => if op.x = x then some (a.1, op) else none
  | .node _ => none

/-- The listener calls of what happened to an element. -/
def lifeCalls (l : List (Rd × ElEv V)) : List (Rd × LOp V) := l.flatMap fun e => (e.2.ops c).map fun a => (e.1, a)

end SvelteElements.Pkg22CustomRenderers05
