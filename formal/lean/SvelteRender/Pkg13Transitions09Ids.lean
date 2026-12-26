/-
  Annex D.6 (SvelteRender), package 13-transitions-09: the numbers of the instances. Every element, unit
  and construct of the content has its own number; an operation keeps the numbers, gives new ones to new
  content, and what it destroys is not in the content afterwards.
-/
import SvelteRender.Pkg13Transitions09

namespace SvelteRender.Pkg13Transitions09

open MotionU (Val)

/-- The numbers of all instances of content. -/
def ids : N → List Nat
  | .nil => []
  | .el e _ _ _ a b => e :: (ids a ++ ids b)
  | .slot s us n => s.b :: (ids us ++ ids n)
  | .unit u _ _ a n => u :: (ids a ++ ids n)

/-- The instance that an event destroys. -/
def goneOf : Ev → Option Nat
  | .drop u => some u
  | .gone e => some e
  | _ => none

/-- The instances that are destroyed. -/
def gones (evs : List Ev) : List Nat := evs.filterMap goneOf

/-- 1 if `c` is a number from `n` up to `m`. -/
def ind (n m c : Nat) : Nat := if n ≤ c ∧ c < m then 1 else 0

theorem ind_add {n k m : Nat} (c : Nat) (h₁ : n ≤ k) (h₂ : k ≤ m) : ind n k c + ind k m c = ind n m c := by
  unfold ind; split <;> split <;> split <;> omega

theorem ind_succ {n m : Nat} (c : Nat) (h : n < m) :
    (if n = c then 1 else 0) + ind (n + 1) m c = ind n m c := by
  unfold ind; split <;> split <;> split <;> omega

@[simp] theorem gones_nil : gones [] = [] := rfl

@[simp] theorem gones_append (a b : List Ev) : gones (a ++ b) = gones a ++ gones b := by
  simp [gones]

@[simp] theorem gones_drop (u : Nat) (l : List Ev) : gones (.drop u :: l) = u :: gones l := rfl

@[simp] theorem gones_create (u : Nat) (l : List Ev) : gones (.create u :: l) = gones l := rfl

@[simp] theorem gones_in (now : Nat) (l : List (Nat × Nat × Mgr)) : gones (l.map (inEv now)) = [] := by
  simp only [gones, List.filterMap_map, List.filterMap_eq_nil_iff]
  intro x _
  simp only [Function.comp, inEv]
  split <;> rfl

@[simp] theorem gones_out (now : Nat) (l : List (Nat × Nat × Mgr)) :
    gones (l.flatMap (outEv now)) = [] := by
  simp only [gones, List.filterMap_eq_nil_iff, List.mem_flatMap]
  rintro e ⟨x, _, h⟩
  unfold outEv at h
  split at h <;> simp at h
  subst h; rfl

@[simp] theorem gones_new (e : Nat) (ms : List Mgr) : gones (newEvs e ms) = [] := by
  simp only [gones, newEvs, List.filterMap_map, List.filterMap_eq_nil_iff]
  intro x _; rfl

theorem ids_append (a b : N) : ids (append a b) = ids a ++ ids b := by
  induction a <;> simp_all [append, ids]

theorem ids_pause (now : Nat) (d : Bool) (t : N) : ids (pause now d t) = ids t := by
  induction t generalizing d with
  | nil => rfl
  | el _ _ _ _ _ _ iha ihb => simp only [pause, ids, iha, ihb]
  | slot _ _ _ iha ihb => simp only [pause, ids, iha, ihb]
  | unit u key st a n iha ihn => cases st <;> simp [pause, ids, iha, ihn]

theorem ids_resume (now : Nat) (rs : Option Bool) (t : N) : ids (resume now rs t) = ids t := by
  induction t generalizing rs with
  | nil => rfl
  | el _ _ _ _ _ _ iha ihb => simp only [resume, ids, iha, ihb]
  | slot _ _ _ iha ihb => simp only [resume, ids, iha, ihb]
  | unit u key st a n iha ihn => cases st <;> simp [resume, ids, iha, ihn]

theorem count_goneEvs (lk : Nat → Val) (t : N) (c : Nat) :
    (gones (goneEvs lk t)).count c ≤ (ids t).count c := by
  induction t with
  | nil => simp [goneEvs]
  | el e r i ms a b iha ihb =>
    have h : gones (goneEvs lk (.el e r i ms a b)) = e :: (gones (goneEvs lk a) ++ gones (goneEvs lk b)) := by
      simp only [goneEvs]
      cases r.td <;> simp [gones, goneOf, List.filterMap_cons]
    rw [h]
    simp only [ids, List.count_cons, List.count_append]
    omega
  | slot s us n ih₁ ih₂ => simp only [goneEvs, ids, gones_append, List.count_cons, List.count_append]; omega
  | unit u key st a n ih₁ ih₂ =>
    simp only [goneEvs, ids, gones_append, List.count_cons, List.count_append]; omega

theorem count_sweep (p : U → Bool) (lk : Env → Nat → Val) (t : N) (c : Nat) :
    (ids (sweep p lk t).1).count c + (gones (sweep p lk t).2).count c ≤ (ids t).count c := by
  induction t with
  | nil | el | slot => simp [sweep]
  | unit u key st a n iha ihn =>
    simp only [sweep]
    have := count_goneEvs (lk st.view) a c
    split <;> simp only [ids, gones_drop, gones_append, List.count_cons, List.count_append] <;> omega

/-- New content has new numbers from `n` on, each at one place, and it destroys nothing. -/
def Fresh (n : Nat) (X : Out) : Prop :=
  n ≤ X.n ∧ ∀ c, (ids X.t).count c + (gones X.evs).count c ≤ ind n X.n c

theorem fresh_keys {g : Val → Nat → Out} (h : ∀ key n, Fresh n (g key n)) (ks : List Val) (n : Nat) :
    Fresh n (instKeys g ks n) := by
  induction ks generalizing n with
  | nil => exact ⟨Nat.le_refl _, fun c => by simp [instKeys, ids]⟩
  | cons key ks ih =>
    have h₁ := h key (n + 1)
    have h₂ := ih (g key (n + 1)).n
    refine ⟨by have := h₁.1; have := h₂.1; simp only [instKeys]; omega, fun c => ?_⟩
    have a₁ := h₁.2 c
    have a₂ := h₂.2 c
    have a₃ := ind_add c h₁.1 h₂.1
    have a₄ := ind_succ (n := n) c (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_trans h₁.1 h₂.1))
    simp only [instKeys, ids, gones_append, List.count_cons, List.count_append, beq_iff_eq]
    omega

theorem fresh_inst (cx : Cx) (ie : Bool) (P : T) (d : Bool) (path : List Nat) (n : Nat) :
    Fresh n (inst cx ie P d path n) := by
  induction P generalizing d path n with
  | nil => exact ⟨Nat.le_refl _, fun c => by simp [inst, ids]⟩
  | el id dirs i0 td kids next iha ihb =>
    have h₁ := iha d path (n + 1)
    have h₂ := ihb d path (inst cx ie kids d path (n + 1)).n
    refine ⟨by have := h₁.1; have := h₂.1; simp only [inst]; omega, fun c => ?_⟩
    have a₁ := h₁.2 c
    have a₂ := h₂.2 c
    have a₃ := ind_add c h₁.1 h₂.1
    have a₄ := ind_succ (n := n) c (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_trans h₁.1 h₂.1))
    simp only [inst, ids, gones_append, gones_create, gones_new, List.count_cons, List.count_append,
      beq_iff_eq, List.count_nil]
    omega
  | slot k v body next iha ihb =>
    have h₁ := fresh_keys (fun key n => iha key (d && !k.scoping) (ext k path key) n)
      (k.wants (valOf cx.env v)) (n + 1)
    have h₂ := ihb d path (instKeys (fun key => inst cx ie (body key) (d && !k.scoping) (ext k path key))
      (k.wants (valOf cx.env v)) (n + 1)).n
    refine ⟨by have := h₁.1; have := h₂.1; simp only [inst]; omega, fun c => ?_⟩
    have a₁ := h₁.2 c
    have a₂ := h₂.2 c
    have a₃ := ind_add c h₁.1 h₂.1
    have a₄ := ind_succ (n := n) c (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_trans h₁.1 h₂.1))
    simp only [inst, ids, gones_append, List.count_cons, List.count_append, beq_iff_eq]
    omega

/-- `X` comes from the content `t`: it keeps some numbers of it, uses new ones from `n` on, and what is
    destroyed is not kept. -/
def From (n : Nat) (t : N) (X : Out) : Prop :=
  n ≤ X.n ∧ ∀ c, (ids X.t).count c + (gones X.evs).count c ≤ (ids t).count c + ind n X.n c

theorem from_fill (cx : Cx) (s : Sd) (us : N) {n : Nat} {X : Out} (h : From n us X) :
    From n us (fill cx s us X) := by
  have h₂ := fresh_keys (g := fun key =>
    inst cx (!replaces s.k (valOf cx.env s.v) us) (s.body key) true (ext s.k s.path key))
    (fun key n => fresh_inst cx _ _ _ _ n) (missing s.k (valOf cx.env s.v) us) X.n
  refine ⟨Nat.le_trans h.1 h₂.1, fun c => ?_⟩
  have a₁ := h.2 c
  have a₂ := h₂.2 c
  have a₃ := ind_add c h.1 h₂.1
  have a₄ := count_sweep (ready cx.now X.t) (fun _ => look cx.env cx.view) X.t c
  simp only [fill, ids_append, gones_append, List.count_append]
  omega

theorem from_upd (cx : Cx) (rs : Option Bool) (q : Kind × Val) (n : Nat) (t : N) :
    From n t (upd cx rs q n t) := by
  induction t generalizing rs q n with
  | nil => exact ⟨Nat.le_refl _, fun c => by simp [upd, ids]⟩
  | el e r i ms a b iha ihb =>
    have h₁ := iha rs q n
    have h₂ := ihb rs q (upd cx rs q n a).n
    refine ⟨Nat.le_trans h₁.1 h₂.1, fun c => ?_⟩
    have a₁ := h₁.2 c
    have a₂ := h₂.2 c
    have a₃ := ind_add c h₁.1 h₂.1
    simp only [upd, ids, gones_append, gones_in, List.count_cons, List.count_append, List.count_nil]
    omega
  | slot s us nx iha ihb =>
    have h₁ := from_fill cx s us (iha (inner s.k rs) (s.k, valOf cx.env s.v) n)
    have h₂ := ihb rs q (fill cx s us (upd cx (inner s.k rs) (s.k, valOf cx.env s.v) n us)).n
    refine ⟨Nat.le_trans h₁.1 h₂.1, fun c => ?_⟩
    have a₁ := h₁.2 c
    have a₂ := h₂.2 c
    have a₃ := ind_add c h₁.1 h₂.1
    simp only [upd, ids, gones_append, List.count_cons, List.count_append]
    omega
  | unit u key st a nx iha ihb =>
    simp only [upd]
    split
    · have h₁ := iha (modeOf rs st) q n
      have h₂ := ihb rs q (upd cx (modeOf rs st) q n a).n
      refine ⟨Nat.le_trans h₁.1 h₂.1, fun c => ?_⟩
      have a₁ := h₁.2 c
      have a₂ := h₂.2 c
      have a₃ := ind_add c h₁.1 h₂.1
      simp only [ids, gones_append, List.count_cons, List.count_append]
      omega
    · have h₂ := ihb rs q n
      have a₄ := fun c => count_goneEvs (look cx.env cx.view) a c
      cases st with
      | leaving g vw =>
        refine ⟨h₂.1, fun c => ?_⟩
        have a₂ := h₂.2 c
        simp only [ids, List.count_cons, List.count_append]
        omega
      | on =>
        simp only
        split <;> refine ⟨h₂.1, fun c => ?_⟩ <;> have a₂ := h₂.2 c <;> have := a₄ c <;>
          simp only [ids, ids_pause, ids_resume, gones_append, gones_in, gones_out, gones_drop,
            List.count_cons, List.count_append, List.count_nil] <;> omega

theorem count_settle (env : Env) (now : Nat) (t : N) (c : Nat) :
    (ids (settle env now t).1).count c + (gones (settle env now t).2).count c ≤ (ids t).count c := by
  induction t with
  | nil => simp [settle, ids]
  | el e r i ms a b iha ihb =>
    simp only [settle, ids, gones_append, List.count_cons, List.count_append]; omega
  | slot s us nx iha ihb =>
    have := count_sweep (ready now (settle env now us).1) (fun vw => look env vw) (settle env now us).1 c
    simp only [settle, ids, gones_append, List.count_cons, List.count_append]; omega
  | unit u key st a nx iha ihb =>
    simp only [settle, ids, gones_append, List.count_cons, List.count_append]; omega

/-- The numbers of the instances of a state are used once and are below the next one. -/
def Ids (W : World) : Prop := ∀ c, (ids W.tree).count c ≤ ind 0 W.n c

theorem Ids.nodup {W : World} (h : Ids W) : (ids W.tree).Nodup := by
  rw [List.nodup_iff_count]
  intro c
  have := h c
  unfold ind at this
  split at this <;> omega

theorem Ids.lt {W : World} (h : Ids W) {c : Nat} (hc : c ∈ ids W.tree) : c < W.n := by
  have h₁ := h c
  have h₂ := List.count_pos_iff.2 hc
  unfold ind at h₁
  split at h₁ <;> omega

theorem ids_start (P : T) (env : Env) (ie : Bool) : Ids (start P env ie) := fun c => by
  have := (fresh_inst ⟨env, [], 0, 0⟩ ie P true [] 0).2 c
  simp only [start]; omega

theorem ids_step {W : World} (h : Ids W) (o : Op) : Ids (step W o) := fun c => by
  have h₁ := h c
  cases o with
  | flush ws =>
    have h₂ := from_upd (flushCx W ws) none top W.n W.tree
    have := h₂.2 c
    have := ind_add (n := 0) c (Nat.zero_le _) h₂.1
    simp only [step, flush]; omega
  | frame dt =>
    have := count_settle W.env (W.now + dt) W.tree c
    simp only [step, frame]; omega

/-- What an operation destroys is not in the content afterwards. -/
theorem step_gone {W : World} (h : Ids W) (o : Op) {c : Nat} (hc : c ∈ gones (step W o).evs) :
    c ∉ ids (step W o).tree := by
  have h₁ := h c
  have h₃ := List.count_pos_iff.2 hc
  rw [← List.count_eq_zero]
  cases o with
  | flush ws =>
    have h₂ := from_upd (flushCx W ws) none top W.n W.tree
    have a₁ := h₂.2 c
    have a₂ := ind_add (n := 0) c (Nat.zero_le _) h₂.1
    have a₃ : ind 0 (upd (flushCx W ws) none top W.n W.tree).n c ≤ 1 := by unfold ind; split <;> omega
    simp only [step, flush] at h₃ ⊢; omega
  | frame dt =>
    have a₁ := count_settle W.env (W.now + dt) W.tree c
    have a₃ : ind 0 W.n c ≤ 1 := by unfold ind; split <;> omega
    simp only [step, frame] at h₃ ⊢; omega

theorem run_snoc (W : World) (ops : List Op) (o : Op) : run W (ops ++ [o]) = step (run W ops) o := by
  simp [run]

/-- An induction over the operations of a run. -/
theorem run_ind {motive : World → Prop} {W : World} (h₀ : motive W)
    (h : ∀ (ops : List Op) (o : Op), motive (run W ops) → motive (step (run W ops) o)) (ops : List Op) :
    motive (run W ops) := by
  suffices H : ∀ (l : List Op), motive (run W l.reverse) by simpa using H ops.reverse
  intro l
  induction l with
  | nil => exact h₀
  | cons o l ih => rw [List.reverse_cons, run_snoc]; exact h _ o ih

theorem Reach.step {P : T} {W : World} (h : Reach P W) (o : Op) : Reach P (step W o) := by
  obtain ⟨env, ie, ops, rfl⟩ := h
  exact ⟨env, ie, ops ++ [o], (run_snoc _ _ _).symm⟩

theorem Reach.ind {P : T} {motive : World → Prop} (h₀ : ∀ env ie, motive (start P env ie))
    (h : ∀ W o, Reach P W → motive W → motive (Pkg13Transitions09.step W o)) {W : World} (hW : Reach P W) : motive W := by
  obtain ⟨env, ie, ops, rfl⟩ := hW
  exact run_ind (h₀ env ie) (fun ops o ih => h _ o ⟨env, ie, ops, rfl⟩ ih) ops

theorem Reach.ids {P : T} {W : World} (h : Reach P W) : Ids W :=
  h.ind (fun env ie => ids_start P env ie) (fun _ o _ ih => ids_step ih o)

end SvelteRender.Pkg13Transitions09
