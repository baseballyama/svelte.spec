/-
  Annex D.7 (SvelteSSR), work package 00-front-34: what follows from the side effects of new content does not depend on the flag of hydration
  (conformance.profile.hydration).

  `Rel i x w w'`: the machine `w'` is `w` with the value `x` of the flag, and the tree does not name the flag. `absorb_rel`: `absorb` of package 00-front-26, with all that
  it can call (boundaries that take exceptions, effects with statements, `reset()`, teardown functions), keeps this, also if one of the two runs is that of
  `hydrate` and the other that of `mount`.
-/
import SvelteSSR.Pkg00Front34

namespace SvelteSSR.Pkg00Front34

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23 SvelteSSR.Pkg00Front26
open SvelteSSR.Pkg00Front11 hiding inst instL Made

set_option autoImplicit false

/-! ## The marks of a tree -/

section
variable {i : Nat} {x : V}

mutual
theorem ends_ok : ∀ {n : Nd}, OkN i n → ∀ y ∈ n.ends, OkX i y.spec
  | .text _, _, _, hy => by cases hy
  | .el _ _ _ kids, h, y, hy => endsL_ok (ns := kids) h.2 y hy
  | .blk _ _ _ _ _ _ items, h, y, hy => endsL_ok (ns := items) h.2.2.2 y hy
  | .item _ _ _ _ kids, h, y, hy => endsL_ok (ns := kids) h y hy
  | .inst _ _ pres tpl lates, h, y, hy => by
    simp only [Nd.ends, List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact h.1 y hy
    · exact endsL_ok h.2.1 y hy
    · exact h.2.2 y hy

theorem endsL_ok : ∀ {ns : List Nd}, OkL i ns → ∀ y ∈ endsL ns, OkX i y.spec
  | [], _, _, hy => by cases hy
  | n :: ns, h, y, hy => by
    simp only [endsL, List.mem_append] at hy
    exact hy.elim (ends_ok h.1 y) (endsL_ok h.2 y)
end

mutual
theorem specs_ok : ∀ {n : Nd}, OkN i n → ∀ s ∈ n.specs, OkX i s
  | .text _, _, _, hy => by cases hy
  | .el _ _ _ kids, h, y, hy => specsL_ok (ns := kids) h.2 y hy
  | .blk _ _ _ _ _ _ items, h, y, hy => specsL_ok (ns := items) h.2.2.2 y hy
  | .item _ _ _ _ kids, h, y, hy => specsL_ok (ns := kids) h y hy
  | .inst _ _ pres tpl lates, h, y, hy => by
    simp only [Nd.specs, List.mem_append, List.mem_map] at hy
    rcases hy with hy | ⟨q, hq, rfl⟩
    · exact specsL_ok h.2.1 y hy
    · exact h.2.2 q hq

theorem specsL_ok : ∀ {ns : List Nd}, OkL i ns → ∀ s ∈ specsL ns, OkX i s
  | [], _, _, hy => by cases hy
  | n :: ns, h, y, hy => by
    simp only [specsL, List.mem_append] at hy
    exact hy.elim (specs_ok h.1 y) (specsL_ok h.2 y)
end

/-- The variable of an assignment is not the flag. -/
theorem target_ok {l : List CAct} (h : ∀ a ∈ l, OkA i a) {s : Src} {e : CE} (m : CAct.set s e ∈ l) : OkS i s := (h _ m).1

/-- The variables of a boundary are not the flag. -/
structure OkD (i : Nat) (b : Bnd) : Prop where
  mode : OkS i b.mode
  err : OkS i b.err
  req : OkS i b.req

theorem bnds_ok {n : Nd} (h : OkN i n) : ∀ b ∈ bnds n, OkD i b := by
  intro b hb
  obtain ⟨s, hs, hb⟩ := List.mem_filterMap.mp hb
  have hs := (specs_ok h s hs).2
  unfold toBnd at hb
  split at hb
  · split at hb
    · rename_i he
      cases hb
      rw [he] at hs
      exact ⟨target_ok hs (.head _), target_ok hs (.tail _ (.head _)), target_ok hs (.tail _ (.tail _ (.head _)))⟩
    · cases hb
  · cases hb

/-- There is no `{#await}`. -/
theorem awts_nil {n : Nd} (h : OkN i n) : awts n = [] := by
  unfold awts
  rw [List.filterMap_eq_nil_iff]
  intro s hs
  unfold toAwt
  rw [ite_eq_right (specs_ok h s hs).1.1]

/-- The cells and the statements of an effect with statements do not name the flag. -/
structure OkP (i : Nat) (P : Prg) : Prop where
  c : ∀ j, OkS i (P.cell j)
  code : ∀ a ∈ P.code, OkA i a
  td : ∀ a ∈ P.td, OkA i a
  /-- nothing waits for the first run of the effect -/
  flat : P.staged = false

theorem toPrg_ok {s : Spec} (hs : OkX i s) {P : Prg} (h : toPrg s = some P) : OkP i P := by
  have hf := hs.1.2 P h
  have hs := hs.2
  unfold toPrg at h
  split at h
  · split at h
    · rename_i he
      cases h
      rw [he] at hs
      have h1 := target_ok hs (.head _)
      refine ⟨fun j hj => Nat.lt_of_lt_of_le (h1 hj) (Nat.le_add_right _ _), fun b hb => hs b ?_, fun b hb => hs b ?_, hf⟩
      · simp [List.mem_of_mem_take hb]
      · simp [List.mem_of_mem_drop hb]
    · cases h
  · cases h

theorem prgs_ok {n : Nd} (h : OkN i n) : ∀ P ∈ prgs n, OkP i P := by
  intro P hP
  obtain ⟨s, hs, hP⟩ := List.mem_filterMap.mp hP
  exact toPrg_ok (specs_ok h s hs) hP

/-! ## The machine with another value of the flag -/

/-- The machine with the value `x` of the flag, also in the values from before the batch. -/
def _root_.SvelteSSR.Pkg00Front26.W.off (i : Nat) (x : V) (w : W) : W := { w with S := w.S.off i x, prev := w.prev.off i x, seen := w.seen.map (Sto.off i x) }

/-- `w'` is `w` with the value `x` of the flag, and no expression of the tree names the flag. -/
def Rel (i : Nat) (x : V) (w w' : W) : Prop := w' = w.off i x ∧ OkN i w.t

/-- What `f` and `f'` do to such machines is the same. -/
def Sim (i : Nat) (x : V) (f f' : Nd → List Ev → W → W) : Prop := ∀ o evs w w', OkN i o → Rel i x w w' → Rel i x (f o evs w) (f' o evs w')

/-- The signals and the tree with another value of the flag. -/
def mOff (i : Nat) (x : V) (m : M) : M := ⟨m.S.off i x, m.t⟩

theorem add_rel {w w' : W} (h : Rel i x w w') (evs : List Ev) : Rel i x (w.add evs) (w'.add evs) := by obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩

theorem at_rel {w w' : W} (h : Rel i x w w') {m : M} (hm : OkN i m.t) : Rel i x (w.at m) (w'.at (mOff i x m)) := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨?_, hm⟩
  unfold W.at mOff W.off; dsimp only; rw [sync_off]

theorem put_rel {w w' : W} (h : Rel i x w w') {m : M} (hm : OkN i m.t) : Rel i x (w.put m) (w'.put (mOff i x m)) := by obtain ⟨rfl, h⟩ := h; exact ⟨rfl, hm⟩

theorem push_rel {w w' : W} (h : Rel i x w w') (t : Task) : Rel i x (w.push t) (w'.push t) := by obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩

theorem ensure_rel {w w' : W} (h : Rel i x w w') : Rel i x w.ensure w'.ensure := by
  obtain ⟨rfl, h⟩ := h
  have h1 : (w.off i x).batch = w.batch := rfl
  have h2 : (w.off i x).sync = w.sync := rfl
  unfold W.ensure
  rw [h1]
  cases hb : w.batch with
  | true => exact ⟨rfl, h⟩
  | false =>
    dsimp only
    rw [h2]
    cases hs : w.sync with
    | true => exact ⟨rfl, h⟩
    | false => exact ⟨rfl, h⟩

theorem wr_off (p : Phase) {s : Src} (hs : OkS i s) (v : Val) (m : M) : wr p s v (mOff i x m) = mOff i x (wr p s v m) := by
  unfold wr mOff; dsimp only; rw [set_off _ (get_ne hs)]; simp only [markM_off]

theorem wr_ok (p : Phase) (s : Src) (v : Val) {m : M} (h : OkN i m.t) : OkN i (wr p s v m).t := map_ok (mark_ok _ _ _) h

theorem go_off (p : Phase) : ∀ (n : Nat) {m : M}, OkN i m.t → go p n (mOff i x m) = (mOff i x (go p n m).1, (go p n m).2) ∧ OkN i (go p n m).1.t
  | 0, _, h => ⟨rfl, h⟩
  | n + 1, m, h => by
    have h1 := stp_off (x := x) none m.S h
    simp only [go]
    rw [show (mOff i x m).S = m.S.off i x from rfl, show (mOff i x m).t = m.t from rfl, h1.1]
    cases hs : stp none m.S m.t with
    | none => exact ⟨rfl, h⟩
    | some q =>
      have ih := go_off p n (m := ⟨q.S, q.n (markM p m.S q.ws)⟩) (h1.2 q hs _ (mark_ok _ _ _))
      dsimp only [Option.map]
      simp only [resOff, markM_off]
      rw [show (⟨q.S.off i x, q.n (markM p m.S q.ws)⟩ : M) = mOff i x ⟨q.S, q.n (markM p m.S q.ws)⟩ from rfl, ih.1]
      exact ⟨rfl, ih.2⟩

theorem writes_off (p : Phase) : ∀ (ws : List (Src × Val)) {m : M}, (∀ q ∈ ws, OkS i q.1) → OkN i m.t →
    ws.foldl (fun m q => wr p q.1 q.2 m) (mOff i x m) = mOff i x (ws.foldl (fun m q => wr p q.1 q.2 m) m) ∧ OkN i (ws.foldl (fun m q => wr p q.1 q.2 m) m).t
  | [], _, _, h => ⟨rfl, h⟩
  | q :: ws, m, hw, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hw
    simp only [List.foldl_cons]; rw [wr_off p h1]
    exact writes_off p ws h2 (wr_ok _ _ _ h)

theorem switch0_off (p : Phase) {ws : List (Src × Val)} (s : Src) {m : M} (hw : ∀ q ∈ ws, OkS i q.1) (h : OkN i m.t) :
    switch0 p ws s (mOff i x m) = (mOff i x (switch0 p ws s m).1, (switch0 p ws s m).2) ∧ OkN i (switch0 p ws s m).1.t := by
  have h1 := writes_off (x := x) p ws hw h
  unfold switch0; dsimp only; rw [h1.1]
  exact go_off p _ (m := ⟨_, _⟩) (map_ok (m := aimM s) ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ h1.2)

/-- **UpdateBranchSlot does not see the flag.** -/
theorem switch_off (p : Phase) {ws : List (Src × Val)} (s : Src) {m : M} (hw : ∀ q ∈ ws, OkS i q.1) (h : OkN i m.t) :
    switch p ws s (mOff i x m) = (mOff i x (switch p ws s m).1, (switch p ws s m).2) ∧ OkN i (switch p ws s m).1.t := by
  unfold switch
  split
  · have h1 := switch0_off (x := x) p s (m := ⟨m.S, m.t.map stashM⟩) hw (map_ok (m := stashM) ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ h)
    dsimp only
    rw [show (⟨(mOff i x m).S, (mOff i x m).t.map stashM⟩ : M) = mOff i x ⟨m.S, m.t.map stashM⟩ from rfl, h1.1]
    exact ⟨rfl, map_ok (m := unstashM) ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ h1.2⟩
  · exact switch0_off p s hw h

theorem one_ok {s : Src} (h : OkS i s) (v : Val) : ∀ q ∈ [(s, v)], OkS i q.1 := by simpa using h

/-! ## Exceptions -/

theorem holders_off (w : W) {o : Nd} (ho : OkN i o) : (w.off i x).holders o = w.holders o := by
  unfold W.holders
  show (if w.dead then _ else _) = _
  split
  · rfl
  · exact List.filter_congr fun b hb => by rw [show (w.off i x).S = w.S.off i x from rfl, off_get (bnds_ok ho b hb).mode]

theorem owned_off (w : W) {o : Nd} (ho : OkN i o) (P : Path) (v : Val) : (w.off i x).owned o P v = w.owned o P v := by unfold W.owned; rw [holders_off w ho]

theorem near_mem {no : Option Path} {P : Path} : ∀ {bs : List Bnd} {b : Bnd}, nearest no P bs = some b → b ∈ bs
  | [], _, h => by cases h
  | c :: bs, b, h => by
    simp only [nearest] at h
    split at h
    · split at h
      · cases h; exact List.mem_cons_self
      · rename_i d hd
        split at h <;> cases h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (near_mem hd)
    · exact List.mem_cons_of_mem _ (near_mem h)

theorem holder_ok (w : W) {o : Nd} (ho : OkN i o) : ∀ b ∈ w.holders o, OkD i b := by
  intro b hb
  unfold W.holders at hb
  split at hb
  · cases hb
  · exact bnds_ok ho b (List.mem_filter.mp hb).1

theorem owned_ok {w : W} {o : Nd} (ho : OkN i o) {P : Path} {v : Val} {b : Bnd} (h : w.owned o P v = some b) : OkD i b := by
  obtain ⟨m, _, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
  exact holder_ok w ho b (near_mem h)

theorem takes_rel (p : Phase) {b : Bnd} (hb : OkD i b) (v : Val) {w w' : W} (h : Rel i x w w') : Rel i x (takes p b v w) (takes p b v w') := by
  have h1 := switch_off (x := x) p b.mode (one_ok hb.mode gone) h.2 (m := w.m)
  have h0 := h
  obtain ⟨rfl, ht⟩ := h
  unfold takes
  rw [show (w.off i x).m = mOff i x w.m from rfl, h1.1]
  exact push_rel (at_rel h0 h1.2) _

variable {f f' : Nd → List Ev → W → W}

theorem catches_rel (hf : Sim i x f f') (p : Phase) {o : Nd} (ho : OkN i o) (ex : List Tag) (Q : Option Path) {b : Bnd} (hb : OkD i b) (v : Val) {w w' : W} (h : Rel i x w w') :
    Rel i x (catches f p o ex Q b v w) (catches f' p o ex Q b v w') := by
  have h0 := h
  obtain ⟨rfl, ht⟩ := h
  unfold catches
  show Rel i x _ (if w.dying.contains b.L then _ else _)
  split
  · exact push_rel h0 _
  · rw [show ((w.off i x).S.val (.get b.mode)).v = (w.S.val (.get b.mode)).v by rw [show (w.off i x).S = w.S.off i x from rfl, off_get hb.mode]]
    split
    · exact h0
    · have h1 := hf o (w.contentStops o b Q ex) { w with dying := b.L :: w.dying } { w.off i x with dying := b.L :: (w.off i x).dying } ho ⟨rfl, ht⟩
      rw [show (w.off i x).contentStops o b Q ex = w.contentStops o b Q ex from rfl]
      generalize f o (w.contentStops o b Q ex) { w with dying := b.L :: w.dying } = w1 at h1 ⊢
      obtain ⟨h1, ht1⟩ := h1
      rw [h1]
      dsimp only
      have h2 : Rel i x { w1 with dying := w.dying } { w1.off i x with dying := w.dying } := ⟨rfl, ht1⟩
      show Rel i x _ (if w1.halt.isSome then _ else _)
      split
      · exact h2
      · exact takes_rel p hb _ h2

theorem raise_rel (hf : Sim i x f f') (p : Phase) {o : Nd} (ho : OkN i o) (no : Option Path) (ex : List Tag) (P : Path) (v : Val) {w w' : W} (h : Rel i x w w') :
    Rel i x (raise f p o no ex P v w) (raise f' p o no ex P v w') := by
  have h0 := h
  obtain ⟨rfl, ht⟩ := h
  unfold raise
  rw [owned_off w ho, holders_off w ho]
  split
  · rename_i b _ hb; exact catches_rel hf p ho ex none (owned_ok ho hb) v h0
  · rename_i b _ hb; exact catches_rel hf p ho ex (some P) (holder_ok w ho b (near_mem hb)) v h0
  · exact ⟨rfl, ht⟩

theorem hear_rel (hy hy' : Bool) (p : Phase) {w w' : W} (h : Rel i x w w') (q : Path × Val) : Rel i x (hear f hy p w q) (hear f' hy' p w' q) := by
  have h0 := h
  obtain ⟨rfl, ht⟩ := h
  have h1 : w.awt q.1 = none := by unfold W.awt; rw [awts_nil ht]; split <;> rfl
  have h2 : (w.off i x).awt q.1 = none := h1
  have h3 : (w.off i x).halt = w.halt := rfl
  unfold hear
  rw [h1, h2, h3]
  cases w.halt <;> exact h0

/-! ## Effects with statements -/

theorem view_off (w : W) : (w.off i x).view = w.view.off i x := by
  unfold W.view
  show (match w.seen.map (Sto.off i x) with | none => _ | some q => _) = _
  cases w.seen with
  | none => rfl
  | some q =>
    simp only [Option.map, Sto.off]
    congr 1
    funext c
    show (if q.ver c = 0 then _ else _) = _
    by_cases h : c = .get (flag i) <;> simp [h, W.off, Sto.off]

theorem look_off (w : W) (td : Bool) {e : CE} (he : OkE i e) : (w.off i x).look td e = ((w.look td e).1.off i x, (w.look td e).2) := by
  unfold W.look
  split
  · rw [view_off, run_off he]
  · rw [show (w.off i x).S = w.S.off i x from rfl, run_off he]; rfl

theorem look_t (w : W) (td : Bool) (e : CE) : (w.look td e).1.t = w.t := by unfold W.look; split <;> rfl

theorem copy_off (c : CE) (S q : Sto) : copy c (S.off i x) (q.off i x) = (copy c S q).off i x := by
  unfold copy Sto.off
  congr 1
  funext d
  by_cases h : d = .get (flag i) <;> by_cases h' : d = c <;> simp_all

theorem saw_rel (S : Sto) : ∀ (ws : List CE) {w w' : W}, Rel i x w w' → Rel i x (w.saw S ws) (w'.saw (S.off i x) ws)
  | [], _, _, h => h
  | c :: ws, w, w', h => by
    obtain ⟨rfl, ht⟩ := h
    refine saw_rel S ws (w := { w with prev := if w.prev.ver c = 0 then copy c S w.prev else w.prev, seen := w.seen.map (copy c (if w.prev.ver c = 0 then copy c S w.prev else w.prev)) }) ⟨?_, ht⟩
    have h1 : (if (w.prev.off i x).ver c = 0 then copy c (S.off i x) (w.prev.off i x) else w.prev.off i x) = (if w.prev.ver c = 0 then copy c S w.prev else w.prev).off i x := by
      rw [off_ver, copy_off]; split <;> rfl
    have h2 : ∀ q : Sto, ({ w.off i x with prev := q.off i x, seen := (w.seen.map (Sto.off i x)).map (copy c (q.off i x)) } : W) = ({ w with prev := q, seen := w.seen.map (copy c q) } : W).off i x := fun q => by
      have h3 : (w.seen.map (Sto.off i x)).map (copy c (q.off i x)) = (w.seen.map (copy c q)).map (Sto.off i x) := by
        simp only [Option.map_map]
        exact congrArg (fun φ => w.seen.map φ) (funext fun r => copy_off (x := x) c q r)
      rw [h3]; rfl
    rw [← h2, ← h1]; rfl

/-- `W.assign` after it has made sure that there is a batch. -/
def assign1 (p : Phase) (td : Bool) (s : Src) (v : V) (z : W) : W :=
  let r := z.S.set (.get s) v
  if td then { z with S := r.1, t := z.t.map (markM p z.S r.2), prev := if z.prev.ver (.get s) = 0 then copy (.get s) z.S z.prev else z.prev, seen := z.seen.map (Sto.without (.get s)) }
  else { z.saw z.S r.2 with S := r.1, t := z.t.map (markM p z.S r.2) }

theorem assign1_rel (p : Phase) (td : Bool) {s : Src} (hs : OkS i s) (v : V) {w w' : W} (h : Rel i x w w') : Rel i x (assign1 p td s v w) (assign1 p td s v w') := by
  have h0 := h
  obtain ⟨rfl, ht⟩ := h
  have hm := map_ok (mark_ok p w.S (w.S.set (.get s) v).2) ht
  have h2 := saw_rel (x := x) w.S (w.S.set (.get s) v).2 h0
  unfold assign1
  rw [show (w.off i x).S = w.S.off i x from rfl, set_off _ (get_ne hs)]
  dsimp only
  simp only [markM_off]
  split
  · refine ⟨?_, hm⟩
    have h3 : (if (w.prev.off i x).ver (.get s) = 0 then copy (.get s) (w.S.off i x) (w.prev.off i x) else w.prev.off i x) = (if w.prev.ver (.get s) = 0 then copy (.get s) w.S w.prev else w.prev).off i x := by
      rw [off_ver, copy_off]; split <;> rfl
    have h4 : (w.seen.map (Sto.off i x)).map (Sto.without (.get s)) = (w.seen.map (Sto.without (.get s))).map (Sto.off i x) := by simp only [Option.map_map]; rfl
    unfold W.off
    dsimp only
    rw [h3, h4]
  · rw [h2.1]
    exact ⟨rfl, hm⟩

theorem assign_rel (p : Phase) (td : Bool) {s : Src} (hs : OkS i s) (v : V) {w w' : W} (h : Rel i x w w') : Rel i x (w.assign p td s v) (w'.assign p td s v) := by
  have h1 : Rel i x (if p = .out then w.ensure else w) (if p = .out then w'.ensure else w') := by
    split
    · exact ensure_rel h
    · exact h
  refine assign1_rel (w := { (if p = .out then w.ensure else w) with wrote := w.wrote || decide (p = Phase.trav) }) (w' := { (if p = .out then w'.ensure else w') with wrote := w'.wrote || decide (p = Phase.trav) }) p td hs v ?_
  rw [h1.1, h.1]
  exact ⟨rfl, h1.2⟩

/-- The run of a function with another value of the flag. -/
def RelP (i : Nat) (x : V) (a a' : PS) : Prop := a' = { a with w := a.w.off i x } ∧ OkN i a.w.t

theorem caught_rel {a a' : PS} (h : RelP i x a a') : RelP i x a.caught a'.caught := by
  obtain ⟨rfl, ht⟩ := h
  obtain ⟨w, d, err, rd, ws⟩ := a
  have h1 : (w.off i x).halt = w.halt := rfl
  unfold PS.caught
  dsimp only
  rw [h1]
  cases w.halt with
  | none => exact ⟨rfl, ht⟩
  | some c => cases c <;> cases err <;> exact ⟨rfl, ht⟩

variable {g g' : Nd → Option Path → List Ev → W → W}

theorem show1_rel (hg : ∀ o no evs w w', OkN i o → Rel i x w w' → Rel i x (g o no evs w) (g' o no evs w')) (p : Phase) (no : Option Path) {b : Bnd} (hb : OkD i b) (j : Nat) {w w' : W}
    (h : Rel i x w w') : Rel i x (show1 g p no b j w) (show1 g' p no b j w') := by
  have h1 := switch_off (x := x) p b.mode (one_ok hb.mode (.num j)) h.2 (m := w.m)
  have h0 := h
  obtain ⟨rfl, ht⟩ := h
  unfold show1
  rw [show (w.off i x).m = mOff i x w.m from rfl, h1.1]
  exact hg _ _ _ _ _ ht (at_rel (ensure_rel h0) h1.2)

theorem reset1_rel (hg : ∀ o no evs w w', OkN i o → Rel i x w w' → Rel i x (g o no evs w) (g' o no evs w')) (p : Phase) {b : Bnd} (hb : OkD i b) {w w' : W} (h : Rel i x w w') :
    Rel i x (reset1 g p b w) (reset1 g' p b w') := by
  have h1 := switch_off (x := x) p b.mode (one_ok hb.mode gone) h.2 (m := w.m)
  have h0 := h
  obtain ⟨rfl, ht⟩ := h
  unfold reset1
  rw [show ((w.off i x).S.val (.get b.mode)).v = (w.S.val (.get b.mode)).v by rw [show (w.off i x).S = w.S.off i x from rfl, off_get hb.mode]]
  split
  · rw [show (w.off i x).m = mOff i x w.m from rfl, h1.1]
    have h2 := hg w.t none (switch p [(b.mode, gone)] b.mode w.m).2 _ _ ht (at_rel h0 h1.2)
    dsimp only
    rw [show (w.off i x).t = w.t from rfl]
    generalize g w.t none _ _ = w1 at h2 ⊢
    have h3 := h2
    obtain ⟨h2, ht1⟩ := h2
    rw [show (g' w.t none (switch p [(b.mode, gone)] b.mode w.m).2 ((w.off i x).at (mOff i x (switch p [(b.mode, gone)] b.mode w.m).1))).halt = w1.halt by rw [h2]; rfl]
    split
    · exact ensure_rel h3
    · exact show1_rel hg p none hb 0 h3
  · exact add_rel h0 _

theorem execP_rel (hf : Sim i x f f') (p : Phase) (td : Bool) {P : Prg} (hP : OkP i P) : ∀ {as : List CAct} (k j : Nat) {a a' : PS}, (∀ c ∈ as, OkA i c) → RelP i x a a' →
    RelP i x (execP f p td P k j as a) (execP f' p td P k j as a')
  | [], _, _, _, _, _, h => by simpa only [execP] using h
  | _ :: as, k + 1, j, a, a', hs, h => by simp only [execP]; exact execP_rel hf p td hP _ _ (List.forall_mem_cons.mp hs).2 h
  | .skip :: as, 0, j, a, a', hs, h => by simp only [execP]; exact execP_rel hf p td hP _ _ (List.forall_mem_cons.mp hs).2 h
  | .set s e :: as, 0, j, a, a', hs, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hs
    have h0 := h
    obtain ⟨rfl, ht⟩ := h
    simp only [execP]
    show RelP i x _ (if a.w.halt.isSome || a.err.isSome then _ else _)
    split
    · exact h0
    split
    · have hw := switch_off (x := x) p s (one_ok h1.1 (.num 1)) ht (m := a.w.m)
      rw [show (a.w.off i x).m = mOff i x a.w.m from rfl, hw.1]
      dsimp only
      refine execP_rel hf p td hP _ _ h2 (caught_rel ?_)
      have key : ∀ m : M, OkN i m.t → RelP i x { a with w := f a.w.t (switch p [(s, .num 1)] s a.w.m).2 (a.w.at m) }
          { a with w := f' a.w.t (switch p [(s, .num 1)] s a.w.m).2 ((a.w.off i x).at (mOff i x m)) } := fun m hm => by
        have := hf a.w.t (switch p [(s, .num 1)] s a.w.m).2 _ _ ht (at_rel (x := x) ⟨rfl, ht⟩ hm)
        exact ⟨by rw [this.1], this.2⟩
      split
      · exact key ⟨_, _⟩ (map_ok (m := laterM (P.L ++ [1 + (s.2 - P.c.2 - 2)])) ⟨fun _ h => h, fun _ h => h, fun y h => by unfold laterM; dsimp only; split <;> exact h⟩ hw.2)
      · exact key _ hw.2
    · rw [show (a.w.off i x).t = a.w.t from rfl]
      split
      · rename_i b hb
        refine execP_rel hf p td hP _ _ h2 (caught_rel ?_)
        have := reset1_rel (x := x) (g := fun o _ evs w => f o evs w) (g' := fun o _ evs w => f' o evs w) (fun o _ evs w w' ho h => hf o evs w w' ho h) p
          (bnds_ok ht b (List.mem_of_find?_eq_some hb)) (w := a.w) ⟨rfl, ht⟩
        exact ⟨by rw [this.1], this.2⟩
      · refine execP_rel hf p td hP _ _ h2 ?_
        rw [look_off _ td h1.2]
        dsimp only
        have := assign_rel (x := x) p td h1.1 (a.w.look td e).2.1 (w := (a.w.look td e).1) (w' := (a.w.look td e).1.off i x) ⟨rfl, by rw [look_t]; exact ht⟩
        rw [show ((a.w.look td e).1.off i x).S = (a.w.look td e).1.S.off i x from rfl, set_off _ (get_ne h1.1)]
        exact ⟨by rw [this.1], this.2⟩
  | .log l e :: as, 0, j, a, a', hs, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hs
    have h0 := h
    obtain ⟨rfl, ht⟩ := h
    have hl : OkN i (a.w.look td e).1.t := by rw [look_t]; exact ht
    simp only [execP]
    show RelP i x _ (if a.w.halt.isSome || a.err.isSome then _ else _)
    split
    · exact h0
    rw [look_off _ td h1]
    dsimp only
    split
    · split
      · exact execP_rel hf p td hP _ _ h2 ⟨rfl, hl⟩
      · rw [show ((a.w.look td e).1.off i x).t = (a.w.look td e).1.t from rfl, owned_off _ hl]
        split
        · rename_i b hb
          refine execP_rel hf p td hP _ _ h2 ?_
          have := catches_rel (x := x) hf p hl [] none (owned_ok hl hb) ‹Val› (w := (a.w.look td e).1) ⟨rfl, hl⟩
          exact ⟨by rw [this.1], this.2⟩
        · show RelP i x _ (if (a.w.look td e).1.orphan _ then _ else _)
          split
          · exact execP_rel hf p td hP _ _ h2 ⟨rfl, hl⟩
          · exact ⟨rfl, hl⟩
    · split
      · exact execP_rel hf p td hP _ _ h2 ⟨rfl, hl⟩
      · exact ⟨rfl, hl⟩
      · exact execP_rel hf p td hP _ _ h2 ⟨rfl, hl⟩
      · exact execP_rel hf p td hP _ _ h2 ⟨rfl, hl⟩
      · exact execP_rel hf p td hP _ _ h2 ⟨rfl, hl⟩

theorem wput_rel (p : Phase) {s : Src} (hs : OkS i s) (v : Val) {w w' : W} (h : Rel i x w w') : Rel i x (w.put (wr p s v w.m)) (w'.put (wr p s v w'.m)) := by
  have h0 := h
  obtain ⟨rfl, ht⟩ := h
  rw [show (w.off i x).m = mOff i x w.m from rfl, wr_off p hs]
  exact put_rel h0 (wr_ok _ _ _ ht)

theorem runTd_rel (hf : Sim i x f f') (p : Phase) {P : Prg} (hP : OkP i P) {w w' : W} (h : Rel i x w w') : Rel i x (runTd f p w P) (runTd f' p w' P) := by
  have h0 := h
  have h1 := wput_rel p (hP.c 1) .undef h
  obtain ⟨rfl, ht⟩ := h
  unfold runTd
  rw [show ((w.off i x).S.val (.get (P.cell 1))).v = (w.S.val (.get (P.cell 1))).v by rw [show (w.off i x).S = w.S.off i x from rfl, off_get (hP.c 1)]]
  show Rel i x _ (if w.halt.isNone && _ then _ else _)
  split
  · have h2 := execP_rel (x := x) hf p true hP 0 0 (a := { w := w.put (wr p (P.cell 1) .undef w.m) }) (a' := { w := (w.off i x).put (wr p (P.cell 1) .undef (w.off i x).m) }) hP.td
      ⟨by rw [h1.1], h1.2⟩
    dsimp only
    generalize execP f p true P 0 0 P.td _ = a at h2 ⊢
    obtain ⟨h2, ht2⟩ := h2
    rw [h2]
    dsimp only
    split
    · exact ⟨rfl, ht2⟩
    · exact raise_rel hf p ht2 none [] _ _ ⟨rfl, ht2⟩
  · exact h0

theorem withE_ok {m : Mk} (hm : OkM i m) {s : Spec} (hs : OkX i s) (ran : Bool) (y : Eff) : OkM i (withE m s ran y) :=
  ⟨hm.r, hm.b, fun z hz => by unfold withE; dsimp only; split <;> first | exact hs | exact hm.e z hz⟩

theorem track_rel (p : Phase) {s : Spec} (hs : OkX i s) (nx own : Option Stat) {w w' : W} (h : Rel i x w w') : Rel i x (w.track p s nx own) (w'.track p s nx own) := by
  have h0 := h
  obtain ⟨rfl, ht⟩ := h
  unfold W.track
  split
  · rw [show (w.off i x).S = w.S.off i x from rfl, runFn_off _ _ _ hs.2]
    simp only [outOff, selfNx_off, markM_off]
    generalize runFn (some s.t) (s.k != .pre) s.fn w.S = r
    have key : ∀ (b : Bool) (t : Nd), OkN i t → Rel i x (({ w with more := b } : W).at ⟨r.S, t⟩) (({ w.off i x with more := b } : W).at ⟨r.S.off i x, t⟩) := fun b t h =>
      at_rel (m := ⟨r.S, t⟩) (w := { w with more := b }) (w' := { w.off i x with more := b }) ⟨rfl, ht⟩ h
    exact key _ _ (map_ok (withE_ok (mark_ok _ _ _) hs _ _) ht)
  · exact h0

theorem fold_rel {α : Type} {φ φ' : W → α → W} : ∀ (ys : List α), (∀ y ∈ ys, ∀ w w', Rel i x w w' → Rel i x (φ w y) (φ' w' y)) → ∀ {w w' : W}, Rel i x w w' → Rel i x (ys.foldl φ w) (ys.foldl φ' w')
  | [], _, _, _, h => h
  | y :: ys, hφ, _, _, h => fold_rel ys (fun z hz => hφ z (List.mem_cons_of_mem _ hz)) (hφ y List.mem_cons_self _ _ h)

theorem cells_rel (p : Phase) (v : Val) {ss : List Src} (hs : ∀ s ∈ ss, OkS i s) {w w' : W} (h : Rel i x w w') : Rel i x (w.cells p ss v) (w'.cells p ss v) :=
  fold_rel (φ := fun w s => w.put (wr p s v w.m)) (φ' := fun w s => w.put (wr p s v w.m)) ss (fun s hh _ _ h => wput_rel p (hs s hh) v h) h

theorem sites_ok {P : Prg} (hP : OkP i P) (l : List Nat) : ∀ s ∈ l.map P.site, OkS i s := by
  intro s hs; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs; exact hP.c _

theorem settle_rel (P : Prg) {w w' : W} (h : Rel i x w w') : Rel i x (w.settle P) (w'.settle P) := by
  have h0 := h
  obtain ⟨rfl, ht⟩ := h
  unfold W.settle
  rw [show (w.off i x).t = w.t from rfl]
  split
  · rename_i s hs
    exact put_rel h0 (m := ⟨w.S, _⟩) (map_ok (withE_ok (m := .id) ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ (specs_ok ht s (List.mem_of_find?_eq_some hs)) _ _) ht)
  · exact h0

theorem finish_rel (hf : Sim i x f f') (p : Phase) {P : Prg} (hP : OkP i P) (s : Spec) (on : Bool) (err : Option Val) {w w' : W} (h : Rel i x w w') :
    Rel i x (finish f p P s on err w) (finish f' p P s on err w') := by
  have h0 := h
  have h1 := wput_rel p (hP.c 1) (.num 1) h
  obtain ⟨rfl, ht⟩ := h
  unfold finish
  split
  · show Rel i x _ (if w.halt.isSome || !on then _ else _)
    split
    · exact h0
    · exact raise_rel hf p ht none _ _ _ h0
  · show Rel i x _ (if P.td.isEmpty || w.halt.isSome then _ else _)
    split
    · exact h0
    · split
      · exact settle_rel P h1
      · exact runTd_rel hf p hP h1

theorem before_rel (hf : Sim i x f f') (p : Phase) {P : Prg} (hP : OkP i P) {s : Spec} (hs : OkX i s) (nx : Option Stat) {w w' : W} (h : Rel i x w w') :
    Rel i x (before f p P s nx w) (before f' p P s nx w') := by
  refine runTd_rel hf p hP (fold_rel _ (fun j _ w w' h => ?_) (track_rel p hs nx none (cells_rel p .undef (sites_ok hP _) h)))
  have h0 := h
  have hk : OkS i (P.kid j) := hP.c _
  have h1 := switch_off (x := x) p (P.kid j) (one_ok hk .undef) h.2 (m := w.m)
  obtain ⟨rfl, ht⟩ := h
  rw [show ((w.off i x).S.val (.get (P.kid j))).v = (w.S.val (.get (P.kid j))).v by rw [show (w.off i x).S = w.S.off i x from rfl, off_get hk]]
  show Rel i x _ (if w.halt.isNone && _ then _ else _)
  split
  · rw [show (w.off i x).m = mOff i x w.m from rfl, h1.1]
    exact hf _ _ _ _ ht (at_rel h0 h1.2)
  · exact h0

mutual
theorem reborn_ok (k b : Nat) : ∀ {n : Nd}, OkN i n → OkN i (reborn k b n)
  | .text _, h => h
  | .el _ _ _ kids, h => ⟨h.1, rebornL_ok k b (ns := kids) h.2⟩
  | .blk _ _ _ _ _ _ items, h => ⟨h.1, h.2.1, h.2.2.1, rebornL_ok k b (ns := items) h.2.2.2⟩
  | .item _ _ _ _ kids, h => rebornL_ok k b (ns := kids) h
  | .inst _ _ _ tpl _, h => ⟨h.1, rebornL_ok k b (ns := tpl) h.2.1, h.2.2⟩

theorem rebornL_ok (k b : Nat) : ∀ {ns : List Nd}, OkL i ns → OkL i (rebornL k b ns)
  | [], h => h
  | n :: ns, h => ⟨reborn_ok k b (n := n) h.1, rebornL_ok k b (ns := ns) h.2⟩
end

/-- **What a component creates after the first run of a `$effect.pre` does not depend on the flag.** -/
theorem create_rel (hf : Sim i x f f') (p : Phase) {P : Prg} (hP : OkP i P) {w w' : W} (h : Rel i x w w') : Rel i x (w.create f p P) (w'.create f' p P) := by
  have hs : OkS i P.stage := hP.c _
  have hv : ∀ w : W, ((w.off i x).S.val (.get P.stage)).v = (w.S.val (.get P.stage)).v := fun w => by rw [show (w.off i x).S = w.S.off i x from rfl, off_get hs]
  have key : ∀ {w w' : W}, Rel i x w w' → Rel i x
      (f w.t (switch p [(P.stage, .num 1)] P.stage w.m).2 (w.at ⟨(switch p [(P.stage, .num 1)] P.stage w.m).1.S, reborn w.S.now ((bornN P.L w.t).getD 0) (switch p [(P.stage, .num 1)] P.stage w.m).1.t⟩))
      (f' w'.t (switch p [(P.stage, .num 1)] P.stage w'.m).2 (w'.at ⟨(switch p [(P.stage, .num 1)] P.stage w'.m).1.S, reborn w'.S.now ((bornN P.L w'.t).getD 0) (switch p [(P.stage, .num 1)] P.stage w'.m).1.t⟩)) := by
    intro w w' h
    have h0 := h
    have h1 := switch_off (x := x) p P.stage (one_ok hs (.num 1)) h.2 (m := w.m)
    obtain ⟨rfl, ht⟩ := h
    rw [show (w.off i x).m = mOff i x w.m from rfl, h1.1]
    exact hf _ _ _ _ ht (at_rel (m := ⟨_, _⟩) h0 (reborn_ok _ _ h1.2))
  have h0 := h
  have h1 := switch_off (x := x) p P.stage (one_ok hs .undef) h.2 (m := w.m)
  obtain ⟨rfl, ht⟩ := h
  unfold W.create
  rw [hv]
  split
  · exact h0
  · dsimp only
    split
    · refine key ?_
      rw [show (w.off i x).m = mOff i x w.m from rfl, h1.1]
      exact at_rel h0 h1.2
    · exact key h0

theorem runPrg_rel (hf : Sim i x f f') (p : Phase) {P : Prg} (hP : OkP i P) {s : Spec} (hs : OkX i s) {w w' : W} (h : Rel i x w w') :
    Rel i x (runPrg f p P s w).1 (runPrg f' p P s w').1 := by
  have h1 := fun nx => before_rel hf p hP hs nx h
  obtain ⟨rfl, ht⟩ := h
  unfold runPrg
  dsimp only
  rw [show (w.off i x).t = w.t from rfl, show (w.off i x).S.ver = w.S.ver from rfl]
  have h2 := h1 ((w.t.ends.find? fun y => decide (y.spec = s)).bind (·.x.nx))
  generalize before f p P s ((w.t.ends.find? fun y => decide (y.spec = s)).bind (·.x.nx)) w = u at h2 ⊢
  obtain ⟨h2, ht2⟩ := h2
  rw [h2]
  rw [show (u.off i x).halt = u.halt from rfl, show (u.off i x).has P (w.S.ver (.get P.c)) = u.has P (w.S.ver (.get P.c)) from rfl]
  split
  · exact ⟨rfl, ht2⟩
  · have h3 := execP_rel (x := x) hf p false hP 0 0 (a := { w := u }) hP.code ⟨rfl, ht2⟩
    generalize execP f p false P 0 0 P.code { w := u } = a at h3 ⊢
    obtain ⟨h3, ht3⟩ := h3
    rw [h3]
    dsimp only
    rw [show (a.w.off i x).has P (w.S.ver (.get P.c)) = a.w.has P (w.S.ver (.get P.c)) from rfl]
    have h4 : ∀ nx, Rel i x (commitP p P s nx (a.w.has P (w.S.ver (.get P.c))) a) (commitP p P s nx (a.w.has P (w.S.ver (.get P.c))) { a with w := a.w.off i x }) := fun nx => by
      unfold commitP
      split
      · dsimp only
        rw [show (a.w.off i x).S = a.w.S.off i x from rfl, selfNx_off]
        exact track_rel p hs _ _ (cells_rel p _ (sites_ok hP _) ⟨rfl, ht3⟩)
      · exact ⟨rfl, ht3⟩
    have h5 := finish_rel hf p hP s (a.w.has P (w.S.ver (.get P.c))) a.err (h4 ((w.t.ends.find? fun y => decide (y.spec = s)).bind (·.x.nx)))
    generalize finish f p P s _ a.err _ = u at h5 ⊢
    have h6 := h5
    obtain ⟨h5, ht5⟩ := h5
    rw [h5]
    rw [show (u.off i x).halt = u.halt from rfl, show (u.off i x).has P (w.S.ver (.get P.c)) = u.has P (w.S.ver (.get P.c)) from rfl]
    split
    · exact create_rel hf p hP ⟨rfl, ht5⟩
    · exact ⟨rfl, ht5⟩

theorem latch_rel (p : Phase) {w w' : W} (h : Rel i x w w') (t : Tag) (v : Val) : Rel i x (latch p w t v) (latch p w' t v) := by
  have h0 := h
  obtain ⟨rfl, ht⟩ := h
  unfold latch
  rw [show (w.off i x).t = w.t from rfl]
  split
  · rename_i y hy
    split
    · rename_i s _ _ he
      have := (ends_ok ht y (List.mem_of_find?_eq_some hy)).2
      rw [he] at this
      exact wput_rel p (this _ List.mem_cons_self).1 v h0
    · exact h0
  · exact h0

/-- **The attribute `autofocus` of a new element asks for the focus whatever the flag is.** -/
theorem asks_rel {w w' : W} (h : Rel i x w w') (t : Tag) (v : Val) : Rel i x (w.asks t v) (w'.asks t v) := by
  have h0 := h
  obtain ⟨rfl, ht⟩ := h
  unfold W.asks
  rw [show (w.off i x).t = w.t from rfl]
  split
  · exact push_rel h0 _
  · exact h0

/-- Hydration has claimed no content that a `$effect.pre` still has to make, if none is marked. -/
theorem early_id {w : W} (h : ∀ P ∈ prgs w.t, P.staged = false) (evs : List Ev) : w.early evs = evs := by
  have h1 : (prgs w.t).filter (fun P => P.staged && (w.S.val (.get P.stage)).v = .num 3) = [] := List.filter_eq_nil_iff.mpr fun P hP => by simp [h P hP]
  unfold W.early
  rw [h1]
  refine List.filter_eq_self.mpr fun e _ => ?_
  cases evPath e <;> rfl

theorem early_ok {w : W} (h : OkN i w.t) (hy : Bool) (evs : List Ev) : (if hy then w.early evs else evs) = evs := by
  split
  · exact early_id (fun P hP => (prgs_ok h P hP).flat) evs
  · rfl

/-! ## What follows from side effects -/

theorem deed_rel (hf : Sim i x f f') (hy hy' : Bool) (p : Phase) {o : Nd} (ho : OkN i o) {news : List Bnd} (hn : ∀ b ∈ news, OkD i b) {w w' : W} (h : Rel i x w w') (e : Ev) :
    Rel i x (deed f hy p o news w e) (deed f' hy' p o news w' e) := by
  have h0 := h
  obtain ⟨rfl, ht⟩ := h
  have ha := add_rel h0 [e]
  unfold deed
  rw [show (w.off i x).t = w.t from rfl]
  split
  · rename_i t l
    have hw : Rel i x { w with ahead := w.ahead.filter (· != t) } { w.off i x with ahead := w.ahead.filter (· != t) } := ⟨rfl, ht⟩
    dsimp only
    split
    · split
      · rename_i P y hP hy
        exact runPrg_rel hf p (prgs_ok ht P (List.mem_of_find?_eq_some hP)) (ends_ok ht y (List.mem_of_find?_eq_some hy)) hw
      · exact hw
    · exact add_rel hw _
  · split
    · split
      · rename_i P hP
        refine runTd_rel hf p ?_ h0
        rcases List.mem_append.mp (List.mem_of_find?_eq_some hP) with h | h
        · exact prgs_ok ho P h
        · exact prgs_ok ht P h
      · exact h0
    · exact ha
  · split
    · split
      · rename_i b hb
        exact catches_rel hf p ht [] _ (hn b (near_mem hb)) _ (add_rel (w := { w with ahead := _ :: w.ahead }) (w' := { w.off i x with ahead := _ :: w.ahead }) ⟨rfl, ht⟩ _)
      · exact ha
    split
    · exact hear_rel hy hy' p ha _
    split
    · exact latch_rel p h0 _ _
    split
    · exact asks_rel h0 _ _
    split
    · rw [owned_off w ho]
      split
      · rename_i b hb; exact catches_rel hf p ho _ none (owned_ok ho hb) _ h0
      · exact h0
    · exact ha
  · exact ha

theorem mute_off (w : W) (ht : OkN i w.t) (e : Ev) : (w.off i x).mute e = w.mute e := by
  unfold W.mute
  split
  · rfl
  · split
    · rfl
    · rename_i P _
      show ((bnds w.t).any fun b => under b.L P && ((w.S.off i x).val (.get b.mode)).v = gone) = _
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      exact exists_congr fun b => and_congr_right fun hb => by rw [off_get (bnds_ok ht b hb).mode]

theorem deeds_rel {g g' : W → Ev → W} (hg : ∀ w w' e, Rel i x w w' → Rel i x (g w e) (g' w' e)) (o : Nd) : ∀ (es : List Ev) (t : Option Tag) {w w' : W}, Rel i x w w' →
    Rel i x (deeds g o t es w) (deeds g' o t es w')
  | [], t, w, w', h => by
    have h0 := h
    obtain ⟨rfl, ht⟩ := h
    simp only [deeds]
    show Rel i x _ (if w.halt.isSome then _ else _)
    split
    · exact h0
    · exact add_rel h0 _
  | e :: es, t, w, w', h => by
    have h0 := h
    obtain ⟨rfl, ht⟩ := h
    have h3 := add_rel h0 (lastStop o t)
    simp only [deeds]
    show Rel i x _ (if w.halt.isSome then _ else _)
    split
    · exact h0
    split
    · exact deeds_rel hg o es t (hg _ _ e h0)
    · rw [show (w.off i x).add (lastStop o t) = (w.add (lastStop o t)).off i x from rfl, mute_off (w.add (lastStop o t)) ht]
      split
      · exact deeds_rel hg o es none h3
      · exact deeds_rel hg o es _ (hg _ _ e h3)

theorem ownEv_off (w : W) {o : Nd} (ho : OkN i o) : (w.off i x).ownEv o = w.ownEv o := by
  funext e; unfold W.ownEv; simp only [owned_off w ho]

/-- What was being created before goes on. -/
theorem back_rel {u u' w w' : W} (h0 : Rel i x u u') (h : Rel i x w w') : Rel i x (u.back w) (u'.back w') := by
  obtain ⟨rfl, _⟩ := h0
  obtain ⟨rfl, ht⟩ := h
  exact ⟨rfl, ht⟩

theorem fall_rel (hf : Sim i x f f') (p : Phase) {o : Nd} (ho : OkN i o) (no : Option Path) (ex : List Tag) (z : Tag × Val) {u u' w w' : W} (h0 : Rel i x u u') (h : Rel i x w w') :
    Rel i x (fall f p o no ex u z w) (fall f' p o no ex u' z w') := by
  obtain ⟨rfl, ht⟩ := h
  have key : ∀ v : W, OkN i v.t → Rel i x
      (if (v.owned o z.1.1 z.2).isNone && (nearest no z.1.1 (v.holders o)).isNone then raise f p o no ex z.1.1 z.2 v else
        if (u.back (f v.t (v.newStops o z.1.1) v)).halt.isSome then u.back (f v.t (v.newStops o z.1.1) v) else raise f p o no ex z.1.1 z.2 (u.back (f v.t (v.newStops o z.1.1) v)))
      (if ((v.off i x).owned o z.1.1 z.2).isNone && (nearest no z.1.1 ((v.off i x).holders o)).isNone then raise f' p o no ex z.1.1 z.2 (v.off i x) else
        if (u'.back (f' v.t (v.newStops o z.1.1) (v.off i x))).halt.isSome then u'.back (f' v.t (v.newStops o z.1.1) (v.off i x)) else
          raise f' p o no ex z.1.1 z.2 (u'.back (f' v.t (v.newStops o z.1.1) (v.off i x)))) := by
    intro v hv
    rw [owned_off v ho, holders_off v ho]
    split
    · exact raise_rel hf p ho no ex _ _ ⟨rfl, hv⟩
    · have h2 := back_rel h0 (hf _ (v.newStops o z.1.1) v (v.off i x) hv ⟨rfl, hv⟩)
      generalize u.back (f v.t (v.newStops o z.1.1) v) = q at h2 ⊢
      obtain ⟨h2, ht2⟩ := h2
      rw [h2]
      show Rel i x _ (if q.halt.isSome then _ else _)
      split
      · exact ⟨rfl, ht2⟩
      · exact raise_rel hf p ho no ex _ _ ⟨rfl, ht2⟩
  exact key { w with ahead := z.1 :: w.ahead } ht

theorem or_rel {w w' : W} (h : Rel i x w w') (c : Halt) : Rel i x { w with halt := w.halt.or (some c) } { w' with halt := w'.halt.or (some c) } := by
  obtain ⟨rfl, ht⟩ := h
  exact ⟨rfl, ht⟩

theorem close_rel (hf : Sim i x f f') (o : Nd) {u u' w w' : W} (h0 : Rel i x u u') (h : Rel i x w w') : Rel i x (close f o u w) (close f' o u' w') := by
  have hu := h0
  obtain ⟨rfl, _⟩ := h0
  obtain ⟨rfl, ht⟩ := h
  unfold close
  show Rel i x _ (if u.base.isSome && w.halt.isSome then _ else match w.halt with | some (.threw v) => _ | _ => _)
  split
  · exact ⟨rfl, ht⟩
  · cases w.halt with
    | none => exact back_rel hu ⟨rfl, ht⟩
    | some c =>
      cases c with
      | depth => exact back_rel hu ⟨rfl, ht⟩
      | threw v =>
        dsimp only
        have h2 := hf w.t (w.newStops o w.left) { w with halt := none } { w.off i x with halt := none } ht ⟨rfl, ht⟩
        exact back_rel hu (or_rel h2 (.threw v))

/-- **What follows from the side effects of new content does not depend on the flag**, and `hy`, which only an `{#await}` reads, does not matter either. -/
theorem absorb_rel (hy hy' : Bool) (p : Phase) : ∀ (k : Nat) {o : Nd} (no : Option Path) (evs : List Ev) {w w' : W}, OkN i o → Rel i x w w' →
    Rel i x (absorb hy p k o no evs w) (absorb hy' p k o no evs w')
  | 0, _, _, _, w, _, _, h => by obtain ⟨rfl, ht⟩ := h; exact ⟨rfl, ht⟩
  | k + 1, o, no, evs, w, w', ho, h => by
    have hf : Sim i x (fun o evs w => absorb hy p k o none evs w) (fun o evs w => absorb hy' p k o none evs w) := fun o evs w w' ho h => absorb_rel hy hy' p k none evs ho h
    have h0 := h
    obtain ⟨rfl, ht⟩ := h
    simp only [absorb]
    rw [early_ok ht hy, early_ok (w := w.off i x) ht hy']
    split
    · exact add_rel h0 _
    · rw [show (w.off i x).t = w.t from rfl, ownEv_off w ho, holders_off w ht]
      have hn : ∀ b ∈ (w.holders w.t).filter fun b => !(bnds o).any (·.L == b.L), OkD i b := fun b hb => holder_ok w ht b (List.mem_filter.mp hb).1
      generalize (w.holders w.t).filter (fun b => !(bnds o).any (·.L == b.L)) = news at hn ⊢
      generalize scan news evs.length [] (evs.map (w.ownEv o)) = r
      have h1 := deeds_rel (x := x) (g := deed (fun o evs w => absorb hy p k o none evs w) hy p o news) (g' := deed (fun o evs w => absorb hy' p k o none evs w) hy' p o news)
        (fun w w' e h => deed_rel hf hy hy' p ho hn h e) w.t r.1 none (w := w.start o evs) (w' := (w.off i x).start o evs) ⟨rfl, ht⟩
      generalize deeds (deed (fun o evs w => absorb hy p k o none evs w) hy p o news) w.t none r.1 (w.start o evs) = u at h1 ⊢
      obtain ⟨h1, ht1⟩ := h1
      rw [h1]
      rw [show (u.off i x).halt = u.halt from rfl]
      refine close_rel hf o h0 ?_
      cases r.2.2 with
      | none => exact ⟨rfl, ht1⟩
      | some z =>
      cases u.halt with
      | some c => exact ⟨rfl, ht1⟩
      | none => exact fall_rel hf p ho no _ z h0 ⟨rfl, ht1⟩

end
end SvelteSSR.Pkg00Front34
