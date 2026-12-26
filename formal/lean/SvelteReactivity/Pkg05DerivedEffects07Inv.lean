/-
  Annex D.1, package 05-derived-effects-07: the machine agrees with the view of its log (`Inv`), and the agent state
  that the code sees agrees with the innermost execution (`Rel`). Both are kept by the changes of the state.
-/
import SvelteReactivity.Pkg05DerivedEffects07View

namespace SvelteReactivity.Pkg05DerivedEffects07

theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : upd f a b a = b := by simp [upd]
theorem upd_ne {α β : Type} [DecidableEq α] {f : α → β} {a x : α} {b : β} (h : x ≠ a) : upd f a b x = f x := by
  simp [upd, h]

/-- A recorded read, as the view describes it. -/
def Dp.rd (p : Dp) : Rd := (p.sig, match p.sig with | .der _ => 0 | _ => p.ver)

/-- The view of the log of a state. -/
def St.view (st : St) : View := Pkg05DerivedEffects07.view st.log

theorem view_emit (st : St) (ev : Ev) : (st.emit ev).view = vstep st.view ev := view_snoc _ _

/-- What the state says and what the log says are the same. -/
structure Inv (st : St) : Prop where
  last : ∀ e, (st.effs e).dead = false → st.view.last e = (st.effs e).deps.map Dp.rd
  td : ∀ e, st.view.tdOk e = (st.effs e).td.isSome
  rd : ∀ s, st.view.rd s = Dp.rd ⟨s, st.ver s⟩
  maker : ∀ s, st.view.maker s = st.maker s
  owner : ∀ d, st.view.owner d = (st.ders d).owner
  kind : ∀ e, st.view.kind e = (st.effs e).kind
  bnd : ∀ e, st.view.bnd e = (st.effs e).bnd
  opened : st.view.opened = st.opened
  cnt : ∀ b, st.opened.countP (fun p => decide (p.2 = b)) = st.cval b
  fresh : ∀ e, st.ne ≤ e → (st.effs e).dead = false
  good : LogGood st.log

/-- The agent state `c` agrees with the innermost execution. -/
structure Rel (c : Ctx) (st : St) : Prop where
  ne : st.view.stack ≠ []
  ae : st.view.cur.ae = c.ae
  ar : st.view.cur.ar = c.ar
  ut : st.view.cur.ut = c.ut
  reads : c.tracks = true → st.isDead c.ae = false → st.view.cur.reads = st.acc.map Dp.rd

/-- Destroyed effects stay destroyed. -/
def DeadLe (st st' : St) : Prop := ∀ e, (st.effs e).dead = true → (st'.effs e).dead = true

/-- An operation that ends in the execution in which it started, which has made no read. -/
structure Q (st st' : St) : Prop where
  stack : st'.view.stack = st.view.stack
  acc : st'.acc = st.acc
  dead : DeadLe st st'

/-- Code with agent state `c`: it ends in the execution in which it started. -/
structure X (c : Ctx) (st st' : St) : Prop where
  stack : ∃ ds, st'.view.stack = addR ds st.view.stack
  rel : Rel c st'
  quiet : c.tracks = false → Q st st'
  dead : DeadLe st st'

theorem DeadLe.refl (st : St) : DeadLe st st := fun _ h => h
theorem DeadLe.trans {a b c : St} (h : DeadLe a b) (h' : DeadLe b c) : DeadLe a c := fun e he => h' e (h e he)
theorem Q.refl (st : St) : Q st st := ⟨rfl, rfl, .refl _⟩
theorem Q.trans {a b c : St} (h : Q a b) (h' : Q b c) : Q a c :=
  ⟨h'.stack.trans h.stack, h'.acc.trans h.acc, h.dead.trans h'.dead⟩

theorem isDead_mono {st st' : St} (h : DeadLe st st') {ae : Option Nat} (hd : st'.isDead ae = false) :
    st.isDead ae = false := by
  cases ae with
  | none => rfl
  | some e =>
    simp only [St.isDead] at hd ⊢
    cases hh : (st.effs e).dead with
    | false => rfl
    | true => rw [h e hh] at hd; cases hd

theorem Rel.q {c : Ctx} {st st' : St} (h : Rel c st) (q : Q st st') : Rel c st' := by
  have hc : st'.view.cur = st.view.cur := by simp [View.cur, q.stack]
  exact ⟨by rw [q.stack]; exact h.ne, by rw [hc]; exact h.ae, by rw [hc]; exact h.ar, by rw [hc]; exact h.ut,
    fun h1 h2 => by rw [hc, q.acc]; exact h.reads h1 (isDead_mono q.dead h2)⟩

theorem addR_nil : ∀ fs : List Fm, addR [] fs = fs
  | [] => rfl
  | f :: fs => by simp [addR]

theorem addR_addR (a b : List Rd) : ∀ fs : List Fm, addR b (addR a fs) = addR (a ++ b) fs
  | [] => rfl
  | f :: fs => by simp [addR]

theorem Q.x {c : Ctx} {st st' : St} (q : Q st st') (h : Rel c st) : X c st st' :=
  ⟨⟨[], by rw [addR_nil]; exact q.stack⟩, h.q q, fun _ => q, q.dead⟩

theorem X.trans {k : Ctx} {a b c : St} (h : X k a b) (h' : X k b c) : X k a c := by
  obtain ⟨d1, e1⟩ := h.stack
  obtain ⟨d2, e2⟩ := h'.stack
  exact ⟨⟨d1 ++ d2, by rw [e2, e1, addR_addR]⟩, h'.rel, fun ht => (h.quiet ht).trans (h'.quiet ht), h.dead.trans h'.dead⟩

/-! ### Changes that the view does not see, and simple events -/

/-- The parts of the state that `Inv` and `Q` mention, except the log. -/
def St.core (st : St) := (st.effs, st.ne, st.ver, st.maker, st.opened, st.cval, st.acc, fun d => (st.ders d).owner)

theorem Inv.core {st st' : St} (h : Inv st) (hl : st'.log = st.log) (hc : st'.core = st.core) : Inv st' := by
  simp only [St.core, Prod.mk.injEq] at hc
  obtain ⟨h1, h0, h2, h3, h4, h5, -, h7⟩ := hc
  have hv : st'.view = st.view := by simp [St.view, hl]
  exact ⟨by rw [hv, h1]; exact h.last, by rw [hv, h1]; exact h.td, by rw [hv, h2]; exact h.rd,
    by rw [hv, h3]; exact h.maker, fun d => by rw [hv]; exact (h.owner d).trans (congrFun h7 d).symm,
    by rw [hv, h1]; exact h.kind, by rw [hv, h1]; exact h.bnd, by rw [hv, h4]; exact h.opened,
    by rw [h4, h5]; exact h.cnt, by rw [h1, h0]; exact h.fresh, by rw [hl]; exact h.good⟩

theorem Q.core {st st' : St} (hl : st'.log = st.log) (hc : st'.core = st.core) : Q st st' := by
  simp only [St.core, Prod.mk.injEq] at hc
  exact ⟨by simp [St.view, hl], hc.2.2.2.2.2.2.1, fun e he => by rw [hc.1]; exact he⟩

/-- An event that the view does not see. -/
theorem Inv.emit {st : St} (h : Inv st) {ev : Ev} (hv : vstep st.view ev = st.view) (hg : Good st.view ev) :
    Inv (st.emit ev) := by
  have e : (st.emit ev).view = st.view := (view_emit _ _).trans hv
  exact ⟨by rw [e]; exact h.last, by rw [e]; exact h.td, by rw [e]; exact h.rd, by rw [e]; exact h.maker,
    by rw [e]; exact h.owner, by rw [e]; exact h.kind, by rw [e]; exact h.bnd, by rw [e]; exact h.opened, h.cnt, h.fresh,
    h.good.snoc hg⟩

theorem Q.emit {st : St} {ev : Ev} (hv : vstep st.view ev = st.view) : Q st (st.emit ev) :=
  ⟨by rw [view_emit, hv], rfl, .refl _⟩

theorem bump_core (st : St) : (bump st).core = st.core := rfl
theorem bump_log (st : St) : (bump st).log = st.log := rfl
theorem Inv.bump {st : St} (h : Inv st) : Inv (bump st) := h.core rfl rfl
theorem Q.bump (st : St) : Q st (bump st) := .core rfl rfl

/-! ### Reads and writes -/

theorem cur_cons {v : View} {f : Fm} {fs : List Fm} (h : v.stack = f :: fs) : v.cur = f := by simp [View.cur, h]

theorem Rel.tracking {c : Ctx} {st : St} (h : Rel c st) : st.view.tracking = c.tracks := by
  simp [View.tracking, Ctx.tracks, h.ar, h.ut]

theorem inv_note {c : Ctx} {st : St} (h : Inv st) (s : Sig) : Inv (note c s st) := by
  have h0 : Inv { st with acc := if records c s st then st.acc ++ [⟨s, st.ver s⟩] else st.acc } := by
    refine ⟨h.last, h.td, h.rd, h.maker, h.owner, h.kind, h.bnd, h.opened, h.cnt, h.fresh, h.good⟩
  unfold note
  have hv := view_emit { st with acc := if records c s st then st.acc ++ [⟨s, st.ver s⟩] else st.acc } (.read s)
  simp only [vstep] at hv
  exact ⟨by rw [hv]; exact h.last, by rw [hv]; exact h.td, by rw [hv]; exact h.rd, by rw [hv]; exact h.maker,
    by rw [hv]; exact h.owner, by rw [hv]; exact h.kind, by rw [hv]; exact h.bnd, by rw [hv]; exact h.opened, h.cnt, h.fresh,
    h.good.snoc trivial⟩

theorem x_note {c : Ctx} {st : St} (h : Inv st) (r : Rel c st) (s : Sig) : X c st (note c s st) := by
  obtain ⟨f, fs, hs⟩ : ∃ f fs, st.view.stack = f :: fs := by
    cases hh : st.view.stack with
    | nil => exact absurd hh r.ne
    | cons f fs => exact ⟨f, fs, rfl⟩
  have hv : (note c s st).view.stack =
      if c.tracks && decide (st.maker s ≠ c.ar) then addR [st.view.rd s] st.view.stack else st.view.stack := by
    have h1 := view_emit { st with acc := if records c s st then st.acc ++ [⟨s, st.ver s⟩] else st.acc } (.read s)
    have h2 := congrArg View.stack h1
    simp only [vstep] at h2
    have h3 : St.view { st with acc := if records c s st then st.acc ++ [⟨s, st.ver s⟩] else st.acc } = st.view := rfl
    rw [h3, r.tracking, h.maker, r.ar] at h2
    exact h2
  have hd : DeadLe st (note c s st) := fun _ h => h
  have hda : ∀ a, (note c s st).isDead a = st.isDead a := fun a => by cases a <;> rfl
  have hacc : (note c s st).acc = if records c s st then st.acc ++ [⟨s, st.ver s⟩] else st.acc := rfl
  by_cases ht : (c.tracks && decide (st.maker s ≠ c.ar)) = true
  · rw [ite_eq_left ht] at hv
    have hc : (note c s st).view.cur = { st.view.cur with reads := st.view.cur.reads ++ [st.view.rd s] } := by
      simp [View.cur, hv, hs, addR]
    refine ⟨⟨_, hv⟩, ⟨by rw [hv, hs]; simp [addR], by rw [hc]; exact r.ae, by rw [hc]; exact r.ar,
      by rw [hc]; exact r.ut, fun h1 h2 => ?_⟩, fun hf => ?_, hd⟩
    · rw [hda] at h2
      have hr : records c s st = true := by simp only [records, ht, h2]; rfl
      rw [hc, hacc, ite_eq_left hr]
      simp only [List.map_append, List.map_cons, List.map_nil, r.reads h1 h2, h.rd s]
    · rw [hf] at ht; simp at ht
  · rw [ite_eq_right ht] at hv
    have hr : records c s st = false := by simp only [records]; simp only [Bool.not_eq_true] at ht; rw [ht]; rfl
    have q : Q st (note c s st) := ⟨hv, by rw [hacc, hr]; rfl, hd⟩
    exact q.x r

theorem rd_wrote {v : View} {s s' : Sig} : ({ v with writes := upd v.writes s (v.writes s + 1) } : View).rd s' =
    (s', match s' with | .der _ => 0 | _ => if s' = s then v.writes s + 1 else v.writes s') := by
  cases s' <;> simp [View.rd, upd]

/-- A source or a count changes. -/
theorem inv_wrote {st st' : St} (h : Inv st) (s : Sig) (hs : ∀ d, s ≠ .der d) (hl : st'.log = st.log ++ [.wrote s])
    (hver : st'.ver = upd st.ver s (st.ver s + 1)) (h1 : st'.effs = st.effs) (h3 : st'.maker = st.maker)
    (h4 : st'.opened = st.opened) (h5 : st'.cval = st.cval) (h6 : st'.ders = st.ders)
    (h0 : st'.ne = st.ne) : Inv st' := by
  have hv : st'.view = { st.view with writes := upd st.view.writes s (st.view.writes s + 1) } := by
    simp only [St.view, hl, view_snoc]; rfl
  refine ⟨by rw [hv, h1]; exact h.last, by rw [hv, h1]; exact h.td, fun s' => ?_, by rw [hv, h3]; exact h.maker,
    by rw [hv, h6]; exact h.owner, by rw [hv, h1]; exact h.kind, by rw [hv, h1]; exact h.bnd,
    by rw [hv, h4]; exact h.opened, by rw [h4, h5]; exact h.cnt, by rw [h1, h0]; exact h.fresh,
    by rw [hl]; exact h.good.snoc trivial⟩
  rw [hv, rd_wrote, hver]
  have a := h.rd s'
  have b := h.rd s
  by_cases hh : s' = s
  · subst hh
    cases s' with
    | der d => exact absurd rfl (hs d)
    | src i => simp_all [View.rd, Dp.rd, upd]
    | cnt i => simp_all [View.rd, Dp.rd, upd]
  · cases s' <;> simp_all [View.rd, Dp.rd, upd]

theorem q_wrote {st st' : St} (s : Sig) (hl : st'.log = st.log ++ [.wrote s]) (h1 : st'.effs = st.effs)
    (h2 : st'.acc = st.acc) : Q st st' :=
  ⟨by simp only [St.view, hl, view_snoc]; rfl, h2, fun e he => by rw [h1]; exact he⟩

theorem inv_setSrc {st : St} (h : Inv st) (i : Nat) (v : Prim) : Inv (setSrc i v st) :=
  inv_wrote h (.src i) (fun _ => nofun) rfl rfl rfl rfl rfl rfl rfl rfl
theorem q_setSrc (st : St) (i : Nat) (v : Prim) : Q st (setSrc i v st) := q_wrote (.src i) rfl rfl rfl

/-! ### Creation -/

theorem inv_newSrc {c : Ctx} {st : St} (h : Inv st) (r : Rel c st) (v : Prim) : Inv (newSrc c v st) := by
  have hv : (newSrc c v st).view = { st.view with maker := upd st.view.maker (.src st.ns) st.view.cur.ar } :=
    view_snoc _ _
  refine ⟨by rw [hv]; exact h.last, by rw [hv]; exact h.td, by rw [hv]; exact h.rd, fun s => ?_,
    by rw [hv]; exact h.owner, by rw [hv]; exact h.kind, by rw [hv]; exact h.bnd,
    by rw [hv]; exact h.opened, h.cnt, h.fresh, h.good.snoc trivial⟩
  rw [hv]
  show upd _ _ _ s = upd _ _ _ s
  rw [r.ar]; simp only [upd, h.maker]
theorem q_newSrc (c : Ctx) (v : Prim) (st : St) : Q st (newSrc c v st) :=
  ⟨(congrArg View.stack (view_emit _ _) : _), rfl, fun _ h => h⟩

theorem inv_newDer {c : Ctx} {st : St} (h : Inv st) (r : Rel c st) (fn : Val) : Inv (newDer c fn st) := by
  have hv : (newDer c fn st).view = { st.view with
      maker := upd st.view.maker (.der st.nd) st.view.cur.ar, owner := upd st.view.owner st.nd st.view.cur.ae } :=
    view_snoc _ _
  refine ⟨by rw [hv]; exact h.last, by rw [hv]; exact h.td, by rw [hv]; exact h.rd, fun s => ?_, fun d => ?_,
    by rw [hv]; exact h.kind, by rw [hv]; exact h.bnd,
    by rw [hv]; exact h.opened, h.cnt, h.fresh, h.good.snoc trivial⟩
  · rw [hv]
    show upd _ _ _ s = upd _ _ _ s
    rw [r.ar]; simp only [upd, h.maker]
  · rw [hv]
    show upd _ _ _ d = (upd st.ders _ _ d).owner
    rw [r.ae]; simp only [upd, h.owner]; split <;> rfl
theorem q_newDer (c : Ctx) (fn : Val) (st : St) : Q st (newDer c fn st) :=
  ⟨(congrArg View.stack (view_emit _ _) : _), rfl, fun _ h => h⟩

/-- A change of the record of one effect that keeps what `Inv` mentions. -/
theorem inv_setE {st : St} (h : Inv st) (e : Nat) (r : ER) (h1 : r.dead = false → (st.effs e).dead = false ∧ r.deps = (st.effs e).deps)
    (h2 : r.td = (st.effs e).td) (h3 : r.kind = (st.effs e).kind) (h4 : r.bnd = (st.effs e).bnd)
    (h5 : r.dead = true → (st.effs e).dead = true ∨ e < st.ne) : Inv (st.setE e r) := by
  refine ⟨fun x hx => ?_, fun x => ?_, h.rd, h.maker, h.owner, fun x => ?_, fun x => ?_, h.opened, h.cnt, fun x hx => ?_, h.good⟩
  · show st.view.last x = _
    simp only [St.setE, upd] at hx ⊢
    split at hx
    · next hh => subst hh; rw [ite_eq_left rfl, (h1 hx).2]; exact h.last _ (h1 hx).1
    · next hh => rw [ite_eq_right hh]; exact h.last x hx
  · show st.view.tdOk x = _
    simp only [St.setE, upd]; split
    · next hh => subst hh; rw [h2]; exact h.td _
    · exact h.td x
  · show st.view.kind x = _
    simp only [St.setE, upd]; split
    · next hh => subst hh; rw [h3]; exact h.kind _
    · exact h.kind x
  · show st.view.bnd x = _
    simp only [St.setE, upd]; split
    · next hh => subst hh; rw [h4]; exact h.bnd _
    · exact h.bnd x
  · have hf := h.fresh x hx
    simp only [St.setE, upd]; split
    · next hh =>
      subst hh
      cases hd : r.dead with
      | false => rfl
      | true =>
        rcases h5 hd with h6 | h6
        · rw [h6] at hf; cases hf
        · exact absurd h6 (Nat.not_lt.mpr hx)
    · exact hf

theorem q_setE (st : St) (e : Nat) (r : ER) (h : (st.effs e).dead = true → r.dead = true) : Q st (st.setE e r) := by
  refine ⟨rfl, rfl, fun x hx => ?_⟩
  simp only [St.setE, upd]; split
  · next hh => subst hh; exact h hx
  · exact hx

theorem inv_clearKids {st : St} (h : Inv st) (e : Nat) : Inv (clearKids e st) :=
  inv_setE h e _ (fun x => ⟨x, rfl⟩) rfl rfl rfl .inl
theorem q_clearKids (st : St) (e : Nat) : Q st (clearKids e st) := q_setE st e _ id
theorem inv_kill {st : St} (h : Inv st) {e : Nat} (he : e < st.ne) : Inv (kill e st) :=
  inv_setE h e _ nofun rfl rfl rfl (fun _ => .inr he)
theorem q_kill (st : St) (e : Nat) : Q st (kill e st) := q_setE st e _ (fun _ => rfl)

theorem inv_addEff {c : Ctx} {st : St} (h : Inv st) (r : Rel c st) (kind : EKind) (fn : Val) :
    Inv (addEff c kind fn st) := by
  have hv : (addEff c kind fn st).view = vstep st.view (.madeE st.ne kind) := view_snoc _ _
  have he : ∀ x, (addEff c kind fn st).effs x = upd st.effs st.ne (newER c kind fn st) x := fun _ => rfl
  refine ⟨fun x hx => ?_, fun x => ?_, by rw [hv]; exact h.rd, by rw [hv]; exact h.maker,
    by rw [hv]; exact h.owner, fun x => ?_, fun x => ?_,
    by rw [hv]; exact h.opened, h.cnt, fun x hx => ?_, h.good.snoc trivial⟩
  · rw [hv, he] at *
    show upd _ _ _ x = _
    simp only [upd] at hx ⊢
    split
    · rfl
    · next hh => rw [ite_eq_right hh] at hx; exact h.last x hx
  · rw [hv, he]
    show upd _ _ _ x = _
    simp only [upd]; split
    · rfl
    · exact h.td x
  · rw [hv, he]
    show upd _ _ _ x = _
    simp only [upd]; split
    · rfl
    · exact h.kind x
  · rw [hv, he]
    show upd _ _ _ x = _
    simp only [upd]; split
    · simp only [newER, curB, r.ae]
      congr 1
      cases c.ae with
      | none => rfl
      | some p => exact h.bnd p
    · exact h.bnd x
  · rw [he]
    simp only [upd]; split
    · rfl
    · exact h.fresh x (Nat.le_of_succ_le hx)

theorem q_addEff {st : St} (h : Inv st) (c : Ctx) (kind : EKind) (fn : Val) : Q st (addEff c kind fn st) := by
  refine ⟨(congrArg View.stack (view_emit _ _) : _), rfl, fun x hx => ?_⟩
  show (upd st.effs _ _ x).dead = true
  simp only [upd]; split
  · next hh => subst hh; rw [h.fresh _ (Nat.le_refl _)] at hx; cases hx
  · exact hx

theorem inv_addKid {st : St} (h : Inv st) (p : Option Nat) (e : Nat) : Inv (addKid p e st) := by
  cases p with
  | none => exact h
  | some p => exact inv_setE h p _ (fun x => ⟨x, rfl⟩) rfl rfl rfl .inl
theorem q_addKid (st : St) (p : Option Nat) (e : Nat) : Q st (addKid p e st) := by
  cases p with
  | none => exact .refl _
  | some p => exact q_setE st p _ id

theorem inv_newEff {c : Ctx} {st : St} (h : Inv st) (r : Rel c st) (kind : EKind) (fn : Val) :
    Inv (newEff c kind fn st) := by
  have := inv_addKid (inv_addEff h r kind fn) c.ae st.ne
  unfold newEff
  split
  · exact this.bump
  · exact this

theorem q_newEff {st : St} (h : Inv st) (c : Ctx) (kind : EKind) (fn : Val) : Q st (newEff c kind fn st) := by
  have := (q_addEff h c kind fn).trans (q_addKid _ c.ae st.ne)
  unfold newEff
  split
  · exact this.trans (.bump _)
  · exact this

/-- The new effect has not run. -/
theorem newEff_new (c : Ctx) (kind : EKind) (fn : Val) (st : St) :
    (newEff c kind fn st).view.ran st.ne = false ∧ (newEff c kind fn st).view.kind st.ne = kind := by
  have h1 : (newEff c kind fn st).view = (addEff c kind fn st).view := by
    unfold newEff addKid
    split <;> (split <;> rfl)
  have h2 : (addEff c kind fn st).view = vstep st.view (.madeE st.ne kind) := view_snoc _ _
  rw [h1, h2]
  exact ⟨upd_same _ _ _, upd_same _ _ _⟩

/-! ### Pending work -/

theorem inv_startWork {c : Ctx} {st : St} (h : Inv st) (r : Rel c st) : Inv (startWork c st) := by
  have hb : st.view.cur.ae.bind st.view.bnd = curB c st := by
    rw [r.ae]
    cases hh : c.ae with
    | none => simp [curB, hh]
    | some p => simp [curB, hh, h.bnd]
  unfold startWork
  cases hc : curB c st with
  | none =>
    refine Inv.emit (st := { st with nw := st.nw + 1 }) (h.core rfl rfl) ?_ trivial
    show (match st.view.cur.ae.bind st.view.bnd with | some b => _ | none => _) = _
    rw [hb, hc]
  | some b =>
    have hv : (St.emit { st with nw := st.nw + 1 } (.work st.nw)).view =
        { st.view with opened := st.view.opened ++ [(st.nw, b)] } := by
      rw [view_emit]
      show (match st.view.cur.ae.bind st.view.bnd with | some b => _ | none => _) = _
      rw [hb, hc]; rfl
    refine Inv.bump (inv_wrote (st := { St.emit { st with nw := st.nw + 1 } (.work st.nw) with
        opened := st.opened ++ [(st.nw, b)], cval := upd st.cval b (st.cval b + 1) }) ?_ (.cnt b) (fun _ => nofun)
        rfl rfl rfl rfl rfl rfl rfl rfl)
    have hv' : St.view { St.emit { st with nw := st.nw + 1 } (.work st.nw) with
        opened := st.opened ++ [(st.nw, b)], cval := upd st.cval b (st.cval b + 1) } = _ := hv
    refine ⟨by rw [hv']; exact h.last, by rw [hv']; exact h.td, by rw [hv']; exact h.rd, by rw [hv']; exact h.maker,
      by rw [hv']; exact h.owner, by rw [hv']; exact h.kind, by rw [hv']; exact h.bnd,
      by rw [hv']; show _ ++ _ = _ ++ _; rw [h.opened], fun x => ?_, h.fresh, h.good.snoc trivial⟩
    show List.countP _ (st.opened ++ [(st.nw, b)]) = upd _ _ _ x
    simp only [List.countP_append, h.cnt x, List.countP_cons, List.countP_nil, upd]
    by_cases hx : x = b
    · subst hx; simp
    · simp [Ne.symm hx, hx]

theorem q_startWork (c : Ctx) (st : St) : Q st (startWork c st) := by
  have h1 : (St.emit { st with nw := st.nw + 1 } (.work st.nw)).view.stack = st.view.stack := by
    rw [view_emit]
    show View.stack (match st.view.cur.ae.bind st.view.bnd with | some b => _ | none => _) = _
    split <;> rfl
  have q1 : Q st (St.emit { st with nw := st.nw + 1 } (.work st.nw)) := ⟨h1, rfl, fun _ h => h⟩
  unfold startWork
  split
  · exact q1.trans (q_wrote (.cnt _) rfl rfl rfl)
  · exact q1

theorem countP_erase {α : Type} [DecidableEq α] (p : α → Bool) (a : α) :
    ∀ l : List α, a ∈ l → (l.erase a).countP p = l.countP p - if p a then 1 else 0
  | [], h => by cases h
  | x :: l, h => by
    by_cases hx : x = a
    · subst hx
      simp only [List.erase_cons_head, List.countP_cons]; omega
    · have hm : a ∈ l := by
        cases h with
        | head => exact absurd rfl hx
        | tail _ h => exact h
      have ih := countP_erase p a l hm
      have hp : p a = true → 0 < l.countP p := fun h => List.countP_pos_iff.mpr ⟨a, hm, h⟩
      rw [List.erase_cons_tail (by simpa using hx), List.countP_cons, List.countP_cons, ih]
      cases hh : p a with
      | false => simp
      | true => have := hp hh; simp only [ite_true]; omega

theorem inv_endWork {st : St} (h : Inv st) (w : Nat) : Inv (endWork w st) := by
  unfold endWork
  split
  · next w' b hf =>
    have hm : (w', b) ∈ st.opened := List.mem_of_find?_eq_some hf
    let s1 : St := { st with opened := st.opened.erase (w', b), cval := upd st.cval b (st.cval b - 1) }.emit (.done w' b)
    have hv : s1.view = { st.view with opened := st.view.opened.erase (w', b) } := view_snoc _ _
    refine Inv.bump (inv_wrote (st := s1) ?_ (.cnt b) (fun _ => nofun) rfl rfl rfl rfl rfl rfl rfl rfl)
    refine ⟨by rw [hv]; exact h.last, by rw [hv]; exact h.td, by rw [hv]; exact h.rd, by rw [hv]; exact h.maker,
      by rw [hv]; exact h.owner, by rw [hv]; exact h.kind, by rw [hv]; exact h.bnd,
      by rw [hv]; show List.erase _ _ = List.erase _ _; rw [h.opened], fun x => ?_, h.fresh, h.good.snoc trivial⟩
    show List.countP _ (st.opened.erase (w', b)) = upd _ _ _ x
    rw [countP_erase _ _ _ hm, h.cnt x]
    simp only [upd]
    by_cases hx : x = b
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  · exact h

theorem q_endWork (st : St) (w : Nat) : Q st (endWork w st) := by
  unfold endWork
  split
  · next w' b hf =>
    let s1 : St := { st with opened := st.opened.erase (w', b), cval := upd st.cval b (st.cval b - 1) }.emit (.done w' b)
    have q1 : Q st s1 := ⟨(congrArg View.stack (view_emit _ _) : _), rfl, fun _ h => h⟩
    exact q1.trans (q_wrote (.cnt b) rfl rfl rfl)
  · exact .refl _

end SvelteReactivity.Pkg05DerivedEffects07
