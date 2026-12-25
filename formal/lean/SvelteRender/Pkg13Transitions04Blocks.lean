/-
  Annex D.6 (SvelteRender), work package 13-transitions-04: who requests a GetTransitionConfiguration,
  and that its exceptions are raised (transition.fn.error).

  `error_boundary` (`Pkg13Transitions04Reqs.lean`) says that an exception that was raised for `w` goes to
  the nearest boundary around `w`. This file adds that

  * GetTransitionConfiguration raises an exception when, and only when, one of its evaluations throws
    (`getConfig_throws`);
  * for an outro, `w` is the block of the content whose update removes the content with the element, and
    for an intro requested by a block, the block whose update shows that content again
    (`Requests`, `flush_requests`, `error_outro_construct`);
  * for an element that the flush creates, `w` is the element itself (`error_new_content`).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions04Reqs

namespace SvelteRender.Pkg13Transitions04

variable (C : Ctx)

/-! ## The exceptions of GetTransitionConfiguration -/

/-- Whether one of the evaluations of a directive throws: its function reference, its parameters
    expression or its function (sec-gettransitionconfiguration). -/
def Dir.throws (S : St) (d : Dir) : Bool :=
  throwsNow S d.ref.thr || (d.params.map (fun p => throwsNow S p.thr)).getD false || throwsNow S d.fn.thr

theorem throwsNow_env {S S' : St} (h : S'.env = S.env) (t : Thr) : throwsNow S' t = throwsNow S t := by
  cases t <;> simp [throwsNow, h]

theorem evalPart_throws (m i n : Nat) (p : Part) {S : St} (h : S.rx = none ∧ S.ax = none) :
    (evalPart C m i n p S).2 = throwsNow S p.thr ∧ (evalPart C m i n p S).1.env = S.env ∧
      (evalPart C m i n p S).1.rx = none ∧ (evalPart C m i n p S).1.ax = none := by
  have l := evalPart_le C m i n p h
  exact ⟨throwsNow_env l.env _, l.env, l.ctx.1.trans h.1, l.ctx.2.1.trans h.2⟩

theorem evalDir_throws (m i : Nat) (d : Dir) {S : St} (h : S.rx = none ∧ S.ax = none) :
    (evalDir C m i d S).2 = d.throws S := by
  obtain ⟨a1, a2, a3⟩ := evalPart_throws C m i 0 d.ref h
  unfold evalDir Dir.throws
  dsimp only
  rw [a1]
  cases throwsNow S d.ref.thr with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.false_or]
    cases d.params with
    | none =>
      dsimp only
      obtain ⟨b1, _⟩ := evalPart_throws C m i 2 d.fn a3
      simp only [Bool.false_eq_true, ite_false, Option.map_none, Option.getD_none, Bool.false_or]
      rw [b1, throwsNow_env a2]
    | some p =>
      dsimp only
      obtain ⟨b1, b2, b3⟩ := evalPart_throws C m i 1 p a3
      rw [b1, throwsNow_env a2]
      simp only [Option.map_some, Option.getD_some]
      cases throwsNow S p.thr with
      | true => simp
      | false =>
        obtain ⟨c1, _⟩ := evalPart_throws C m i 2 d.fn b3
        simp only [Bool.false_eq_true, ite_false, Bool.false_or]
        rw [c1, throwsNow_env b2, throwsNow_env a2]

/-- **GetTransitionConfiguration throws exactly when an evaluation does** (transition.fn.error): when the
    function reference, the parameters expression or the function throws, the operation throws and
    raises the exception for `w`, with the boundaries around `w`; otherwise it raises nothing. -/
theorem getConfig_throws {w : Who} {bs : List (Nat × Bool)} (intro : Bool) {m : Nat} {S : St} {y : Mgr}
    {x : ElI} (hy : S.mgrs[m]? = some y) (hx : S.els[y.i]? = some x) (hc : y.cfg = false)
    (hw : bsOf S w = some bs) :
    (getConfig C w intro m S).2 = y.d.throws S ∧
      ∃ h3, (∀ e ∈ h3, DirCode m y.i e) ∧ (getConfig C w intro m S).1.hist =
        S.hist ++ .call w m y.i x.d.bind intro :: h3 ++ (if y.d.throws S then [.raise w bs] else []) := by
  have t : (withoutCtx (evalDir C m y.i y.d) (emit (.call w m y.i x.d.bind intro) S)).2 = y.d.throws S :=
    evalDir_throws C m y.i y.d (S := { emit (.call w m y.i x.d.bind intro) S with
      rx := none, ax := none, unt := S.unt }) ⟨rfl, rfl⟩
  have l : Le (DirCode m y.i) (emit (.call w m y.i x.d.bind intro) S)
      (withoutCtx (evalDir C m y.i y.d) (emit (.call w m y.i x.d.bind intro) S)).1 :=
    inCtx_le (evalDir_le C m y.i y.d ⟨rfl, rfl⟩)
  unfold getConfig
  rw [hy]; dsimp only; rw [hx]; dsimp only
  simp only [hc, Bool.false_eq_true, ite_false]
  generalize withoutCtx (evalDir C m y.i y.d) (emit (.call w m y.i x.d.bind intro) S) = K at t l
  obtain ⟨u, h1, _, h2, _⟩ := l.hist
  have hw' : bsOf K.1 w = some bs := l.sta.bsOf hw
  rw [t]
  cases y.d.throws S with
  | true => exact ⟨rfl, u, h2, by simp [raise, hw', emit, h1]⟩
  | false => exact ⟨rfl, u, h2, by simp [setMgr, h1, emit]⟩

/-! ## Who requests -/

/-- The step from `S` to `S'` only adds records and events, and the events satisfy `P`. -/
def Adds (P : Ev → Prop) (S S' : St) : Prop := Sta S S' ∧ ∃ t, S'.hist = S.hist ++ t ∧ ∀ e ∈ t, P e

theorem Adds.refl {P : Ev → Prop} (S : St) : Adds P S S := ⟨.refl S, [], by simp, by simp⟩

theorem Adds.trans {P : Ev → Prop} {a b c : St} (h : Adds P a b) (k : Adds P b c) : Adds P a c := by
  obtain ⟨h0, t, h1, h2⟩ := h
  obtain ⟨k0, u, k1, k2⟩ := k
  exact ⟨h0.trans k0, t ++ u, by rw [k1, h1, List.append_assoc], fun e he => (List.mem_append.mp he).elim (h2 e) (k2 e)⟩

theorem Adds.imp {P Q : Ev → Prop} (hpq : ∀ e, P e → Q e) {a b : St} (h : Adds P a b) : Adds Q a b := by
  obtain ⟨h0, t, h1, h2⟩ := h
  exact ⟨h0, t, h1, fun e he => hpq e (h2 e he)⟩

/-- States with the same records and history. -/
def Same (S S' : St) : Prop :=
  S'.els = S.els ∧ S'.effs = S.effs ∧ S'.mgrs = S.mgrs ∧ S'.hist = S.hist

theorem Same.adds {P : Ev → Prop} {S S' : St} (h : Same S S') : Adds P S S' :=
  ⟨.same h.1 h.2.1 h.2.2.1, [], by simp [h.2.2.2], by simp⟩

theorem Same.then {P : Ev → Prop} {a b c : St} (h : Same a b) (k : Adds P b c) : Adds P a c :=
  h.adds.trans k

/-- A step inside another context. -/
theorem inCtx_adds {P : Ev → Prop} {α : Type} {f : St → St × α} {S : St} {rx ax : Option Rx} {unt : Bool}
    (h : Adds P { S with rx := rx, ax := ax, unt := unt } (f { S with rx := rx, ax := ax, unt := unt }).1) :
    Adds P S (inCtx rx ax unt f S).1 := by
  have a : Same S { S with rx := rx, ax := ax, unt := unt } := ⟨rfl, rfl, rfl, rfl⟩
  have b : Same (f { S with rx := rx, ax := ax, unt := unt }).1 (inCtx rx ax unt f S).1 := ⟨rfl, rfl, rfl, rfl⟩
  exact (a.adds.trans h).trans b.adds

theorem Le.adds {P : Ev → Prop} {a b : St} (h : Le P a b) : Adds P a b := by
  obtain ⟨t, h1, _, h2, _⟩ := h.hist
  exact ⟨h.sta, t, h1, h2⟩

/-- A GetTransitionConfiguration for a target is one of an intro; one for the block `e` of the element `i`
    satisfies `R e i intro`. -/
def By (R : Nat → Nat → Bool → Prop) : Ev → Prop
  | .call (.target _) _ _ _ intro => intro = true
  | .call (.block e) _ i _ intro => R e i intro
  | _ => True

theorem Calm.by {R : Nat → Nat → Bool → Prop} {e : Ev} (h : Calm e) : By R e := by
  cases e <;> first | exact h.elim | trivial

theorem Des.by {L : List Nat} {R : Nat → Nat → Bool → Prop} {e : Ev} (h : Des L e) : By R e := by
  cases e <;> first | exact Calm.by (R := R) h | trivial

theorem By.imp {R R' : Nat → Nat → Bool → Prop} (h : ∀ e i b, R e i b → R' e i b) (e : Ev) (k : By R e) :
    By R' e := by
  cases e with
  | call w => cases w <;> first | exact k | exact h _ _ _ k
  | _ => trivial

/-- Every GetTransitionConfiguration is one for `w`, of an element of `L`, in the direction `intro`. -/
def CallIn (w : Who) (intro : Bool) (L : List Nat) : Ev → Prop
  | .call w' _ i _ intro' => w' = w ∧ intro' = intro ∧ i ∈ L
  | _ => True

theorem Calm.callIn {w : Who} {b : Bool} {L : List Nat} {e : Ev} (h : Calm e) : CallIn w b L e := by
  cases e <;> first | exact h.elim | trivial

/-- The manager `m` is one of an element of `L`. -/
def MIn (S : St) (L : List Nat) (m : Nat) : Prop := ∃ y, S.mgrs[m]? = some y ∧ y.i ∈ L

theorem MIn.mono {S S' : St} {L : List Nat} {m : Nat} (h : Sta S S') (k : MIn S L m) : MIn S' L m := by
  obtain ⟨y, a, b⟩ := k
  obtain ⟨y', a', b', _⟩ := h.mgrs _ _ a
  exact ⟨y', a', b' ▸ b⟩

variable {L : List Nat}

theorem getConfig_adds (w : Who) (intro : Bool) {m : Nat} {S : St} (h : MIn S L m) :
    Adds (CallIn w intro L) S (getConfig C w intro m S).1 := by
  obtain ⟨y, hy, hi⟩ := h
  unfold getConfig
  rw [hy]; dsimp only
  split
  · exact .refl S
  rename_i x hx
  split
  · exact .refl S
  have h1 : Adds (CallIn w intro L) S (emit (.call w m y.i x.d.bind intro) S) :=
    ⟨sta_emit _ S, [_], rfl, by simp only [List.mem_singleton, forall_eq]; exact ⟨rfl, rfl, hi⟩⟩
  have h2 : Le (DirCode m y.i) (emit (.call w m y.i x.d.bind intro) S)
      (withoutCtx (evalDir C m y.i y.d) (emit (.call w m y.i x.d.bind intro) S)).1 :=
    inCtx_le (evalDir_le C m y.i y.d ⟨rfl, rfl⟩)
  have h3 := h1.trans (h2.adds.imp (by rintro e ⟨_, _, _, _, _, rfl⟩; trivial))
  split
  · refine h3.trans ?_
    unfold raise
    split
    · exact ⟨sta_emit _ _, [_], rfl, by simp only [List.mem_singleton, forall_eq]; trivial⟩
    · exact .refl _
  · exact h3.trans (setMgr_le (P := CallIn w intro L) _ _ _).adds

theorem transitionIn_adds (w : Who) {m : Nat} {S : St} (h : MIn S L m) :
    Adds (CallIn w true L) S (transitionIn C w m S).1 := by
  obtain ⟨y, hy, _⟩ := id h
  unfold transitionIn
  rw [hy]; dsimp only
  split
  · exact (abortOpt_le (P := CallIn w true L) _ S).adds
  have l : Le (CallIn w true L) S (if y.d.isOut then S else abortOpt y.inRun S) := by
    split
    · exact le_refl S
    · exact abortOpt_le _ S
  generalize (if y.d.isOut then S else abortOpt y.inRun S) = T at l ⊢
  have k := l.adds.trans (getConfig_adds C w true (h.mono l.sta))
  split
  · exact k
  · exact k.trans (((runTransition_le C _ _ _ _ _ _ _).trans (setMgr_le _ _ _)).adds.imp fun _ => Calm.callIn)

theorem transitionOut_adds (w : Who) (p : Nat) {m : Nat} {S : St} (h : MIn S L m) :
    Adds (CallIn w false L) S (transitionOut C w p m S).1 := by
  obtain ⟨y, hy, _⟩ := id h
  unfold transitionOut
  rw [hy]; dsimp only
  split
  · exact ((decr_le (P := CallIn w false L) p S).trans (setMgr_le _ _ _)).adds
  have k := getConfig_adds C w false h
  split
  · exact k
  · exact k.trans (((runTransition_le C _ _ _ _ _ _ _).trans (setMgr_le _ _ _)).adds.imp fun _ => Calm.callIn)

theorem forMs_adds {P : Ev → Prop} {f : Nat → St → St × Bool} (hs : ∀ m S, Sta S (f m S).1)
    (hf : ∀ m S, MIn S L m → Adds P S (f m S).1) :
    ∀ (ms : List Nat) (S : St), (∀ m ∈ ms, MIn S L m) → Adds P S (forMs f ms S).1
  | [], S, _ => .refl S
  | m :: ms, S, h => by
    have k := hf m S (h m (by simp))
    unfold forMs; dsimp only
    split
    · exact k
    · exact k.trans (forMs_adds hs hf ms _ fun m' hm => (h m' (by simp [hm])).mono (hs m S))

theorem pause_adds (e : Nat) {k : Tree} {S : St} {bs : List (Nat × Bool)} (w : WT S bs k) :
    Adds (CallIn (.block e) false k.els) S (inBlock e (pause C e k) S).1 := by
  refine inCtx_adds ?_
  unfold pause; dsimp only
  apply Same.then
  rotate_left
  · exact forMs_adds (f := transitionOut C (.block e) S.pends.length)
      (fun m S => (transitionOut_le C _ _ m S).sta) (fun _ _ => transitionOut_adds C _ _) _ _
      fun m hm => (tOf_mem _ w hm : MIn S k.els m)
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem resume_adds (e p : Nat) {k : Tree} {S : St} {bs : List (Nat × Bool)} (w : WT S bs k) :
    Adds (CallIn (.block e) true k.els) S (inBlock e (resume C e p k) S).1 := by
  refine inCtx_adds ?_
  unfold resume; dsimp only
  apply Same.then
  rotate_left
  · exact forMs_adds (f := transitionIn C (.block e))
      (fun m S => (transitionIn_le C _ m S).sta) (fun _ _ => transitionIn_adds C _) _ _
      fun m hm => (tOf_mem _ w hm : MIn S k.els m)
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The traversal -/

/-- Among the units of a block that now shows the keys `ks`, one has the element `i`, and the update of
    the block removes it (`intro` false: it was shown, and its key is gone) or shows it again (`intro`
    true: it was being removed, and its key is back). -/
def Changes (ks : List Val) (i : Nat) (intro : Bool) : Tree → Prop
  | .unit key st k r => (i ∈ k.els ∧ ks.contains key = intro ∧ (st = .on ↔ intro = false)) ∨ Changes ks i intro r
  | _ => False

/-- The block `e` of the content removes the content with the element `i` (`intro` false) or shows it
    again (`intro` true), when the state variables have the values `env`. -/
def Requests (env : List (Nat × Val)) (e i : Nat) (intro : Bool) : Tree → Prop
  | .nil => False
  | .el _ _ k r | .unit _ _ k r | .bnd _ _ _ k r | .comp _ k r =>
    Requests env e i intro k ∨ Requests env e i intro r
  | .blk e' kd x _ u r => (e' = e ∧ Changes (kd.keys (envVal env x)) i intro u) ∨
      Requests env e i intro u ∨ Requests env e i intro r
  | .eff _ _ r => Requests env e i intro r

theorem Changes.mem {ks : List Val} {i : Nat} {b : Bool} : ∀ {t : Tree}, Changes ks i b t → i ∈ t.els
  | .unit _ _ _ _, h => List.mem_append.mpr (h.imp (·.1) Changes.mem)

theorem Requests.mem {env : List (Nat × Val)} {e i : Nat} {b : Bool} {t : Tree} (h : Requests env e i b t) :
    i ∈ t.els := by
  induction t with
  | nil => exact h.elim
  | el j ms k r ihk ihr => exact List.mem_cons_of_mem _ (List.mem_append.mpr (h.imp ihk ihr))
  | blk _ _ _ _ u r ihu ihr => exact List.mem_append.mpr (h.elim (fun k => .inl k.2.mem) (·.imp ihu ihr))
  | unit _ _ k r ihk ihr | bnd _ _ _ k r ihk ihr | comp _ k r ihk ihr =>
    exact List.mem_append.mpr (h.imp ihk ihr)
  | eff _ _ r ihr => exact ihr h

theorem Requests.block {S : St} {env : List (Nat × Val)} {e i : Nat} {b : Bool} {t : Tree}
    (h : Requests env e i b t) : ∀ {bs : List (Nat × Bool)}, WT S bs t → ∃ x, S.effs[e]? = some x := by
  induction t with
  | nil => exact h.elim
  | el j ms k r ihk ihr => exact fun w => h.elim (fun h => ihk h w.2.2.1) (fun h => ihr h w.2.2.2)
  | blk _ _ _ _ u r ihu ihr =>
    intro bs w
    rcases h with ⟨rfl, _⟩ | h | h
    · obtain ⟨x, hx, _⟩ := w.1; exact ⟨x, hx⟩
    · exact ihu h w.2.1
    · exact ihr h w.2.2
  | unit _ _ k r ihk ihr | bnd _ _ _ k r ihk ihr | comp _ k r ihk ihr =>
    exact fun w => h.elim (fun h => ihk h w.1) (fun h => ihr h w.2)
  | eff _ _ r ihr => exact fun w => ihr h w

theorem rerun_env (e : Nat) (k : Kind) (x : Nat) (b : Tmpl) (u : Tree) {S : St}
    (h : e ∈ S.dirty ∨ S.effs.length ≤ e) : (rerun C e k x b u S).2.1 = k.keys (envVal S.env x) := by
  show k.keys (envVal (runEff C e [.read (.src x)] S).env x) = _
  rw [(runEff_le C _ h).env]

/-- What the traversal requests, for the units of the block of `sel` or for a block in the content. -/
theorem upd_adds (t : Tree) : ∀ (sel : Option (Nat × List Val × Bool)) (S : St) (bs : List (Nat × Bool)),
    WT S bs t → Adds (By fun e i b => Requests S.env e i b t ∨
      ∃ ks now, sel = some (e, ks, now) ∧ Changes ks i b t) S (upd C sel t S).1 := by
  have calm : ∀ {R : Nat → Nat → Bool → Prop} {S S' : St}, Le Calm S S' → Adds (By R) S S' :=
    fun h => h.adds.imp fun _ => Calm.by
  have des : ∀ {R : Nat → Nat → Bool → Prop} {L : List Nat} {S S' : St}, Le (Des L) S S' → Adds (By R) S S' :=
    fun h => h.adds.imp fun _ => Des.by
  induction t with
  | nil => exact fun _ S _ _ => .refl S
  | el i ms k r ihk ihr =>
    intro sel S bs w
    have l1 := upd_le C k none S
    have h1 := (ihk none S bs w.2.2.1).imp (By.imp (R' := fun e j b => Requests S.env e j b (.el i ms k r) ∨
      ∃ ks now, sel = some (e, ks, now) ∧ Changes ks j b (.el i ms k r)) fun _ _ _ h =>
        .inl (.inl (h.elim id (by simp))))
    unfold upd; dsimp only
    split
    · exact h1
    · have h2 := ihr none (upd C none k S).1 bs (w.2.2.2.mono l1.sta)
      rw [l1.env] at h2
      exact h1.trans (h2.imp (By.imp fun _ _ _ h => .inl (.inr (h.elim id (by simp)))))
  | comp us k r ihk ihr =>
    intro sel S bs w
    have l1 := upd_le C k none S
    have h1 := (ihk none S bs w.1).imp (By.imp (R' := fun e j b => Requests S.env e j b (.comp us k r) ∨
      ∃ ks now, sel = some (e, ks, now) ∧ Changes ks j b (.comp us k r)) fun _ _ _ h =>
        .inl (.inl (h.elim id (by simp))))
    unfold upd; dsimp only
    split
    · exact h1
    · have h2 := ihr none (upd C none k S).1 bs (w.2.mono l1.sta)
      rw [l1.env] at h2
      exact h1.trans (h2.imp (By.imp fun _ _ _ h => .inl (.inr (h.elim id (by simp)))))
  | eff e c r ihr =>
    intro sel S bs w
    unfold upd; dsimp only
    have l1 : Le Calm S (if S.dirty.contains e then runEff C e c S else S) := by
      split
      · rename_i h; exact runEff_le C c (.inl (by simpa using h))
      · exact le_refl S
    generalize (if S.dirty.contains e then runEff C e c S else S) = T at l1
    have h2 := ihr none T bs (WT.mono (t := r) l1.sta w)
    rw [l1.env] at h2
    exact (calm l1).trans (h2.imp (By.imp fun _ _ _ h => .inl (h.elim id (by simp))))
  | bnd b a f k r ihk ihr =>
    intro sel S bs w
    have l1 := upd_le C k none S
    have h1 := (ihk none S _ w.1).imp (By.imp (R' := fun e j c => Requests S.env e j c (.bnd b a f k r) ∨
      ∃ ks now, sel = some (e, ks, now) ∧ Changes ks j c (.bnd b a f k r)) fun _ _ _ h =>
        .inl (.inl (h.elim id (by simp))))
    unfold upd; dsimp only
    generalize upd C none k S = K at l1 h1
    split
    · exact h1
    split
    · have lf := fail_le b K.1
      have ld := destroy_le K.2.1 (emit (.fail b) K.1)
      have l3 := (l1.trans lf.top).trans ld.top
      have h2 := ihr none _ bs (w.2.mono l3.sta)
      rw [l3.env] at h2
      exact ((h1.trans (calm lf)).trans (des ld)).trans
        (h2.imp (By.imp fun _ _ _ h => .inl (.inr (h.elim id (by simp)))))
    · have h2 := ihr none K.1 bs (w.2.mono l1.sta)
      rw [l1.env] at h2
      exact h1.trans (h2.imp (By.imp fun _ _ _ h => .inl (.inr (h.elim id (by simp)))))
  | blk e k x b u r ihu ihr =>
    intro sel S bs w
    unfold upd; dsimp only
    split
    · rename_i h
      have hd : e ∈ S.dirty ∨ S.effs.length ≤ e := .inl (by simpa using h)
      have l1 := rerun_le C k x b u hd
      have hk := rerun_env C e k x b u hd
      generalize rerun C e k x b u S = N at l1 hk
      have h1 := ihu (some (e, N.2.1, k == .dyn && !N.2.1.isEmpty)) N.1 bs (w.2.1.mono l1.sta)
      have l2 := upd_le C u (some (e, N.2.1, k == .dyn && !N.2.1.isEmpty)) N.1
      rw [l1.env, hk] at h1
      rw [hk] at l2 ⊢
      have h1 := (calm l1).trans (h1.imp (By.imp (R' := fun e' j c => Requests S.env e' j c (.blk e k x b u r) ∨
        ∃ ks now, sel = some (e', ks, now) ∧ Changes ks j c (.blk e k x b u r)) fun _ _ _ h =>
          .inl (h.elim (fun h => .inr (.inl h)) fun ⟨_, _, h1, h2⟩ => by cases h1; exact .inl ⟨rfl, h2⟩)))
      split
      · exact h1
      · have l3 := l1.top.trans l2
        have h2 := ihr none _ bs (w.2.2.mono l3.sta)
        rw [l3.env] at h2
        exact h1.trans (h2.imp (By.imp fun _ _ _ h => .inl (.inr (.inr (h.elim id (by simp))))))
    · have l1 := upd_le C u none S
      have h1 := (ihu none S bs w.2.1).imp (By.imp (R' := fun e' j c => Requests S.env e' j c (.blk e k x b u r) ∨
        ∃ ks now, sel = some (e', ks, now) ∧ Changes ks j c (.blk e k x b u r)) fun _ _ _ h =>
          .inl (.inr (.inl (h.elim id (by simp)))))
      split
      · exact h1
      · have h2 := ihr none (upd C none u S).1 bs (w.2.2.mono l1.sta)
        rw [l1.env] at h2
        exact h1.trans (h2.imp (By.imp fun _ _ _ h => .inl (.inr (.inr (h.elim id (by simp))))))
  | unit key st k r ihk ihr =>
    intro sel S bs w
    have hk : ∀ (T : St), Le (fun _ => True) S T → Adds (By fun e j b => Requests S.env e j b (.unit key st k r) ∨
        ∃ ks now, sel = some (e, ks, now) ∧ Changes ks j b (.unit key st k r)) T (upd C none k T).1 := by
      intro T l
      have h := ihk none T bs (w.1.mono l.sta)
      rw [l.env] at h
      exact h.imp (By.imp fun _ _ _ h => .inl (.inl (h.elim id (by simp))))
    have hr : ∀ (T : St), Le (fun _ => True) S T → Adds (By fun e j b => Requests S.env e j b (.unit key st k r) ∨
        ∃ ks now, sel = some (e, ks, now) ∧ Changes ks j b (.unit key st k r)) T (upd C sel r T).1 := by
      intro T l
      have h := ihr sel T bs (w.2.mono l.sta)
      rw [l.env] at h
      exact h.imp (By.imp fun _ _ _ h => h.imp .inr fun ⟨ks, now, h1, h2⟩ => ⟨ks, now, h1, .inr h2⟩)
    have l0 : Le (fun _ => True) S S := le_refl S
    unfold upd
    split
    · rename_i e ks now
      split
      · have l1 := upd_le C k none S
        dsimp only
        split
        · exact hk S l0
        · exact (hk S l0).trans (hr _ l1)
      rename_i nk
      split
      · have l := destroy_le k S
        exact (des l).trans (hr _ l.top)
      · have l1 : Le (fun _ => True) S (inBlock e (pause C e k) S).1 := (inCtx_le (pause_le C e k _)).top
        have h1 := (pause_adds C e w.1).imp (Q := By fun e' j b => Requests S.env e' j b (.unit key .on k r) ∨
          ∃ ks' now', some (e, ks, now) = some (e', ks', now') ∧ Changes ks' j b (.unit key .on k r)) (by
            intro ev h
            cases ev with
            | call w' m i b intro =>
              obtain ⟨rfl, rfl, hi⟩ := h
              exact .inr ⟨ks, now, rfl, .inl ⟨hi, by simpa using nk, by simp⟩⟩
            | _ => trivial)
        dsimp only
        generalize inBlock e (pause C e k) S = K at l1 h1
        split
        · exact h1
        split
        · have l := destroy_le k K.1
          exact (h1.trans (des l)).trans (hr _ (l1.trans l.top))
        · exact h1.trans (hr _ l1)
    · rename_i e ks now p
      split
      · rename_i ck
        have l1 : Le (fun _ => True) S (inBlock e (resume C e p k) S).1 := (inCtx_le (resume_le C e p k _)).top
        have h1 := (resume_adds C e p w.1).imp (Q := By fun e' j b => Requests S.env e' j b (.unit key (.leaving p) k r) ∨
          ∃ ks' now', some (e, ks, now) = some (e', ks', now') ∧ Changes ks' j b (.unit key (.leaving p) k r)) (by
            intro ev h
            cases ev with
            | call w' m i b intro =>
              obtain ⟨rfl, rfl, hi⟩ := h
              exact .inr ⟨ks, now, rfl, .inl ⟨hi, ck, by simp⟩⟩
            | _ => trivial)
        dsimp only
        generalize inBlock e (resume C e p k) S = K at l1 h1
        have l2 := upd_le C k none K.1
        split
        · exact h1
        split
        · exact h1.trans (hk _ l1)
        · exact (h1.trans (hk _ l1)).trans (hr _ (l1.trans l2))
      · exact hr S l0
    · have l1 := upd_le C k none S
      dsimp only
      split
      · exact hk S l0
      · exact (hk S l0).trans (hr _ l1)
    · exact hr S l0

/-! ## The user effects -/

theorem failT_adds {R : Nat → Nat → Bool → Prop} (i : Nat) (t : Tree) : ∀ S : St, Adds (By R) S (failT i t S).1 := by
  induction t with
  | nil => exact .refl
  | el j ms k r ihk ihr =>
    intro S; have h := ihk S
    unfold failT
    split
    · exact .refl S
    split
    · rename_i e; rw [e] at h; exact h.trans (ihr _)
    · rename_i e; rw [e] at h; exact h
  | blk _ _ _ _ k r ihk ihr | unit _ _ k r ihk ihr | comp _ k r ihk ihr =>
    intro S; have h := ihk S
    unfold failT
    split
    · rename_i e; rw [e] at h; exact h.trans (ihr _)
    · rename_i e; rw [e] at h; exact h
  | eff e c r ihr => exact ihr
  | bnd b able f k r ihk ihr =>
    intro S; have h := ihk S
    unfold failT
    split
    · rename_i e; rw [e] at h; exact h.trans (ihr _)
    · rename_i e; rw [e] at h
      split
      · exact (h.trans ((fail_le b _).adds.imp fun _ => Calm.by)).trans ((destroy_le _ _).adds.imp fun _ => Des.by)
      · exact h
    · rename_i e; rw [e] at h; exact h

theorem halt_adds {R : Nat → Nat → Bool → Prop} (S : St) : Adds (By R) S (halt S) :=
  ⟨.same rfl rfl rfl, [.uncaught], rfl, by simp only [List.mem_singleton, forall_eq]; trivial⟩

/-- A user effect requests only intros, for their targets. -/
theorem runQ1_adds {R : Nat → Nat → Bool → Prop} (S : St) (x : Q) : Adds (By R) S (runQ1 C S x) := by
  have calm : ∀ {S S' : St}, Le Calm S S' → Adds (By R) S S' := fun h => h.adds.imp fun _ => Calm.by
  cases x with
  | bind b i =>
    unfold runQ1; dsimp only
    split
    · exact calm (le_emit trivial trivial (fun _ => trivial) (by simp))
    · exact .refl S
  | attach i =>
    unfold runQ1; dsimp only
    split
    · split
      · exact calm (le_foldl (f := fun S (n : String × Bool × HD) =>
          emit (.added (nodeOf i) (.native n.1 n.2.1 n.2.2)) S)
          (fun S n => le_emit trivial trivial (fun _ => trivial) (by simp)) _ S)
      · exact .refl S
    · exact .refl S
  | user e c =>
    unfold runQ1; dsimp only
    split
    · rename_i d
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at d
      exact calm (runEff_le C c (.inl d.2))
    · exact .refl S
  | intro m i =>
    unfold runQ1; dsimp only
    split
    rotate_left
    · exact .refl S
    have l : Adds (By R) S (inCtx (some (.intro m)) (some (.intro m)) true (transitionIn C (.target i) m) S).1 := by
      refine inCtx_adds ?_
      cases hy : S.mgrs[m]? with
      | none =>
        unfold transitionIn; dsimp only; rw [hy]
        exact .refl _
      | some y =>
        have h := transitionIn_adds C (L := [y.i]) (.target i)
          (S := { S with rx := some (.intro m), ax := some (.intro m), unt := true }) (m := m)
          ⟨y, hy, List.mem_singleton.mpr rfl⟩
        refine Adds.imp (P := CallIn (.target i) true [y.i]) ?_ h
        intro ev k
        cases ev with
        | call w' _ _ _ b => obtain ⟨rfl, rfl, _⟩ := k; exact rfl
        | _ => trivial
    generalize inCtx (some (.intro m)) (some (.intro m)) true (transitionIn C (.target i) m) S = K at l
    split
    rotate_left
    · exact l
    have f := failT_adds (R := R) i K.1.tree K.1
    split
    · rename_i e; rw [e] at f; refine (l.trans f).trans ?_; exact Same.adds ⟨rfl, rfl, rfl, rfl⟩
    · rename_i e; rw [e] at f; exact (l.trans f).trans (halt_adds _)

theorem runQ_adds {R : Nat → Nat → Bool → Prop} : ∀ (q : List Q) (S : St), Adds (By R) S (runQ C q S)
  | [], S => .refl S
  | x :: q, S => by
    unfold runQ
    split
    · exact .refl S
    · exact (runQ1_adds C S x).trans (runQ_adds q _)

/-! ## Operations -/

variable {C} {S : St}

/-- **Who requests a transition in a flush** (transition.fn.error): GetTransitionConfiguration runs for the
    target, in an intro, or for a block of the content, and then the update of that block, with the values that
    the writes `ws` give, removes the content with the element (an outro) or shows it again (an intro). -/
theorem flush_requests (h : Reach C S) (ws : List (Nat × Val)) :
    Sta S (step C S (.flush ws)) ∧
    ∃ t, (step C S (.flush ws)).hist = S.hist ++ t ∧ ∀ w m i b intro, .call w m i b intro ∈ t →
      (∃ j, w = .target j ∧ intro = true) ∨
      ∃ e, w = .block e ∧ S.halted = false ∧ Requests (ws.reverse ++ S.env) e i intro S.tree := by
  by_cases hh : S.halted = true
  · rw [show step C S (.flush ws) = S by simp [step, hh]]
    exact ⟨.refl S, [], by simp, by simp⟩
  replace hh : S.halted = false := by simpa using hh
  have key : Adds (By fun e i b => Requests (ws.reverse ++ S.env) e i b S.tree) S (step C S (.flush ws)) := by
    obtain ⟨w, _⟩ := h.inv.2.content hh
    have a : Same S (write C ws S) := ⟨rfl, rfl, rfl, rfl⟩
    have h1 := (upd_adds C S.tree none (write C ws S) [] (w.mono (Same.adds (P := Calm) a).1)).imp
      (By.imp (R' := fun e i b => Requests (ws.reverse ++ S.env) e i b S.tree) fun _ _ _ h => h.elim id (by simp))
    unfold step
    simp only [hh, Bool.false_eq_true, ite_false]
    generalize upd C none S.tree (write C ws S) = K at h1
    have h2 : Adds (By fun e i b => Requests (ws.reverse ++ S.env) e i b S.tree) S { K.1 with tree := K.2.1 } :=
      (a.then h1).trans (Same.adds (S' := { K.1 with tree := K.2.1 }) ⟨rfl, rfl, rfl, rfl⟩)
    split
    · exact h2.trans (halt_adds _)
    · exact h2.trans (runQ_adds C _ _)
  obtain ⟨h0, t, h1, h2⟩ := key
  refine ⟨h0, t, h1, fun w m i b intro hc => ?_⟩
  have := h2 _ hc
  cases w with
  | target j => exact .inl ⟨j, rfl, this⟩
  | block e => exact .inr ⟨e, rfl, hh, this⟩

/-- The two events of `error_boundary` belong together: what is raised after the code of a directive is
    raised for `w'`, who requested the evaluation. -/
theorem raised_for (h : Reach C S) {h0 h2 h3 : List Ev} {w w' : Who} {bs : List (Nat × Bool)} {m i : Nat}
    {b : Option Nat} {intro : Bool} (hc : ∀ a ∈ h3, DirCode m i a)
    (e : S.hist = h0 ++ .call w' m i b intro :: h3 ++ .raise w bs :: h2) :
    w = w' ∧ ∀ j, w = .target j → j = i ∧ intro = true := by
  obtain ⟨_, _, h0', m', i', b', intro', h3', e1, c', cs⟩ := error_boundary h e
  have last : ∀ (h3 h3' h0 h0' : List Ev) (x y : Ev), (∀ a ∈ h3, DirCode m i a) → (∀ a ∈ h3', DirCode m' i' a) →
      (∀ m i, ¬ DirCode m i x) → (∀ m i, ¬ DirCode m i y) →
      h3 ++ x :: h0 = h3' ++ y :: h0' → x = y := by
    intro h3
    induction h3 with
    | nil =>
      intro h3' h0 h0' x y _ b c _ e
      cases h3' with
      | nil => simpa using (List.cons.inj e).1
      | cons z h3' => exact absurd ((List.cons.inj e).1 ▸ b z (by simp)) (c _ _)
    | cons z h3 ih =>
      intro h3' h0 h0' x y a b c d e
      cases h3' with
      | nil => exact absurd ((List.cons.inj e).1 ▸ a z (by simp)) (d _ _)
      | cons z' h3' =>
        exact ih h3' h0 h0' x y (fun a' h => a a' (by simp [h])) (fun a' h => b a' (by simp [h])) c d
          (List.cons.inj e).2
  have e2 := congrArg List.reverse e1
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at e2
  have := last _ _ _ _ _ _ (by simpa using hc) (by simpa using c') (by rintro _ _ ⟨_, _, _, _, _, k⟩; cases k)
    (by rintro _ _ ⟨_, _, _, _, _, k⟩; cases k) e2
  cases this
  exact ⟨rfl, by rintro j rfl; exact cs⟩

/-- An outro throws in the update of a block. -/
theorem error_outro (h : Reach C S) {h0 h2 h3 : List Ev} {w w' : Who} {bs : List (Nat × Bool)} {m i : Nat}
    {b : Option Nat} (hc : ∀ a ∈ h3, DirCode m i a)
    (e : S.hist = h0 ++ .call w' m i b false :: h3 ++ .raise w bs :: h2) : ∃ k, w = .block k := by
  obtain ⟨_, k⟩ := raised_for h hc e
  cases w with
  | target j => exact absurd (k j rfl).2 (by simp)
  | block n => exact ⟨n, rfl⟩

/-- **The exception of an outro is thrown by the construct that removes the content**
    (transition.fn.error): when the evaluation for an outro of the element `i` throws in a flush, the
    exception is raised for a block `k` of the content whose update removes the content with `i`, `bs`
    are the boundaries around that block (`content_boundaries`), and the nearest of them that can handle
    errors handles it, or it leaves the flush. -/
theorem error_outro_construct (h : Reach C S) {ws : List (Nat × Val)} {h0 h2 h3 : List Ev} {w w' : Who}
    {bs : List (Nat × Bool)} {m i : Nat} {b : Option Nat} (hc : ∀ a ∈ h3, DirCode m i a)
    (e : (step C S (.flush ws)).hist = S.hist ++ (h0 ++ .call w' m i b false :: h3 ++ .raise w bs :: h2)) :
    ∃ k, w = .block k ∧ Requests (ws.reverse ++ S.env) k i false S.tree ∧
      S.effs[k]?.map (·.bs) = some bs ∧ ∃ h4, h2 = handledBy (firstAble bs) :: h4 := by
  have h' := h.step (.flush ws)
  have e' : (step C S (.flush ws)).hist = (S.hist ++ h0) ++ .call w' m i b false :: h3 ++ .raise w bs :: h2 := by
    rw [e]; simp
  obtain ⟨rfl, _⟩ := raised_for h' hc e'
  obtain ⟨st, t, h1, h4⟩ := flush_requests h ws
  have ht := List.append_cancel_left (h1.symm.trans e)
  obtain ⟨hb, hf, _⟩ := error_boundary h' e'
  rcases h4 w m i b false (by rw [ht]; simp) with ⟨_, _, k⟩ | ⟨k, rfl, hh, hr⟩
  · cases k
  refine ⟨k, rfl, hr, ?_, hf⟩
  obtain ⟨x, hx⟩ := hr.block (h.inv.2.content hh).1
  have hb : (step C S (.flush ws)).effs[k]?.map (·.bs) = some bs := hb
  rw [st.effs _ _ hx] at hb
  rw [hx]; exact hb

/-- **The exception of an intro of new content is one of its target** (transition.fn.error): when the
    evaluation for an element that the flush creates throws, it is an intro and the exception is raised
    for the element: the nearest boundary around it that can handle errors handles it. -/
theorem error_new_content (h : Reach C S) {ws : List (Nat × Val)} {h0 h2 h3 : List Ev} {w w' : Who}
    {bs : List (Nat × Bool)} {m i : Nat} {b : Option Nat} {intro : Bool} (hc : ∀ a ∈ h3, DirCode m i a)
    (new : S.els.length ≤ i)
    (e : (step C S (.flush ws)).hist = S.hist ++ (h0 ++ .call w' m i b intro :: h3 ++ .raise w bs :: h2)) :
    w = .target i ∧ intro = true ∧ (step C S (.flush ws)).els[i]?.map (·.bs) = some bs ∧
      ∃ h4, h2 = handledBy (firstAble bs) :: h4 := by
  have h' := h.step (.flush ws)
  have e' : (step C S (.flush ws)).hist = (S.hist ++ h0) ++ .call w' m i b intro :: h3 ++ .raise w bs :: h2 := by
    rw [e]; simp
  obtain ⟨rfl, tg⟩ := raised_for h' hc e'
  obtain ⟨st, t, h1, h4⟩ := flush_requests h ws
  have ht := List.append_cancel_left (h1.symm.trans e)
  obtain ⟨hb, hf, _⟩ := error_boundary h' e'
  rcases h4 w m i b intro (by rw [ht]; simp) with ⟨j, rfl, k⟩ | ⟨k, rfl, hh, hr⟩
  · obtain ⟨rfl, _⟩ := tg j rfl
    exact ⟨rfl, k, hb, hf⟩
  · have := (h.inv.2.content hh).2.1.lt i hr.mem
    omega

end SvelteRender.Pkg13Transitions04
