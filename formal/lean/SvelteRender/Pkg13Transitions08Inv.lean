/-
  Annex D.6 (SvelteRender), package 13-transitions-08: the invariant of the machine of
  `Pkg13Transitions08.lean`. For every element of the content, the history says when it was created
  (sec-maybescheduleintro) and, once it is in the document, which intros started then (`Shn`); before
  that, the content has the intros that are scheduled (`Hid`).
-/
import SvelteRender.Pkg13Transitions08

namespace SvelteRender.Pkg13Transitions08

open MotionU (Val UDir truthy schedulesIntro)

/-! ## Events and elements -/

/-- The event puts the element into the document or starts one of its intros. -/
def ment : Ev → Nat → Prop
  | .show e, x => e = x
  | .intro e _, x => e = x
  | _, _ => False

/-- The event is about the element. -/
def about : Ev → Nat → Prop
  | .create e _, x => e = x
  | .show e, x => e = x
  | .intro e _, x => e = x
  | .outro e _, x => e = x
  | .gone e, x => e = x
  | _, _ => False

theorem ment.about {ev : Ev} {e : Nat} (h : ment ev e) : about ev e := by
  cases ev <;> simp_all [ment, Pkg13Transitions08.about]

/-- The events of a step on content with the elements `A`, while the numbers from `lo` to `hi` are given to
    new elements: they are about these elements only, and only new elements are created. -/
def Loc (A : List Nat) (lo hi : Nat) (ev : Ev) : Prop :=
  ev ≠ .op ∧ (∀ e, about ev e → e ∈ A ∨ (lo ≤ e ∧ e < hi)) ∧ ∀ e ie, ev = .create e ie → lo ≤ e

theorem Loc.mono {A B : List Nat} {lo hi lo' hi' : Nat} {ev : Ev} (h : Loc A lo hi ev)
    (hA : ∀ e ∈ A, e ∈ B ∨ (lo' ≤ e ∧ e < hi')) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : Loc B lo' hi' ev := by
  refine ⟨h.1, fun e he => ?_, fun e ie hc => Nat.le_trans h1 (h.2.2 e ie hc)⟩
  rcases h.2.1 e he with h | h
  · exact hA e h
  · exact .inr ⟨by omega, by omega⟩

/-- What a step on content with the elements `A` keeps. -/
structure Ext (A : List Nat) (S S' : St) : Prop where
  env : S'.env = S.env
  ie : S'.ie = S.ie
  nE : S.nE ≤ S'.nE
  nB : S.nB ≤ S'.nB
  ran : ∀ b ∈ S.ran, b ∈ S'.ran
  new : ∀ b ∈ S'.ran, b ∈ S.ran ∨ S.nB ≤ b
  evs : ∃ evs, S'.hist = S.hist ++ evs ∧ ∀ ev ∈ evs, Loc A S.nE S'.nE ev

theorem Ext.refl (A : List Nat) (S : St) : Ext A S S :=
  ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun _ h => .inl h, [], by simp, by simp⟩

theorem Ext.trans {A B C : List Nat} {S S' S'' : St} (h : Ext A S S') (h' : Ext B S' S'')
    (hA : ∀ e ∈ A, e ∈ C ∨ (S.nE ≤ e ∧ e < S''.nE)) (hB : ∀ e ∈ B, e ∈ C ∨ (S.nE ≤ e ∧ e < S''.nE)) :
    Ext C S S'' := by
  obtain ⟨l, hl, hl'⟩ := h.evs
  obtain ⟨m, hm, hm'⟩ := h'.evs
  refine ⟨h'.env.trans h.env, h'.ie.trans h.ie, Nat.le_trans h.nE h'.nE, Nat.le_trans h.nB h'.nB,
    fun b hb => h'.ran b (h.ran b hb), fun b hb => ?_, l ++ m, by rw [hm, hl, List.append_assoc], ?_⟩
  · rcases h'.new b hb with hb | hb
    · exact h.new b hb
    · exact .inr (Nat.le_trans h.nB hb)
  · intro ev hev
    rcases List.mem_append.1 hev with hev | hev
    · exact (hl' ev hev).mono hA (Nat.le_refl _) h'.nE
    · exact (hm' ev hev).mono hB h.nE (Nat.le_refl _)

theorem Ext.weaken {A C : List Nat} {S S' : St} (h : Ext A S S')
    (hA : ∀ e ∈ A, e ∈ C ∨ (S.nE ≤ e ∧ e < S'.nE)) : Ext C S S' :=
  h.trans (Ext.refl C S') hA (fun _ h => .inl h)

/-- A step that only records events about elements of `A`. -/
theorem Ext.emit {A : List Nat} {S : St} {l : List Ev}
    (h : ∀ ev ∈ l, ev ≠ .op ∧ (∀ e ie, ev ≠ .create e ie) ∧ ∀ e, about ev e → e ∈ A) :
    Ext A S (S.emit l) :=
  ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun _ h => .inl h, l, rfl,
    fun ev hev => ⟨(h ev hev).1, fun e he => .inl ((h ev hev).2.2 e he),
      fun e ie hc => absurd hc ((h ev hev).2.1 e ie)⟩⟩

/-- The value of IntrosEnabled during the step does not matter for what it keeps. -/
theorem Ext.withIe {A : List Nat} {S S' : St} {ie : Bool} (h : Ext A { S with ie := ie } S') :
    Ext A S { S' with ie := S.ie } :=
  ⟨h.env, rfl, h.nE, h.nB, h.ran, h.new, h.evs⟩

/-- The element that an event creates. -/
def crOf : Ev → Option Nat
  | .create e _ => some e
  | _ => none

theorem crOf_eq {ev : Ev} {e : Nat} : crOf ev = some e ↔ ∃ ie, ev = .create e ie := by
  cases ev <;> simp [crOf]

/-- The invariant of the state: the blocks that have completed their first run are those of the history,
    the numbers of elements and blocks are below the next ones, and each element is created once. -/
structure SInv (S : St) : Prop where
  ran : ∀ b, b ∈ S.ran ↔ .ran b ∈ S.hist
  ranB : ∀ b ∈ S.ran, b < S.nB
  bd : ∀ ev ∈ S.hist, ∀ e, about ev e → e < S.nE
  once : (S.hist.filterMap crOf).Nodup

theorem SInv.emit {S : St} {l : List Ev} (h : SInv S)
    (hl : ∀ ev ∈ l, (∀ b, ev ≠ .ran b) ∧ (∀ e ie, ev ≠ .create e ie) ∧ ∀ e, about ev e → e < S.nE) :
    SInv (S.emit l) := by
  refine ⟨fun b => ?_, h.ranB, fun ev hev => ?_, ?_⟩
  · show b ∈ S.ran ↔ _
    rw [h.ran b]
    simp only [St.emit, List.mem_append]
    exact ⟨.inl, fun h => h.elim id (fun h => absurd rfl ((hl _ h).1 b))⟩
  · rcases List.mem_append.1 hev with hev | hev
    · exact h.bd ev hev
    · exact (hl ev hev).2.2
  · have : l.filterMap crOf = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ev hev
      cases hc : crOf ev with
      | none => rfl
      | some e =>
        obtain ⟨ie, hie⟩ := crOf_eq.1 hc
        exact absurd hie ((hl ev hev).2.1 e ie)
    simp only [St.emit, List.filterMap_append, this, List.append_nil]
    exact h.once

theorem SInv.withIe {S : St} (h : SInv S) (ie : Bool) : SInv { S with ie := ie } := ⟨h.1, h.2, h.3, h.4⟩

/-- An element is created by one event. -/
theorem SInv.unique {S : St} (h : SInv S) {h1 h2 h1' h2' : List Ev} {e : Nat} {ie ie' : Bool}
    (h' : S.hist = h1 ++ .create e ie :: h2) (h'' : S.hist = h1' ++ .create e ie' :: h2') :
    h1 = h1' ∧ ie = ie' ∧ h2 = h2' := by
  have ho := h.once
  rw [h'] at h''
  rw [h'] at ho
  have key : ∀ (h1 h1' : List Ev), h1 ++ .create e ie :: h2 = h1' ++ .create e ie' :: h2' →
      ((h1 ++ .create e ie :: h2).filterMap crOf).Nodup → h1 = h1' ∧ ie = ie' ∧ h2 = h2' := by
    intro l
    induction l with
    | nil =>
      intro l' heq hn
      cases l' with
      | nil => simp at heq; exact ⟨rfl, heq.1, heq.2⟩
      | cons x l' =>
        simp at heq
        obtain ⟨rfl, rfl⟩ := heq
        simp [crOf] at hn
    | cons x l ih =>
      intro l' heq hn
      cases l' with
      | nil =>
        simp at heq
        obtain ⟨rfl, rfl⟩ := heq
        simp [crOf] at hn
      | cons y l' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, heq⟩ := heq
        have hn' : ((l ++ .create e ie :: h2).filterMap crOf).Nodup := by
          simp only [List.cons_append, List.filterMap_cons] at hn
          split at hn
          · exact hn
          · exact (List.nodup_cons.1 hn).2
        obtain ⟨rfl, h2, h3⟩ := ih l' heq hn'
        exact ⟨rfl, h2, h3⟩
  exact key h1 h1' h'' ho

/-! ## The elements of content -/

/-- An element of content: its number, its record, its scheduled intros, its innermost scoping block and
    whether it is in the document. -/
structure Item where
  e : Nat
  r : Rec
  w : List Nat
  o : Option Nat
  vis : Bool

/-- The elements of content whose innermost scoping block is `o`, which is in the document if `vis`. -/
def items (o : Option Nat) (vis : Bool) : N → List Item
  | .nil => []
  | .el e r w a b => ⟨e, r, w, o, vis⟩ :: (items o vis a ++ items o vis b)
  | .slot k b us n => items (inner k b o) vis us ++ items o vis n
  | .unit _ st a n => items o (vis && st != .held) a ++ items o vis n

theorem items_els (n : N) : ∀ (o : Option Nat) (vis : Bool), (items o vis n).map (·.e) = els n := by
  induction n with
  | nil => intros; rfl
  | el e r w a b iha ihb => intros; simp [items, els, iha, ihb]
  | slot k b us n iha ihb => intros; simp [items, els, iha, ihb]
  | unit key st a n iha ihb => intros; simp [items, els, iha, ihb]

theorem mem_els_of_item {n : N} {o : Option Nat} {vis : Bool} {x : Item} (h : x ∈ items o vis n) :
    x.e ∈ els n := by
  rw [← items_els n o vis]; exact List.mem_map_of_mem h

theorem item_of_mem_els {n : N} {e : Nat} (h : e ∈ els n) (o : Option Nat) (vis : Bool) :
    ∃ x ∈ items o vis n, x.e = e := by
  rw [← items_els n o vis] at h; simpa using h

/-- An element occurs once. -/
theorem item_unique {n : N} {o : Option Nat} {vis : Bool} (hn : (els n).Nodup) {x y : Item}
    (hx : x ∈ items o vis n) (hy : y ∈ items o vis n) (h : x.e = y.e) : x = y := by
  rw [← items_els n o vis] at hn
  revert hx hy hn
  induction items o vis n with
  | nil => simp
  | cons z l ih =>
    intro hn hx hy
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hx with hx' | hx' <;> rcases List.mem_cons.1 hy with hy' | hy'
    · rw [hx', hy']
    · exact absurd (List.mem_map.2 ⟨y, hy', by rw [← h, hx']⟩) hn.1
    · exact absurd (List.mem_map.2 ⟨x, hx', by rw [h, hy']⟩) hn.1
    · exact ih hn.2 hx' hy'

theorem items_false (n : N) : ∀ o, ∀ x ∈ items o false n, x.vis = false := by
  induction n with
  | nil => intro o x hx; simp [items] at hx
  | el e r w a b iha ihb =>
    intro o x hx
    simp only [items, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · rfl
    · exact iha _ x hx
    · exact ihb _ x hx
  | slot k b us n iha ihb =>
    intro o x hx
    simp only [items, List.mem_append] at hx
    exact hx.elim (iha _ x) (ihb _ x)
  | unit key st a n iha ihb =>
    intro o x hx
    simp only [items, List.mem_append, Bool.false_and] at hx
    exact hx.elim (iha _ x) (ihb _ x)

/-- `doc` lists the elements that are in the document. -/
theorem mem_doc (n : N) : ∀ (o : Option Nat) (e : Nat) (r : Rec) (b : Option Nat),
    (e, r, b) ∈ doc o n ↔ ∃ w, (⟨e, r, w, b, true⟩ : Item) ∈ items o true n := by
  induction n with
  | nil => intros; simp [doc, items]
  | el e' r' w' a b iha ihb =>
    intro o e r b
    simp only [doc, items, List.mem_cons, List.mem_append, iha, ihb, Prod.mk.injEq, Item.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨w, h⟩ | ⟨w, h⟩)
      · exact ⟨w', .inl (by simp)⟩
      · exact ⟨w, .inr (.inl h)⟩
      · exact ⟨w, .inr (.inr h)⟩
    · rintro ⟨w, h | h | h⟩
      · obtain ⟨rfl, rfl, _, rfl⟩ : e = e' ∧ r = r' ∧ w = w' ∧ b = o := by simpa using h
        exact .inl ⟨rfl, rfl, rfl⟩
      · exact .inr (.inl ⟨w, h⟩)
      · exact .inr (.inr ⟨w, h⟩)
  | slot k b' us n iha ihb =>
    intro o e r b
    simp only [doc, items, List.mem_append, iha, ihb]
    exact ⟨fun h => h.elim (fun ⟨w, h⟩ => ⟨w, .inl h⟩) (fun ⟨w, h⟩ => ⟨w, .inr h⟩),
      fun ⟨w, h⟩ => h.elim (fun h => .inl ⟨w, h⟩) (fun h => .inr ⟨w, h⟩)⟩
  | unit key st a n iha ihb =>
    intro o e r b
    by_cases hst : st = .held
    · subst hst
      simp only [doc, items, List.mem_append, ihb, ite_true, List.not_mem_nil, false_or]
      constructor
      · rintro ⟨w, h⟩; exact ⟨w, .inr h⟩
      · rintro ⟨w, h | h⟩
        · have := items_false a o _ (by simpa using h)
          simp at this
        · exact ⟨w, h⟩
    · have hb : (true && st != .held) = true := by simpa using hst
      simp only [doc, items, List.mem_append, iha, ihb, ite_eq_right hst, hb]
      exact ⟨fun h => h.elim (fun ⟨w, h⟩ => ⟨w, .inl h⟩) (fun ⟨w, h⟩ => ⟨w, .inr h⟩),
        fun ⟨w, h⟩ => h.elim (fun h => .inl ⟨w, h⟩) (fun h => .inr ⟨w, h⟩)⟩

theorem els_append (a m : N) : els (append a m) = els a ++ els m := by
  induction a <;> simp_all [append, els]

theorem items_append (a m : N) (o : Option Nat) (vis : Bool) :
    items o vis (append a m) = items o vis a ++ items o vis m := by
  induction a <;> simp_all [append, items]

theorem els_shown (n : N) : els (shown n) = els n := by
  induction n with
  | nil => rfl
  | el e r w a b iha ihb => simp [shown, els, iha, ihb]
  | slot k b us n iha ihb => simp [shown, els, iha, ihb]
  | unit key st a n iha ihb => by_cases h : st = .held <;> simp [shown, els, iha, ihb, h]

/-! ## The intros of an element -/

/-- The decision of MaybeScheduleIntro (sec-maybescheduleintro) for the directive `i` of an element whose
    innermost scoping block is `o` and that was created after the history `h` while IntrosEnabled was
    `ie`: it has an intro, IntrosEnabled was true, and it is global, or there is no scoping block, or
    that block had completed its first run. -/
def Dec (h : List Ev) (ie : Bool) (dirs : List UDir) (o : Option Nat) (i : Nat) : Prop :=
  ∃ d, dirs[i]? = some d ∧ ie = true ∧ d.isIn = true ∧ (d.global = true ∨ ∀ b, o = some b → .ran b ∈ h)

/-- The element `x` is not in the document yet: its scheduled intros are those of the decision at its
    creation, and it has never been in the document. -/
def Hid (h : List Ev) (x : Item) : Prop :=
  ∃ h1 ie h2, h = h1 ++ .create x.e ie :: h2 ∧ x.w.Nodup ∧ (∀ i, i ∈ x.w ↔ Dec h1 ie x.r.dirs x.o i) ∧
    ∀ ev ∈ h, ¬ ment ev x.e

/-- The element `x` is in the document: when it got there, the intros of the decision at its creation
    started, and no other intro of it started before the next operation. With `cl` that operation has
    started. -/
def Shn (h : List Ev) (cl : Bool) (x : Item) : Prop :=
  x.w = [] ∧ ∃ (h1 : List Ev) (ie : Bool) (h2 : List Ev) (w : List Nat) (h3 tl : List Ev),
    h = h1 ++ .create x.e ie :: (h2 ++ .show x.e :: (w.map (.intro x.e) ++ (h3 ++ tl))) ∧
    w.Nodup ∧ (∀ i, i ∈ w ↔ Dec h1 ie x.r.dirs x.o i) ∧ (∀ ev ∈ h1 ++ h2, ¬ ment ev x.e) ∧
    (∀ ev ∈ h3, ¬ ment ev x.e ∧ ev ≠ .op) ∧ ((cl = false ∧ tl = []) ∨ ∃ h4, tl = .op :: h4)

/-- What the history says about an element of content. -/
def OK (h : List Ev) (cl : Bool) (x : Item) : Prop := if x.vis then Shn h cl x else Hid h x

theorem Hid.ext {h l : List Ev} {x : Item} (hx : Hid h x) (hl : ∀ ev ∈ l, ¬ ment ev x.e) :
    Hid (h ++ l) x := by
  obtain ⟨h1, ie, h2, rfl, hw, hd, hm⟩ := hx
  exact ⟨h1, ie, h2 ++ l, by simp, hw, hd, fun ev hev => (List.mem_append.1 hev).elim (hm ev) (hl ev)⟩

theorem Shn.ext {h l : List Ev} {cl : Bool} {x : Item} (hx : Shn h cl x)
    (hl : ∀ ev ∈ l, ev ≠ .op ∧ (cl = false → ¬ ment ev x.e)) : Shn (h ++ l) cl x := by
  obtain ⟨hw, h1, ie, h2, w, h3, tl, rfl, hn, hd, hm, hm3, ht⟩ := hx
  refine ⟨hw, h1, ie, h2, w, ?_⟩
  rcases ht with ⟨hc, rfl⟩ | ⟨h4, rfl⟩
  · refine ⟨h3 ++ l, [], by simp, hn, hd, hm, fun ev hev => ?_, .inl ⟨hc, rfl⟩⟩
    rcases List.mem_append.1 hev with hev | hev
    · exact hm3 ev hev
    · exact ⟨(hl ev hev).2 hc, (hl ev hev).1⟩
  · exact ⟨h3, .op :: (h4 ++ l), by simp, hn, hd, hm, hm3, .inr ⟨_, rfl⟩⟩

theorem Shn.close {h l : List Ev} {cl : Bool} {x : Item} (hx : Shn h cl x) :
    Shn (h ++ .op :: l) true x := by
  obtain ⟨hw, h1, ie, h2, w, h3, tl, rfl, hn, hd, hm, hm3, ht⟩ := hx
  refine ⟨hw, h1, ie, h2, w, h3, tl ++ .op :: l, by simp, hn, hd, hm, hm3, .inr ?_⟩
  rcases ht with ⟨_, rfl⟩ | ⟨h4, rfl⟩
  · exact ⟨l, rfl⟩
  · exact ⟨h4 ++ .op :: l, rfl⟩

theorem Shn.open {h : List Ev} {cl : Bool} {x : Item} (hx : Shn h cl x) : Shn h false x := by
  obtain ⟨hw, h1, ie, h2, w, h3, tl, rfl, hn, hd, hm, hm3, ht⟩ := hx
  exact ⟨hw, h1, ie, h2, w, h3, tl, rfl, hn, hd, hm, hm3, ht.imp (fun h => ⟨rfl, h.2⟩) id⟩

theorem OK.of_vis {h : List Ev} {cl : Bool} {x : Item} (hv : x.vis = true) : OK h cl x ↔ Shn h cl x := by
  simp [OK, hv]

theorem OK.of_hid {h : List Ev} {cl : Bool} {x : Item} (hv : x.vis = false) : OK h cl x ↔ Hid h x := by
  simp [OK, hv]

theorem OK.open {h : List Ev} {cl : Bool} {x : Item} (hx : OK h cl x) : OK h false x := by
  cases hv : x.vis with
  | true => exact (OK.of_vis hv).2 ((OK.of_vis hv).1 hx).open
  | false => exact (OK.of_hid hv).2 ((OK.of_hid hv).1 hx)

theorem OK.close {h : List Ev} {cl : Bool} {x : Item} (hx : OK h cl x) : OK (h ++ [.op]) true x := by
  cases hv : x.vis with
  | true => exact (OK.of_vis hv).2 ((OK.of_vis hv).1 hx).close
  | false => exact (OK.of_hid hv).2 (((OK.of_hid hv).1 hx).ext (by simp [ment]))

theorem OK.ext {h l : List Ev} {cl : Bool} {x : Item} (hx : OK h cl x)
    (hl : ∀ ev ∈ l, ev ≠ .op ∧ ((cl = false ∨ x.vis = false) → ¬ ment ev x.e)) : OK (h ++ l) cl x := by
  cases hv : x.vis with
  | true => exact (OK.of_vis hv).2 (((OK.of_vis hv).1 hx).ext (fun ev hev => ⟨(hl ev hev).1, fun hc => (hl ev hev).2 (.inl hc)⟩))
  | false => exact (OK.of_hid hv).2 (((OK.of_hid hv).1 hx).ext (fun ev hev => (hl ev hev).2 (.inr hv)))

/-- The scheduled intros start when the element gets into the document. -/
theorem Hid.play {h p q : List Ev} {e : Nat} {r : Rec} {w : List Nat} {o : Option Nat}
    (hx : Hid h ⟨e, r, w, o, false⟩) (hp : ∀ ev ∈ p, ¬ ment ev e)
    (hq : ∀ ev ∈ q, ¬ ment ev e ∧ ev ≠ .op) :
    Shn (h ++ (p ++ .show e :: (w.map (.intro e) ++ q))) false ⟨e, r, [], o, true⟩ := by
  obtain ⟨h1, ie, h2, rfl, hw, hd, hm⟩ := hx
  refine ⟨rfl, h1, ie, h2 ++ p, w, q, [], by simp, hw, hd, fun ev hev => ?_, hq, .inl ⟨rfl, rfl⟩⟩
  simp only [List.mem_append] at hev
  rcases hev with hev | hev | hev
  · exact hm ev (by simp [hev])
  · exact hm ev (by simp [hev])
  · exact hp ev hev

/-- MaybeScheduleIntro takes the decision `Dec`. -/
theorem mem_waits {S : St} (hS : SInv S) (o : Option Nat) (dirs : List UDir) (i : Nat) :
    i ∈ waits S o dirs ↔ Dec S.hist S.ie dirs o i := by
  unfold waits Dec
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hi, hd⟩
    rw [List.getElem?_eq_getElem hi] at hd ⊢
    simp only [schedulesIntro, Bool.and_eq_true, Bool.or_eq_true] at hd
    refine ⟨_, rfl, hd.1.1, hd.1.2, hd.2.imp id (fun h b hb => ?_)⟩
    subst hb
    simpa [hS.ran b] using h
  · rintro ⟨d, hd, hie, hin, hg⟩
    refine ⟨(List.getElem?_eq_some_iff.1 hd).1, ?_⟩
    rw [hd]
    simp only [schedulesIntro, hie, hin, Bool.and_self, Bool.true_and, Bool.or_eq_true]
    refine hg.imp id (fun h => ?_)
    cases o with
    | none => rfl
    | some b => simpa [hS.ran b] using h b rfl

theorem waits_nodup (S : St) (o : Option Nat) (dirs : List UDir) : (waits S o dirs).Nodup :=
  List.nodup_range.filter _

/-! ## Scoping blocks -/

/-- Exactly the scoping blocks have a number, and those of the content have completed their first run. -/
def BOK (S : St) : N → Prop
  | .nil => True
  | .el _ _ _ a b => BOK S a ∧ BOK S b
  | .slot k b us n => (if k.scoping then ∃ b', b = some b' ∧ b' ∈ S.ran else k = .wait ∨ b = none) ∧ BOK S us ∧ BOK S n
  | .unit _ _ a n => BOK S a ∧ BOK S n

theorem BOK.mono {S S' : St} (h : ∀ b ∈ S.ran, b ∈ S'.ran) {n : N} (hn : BOK S n) : BOK S' n := by
  induction n with
  | nil => trivial
  | el e r w a b iha ihb => exact ⟨iha hn.1, ihb hn.2⟩
  | slot k b us n iha ihb =>
    refine ⟨?_, iha hn.2.1, ihb hn.2.2⟩
    have := hn.1
    split at this
    · next hk =>
      obtain ⟨b', rfl, hb⟩ := this
      rw [ite_eq_left hk]; exact ⟨b', rfl, h _ hb⟩
    · next hk => rw [ite_eq_right hk]; exact this
  | unit key st a n iha ihb => exact ⟨iha hn.1, ihb hn.2⟩

theorem BOK.emit {S : St} {n : N} (hn : BOK S n) (l : List Ev) : BOK (S.emit l) n :=
  BOK.mono (S := S) (S' := S.emit l) (fun _ h => h) hn

theorem BOK.shown {S : St} {n : N} (hn : BOK S n) : BOK S (shown n) := by
  induction n with
  | nil => trivial
  | el e r w a b iha ihb => exact ⟨iha hn.1, ihb hn.2⟩
  | slot k b us n iha ihb => exact ⟨hn.1, iha hn.2.1, ihb hn.2.2⟩
  | unit key st a n iha ihb =>
    refine ⟨?_, ihb hn.2⟩
    split
    · exact hn.1
    · exact iha hn.1

theorem BOK.append {S : St} {a m : N} (ha : BOK S a) (hm : BOK S m) : BOK S (append a m) := by
  induction a with
  | nil => exact hm
  | el e r w a b iha ihb => exact ⟨ha.1, ihb ha.2⟩
  | slot k b us n iha ihb => exact ⟨ha.1, ha.2.1, ihb ha.2.2⟩
  | unit key st a n iha ihb => exact ⟨ha.1, ihb ha.2⟩

/-! ## Content that gets into the document -/

theorem playEvs_mem (n : N) : ∀ ev ∈ playEvs n, ∃ e ∈ els n, ev = .show e ∨ ∃ i, ev = .intro e i := by
  induction n with
  | nil => simp [playEvs]
  | el e r w a b iha ihb =>
    intro ev hev
    simp only [playEvs, List.mem_cons, List.mem_append, List.mem_map] at hev
    rcases hev with rfl | ⟨i, _, rfl⟩ | hev | hev
    · exact ⟨e, by simp [els], .inl rfl⟩
    · exact ⟨e, by simp [els], .inr ⟨i, rfl⟩⟩
    · obtain ⟨x, hx, h⟩ := iha ev hev; exact ⟨x, by simp [els, hx], h⟩
    · obtain ⟨x, hx, h⟩ := ihb ev hev; exact ⟨x, by simp [els, hx], h⟩
  | slot k b us n iha ihb =>
    intro ev hev
    simp only [playEvs, List.mem_append] at hev
    rcases hev with hev | hev
    · obtain ⟨x, hx, h⟩ := iha ev hev; exact ⟨x, by simp [els, hx], h⟩
    · obtain ⟨x, hx, h⟩ := ihb ev hev; exact ⟨x, by simp [els, hx], h⟩
  | unit key st a n iha ihb =>
    intro ev hev
    simp only [playEvs, List.mem_append] at hev
    rcases hev with hev | hev
    · split at hev
      · simp at hev
      · obtain ⟨x, hx, h⟩ := iha ev hev; exact ⟨x, by simp [els, hx], h⟩
    · obtain ⟨x, hx, h⟩ := ihb ev hev; exact ⟨x, by simp [els, hx], h⟩

theorem playEvs_ment {n : N} {ev : Ev} (h : ev ∈ playEvs n) {e : Nat} (hm : ment ev e) : e ∈ els n := by
  obtain ⟨x, hx, rfl | ⟨i, rfl⟩⟩ := playEvs_mem n ev h
  · exact (show x = e from hm) ▸ hx
  · exact (show x = e from hm) ▸ hx

theorem playEvs_noOp {n : N} {ev : Ev} (h : ev ∈ playEvs n) : ev ≠ .op := by
  obtain ⟨x, hx, rfl | ⟨i, rfl⟩⟩ := playEvs_mem n ev h <;> simp

/-- What `playEvs` and `shown` do to an element `x` of the content `n` (after `shown`): its scheduled intros
    have started, or it is content that still waits. -/
def Played (o : Option Nat) (n : N) (x : Item) : Prop :=
  (∃ w p q, x = ⟨x.e, x.r, [], x.o, true⟩ ∧ (⟨x.e, x.r, w, x.o, false⟩ : Item) ∈ items o false n ∧
    playEvs n = p ++ .show x.e :: (w.map (.intro x.e) ++ q) ∧ (∀ ev ∈ p, ¬ ment ev x.e) ∧
    ∀ ev ∈ q, ¬ ment ev x.e) ∨
  (x.vis = false ∧ x ∈ items o false n ∧ ∀ ev ∈ playEvs n, ¬ ment ev x.e)

theorem Played.wrap {o o' : Option Nat} {n m : N} {x : Item} {l l' : List Ev} (h : Played o n x)
    (hi : ∀ y ∈ items o false n, y ∈ items o' false m) (hp : playEvs m = l ++ (playEvs n ++ l'))
    (h1 : ∀ ev ∈ l, ¬ ment ev x.e) (h2 : ∀ ev ∈ l', ¬ ment ev x.e) : Played o' m x := by
  rcases h with ⟨w, p, q, hx, hw, he, hp', hq⟩ | ⟨hv, hx, he⟩
  · refine .inl ⟨w, l ++ p, q ++ l', hx, hi _ hw, by rw [hp, he]; simp, ?_, ?_⟩
    · intro ev hev; exact (List.mem_append.1 hev).elim (h1 ev) (hp' ev)
    · intro ev hev; exact (List.mem_append.1 hev).elim (hq ev) (h2 ev)
  · refine .inr ⟨hv, hi _ hx, fun ev hev => ?_⟩
    rw [hp] at hev
    simp only [List.mem_append] at hev
    rcases hev with hev | hev | hev
    · exact h1 ev hev
    · exact he ev hev
    · exact h2 ev hev

/-- Every element of content that has got into the document is `Played`. -/
theorem items_shown (n : N) : ∀ (o : Option Nat), (els n).Nodup → ∀ x ∈ items o true (shown n),
    Played o n x := by
  induction n with
  | nil => intro o _ x hx; simp [shown, items] at hx
  | el e r w a b iha ihb =>
    intro o hn x hx
    simp only [els, List.nodup_cons, List.mem_append, List.nodup_append] at hn
    obtain ⟨he, ha, hb, hab⟩ := hn
    simp only [shown, items, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · refine .inl ⟨w, [], playEvs a ++ playEvs b, rfl, by simp [items], rfl, by simp, fun ev hev hm => ?_⟩
      exact he ((List.mem_append.1 hev).imp (fun h => playEvs_ment h hm) (fun h => playEvs_ment h hm))
    · have hxe : x.e ∈ els a := by rw [← els_shown]; exact mem_els_of_item hx
      refine (iha o ha x hx).wrap (l := .show e :: w.map (.intro e)) (l' := playEvs b)
        (fun y hy => by simp [items, hy]) (by simp [playEvs]) (fun ev hev hm => ?_)
        (fun ev hev hm => hab _ hxe _ (playEvs_ment hev hm) rfl)
      simp only [List.mem_cons, List.mem_map] at hev
      rcases hev with rfl | ⟨i, _, rfl⟩
      · exact he (.inl ((show e = x.e from hm) ▸ hxe))
      · exact he (.inl ((show e = x.e from hm) ▸ hxe))
    · have hxe : x.e ∈ els b := by rw [← els_shown]; exact mem_els_of_item hx
      refine (ihb o hb x hx).wrap (l := .show e :: (w.map (.intro e) ++ playEvs a)) (l' := [])
        (fun y hy => by simp [items, hy]) (by simp [playEvs]) (fun ev hev hm => ?_) (by simp)
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hev
      rcases hev with rfl | ⟨i, _, rfl⟩ | hev
      · exact he (.inr ((show e = x.e from hm) ▸ hxe))
      · exact he (.inr ((show e = x.e from hm) ▸ hxe))
      · exact hab _ (playEvs_ment hev hm) _ hxe rfl
  | slot k b us n iha ihb =>
    intro o hn x hx
    simp only [els, List.nodup_append] at hn
    obtain ⟨ha, hb, hab⟩ := hn
    simp only [shown, items, List.mem_append] at hx
    rcases hx with hx | hx
    · have hxe : x.e ∈ els us := by rw [← els_shown]; exact mem_els_of_item hx
      exact (iha _ ha x hx).wrap (l := []) (l' := playEvs n)
        (fun y hy => by simp [items, hy]) (by simp [playEvs]) (by simp)
        (fun ev hev hm => hab _ hxe _ (playEvs_ment hev hm) rfl)
    · have hxe : x.e ∈ els n := by rw [← els_shown]; exact mem_els_of_item hx
      exact (ihb _ hb x hx).wrap (l := playEvs us) (l' := [])
        (fun y hy => by simp [items, hy]) (by simp [playEvs])
        (fun ev hev hm => hab _ (playEvs_ment hev hm) _ hxe rfl) (by simp)
  | unit key st a n iha ihb =>
    intro o hn x hx
    simp only [els, List.nodup_append] at hn
    obtain ⟨ha, hb, hab⟩ := hn
    simp only [shown, items, List.mem_append] at hx
    rcases hx with hx | hx
    · by_cases hst : st = .held
      · subst hst
        have hx : x ∈ items o false a := by simpa using hx
        refine .inr ⟨items_false _ _ _ hx, by simp [items, hx], fun ev hev hm => ?_⟩
        exact hab _ (mem_els_of_item hx) _ (playEvs_ment (by simpa [playEvs] using hev) hm) rfl
      · have hb : (true && st != .held) = true := by simpa using hst
        rw [ite_eq_right hst, hb] at hx
        have hxe : x.e ∈ els a := by rw [← els_shown]; exact mem_els_of_item hx
        exact (iha _ ha x hx).wrap (l := []) (l' := playEvs n)
          (fun y hy => by simp [items, hy]) (by simp [playEvs, hst]) (by simp)
          (fun ev hev hm => hab _ hxe _ (playEvs_ment hev hm) rfl)
    · have hxe : x.e ∈ els n := by rw [← els_shown]; exact mem_els_of_item hx
      refine (ihb _ hb x hx).wrap (l := if st = .held then [] else playEvs a) (l' := [])
        (fun y hy => by simp [items, hy]) (by simp [playEvs]) (fun ev hev hm => ?_) (by simp)
      split at hev
      · simp at hev
      · exact hab _ (playEvs_ment hev hm) _ hxe rfl

end SvelteRender.Pkg13Transitions08
