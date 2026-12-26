/-
  Annex D.6 (SvelteRender), package 13-transitions-08: updates (sec-updatebranchslot,
  sec-createeachblock), the end of outros and every reachable state keep the invariant of
  `Pkg13Transitions08Inv.lean`.
-/
import SvelteRender.Pkg13Transitions08Steps

namespace SvelteRender.Pkg13Transitions08

open MotionU (Val UDir truthy schedulesIntro)

/-- What an update may assume of its content. -/
structure Pre (o : Option Nat) (vis : Bool) (S : St) (n : N) : Prop where
  inv : SInv S
  nodup : (els n).Nodup
  lt : ∀ e ∈ els n, e < S.nE
  ok : ∀ x ∈ items o vis n, OK S.hist true x
  blk : BOK S n

/-- What an update of content with the elements `A` gives. -/
structure Post (o : Option Nat) (vis : Bool) (A : List Nat) (S : St) (r : St × N) : Prop where
  ext : Ext A S r.1
  inv : SInv r.1
  sub : ∀ e ∈ els r.2, e ∈ A ∨ (S.nE ≤ e ∧ e < r.1.nE)
  nodup : (els r.2).Nodup
  ok : ∀ x ∈ items o vis r.2, OK r.1.hist false x
  blk : BOK r.1 r.2
  gone : ∀ evs, r.1.hist = S.hist ++ evs → ∀ e, .gone e ∈ evs → e ∉ els r.2

/-- A step on other content keeps the assumptions. -/
theorem Pre.step {o : Option Nat} {vis : Bool} {S S' : St} {n : N} {A : List Nat} (h : Pre o vis S n)
    (h' : Ext A S S') (hi : SInv S') (hd : ∀ e ∈ els n, e ∉ A) : Pre o vis S' n := by
  refine ⟨hi, h.nodup, fun e he => Nat.lt_of_lt_of_le (h.lt e he) h'.nE, fun x hx => ?_, h.blk.mono h'.ran⟩
  obtain ⟨l, hl, hl'⟩ := h'.evs
  rw [hl]
  refine (h.ok x hx).ext (fun ev hev => ⟨(hl' ev hev).1, fun _ hm => ?_⟩)
  have hx' := mem_els_of_item hx
  rcases (hl' ev hev).2.1 _ hm.about with h1 | h1
  · exact hd _ hx' h1
  · have := h.lt _ hx'; omega

theorem gone_nil {S : St} {evs : List Ev} (h : S.hist = S.hist ++ evs) {e : Nat} : .gone e ∉ evs := by
  have : evs = [] := by simpa using h
  simp [this]

/-- Content that is not touched. -/
theorem Pre.same {o : Option Nat} {vis : Bool} {S : St} {n : N} (h : Pre o vis S n) :
    Post o vis (els n) S (S, n) :=
  ⟨Ext.refl _ _, h.inv, fun _ h => .inl h, h.nodup, fun x hx => (h.ok x hx).open, h.blk,
    fun _ he _ hg => absurd hg (gone_nil he)⟩

theorem Post.weaken {o : Option Nat} {vis : Bool} {S : St} {A B : List Nat} {r : St × N}
    (h : Post o vis A S r) (hA : ∀ e ∈ A, e ∈ B) : Post o vis B S r :=
  ⟨h.ext.weaken (fun e he => .inl (hA e he)), h.inv, fun e he => (h.sub e he).imp (hA e) id, h.nodup, h.ok,
    h.blk, h.gone⟩

/-- An earlier step without destruction. -/
theorem Post.before {o : Option Nat} {vis : Bool} {S S1 : St} {A : List Nat} {r : St × N}
    (h : Post o vis A S1 r) (h1 : Ext A S S1) (hg : ∀ evs, S1.hist = S.hist ++ evs → ∀ e, .gone e ∉ evs) :
    Post o vis A S r := by
  refine ⟨h1.trans h.ext (fun _ h => .inl h) (fun _ h => .inl h), h.inv,
    fun e he => (h.sub e he).imp id (fun h => ⟨Nat.le_trans h1.nE h.1, h.2⟩), h.nodup, h.ok, h.blk, ?_⟩
  intro evs he e hm
  obtain ⟨l, m, rfl, hl, hm', _, _⟩ := split_evs h1 h.ext he
  rcases List.mem_append.1 hm with hm | hm
  · exact absurd hm (hg l hl e)
  · exact h.gone m hm' e hm

/-- Two updates of different parts. -/
theorem Post.join {o o' : Option Nat} {vis vis' : Bool} {S : St} {A B : List Nat} {r r' : St × N}
    (h : Post o vis A S r) (h' : Post o' vis' B r.1 r') (hd : ∀ e ∈ A, e ∉ B) (hA : ∀ e ∈ A, e < S.nE)
    (hB : ∀ e ∈ B, e < S.nE) :
    Ext (A ++ B) S r'.1 ∧ (∀ e ∈ els r.2 ++ els r'.2, e ∈ A ++ B ∨ (S.nE ≤ e ∧ e < r'.1.nE)) ∧
    (els r.2 ++ els r'.2).Nodup ∧ (∀ x ∈ items o vis r.2, OK r'.1.hist false x) ∧ BOK r'.1 r.2 ∧
    ∀ evs, r'.1.hist = S.hist ++ evs → ∀ e, .gone e ∈ evs → e ∉ els r.2 ++ els r'.2 := by
  have e1 := h.ext.nE
  have e2 := h'.ext.nE
  -- the elements of the first part are not touched by the second step
  have hno : ∀ e ∈ els r.2, e ∉ B ∧ e < r.1.nE := by
    intro e he
    rcases h.sub e he with h1 | h1
    · exact ⟨hd e h1, Nat.lt_of_lt_of_le (hA e h1) e1⟩
    · exact ⟨fun h2 => by have := hB e h2; omega, h1.2⟩
  have hno' : ∀ e ∈ els r'.2, e ∉ A ∧ (e ∈ B ∨ r.1.nE ≤ e) := by
    intro e he
    rcases h'.sub e he with h1 | h1
    · exact ⟨fun h2 => hd e h2 h1, .inl h1⟩
    · exact ⟨fun h2 => by have := hA e h2; omega, .inr h1.1⟩
  refine ⟨h.ext.trans h'.ext (fun e h => .inl (List.mem_append_left _ h))
    (fun e h => .inl (List.mem_append_right _ h)), ?_, ?_, ?_, h.blk.mono h'.ext.ran, ?_⟩
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact (h.sub e he).imp (List.mem_append_left _) (fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2 e2⟩)
    · exact (h'.sub e he).imp (List.mem_append_right _) (fun h => ⟨Nat.le_trans e1 h.1, h.2⟩)
  · refine nodup_app h.nodup h'.nodup (fun e he he' => ?_)
    have h1 := hno e he
    rcases (hno' e he').2 with h2 | h2
    · exact h1.1 h2
    · omega
  · intro x hx
    obtain ⟨l, hl, hl'⟩ := h'.ext.evs
    rw [hl]
    refine (h.ok x hx).ext (fun ev hev => ⟨(hl' ev hev).1, fun _ hm => ?_⟩)
    have h1 := hno _ (mem_els_of_item hx)
    rcases (hl' ev hev).2.1 _ hm.about with h2 | h2
    · exact h1.1 h2
    · omega
  · intro evs he e hm
    obtain ⟨l, m, rfl, hl, hm', hL, hM⟩ := split_evs h.ext h'.ext he
    intro hin
    rcases List.mem_append.1 hm with hm | hm
    · rcases List.mem_append.1 hin with hin | hin
      · exact h.gone l hl e hm hin
      · have h1 := hno' e hin
        rcases (hL _ hm).2.1 e rfl with h2 | h2
        · exact h1.1 h2
        · rcases h1.2 with h3 | h3
          · have := hB e h3; omega
          · omega
    · rcases List.mem_append.1 hin with hin | hin
      · have h1 := hno e hin
        rcases (hM _ hm).2.1 e rfl with h2 | h2
        · exact h1.1 h2
        · omega
      · exact h'.gone m hm' e hm hin

/-- Content gets into the document. -/
theorem Post.play {o : Option Nat} {A : List Nat} {S : St} {r : St × N} (h : Post o false A S r) :
    Post o true A S (r.1.emit (playEvs r.2), shown r.2) := by
  have hlt : ∀ e ∈ els r.2, e ∈ A ∨ (S.nE ≤ e ∧ e < r.1.nE) := h.sub
  have hbd : ∀ ev ∈ playEvs r.2, ∀ e, about ev e → e ∈ els r.2 := by
    intro ev hev e ha
    obtain ⟨x, hx, rfl | ⟨i, rfl⟩⟩ := playEvs_mem _ ev hev
    · exact (show x = e from ha) ▸ hx
    · exact (show x = e from ha) ▸ hx
  obtain ⟨l, hl, hl'⟩ := h.ext.evs
  have hext : Ext A S (r.1.emit (playEvs r.2)) := by
    refine ⟨h.ext.env, h.ext.ie, h.ext.nE, h.ext.nB, h.ext.ran, h.ext.new, l ++ playEvs r.2,
      by simp [St.emit, hl], fun ev hev => ?_⟩
    rcases List.mem_append.1 hev with hev | hev
    · exact hl' ev hev
    · refine ⟨playEvs_noOp hev, fun e he => hlt e (hbd ev hev e he), fun e ie hc => ?_⟩
      obtain ⟨x, _, h1 | ⟨i, h1⟩⟩ := playEvs_mem _ ev hev <;> simp [h1] at hc
  refine ⟨hext, ?_, ?_, ?_, ?_, h.blk.shown.emit _, ?_⟩
  · have hmax : ∀ e ∈ els r.2, e < r.1.nE ∨ e ∈ A := fun e he => (hlt e he).elim .inr (fun h => .inl h.2)
    refine h.inv.emit (fun ev hev => ?_)
    refine ⟨fun b hb => ?_, fun e ie hc => ?_, fun e he => ?_⟩
    · obtain ⟨x, _, h1 | ⟨i, h1⟩⟩ := playEvs_mem _ ev hev <;> simp [h1] at hb
    · obtain ⟨x, _, h1 | ⟨i, h1⟩⟩ := playEvs_mem _ ev hev <;> simp [h1] at hc
    · -- an element of the content was created
      obtain ⟨x, hx, rfl⟩ := item_of_mem_els (hbd ev hev e he) o false
      have := (OK.of_hid (items_false _ _ x hx)).1 (h.ok x hx)
      obtain ⟨h1, ie, h2, hh, _⟩ := this
      exact h.inv.bd (.create x.e ie) (by rw [hh]; simp) x.e rfl
  · intro e he
    rw [els_shown] at he
    exact h.sub e he
  · rw [els_shown]; exact h.nodup
  · intro x hx
    rcases items_shown r.2 o h.nodup x hx with ⟨w, p, q, hxe, hw, hp, hp1, hq1⟩ | ⟨hv, hx', hm⟩
    · have h1 := (OK.of_hid rfl).1 (h.ok _ hw)
      rw [hxe, OK.of_vis rfl]
      show Shn (r.1.hist ++ playEvs r.2) false _
      rw [hp]
      refine h1.play hp1 (fun ev hev => ⟨hq1 ev hev, playEvs_noOp (n := r.2) ?_⟩)
      rw [hp]; simp [hev]
    · exact (h.ok x hx').ext (fun ev hev => ⟨playEvs_noOp hev, fun _ => hm ev hev⟩)
  · intro evs he e hm
    rw [els_shown]
    rw [show (r.1.emit (playEvs r.2), shown r.2).1.hist = r.1.hist ++ playEvs r.2 from rfl, hl,
      List.append_assoc] at he
    obtain rfl := List.append_cancel_left he
    rcases List.mem_append.1 hm with hm | hm
    · exact h.gone l hl e hm
    · obtain ⟨x, _, h1 | ⟨i, h1⟩⟩ := playEvs_mem _ _ hm <;> simp at h1

/-- New content. -/
theorem InstOK.post {o : Option Nat} {S : St} {r : St × N} (h : InstOK o S r) : Post o false [] S r :=
  ⟨h.ext, h.inv, fun e he => .inr (h.new e he), h.nodup,
    fun x hx => (OK.of_hid (items_false _ _ x hx)).2 (h.hid x hx), h.blk,
    fun evs he e hm => by
      rcases h.made evs he _ hm with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h⟩

/-! ## The units of a construct -/

theorem tOf_mem {p : UDir → Bool} (n : N) : ∀ {direct : Bool} {o : Option Nat} {x : Nat × Nat},
    x ∈ tOf p direct n → ∃ y ∈ items o true n, y.e = x.1 ∧ y.vis = true := by
  induction n with
  | nil => intro _ _ _ h; simp [tOf] at h
  | el e r w a b iha ihb =>
    intro direct o x h
    simp only [tOf, List.mem_append, List.mem_map] at h
    rcases h with ⟨i, _, rfl⟩ | h | h
    · exact ⟨⟨e, r, w, o, true⟩, by simp [items], rfl, rfl⟩
    · obtain ⟨y, hy, h⟩ := iha (o := o) h; exact ⟨y, by simp [items, hy], h⟩
    · obtain ⟨y, hy, h⟩ := ihb (o := o) h; exact ⟨y, by simp [items, hy], h⟩
  | slot k b us n iha ihb =>
    intro direct o x h
    simp only [tOf, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨y, hy, h⟩ := iha (o := inner k b o) h; exact ⟨y, by simp [items, hy], h⟩
    · obtain ⟨y, hy, h⟩ := ihb (o := o) h; exact ⟨y, by simp [items, hy], h⟩
  | unit key st a n iha ihb =>
    intro direct o x h
    simp only [tOf, List.mem_append] at h
    rcases h with h | h
    · split at h
      · next hst =>
        obtain ⟨y, hy, h⟩ := iha (o := o) h
        refine ⟨y, ?_, h⟩
        subst hst
        exact List.mem_append_left _ hy
      · simp at h
    · obtain ⟨y, hy, h⟩ := ihb (o := o) h; exact ⟨y, by simp [items, hy], h⟩

/-- A unit that is selected again: its intros start (sec-resumetransitions). -/
theorem Pre.resume {o : Option Nat} {S : St} {a : N} (h : Pre o true S a) :
    Pre o true (S.emit ((resumed a).map (fun x => .intro x.1 x.2))) a ∧
      Ext (els a) S (S.emit ((resumed a).map (fun x => .intro x.1 x.2))) := by
  have hm : ∀ x ∈ resumed a, ∃ y ∈ items o true a, y.e = x.1 ∧ y.vis = true := fun x hx => tOf_mem a hx
  refine ⟨⟨h.inv.emit ?_, h.nodup, h.lt, fun x hx => ?_, h.blk.emit _⟩, Ext.emit ?_⟩
  · intro ev hev
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hev
    obtain ⟨y, hy, he, _⟩ := hm x hx
    refine ⟨by simp, by simp, fun e he' => ?_⟩
    rw [← show x.1 = e from he', ← he]
    exact h.lt _ (mem_els_of_item hy)
  · refine (h.ok x hx).ext (fun ev hev => ?_)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hev
    refine ⟨by simp, fun hc hme => ?_⟩
    obtain ⟨y, hy, he, hv⟩ := hm z hz
    have := item_unique h.nodup hx hy (by rw [he]; exact (show z.1 = x.e from hme).symm)
    subst this
    simp [hv] at hc
  · intro ev hev
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hev
    obtain ⟨y, hy, he, _⟩ := hm x hx
    refine ⟨by simp, by simp, fun e he' => ?_⟩
    rw [← show x.1 = e from he', ← he]
    exact mem_els_of_item hy

theorem no_gone {S : St} {l evs : List Ev} (h : (S.emit l).hist = S.hist ++ evs) (hl : ∀ e, .gone e ∉ l) :
    ∀ e, .gone e ∉ evs := by
  obtain rfl := List.append_cancel_left (show S.hist ++ l = S.hist ++ evs from h)
  exact hl

/-- The parts of a unit. -/
theorem Pre.unit {o : Option Nat} {vis : Bool} {S : St} {key : Val} {st : USt} {a n : N}
    (h : Pre o vis S (.unit key st a n)) :
    Pre o (vis && st != .held) S a ∧ Pre o vis S n ∧ ∀ e ∈ els a, e ∉ els n := by
  have hn := List.nodup_append.1 h.nodup
  refine ⟨⟨h.inv, hn.1, fun e he => h.lt e (List.mem_append_left _ he),
    fun x hx => h.ok x (List.mem_append_left _ hx), h.blk.1⟩,
    ⟨h.inv, hn.2.1, fun e he => h.lt e (List.mem_append_right _ he),
    fun x hx => h.ok x (List.mem_append_right _ hx), h.blk.2⟩, fun e he he' => hn.2.2 e he e he' rfl⟩

/-- A unit and the next ones. -/
theorem Post.unit {o : Option Nat} {vis : Bool} {S : St} {A B : List Nat} {key : Val} {st : USt}
    {r r' : St × N} (h : Post o (vis && st != .held) A S r) (h' : Post o vis B r.1 r')
    (hd : ∀ e ∈ A, e ∉ B) (hA : ∀ e ∈ A, e < S.nE) (hB : ∀ e ∈ B, e < S.nE) :
    Post o vis (A ++ B) S (r'.1, .unit key st r.2 r'.2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.join h' hd hA hB
  exact ⟨h1, h'.inv, h2, h3, fun x hx => (List.mem_append.1 hx).elim (h4 x) (h'.ok x), ⟨h5, h'.blk⟩, h6⟩

section
variable (f : St → Val → Bool → N → St × N) (k : Kind) (val : Val) (vis now : Bool)

/-- A selected unit that is shown or being removed. -/
theorem updUnits_keep {S : St} {key : Val} {st : USt} {a n : N} (hw : key ∈ k.wants val) (hst : st ≠ .held) :
    updUnits f k val vis now S (.unit key st a n) =
      ((updUnits f k val vis now (f (S.resume vis st a) key vis a).1 n).1,
        .unit key .on (f (S.resume vis st a) key vis a).2
          (updUnits f k val vis now (f (S.resume vis st a) key vis a).1 n).2) := by
  have : (st != .held) = true := by simpa using hst
  simp [updUnits, hw, hst, this]

/-- A selected unit that still waits. -/
theorem updUnits_wait {S : St} {key : Val} {a n : N} (hw : key ∈ k.wants val) (hk : k.hides val key = true) :
    updUnits f k val vis now S (.unit key .held a n) =
      ((updUnits f k val vis now (f S key false a).1 n).1,
        .unit key .held (f S key false a).2 (updUnits f k val vis now (f S key false a).1 n).2) := by
  simp [updUnits, hw, hk, St.resume]

/-- A selected unit that has waited gets into the document, if the construct is in it. -/
theorem updUnits_show {S : St} {key : Val} {a n : N} (hw : key ∈ k.wants val) (hk : k.hides val key = false) :
    updUnits f k val vis now S (.unit key .held a n) =
      ((updUnits f k val vis now (if vis then (f S key false a).1.emit (playEvs (f S key false a).2)
          else (f S key false a).1) n).1,
        .unit key .on (if vis then shown (f S key false a).2 else (f S key false a).2)
          (updUnits f k val vis now (if vis then (f S key false a).1.emit (playEvs (f S key false a).2)
            else (f S key false a).1) n).2) := by
  simp [updUnits, hw, hk, St.resume]

/-- A unit that is being removed and is not selected. -/
theorem updUnits_leaving {S : St} {key : Val} {ts : List (Nat × Nat)} {a n : N} (hw : key ∉ k.wants val) :
    updUnits f k val vis now S (.unit key (.leaving ts) a n) =
      ((updUnits f k val vis now S n).1, .unit key (.leaving ts) a (updUnits f k val vis now S n).2) := by
  simp [updUnits, hw]

/-- A unit that is removed at once. -/
theorem updUnits_drop {S : St} {key : Val} {st : USt} {a n : N} (hw : key ∉ k.wants val)
    (hst : ∀ ts, st ≠ .leaving ts) (hr : removal vis now st a = []) :
    updUnits f k val vis now S (.unit key st a n) =
      updUnits f k val vis now (S.emit ((els a).map .gone)) n := by
  cases st with
  | leaving ts => exact absurd rfl (hst ts)
  | _ => simp [updUnits, hw, hr]

/-- A unit whose outros start. -/
theorem updUnits_pause {S : St} {key : Val} {st : USt} {a n : N} (hw : key ∉ k.wants val)
    (hst : ∀ ts, st ≠ .leaving ts) (hr : removal vis now st a ≠ []) :
    updUnits f k val vis now S (.unit key st a n) =
      ((updUnits f k val vis now (S.emit ((removal vis now st a).map (fun x => .outro x.1 x.2))) n).1,
        .unit key (.leaving (removal vis now st a)) a
          (updUnits f k val vis now (S.emit ((removal vis now st a).map (fun x => .outro x.1 x.2))) n).2) := by
  cases st with
  | leaving ts => exact absurd rfl (hst ts)
  | _ => simp [updUnits, hw, hr]

end

theorem removal_mem {vis now : Bool} {st : USt} {a : N} {x : Nat × Nat} (h : x ∈ removal vis now st a) :
    x.1 ∈ els a ∧ st = .on := by
  unfold removal at h
  split at h
  · next hc =>
    obtain ⟨y, hy, he, _⟩ := tOf_mem (o := none) a h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨he ▸ mem_els_of_item hy, hc.2⟩
  · simp at h

/-- The start of the outros of a unit, and its destruction. -/
theorem emit_about {S : St} (h : SInv S) {A : List Nat} (hA : ∀ e ∈ A, e < S.nE) {l : List Ev}
    (hl : ∀ ev ∈ l, ev ≠ .op ∧ (∀ b, ev ≠ .ran b) ∧ (∀ e ie, ev ≠ .create e ie) ∧ ∀ e, about ev e → e ∈ A) :
    Ext A S (S.emit l) ∧ SInv (S.emit l) :=
  ⟨Ext.emit (fun ev hev => ⟨(hl ev hev).1, (hl ev hev).2.2.1, (hl ev hev).2.2.2⟩),
    h.emit (fun ev hev => ⟨(hl ev hev).2.1, (hl ev hev).2.2.1, fun e he => hA e ((hl ev hev).2.2.2 e he)⟩)⟩

theorem gone_evs (A : List Nat) : ∀ ev ∈ A.map Ev.gone,
    ev ≠ .op ∧ (∀ b, ev ≠ .ran b) ∧ (∀ e ie, ev ≠ .create e ie) ∧ ∀ e, about ev e → e ∈ A := by
  intro ev hev
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hev
  exact ⟨by simp, by simp, by simp, fun e he => (show x = e from he) ▸ hx⟩

theorem outro_evs {A : List Nat} {ts : List (Nat × Nat)} (h : ∀ x ∈ ts, x.1 ∈ A) :
    ∀ ev ∈ ts.map (fun x => Ev.outro x.1 x.2),
    ev ≠ .op ∧ (∀ b, ev ≠ .ran b) ∧ (∀ e ie, ev ≠ .create e ie) ∧ ∀ e, about ev e → e ∈ A := by
  intro ev hev
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hev
  exact ⟨by simp, by simp, by simp, fun e he => (show x.1 = e from he) ▸ h x hx⟩

/-- The update of the units keeps the invariant if the update `f` of their content does. -/
theorem updUnits_ok {o : Option Nat} {f : St → Val → Bool → N → St × N} (k : Kind) (val : Val) (vis now : Bool)
    (hf : ∀ S key vis a, Pre o vis S a → Post o vis (els a) S (f S key vis a)) :
    ∀ (us : N) (S : St), Pre o vis S us → Post o vis (els us) S (updUnits f k val vis now S us) := by
  intro us
  induction us with
  | unit key st a n _ ih =>
    intro S h
    obtain ⟨ha, hn, hd⟩ := h.unit
    have hla := ha.lt
    have hln := hn.lt
    have next : ∀ {S'}, Ext (els a) S S' → SInv S' → Post o vis (els n) S' (updUnits f k val vis now S' n) :=
      fun h1 h2 => ih _ (hn.step h1 h2 (fun e he he' => hd e he' he))
    by_cases hw : key ∈ k.wants val
    · by_cases hh : st = .held
      · subst hh
        have hA : Post o false (els a) S (f S key false a) := hf _ _ _ _ (by simpa using ha)
        cases hk : k.hides val key with
        | true =>
          rw [updUnits_wait f k val vis now hw hk]
          exact Post.unit (st := .held) (by simpa using hA) (next hA.ext hA.inv) hd hla hln
        | false =>
          rw [updUnits_show f k val vis now hw hk]
          cases vis with
          | false => exact Post.unit (st := .on) hA (next hA.ext hA.inv) hd hla hln
          | true => exact Post.unit (st := .on) hA.play (next hA.play.ext hA.play.inv) hd hla hln
      · rw [updUnits_keep f k val vis now hw hh]
        have hst : (st != .held) = true := by simpa using hh
        rw [hst, Bool.and_true] at ha
        have hA : Post o vis (els a) S (f (S.resume vis st a) key vis a) := by
          unfold St.resume
          split
          · cases vis with
            | false => exact hf _ _ _ _ ha
            | true =>
              obtain ⟨h1, h2⟩ := ha.resume
              exact (hf _ _ _ _ h1).before h2 (fun evs he => no_gone he (by simp))
          · exact hf _ _ _ _ ha
        have hv : (vis && USt.on != .held) = vis := by simp
        exact Post.unit (st := .on) (hv.symm ▸ hA) (next hA.ext hA.inv) hd hla hln
    · by_cases hl : ∃ ts, st = .leaving ts
      · obtain ⟨ts, rfl⟩ := hl
        rw [updUnits_leaving f k val vis now hw]
        exact Post.unit (st := .leaving ts) (r := (S, a)) ha.same (ih S hn) hd hla hln
      · have hl : ∀ ts, st ≠ .leaving ts := fun ts h => hl ⟨ts, h⟩
        by_cases hr : removal vis now st a = []
        · rw [updUnits_drop f k val vis now hw hl hr]
          obtain ⟨hE, hI⟩ := emit_about h.inv hla (gone_evs (els a))
          have hP : Post o vis (els a) S (S.emit ((els a).map .gone), .nil) :=
            ⟨hE, hI, by simp [els], by simp [els], by simp [items], trivial, by simp [els]⟩
          have hB := next hE hI
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP.join hB hd hla hln
          exact ⟨h1, hB.inv, by simpa [els] using h2, by simpa [els] using h3, hB.ok, hB.blk,
            by simpa [els] using h6⟩
        · rw [updUnits_pause f k val vis now hw hl hr]
          have hon : st = .on := by
            cases hr' : removal vis now st a with
            | nil => exact absurd hr' hr
            | cons x _ => exact (removal_mem (hr' ▸ List.mem_cons_self : x ∈ removal vis now st a)).2
          obtain ⟨hE, hI⟩ := emit_about h.inv hla (outro_evs (A := els a) (ts := removal vis now st a)
            (fun x hx => (removal_mem hx).1))
          rw [show (st != .held) = true by simp [hon]] at ha
          have hP : Post o (vis && true) (els a) S
              (S.emit ((removal vis now st a).map (fun x => .outro x.1 x.2)), a) := by
            refine ⟨hE, hI, fun _ h => .inl h, ha.nodup, fun x hx => ?_, ha.blk.emit _,
              fun evs he e hm => absurd hm (no_gone he (by simp) e)⟩
            refine (ha.ok x hx).open.ext (fun ev hev => ?_)
            obtain ⟨z, _, rfl⟩ := List.mem_map.1 hev
            exact ⟨by simp, fun _ => by simp [ment]⟩
          exact Post.unit (st := .leaving _) hP (next hE hI) hd hla hln
  | _ =>
    intro S h
    unfold updUnits
    exact ⟨Ext.refl _ _, h.inv, by simp [els], by simp [els], by simp [items], trivial, by simp [els]⟩

/-! ## The update of content -/

/-- The value of IntrosEnabled during a step. -/
theorem Post.withIe {o : Option Nat} {vis ie : Bool} {A : List Nat} {S : St} {r : St × N}
    (h : Post o vis A { S with ie := ie } r) : Post o vis A S ({ r.1 with ie := S.ie }, r.2) :=
  ⟨h.ext.withIe, h.inv.withIe _, h.sub, h.nodup, h.ok, BOK.mono (S := r.1) (S' := { r.1 with ie := S.ie }) (fun _ h => h) h.blk,
    h.gone⟩

/-- The new units of a construct, after the update of the units `U` that it has. -/
def newUnits (U : St × N) (path : List Nat) (o' : Option Nat) (vis : Bool) (k : Kind) (b : Option Nat) (val : Val)
    (body : Val → T) (us : N) : St × N :=
  let C := instKeys (fun S' key => inst S' (ext k path key) o' (body key)) (k.hides val)
    { U.1 with ie := U.1.ie && !quiet k b val us } (missing k val us)
  (if vis then St.emit { C.1 with ie := U.1.ie } (playEvs C.2) else { C.1 with ie := U.1.ie },
    if vis then shown C.2 else C.2)

/-- The update of the units that a construct has. -/
def oldUnits (S : St) (path : List Nat) (o' : Option Nat) (vis : Bool) (k : Kind) (val : Val) (body : Val → T)
    (us : N) : St × N :=
  updUnits (fun S' key vis' a => upd S' (ext k path key) o' vis' (body key) a) k val vis (atOnce k val) S us

/-- The update of a construct: its units, its new units, and the content after it. -/
theorem upd_slot (S : St) (path : List Nat) (o : Option Nat) (vis : Bool) (k k' : Kind) (v : Nat) (body : Val → T)
    (nt : T) (b : Option Nat) (us n : N) :
    upd S path o vis (.slot k v body nt) (.slot k' b us n) =
      let U := oldUnits S path (inner k' b o) vis k (valOf S.env v) body us
      let C := newUnits U path (inner k' b o) vis k b (valOf S.env v) body us
      ((upd C.1 path o vis nt n).1, .slot k' b (append U.2 C.2) (upd C.1 path o vis nt n).2) := by
  rfl

theorem newUnits_ok {U : St × N} (hU : SInv U.1) (path : List Nat) (o' : Option Nat) (vis : Bool) (k : Kind)
    (b : Option Nat) (val : Val) (body : Val → T) (us : N) :
    Post o' vis [] U.1 (newUnits U path o' vis k b val body us) := by
  have hC := (instKeys_ok (o := o') (k.hides val)
    (f := fun S' key => inst S' (ext k path key) o' (body key))
    (fun S' key h => inst_ok (body key) S' _ _ h) (missing k val us) _
    (hU.withIe (U.1.ie && !quiet k b val us))).post.withIe
  unfold newUnits
  cases vis with
  | false => exact hC
  | true => exact hC.play

theorem Pre.slot_units {o b : Option Nat} {vis : Bool} {S : St} {k : Kind} {us n : N}
    (h : Pre o vis S (.slot k b us n)) : Pre (inner k b o) vis S us :=
  ⟨h.inv, (List.nodup_append.1 h.nodup).1, fun x hx => h.lt x (by simp [els, hx]),
    fun x hx => h.ok x (by simp [items, hx]), h.blk.2.1⟩

theorem Pre.slot_next {o b : Option Nat} {vis : Bool} {S : St} {k : Kind} {us n : N}
    (h : Pre o vis S (.slot k b us n)) : Pre o vis S n :=
  ⟨h.inv, (List.nodup_append.1 h.nodup).2.1, fun x hx => h.lt x (by simp [els, hx]),
    fun x hx => h.ok x (by simp [items, hx]), h.blk.2.2⟩

/-- The units of a construct after its update, if the update of their content is right. -/
theorem units_ok {S : St} (path : List Nat) {o' : Option Nat} (vis : Bool) (k : Kind) (b : Option Nat) (val : Val)
    {body : Val → T} {us : N}
    (hb : ∀ key S path o vis n, Pre o vis S n → Post o vis (els n) S (upd S path o vis (body key) n))
    (hPu : Pre o' vis S us) :
    Post o' vis (els us) S
      ((newUnits (oldUnits S path o' vis k val body us) path o' vis k b val body us).1,
        append (oldUnits S path o' vis k val body us).2
          (newUnits (oldUnits S path o' vis k val body us) path o' vis k b val body us).2) := by
  have hU : Post o' vis (els us) S (oldUnits S path o' vis k val body us) :=
    updUnits_ok k _ vis _ (fun S' key vis' a hP => hb key S' _ _ vis' a hP) us S hPu
  have hC := newUnits_ok hU.inv path o' vis k b val body us
  generalize oldUnits S path o' vis k val body us = U at hU hC ⊢
  generalize newUnits U path o' vis k b val body us = C at hC ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hU.join hC (by simp) hPu.lt (by simp)
  rw [List.append_nil] at h1 h2
  refine ⟨h1, hC.inv, ?_, ?_, ?_, h5.append hC.blk, ?_⟩
  · rw [els_append]; exact h2
  · rw [els_append]; exact h3
  · rw [items_append]; exact fun x hx => (List.mem_append.1 hx).elim (h4 x) (hC.ok x)
  · rw [els_append]; exact h6

/-- An update of content keeps the invariant. -/
theorem upd_ok (P : T) : ∀ (S : St) (path : List Nat) (o : Option Nat) (vis : Bool) (n : N), Pre o vis S n →
    Post o vis (els n) S (upd S path o vis P n) := by
  induction P with
  | nil =>
    intro S path o vis n h
    unfold upd
    exact h.same
  | el id dirs kt nt ihk ihn =>
    intro S path o vis n h
    cases n with
    | el e r w a b =>
      have hn := List.nodup_cons.1 h.nodup
      have hn2 := List.nodup_append.1 hn.2
      have hPa : Pre o vis S a := ⟨h.inv, hn2.1, fun x hx => h.lt x (by simp [els, hx]),
        fun x hx => h.ok x (by simp [items, hx]), h.blk.1⟩
      have hPb : Pre o vis S b := ⟨h.inv, hn2.2.1, fun x hx => h.lt x (by simp [els, hx]),
        fun x hx => h.ok x (by simp [items, hx]), h.blk.2⟩
      have hd : ∀ x ∈ els a, x ∉ els b := fun x hx hx' => hn2.2.2 x hx x hx' rfl
      have hA := ihk S path o vis a hPa
      have hB := ihn _ path o vis b (hPb.step hA.ext hA.inv (fun x hx hx' => hd x hx' hx))
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hA.join hB hd hPa.lt hPb.lt
      have he : e < S.nE := h.lt e (by simp [els])
      have hne : e ∉ els a ++ els b := hn.1
      refine ⟨h1.weaken (fun x hx => .inl (List.mem_cons_of_mem _ hx)), hB.inv, ?_, ?_, ?_, ⟨h5, hB.blk⟩, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact .inl List.mem_cons_self
        · exact (h2 x hx).imp (List.mem_cons_of_mem _) (fun h => h)
      · refine List.nodup_cons.2 ⟨fun hx => ?_, h3⟩
        rcases h2 e hx with hx | hx
        · exact hne hx
        · omega
      · intro x hx
        simp only [upd, items, List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | hx | hx
        · obtain ⟨l, hl, hl'⟩ := h1.evs
          show OK (upd (upd S path o vis kt a).1 path o vis nt b).1.hist false _
          rw [hl]
          refine (h.ok _ (by simp [items])).open.ext (fun ev hev => ⟨(hl' ev hev).1, fun _ hm => ?_⟩)
          rcases (hl' ev hev).2.1 _ hm.about with hx | hx
          · exact hne hx
          · exact absurd hx.1 (Nat.not_le.2 he)
        · exact h4 x hx
        · exact hB.ok x hx
      · intro evs hev x hx hx'
        rcases List.mem_cons.1 hx' with rfl | hx'
        · obtain ⟨l, hl, hl'⟩ := h1.evs
          rw [show (upd S path o vis (.el id dirs kt nt) (.el x r w a b)).1.hist = _ from hl] at hev
          obtain rfl := List.append_cancel_left hev
          rcases (hl' _ hx).2.1 x rfl with hx | hx
          · exact hne hx
          · exact absurd hx.1 (Nat.not_le.2 he)
        · exact h6 evs hev x hx hx'
    | _ => unfold upd; exact h.same
  | slot k v body nt ihb ihn =>
    intro S path o vis n h
    cases n with
    | slot k' b us n =>
      rw [upd_slot]
      dsimp only
      have hn2 := List.nodup_append.1 h.nodup
      have hPu := h.slot_units
      have hPn := h.slot_next
      have hd : ∀ x ∈ els us, x ∉ els n := fun x hx hx' => hn2.2.2 x hx x hx' rfl
      have hV := units_ok path vis k b (valOf S.env v) (fun key S path o vis n => ihb key S path o vis n) hPu
      generalize oldUnits S path (inner k' b o) vis k (valOf S.env v) body us = U at hV ⊢
      generalize newUnits U path (inner k' b o) vis k b (valOf S.env v) body us = C at hV ⊢
      have hB := ihn C.1 path o vis n (hPn.step hV.ext hV.inv (fun x hx hx' => hd x hx' hx))
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hV.join hB hd hPu.lt hPn.lt
      refine ⟨g1, hB.inv, g2, g3, fun x hx => (List.mem_append.1 hx).elim (g4 x) (hB.ok x),
        ⟨?_, g5, hB.blk⟩, g6⟩
      have := h.blk.1
      split at this
      · next hk =>
        obtain ⟨b', rfl, hb⟩ := this
        rw [ite_eq_left hk]; exact ⟨b', rfl, g1.ran _ hb⟩
      · next hk => rw [ite_eq_right hk]; exact this
    | _ => unfold upd; exact h.same

/-! ## The end of outros (sec-outros) -/

/-- Outros that end destroy units and touch nothing else. -/
theorem endL_ok (xs : List (Nat × Nat)) (n : N) : ∀ (o : Option Nat) (vis : Bool), (els n).Nodup →
    (∀ x ∈ items o vis (endL xs n).2, x ∈ items o vis n) ∧ (els (endL xs n).2).Nodup ∧
    (∀ e ∈ els (endL xs n).2, e ∈ els n) ∧
    ∀ ev ∈ (endL xs n).1, ∃ e ∈ els n, ev = .gone e ∧ e ∉ els (endL xs n).2 := by
  induction n with
  | nil => intro o vis h; simp [endL, items, els]
  | el e r w a b iha ihb =>
    intro o vis h
    have hn := List.nodup_cons.1 h
    have hn2 := List.nodup_append.1 hn.2
    obtain ⟨a1, a2, a3, a4⟩ := iha o vis hn2.1
    obtain ⟨b1, b2, b3, b4⟩ := ihb o vis hn2.2.1
    refine ⟨fun x hx => ?_, List.nodup_cons.2 ⟨fun he => ?_, nodup_app a2 b2 (fun x hx hx' =>
      hn2.2.2 x (a3 x hx) x (b3 x hx') rfl)⟩, fun x hx => ?_, fun ev hev => ?_⟩
    · simp only [endL, items, List.mem_cons, List.mem_append] at hx ⊢
      exact hx.imp id (fun h => h.imp (a1 x) (b1 x))
    · exact hn.1 (List.mem_append.2 ((List.mem_append.1 he).imp (a3 e) (b3 e)))
    · simp only [endL, els, List.mem_cons, List.mem_append] at hx ⊢
      exact hx.imp id (fun h => h.imp (a3 x) (b3 x))
    · simp only [endL, List.mem_append] at hev
      rcases hev with hev | hev
      · obtain ⟨x, hx, rfl, hx'⟩ := a4 ev hev
        refine ⟨x, by simp [els, hx], rfl, ?_⟩
        simp only [endL, els, List.mem_cons, List.mem_append, not_or]
        exact ⟨fun h => hn.1 (h ▸ List.mem_append_left _ hx), hx', fun h => hn2.2.2 x hx x (b3 x h) rfl⟩
      · obtain ⟨x, hx, rfl, hx'⟩ := b4 ev hev
        refine ⟨x, by simp [els, hx], rfl, ?_⟩
        simp only [endL, els, List.mem_cons, List.mem_append, not_or]
        exact ⟨fun h => hn.1 (h ▸ List.mem_append_right _ hx), fun h => hn2.2.2 x (a3 x h) x hx rfl, hx'⟩
  | slot k b us n iha ihb =>
    intro o vis h
    have hn2 := List.nodup_append.1 h
    obtain ⟨a1, a2, a3, a4⟩ := iha (inner k b o) vis hn2.1
    obtain ⟨b1, b2, b3, b4⟩ := ihb o vis hn2.2.1
    refine ⟨fun x hx => ?_, nodup_app a2 b2 (fun x hx hx' =>
      hn2.2.2 x (a3 x hx) x (b3 x hx') rfl), fun x hx => ?_, fun ev hev => ?_⟩
    · exact List.mem_append.2 ((List.mem_append.1 hx).imp (a1 x) (b1 x))
    · exact List.mem_append.2 ((List.mem_append.1 hx).imp (a3 x) (b3 x))
    · rcases List.mem_append.1 hev with hev | hev
      · obtain ⟨x, hx, rfl, hx'⟩ := a4 ev hev
        exact ⟨x, List.mem_append_left _ hx, rfl, fun h => (List.mem_append.1 h).elim hx'
          (fun h => hn2.2.2 x hx x (b3 x h) rfl)⟩
      · obtain ⟨x, hx, rfl, hx'⟩ := b4 ev hev
        exact ⟨x, List.mem_append_right _ hx, rfl, fun h => (List.mem_append.1 h).elim
          (fun h => hn2.2.2 x (a3 x h) x hx rfl) hx'⟩
  | unit key st a n iha ihb =>
    intro o vis h
    have hn2 := List.nodup_append.1 h
    obtain ⟨b1, b2, b3, b4⟩ := ihb o vis hn2.2.1
    -- a unit that stays, in any state in which its content is in the document as before
    have stay : ∀ st', (st' != .held) = (st != .held) →
        (∀ x ∈ items o vis (.unit key st' (endL xs a).2 (endL xs n).2), x ∈ items o vis (.unit key st a n)) ∧
        (els (.unit key st' (endL xs a).2 (endL xs n).2)).Nodup ∧
        (∀ e ∈ els (.unit key st' (endL xs a).2 (endL xs n).2), e ∈ els (.unit key st a n)) ∧
        ∀ ev ∈ (endL xs a).1 ++ (endL xs n).1, ∃ e ∈ els (.unit key st a n), ev = .gone e ∧
          e ∉ els (.unit key st' (endL xs a).2 (endL xs n).2) := by
      intro st' hst'
      obtain ⟨a1, a2, a3, a4⟩ := iha o (vis && st != .held) hn2.1
      refine ⟨fun x hx => ?_, nodup_app a2 b2 (fun x hx hx' =>
        hn2.2.2 x (a3 x hx) x (b3 x hx') rfl), fun x hx => ?_, fun ev hev => ?_⟩
      · simp only [items, hst'] at hx
        exact List.mem_append.2 ((List.mem_append.1 hx).imp (a1 x) (b1 x))
      · exact List.mem_append.2 ((List.mem_append.1 hx).imp (a3 x) (b3 x))
      · rcases List.mem_append.1 hev with hev | hev
        · obtain ⟨x, hx, rfl, hx'⟩ := a4 ev hev
          exact ⟨x, List.mem_append_left _ hx, rfl, fun h => (List.mem_append.1 h).elim hx'
            (fun h => hn2.2.2 x hx x (b3 x h) rfl)⟩
        · obtain ⟨x, hx, rfl, hx'⟩ := b4 ev hev
          exact ⟨x, List.mem_append_right _ hx, rfl, fun h => (List.mem_append.1 h).elim
            (fun h => hn2.2.2 x (a3 x h) x hx rfl) hx'⟩
    cases st with
    | on => exact stay .on rfl
    | held => exact stay .held rfl
    | leaving ts =>
      by_cases ht : ts.filter (fun x => !xs.contains x) = []
      · simp only [endL, ite_eq_left ht]
        refine ⟨fun x hx => List.mem_append_right _ (b1 x hx), b2,
          fun e he => List.mem_append_right _ (b3 e he), fun ev hev => ?_⟩
        rcases List.mem_append.1 hev with hev | hev
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hev
          exact ⟨x, List.mem_append_left _ hx, rfl, fun h => hn2.2.2 x hx x (b3 x h) rfl⟩
        · obtain ⟨x, hx, rfl, hx'⟩ := b4 ev hev
          exact ⟨x, List.mem_append_right _ hx, rfl, hx'⟩
      · simp only [endL, ite_eq_right ht]
        exact stay (.leaving _) rfl

theorem endL_blk {S : St} (xs : List (Nat × Nat)) {n : N} (h : BOK S n) : BOK S (endL xs n).2 := by
  induction n with
  | nil => trivial
  | el e r w a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | slot k b us n iha ihb => exact ⟨h.1, iha h.2.1, ihb h.2.2⟩
  | unit key st a n iha ihb =>
    cases st with
    | leaving ts =>
      by_cases ht : ts.filter (fun x => !xs.contains x) = []
      · simp only [endL, ite_eq_left ht]; exact ihb h.2
      · simp only [endL, ite_eq_right ht]; exact ⟨iha h.1, ihb h.2⟩
    | _ => exact ⟨iha h.1, ihb h.2⟩

/-! ## Reachable states -/

/-- The invariant of the client. -/
structure WInv (W : World) : Prop where
  inv : SInv W.S
  nodup : (els W.tree).Nodup
  lt : ∀ e ∈ els W.tree, e < W.S.nE
  ok : ∀ x ∈ items none true W.tree, OK W.S.hist false x
  blk : BOK W.S W.tree
  gone : ∀ e, .gone e ∈ W.S.hist → e ∉ els W.tree
  ie : W.S.ie = true

/-- The start of an operation. -/
theorem WInv.op {W : World} (h : WInv W) (env : List (Nat × Val)) :
    Pre none true (St.emit { W.S with env := env } [.op]) W.tree := by
  refine ⟨SInv.emit (S := { W.S with env := env }) ⟨h.inv.1, h.inv.2, h.inv.3, h.inv.4⟩ (by simp [about]),
    h.nodup, h.lt, fun x hx => (h.ok x hx).close, ?_⟩
  exact BOK.mono (S := W.S) (S' := St.emit { W.S with env := env } [.op]) (fun _ h => h) h.blk

/-- A flush keeps the invariant, and is the update `upd` of the content after the event `op`. -/
theorem flush_post {W : World} (P : T) (h : WInv W) (ws : List (Nat × Val)) :
    Post none true (els W.tree) (St.emit { W.S with env := ws ++ W.S.env } [.op])
      ((flush P W ws).S, (flush P W ws).tree) :=
  upd_ok P _ [] none true W.tree (h.op _)

theorem WInv.flush {W : World} (P : T) (h : WInv W) (ws : List (Nat × Val)) : WInv (flush P W ws) := by
  have hp := flush_post P h ws
  refine ⟨hp.inv, hp.nodup, fun e he => ?_, hp.ok, hp.blk, fun e he => ?_, hp.ext.ie.trans h.ie⟩
  · rcases hp.sub e he with h1 | h1
    · exact Nat.lt_of_lt_of_le (h.lt e h1) hp.ext.nE
    · exact h1.2
  · obtain ⟨l, hl, hl'⟩ := hp.ext.evs
    rw [show (Pkg13Transitions08.flush P W ws).S.hist = _ from hl] at he
    rcases List.mem_append.1 he with he | he
    · intro hin
      rcases List.mem_append.1 he with he | he
      · rcases hp.sub e hin with h1 | h1
        · exact h.gone e he h1
        · exact absurd h1.1 (Nat.not_le.2 (h.inv.bd _ he e rfl))
      · simp at he
    · exact hp.gone l hl e he

theorem WInv.ends {W : World} (h : WInv W) (xs : List (Nat × Nat)) : WInv (ends W xs) := by
  obtain ⟨h1, h2, h3, h4⟩ := endL_ok xs W.tree none true h.nodup
  have hp := h.op W.S.env
  have hE : (Pkg13Transitions08.ends W xs).S = (St.emit { W.S with env := W.S.env } [.op]).emit (endL xs W.tree).1 := by
    simp [Pkg13Transitions08.ends, St.emit]
  have hev : ∀ ev ∈ (endL xs W.tree).1, ev ≠ .op ∧ (∀ b, ev ≠ .ran b) ∧ (∀ e ie, ev ≠ .create e ie) ∧
      ∀ e, about ev e → e ∈ els W.tree := by
    intro ev hev
    obtain ⟨x, hx, rfl, _⟩ := h4 ev hev
    exact ⟨by simp, by simp, by simp, fun e he => (show x = e from he) ▸ hx⟩
  obtain ⟨_, hI⟩ := emit_about hp.inv hp.lt hev
  refine ⟨hE ▸ hI, h2, fun e he => h.lt e (h3 e he), fun x hx => ?_, ?_, fun e he hin => ?_, h.ie⟩
  · rw [hE]
    refine ((hp.ok x (h1 x hx)).ext (fun ev hev' => ⟨(hev ev hev').1, fun _ hm => ?_⟩)).open
    obtain ⟨y, _, rfl, _⟩ := h4 ev hev'
    exact hm
  · rw [hE]; exact (endL_blk xs hp.blk).emit _
  · rcases List.mem_append.1 he with he | he
    · exact h.gone e he (h3 e hin)
    · rcases List.mem_cons.1 he with he | he
      · simp at he
      · obtain ⟨x, _, hx, hx'⟩ := h4 _ he
        simp only [Ev.gone.injEq] at hx
        exact hx' (hx ▸ hin)

/-- The initial state. -/
def init (env : List (Nat × Val)) (intro : Bool) : St := ⟨env, intro, 0, 0, [], []⟩

theorem init_inv (env : List (Nat × Val)) (intro : Bool) : SInv (init env intro) :=
  ⟨by simp [init], by simp [init], by simp [init], by simp [init]⟩

/-- `mount` and `hydrate` create the content with IntrosEnabled as the option says. -/
theorem start_inst (P : T) (env : List (Nat × Val)) (intro : Bool) :
    InstOK none (init env intro) (inst (init env intro) [] none P) :=
  inst_ok P _ _ _ (init_inv env intro)

theorem start_eq (P : T) (env : List (Nat × Val)) (intro : Bool) :
    start P env intro = ⟨St.emit { (inst (init env intro) [] none P).1 with ie := true }
      (playEvs (inst (init env intro) [] none P).2), shown (inst (init env intro) [] none P).2⟩ := rfl

theorem start_inv (P : T) (env : List (Nat × Val)) (intro : Bool) : WInv (start P env intro) := by
  have h := (Post.withIe (S := { init env intro with ie := true }) (ie := intro)
    (start_inst P env intro).post).play
  rw [start_eq]
  refine ⟨h.inv, h.nodup, fun e he => ?_, h.ok, h.blk, fun e he => ?_, rfl⟩
  · exact ((h.sub e he).resolve_left (by simp)).2
  · exact h.gone _ (by simp [init]) e he

theorem Run.inv {P : T} {W W' : World} (h : Run P W W') (hW : WInv W) : WInv W' := by
  induction h with
  | refl => exact hW
  | flush ws _ ih => exact ih.flush P ws
  | ends xs _ ih => exact ih.ends xs

/-- Every reachable state has the invariant. -/
theorem Reach.inv {P : T} {W : World} (h : Reach P W) : WInv W := by
  obtain ⟨env, intro, h⟩ := h
  exact h.inv (start_inv P env intro)

theorem Reach.flush {P : T} {W : World} (h : Reach P W) (ws : List (Nat × Val)) :
    Reach P (flush P W ws) := by
  obtain ⟨env, intro, h⟩ := h
  exact ⟨env, intro, .flush ws h⟩

theorem Reach.ends {P : T} {W : World} (h : Reach P W) (xs : List (Nat × Nat)) :
    Reach P (ends W xs) := by
  obtain ⟨env, intro, h⟩ := h
  exact ⟨env, intro, .ends xs h⟩

end SvelteRender.Pkg13Transitions08
