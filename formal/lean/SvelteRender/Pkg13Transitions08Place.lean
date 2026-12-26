/-
  Annex D.6 (SvelteRender), package 13-transitions-08: places in the content (`Place`), and what an
  update does at a place: the units that a construct removes and the units that it adds
  (sec-transition-scopes), with the events of the rest of the update kept apart.
-/
import SvelteRender.Pkg13Transitions08Reach

namespace SvelteRender.Pkg13Transitions08

open MotionU (Val UDir truthy schedulesIntro)

/-! ## Units -/

/-- The content is a list of units. -/
def Chain : N → Prop
  | .nil => True
  | .unit _ _ _ n => Chain n
  | _ => False

theorem mem_units_append {a m : N} (ha : Chain a) {u : Val × USt × N} :
    u ∈ units (append a m) ↔ u ∈ units a ∨ u ∈ units m := by
  induction a with
  | nil => simp [append, units]
  | unit key st a n _ ih =>
    simp only [append, units, List.mem_cons, ih ha, or_assoc]
  | _ => exact absurd ha (by simp [Chain])

theorem chain_append {a m : N} (ha : Chain a) (hm : Chain m) : Chain (append a m) := by
  induction a with
  | nil => exact hm
  | unit key st a n _ ih => exact ih ha
  | _ => exact absurd ha (by simp [Chain])

theorem chain_updUnits (f : St → Val → Bool → N → St × N) (k : Kind) (val : Val) (vis now : Bool) :
    ∀ (us : N) (S : St), Chain (updUnits f k val vis now S us).2 := by
  intro us
  induction us with
  | unit key st a n _ ih =>
    intro S
    by_cases hw : key ∈ k.wants val
    · by_cases hh : st = .held
      · subst hh
        cases hk : k.hides val key with
        | true => rw [updUnits_wait f k val vis now hw hk]; exact ih _
        | false => rw [updUnits_show f k val vis now hw hk]; exact ih _
      · rw [updUnits_keep f k val vis now hw hh]; exact ih _
    · by_cases hl : ∃ ts, st = .leaving ts
      · obtain ⟨ts, rfl⟩ := hl
        rw [updUnits_leaving f k val vis now hw]; exact ih _
      · have hl : ∀ ts, st ≠ .leaving ts := fun ts h => hl ⟨ts, h⟩
        by_cases hr : removal vis now st a = []
        · rw [updUnits_drop f k val vis now hw hl hr]; exact ih _
        · rw [updUnits_pause f k val vis now hw hl hr]; exact ih _
  | _ => intro S; unfold updUnits; trivial

/-- The units are updated one after the other. -/
theorem updUnits_cons (f : St → Val → Bool → N → St × N) (k : Kind) (val : Val) (vis now : Bool)
    (S : St) (key : Val) (st : USt) (a n : N) :
    updUnits f k val vis now S (.unit key st a n) =
      ((updUnits f k val vis now (updUnits f k val vis now S (.unit key st a .nil)).1 n).1,
        append (updUnits f k val vis now S (.unit key st a .nil)).2
          (updUnits f k val vis now (updUnits f k val vis now S (.unit key st a .nil)).1 n).2) := by
  by_cases hw : key ∈ k.wants val
  · by_cases hh : st = .held
    · subst hh
      cases hk : k.hides val key with
      | true => simp only [updUnits_wait f k val vis now hw hk]; simp [updUnits, append]
      | false => simp only [updUnits_show f k val vis now hw hk]; simp [updUnits, append]
    · simp only [updUnits_keep f k val vis now hw hh]; simp [updUnits, append]
  · by_cases hl : ∃ ts, st = .leaving ts
    · obtain ⟨ts, rfl⟩ := hl
      simp only [updUnits_leaving f k val vis now hw]; simp [updUnits, append]
    · have hl : ∀ ts, st ≠ .leaving ts := fun ts h => hl ⟨ts, h⟩
      by_cases hr : removal vis now st a = []
      · simp only [updUnits_drop f k val vis now hw hl hr]; simp [updUnits, append]
      · simp only [updUnits_pause f k val vis now hw hl hr]; simp [updUnits, append]

/-- The elements of `n` that are not in `x`. -/
def out (n x : N) : List Nat := (els n).filter (fun e => !(els x).contains e)

theorem mem_out {n x : N} {e : Nat} : e ∈ out n x ↔ e ∈ els n ∧ e ∉ els x := by simp [out]

theorem els_unit_sub {us : N} {u : Val × USt × N} (h : u ∈ units us) : ∀ e ∈ els u.2.2, e ∈ els us := by
  induction us with
  | unit key st a n _ ih =>
    intro e he
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_append_left _ he
    · exact List.mem_append_right _ (ih h e he)
  | _ => simp [units] at h

/-- The update of one unit in the update of all: the rest of the update is about other elements. -/
theorem updUnits_at {o : Option Nat} {f : St → Val → Bool → N → St × N} (k : Kind) (val : Val) (vis now : Bool)
    (hf : ∀ S key vis a, Pre o vis S a → Post o vis (els a) S (f S key vis a)) :
    ∀ (us : N) (S : St), Pre o vis S us → ∀ u ∈ units us,
      ∃ S1, Ext (out us u.2.2) S S1 ∧ Pre o vis S1 (.unit u.1 u.2.1 u.2.2 .nil) ∧
        Ext (out us u.2.2) (updUnits f k val vis now S1 (.unit u.1 u.2.1 u.2.2 .nil)).1
          (updUnits f k val vis now S us).1 ∧
        ∀ w ∈ units (updUnits f k val vis now S1 (.unit u.1 u.2.1 u.2.2 .nil)).2,
          w ∈ units (updUnits f k val vis now S us).2 := by
  intro us
  induction us with
  | unit key st a n _ ih =>
    intro S h u hu
    obtain ⟨ha, hn, hd⟩ := h.unit
    have hP : Pre o vis S (.unit key st a .nil) := by
      refine ⟨h.inv, by simpa [els] using ha.nodup, fun e he => ha.lt e (by simpa [els] using he),
        fun x hx => ha.ok x (by simpa [items] using hx), ⟨ha.blk, trivial⟩⟩
    have h1 := updUnits_ok k val vis now hf _ S hP
    have hn1 : Pre o vis (updUnits f k val vis now S (.unit key st a .nil)).1 n :=
      hn.step h1.ext h1.inv (fun e he he' => hd e (by simpa [els] using he') he)
    have h2 := updUnits_ok k val vis now hf _ _ hn1
    rw [updUnits_cons]
    rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨S, Ext.refl _ _, hP, h2.ext.weaken (fun e he => .inl (mem_out.2 ⟨?_, fun h => hd e h he⟩)), ?_⟩
      · exact List.mem_append_right _ he
      · intro w hw
        exact (mem_units_append (chain_updUnits _ _ _ _ _ _ _)).2 (.inl hw)
    · obtain ⟨S1, g1, g2, g3, g4⟩ := ih _ hn1 u hu
      have hsub := els_unit_sub hu
      refine ⟨S1, h1.ext.trans g1 (fun e he => .inl (mem_out.2 ⟨?_, fun h => hd e ?_ (hsub e h)⟩))
        (fun e he => .inl (mem_out.2 ⟨List.mem_append_right _ (mem_out.1 he).1, (mem_out.1 he).2⟩)), g2,
        g3.weaken (fun e he => .inl (mem_out.2 ⟨List.mem_append_right _ (mem_out.1 he).1, (mem_out.1 he).2⟩)),
        fun w hw => (mem_units_append (chain_updUnits _ _ _ _ _ _ _)).2 (.inr (g4 w hw))⟩
      · exact List.mem_append_left _ (by simpa [els] using he)
      · simpa [els] using he
  | _ => intro S h u hu; simp [units] at hu

/-! ## The content of the template -/

/-- The content has the elements of the template, and every construct has units with the content of their
    keys (sec-instantiatefragment). -/
def Fits : T → N → Prop
  | .nil, n => n = .nil
  | .el id dirs kt nt, .el _ r _ a b => r.id = id ∧ r.dirs = dirs ∧ Fits kt a ∧ Fits nt b
  | .slot k _ body nt, .slot k' _ us n => k' = k ∧ Chain us ∧ (∀ u ∈ units us, Fits (body u.1) u.2.2) ∧ Fits nt n
  | _, _ => False

/-- The content has, for the values of the variables, all the units that its constructs select
    (`Kind.wants`), and no other unit that is not being removed. -/
def Full (env : List (Nat × Val)) : T → N → Prop
  | .el _ _ kt nt, .el _ _ _ a b => Full env kt a ∧ Full env nt b
  | .slot k v body nt, .slot _ _ us n =>
    (∀ key ∈ k.wants (valOf env v), ∃ u ∈ units us, u.1 = key ∧ ∀ ts, u.2.1 ≠ .leaving ts) ∧
    (∀ u ∈ units us, (∀ ts, u.2.1 ≠ .leaving ts) → u.1 ∈ k.wants (valOf env v) ∧
      (u.2.1 = .held → k.hides (valOf env v) u.1 = true) ∧ Full env (body u.1) u.2.2) ∧ Full env nt n
  | _, _ => True

theorem Fits.shown {P : T} : ∀ {n : N}, Fits P n → Fits P (shown n) := by
  induction P with
  | nil => intro n h; obtain rfl := h; rfl
  | el id dirs kt nt ihk ihn =>
    intro n h
    cases n with
    | el e r w a b => exact ⟨h.1, h.2.1, ihk h.2.2.1, ihn h.2.2.2⟩
    | _ => exact h.elim
  | slot k v body nt ihb ihn =>
    intro n h
    cases n with
    | slot k' b us n =>
      refine ⟨h.1, ?_, ?_, ihn h.2.2.2⟩
      · have := h.2.1
        clear h
        induction us with
        | nil => trivial
        | unit key st a n _ ih => exact ih this
        | _ => exact absurd this (by simp [Chain])
      · have := h.2.2.1
        clear h
        induction us with
        | unit key st a n _ ih =>
          intro u hu
          rcases List.mem_cons.1 hu with rfl | hu
          · have h1 := this (key, st, a) List.mem_cons_self
            dsimp only at h1 ⊢
            split
            · exact h1
            · exact ihb _ h1
          · exact ih (fun u hu => this u (List.mem_cons_of_mem _ hu)) u hu
        | _ => simp [Pkg13Transitions08.shown, units]
    | _ => exact h.elim

theorem units_shown (us : N) : units (shown us) =
    (units us).map (fun u => (u.1, u.2.1, if u.2.1 = .held then u.2.2 else shown u.2.2)) := by
  induction us with
  | unit key st a n _ ih => simp [shown, units, ih]
  | _ => simp [shown, units]

theorem chain_shown {us : N} (h : Chain us) : Chain (shown us) := by
  induction us with
  | nil => trivial
  | unit key st a n _ ih => exact ih h
  | _ => exact absurd h (by simp [Chain])

theorem Full.shown {env : List (Nat × Val)} {P : T} : ∀ {n : N}, Full env P n → Full env P (shown n) := by
  induction P with
  | nil => intro n h; cases n <;> trivial
  | el id dirs kt nt ihk ihn =>
    intro n h
    cases n with
    | el e r w a b => exact ⟨ihk h.1, ihn h.2⟩
    | _ => trivial
  | slot k v body nt ihb ihn =>
    intro n h
    cases n with
    | slot k' b us n =>
      refine ⟨fun key hk => ?_, fun u hu hl => ?_, ihn h.2.2⟩
      · obtain ⟨u, hu, h1, h2⟩ := h.1 key hk
        rw [units_shown]
        exact ⟨_, List.mem_map_of_mem hu, h1, h2⟩
      · rw [units_shown] at hu
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
        obtain ⟨h1, h2, h3⟩ := h.2.1 w hw hl
        refine ⟨h1, h2, ?_⟩
        dsimp only
        split
        · exact h3
        · exact ihb _ h3
    | _ => trivial

/-- The units of the keys: each has the content that `f` creates in some state on the way, and the rest of
    the creation is about other elements. -/
theorem units_instKeys {o : Option Nat} {f : St → Val → St × N} (hides : Val → Bool)
    (hf : ∀ S key, SInv S → InstOK o S (f S key)) : ∀ (ks : List Val) (S : St), SInv S →
    Chain (instKeys f hides S ks).2 ∧
    (∀ key ∈ ks, ∃ u ∈ units (instKeys f hides S ks).2, u.1 = key) ∧
    ∀ u ∈ units (instKeys f hides S ks).2, u.1 ∈ ks ∧ u.2.1 = (if hides u.1 then .held else .on) ∧
      ∃ S1, SInv S1 ∧ Ext [] S S1 ∧ u.2.2 = (f S1 u.1).2 ∧ Ext [] (f S1 u.1).1 (instKeys f hides S ks).1 := by
  intro ks
  induction ks with
  | nil => intro S _; exact ⟨trivial, by simp, by simp [instKeys, units]⟩
  | cons key ks ih =>
    intro S hS
    have hA := hf S key hS
    have hB := instKeys_ok hides hf ks _ hA.inv
    obtain ⟨h1, h2, h3⟩ := ih (f S key).1 hA.inv
    refine ⟨h1, fun x hx => ?_, fun u hu => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨u, hu, h⟩ := h2 x hx
        exact ⟨u, List.mem_cons_of_mem _ hu, h⟩
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨List.mem_cons_self, rfl, S, hS, Ext.refl _ _, rfl, hB.ext⟩
      · obtain ⟨h4, h5, S1, h6, h7, h8, h9⟩ := h3 u hu
        exact ⟨List.mem_cons_of_mem _ h4, h5, S1, h6, ext_nil_trans hA.ext h7, h8, h9⟩

theorem unit_state (b : Bool) (ts : List (Nat × Nat)) : (if b then USt.held else USt.on) ≠ .leaving ts := by
  cases b <;> simp

theorem inst_env (P : T) (S : St) (path : List Nat) (o : Option Nat) (h : SInv S) :
    (inst S path o P).1.env = S.env := (inst_ok P S path o h).ext.env

/-- New content is that of the template, for the values of the variables. -/
theorem inst_full (P : T) : ∀ (S : St) (path : List Nat) (o : Option Nat), SInv S →
    Fits P (inst S path o P).2 ∧ Full S.env P (inst S path o P).2 := by
  induction P with
  | nil => intro S path o h; exact ⟨rfl, trivial⟩
  | el id dirs kids next ihk ihn =>
    intro S path o hS
    -- the state after the creation of the element
    have h0 : ∃ S0 : St, S0 = { S with nE := S.nE + 1, hist := S.hist ++ [.create S.nE S.ie] } ∧ SInv S0 ∧
        S0.env = S.env := by
      have := (inst_ok (.el id dirs .nil .nil) S path o hS).inv
      exact ⟨_, rfl, this, rfl⟩
    obtain ⟨S0, hS0, hi, he⟩ := h0
    have hA := inst_ok kids S0 path o hi
    obtain ⟨a1, a2⟩ := ihk S0 path o hi
    obtain ⟨b1, b2⟩ := ihn (inst S0 path o kids).1 path o hA.inv
    rw [hA.ext.env, he] at b2
    rw [he] at a2
    simp only [inst, ← hS0]
    exact ⟨⟨rfl, rfl, a1, b1⟩, a2, b2⟩
  | slot k v body next ihb ihn =>
    intro S path o hS
    have hf : ∀ S' key, SInv S' → InstOK (inner k (blockNo k S) o) S'
        (inst S' (ext k path key) (inner k (blockNo k S) o) (body key)) := fun S' key h => inst_ok _ _ _ _ h
    have hU := instKeys_ok (k.hides (valOf S.env v)) hf (k.wants (valOf S.env v)) _ (inv_enter hS k)
    obtain ⟨u1, u2, u3⟩ := units_instKeys (k.hides (valOf S.env v)) hf (k.wants (valOf S.env v)) _ (inv_enter hS k)
    obtain ⟨b1, b2⟩ := ihn _ path o hU.leave.inv
    have hee : (S.enter k).env = S.env := (ext_enter S k).env
    rw [show _ = S.env from hU.leave.ext.env] at b2
    simp only [inst]
    refine ⟨⟨rfl, u1, fun u hu => ?_, b1⟩, fun key hk => ?_, fun u hu _ => ?_, b2⟩
    · obtain ⟨_, _, S1, h1, _, h3, _⟩ := u3 u hu
      rw [h3]; exact (ihb _ S1 _ _ h1).1
    · obtain ⟨u, hu, h⟩ := u2 key hk
      refine ⟨u, hu, h, fun ts => ?_⟩
      rw [(u3 u hu).2.1]; exact unit_state _ ts
    · obtain ⟨h0, h1, S1, h2, h3, h4, _⟩ := u3 u hu
      refine ⟨h0, fun hh => ?_, ?_⟩
      · rw [h1] at hh
        cases hc : k.hides (valOf S.env v) u.1 with
        | true => rfl
        | false => rw [hc] at hh; simp at hh
      · rw [h4]
        have := (ihb u.1 S1 (ext k path u.1) (inner k (blockNo k S) o) h2).2
        rwa [h3.env, hee] at this

/-! ## Updates and the template -/

theorem Pre.resumeSt {o : Option Nat} {vis : Bool} {S : St} {st : USt} {a : N} (h : Pre o vis S a) :
    Pre o vis (S.resume vis st a) a ∧ Ext (els a) S (S.resume vis st a) := by
  unfold St.resume
  split
  · cases vis with
    | false => exact ⟨h, Ext.refl _ _⟩
    | true => exact h.resume
  · exact ⟨h, Ext.refl _ _⟩

/-- The units after an update: a selected unit has the updated content of a unit with its key, and is in
    the document or waits; the others are being removed and have their content. -/
theorem units_updUnits {o : Option Nat} {f : St → Val → Bool → N → St × N} (k : Kind) (val : Val) (vis now : Bool)
    (hf : ∀ S key vis a, Pre o vis S a → Post o vis (els a) S (f S key vis a)) (env : List (Nat × Val))
    (Q : Val → N → Prop) (hQ : ∀ {key a}, Q key a → Q key (shown a)) :
    ∀ (us : N) (S : St), Pre o vis S us → S.env = env →
    (∀ u ∈ units us, ∀ S vis, Pre o vis S u.2.2 → S.env = env → Q u.1 (f S u.1 vis u.2.2).2) →
    (∀ w ∈ units (updUnits f k val vis now S us).2,
      (w.1 ∈ k.wants val ∧ Q w.1 w.2.2 ∧ (∀ ts, w.2.1 ≠ .leaving ts) ∧
        (w.2.1 = .held → k.hides val w.1 = true)) ∨
      (w.1 ∉ k.wants val ∧ (∃ ts, w.2.1 = .leaving ts) ∧ ∃ u ∈ units us, u.1 = w.1 ∧ u.2.2 = w.2.2)) ∧
    ∀ u ∈ units us, u.1 ∈ k.wants val →
      ∃ w ∈ units (updUnits f k val vis now S us).2, w.1 = u.1 ∧ ∀ ts, w.2.1 ≠ .leaving ts := by
  intro us
  induction us with
  | unit key st a n _ ih =>
    intro S h hS hfQ
    obtain ⟨ha, hn, hd⟩ := h.unit
    have hrec : ∀ {S'}, Ext (els a) S S' → SInv S' → _ := fun h1 h2 =>
      ih _ (hn.step h1 h2 (fun e he he' => hd e he' he)) (h1.env.trans hS)
        (fun u hu => hfQ u (List.mem_cons_of_mem _ hu))
    have hfa := hfQ (key, st, a) List.mem_cons_self
    -- a unit that is selected, and the next ones
    have keep : ∀ {S'} st' a', Ext (els a) S S' → SInv S' → key ∈ k.wants val → Q key a' →
        (st' = .on ∨ (st' = .held ∧ k.hides val key = true)) →
        (∀ w ∈ units (.unit key st' a' (updUnits f k val vis now S' n).2),
          (w.1 ∈ k.wants val ∧ Q w.1 w.2.2 ∧ (∀ ts, w.2.1 ≠ .leaving ts) ∧
            (w.2.1 = .held → k.hides val w.1 = true)) ∨
          (w.1 ∉ k.wants val ∧ (∃ ts, w.2.1 = .leaving ts) ∧
            ∃ u ∈ units (.unit key st a n), u.1 = w.1 ∧ u.2.2 = w.2.2)) ∧
        ∀ u ∈ units (.unit key st a n), u.1 ∈ k.wants val →
          ∃ w ∈ units (.unit key st' a' (updUnits f k val vis now S' n).2), w.1 = u.1 ∧
            ∀ ts, w.2.1 ≠ .leaving ts := by
      intro S' st' a' h1 h2 hw hq hst
      obtain ⟨r1, r2⟩ := hrec h1 h2
      have hnl : ∀ ts, st' ≠ .leaving ts := fun ts => by rcases hst with rfl | ⟨rfl, _⟩ <;> simp
      refine ⟨fun w hw' => ?_, fun u hu hu' => ?_⟩
      · rcases List.mem_cons.1 hw' with rfl | hw'
        · exact .inl ⟨hw, hq, hnl, fun hh => by rcases hst with rfl | ⟨_, h⟩; simp at hh; exact h⟩
        · exact (r1 w hw').imp id (fun ⟨h1, h2, u, hu, h3⟩ => ⟨h1, h2, u, List.mem_cons_of_mem _ hu, h3⟩)
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨_, List.mem_cons_self, rfl, hnl⟩
        · obtain ⟨w, hw, h⟩ := r2 u hu hu'
          exact ⟨w, List.mem_cons_of_mem _ hw, h⟩
    -- a unit that is not selected stays while it is being removed
    have pause : ∀ {S'} ts, Ext (els a) S S' → SInv S' → key ∉ k.wants val →
        (∀ w ∈ units (.unit key (.leaving ts) a (updUnits f k val vis now S' n).2),
          (w.1 ∈ k.wants val ∧ Q w.1 w.2.2 ∧ (∀ ts, w.2.1 ≠ .leaving ts) ∧
            (w.2.1 = .held → k.hides val w.1 = true)) ∨
          (w.1 ∉ k.wants val ∧ (∃ ts, w.2.1 = .leaving ts) ∧
            ∃ u ∈ units (.unit key st a n), u.1 = w.1 ∧ u.2.2 = w.2.2)) ∧
        ∀ u ∈ units (.unit key st a n), u.1 ∈ k.wants val →
          ∃ w ∈ units (.unit key (.leaving ts) a (updUnits f k val vis now S' n).2), w.1 = u.1 ∧
            ∀ ts, w.2.1 ≠ .leaving ts := by
      intro S' ts h1 h2 hw
      obtain ⟨r1, r2⟩ := hrec h1 h2
      refine ⟨fun w hw' => ?_, fun u hu hu' => ?_⟩
      · rcases List.mem_cons.1 hw' with rfl | hw'
        · exact .inr ⟨hw, ⟨ts, rfl⟩, _, List.mem_cons_self, rfl, rfl⟩
        · exact (r1 w hw').imp id (fun ⟨h1, h2, u, hu, h3⟩ => ⟨h1, h2, u, List.mem_cons_of_mem _ hu, h3⟩)
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact absurd hu' hw
        · obtain ⟨w, hw, h⟩ := r2 u hu hu'
          exact ⟨w, List.mem_cons_of_mem _ hw, h⟩
    by_cases hw : key ∈ k.wants val
    · by_cases hh : st = .held
      · subst hh
        have ha' : Pre o false S a := by simpa using ha
        have hA := hf S key false a ha'
        have hq := hfa S false ha' hS
        cases hk : k.hides val key with
        | true =>
          rw [updUnits_wait f k val vis now hw hk]
          exact keep .held _ hA.ext hA.inv hw hq (.inr ⟨rfl, hk⟩)
        | false =>
          rw [updUnits_show f k val vis now hw hk]
          cases vis with
          | false => exact keep .on _ hA.ext hA.inv hw hq (.inl rfl)
          | true => exact keep .on _ hA.play.ext hA.play.inv hw (hQ hq) (.inl rfl)
      · rw [updUnits_keep f k val vis now hw hh]
        rw [show (st != .held) = true by simpa using hh, Bool.and_true] at ha
        obtain ⟨h1, h2⟩ := ha.resumeSt (st := st)
        have hA := hf _ key vis a h1
        exact keep .on _ (h2.trans hA.ext (fun _ h => .inl h) (fun _ h => .inl h)) hA.inv hw
          (hfa _ vis h1 (h2.env.trans hS)) (.inl rfl)
    · by_cases hl : ∃ ts, st = .leaving ts
      · obtain ⟨ts, rfl⟩ := hl
        rw [updUnits_leaving f k val vis now hw]
        exact pause ts (Ext.refl _ _) h.inv hw
      · have hl : ∀ ts, st ≠ .leaving ts := fun ts h => hl ⟨ts, h⟩
        by_cases hr : removal vis now st a = []
        · rw [updUnits_drop f k val vis now hw hl hr]
          obtain ⟨hE, hI⟩ := emit_about h.inv ha.lt (gone_evs (els a))
          obtain ⟨r1, r2⟩ := hrec hE hI
          refine ⟨fun w hw' => (r1 w hw').imp id
            (fun ⟨h1, h2, u, hu, h3⟩ => ⟨h1, h2, u, List.mem_cons_of_mem _ hu, h3⟩), fun u hu hu' => ?_⟩
          rcases List.mem_cons.1 hu with rfl | hu
          · exact absurd hu' hw
          · exact r2 u hu hu'
        · rw [updUnits_pause f k val vis now hw hl hr]
          obtain ⟨hE, hI⟩ := emit_about h.inv ha.lt (outro_evs (A := els a) (ts := removal vis now st a)
            (fun x hx => (removal_mem hx).1))
          exact pause _ hE hI hw
  | _ =>
    intro S _ _ _
    unfold updUnits
    exact ⟨by simp [units], by simp [units]⟩

/-- An update gives the content of the template for the values of the variables. -/
theorem upd_full (P : T) : ∀ (S : St) (path : List Nat) (o : Option Nat) (vis : Bool) (n : N), Pre o vis S n →
    Fits P n → Fits P (upd S path o vis P n).2 ∧ Full S.env P (upd S path o vis P n).2 := by
  induction P with
  | nil => intro S path o vis n _ h; obtain rfl := h; exact ⟨rfl, trivial⟩
  | el id dirs kt nt ihk ihn =>
    intro S path o vis n hP h
    cases n with
    | el e r w a b =>
      obtain ⟨hPa, hPb, hd⟩ : Pre o vis S a ∧ Pre o vis S b ∧ ∀ x ∈ els a, x ∉ els b := by
        have hn2 := List.nodup_append.1 (List.nodup_cons.1 hP.nodup).2
        exact ⟨⟨hP.inv, hn2.1, fun x hx => hP.lt x (by simp [els, hx]),
          fun x hx => hP.ok x (by simp [items, hx]), hP.blk.1⟩, ⟨hP.inv, hn2.2.1,
          fun x hx => hP.lt x (by simp [els, hx]), fun x hx => hP.ok x (by simp [items, hx]), hP.blk.2⟩,
          fun x hx hx' => hn2.2.2 x hx x hx' rfl⟩
      have hA := upd_ok kt S path o vis a hPa
      obtain ⟨a1, a2⟩ := ihk S path o vis a hPa h.2.2.1
      obtain ⟨b1, b2⟩ := ihn _ path o vis b (hPb.step hA.ext hA.inv (fun x hx hx' => hd x hx' hx)) h.2.2.2
      rw [hA.ext.env] at b2
      exact ⟨⟨h.1, h.2.1, a1, b1⟩, a2, b2⟩
    | _ => exact h.elim
  | slot k v body nt ihb ihn =>
    intro S path o vis n hP h
    cases n with
    | slot k' b us n =>
      obtain ⟨rfl, hc, hfu, hfn⟩ := h
      rw [upd_slot]
      dsimp only
      have hPu := hP.slot_units
      have hPn := hP.slot_next
      have hd : ∀ x ∈ els us, x ∉ els n := fun x hx hx' => (List.nodup_append.1 hP.nodup).2.2 x hx x hx' rfl
      have hV := units_ok path vis k' b (valOf S.env v) (body := body) (fun key S path o vis n => upd_ok (body key) S path o vis n) hPu
      have hf : ∀ S' key vis' a, Pre (inner k' b o) vis' S' a → Post (inner k' b o) vis' (els a) S'
          (upd S' (ext k' path key) (inner k' b o) vis' (body key) a) :=
        fun S' key vis' a h => upd_ok (body key) S' _ _ vis' a h
      have hU := updUnits_ok k' (valOf S.env v) vis (atOnce k' (valOf S.env v)) hf us S hPu
      obtain ⟨u1, u2⟩ := units_updUnits k' (valOf S.env v) vis (atOnce k' (valOf S.env v)) hf S.env
        (fun key a => Fits (body key) a ∧ Full S.env (body key) a) (fun h => ⟨h.1.shown, h.2.shown⟩) us S hPu rfl
        (fun u hu S' vis' h1 h2 => by
          have := ihb u.1 S' (ext k' path u.1) (inner k' b o) vis' u.2.2 h1 (hfu u hu)
          rwa [h2] at this)
      -- the new units
      have hcU : Chain (oldUnits S path (inner k' b o) vis k' (valOf S.env v) body us).2 := chain_updUnits _ _ _ _ _ _ _
      have hg : ∀ S' key, SInv S' → InstOK (inner k' b o) S' (inst S' (ext k' path key) (inner k' b o) (body key)) :=
        fun S' key h => inst_ok _ _ _ _ h
      have hUi : SInv { (oldUnits S path (inner k' b o) vis k' (valOf S.env v) body us).1 with
          ie := (oldUnits S path (inner k' b o) vis k' (valOf S.env v) body us).1.ie && !quiet k' b (valOf S.env v) us } :=
        hU.inv.withIe _
      obtain ⟨c1, c2, c3⟩ := units_instKeys (k'.hides (valOf S.env v)) hg (missing k' (valOf S.env v) us) _ hUi
      have hB := ihn _ path o vis n (hPn.step hV.ext hV.inv (fun x hx hx' => hd x hx' hx)) hfn
      rw [show _ = S.env from hV.ext.env] at hB
      have hnew : Chain (newUnits (oldUnits S path (inner k' b o) vis k' (valOf S.env v) body us) path
          (inner k' b o) vis k' b (valOf S.env v) body us).2 ∧
          (∀ key ∈ missing k' (valOf S.env v) us, ∃ u ∈ units (newUnits (oldUnits S path (inner k' b o) vis k'
            (valOf S.env v) body us) path (inner k' b o) vis k' b (valOf S.env v) body us).2,
            u.1 = key ∧ ∀ ts, u.2.1 ≠ .leaving ts) ∧
          ∀ u ∈ units (newUnits (oldUnits S path (inner k' b o) vis k' (valOf S.env v) body us) path
            (inner k' b o) vis k' b (valOf S.env v) body us).2, u.1 ∈ missing k' (valOf S.env v) us ∧
            (u.2.1 = .held → k'.hides (valOf S.env v) u.1 = true) ∧ Fits (body u.1) u.2.2 ∧
            Full S.env (body u.1) u.2.2 := by
        have h3 : ∀ u ∈ units (instKeys (fun S' key => inst S' (ext k' path key) (inner k' b o) (body key))
            (k'.hides (valOf S.env v)) { (oldUnits S path (inner k' b o) vis k' (valOf S.env v) body us).1 with
              ie := (oldUnits S path (inner k' b o) vis k' (valOf S.env v) body us).1.ie &&
                !quiet k' b (valOf S.env v) us } (missing k' (valOf S.env v) us)).2,
            u.1 ∈ missing k' (valOf S.env v) us ∧ (u.2.1 = .held → k'.hides (valOf S.env v) u.1 = true) ∧
            Fits (body u.1) u.2.2 ∧ Full S.env (body u.1) u.2.2 := by
          intro u hu
          obtain ⟨g1, g2, S1, g3, g4, g5, _⟩ := c3 u hu
          obtain ⟨i1, i2⟩ := inst_full (body u.1) S1 (ext k' path u.1) (inner k' b o) g3
          rw [show S1.env = S.env from g4.env.trans hU.ext.env] at i2
          refine ⟨g1, fun hh => ?_, g5 ▸ i1, g5 ▸ i2⟩
          rw [g2] at hh
          cases hc : k'.hides (valOf S.env v) u.1 with
          | true => rfl
          | false => rw [hc] at hh; simp at hh
        unfold newUnits
        cases vis with
        | false =>
          refine ⟨c1, fun key hk => ?_, h3⟩
          obtain ⟨u, hu, h⟩ := c2 key hk
          exact ⟨u, hu, h, fun ts => by rw [(c3 u hu).2.1]; exact unit_state _ ts⟩
        | true =>
          simp only [ite_true, units_shown, List.mem_map]
          refine ⟨chain_shown c1, fun key hk => ?_, fun u hu => ?_⟩
          · obtain ⟨u, hu, h⟩ := c2 key hk
            exact ⟨_, ⟨u, hu, rfl⟩, h, fun ts => by dsimp only; rw [(c3 u hu).2.1]; exact unit_state _ ts⟩
          · obtain ⟨w, hw, rfl⟩ := hu
            obtain ⟨j1, j2, j3, j4⟩ := h3 w hw
            refine ⟨j1, j2, ?_⟩
            dsimp only
            split
            · exact ⟨j3, j4⟩
            · exact ⟨j3.shown, j4.shown⟩
      obtain ⟨n1, n2, n3⟩ := hnew
      refine ⟨⟨rfl, chain_append hcU n1, fun u hu => ?_, hB.1⟩, fun key hk => ?_, fun u hu hl => ?_, hB.2⟩
      · rcases (mem_units_append hcU).1 hu with hu | hu
        · rcases u1 u hu with h | ⟨_, _, w, hw, h1, h2⟩
          · exact h.2.1.1
          · rw [← h1, ← h2]; exact hfu w hw
        · exact (n3 u hu).2.2.1
      · by_cases hm : key ∈ missing k' (valOf S.env v) us
        · obtain ⟨u, hu, h⟩ := n2 key hm
          exact ⟨u, (mem_units_append hcU).2 (.inr hu), h⟩
        · have : ∃ u ∈ units us, u.1 = key := by
            simp only [missing, List.mem_filter, hk, true_and, Bool.not_eq_true', Bool.not_eq_false,
              List.contains_iff_mem, List.mem_map] at hm
            exact hm
          obtain ⟨u, hu, rfl⟩ := this
          obtain ⟨w, hw, h⟩ := u2 u hu hk
          exact ⟨w, (mem_units_append hcU).2 (.inl hw), h⟩
      · rcases (mem_units_append hcU).1 hu with hu | hu
        · rcases u1 u hu with h | ⟨_, ⟨ts, h⟩, _⟩
          · exact ⟨h.1, h.2.2.2, h.2.1.2⟩
          · exact absurd h (hl ts)
        · obtain ⟨j1, j2, _, j4⟩ := n3 u hu
          exact ⟨(List.mem_filter.1 j1).1, j2, j4⟩
    | _ => exact h.elim

end SvelteRender.Pkg13Transitions08
