/-
  Annex D.12 (SvelteElements), package "19-custom-elements-07": the invariants of the programs of
  `Pkg19CustomElements07.lean`.

  * `runP_eq`: a run of code, by its value, the signals that it reads and its events;
  * `setData_spec`: one call of SetCustomElementData, in the terms of the requirements (`Call.toProp`,
    `attrOf`) instead of the memos of the algorithm;
  * `runAll_spec`: the runs of the scheduled effects;
  * `Inv`, `inv_reach`: what holds in every state that a program reaches.
-/
import SvelteElements.Pkg19CustomElements07

namespace SvelteElements.Pkg19CustomElements07

open SvelteElements SvelteElements.CE SvelteElements.CE.Full
open SvelteReactivity (Sig)
open SvelteRender.Pkg12Events02 (HExpr startsWithOn POp)
open SvelteRender.Pkg12Events03 (ES EOp estep EReach AV)

set_option linter.unusedSectionVars false

variable {V U : Type}

/-! ## Code -/

/-- The value of code when the signals have the values `σ` and `$effect.tracking()` is `b`. -/
def Prog.val (σ : Sig → V) (b : Bool) : Prog V → V
  | .ret v => v
  | .get s k => (k (σ s)).val σ b
  | .tracking k => (k b).val σ b
  | .out _ k => k.val σ b

/-- The dependencies `l` with those that the code adds (sec-adddependency). -/
def Prog.reads (σ : Sig → V) (b : Bool) : Prog V → List Sig → List Sig
  | .ret _, l => l
  | .get s k, l => (k (σ s)).reads σ b (addDep s l)
  | .tracking k, l => (k b).reads σ b l
  | .out _ k, l => k.reads σ b l

/-- The events of the code. -/
def Prog.evs (w : Site) (σ : Sig → V) (b : Bool) : Prog V → List (Event V)
  | .ret _ => []
  | .get s k => (k (σ s)).evs w σ b
  | .tracking k => .track w b :: (k b).evs w σ b
  | .out u k => .out w u :: k.evs w σ b

theorem runP_eq (w : Site) : ∀ (p : Prog V) (S : St V U),
    runP w p S = (p.val S.σ S.active.isSome,
      { S with active := S.active.map (p.reads S.σ S.active.isSome),
               trace := S.trace ++ p.evs w S.σ S.active.isSome })
  | .ret v, S => by cases h : S.active <;> simp [runP, Prog.val, Prog.reads, Prog.evs, ← h]
  | .get s k, S => by
    rw [runP, runP_eq w (k (S.σ s))]
    cases h : S.active <;> simp [Prog.val, Prog.reads, Prog.evs]
  | .tracking k, S => by
    rw [runP, runP_eq w (k _)]
    simp [Prog.val, Prog.reads, Prog.evs]
  | .out u k, S => by
    rw [runP, runP_eq w k]
    simp [Prog.val, Prog.reads, Prog.evs]

theorem mem_addDep {s r : Sig} {l : List Sig} : r ∈ addDep s l ↔ r = s ∨ r ∈ l := by
  unfold addDep
  split
  · rename_i h
    simp only [List.contains_iff_mem] at h
    exact ⟨.inr, fun h' => h'.elim (fun e => e ▸ h) id⟩
  · simp [or_comm]

theorem reads_mono (σ : Sig → V) (b : Bool) : ∀ (p : Prog V) (l : List Sig), ∀ r ∈ l, r ∈ p.reads σ b l
  | .ret _, _, _, h => h
  | .get s k, _, r, h => reads_mono σ b (k (σ s)) _ r (mem_addDep.mpr (.inr h))
  | .tracking k, _, r, h => reads_mono σ b (k b) _ r h
  | .out _ k, _, r, h => reads_mono σ b k _ r h

/-- The value of code and what it reads depend only on the signals that it reads. -/
theorem prog_congr (σ τ : Sig → V) (b : Bool) : ∀ (p : Prog V) (l : List Sig),
    (∀ s ∈ p.reads τ b l, σ s = τ s) → p.val σ b = p.val τ b ∧ p.reads σ b l = p.reads τ b l
  | .ret _, _, _ => ⟨rfl, rfl⟩
  | .get s k, l, h => by
    have hs : σ s = τ s := h s (reads_mono τ b (k (τ s)) _ s (mem_addDep.mpr (.inl rfl)))
    have := prog_congr σ τ b (k (τ s)) (addDep s l) h
    simp only [Prog.val, Prog.reads, hs]
    exact this
  | .tracking k, l, h => prog_congr σ τ b (k b) l h
  | .out _ k, l, h => prog_congr σ τ b k l h

/-! ## One call of SetCustomElementData -/

/-- An event of the steps of SetCustomElementData for the attribute `n` of the element `x` after the
    call and the assignment: the setter runs, without an active reaction, or the attribute changes. -/
def Event.within (x : Nat) (n : String) : Event V → Prop
  | .recv y m _ => y = x ∧ m = n
  | .refused y m => y = x ∧ m = n
  | .attr y m _ => y = x ∧ m = n
  | .track w b => w = some (x, n) ∧ b = false
  | .out w _ => w = some (x, n)
  | _ => False

theorem evs_within (x : Nat) (n : String) (σ : Sig → V) :
    ∀ p : Prog V, ∀ e ∈ p.evs (some (x, n)) σ false, e.within x n
  | .ret _, e, h => by cases h
  | .get s k, e, h => evs_within x n σ (k (σ s)) e h
  | .tracking k, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl, rfl⟩
    · exact evs_within x n σ (k false) e h
  | .out _ k, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact evs_within x n σ k e h

/-- What a call does, in the terms of the requirements: with `toProp`, the assignment of the property, and
    no change of the attributes; otherwise the attribute becomes that of the value, if it was the one that the
    algorithm set last, and no property is assigned. `T` is the events after that of the call. -/
structure Act (W : World V) (x : Nat) (n : String) (v : V) (p : Bool) (el el' : El V U)
    (T : List (Event V)) : Prop where
  src : el'.src = el.src
  setters : el'.setterNames = el.setterNames
  prop : p = true → (∃ T', T = .assign x n v :: T' ∧ ∀ e ∈ T', e.within x n) ∧
    el'.attrs = el.attrs ∧ el'.last = el.last
  noProp : p = false → (∀ e ∈ T, e.within x n) ∧ el'.own = el.own ∧
    getAttr n el'.last = attrOf W.D v ∧ (∀ m, m ≠ n → getAttr m el'.last = getAttr m el.last) ∧
    (∀ k, k ≠ lower n → getAttr k el'.attrs = getAttr k el.attrs) ∧
    (getAttr (lower n) el.attrs = getAttr n el.last → getAttr (lower n) el'.attrs = attrOf W.D v)

theorem setterKeys_data (n : String) (v : V) : ∀ l : Layer V, (∀ f, getAttr n l ≠ some (.acc f)) →
    setterKeys (setAttr n (.data v) l) = setterKeys l
  | [], _ => rfl
  | (k, s) :: l, h => by
    unfold setAttr
    by_cases hk : k = n
    · subst hk
      cases s with
      | data w => simp [setterKeys]
      | acc f => exact absurd (by simp [getAttr]) (h f)
    · have := setterKeys_data n v l (fun f => by have := h f; simpa [getAttr, hk] using this)
      simp only [hk, ↓reduceIte]
      unfold setterKeys at this ⊢
      simp only [List.filterMap_cons, this]

theorem slot_own (W : World V) (el : El V U) (n : String) (s : Slot V) (h : getAttr n el.own = some s) :
    el.slot W n = some s := by simp [El.slot, h]

/-- Assigning an own data property where no accessor is found changes no setter. -/
theorem setterNames_data (W : World V) (el : El V U) (n : String) (v : V)
    (h : ∀ f, el.slot W n ≠ some (.acc f)) :
    ({ el with own := setAttr n (.data v) el.own } : El V U).setterNames = el.setterNames := by
  have := setterKeys_data n v el.own (fun f hf => h f (slot_own W el n _ hf))
  simp only [El.setterNames, List.flatMap_cons, this]

/-- The function update of `St.put`. -/
def upd (f : Nat → Option (El V U)) (x : Nat) (el : El V U) : Nat → Option (El V U) :=
  fun y => if y = x then some el else f y

theorem upd_upd (f : Nat → Option (El V U)) (x : Nat) (a b : El V U) : upd (upd f x a) x b = upd f x b := by
  funext y; unfold upd; split <;> rfl

theorem upd_same (f : Nat → Option (El V U)) (x : Nat) (a : El V U) : upd f x a x = some a := by simp [upd]

/-- The assignment, on an element that is in the page. -/
theorem assign_spec (W : World V) (S : St V U) (x : Nat) (el : El V U) (n : String) (v : V)
    (hx : S.els x = some el) (ha : S.active = none) :
    ∃ el' T, assign W S x el n v = { S with els := upd S.els x el', trace := S.trace ++ .assign x n v :: T } ∧
      (∀ e ∈ T, e.within x n) ∧ el'.src = el.src ∧ el'.setterNames = el.setterNames ∧
      el'.attrs = el.attrs ∧ el'.last = el.last := by
  have hs : upd S.els x el = S.els := by
    funext y; unfold upd; split
    · rename_i h; rw [h, hx]
    · rfl
  unfold assign
  simp only [St.log]
  split
  · rename_i f _
    refine ⟨el, .recv x n v :: (f v).evs (some (x, n)) S.σ false, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · rw [runP_eq, hs]; simp [ha]
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨rfl, rfl⟩
      · exact evs_within x n _ _ e he
  · exact ⟨el, [.refused x n], by rw [hs]; simp, by simp [Event.within], rfl, rfl, rfl, rfl⟩
  · rename_i h1 h2
    refine ⟨{ el with own := setAttr n (.data v) el.own }, [], rfl, by simp, rfl,
      setterNames_data W el n v ?_, rfl, rfl⟩
    intro f hf
    cases f with
    | none => exact h2 hf
    | some g => exact h1 g hf

/-- **One call of SetCustomElementData** (sec-setcustomelementdata): the event of the call, then what `Act`
    says for the choice that the requirements make (`Call.toProp`). The hypothesis on `seen` is part of the
    invariant: a key found defined is registered. -/
theorem setData_spec (W : World V) (S : St V U) (x : Nat) (n : String) (v : V) (el : El V U)
    (hx : S.els x = some el) (hseen : ∀ k ∈ S.seen, registered S.reg k = true) :
    ∃ el' T seen', setData W S x n v =
        { S with seen := seen', els := upd S.els x el',
                 trace := S.trace ++ .call x n v (registered S.reg el.src.key)
                   (el.setterNames.contains n) :: T } ∧
      (∀ k ∈ seen', registered S.reg k = true) ∧
      Act W x n v (Call.toProp W.D ⟨v, registered S.reg el.src.key, el.setterNames.contains n⟩) el el' T := by
  have hseen' : ∀ (a : DataAct V × DataMemo), a.2.seen =
      (if registered S.reg el.src.key && !S.seen.contains el.src.key then el.src.key :: S.seen
        else S.seen) → ∀ k ∈ a.2.seen, registered S.reg k = true := by
    intro a ha k hk
    rw [ha] at hk
    split at hk
    · rename_i h
      rcases List.mem_cons.mp hk with rfl | hk
      · simp only [Bool.and_eq_true] at h; exact h.1
      · exact hseen k hk
    · exact hseen k hk
  have hknown : (registered S.reg el.src.key || S.seen.contains el.src.key) = registered S.reg el.src.key := by
    cases h : S.seen.contains el.src.key with
    | false => simp
    | true => simp [hseen _ (List.contains_iff_mem.mp h)]
  unfold setData
  simp only [hx]
  generalize hr : registered S.reg el.src.key = reg at *
  generalize hh : el.setterNames.contains n = hs at *
  have hact : (setCEData W.D el.src.key reg el.setterNames ⟨S.seen, el.last⟩ n v).1 =
      ceAct W.D reg el.setterNames el.last n v := by
    simp only [setCEData]; rw [hknown]
  have hlast : (setCEData W.D el.src.key reg el.setterNames ⟨S.seen, el.last⟩ n v).2.last =
      match ceAct W.D reg el.setterNames el.last n v with
        | .removeAttr => remAttr n el.last
        | .setAttr s => setAttr n s el.last
        | _ => el.last := by
    simp only [setCEData]; rw [hknown]; cases ceAct W.D reg el.setterNames el.last n v <;> rfl
  have hsn := hseen' (setCEData W.D el.src.key reg el.setterNames ⟨S.seen, el.last⟩ n v) rfl
  generalize setCEData W.D el.src.key reg el.setterNames ⟨S.seen, el.last⟩ n v = r at hact hlast hsn ⊢
  have hh' : ({ el with last := r.2.last } : El V U).setterNames.contains n = hs := hh
  rw [hh']
  have huse : (if reg = true then el.setterNames.contains n else decide (W.D.kind v = .object)) =
      Call.toProp W.D ⟨v, reg, hs⟩ := by
    rw [hh]; unfold Call.toProp; cases reg <;> simp
  cases hp : Call.toProp W.D ⟨v, reg, hs⟩ with
  | true =>
    have ha : ceAct W.D reg el.setterNames el.last n v = .prop v := by
      unfold ceAct; rw [huse, hp]; rfl
    rw [ha] at hact hlast
    simp only at hlast
    rw [hact, hlast]
    simp only [perform]
    obtain ⟨el', T, h1, h2, h3, h4, h5, h6⟩ := assign_spec W
      (({ S with active := none, seen := r.2.seen }.log [.call x n v reg hs]).put x el) x el n v
      (by simp [St.put]) rfl
    refine ⟨el', .assign x n v :: T, r.2.seen, ?_, hsn, h3, h4, fun _ => ⟨⟨T, rfl, h2⟩, h5, h6⟩, by simp⟩
    refine (congrArg (fun q : St V U => { q with active := S.active }) h1).trans ?_
    simp only [St.put, St.log]
    congr 1
    · exact upd_upd S.els x el el'
    · simp
  | false =>
    have ha : ceAct W.D reg el.setterNames el.last n v =
        if W.D.kind v = .undef ∨ W.D.kind v = .null then .removeAttr
        else if getAttr n el.last = some (W.D.toStr v) then .nothing else .setAttr (W.D.toStr v) := by
      unfold ceAct; rw [huse, hp]; rfl
    have hao : attrOf W.D v =
        if W.D.kind v = .undef ∨ W.D.kind v = .null then none else some (W.D.toStr v) := rfl
    rw [hact, hlast, ha]
    by_cases hn : W.D.kind v = .undef ∨ W.D.kind v = .null
    · simp only [hn, ↓reduceIte] at hao ⊢
      refine ⟨{ el with last := remAttr n el.last, attrs := remAttr (lower n) el.attrs },
        (if (getAttr (lower n) el.attrs).isSome then [.attr x n none] else []), r.2.seen, ?_, hsn, rfl, rfl,
        by simp, fun _ => ⟨?_, rfl, ?_, ?_, ?_, ?_⟩⟩
      · simp only [perform, St.put, St.log]
        congr 1
        · exact upd_upd S.els x _ _
        · simp
      · split <;> simp [Event.within]
      · rw [hao]; exact getAttr_remAttr_same _ _
      · exact fun m hm => getAttr_remAttr_ne hm _
      · exact fun k hk => getAttr_remAttr_ne hk _
      · intro _; rw [hao]; exact getAttr_remAttr_same _ _
    · simp only [hn, ↓reduceIte] at hao ⊢
      by_cases hl : getAttr n el.last = some (W.D.toStr v)
      · simp only [hl, ↓reduceIte]
        refine ⟨el, [], r.2.seen, ?_, hsn, rfl, rfl, by simp,
          fun _ => ⟨by simp, rfl, by rw [hao]; exact hl, fun _ _ => rfl, fun _ _ => rfl,
            fun h => by rw [hao, h, hl]⟩⟩
        simp only [perform, St.put, St.log]
        rfl
      · simp only [hl, ↓reduceIte]
        refine ⟨{ el with last := setAttr n (W.D.toStr v) el.last,
                          attrs := setAttr (lower n) (W.D.toStr v) el.attrs },
          [.attr x n (some (W.D.toStr v))], r.2.seen, ?_, hsn, rfl, rfl,
          by simp, fun _ => ⟨by simp [Event.within], rfl, ?_, ?_, ?_, ?_⟩⟩
        · simp only [perform, St.put, St.log]
          congr 1
          · exact upd_upd S.els x _ _
          · simp
        · rw [hao]; exact getAttr_setAttr_same _ _ _
        · exact fun m hm => getAttr_setAttr_ne _ hm _
        · exact fun k hk => getAttr_setAttr_ne _ hk _
        · intro _; rw [hao]; exact getAttr_setAttr_same _ _ _

/-! ## Projections of the trace -/

theorem calls_append (x : Nat) (n : String) (A B : List (Event V)) :
    calls x n (A ++ B) = calls x n A ++ calls x n B := List.filterMap_append ..

theorem assigned_append (x : Nat) (n : String) (A B : List (Event V)) :
    assigned x n (A ++ B) = assigned x n A ++ assigned x n B := List.filterMap_append ..

/-- An event that is not a call and not an assignment. -/
def Event.quiet : Event V → Prop
  | .call .. | .assign .. => False
  | _ => True

theorem Event.within.quiet {x : Nat} {n : String} {e : Event V} (h : e.within x n) : e.quiet := by
  cases e <;> first | trivial | exact h

theorem calls_quiet (x : Nat) (n : String) (T : List (Event V)) (h : ∀ e ∈ T, e.quiet) : calls x n T = [] := by
  unfold calls
  rw [List.filterMap_eq_nil_iff]
  intro e he
  have := h e he
  cases e <;> first | rfl | exact this.elim

theorem assigned_quiet (x : Nat) (n : String) (T : List (Event V)) (h : ∀ e ∈ T, e.quiet) :
    assigned x n T = [] := by
  unfold assigned
  rw [List.filterMap_eq_nil_iff]
  intro e he
  have := h e he
  cases e <;> first | rfl | exact this.elim

theorem evs_quiet (w : Site) (σ : Sig → V) (b : Bool) : ∀ p : Prog V, ∀ e ∈ p.evs w σ b, e.quiet
  | .ret _, e, h => by cases h
  | .get s k, e, h => evs_quiet w σ b (k (σ s)) e h
  | .tracking k, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · trivial
    · exact evs_quiet w σ b (k b) e h
  | .out _ k, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · trivial
    · exact evs_quiet w σ b k e h

theorem attrAfter_snoc (D : DOracle V) (cs : List (Call V)) (c : Call V) :
    attrAfter D (cs ++ [c]) = if c.toProp D then attrAfter D cs else attrOf D c.val := by
  simp [attrAfter]

/-! ## The invariant of the elements -/

/-- `n` is the name, as written, of an attribute of the custom element `x` that is applied with
    SetCustomElementData. -/
def Named (W : World V) (S : St V U) (x : Nat) (n : String) : Prop :=
  ∃ el, S.els x = some el ∧ el.src.custom = true ∧ n ∈ (el.src.data W).map (·.1)

/-- What an event can be: it belongs to an attribute applied with SetCustomElementData; the setters run
    without an active reaction, the expressions with one. -/
def Event.ok (W : World V) (S : St V U) : Event V → Prop
  | .call x n .. | .assign x n _ | .recv x n _ | .refused x n | .attr x n _ => Named W S x n
  | .track (some p) b => b = false ∧ Named W S p.1 p.2
  | .track none b => b = true
  | .out (some p) _ => Named W S p.1 p.2
  | .out none _ | .other .. | .plain .. => True

/-- No other attribute that is applied with SetCustomElementData has the same name in the DOM. -/
def Alone (W : World V) (t : TEl V U) (n : String) : Prop :=
  ∀ m ∈ (t.data W).map (·.1), lower m = lower n → m = n

section
variable [DecidableEq V] [DecidableEq U]

/-- The invariant without the effects. -/
structure Core (W : World V) (S : St V U) : Prop where
  seen : ∀ k ∈ S.seen, registered S.reg k = true
  ev : EReach S.ev
  src : ∀ x el, S.els x = some el → el.src.ok = true ∧
    ∃ e, S.ev.els x = some e ∧ e.decl = el.src.decl
  last : ∀ x el, S.els x = some el → ∀ n, getAttr n el.last = attrAfter W.D (calls x n S.trace)
  attr : ∀ x el, S.els x = some el → ∀ n, Alone W el.src n → lower n ≠ "is" →
    getAttr (lower n) el.attrs = attrAfter W.D (calls x n S.trace)
  isAttr : ∀ x el, S.els x = some el → getAttr "is" el.attrs = el.src.is
  asg : ∀ x n, assigned x n S.trace = ((calls x n S.trace).filter (Call.toProp W.D)).map (·.val)
  evs : ∀ e ∈ S.trace, e.ok W S

/-- Two pages have the same elements up to what SetCustomElementData changes. -/
def Same (S S' : St V U) : Prop :=
  ∀ x, (S'.els x).map (fun el => (el.src, el.setterNames)) = (S.els x).map (fun el => (el.src, el.setterNames))

omit [DecidableEq V] [DecidableEq U] in
theorem Same.refl (S : St V U) : Same S S := fun _ => rfl

omit [DecidableEq V] [DecidableEq U] in
theorem Same.trans {A B C : St V U} (h : Same A B) (h' : Same B C) : Same A C :=
  fun x => (h' x).trans (h x)

omit [DecidableEq V] [DecidableEq U] in
theorem Same.get {S S' : St V U} (h : Same S S') {x : Nat} {el : El V U} (hx : S.els x = some el) :
    ∃ el', S'.els x = some el' ∧ el'.src = el.src ∧ el'.setterNames = el.setterNames := by
  have := h x
  rw [hx] at this
  cases h' : S'.els x with
  | none => rw [h'] at this; cases this
  | some el' =>
    rw [h'] at this
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨el', rfl, this.1, this.2⟩

omit [DecidableEq V] [DecidableEq U] in
theorem Same.named {W : World V} {S S' : St V U} (h : Same S S') {x : Nat} {n : String}
    (hn : Named W S x n) : Named W S' x n := by
  obtain ⟨el, hx, hc, hm⟩ := hn
  obtain ⟨el', h1, h2, _⟩ := h.get hx
  exact ⟨el', h1, by rw [h2]; exact hc, by rw [h2]; exact hm⟩

omit [DecidableEq V] [DecidableEq U] in
theorem Event.ok.mono {W : World V} {S S' : St V U} (h : ∀ x n, Named W S x n → Named W S' x n)
    {e : Event V} (he : e.ok W S) : e.ok W S' := by
  cases e with
  | track w b => cases w with
    | none => exact he
    | some p => exact ⟨he.1, h _ _ he.2⟩
  | out w v => cases w with
    | none => exact he
    | some p => exact h _ _ he
  | other => trivial
  | plain => trivial
  | _ => exact h _ _ he

omit [DecidableEq V] [DecidableEq U] in
theorem Event.within.ok {W : World V} {S : St V U} {x : Nat} {n : String} (h : Named W S x n)
    {e : Event V} (he : e.within x n) : e.ok W S := by
  cases e with
  | recv => obtain ⟨rfl, rfl⟩ := he; exact h
  | refused => obtain ⟨rfl, rfl⟩ := he; exact h
  | attr => obtain ⟨rfl, rfl⟩ := he; exact h
  | track => obtain ⟨rfl, rfl⟩ := he; exact ⟨rfl, h⟩
  | out => cases he; exact h
  | _ => exact he.elim

/-- Events that are neither calls nor assignments keep the invariant. -/
theorem Core.log {W : World V} {S : St V U} (h : Core W S) (T : List (Event V)) (hq : ∀ e ∈ T, e.quiet)
    (ho : ∀ e ∈ T, e.ok W S) (a : Option (List Sig)) :
    Core W { S with active := a, trace := S.trace ++ T } := by
  have hc : ∀ x n, calls x n (S.trace ++ T) = calls x n S.trace := fun x n => by
    rw [calls_append, calls_quiet x n T hq, List.append_nil]
  refine ⟨h.seen, h.ev, h.src, ?_, ?_, h.isAttr, ?_, ?_⟩
  · intro x el hx n; rw [hc]; exact h.last x el hx n
  · intro x el hx n ha hi; rw [hc]; exact h.attr x el hx n ha hi
  · intro x n; rw [hc, assigned_append, assigned_quiet x n T hq, List.append_nil]; exact h.asg x n
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h.evs e he
    · exact ho e he

/-- The call for the attribute `n` of the element `x` with the value `v`, as the state says. -/
def callOf (S : St V U) (x : Nat) (n : String) (v : V) : List (Call V) :=
  match S.els x with
  | none => []
  | some el => [⟨v, registered S.reg el.src.key, el.setterNames.contains n⟩]

omit [DecidableEq V] [DecidableEq U] in
theorem Same.callOf {S S' : St V U} (h : Same S S') (hr : S'.reg = S.reg) (x : Nat) (n : String) (v : V) :
    callOf S' x n v = callOf S x n v := by
  have := h x
  unfold Pkg19CustomElements07.callOf
  cases h1 : S.els x <;> cases h2 : S'.els x <;> rw [h1, h2] at this <;> simp at this ⊢
  rw [this.1, this.2, hr]
  exact ⟨rfl, Iff.rfl⟩

/-- What a call of SetCustomElementData keeps, and the call that it adds. -/
theorem core_setData {W : World V} {S : St V U} (h : Core W S) {x : Nat} {n : String}
    (hn : Named W S x n) (v : V) :
    let S' := setData W S x n v
    Core W S' ∧ Same S S' ∧ S'.σ = S.σ ∧ S'.reg = S.reg ∧ S'.active = S.active ∧ S'.effs = S.effs ∧
      S'.ev = S.ev ∧
      ∀ y m, calls y m S'.trace = calls y m S.trace ++ if y = x ∧ m = n then callOf S x n v else [] := by
  obtain ⟨el, hx, hcu, hm⟩ := hn
  obtain ⟨el', T, seen', he, hs', ha⟩ := setData_spec W S x n v el hx h.seen
  simp only
  rw [he]
  have hsame : Same S { S with seen := seen', els := upd S.els x el',
                               trace := S.trace ++ .call x n v (registered S.reg el.src.key) (el.setterNames.contains n) :: T } := by
    intro y
    simp only [upd]
    split
    · rename_i hy; subst hy; rw [hx]; simp [ha.src, ha.setters]
    · rfl
  generalize hc : (⟨v, registered S.reg el.src.key, el.setterNames.contains n⟩ : Call V) = c at ha
  have hcv : c.val = v := by rw [← hc]
  have hcall : callOf S x n v = [c] := by unfold callOf; rw [hx, ← hc]
  have hT : ∀ y m, calls y m T = [] := by
    intro y m
    cases hp : c.toProp W.D with
    | true =>
      obtain ⟨⟨T', rfl, hw⟩, _⟩ := ha.prop hp
      show calls y m T' = []
      exact calls_quiet y m T' fun e he => (hw e he).quiet
    | false => exact calls_quiet y m T fun e he => ((ha.noProp hp).1 e he).quiet
  have hcalls : ∀ y m, calls y m (S.trace ++ .call x n v (registered S.reg el.src.key)
      (el.setterNames.contains n) :: T) = calls y m S.trace ++ if y = x ∧ m = n then [c] else [] := by
    intro y m
    rw [calls_append]
    congr 1
    have : calls y m (.call x n v (registered S.reg el.src.key) (el.setterNames.contains n) :: T) =
        (if x = y ∧ n = m then [c] else []) ++ calls y m T := by
      show List.filterMap _ _ = _
      rw [List.filterMap_cons]
      by_cases hy : x = y ∧ n = m
      · obtain ⟨rfl, rfl⟩ := hy
        simp only [and_self, ↓reduceIte, hc]; rfl
      · simp only [hy, ↓reduceIte]; rfl
    rw [this, hT, List.append_nil]
    simp only [eq_comm]
  have hasg : ∀ y m, assigned y m (S.trace ++ .call x n v (registered S.reg el.src.key)
      (el.setterNames.contains n) :: T) =
        assigned y m S.trace ++ if y = x ∧ m = n ∧ c.toProp W.D = true then [v] else [] := by
    intro y m
    rw [assigned_append]
    congr 1
    show assigned y m T = _
    cases hp : c.toProp W.D with
    | true =>
      obtain ⟨⟨T', rfl, hw⟩, _⟩ := ha.prop hp
      have hq := assigned_quiet y m T' fun e he => (hw e he).quiet
      show List.filterMap _ _ = _
      rw [List.filterMap_cons]
      by_cases hy : x = y ∧ n = m
      · simp only [hy, and_self, ↓reduceIte]; exact congrArg _ hq
      · have hy' : ¬ (y = x ∧ m = n) := fun ⟨a, b⟩ => hy ⟨a.symm, b.symm⟩
        simp only [hy, ↓reduceIte, and_true, hy']; exact hq
    | false =>
      simp only [Bool.false_eq_true, and_false, ↓reduceIte]
      exact assigned_quiet y m T fun e he => ((ha.noProp hp).1 e he).quiet
  refine ⟨⟨hs', h.ev, ?_, ?_, ?_, ?_, ?_, ?_⟩, hsame, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro y e hy
    simp only [upd] at hy
    split at hy
    · rename_i hyx; cases hy; subst hyx; rw [ha.src]; exact h.src _ el hx
    · exact h.src y e hy
  · intro y e hy m
    rw [hcalls]
    simp only [upd] at hy
    split at hy
    · rename_i hyx; cases hy; subst hyx
      by_cases hmn : m = n
      · subst hmn
        simp only [and_self, ↓reduceIte]
        rw [attrAfter_snoc]
        cases hp : c.toProp W.D with
        | true => rw [(ha.prop hp).2.2]; exact h.last _ el hx m
        | false => rw [(ha.noProp hp).2.2.1, hcv]; rfl
      · simp only [hmn, and_false, ↓reduceIte, List.append_nil]
        rw [← h.last _ el hx m]
        cases hp : c.toProp W.D with
        | true => rw [(ha.prop hp).2.2]
        | false => exact (ha.noProp hp).2.2.2.1 m hmn
    · rename_i hyx
      simp only [hyx, false_and, ↓reduceIte, List.append_nil]
      exact h.last y e hy m
  · intro y e hy m hal hi
    rw [hcalls]
    simp only [upd] at hy
    split at hy
    · rename_i hyx; cases hy; subst hyx
      rw [ha.src] at hal
      by_cases hmn : m = n
      · subst hmn
        simp only [and_self, ↓reduceIte]
        rw [attrAfter_snoc]
        have hb := h.attr _ el hx m hal hi
        cases hp : c.toProp W.D with
        | true => rw [(ha.prop hp).2.1]; exact hb
        | false =>
          rw [hcv]
          exact (ha.noProp hp).2.2.2.2.2 (hb.trans (h.last _ el hx m).symm)
      · simp only [hmn, and_false, ↓reduceIte, List.append_nil]
        rw [← h.attr _ el hx m hal hi]
        cases hp : c.toProp W.D with
        | true => rw [(ha.prop hp).2.1]
        | false =>
          exact (ha.noProp hp).2.2.2.2.1 _ fun e => hmn (hal n hm e.symm).symm
    · rename_i hyx
      simp only [hyx, false_and, ↓reduceIte, List.append_nil]
      exact h.attr y e hy m hal hi
  · intro y e hy
    simp only [upd] at hy
    split at hy
    · rename_i hyx; cases hy; subst hyx
      rw [ha.src, ← h.isAttr _ el hx]
      cases hp : c.toProp W.D with
      | true => rw [(ha.prop hp).2.1]
      | false =>
        refine (ha.noProp hp).2.2.2.2.1 _ fun e => ?_
        have hok := (h.src _ el hx).1
        simp only [TEl.ok, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hok
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hm
        obtain ⟨i, hi, hd⟩ := List.mem_filterMap.mp hp'
        apply hok.2 i hi
        have : i.name = p.1 := by
          unfold Item.data at hd
          split at hd
          · cases hd
          · cases i with
            | text k s => cases s <;> cases hd <;> rfl
            | expr => cases hd; rfl
        rw [this, ← e]
    · exact h.isAttr y e hy
  · intro y m
    rw [hcalls, hasg, List.filter_append, List.map_append, h.asg]
    congr 1
    by_cases hy : y = x ∧ m = n
    · simp only [hy, and_self, true_and, ↓reduceIte]
      cases hp : c.toProp W.D <;> simp [hp, hcv]
    · have : ¬ (y = x ∧ m = n ∧ c.toProp W.D = true) := fun ⟨a, b, _⟩ => hy ⟨a, b⟩
      simp [hy, this]
  · have hN := hsame.named (W := W) ⟨el, hx, hcu, hm⟩
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (h.evs e he).mono fun _ _ => hsame.named
    · rcases List.mem_cons.mp he with rfl | he
      · exact hN
      · cases hp : c.toProp W.D with
        | true =>
          obtain ⟨⟨T', rfl, hw⟩, _⟩ := ha.prop hp
          rcases List.mem_cons.mp he with rfl | he
          · exact hN
          · exact (hw e he).ok hN
        | false => exact ((ha.noProp hp).1 e he).ok hN
  · intro y m; rw [hcalls, hcall]

/-! ## The runs of the effects -/

omit [DecidableEq V] [DecidableEq U] in
theorem evs_ok (W : World V) (S : St V U) (σ : Sig → V) :
    ∀ p : Prog V, ∀ e ∈ p.evs none σ true, e.ok W S
  | .ret _, e, h => by cases h
  | .get s k, e, h => evs_ok W S σ (k (σ s)) e h
  | .tracking k, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact evs_ok W S σ (k true) e h
  | .out _ k, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · trivial
    · exact evs_ok W S σ k e h

/-- The current value of the expression of an effect. -/
def Eff.now (e : Eff V) (σ : Sig → V) : V := e.code.val σ true

/-- An effect after a run: its dependencies are the signals that its expression reads
    (ce.data.untracked). -/
def Eff.done (e : Eff V) (σ : Sig → V) : Eff V :=
  { e with prev := some (e.now σ), deps := e.code.reads σ true [], dirty := false }

/-- What a run keeps. -/
structure Frame (S S' : St V U) : Prop where
  same : Same S S'
  σ : S'.σ = S.σ
  reg : S'.reg = S.reg
  active : S'.active = S.active
  effs : S'.effs = S.effs
  ev : S'.ev = S.ev

omit [DecidableEq V] [DecidableEq U] in
theorem Frame.refl (S : St V U) : Frame S S := ⟨.refl S, rfl, rfl, rfl, rfl, rfl⟩

omit [DecidableEq V] [DecidableEq U] in
theorem Frame.trans {A B C : St V U} (h : Frame A B) (g : Frame B C) : Frame A C :=
  ⟨h.same.trans g.same, g.σ.trans h.σ, g.reg.trans h.reg, g.active.trans h.active,
    g.effs.trans h.effs, g.ev.trans h.ev⟩

/-- A run of an effect, whatever the setters do: its dependencies are those of the expression, and
    SetCustomElementData is performed exactly when the value is not the one applied last. -/
theorem runE_spec {W : World V} {S : St V U} (h : Core W S) (e : Eff V) (hn : Named W S e.el e.name) :
    Core W (runE W S e).1 ∧ Frame S (runE W S e).1 ∧ (runE W S e).2 = e.done S.σ ∧
      ∀ y m, calls y m (runE W S e).1.trace = calls y m S.trace ++
        if e.prev ≠ some (e.now S.σ) ∧ e.el = y ∧ e.name = m then callOf S y m (e.now S.σ) else [] := by
  unfold runE
  rw [runP_eq]
  simp only [Option.isSome_some, Option.map_some]
  have h1 : Core W { S with active := some (e.code.reads S.σ true []),
                            trace := S.trace ++ e.code.evs none S.σ true } :=
    h.log _ (evs_quiet none S.σ true e.code) (evs_ok W S S.σ e.code) _
  have hq : ∀ y m, calls y m (S.trace ++ e.code.evs none S.σ true) = calls y m S.trace := fun y m => by
    rw [calls_append, calls_quiet y m _ (evs_quiet none S.σ true e.code), List.append_nil]
  by_cases hp : e.prev = some (e.code.val S.σ true)
  · simp only [Eff.now, hp, ↓reduceIte, ne_eq, not_true_eq_false, false_and, List.append_nil]
    refine ⟨?_, ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, hq⟩
    · exact h.log _ (evs_quiet none S.σ true e.code) (evs_ok W S S.σ e.code) _
    · simp [Eff.done, Eff.now]
  · simp only [Eff.now, hp, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    obtain ⟨a, b, c, d, f, g, i, j⟩ := core_setData h1 (x := e.el) (n := e.name) hn (e.code.val S.σ true)
    refine ⟨?_, ⟨b, c, d, rfl, g, i⟩, ?_, ?_⟩
    · have := a.log [] (by simp) (by simp) S.active
      simpa using this
    · rw [f]; simp [Eff.done, Eff.now]
    · intro y m
      rw [j, hq]
      congr 1
      by_cases hy : e.el = y ∧ e.name = m
      · obtain ⟨rfl, rfl⟩ := hy; simp only [and_self, ↓reduceIte]; rfl
      · have : ¬ (y = e.el ∧ m = e.name) := fun ⟨a, b⟩ => hy ⟨a.symm, b.symm⟩
        simp only [hy, this, ↓reduceIte]

/-- The calls that the run of the effect `e` makes for the attribute `m` of the element `y`. -/
def newCalls (S : St V U) (y : Nat) (m : String) (e : Eff V) : List (Call V) :=
  if e.dirty = true ∧ e.prev ≠ some (e.now S.σ) ∧ e.el = y ∧ e.name = m then callOf S y m (e.now S.σ)
  else []

/-- The runs of the scheduled effects. -/
theorem runAll_spec {W : World V} : ∀ (es : List (Eff V)) {S : St V U}, Core W S →
    (∀ e ∈ es, Named W S e.el e.name) →
    Core W (runAll W S es).1 ∧ Frame S (runAll W S es).1 ∧
      (runAll W S es).2 = es.map (fun e => if e.dirty then e.done S.σ else e) ∧
      ∀ y m, calls y m (runAll W S es).1.trace = calls y m S.trace ++ es.flatMap (newCalls S y m)
  | [], S, h, _ => ⟨h, .refl S, rfl, fun _ _ => by simp [runAll]⟩
  | e :: es, S, h, hn => by
    have hr : ∃ r, r = (if e.dirty then runE W S e else (S, e)) := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := hr
    have key : Core W r.1 ∧ Frame S r.1 ∧ r.2 = (if e.dirty then e.done S.σ else e) ∧
        ∀ y m, calls y m r.1.trace = calls y m S.trace ++ newCalls S y m e := by
      cases hd : e.dirty with
      | true =>
        obtain ⟨a, b, c, d⟩ := runE_spec h e (hn e (List.mem_cons_self ..))
        rw [hr]; simp only [hd, ↓reduceIte]
        refine ⟨a, b, c, fun y m => ?_⟩
        rw [d]; simp [newCalls, hd]
      | false =>
        rw [hr]; simp only [hd, Bool.false_eq_true, ↓reduceIte]
        exact ⟨h, .refl S, trivial, fun y m => by simp [newCalls, hd]⟩
    obtain ⟨a, b, c, d⟩ := key
    obtain ⟨a', b', c', d'⟩ := runAll_spec es a
      fun f hf => b.same.named (hn f (List.mem_cons_of_mem _ hf))
    unfold runAll
    simp only [← hr]
    refine ⟨a', b.trans b', ?_, fun y m => ?_⟩
    · rw [c', c, b.σ]; rfl
    · rw [d', d, List.append_assoc, List.flatMap_cons]
      have : newCalls r.1 y m = newCalls S y m := by
        funext f
        unfold newCalls
        rw [b.σ, b.same.callOf b.reg]
      rw [this]

/-! ## The invariant -/

/-- An effect of the page: it belongs to an attribute applied with SetCustomElementData, the last call for
    that attribute had the value `prev`, and its dependencies are exactly the signals that its expression read
    in its last run; when it is not scheduled, these signals have the values that it read. -/
structure EffOK (W : World V) (S : St V U) (e : Eff V) : Prop where
  named : Named W S e.el e.name
  last : (calls e.el e.name S.trace).getLast?.map (·.val) = e.prev
  run : ∃ σ₀, e.deps = e.code.reads σ₀ true [] ∧ e.prev = some (e.code.val σ₀ true) ∧
    (e.dirty = false → ∀ s ∈ e.deps, S.σ s = σ₀ s)

/-- What holds in every state that a program reaches. -/
structure Inv (W : World V) (S : St V U) : Prop where
  core : Core W S
  active : S.active = none
  effs : ∀ e ∈ S.effs, EffOK W S e
  nodup : (S.effs.map fun e => (e.el, e.name)).Nodup
  all : ∀ x el, S.els x = some el → el.src.custom = true → ∀ p ∈ el.src.data W,
    ∃ e ∈ S.effs, e.el = x ∧ e.name = p.1 ∧ e.code = p.2

omit [DecidableEq U] in
/-- An effect that is not scheduled is up to date. -/
theorem EffOK.current {W : World V} {S : St V U} {e : Eff V} (h : EffOK W S e) (hd : e.dirty = false) :
    e.prev = some (e.now S.σ) ∧ e.deps = e.code.reads S.σ true [] := by
  obtain ⟨σ₀, h1, h2, h3⟩ := h.run
  have := prog_congr S.σ σ₀ true e.code [] (by rw [← h1]; exact h3 hd)
  exact ⟨by rw [h2, Eff.now, this.1], by rw [h1, this.2]⟩

theorem nodup_unique {A B : Type} {f : A → B} : ∀ {l : List A}, (l.map f).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, a, ha, _, _, _ => by cases ha
  | c :: l, h, a, ha, b, hb, he => by
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'; exact absurd (he ▸ List.mem_map_of_mem hb') h.1
    · subst hb'; exact absurd (he ▸ List.mem_map_of_mem ha') h.1
    · exact nodup_unique h.2 a ha' b hb' he

theorem flatMap_single {A B : Type} {l : List A} (hn : l.Nodup) {f : A → List B} {a : A} (ha : a ∈ l)
    (hf : ∀ b ∈ l, b ≠ a → f b = []) : l.flatMap f = f a := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    simp only [List.nodup_cons] at hn
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · have : l.flatMap f = [] := by
        rw [List.flatMap_eq_nil_iff]
        exact fun b hb => hf b (List.mem_cons_of_mem _ hb) fun e => hn.1 (e ▸ hb)
      rw [this, List.append_nil]
    · rw [hf c (List.mem_cons_self ..) fun e => hn.1 (e ▸ ha'), List.nil_append]
      exact ih hn.2 ha' fun b hb => hf b (List.mem_cons_of_mem _ hb)

theorem nodup_of_map {A B : Type} {f : A → B} : ∀ {l : List A}, (l.map f).Nodup → l.Nodup
  | [], _ => .nil
  | a :: l, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map_of_mem hm), nodup_of_map h.2⟩

/-- The new calls of a list of effects with distinct attributes, for the attribute of one of them. -/
theorem newCalls_of (S : St V U) {es : List (Eff V)} (hn : (es.map fun e => (e.el, e.name)).Nodup)
    {e : Eff V} (he : e ∈ es) : es.flatMap (newCalls S e.el e.name) = newCalls S e.el e.name e := by
  refine flatMap_single (nodup_of_map hn) he fun b hb hne => ?_
  unfold newCalls
  rw [ite_eq_right]
  rintro ⟨_, _, h1, h2⟩
  exact hne (nodup_unique hn b hb e he (by simp [h1, h2]))

omit [DecidableEq V] [DecidableEq U] in
theorem callOf_named {W : World V} {S : St V U} {x : Nat} {n : String} (h : Named W S x n) (v : V) :
    ∃ c, callOf S x n v = [c] ∧ c.val = v := by
  obtain ⟨el, hx, _⟩ := h
  unfold callOf; rw [hx]; exact ⟨_, rfl, rfl⟩

/-- The effect after `runAll` is right, for an effect that was right or that is new. -/
theorem effOK_after {W : World V} {S S' : St V U} {e : Eff V} (hn : Named W S e.el e.name)
    (hs : Same S S') (hσ : S'.σ = S.σ)
    (hc : calls e.el e.name S'.trace = calls e.el e.name S.trace ++ newCalls S e.el e.name e)
    (hl : (calls e.el e.name S.trace).getLast?.map (·.val) = e.prev)
    (hr : e.dirty = false → EffOK W S e) :
    EffOK W S' (if e.dirty then e.done S.σ else e) := by
  cases hd : e.dirty with
  | false =>
    have h := hr hd
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hs.named hn, ?_, ?_⟩
    · rw [hc]; simp [newCalls, hd, hl]
    · rw [hσ]; exact h.run
  | true =>
    simp only [↓reduceIte]
    refine ⟨hs.named hn, ?_, S.σ, rfl, rfl, fun _ s _ => by rw [hσ]⟩
    show (calls e.el e.name S'.trace).getLast?.map (·.val) = some (e.now S.σ)
    rw [hc]
    unfold newCalls
    by_cases hp : e.prev = some (e.now S.σ)
    · simp [hp, hl]
    · obtain ⟨c, h1, h2⟩ := callOf_named hn (e.now S.σ)
      simp [hd, hp, h1, h2]

theorem flush_inv {W : World V} {S : St V U} (h : Inv W S) : Inv W (step W S .flush) := by
  obtain ⟨a, b, c, d⟩ := runAll_spec S.effs h.core fun e he => (h.effs e he).named
  simp only [step]
  have hmap : ((runAll W S S.effs).2.map fun e => (e.el, e.name)) = S.effs.map fun e => (e.el, e.name) := by
    rw [c, List.map_map]
    apply List.map_congr_left
    intro e _
    simp only [Function.comp]
    split <;> rfl
  refine ⟨⟨a.seen, a.ev, a.src, a.last, a.attr, a.isAttr, a.asg, fun e he => a.evs e he⟩,
    b.active.trans h.active, ?_, by rw [hmap]; exact h.nodup, ?_⟩
  · intro e' he'
    simp only at he'
    rw [c] at he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    have hk := h.effs e he
    have := effOK_after (S' := (runAll W S S.effs).1) hk.named b.same b.σ
      (by rw [d, newCalls_of S h.nodup he]) hk.last fun _ => hk
    exact ⟨this.named, this.last, this.run⟩
  · intro x el hx hcu p hp
    simp only at hx
    have hb := b.same x
    rw [hx] at hb
    cases h0 : S.els x with
    | none => rw [h0] at hb; cases hb
    | some el0 =>
      rw [h0] at hb
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      rw [hb.1] at hcu hp
      obtain ⟨e, he, h1, h2, h3⟩ := h.all x el0 h0 hcu p hp
      refine ⟨if e.dirty then e.done S.σ else e, ?_, ?_⟩
      · simp only; rw [c]; exact List.mem_map_of_mem he
      · split
        · exact ⟨h1, h2, h3⟩
        · exact ⟨h1, h2, h3⟩

theorem set_inv {W : World V} {S : St V U} (h : Inv W S) (σ : Sig → V) : Inv W (step W S (.set σ)) := by
  simp only [step]
  refine ⟨⟨h.core.seen, h.core.ev, h.core.src, h.core.last, h.core.attr, h.core.isAttr, h.core.asg,
    fun e he => h.core.evs e he⟩, h.active, ?_, ?_, ?_⟩
  · intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    have hk := h.effs e he
    obtain ⟨σ₀, h1, h2, h3⟩ := hk.run
    refine ⟨hk.named, hk.last, σ₀, h1, h2, ?_⟩
    simp only [Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq, ne_eq, Decidable.not_not]
    intro ⟨hd, hs⟩ s hm
    rw [hs s hm]; exact h3 hd s hm
  · rw [List.map_map]; exact h.nodup
  · intro x el hx hcu p hp
    obtain ⟨e, he, h1, h2, h3⟩ := h.all x el hx hcu p hp
    exact ⟨_, List.mem_map_of_mem he, h1, h2, h3⟩

omit [DecidableEq V] [DecidableEq U] in
theorem upgrade_keeps (W : World V) (d : Def V) (el : El V U) :
    (el.upgrade W d).src = el.src ∧ (el.upgrade W d).attrs = el.attrs ∧ (el.upgrade W d).last = el.last := by
  unfold El.upgrade; split <;> exact ⟨rfl, rfl, rfl⟩

theorem define_inv {W : World V} {S : St V U} (h : Inv W S) (d : Def V) : Inv W (step W S (.define d)) := by
  simp only [step]
  split
  · exact h
  · have hback : ∀ {x : Nat} {el' : El V U}, (S.els x).map (El.upgrade W d) = some el' →
        ∃ el, S.els x = some el ∧ el'.src = el.src ∧ el'.attrs = el.attrs ∧ el'.last = el.last := by
      intro x el' hx
      obtain ⟨el, h1, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact ⟨el, h1, upgrade_keeps W d el⟩
    have hnamed : ∀ x n, Named W S x n → Named W { S with reg := S.reg ++ [d],
                                                          els := fun x => (S.els x).map (El.upgrade W d) } x n := by
      rintro x n ⟨el, hx, hc, hm⟩
      refine ⟨el.upgrade W d, by simp [hx], ?_, ?_⟩ <;> rw [(upgrade_keeps W d el).1] <;> assumption
    refine ⟨⟨?_, h.core.ev, ?_, ?_, ?_, ?_, h.core.asg, fun e he => (h.core.evs e he).mono hnamed⟩,
      h.active, ?_, h.nodup, ?_⟩
    · intro k hk
      have := h.core.seen k hk
      simp only [registered, List.any_append, Bool.or_eq_true] at this ⊢
      exact .inl this
    · intro x el' hx
      obtain ⟨el, h1, h2, _⟩ := hback hx
      rw [h2]; exact h.core.src x el h1
    · intro x el' hx n
      obtain ⟨el, h1, _, _, h2⟩ := hback hx
      rw [h2]; exact h.core.last x el h1 n
    · intro x el' hx n ha
      obtain ⟨el, h1, h2, h3, _⟩ := hback hx
      rw [h2] at ha; rw [h3]; exact h.core.attr x el h1 n ha
    · intro x el' hx
      obtain ⟨el, h1, h2, h3, _⟩ := hback hx
      rw [h2, h3]; exact h.core.isAttr x el h1
    · intro e he
      have := h.effs e he
      exact ⟨hnamed _ _ this.named, this.last, this.run⟩
    · intro x el' hx hc
      obtain ⟨el, h1, h2, _⟩ := hback hx
      rw [h2] at hc ⊢; exact h.all x el h1 hc

/-- A change of the page of events that keeps its elements. -/
theorem ev_inv {W : World V} {S : St V U} (h : Inv W S) (o : EOp U)
    (he : ∀ x, (estep S.ev o).els x = S.ev.els x) : Inv W { S with ev := estep S.ev o } := by
  obtain ⟨os, hos⟩ := h.core.ev
  refine ⟨⟨h.core.seen, ⟨os ++ [o], by simp [hos]⟩, ?_, h.core.last, h.core.attr, h.core.isAttr, h.core.asg,
    fun e he => h.core.evs e he⟩, h.active, fun e he => ?_, h.nodup, h.all⟩
  · intro x el hx
    simp only [he]
    exact h.core.src x el hx
  · have := h.effs e he
    exact ⟨this.named, this.last, this.run⟩

/-! ### The creation of an element -/

omit [DecidableEq V] [DecidableEq U] in
theorem event_name {i : Item V U} {p : String × HExpr U} (h : i.event = some p) :
    p.1 = i.name ∧ startsWithOn p.1 = true := by
  cases i with
  | text => cases h
  | expr n c e =>
    simp only [Item.event] at h
    split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h

omit [DecidableEq V] [DecidableEq U] in
theorem data_name {W : World V} {i : Item V U} {p : String × Prog V} (h : i.data W = some p) :
    p.1 = i.name ∧ i.event = none ∧ special i.name = false := by
  unfold Item.data at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at hc
    refine ⟨?_, hc⟩
    cases i with
    | text n s => cases s <;> cases h <;> rfl
    | expr => cases h; rfl

omit [DecidableEq V] [DecidableEq U] in
/-- The names that some of the attributes give are distinct when the names of the attributes are. -/
theorem names_nodup {B : Type} {f : Item V U → Option (String × B)}
    (hf : ∀ i p, f i = some p → p.1 = i.name) : ∀ {l : List (Item V U)}, (l.map Item.name).Nodup →
    ((l.filterMap f).map (·.1)).Nodup
  | [], _ => .nil
  | i :: l, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    rw [List.filterMap_cons]
    cases hi : f i with
    | none => exact names_nodup hf h.2
    | some p =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => h.1 ?_, names_nodup hf h.2⟩
      obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
      obtain ⟨j, hj, hjq⟩ := List.mem_filterMap.mp hq
      rw [← hf i p hi, ← he, hf j q hjq]
      exact List.mem_map_of_mem hj

omit [DecidableEq V] [DecidableEq U] in
/-- The event attributes of the element, as `SvelteRender/Pkg12Events03.lean` reads them. -/
theorem decl_events (t : TEl V U) : t.decl.events = t.items.filterMap Item.event := by
  unfold SvelteRender.Pkg12Events03.Decl.events TEl.decl
  simp only [List.filterMap_map]
  have : ∀ l : List (String × HExpr U), (∀ p ∈ l, startsWithOn p.1 = true) →
      l.filterMap (SvelteRender.Pkg12Events03.Item.event ∘ fun p => .expr p.1 p.2) = l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro h
      rw [List.filterMap_cons]
      simp only [Function.comp, SvelteRender.Pkg12Events03.Item.event, h p (List.mem_cons_self ..), ↓reduceIte]
      rw [show (List.filterMap _ l) = l from ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
  apply this
  intro p hp
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hp
  exact (event_name hi).2

omit [DecidableEq V] [DecidableEq U] in
theorem decl_merges (t : TEl V U) : t.decl.merges = false := by
  simp only [SvelteRender.Pkg12Events03.Decl.merges, TEl.decl, Bool.false_or, List.any_eq_false,
    List.mem_map]
  rintro i ⟨p, _, rfl⟩
  simp [SvelteRender.Pkg12Events03.Item.isSpread]

omit [DecidableEq V] in
/-- The creation of the element on the page of events. -/
theorem element_els (E : ES U) (t : TEl V U) (hok : t.ok = true) :
    ∃ e, (estep E (.element t.decl)).els E.page.doc.size = some e ∧ e.decl = t.decl ∧
      ∀ y, y ≠ E.page.doc.size → (estep E (.element t.decl)).els y = E.els y := by
  have hn : (t.decl.events.map (·.1)).Nodup := by
    rw [decl_events]
    simp only [TEl.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact names_nodup (fun i p h => (event_name h).1) hok.1
  simp only [estep, ES.element, decl_merges, Bool.false_eq_true, ↓reduceIte, hn, ES.put]
  exact ⟨_, rfl, rfl, fun y hy => by simp [hy]⟩

theorem fresh_none {W : World V} {S : St V U} (h : Core W S) : S.els S.ev.page.doc.size = none := by
  cases hx : S.els S.ev.page.doc.size with
  | none => rfl
  | some el =>
    obtain ⟨e, he, _⟩ := (h.src _ el hx).2
    exact absurd (((SvelteRender.Pkg12Events03.ereach_inv h.ev).els _ e he).elem.2.1) (Nat.lt_irrefl _)

/-- An attribute of an element that does not exist has no calls. -/
theorem calls_none {W : World V} {S : St V U} (h : Core W S) {x : Nat} (hx : S.els x = none) (n : String) :
    calls x n S.trace = [] := by
  unfold calls
  rw [List.filterMap_eq_nil_iff]
  intro e he
  have := h.evs e he
  cases e with
  | call y m v r s =>
    simp only
    split
    · rename_i hy; obtain ⟨rfl, rfl⟩ := hy
      obtain ⟨el, h1, _⟩ := this
      rw [hx] at h1; cases h1
    · rfl
  | _ => rfl

omit [DecidableEq V] [DecidableEq U] in
theorem new_spec (W : World V) (reg : List (Def V)) (t : TEl V U) :
    (El.new W reg t).src = t ∧ (El.new W reg t).last = [] ∧
      (El.new W reg t).attrs = (t.is.map fun k => ("is", k)).toList := by
  unfold El.new
  simp only
  split
  · rename_i d _
    have := upgrade_keeps W d
      ({ src := t, layers := W.proto t.name, attrs := (t.is.map fun k => ("is", k)).toList } : El V U)
    exact ⟨this.1, this.2.2, this.2.1⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- The page after the element is created and before its effects run. -/
theorem created_core {W : World V} {S : St V U} (h : Core W S) (t : TEl V U) (hok : t.ok = true)
    (T : List (Event V)) (hq : ∀ e ∈ T, e.quiet) (ho : ∀ (S' : St V U), ∀ e ∈ T, e.ok W S') :
    Core W { S with ev := estep S.ev (.element t.decl),
                    els := upd S.els S.ev.page.doc.size (El.new W S.reg t), trace := S.trace ++ T } := by
  obtain ⟨e, h1, h2, h3⟩ := element_els S.ev t hok
  have hf := fresh_none h
  obtain ⟨hs, hl, ha⟩ := new_spec W S.reg t
  have hnamed : ∀ x n, Named W S x n → Named W { S with ev := estep S.ev (.element t.decl),
                                                        els := upd S.els S.ev.page.doc.size (El.new W S.reg t) } x n := by
    rintro x n ⟨el, hx, hc⟩
    refine ⟨el, ?_, hc⟩
    simp only [upd]
    rw [ite_eq_right]; exact hx
    rintro rfl; rw [hf] at hx; cases hx
  have h0 : Core W { S with ev := estep S.ev (.element t.decl),
                            els := upd S.els S.ev.page.doc.size (El.new W S.reg t) } := by
    refine ⟨h.seen, ?_, ?_, ?_, ?_, ?_, h.asg, fun e he => (h.evs e he).mono hnamed⟩
    · obtain ⟨os, hos⟩ := h.ev
      exact ⟨os ++ [.element t.decl], by simp [hos]⟩
    · intro x el hx
      simp only [upd] at hx
      split at hx
      · rename_i hxs; cases hx; subst hxs; rw [hs]; exact ⟨hok, e, h1, h2⟩
      · rename_i hxs; simp only; rw [h3 x hxs]; exact h.src x el hx
    · intro x el hx n
      simp only [upd] at hx
      split at hx
      · rename_i hxs; cases hx; subst hxs; simp only [hl, calls_none h hf]; rfl
      · exact h.last x el hx n
    · intro x el hx n hal hi
      simp only [upd] at hx
      split at hx
      · rename_i hxs; cases hx; subst hxs
        simp only [ha, calls_none h hf]
        cases t.is <;> simp [getAttr, attrAfter, Ne.symm hi]
      · exact h.attr x el hx n hal hi
    · intro x el hx
      simp only [upd] at hx
      split at hx
      · cases hx; rw [ha, hs]; cases t.is <;> simp [getAttr]
      · exact h.isAttr x el hx
  exact h0.log T hq (fun e he => ho _ e he) S.active

theorem mount_inv {W : World V} {S : St V U} (h : Inv W S) (t : TEl V U) : Inv W (mount W S t) := by
  unfold mount
  split
  · rename_i hok
    have hf := fresh_none h.core
    simp only [St.put, St.log]
    generalize hT1 : ((t.items.filter fun i => i.event.isNone && special i.name).map fun i =>
      (Event.other S.ev.page.doc.size i.name : Event V)) = T1
    have q1 : ∀ e ∈ T1, e.quiet ∧ ∀ (S' : St V U), e.ok W S' := by
      rw [← hT1]; intro e he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact ⟨trivial, fun _ => trivial⟩
    have hold : ∀ (S' : St V U) (e : Eff V), e ∈ S.effs → (∀ x n, Named W S x n → Named W S' x n) →
        S'.σ = S.σ → calls e.el e.name S'.trace = calls e.el e.name S.trace → EffOK W S' e := by
      intro S' e he hN hσ hc
      have := h.effs e he
      exact ⟨hN _ _ this.named, by rw [hc]; exact this.last, by rw [hσ]; exact this.run⟩
    have hne : ∀ e ∈ S.effs, e.el ≠ S.ev.page.doc.size := by
      intro e he hx
      obtain ⟨el, h1, _⟩ := (h.effs e he).named
      rw [hx, hf] at h1; cases h1
    split
    · rename_i hcu
      have hc := created_core h.core t hok T1 (fun e he => (q1 e he).1) (fun S' e he => (q1 e he).2 S')
      have hsrc := (new_spec W S.reg t).1
      have hN : ∀ e ∈ t.effs W S.ev.page.doc.size, Named W
          { S with ev := estep S.ev (.element t.decl), els := upd S.els S.ev.page.doc.size (El.new W S.reg t),
                   trace := S.trace ++ T1 } e.el e.name := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        exact ⟨_, upd_same .., by rw [hsrc]; exact hcu, by rw [hsrc]; exact List.mem_map_of_mem hp⟩
      obtain ⟨a, b, c, d⟩ := runAll_spec (t.effs W S.ev.page.doc.size) hc hN
      show Inv W ((fun r : St V U × List (Eff V) => { r.1 with effs := S.effs ++ r.2 })
        (runAll W { S with ev := estep S.ev (.element t.decl),
                           els := upd S.els S.ev.page.doc.size (El.new W S.reg t), trace := S.trace ++ T1 }
          (t.effs W S.ev.page.doc.size)))
      generalize runAll W { S with ev := estep S.ev (.element t.decl),
                                   els := upd S.els S.ev.page.doc.size (El.new W S.reg t), trace := S.trace ++ T1 }
          (t.effs W S.ev.page.doc.size) = r at a b c d ⊢
      simp only
      have hnew : ∀ y ≠ S.ev.page.doc.size, ∀ m, (t.effs W S.ev.page.doc.size).flatMap (newCalls
          { S with ev := estep S.ev (.element t.decl), els := upd S.els S.ev.page.doc.size (El.new W S.reg t),
                   trace := S.trace ++ T1 } y m) = [] := by
        intro y hy m
        rw [List.flatMap_eq_nil_iff]
        intro e he
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
        unfold newCalls
        rw [ite_eq_right]
        rintro ⟨_, _, h1, _⟩
        exact hy h1.symm
      have hT : ∀ y m, calls y m (S.trace ++ T1) = calls y m S.trace := fun y m => by
        rw [calls_append, calls_quiet y m T1 fun e he => (q1 e he).1, List.append_nil]
      have hNS : ∀ x n, Named W S x n → Named W r.1 x n := by
        rintro x n ⟨el, hx, hc⟩
        refine b.same.named ⟨el, ?_, hc⟩
        simp only [upd]
        rw [ite_eq_right]; exact hx
        rintro rfl; rw [hf] at hx; cases hx
      have hnd : ((t.effs W S.ev.page.doc.size).map fun e => (e.el, e.name)).Nodup := by
        simp only [TEl.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
        have := names_nodup (f := Item.data W) (fun i p h => (data_name h).1) hok.1
        unfold TEl.effs TEl.data
        rw [List.map_map]
        refine nodup_of_map (f := Prod.snd) ?_
        rw [List.map_map]
        exact this
      have hmap : (r.2.map fun e => (e.el, e.name)) =
          (t.effs W S.ev.page.doc.size).map fun e => (e.el, e.name) := by
        rw [c, List.map_map]
        apply List.map_congr_left
        intro e _
        simp only [Function.comp]
        split <;> rfl
      refine ⟨⟨a.seen, a.ev, a.src, a.last, a.attr, a.isAttr, a.asg, fun e he => a.evs e he⟩,
        b.active.trans h.active, ?_, ?_, ?_⟩
      · intro e' he'
        rcases List.mem_append.mp he' with he | he
        · have := hold r.1 e' he hNS b.σ (by rw [d, hnew _ (hne e' he), List.append_nil]; exact hT _ _)
          exact ⟨this.named, this.last, this.run⟩
        · rw [c] at he
          obtain ⟨e, he0, rfl⟩ := List.mem_map.mp he
          have hel : e.el = S.ev.page.doc.size ∧ e.prev = none ∧ e.dirty = true := by
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp he0
            exact ⟨rfl, rfl, rfl⟩
          have := effOK_after (hN e he0) b.same b.σ (by rw [d, newCalls_of _ hnd he0])
            (by rw [hel.1, hel.2.1]; show Option.map _ (calls _ _ (S.trace ++ T1)).getLast? = none
                rw [hT, calls_none h.core hf]; rfl)
            (fun hd => by rw [hel.2.2] at hd; cases hd)
          exact ⟨this.named, this.last, this.run⟩
      · rw [List.map_append, hmap, List.nodup_append]
        refine ⟨h.nodup, hnd, ?_⟩
        intro p hp q hq hpq
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hq
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf'
        exact hne e he (congrArg Prod.fst hpq)
      · intro x el hx hcu' p hp
        have hb := b.same x
        rw [show r.1.els x = some el from hx] at hb
        simp only [upd] at hb
        split at hb
        · rename_i hxs
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
          rw [hb.1, hsrc] at hp
          refine ⟨(fun e : Eff V => if e.dirty then e.done S.σ else e)
            { el := S.ev.page.doc.size, name := p.1, code := p.2 }, ?_, hxs.symm, rfl, rfl⟩
          apply List.mem_append_right
          rw [c]
          exact List.mem_map_of_mem (List.mem_map_of_mem hp)
        · cases h0 : S.els x with
          | none => rw [h0] at hb; cases hb
          | some el0 =>
            rw [h0] at hb
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
            rw [hb.1] at hcu' hp
            obtain ⟨e, he, h1⟩ := h.all x el0 h0 hcu' p hp
            exact ⟨e, List.mem_append_left _ he, h1⟩
    · rename_i hcu
      simp only [List.append_assoc]
      generalize hT2 : ((t.data W).map fun p => (Event.plain S.ev.page.doc.size p.1 : Event V)) = T2
      have q2 : ∀ e ∈ T1 ++ T2, e.quiet ∧ ∀ (S' : St V U), e.ok W S' := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact q1 e he
        · rw [← hT2] at he
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
          exact ⟨trivial, fun _ => trivial⟩
      have hc := created_core h.core t hok (T1 ++ T2) (fun e he => (q2 e he).1) (fun S' e he => (q2 e he).2 S')
      refine ⟨hc, h.active, ?_, h.nodup, ?_⟩
      · intro e he
        refine hold _ e he ?_ rfl ?_
        · rintro x n ⟨el, hx, hc⟩
          refine ⟨el, ?_, hc⟩
          simp only
          rw [ite_eq_right]; exact hx
          rintro rfl; rw [hf] at hx; cases hx
        · show calls _ _ (S.trace ++ (T1 ++ T2)) = _
          rw [calls_append, calls_quiet _ _ _ fun e he => (q2 e he).1, List.append_nil]
      · intro x el hx hcu' p hp
        simp only at hx
        split at hx
        · cases hx; rw [(new_spec W S.reg t).1] at hcu'; exact absurd hcu' hcu
        · exact h.all x el hx hcu' p hp
  · exact h

/-- **The invariant holds in every state that a program reaches.** -/
theorem inv_reach {W : World V} {S : St V U} (h : Reach W S) : Inv W S := by
  obtain ⟨σ, ops, rfl⟩ := h
  suffices ∀ (ops : List (Op V U)) (S : St V U), Inv W S → Inv W (ops.foldl (step W) S) by
    refine this ops _ ⟨⟨by simp, ⟨[], rfl⟩, ?_, ?_, ?_, ?_, fun _ _ => rfl, by simp⟩, rfl, by simp, .nil, ?_⟩ <;>
      (intro x el hx; cases hx)
  intro ops
  induction ops with
  | nil => exact fun _ h => h
  | cons o ops ih =>
    intro S h
    apply ih
    cases o with
    | mount t => exact mount_inv h t
    | define d => exact define_inv h d
    | set σ => exact set_inv h σ
    | flush => exact flush_inv h
    | node o =>
      refine ev_inv h _ fun x => ?_
      simp only [estep]; split <;> rfl
    | handler n v => exact ev_inv h _ fun x => rfl

theorem Reach.step {W : World V} {S : St V U} (h : Reach W S) (o : Op V U) :
    Reach W (Pkg19CustomElements07.step W S o) := by
  obtain ⟨σ, ops, rfl⟩ := h
  exact ⟨σ, ops ++ [o], by simp⟩

end

end SvelteElements.Pkg19CustomElements07
