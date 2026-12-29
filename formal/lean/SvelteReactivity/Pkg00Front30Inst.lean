/-
  Annex D.1, package 00-front-30: the values of ECMAScript are an instance of `Vals`, so all of `Pkg00Front30Store.lean` holds for them.

  * `inCell_calm`: a derived, an expression of the template and a conversion only evaluate; `inCell_acts`: an event handler and an effect
    write nothing but signals and objects.
  * `jsVals`: the instance. Its laws `near_*` say that `0` and `-0`, the only values that StrictEquals identifies and `Object.is` does not,
    cannot be told apart in a document.
  * `js_reads`, `js_tag`, `js_act`: the theorems of the store for these programs.

  Clause references: sec-reactivity-equality, sec-strictequals, sec-get, sec-updatederived, sec-markreactions, sec-checkmutation.
-/
import SvelteReactivity.Pkg00Front30Calm
import SvelteReactivity.Pkg00Front30Store
import SvelteReactivity.StateExtMachine

namespace SvelteReactivity.Pkg00Front30

open SvelteReactivity.StateExt
open SvelteReactivity.Pkg04State06 (beginRun backTo)

/-- The change of the memory at the start of an evaluation touches no part of the heap. -/
def Flags (k : HH → HH) : Prop := ∀ h, (k h).prx = h.prx ∧ (k h).objs = h.objs ∧ (k h).nsrc = h.nsrc ∧ (k h).inits = h.inits

theorem flags_begin (k : RK) : Flags (beginRun k) := fun _ => ⟨rfl, rfl, rfl, rfl⟩
theorem flags_end : Flags endRun := fun _ => ⟨rfl, rfl, rfl, rfl⟩

/-- The end of an evaluation (`inCell`). -/
def toCell {α β : Type} (h : HH) (fin : Except Ab α → β) : Res Prim (Except Ab α) → Prg (SV Prim) β
  | .ok a h' => .set cell (.mem (backTo h h')) (.ret (fin a))
  | .err _ h' => .set cell (.mem (backTo h h')) (.ret (fin (.error .ban)))

theorem inCell_eq {α β : Type} (k : HH → HH) (m : HH → J α) (fin : Except Ab α → β) : inCell k m fin = .peek cell fun w => match w with
    | .mem h => (m h (k h)).bind (toCell h fin)
    | _ => .ret (fin (.error .ban)) := by
  unfold inCell; congr 1

theorem up_back {ro : Bool} {n : Nat} {h h' : HH} (hh : Neat h') : Up ro n h' (backTo h h') := up_flags hh rfl rfl rfl rfl

/-- A program that is `Fine` in a mode that only reads is `Calm`. -/
theorem fi_calm {C : Cx} {α β : Type} {h h0 : HH} {fin : Except Ab α → β} (hu : Up true h0.objs.length h0 h) : ∀ {p : Prg (SV Prim) (Res Prim (Except Ab α))} {c : SV Prim},
    Fi C true h0.objs.length h c p → Calm (worlds C) (.mem h0) c (p.bind (toCell h0 fin))
  | .ret r, c, k => by
    obtain ⟨h1, w, rfl, h2, h3, h4⟩ := k
    have hb := up_back (ro := true) (n := h0.objs.length) (h := h0) h1.2.1
    have ho := (hu.trans h1).trans hb
    have key : ∀ b : β, Calm (worlds C) (.mem h0) (.mem w) (Prg.set cell (.mem (backTo h0 r.mem)) (.ret b)) := fun b =>
      ⟨rfl, fun a e => by cases e; exact ⟨_, rfl, h4.trans hb.1.toLow⟩, ⟨_, rfl, hb.2.1⟩, fun a e => by cases e; exact ⟨_, rfl, ho.1, (ho.2.2 rfl).same (Nat.le_refl _)⟩,
        fun a e => by cases e; exact ⟨_, rfl, ho.1, (ho.2.2 rfl).same (Nat.le_refl _)⟩, ⟨_, rfl, hb.2.1⟩⟩
    cases r <;> exact key _
  | .get s k, _, hk => ⟨hk.1, hk.1, fun v c' hc => fi_calm hu (hk.2 v c' hc)⟩
  | .peek s k, _, hk => ⟨fun e => fi_calm hu (hk.1 e), fun e => ⟨e, fun v c' hc => fi_calm hu (hk.2 e v c' hc)⟩⟩
  | .set s v k, c, hk => by
    by_cases e : s = 0
    · obtain ⟨⟨h1, rfl, a, ⟨w, rfl, b1, b2, b3⟩⟩, hk'⟩ := hk.1 e
      exact ⟨e, fun a e => by cases e; exact ⟨_, rfl, b3⟩, ⟨_, rfl, a.2.1⟩,
        fun b e => by cases e; exact ⟨_, rfl, (hu.trans a).1, ((hu.trans a).2.2 rfl).same (Nat.le_refl _)⟩, fi_calm hu hk'⟩
    · obtain ⟨a, -⟩ := hk.2 e; cases a

/-- A program that is `Fine` writes sources only (`Acts`). -/
theorem fi_acts {C : Cx} {α β : Type} {n : Nat} {h h0 : HH} {fin : Except Ab α → β} : ∀ {p : Prg (SV Prim) (Res Prim (Except Ab α))} {c : SV Prim},
    Fi C false n h c p → Acts (worlds C) c (p.bind (toCell h0 fin))
  | .ret r, c, k => by
    obtain ⟨h1, w, rfl, h2, h3, h4⟩ := k
    have hb := up_back (ro := false) (n := n) (h := h0) h1.2.1
    have key : ∀ b : β, Acts (worlds C) (.mem w) (Prg.set cell (.mem (backTo h0 r.mem)) (.ret b)) := fun b =>
      ⟨fun _ => ⟨fun a e => by cases e; exact ⟨_, rfl, h4.trans hb.1.toLow⟩, ⟨_, rfl, hb.2.1⟩, ⟨_, rfl, hb.2.1⟩⟩, fun e => absurd rfl e⟩
    cases r <;> exact key _
  | .get s k, _, hk => ⟨hk.1, hk.1, fun v c' hc => fi_acts (hk.2 v c' hc)⟩
  | .peek s k, _, hk => ⟨fun e => fi_acts (hk.1 e), fun e => ⟨e, fun v c' hc => fi_acts (hk.2 e v c' hc)⟩⟩
  | .set s v k, c, hk => by
    refine ⟨fun e => ?_, fun e => ⟨e, fun c' hc => fi_acts ((hk.2 e).2 c' hc)⟩⟩
    obtain ⟨⟨h1, rfl, a, ⟨w, rfl, b1, b2, b3⟩⟩, hk'⟩ := hk.1 e
    exact ⟨fun a e => by cases e; exact ⟨_, rfl, b3⟩, ⟨_, rfl, a.2.1⟩, fi_acts hk'⟩

theorem inCell_calm {C : Cx} {α β : Type} {k : HH → HH} (hk : Flags k) {m : HH → J α} (fin : Except Ab α → β) (hm : ∀ h, Fine C true h.objs.length (m h)) {c : SV Prim}
    (hc : (worlds C).good c) : Calm (worlds C) c c (inCell k m fin) := by
  obtain ⟨h, rfl, hh⟩ := hc
  rw [inCell_eq]
  obtain ⟨a, b, d, e⟩ := hk h
  have hu : Up true h.objs.length h (k h) := up_flags hh a b d e
  exact ⟨fun _ => fi_calm hu (hm h _ _ hu.2.1 ⟨h, rfl, hh, Nat.le_refl _, hu.1.toLow⟩), fun e => absurd rfl e⟩

/-- **An event handler and an effect write nothing but signals, and only make the memory grow** (sec-set, sec-checkmutation). -/
theorem inCell_acts {C : Cx} {α β : Type} {k : HH → HH} (hk : Flags k) {m : HH → J α} (fin : Except Ab α → β) (hm : ∀ h, Fine C false 0 (m h)) {c : SV Prim}
    (hc : (worlds C).good c) : Acts (worlds C) c (inCell k m fin) := by
  obtain ⟨h, rfl, hh⟩ := hc
  rw [inCell_eq]
  obtain ⟨a, b, d, e⟩ := hk h
  have hu : Up false 0 h (k h) := up_flags hh a b d e
  exact ⟨fun _ => fi_acts (hm h _ _ hu.2.1 ⟨h, rfl, hh, Nat.zero_le _, hu.1.toLow⟩), fun e => absurd rfl e⟩

/-- The host in another mode of the evaluation. -/
theorem HostOk.mode {C : Cx} (h : HostOk C) (b : Option Nat) : HostOk { C with base := b } := h

/-- `reads` and the mode do not change what a derived is. -/
theorem worlds_base (C : Cx) (b : Option Nat) : worlds { C with base := b } = worlds C := rfl

theorem Fi.base {C : Cx} {b : Option Nat} {ro : Bool} {n : Nat} {α : Type} {h : HH} : ∀ {p : Prg (SV Prim) (Res Prim α)} {c : SV Prim},
    Fi { C with base := b } ro n h c p → Fi C ro n h c p
  | .ret _, _, k => k
  | .get _ _, _, k => ⟨k.1, fun v c' hc => Fi.base (k.2 v c' hc)⟩
  | .peek _ _, _, k => ⟨fun e => Fi.base (k.1 e), fun e v c' hc => Fi.base (k.2 e v c' hc)⟩
  | .set _ _ _, _, k => ⟨fun e => ⟨(k.1 e).1, Fi.base (k.1 e).2⟩, fun e => ⟨(k.2 e).1, fun c' hc => Fi.base ((k.2 e).2 c' hc)⟩⟩

theorem Fine.base {C : Cx} {b : Option Nat} {ro : Bool} {n : Nat} {α : Type} {m : MM α} (h : Fine { C with base := b } ro n m) : Fine C ro n m :=
  fun a c h1 h2 => (h a c h1 h2).base

theorem near_itemsJ {C : Cx} {ev : Run} {m n : Num} : itemsJ C ev (.prim (.num m)) = itemsJ C ev (.prim (.num n)) := rfl

theorem fine_reads {C : Cx} (hH : HostOk C) {α : Type} {m : Cx → J α} (hm : ∀ (D : Cx) ro n, Mode D ro n → HostOk D → Fine D ro n (m D)) (h : HH) :
    Fine C true h.objs.length (m (C.reads h)) := (hm (C.reads h) true h.objs.length rfl (hH.mode _)).base

section
variable {C : Cx} {ro : Bool} {n : Nat} (hC : Mode C ro n) (hH : HostOk C)
include hC hH

theorem fine_text (v : XV) : Fine C ro n (textJ C C.deep (evalN C C.deep) v) := by
  have := fine_strV hC (evalN_fine hC hH C.deep) C.deep
  unfold textJ; fine_auto

theorem fine_attr (v : XV) : Fine C ro n (attrJ C C.deep (evalN C C.deep) v) := by
  have := fine_strV hC (evalN_fine hC hH C.deep) C.deep
  unfold attrJ; fine_auto

theorem fine_items (v : XV) : Fine C ro n (itemsJ C (evalN C C.deep) v) := by
  have := fine_itemsV (evalN_fine hC hH C.deep)
  unfold itemsJ; fine_auto

end

/-! ## The instance -/

/-- Whether a block with a key keeps its content, and whether two keys of an each block are the same: StrictEquals, and `NaN` is the same as
    `NaN` (key.change, each.key.duplicate). -/
def keyEq (a b : XV) : Bool := decide (a = b) || strictV a b

/-- Two values that StrictEquals identifies are the same value, or two zeros. -/
theorem strictV_iff {a b : XV} (h : strictV a b = true) : a = b ∨ ∃ p q, a = .prim p ∧ b = .prim q ∧ p.strictEq q = true := by
  cases a <;> cases b <;> simp only [strictV, xjEq, decide_eq_true_eq, Bool.false_eq_true] at h
  · exact .inl rfl
  · exact .inr ⟨_, _, rfl, rfl, h⟩
  all_goals exact .inl (by rw [h])

theorem strictEq_num {p q : Prim} (h : p.strictEq q = true) : p = q ∨ ∃ m n, p = .num m ∧ q = .num n := by
  rcases (strictEq_iff p q).mp h with ⟨e, _⟩ | ⟨m, n, a, b, _⟩
  · exact .inl e
  · exact .inr ⟨m, n, a, b⟩

theorem near_toStr' {p q : Prim} (h : p.strictEq q = true) : bindJ (okJ (some p)) primS = bindJ (okJ (some q)) primS := by
  show primS (some p) = primS (some q)
  simp only [primS, near_toStr h]

/-- [[Equals]] of the signal `s`. An exception equals nothing: a derived that throws has a new version each time (step 2 of sec-setderivedvalue). -/
def eqOf (C : Cx) (s : Nat) : SV Prim → SV Prim → Bool
  | .mem _, _ => false
  | _, .mem _ => false
  | a, b => if C.safe s then svSafe a b else svEq O a b

/-- Two values that one of the equalities identifies are the same value, or two zeros. -/
theorem eqOf_iff {C : Cx} {s : Nat} {a b : XV} (h : eqOf C s (.js a) (.js b) = true) : a = b ∨ ∃ p q, a = .prim p ∧ b = .prim q ∧ p.strictEq q = true := by
  simp only [eqOf] at h
  split at h
  · cases a <;> cases b <;> simp only [svSafe, safeV, Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    · exact .inl rfl
    · rcases h with rfl | h
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl, rfl, h⟩
  · exact strictV_iff h

/-- Two such values cannot be told apart by a conversion. -/
theorem near_strV {C : Cx} {f : Nat} {ev : Run} {p q : Prim} (h : p.strictEq q = true) : strV C f ev (.prim p) = strV C f ev (.prim q) := by
  simp only [strV, primV]
  exact near_toStr' h

theorem near_nullish {p q : Prim} (h : p.strictEq q = true) : nullish (.prim p) = nullish (.prim q) := by
  rcases strictEq_num h with rfl | ⟨m, n, rfl, rfl⟩ <;> rfl

/-- **The values of ECMAScript are values of the machine** (sec-reactivity-equality): all kinds of values, for every program, if the functions
    of the host keep to the rules (`HostOk`). -/
def jsVals (C : Cx) (hH : HostOk C) : Vals (SV Prim) where
  toWorlds := worlds C
  V := XV
  X := Option XV
  Code := Ex × Scope
  hold := .js
  same := eqOf C
  truthy := truthyV
  unchanged := keyEq
  keyed := keyEq
  raises := raisesV
  eval := fun q => exprP C q.1 q.2
  text := textP C
  attr := attrP C
  items := itemsP C
  der_calm := fun {c s p} hc hp => by
    simp only [worlds, derOf] at hp
    split at hp
    · cases hp
      exact inCell_calm (flags_begin _) _ (fun h => fine_reads hH (m := fun D => callV D D.deep (evalN D D.deep) (.ext (s / 2)) .undef [])
        (fun D ro n hD hG => fine_callV hD (evalN_fine hD hG D.deep) D.deep _ _ _) h) hc
    · cases hp
  eval_calm := fun e hc => inCell_calm (flags_begin _) _ (fun h => fine_reads hH (m := fun D => evalN D D.deep e.1 e.2) (fun D ro n hD hG => evalN_fine hD hG D.deep _ _) h) hc
  text_calm := fun v hc => inCell_calm (flags_begin _) _ (fun h => fine_reads hH (m := fun D => textJ D D.deep (evalN D D.deep) v) (fun D ro n hD hG => fine_text hD hG v) h) hc
  attr_calm := fun v hc => inCell_calm (flags_begin _) _ (fun h => fine_reads hH (m := fun D => attrJ D D.deep (evalN D D.deep) v) (fun D ro n hD hG => fine_attr hD hG v) h) hc
  items_calm := fun v hc => inCell_calm (flags_begin _) _ (fun h => fine_reads hH (m := fun D => itemsJ D (evalN D D.deep) v) (fun D ro n hD hG => fine_items hD hG v) h) hc
  near_truthy := fun s a b h => by
    replace h := eqOf_iff h; rcases h with rfl | ⟨p, q, rfl, rfl, h⟩
    · rfl
    · exact near_truthy h
  near_text := fun s a b h => by
    replace h := eqOf_iff h; rcases h with rfl | ⟨p, q, rfl, rfl, h⟩
    · rfl
    · simp only [textP, textJ, near_nullish h, near_strV h]
  near_attr := fun s a b h => by
    replace h := eqOf_iff h; rcases h with rfl | ⟨p, q, rfl, rfl, h⟩
    · rfl
    · simp only [attrP, attrJ, near_nullish h, near_strV h]
  near_items := fun s a b h => by
    replace h := eqOf_iff h; rcases h with rfl | ⟨p, q, rfl, rfl, h⟩
    · rfl
    · rcases strictEq_num h with rfl | ⟨m, n, rfl, rfl⟩
      · rfl
      · simp only [itemsP, near_itemsJ (m := m) (n := n)]
  near_key := fun s a b h => by
    replace h := eqOf_iff h; rcases h with rfl | ⟨p, q, rfl, rfl, h⟩
    · simp [keyEq]
    · simp [keyEq, show strictV (.prim p) (.prim q) = true from h]

/-- An expression tag only evaluates (markup.expression-tag.stringify, sec-checkmutation). -/
theorem tagP_calm {C : Cx} (hH : HostOk C) (e : Ex) (ρ : Scope) {c : SV Prim} (hc : (worlds C).good c) : Calm (worlds C) c c (tagP C e ρ) :=
  inCell_calm (flags_begin _) _ (fun h => fine_reads hH (m := fun D => bindJ (evalN D D.deep e ρ) (textJ D D.deep (evalN D D.deep)))
    (fun D ro n hD hG => by
      have h1 := evalN_fine hD hG D.deep e ρ
      have h2 := fine_text hD hG
      fine_auto) h) hc

/-- The collection of an each block only evaluates. -/
theorem listP_calm {C : Cx} (hH : HostOk C) (e : Ex) (ρ : Scope) {c : SV Prim} (hc : (worlds C).good c) : Calm (worlds C) c c (listP C e ρ) :=
  inCell_calm (flags_begin _) _ (fun h => fine_reads hH (m := fun D => bindJ (evalN D D.deep e ρ) (itemsJ D (evalN D D.deep)))
    (fun D ro n hD hG => by
      have h1 := evalN_fine hD hG D.deep e ρ
      have h2 := fine_items hD hG
      fine_auto) h) hc

/-- An event handler or an effect of kind `k` that evaluates `e`. -/
def doP (C : Cx) (k : Option RK) (e : Ex) (ρ : Scope) : Prg (SV Prim) (Except (Option XV) XV) := actP C k fun D => evalN D D.deep e ρ

theorem doP_acts {C : Cx} (hH : HostOk C) (k : Option RK) (e : Ex) (ρ : Scope) {c : SV Prim} (hc : (worlds C).good c) : Acts (worlds C) c (doP C k e ρ) :=
  inCell_acts (by cases k with | none => exact flags_end | some k => exact flags_begin k) _ (fun _ => (evalN_fine (C := { C with base := none }) (ro := false) (n := 0) rfl (hH.mode _) C.deep e ρ).base) hc

/-! ## The store with these values -/

/-- **An evaluation reads exactly the signals that it records** (sec-get, sec-adddependency, sec-updatereaction): for every expression of
    this language. If the evaluation finishes, its recorded dependencies are the tracked reads of a run that the program makes for the
    values that the signals have at its end, in order, and each of them is up to date and has the version that was recorded. -/
theorem js_reads {C : Cx} (hH : HostOk C) {n : Nat} (e : Ex) (ρ : Scope) {S : Sto (SV Prim)} (hw : Wf (jsVals C hH) S)
    (hs : (run (jsVals C hH) n (exprP C e ρ) S).1.Done) : EvOk (jsVals C hH) (exprP C e ρ) S.world S (run (jsVals C hH) n (exprP C e ρ) S) :=
  run_ok ((jsVals C hH).eval_calm (e, ρ) hw.good) hw hs

/-- The same for the text of an expression tag. -/
theorem js_tag {C : Cx} (hH : HostOk C) {n : Nat} (e : Ex) (ρ : Scope) {S : Sto (SV Prim)} (hw : Wf (jsVals C hH) S)
    (hs : (run (jsVals C hH) n (tagP C e ρ) S).1.Done) : EvOk (jsVals C hH) (tagP C e ρ) S.world S (run (jsVals C hH) n (tagP C e ρ) S) :=
  run_ok (tagP_calm hH e ρ hw.good) hw hs

/-- The same for the items of an each block (sec-each-block). -/
theorem js_list {C : Cx} (hH : HostOk C) {n : Nat} (e : Ex) (ρ : Scope) {S : Sto (SV Prim)} (hw : Wf (jsVals C hH) S)
    (hs : (run (jsVals C hH) n (listP C e ρ) S).1.Done) : EvOk (jsVals C hH) (listP C e ρ) S.world S (run (jsVals C hH) n (listP C e ρ) S) :=
  run_ok (listP_calm hH e ρ hw.good) hw hs

/-- **After an event handler or an effect, everything that does not depend on what it wrote is as it was** (sec-set, sec-markreactions,
    reactivity.inv.no-lost-updates). -/
theorem js_act {C : Cx} (hH : HostOk C) {n : Nat} (k : Option RK) (e : Ex) (ρ : Scope) {S : Sto (SV Prim)} (hw : Wf (jsVals C hH) S)
    (hs : (run (jsVals C hH) n (doP C k e ρ) S).1.stuck = false) :
    Step (jsVals C hH) (run (jsVals C hH) n (doP C k e ρ) S).2.2.2 S (run (jsVals C hH) n (doP C k e ρ) S).1 :=
  (start_step S).trans hw (acts_ok (bring_ok n) (S := { S with fail := none, trip := false }) (doP_acts hH k e ρ hw.good) ((start_step S).wf hw) rfl hs).1

end SvelteReactivity.Pkg00Front30
