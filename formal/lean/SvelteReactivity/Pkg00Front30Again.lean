/-
  Annex D.1, package 00-front-30: **a second evaluation with unchanged signals gives an equal result** (conformance.runtime.client;
  sec-get, sec-updatereaction, sec-isdirty). The invariant of a machine for whole components needs this: what the document shows is what an
  evaluation would give now, although nothing evaluates the expression again.

  * `again_expr`, `again_tag`, `again_attr`, `again_text`, `again_derived`: the theorem for an expression of the template, the text of an expression tag, an
    attribute, a conversion, and a derived.
  * An equal result: the same primitive, the same proxy, the same object that existed before; an object that the evaluation made itself is a
    new one each time, with related properties (`OR`). A String is the same String. So `{#key {}}` never has an unchanged key.
  * The conditions, as fields of `Two`:
    - `same`, `sameD`: the signals that the first evaluation read, with or without a dependency, hold the same values. A program breaks this
      with `untrack`: the document keeps the old content (untrack.reads).
    - `objs`: the plain objects that the program reaches are the same. A program breaks this when it changes an object that is no state proxy or assigns a
      `let` variable that is no state: the document keeps the old content (state.raw.mutation-not-reactive).
    - `keys`: the keys of a proxy are those that it had, if the program read its [[Version]].
    - `HostSame`: a function of the host gives the same answers. `Math.random`, a clock and a counter break this; the document keeps the old content.
    - `born`: the evaluation created no state itself, and `gr`, `Firm`: no reference leads nowhere.
    If a condition is broken, the document shows the result of the last evaluation, until a signal that it depends on changes (sec-markreactions).
-/
import SvelteReactivity.Pkg00Front30TwinEval
import SvelteReactivity.Pkg00Front30Inst

namespace SvelteReactivity.Pkg00Front30

open SvelteReactivity.StateExt
open SvelteReactivity.Pkg04State06 (beginRun backTo newRun)

section
variable {C : Cx} (T : Two C)

/-- Two results of an expression of the template. -/
def OutR {α β : Type} (A : St → α → β → Prop) (S : St) : Except (Option XV) α → Except (Option XV) β → Prop
  | .ok a, .ok b => A S a b
  | .error (some v), .error (some w) => VR T S v w
  | _, _ => False

/-- The start of both evaluations: the memory of the first one is as every program leaves it, and what the program begins with is in `K`. -/
structure Start (vs : List XV) : Prop where
  neat : Neat T.H
  firm : Firm T.v1 T.H
  vals : ∀ v ∈ vs, T.K v ∧ Ex' T.H v

/-- The state at the start. -/
def st0 (k : RK) : St := ⟨[], beginRun k T.H⟩

theorem see0 {vs : List XV} (h : Start T vs) (k : RK) : See T (st0 T k) (beginRun k T.G) where
  low1 := (up_flags (ro := true) (n := 0) (h' := beginRun k T.H) h.neat rfl rfl rfl rfl).1.toLow
  neat := ⟨h.neat.keys, h.neat.srcs⟩
  firm := h.firm.flags rfl rfl rfl rfl
  prx2 := rfl
  ini2 := rfl
  nsrc2 := rfl
  old2 := fun _ _ => rfl
  len2 := Nat.le_refl _
  un2 := fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)
  pair := fun _ h => by cases h
  inj := fun _ h => by cases h
  rx1 := rfl
  rx2 := rfl
  unt := rfl
  own1 := rfl
  own2 := rfl
  run1 := rfl

variable {T}

theorem start_vr {vs : List XV} (h : Start T vs) (k : RK) {v : XV} (hv : v ∈ vs) : VR T (st0 T k) v v :=
  .self (h.vals v hv).1 (by cases v <;> exact (h.vals _ hv).2)

theorem start_scope {ρ : Scope} (h : Start T (ρ.map (·.2))) (k : RK) : PsR T (st0 T k) ρ ρ := by
  have : ∀ l : Scope, (∀ q ∈ l, q ∈ ρ) → PsR T (st0 T k) l l := by
    intro l
    induction l with
    | nil => exact fun _ => trivial
    | cons q l ih => exact fun hl => ⟨⟨rfl, start_vr h k (List.mem_map_of_mem (hl q List.mem_cons_self))⟩, ih fun q hq => hl q (List.mem_cons_of_mem _ hq)⟩
  exact this ρ fun _ h => h

theorem cell_end {gr : Nat → SV Prim → SV Prim → Prop} {val : Nat → SV Prim} {α β : Type} {h : HH} {fin : Except Ab α → β} {r : Res Prim (Except Ab α)} {c c' : SV Prim} {rs : Reads} {b : β}
    (hs : Says gr val (toCell h fin r) c rs b c') : c' = .mem (backTo h r.mem) ∧ rs = [] ∧ (∀ x h', r = .ok x h' → b = fin x) ∧ ∀ e h', r = .err e h' → b = fin (.error .ban) := by
  cases r with
  | ok x h' => cases hs with | put hs => cases hs; exact ⟨rfl, rfl, (fun _ _ e => by cases e; rfl), (fun _ _ e => by cases e)⟩
  | err x h' => cases hs with | put hs => cases hs; exact ⟨rfl, rfl, (fun _ _ e => by cases e), (fun _ _ _ => rfl)⟩

/-- **The theorem for a program of the store**: if both evaluations start with the memories `T.H` and `T.G`, and the first one ends with `T.F`, the
    second one finishes too, depends on the same signals in the same order, and its completion is related to that of the first one. -/
theorem again {α β : Type} {A : St → α → α → Prop} {k : RK} {m : Cx → J α} {fin : Except Ab α → β} {vs : List XV} (h0 : Start T vs)
    (hm : TJ T A (st0 T k) (m T.C1) (m T.C2)) {rs : Reads} {b : β} (hs : Says T.gr T.v1 (inCell (beginRun k) (fun h => m (C.reads h)) fin) (.mem T.H) rs b (.mem T.F))
    (hr : ∀ q ∈ rs, T.R q.2) (hb : b ≠ fin (.error .ban)) :
    ∃ S x y rs' G', JR T A S x y ∧ b = fin x ∧ Says Still T.v2 (inCell (beginRun k) (fun h => m (C.reads h)) fin) (.mem T.G) rs' (fin y) G' ∧ rs'.tracked = rs.tracked := by
  rw [inCell_eq] at hs ⊢
  cases hs with
  | look h => exact absurd rfl h
  | world hs =>
    dsimp only at hs
    obtain ⟨rs1, rs2, r, c1, hs1, hs2, rfl⟩ := Says.bind hs
    have hk := see0 T h0 k
    have hl : Link T.H.objs.length (.mem T.H) (st0 T k).m := ⟨T.H, rfl, h0.neat, Nat.le_refl _, hk.low1⟩
    obtain ⟨u1, -⟩ := fi_says hs1 (hm.fine _ _ hk.neat hl)
    obtain ⟨hF, rfl, hok, herr⟩ := cell_end hs2
    have hF : T.F = backTo T.H r.mem := SV.mem.inj hF
    have u2 : Rest T r.mem := by unfold Rest; rw [hF]; exact up_flags u1.2.1 rfl rfl rfl rfl
    obtain ⟨S, r2, a1, a2, a3, a4, a5⟩ := hm.run _ (St.refl _) _ hk (u1.trans u2) _ rs1 r c1 hl hs1 (fun q hq => hr q (List.mem_append_left _ hq)) u2 (fun x h' e hx => by
      cases (show x = _ from hx); exact hb (hok _ _ e))
    obtain ⟨rs', d', b1, b2⟩ := a5 (.mem T.G)
    cases r with
    | err e h' => exact absurd (herr _ _ rfl) hb
    | ok x h' =>
      cases r2 with
      | err e h'' => exact a3.elim
      | ok y h'' => exact ⟨S, x, y, rs' ++ [], .mem (backTo T.G h''), a3, hok _ _ rfl, .world (b1.seq (.put (.ret _ _))), by simp only [List.append_nil, b2]⟩

/-- The same for the results of the template. -/
theorem again_out {α : Type} {A : St → α → α → Prop} {k : RK} {m : Cx → J α} {vs : List XV} (h0 : Start T vs) (hm : TJ T A (st0 T k) (m T.C1) (m T.C2)) {rs : Reads}
    {r : Except (Option XV) α} (hs : Says T.gr T.v1 (inCell (beginRun k) (fun h => m (C.reads h)) outcome) (.mem T.H) rs r (.mem T.F))
    (hr : ∀ q ∈ rs, T.R q.2) (hb : r ≠ .error none) :
    ∃ S r' rs' G', OutR T A S r r' ∧ Says Still T.v2 (inCell (beginRun k) (fun h => m (C.reads h)) outcome) (.mem T.G) rs' r' G' ∧ rs'.tracked = rs.tracked := by
  obtain ⟨S, x, y, rs', G', h1, rfl, h3, h4⟩ := again h0 hm hs hr hb
  refine ⟨S, _, rs', G', ?_, h3, h4⟩
  cases x with
  | ok x => cases y with
    | ok y => exact h1
    | error y => exact h1.elim
  | error x => cases y with
    | ok y => cases x <;> exact h1.elim
    | error y => cases x <;> cases y <;> first | exact h1.elim | exact h1 | exact absurd rfl hb

variable (hH : HostOk C) (hS : HostSame C)
include hH hS

/-- **An expression of the template or of a prop** (sec-get, sec-updatereaction). -/
theorem again_expr {e : Ex} {ρ : Scope} (h0 : Start T (ρ.map (·.2))) {rs : Reads} {r : Except (Option XV) XV} (hs : Says T.gr T.v1 (exprP C e ρ) (.mem T.H) rs r (.mem T.F))
    (hr : ∀ q ∈ rs, T.R q.2) (hb : r ≠ .error none) :
    ∃ S r' rs' G', OutR T (VR T) S r r' ∧ Says Still T.v2 (exprP C e ρ) (.mem T.G) rs' r' G' ∧ rs'.tracked = rs.tracked :=
  again_out (m := fun D => evalN D D.deep e ρ) h0 (evalN_twin hH hS C.deep _ e ρ ρ (start_scope h0 _)) hs hr hb

theorem tj_text {S : St} {v w : XV} (hv : VR T S v w) : TJ T EqR S (textJ T.C1 C.deep (evalN T.C1 C.deep) v) (textJ T.C2 C.deep (evalN T.C2 C.deep) w) := by
  unfold textJ
  rw [nullish_rel hv]
  split
  · exact .eq rfl
  · exact tj_strV (evalN_fine (mode1 T) (show HostOk T.C1 from hH) C.deep) (evalN_twin hH hS C.deep) C.deep hv

theorem tj_attr {S : St} {v w : XV} (hv : VR T S v w) : TJ T EqR S (attrJ T.C1 C.deep (evalN T.C1 C.deep) v) (attrJ T.C2 C.deep (evalN T.C2 C.deep) w) := by
  unfold attrJ
  rw [nullish_rel hv]
  split
  · exact .eq rfl
  · exact .bindJ (fun _ => .ok _) (fun S1 l1 a b e => .eq (by rw [show a = b from e]))
      (tj_strV (evalN_fine (mode1 T) (show HostOk T.C1 from hH) C.deep) (evalN_twin hH hS C.deep) C.deep hv)

/-- **The text of an expression tag** (markup.expression-tag.stringify): the second evaluation gives the same String, or an exception as well. -/
theorem again_tag {e : Ex} {ρ : Scope} (h0 : Start T (ρ.map (·.2))) {rs : Reads} {r : Except (Option XV) String} (hs : Says T.gr T.v1 (tagP C e ρ) (.mem T.H) rs r (.mem T.F))
    (hr : ∀ q ∈ rs, T.R q.2) (hb : r ≠ .error none) :
    ∃ S r' rs' G', OutR T EqR S r r' ∧ Says Still T.v2 (tagP C e ρ) (.mem T.G) rs' r' G' ∧ rs'.tracked = rs.tracked :=
  again_out (m := fun D => bindJ (evalN D D.deep e ρ) (textJ D D.deep (evalN D D.deep))) h0
    (.bindJ (fun v => fine_text (mode1 T) (show HostOk T.C1 from hH) v) (fun _ _ _ _ hv => tj_text hH hS hv) (evalN_twin hH hS C.deep _ e ρ ρ (start_scope h0 _))) hs hr hb

/-- The text of a value that existed before (markup.expression-tag.stringify). -/
theorem again_text {v : XV} (h0 : Start T [v]) {rs : Reads} {r : Except (Option XV) String} (hs : Says T.gr T.v1 (textP C v) (.mem T.H) rs r (.mem T.F))
    (hr : ∀ q ∈ rs, T.R q.2) (hb : r ≠ .error none) :
    ∃ S r' rs' G', OutR T EqR S r r' ∧ Says Still T.v2 (textP C v) (.mem T.G) rs' r' G' ∧ rs'.tracked = rs.tracked :=
  again_out (m := fun D => textJ D D.deep (evalN D D.deep) v) h0 (tj_text hH hS (start_vr h0 _ List.mem_cons_self)) hs hr hb

/-- The value of an attribute (sec-attribute-runtime-client). -/
theorem again_attr {v : XV} (h0 : Start T [v]) {rs : Reads} {r : Except (Option XV) (Option String)} (hs : Says T.gr T.v1 (attrP C v) (.mem T.H) rs r (.mem T.F))
    (hr : ∀ q ∈ rs, T.R q.2) (hb : r ≠ .error none) :
    ∃ S r' rs' G', OutR T EqR S r r' ∧ Says Still T.v2 (attrP C v) (.mem T.G) rs' r' G' ∧ rs'.tracked = rs.tracked :=
  again_out (m := fun D => attrJ D D.deep (evalN D D.deep) v) h0 (tj_attr hH hS (start_vr h0 _ List.mem_cons_self)) hs hr hb

/-- The items of an each block (sec-each-block). -/
theorem again_items {v : XV} (h0 : Start T [v]) {rs : Reads} {r : Except (Option XV) (List XV)} (hs : Says T.gr T.v1 (itemsP C v) (.mem T.H) rs r (.mem T.F))
    (hr : ∀ q ∈ rs, T.R q.2) (hb : r ≠ .error none) :
    ∃ S r' rs' G', OutR T (Al (VR T)) S r r' ∧ Says Still T.v2 (itemsP C v) (.mem T.G) rs' r' G' ∧ rs'.tracked = rs.tracked :=
  again_out (m := fun D => itemsJ D (evalN D D.deep) v) h0 (by
    have hv := start_vr h0 .effect List.mem_cons_self
    unfold itemsJ
    split
    · exact .ok (A := Al (VR T)) trivial
    · exact tj_itemsV (evalN_fine (mode1 T) (show HostOk T.C1 from hH) C.deep) (evalN_twin hH hS C.deep) none hv) hs hr hb

/-- Two contents of a derived. -/
def HeldR (T : Two C) (S : St) (a b : SV Prim) : Prop := ∃ x y, VR T S x y ∧ ((a = .js x ∧ b = .js y) ∨ (a = thrown x ∧ b = thrown y))

/-- **A derived** (sec-executederived): a second evaluation of its function gives the same value or the same exception, so a derived that is clean by
    [[DependencyVersions]] holds the value of its function now (reactivity.derived.memo). -/
theorem again_derived {a : Nat} (h0 : Start T [.ext a]) {rs : Reads} {r : SV Prim} (hs : Says T.gr T.v1 (derP C a) (.mem T.H) rs r (.mem T.F))
    (hr : ∀ q ∈ rs, T.R q.2) (hb : r ≠ .unset) :
    ∃ S r' rs' G', HeldR T S r r' ∧ Says Still T.v2 (derP C a) (.mem T.G) rs' r' G' ∧ rs'.tracked = rs.tracked := by
  obtain ⟨S, x, y, rs', G', h1, rfl, h3, h4⟩ := again (m := fun D => callV D D.deep (evalN D D.deep) (.ext a) .undef []) h0
    (tj_callV (evalN_fine (mode1 T) (show HostOk T.C1 from hH) C.deep) (evalN_twin hH hS C.deep) C.deep (start_vr h0 .derived List.mem_cons_self)
      (show VR T (st0 T .derived) .undef .undef from trivial) (show Al (VR T) (st0 T .derived) [] [] from trivial)) hs hr hb
  refine ⟨S, _, rs', G', ?_, h3, h4⟩
  cases x with
  | ok x => cases y with
    | ok y => exact ⟨x, y, h1, .inl ⟨rfl, rfl⟩⟩
    | error y => exact h1.elim
  | error x => cases y with
    | ok y => cases x <;> exact h1.elim
    | error y => cases x <;> cases y <;> first | exact h1.elim | exact ⟨_, _, h1, .inr ⟨rfl, rfl⟩⟩ | exact absurd rfl hb

end

end SvelteReactivity.Pkg00Front30
