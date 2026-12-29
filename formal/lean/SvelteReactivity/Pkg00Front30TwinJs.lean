/-
  Annex D.1, package 00-front-30: every expression does the same in two evaluations, if the signals that the first one read hold the same
  values (conformance.runtime.client; sec-get, sec-updatereaction, reactivity.derived.memo). `evalN_twin` is the theorem; what it says about the
  programs of the store is in `Pkg00Front30Again.lean`.

  Clause references: sec-get, sec-untrack, sec-updatederived, sec-checkmutation, sec-state-fields-runtime-client.
-/
import SvelteReactivity.Pkg00Front30TwinNew

namespace SvelteReactivity.Pkg00Front30

open SvelteReactivity.StateExt
open SvelteReactivity.Pkg04State05 (putKey objSet objDel ordSet ordDel setVarX proxySetX)
open SvelteReactivity.Pkg04State06 (beginRun backTo newRun)

set_option linter.unusedSimpArgs false

/-- Closes a relation that holds already for an earlier state. -/
syntax "up" : tactic
macro_rules
  | `(tactic| up) => `(tactic| first | assumption | (refine Mono.up (by assumption : (_ : St) ≤ _) ?_; up))

/-! ## Programs with exceptions -/

section
variable {C : Cx} (T : Two C)

/-- Two completions. -/
def JR {α β : Type} (A : St → α → β → Prop) (S : St) : Except Ab α → Except Ab β → Prop
  | .ok a, .ok b => A S a b
  | .error (.thr v), .error (.thr w) => VR T S v w
  | .error (.ret v), .error (.ret w) => VR T S v w
  | .error (.brk l), .error (.brk m) => l = m
  | .error .ban, .error .ban => True
  | _, _ => False

/-- An evaluation that did what its mode forbids. -/
def IsBan {α : Type} (r : Except Ab α) : Prop := r = .error .ban

/-- Two programs do the same. -/
abbrev TJ {α β : Type} (A : St → α → β → Prop) (S : St) (m1 : J α) (m2 : J β) : Prop := Twin T IsBan (JR T A) S m1 m2

/-- The program is `Fine` in the first evaluation. -/
abbrev F1 {α : Type} (m : MM α) : Prop := Fine T.C1 true T.H.objs.length m

/-- The functions of the host do the same for related arguments, whatever is known about the memories. -/
def _root_.SvelteReactivity.Pkg00Front30.HostSame (C : Cx) : Prop := ∀ (T : Two C) (S : St) (f : Nat) (vs ws : List XV), Al (VR T) S vs ws → TM T (VR T) S (C.host f vs) (C.host f ws)

end

theorem mode1 {C : Cx} (T : Two C) : Mode T.C1 true T.H.objs.length := rfl

section
variable {C : Cx} {T : Two C} {S : St} {α β γ δ : Type} {A : St → α → β → Prop} {B : St → γ → δ → Prop} {h2 : HH}

instance [Mono A] : Mono (JR T A) where
  up := fun {S S' a b} h hv => by
    cases a with
    | ok a => cases b with
      | ok b => exact Mono.up (A := A) h hv
      | error y => exact hv
    | error x => cases b with
      | ok b => cases x <;> exact hv
      | error y => cases x <;> cases y <;> first | exact hv | exact Mono.up (A := VR T) h hv

theorem TJ.ok [Mono A] {a : α} {b : β} (h : A S a b) : TJ T A S (okJ a) (okJ b) := Twin.pure (A := JR T A) h

theorem TJ.end_ {x y : Ab} (h : JR T A S (.error x) (.error y)) : TJ T A S (endJ x) (endJ y) :=
  Twin.pureI fun S' hle _ _ _ => by cases x <;> cases y <;> first | exact h | exact Mono.up (A := VR T) hle h

theorem TJ.ban {m2 : J β} : TJ T A S banJ m2 := ⟨.pure _, fun S' _ h2 _ _ c rs r c' _ hs _ _ hb => by cases hs; exact absurd rfl (hb _ _ rfl)⟩

theorem TJ.bindJ {m1 : J α} {m2 : J β} {f1 : α → J γ} {f2 : β → J δ} (hF : ∀ a, F1 T (f1 a)) (hf : ∀ S', S ≤ S' → ∀ a b, A S' a b → TJ T B S' (f1 a) (f2 b))
    (hm : TJ T A S m1 m2) : TJ T B S (bindJ m1 f1) (bindJ m2 f2) :=
  Twin.bind (fun r => by cases r with | ok a => exact hF a | error x => exact .fin x) (fun r e h => by cases e; exact ⟨_, rfl, rfl⟩) (fun S' l a b hab => by
    cases a with
    | ok a => cases b with
      | ok b => exact hf S' l a b hab
      | error y => exact hab.elim
    | error x => cases b with
      | ok b => cases x <;> exact hab.elim
      | error y => cases x <;> cases y <;> first | exact hab.elim | exact TJ.end_ hab) hm

theorem TJ.withH {f1 : HH → J α} {f2 : HH → J β} (hf : F1 T (withH f1)) (h : ∀ S', S ≤ S' → ∀ h2, See T S' h2 → Rest T S'.m → TJ T A S' (f1 S'.m) (f2 h2)) :
    TJ T A S (withH f1) (withH f2) := Twin.here (f1 := f1) (f2 := f2) hf h

/-- The end of a program after an operation of the runtime. -/
def rawEnd {α : Type} : Res Prim α → Prg (SV Prim) (Res Prim (Except Err α))
  | .ok a h' => .ret (.ok (.ok a) h')
  | .err e h' => .ret (.ok (.error e) h')

theorem raw_eq (m : MM α) (h : HH) : raw m h = (dbm m h).bind rawEnd := by
  unfold raw dbm; congr 1

theorem Fi.rawEnd {C : Cx} {ro : Bool} {n : Nat} {h : HH} : ∀ {p : Prg (SV Prim) (Res Prim α)} {c : SV Prim}, Fi C ro n h c p → Fi C ro n h c (p.bind Pkg00Front30.rawEnd)
  | .ret (.ok _ _), _, k => k
  | .ret (.err _ _), _, k => k
  | .get _ _, _, k => ⟨k.1, fun v c' hc => Fi.rawEnd (k.2 v c' hc)⟩
  | .peek _ _, _, k => ⟨fun e => Fi.rawEnd (k.1 e), fun e v c' hc => Fi.rawEnd (k.2 e v c' hc)⟩
  | .set _ _ _, _, k => ⟨fun e => ⟨(k.1 e).1, Fi.rawEnd (k.1 e).2⟩, fun e => ⟨(k.2 e).1, fun c' hc => Fi.rawEnd ((k.2 e).2 c' hc)⟩⟩

/-- Two outcomes of an operation of the runtime. -/
def ER (A : St → α → β → Prop) (S : St) : Except Err α → Except Err β → Prop
  | .ok a, .ok b => A S a b
  | .error x, .error y => x = y
  | _, _ => False

theorem tw_raw {m1 : MM α} {m2 : MM β} (h : TM T A S m1 m2) : Twin T (fun _ => False) (ER A) S (raw m1) (raw m2) := by
  refine ⟨fun h' c hh hl => by rw [raw_eq]; exact (h.fine h' c hh hl).rawEnd, fun S' hle h2 q u => ?_⟩
  rw [raw_eq, raw_eq]
  intro c rs r c' hl hs hr hf hb
  obtain ⟨rs1, rs2, x, c1, hs1, hs2, rfl⟩ := Says.bind hs
  have key : r.mem = x.mem ∧ rs2 = [] := by cases x <;> cases hs2 <;> exact ⟨rfl, rfl⟩
  obtain ⟨S1, r2, a1, a2, a3, a4, a5⟩ := h.run S' hle h2 q u c rs1 x c1 hl hs1 (fun q hq => hr q (List.mem_append_left _ hq)) (key.1 ▸ hf) (fun _ _ _ h => h)
  have seq : ∀ (r3 : Res Prim (Except Err β)), rawEnd r2 = .ret r3 → ∀ d, ∃ rs3 d', Says Still T.v2 ((dbm m2 h2).bind rawEnd) d rs3 r3 d' ∧ rs3.tracked = (rs1 ++ rs2).tracked := by
    intro r3 e d
    obtain ⟨rs3, d', b1, b2⟩ := a5 d
    refine ⟨rs3 ++ [], d', b1.seq (by rw [e]; exact .ret _ _), by rw [List.append_nil, b2, key.2, List.append_nil]⟩
  cases x <;> cases r2 <;> try exact a3.elim
  · rename_i a h b h'; cases hs2; exact ⟨S1, .ok (.ok b) h', a1, a2, a3, a4, seq _ rfl⟩
  · rename_i e h e' h'; cases hs2; exact ⟨S1, .ok (.error e') h', a1, a2, a3, a4, seq _ rfl⟩

theorem TJ.throwN (name msg : String) : TJ T A S (throwN name msg) (throwN name msg) :=
  Twin.bind (bad := fun _ => False) (fun _ => .fin _) (fun _ h => h.elim) (fun _ _ _ _ h => TJ.end_ h)
    (show TM T _ S (allocRec _) (allocRec _) from tm_allocRec ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩)

theorem TJ.typeErr : TJ T A S typeErr typeErr := TJ.throwN _ _

theorem TJ.lift [Mono A] {m1 : MM α} {m2 : MM β} (h : TM T A S m1 m2) : TJ T A S (lift m1) (lift m2) :=
  Twin.bind (bad := fun _ => False) (fun r => by rcases r with (_ | _ | _) | a <;> first | exact .typeErr | exact .throwN _ _ | exact .ok _) (fun _ h => h.elim)
    (fun S' l a b hab => by
      cases a <;> cases b <;> try exact hab.elim
      · cases (show _ = _ from hab)
        rename_i x; cases x <;> first | exact TJ.typeErr | exact TJ.throwN _ _
      · exact TJ.ok hab) (tw_raw h)

/-- Two sources with the same number. -/
theorem numOf_rel {v w : Option XV} (h : OptR (VR T) S v w) : numOf v = numOf w := by
  cases v <;> cases w <;> try exact h.elim
  · rfl
  · rename_i v w
    cases v <;> cases w <;> first | exact h.elim | rfl | (cases (show _ = _ from h); rfl)

theorem TJ.withSig {v w : Option XV} (h : OptR (VR T) S v w) {f1 : Nat → J α} {f2 : Nat → J β} (hF : ∀ s, F1 T (f1 s))
    (hf : ∀ S', S ≤ S' → ∀ s, s < S'.m.nsrc → TJ T A S' (f1 s) (f2 s)) : TJ T A S (withSig v f1) (withSig w f2) := by
  refine TJ.withH (.withSig hF) fun S' l h2 q u => ?_
  rw [numOf_rel h]
  cases numOf w with
  | none => exact .ban
  | some s =>
    dsimp only
    by_cases hs : s < S'.m.nsrc
    · have : s < h2.nsrc := by rw [q.nsrc2]; exact Nat.lt_of_lt_of_le hs (Nat.le_trans u.1.nsrc T.low.nsrc)
      rw [ite_eq_left hs, ite_eq_left this]; exact hf S' l s hs
    · rw [ite_eq_right hs]; exact .ban

theorem TJ.rw {m1 : J α} {m2 : J β} : TJ T A S (T.C1.rw m1) m2 := TJ.ban

/-! ## Reads of deriveds -/

/-- The memories after a change of Untracking. -/
theorem See.unt' (h : See T S h2) (b : Bool) : S ≤ ⟨S.P, { S.m with untrack := b }⟩ ∧ See T ⟨S.P, { S.m with untrack := b }⟩ { h2 with untrack := b } := by
  have hu := up_flags (ro := true) (n := T.H.objs.length) (h := S.m) (h' := { S.m with untrack := b }) h.neat rfl rfl rfl rfl
  have hle : S ≤ ⟨S.P, { S.m with untrack := b }⟩ := ⟨fun _ h => h, hu.1.toLow⟩
  refine ⟨hle, { h with low1 := h.low1.trans hu.1.toLow, neat := hu.2.1, firm := h.firm.flags rfl rfl rfl rfl, unt := rfl, pair := fun q hq => ?_ }⟩
  obtain ⟨a, b, o1, o2, c, d, e⟩ := h.pair q hq
  exact ⟨a, b, o1, o2, c, d, Mono.up hle e⟩

theorem rest_unt {b : Bool} {m : HH} : Rest T { m with untrack := b } ↔ Rest T m := by
  constructor <;> intro h
  · exact ⟨⟨⟨h.1.prx, h.1.objs, h.1.nsrc, h.1.inits⟩, h.1.own⟩, h.2.1, h.2.2⟩
  · exact ⟨⟨⟨h.1.prx, h.1.objs, h.1.nsrc, h.1.inits⟩, h.1.own⟩, h.2.1, h.2.2⟩

theorem TJ.untrack {m1 : J α} {m2 : J β} [Mono A] (h : TJ T A S m1 m2) : TJ T A S (StateExt.untrack m1) (StateExt.untrack m2) := by
  refine ⟨.untrack h.fine, fun S' l h2 q u => ?_⟩
  rw [Fine.untrack_eq, Fine.untrack_eq]
  obtain ⟨a1, a2⟩ := q.unt' true
  intro c rs r c' hl hs hr hf hb
  obtain ⟨rs1, rs2, x, c1, hs1, hs2, rfl⟩ := Says.bind hs
  have key : (Rest T r.mem ↔ Rest T x.mem) ∧ rs2 = [] ∧ (∀ a h, x = .ok a h → ¬IsBan a) := by
    cases x with
    | ok a h =>
      cases hs2
      exact ⟨rest_unt, rfl, fun a' h' e => by cases e; exact hb _ _ rfl⟩
    | err e h => cases hs2; exact ⟨rest_unt, rfl, fun _ _ e => by cases e⟩
  obtain ⟨S1, r2, b1, b2, b3, b4, b5⟩ := h.run _ (St.trans l a1) _ a2 (rest_unt.mpr u) c rs1 x c1
    (hl.up (up_flags (ro := true) q.neat rfl rfl rfl rfl)) hs1 (fun q hq => hr q (List.mem_append_left _ hq)) (key.1.mp hf) key.2.2
  obtain ⟨d1, d2⟩ := b4.unt' S'.m.untrack
  have seq : ∀ (r3 : Res Prim (Except Ab β)), Fine.restore h2 r2 = .ret r3 → ∀ d, ∃ rs3 d', Says Still T.v2 ((m2 { h2 with untrack := true }).bind (Fine.restore h2)) d rs3 r3 d' ∧ rs3.tracked = (rs1 ++ rs2).tracked := by
    intro r3 e d
    obtain ⟨rs3, d', b1, b2⟩ := b5 d
    refine ⟨rs3 ++ [], d', b1.seq (by rw [e]; exact .ret _ _), by rw [List.append_nil, b2, key.2.1, List.append_nil]⟩
  cases x <;> cases r2 <;> try exact b3.elim
  · rename_i a h b h'
    cases hs2
    simp only [Res.mem] at b2 d2
    refine ⟨⟨S1.P, { S1.m with untrack := S'.m.untrack }⟩, .ok b { h' with untrack := h2.untrack }, St.trans a1 (St.trans b1 d1), by subst b2; rfl, Mono.up (A := JR T A) d1 b3, ?_, seq _ rfl⟩
    simp only [Res.mem, q.unt]; exact d2
  · rename_i e h e' h'
    cases hs2
    simp only [Res.mem] at b2 d2
    refine ⟨⟨S1.P, { S1.m with untrack := S'.m.untrack }⟩, .err e' { h' with untrack := h2.untrack }, St.trans a1 (St.trans b1 d1), by subst b2; rfl, b3, ?_, seq _ rfl⟩
    simp only [Res.mem, q.unt]; exact d2

theorem firm_fence {v1 : Nat → SV Prim} {h : HH} (hf : Firm v1 h) (lo : Nat) : Firm v1 { h with objs := h.objs ++ [fence lo] } := by
  have hl : Low h { h with objs := h.objs ++ [fence lo] } := ⟨fun _ r hr => ⟨[], by simpa using hr⟩, by simp, Nat.le_refl _, fun _ _ => rfl⟩
  refine ⟨fun i r hr => (hf.prx i r hr).low hl, fun a arr ps n ha q hq => ?_, fun s v hs hv => (hf.srcs s v hs hv).low hl⟩
  simp only [List.getElem?_append] at ha
  split at ha
  · exact (hf.objs a arr ps n ha q hq).low hl
  · cases List.mem_singleton.mp (List.mem_of_getElem? ha)

theorem gives (v : SV Prim) : ∃ x, Gives v x := by
  unfold Gives
  cases v with
  | js v => exact ⟨v, .inl rfl⟩
  | mem h => exact ⟨_, .inr rfl⟩
  | _ => exact ⟨_, .inl rfl⟩

/-- A read of a derived (sec-get): in the first evaluation it can run in between and create objects; in the second one it is up to date. -/
theorem tj_readD (a : Nat) : TJ T (VR T) S (readD a) (readD a) := by
  refine ⟨.readD a, fun S' l h2 q u => ?_⟩
  intro c rs r c' hl hs hr hf hb
  have hd : derS a ≠ 0 := by unfold derS; omega
  -- what the first evaluation finds after the read
  have h1 : ∃ h', rs.tracked = (if S'.m.untrack then [] else [derS a]) ∧ T.R (derS a) ∧ Low S'.m h' ∧ Gro S'.m h' ∧ Same S'.m.objs.length S'.m h' ∧ Neat h' ∧ Firm T.v1 h' ∧
      (∀ x, Gives (T.v1 (derS a)) x → Ex' h' x) ∧ r = .ok (fromSV (T.v1 (derS a))) (resume S'.m h') := by
    have key : ∀ {c1 rs}, T.gr (derS a) (.mem S'.m) c1 → Says T.gr T.v1 (Prg.peek cell fun w => match w with
        | .mem h' => .ret (.ok (fromSV (T.v1 (derS a))) (resume S'.m h'))
        | _ => .ret (.ok (.error .ban) S'.m)) c1 rs r c' → rs = [] ∧ ∃ h', Low S'.m h' ∧ Gro S'.m h' ∧ Same S'.m.objs.length S'.m h' ∧ Neat h' ∧ Firm T.v1 h' ∧
          (∀ x, Gives (T.v1 (derS a)) x → Ex' h' x) ∧ r = .ok (fromSV (T.v1 (derS a))) (resume S'.m h') := by
      intro c1 rs hg hs
      obtain ⟨⟨g1, ⟨h', e, g2⟩, -⟩, g3⟩ := hg
      subst e
      obtain ⟨h'', e, g4, g5⟩ := g1 S'.m rfl
      cases e
      obtain ⟨g6, g7⟩ := g3 a h' rfl rfl
      cases hs with
      | look h0 => exact absurd rfl h0
      | world hs => cases hs; exact ⟨rfl, h', g4.toLow, g4, g5, g2, g6, g7, rfl⟩
    unfold readD at hs
    dsimp only at hs
    cases hs with
    | put hs =>
      by_cases hc : S'.m.untrack = true
      · rw [ite_eq_left hc] at hs
        cases hs with
        | look h0 hg hs => obtain ⟨rfl, h', k⟩ := key hg hs; exact ⟨h', by rw [ite_eq_left hc]; rfl, hr _ List.mem_cons_self, k⟩
      · rw [ite_eq_right hc] at hs
        cases hs with
        | get h0 hg hs => obtain ⟨rfl, h', k⟩ := key hg hs; exact ⟨h', by rw [ite_eq_right hc]; rfl, hr _ List.mem_cons_self, k⟩
  obtain ⟨h', t1, t2, t3, t3', t4, t5, t6, t7, rfl⟩ := h1
  have hu := up_resume (ro := true) (n := T.H.objs.length) ⟨t3', t5, t4⟩
  have hlow := low_resume S'.m h'
  have hsame : Same S'.m.objs.length S'.m (resume S'.m h') := by
    unfold resume backTo
    split
    · exact fun i hi => (List.getElem?_append_left (Nat.lt_of_lt_of_le hi t3.objs)).trans (t4 i hi)
    · exact t4
  have hfirm : Firm T.v1 (resume S'.m h') := by
    unfold resume backTo
    split
    · exact (firm_fence t6 _).flags rfl rfl rfl rfl
    · exact t6.flags rfl rfl rfl rfl
  obtain ⟨g1, g2⟩ := q.grow hu hsame hfirm rfl rfl rfl rfl
  refine ⟨_, .ok (fromSV (T.v2 (derS a))) (resume h2 h2), g1, rfl, ?_, ?_, fun d => ⟨if h2.untrack then [(false, derS a)] else [(true, derS a)], .mem h2, ?_, ?_⟩⟩
  · rw [T.sameD a t2]
    have hv : ∀ x, Gives (T.v1 (derS a)) x → VR T ⟨S'.P, resume S'.m h'⟩ x x := fun x hx => .self (T.derK a x t2 hx) ((t7 x hx).low hlow)
    show JR T (VR T) _ _ _
    obtain ⟨x, hx⟩ := gives (T.v1 (derS a))
    have := hv x hx
    rcases hx with e | e <;> rw [e] <;> exact this
  · simp only [Res.mem, resume, Nat.lt_irrefl, ite_false]
    exact g2.flag2 rfl rfl rfl rfl rfl rfl rfl
  · unfold readD
    dsimp only
    refine .put ?_
    split
    · exact .look hd rfl (.world (.ret _ _))
    · exact .get hd rfl (.world (.ret _ _))
  · rw [t1, ← q.unt]; split <;> rfl

theorem tj_withDer {v w : Option XV} (h : OptR (VR T) S v w) : TJ T (VR T) S (withDer v) (withDer w) := by
  unfold withDer
  rw [numOf_rel h]
  cases numOf w with
  | none => exact .ban
  | some n => exact tj_readD n

end

end SvelteReactivity.Pkg00Front30
