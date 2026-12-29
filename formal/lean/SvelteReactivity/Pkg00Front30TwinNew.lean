/-
  Annex D.1, package 00-front-30: new objects, `$state.snapshot`, reads of deriveds, exceptions and `untrack` in two evaluations of one program.

  Clause references: sec-snapshot, sec-snapshot-clone, sec-get, sec-updatederived, sec-untrack, sec-checkmutation.
-/
import SvelteReactivity.Pkg00Front30TwinRead

namespace SvelteReactivity.Pkg00Front30

open SvelteReactivity.StateExt
open SvelteReactivity.Pkg04State05 (putKey objSet objDel ordSet ordDel)
open SvelteReactivity.Pkg04State06 (beginRun backTo newRun)

set_option linter.unusedSimpArgs false

section
variable {C : Cx} {T : Two C} {S : St} {α β γ δ : Type} {A : St → α → β → Prop} {B : St → γ → δ → Prop} {h2 : HH}

/-- The first evaluation has gone on alone to `S'`. -/
theorem Runs.stepF {bad : α → Prop} {S' : St} {m : MM α} {p2 : Prg (SV Prim) (Res Prim β)} (hle : S ≤ S') (hu : Up true T.H.objs.length S.m S'.m)
    (hF : ∀ c, Link T.H.objs.length c S'.m → Fi T.C1 true T.H.objs.length S'.m c (m S'.m)) (h : Rest T S'.m → Runs T bad A S' (m S'.m) p2) : Runs T bad A S (m S'.m) p2 := by
  intro c rs r c' hl hs hr hf hb
  have hl' := hl.up hu
  obtain ⟨S'', r2, a1, a2⟩ := h ((fi_says hs (hF c hl')).1.trans hf) c rs r c' hl' hs hr hf hb
  exact ⟨S'', r2, St.trans hle a1, a2⟩

/-! ## New objects -/

/-- Two objects that the evaluations made themselves. -/
def NewR (S : St) (v w : XV) : Prop := ∃ a b, v = .ho a ∧ w = .ho b ∧ (a, b) ∈ S.P

theorem NewR.vr {S : St} {v w : XV} (h : NewR S v w) : VR T S v w := by obtain ⟨a, b, rfl, rfl, h⟩ := h; exact .inr h

theorem tm_alloc {o1 o2 : HObj Prim} (n1 : NoF o1) (n2 : NoF o2) (ho : OR T S o1 o2) : TM T (VR T) S (allocObj o1) (allocObj o2) := by
  refine .of (.allocObj o1 n1) fun S' h h2 q u c rs r c' _ hs _ _ _ => ?_
  cases hs
  obtain ⟨a1, a2⟩ := q.push n1 n2 (Mono.up h ho)
  exact ⟨_, .ok (.ho h2.objs.length) _, a1, rfl, .inr List.mem_cons_self, a2, fun d => ⟨[], d, .ret _ _, rfl⟩⟩

theorem noF_enc (r : Rec) : NoF r.enc := fun _ e => by cases e

theorem or_enc {r1 r2 : Rec} (h : RecR T S r1 r2) : OR T S r1.enc r2.enc := by
  obtain ⟨h1, h3, h4⟩ := h
  exact ⟨rfl, ⟨⟨rfl, by rw [h1]; exact rfl⟩, h4⟩, h3⟩

theorem tm_allocRec {r1 r2 : Rec} (h : RecR T S r1 r2) : TM T (fun S a b => VR T S (.ext a) (.ext b)) S (allocRec r1) (allocRec r2) := by
  refine .of (.allocRec r1) fun S' hle h2 q u c rs r c' _ hs _ _ _ => ?_
  cases hs
  obtain ⟨a1, a2⟩ := q.push (noF_enc r1) (noF_enc r2) (Mono.up hle (or_enc h))
  exact ⟨_, .ok h2.objs.length _, a1, rfl, .inr List.mem_cons_self, a2, fun d => ⟨[], d, .ret _ _, rfl⟩⟩

theorem tm_warn (c : String) : TM T EqR S (warn c) (warn c) := by
  refine .of (.warn c) fun S' hle h2 q u c' rs r c'' _ hs _ _ _ => ?_
  cases hs
  have hu := up_flags (ro := true) (n := T.H.objs.length) (h := S'.m) (h' := { S'.m with warns := S'.m.warns ++ [c] }) q.neat rfl rfl rfl rfl
  obtain ⟨a1, a2⟩ := q.grow hu (fun _ _ => rfl) (q.firm.flags rfl rfl rfl rfl) rfl rfl rfl rfl
  exact ⟨_, .ok () { h2 with warns := h2.warns ++ [c] }, a1, rfl, rfl, a2.flag2 rfl rfl rfl rfl rfl rfl rfl, fun d => ⟨[], d, .ret _ _, rfl⟩⟩

/-! ## Snapshots -/

/-- Two entries of the `cloned` map (step 1.a of sec-snapshot-clone). -/
def ClR (T : Two C) (S : St) (p q : XV × XV) : Prop := VR T S p.1 q.1 ∧ VR T S p.2 q.2

/-- What Clone threads through. -/
def CS (T : Two C) (S : St) (p q : CSt Prim) : Prop := Al (ClR T) S p.1 q.1 ∧ p.2 = q.2

def XC (T : Two C) (S : St) (p q : XV × CSt Prim) : Prop := VR T S p.1 q.1 ∧ CS T S p.2 q.2

def LC (T : Two C) (S : St) (p q : List (PKey × XV) × CSt Prim) : Prop := PsR T S p.1 q.1 ∧ CS T S p.2 q.2

instance : Mono (ClR T) := ⟨fun h k => ⟨Mono.up h k.1, Mono.up h k.2⟩⟩
instance : Mono (CS T) := ⟨fun h k => ⟨Mono.up h k.1, k.2⟩⟩
instance : Mono (XC T) := ⟨fun h k => ⟨Mono.up h k.1, Mono.up h k.2⟩⟩
instance : Mono (LC T) := ⟨fun h k => ⟨Mono.up h k.1, Mono.up h k.2⟩⟩

theorem tm_cloneIdx {rc1 rc2 : XV → CSt Prim → MM (XV × CSt Prim)} (hU : ∀ x st, U1 T (rc1 x st))
    (hrc : ∀ S', S ≤ S' → ∀ x y st st', VR T S' x y → CS T S' st st' → TM T (XC T) S' (rc1 x st) (rc2 y st')) {v w : XV} (hv : VR T S v w) :
    ∀ (ns : List Nat) (S' : St), S ≤ S' → ∀ acc acc' st st', PsR T S' acc acc' → CS T S' st st' → TM T (LC T) S' (cloneIdx E0 rc1 v ns acc st) (cloneIdx E0 rc2 w ns acc' st')
  | [], _, _, _, _, _, _, ha, hs => .pure ⟨ha, hs⟩
  | n :: ns, S', hle, acc, acc', st, st', ha, hs => by
    have ih := tm_cloneIdx hU hrc hv ns
    have h1 := @u_vGet true T.H.objs.length v; have h3 := u_cloneIdx (ro := true) (n := T.H.objs.length) rc1 hU v ns
    simp only [cloneIdx, M.bind_eq]
    refine .bind (fun _ => by u_auto) (fun S1 l1 a b e => ?_) (tm_vHas (Mono.up hle hv) (.idx n))
    cases (show a = b from e)
    split
    · refine .bind (fun _ => by u_auto) (fun S2 l2 x y hx => ?_) (tm_vGet (Mono.up (St.trans hle l1) hv) (.idx n))
      refine .bind (fun _ => by u_auto) (fun S3 l3 q q' hq => ?_) (hrc S2 (St.trans hle (St.trans l1 l2)) x y st st' hx (Mono.up (St.trans l1 l2) hs))
      exact ih S3 (St.trans hle (St.trans l1 (St.trans l2 l3))) _ _ _ _ (append_rel (Mono.up (St.trans l1 (St.trans l2 l3)) ha) ⟨⟨rfl, hq.1⟩, trivial⟩) hq.2
    · exact ih S1 (St.trans hle l1) _ _ _ _ (Mono.up l1 ha) (Mono.up l1 hs)

theorem tm_cloneKeys {rc1 rc2 : XV → CSt Prim → MM (XV × CSt Prim)} (hU : ∀ x st, U1 T (rc1 x st))
    (hrc : ∀ S', S ≤ S' → ∀ x y st st', VR T S' x y → CS T S' st st' → TM T (XC T) S' (rc1 x st) (rc2 y st')) {v w : XV} (hv : VR T S v w) :
    ∀ (ks : List PKey) (S' : St), S ≤ S' → ∀ acc acc' st st', PsR T S' acc acc' → CS T S' st st' → TM T (LC T) S' (cloneKeys E0 rc1 v ks acc st) (cloneKeys E0 rc2 w ks acc' st')
  | [], _, _, _, _, _, _, ha, hs => .pure ⟨ha, hs⟩
  | k :: ks, S', hle, acc, acc', st, st', ha, hs => by
    have ih := tm_cloneKeys hU hrc hv ks
    have h3 := u_cloneKeys (ro := true) (n := T.H.objs.length) rc1 hU v ks
    simp only [cloneKeys, M.bind_eq]
    refine .bind (fun _ => by u_auto) (fun S2 l2 x y hx => ?_) (tm_vGet (Mono.up hle hv) k)
    refine .bind (fun _ => by u_auto) (fun S3 l3 q q' hq => ?_) (hrc S2 (St.trans hle l2) x y st st' hx (Mono.up l2 hs))
    exact ih S3 (St.trans hle (St.trans l2 l3)) _ _ _ _ (append_rel (Mono.up (St.trans l2 l3) ha) ⟨⟨rfl, hq.1⟩, trivial⟩) hq.2

theorem clLookup_rel (h : See T S h2) (hu : Rest T S.m) {v w : XV} (hv : VR T S v w) : ∀ {l m : List (XV × XV)}, Al (ClR T) S l m → OptR (VR T) S (clLookup l v) (clLookup m w)
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | (a, b) :: l, (a', b') :: m, k => by
    have h1 := h.one hu k.1.1 hv
    simp only [clLookup]
    by_cases e : a = v
    · rw [ite_eq_left e, ite_eq_left (h1.mp e)]; exact k.1.2
    · rw [ite_eq_right e, ite_eq_right fun e' => e (h1.mpr e')]; exact clLookup_rel h hu hv k.2

/-- A copy: it is created first, and filled after its properties have been copied (steps 1.d and 1.e of sec-snapshot-clone). -/
theorem tm_new {o1 o2 : HObj Prim} (n1 : NoF o1) (n2 : NoF o2) (ho : OR T S o1 o2) {m1 m2 : XV → MM (List (PKey × XV) × CSt Prim)}
    (hU : U1 T (M.bind (allocObj o1) fun c => M.bind (m1 c) fun q => M.bind (fillObj (hoIdx c) q.1) fun _ => M.pure (c, q.2))) (hU1 : ∀ c, U1 T (m1 c))
    (hm : ∀ S', S ≤ S' → ∀ v w, VR T S' v w → TM T (LC T) S' (m1 v) (m2 w)) :
    TM T (XC T) S (M.bind (allocObj o1) fun c => M.bind (m1 c) fun q => M.bind (fillObj (hoIdx c) q.1) fun _ => M.pure (c, q.2))
      (M.bind (allocObj o2) fun c => M.bind (m2 c) fun q => M.bind (fillObj (hoIdx c) q.1) fun _ => M.pure (c, q.2)) := by
  refine .of hU fun S' hle h2 q u => ?_
  obtain ⟨a1, a2⟩ := q.push n1 n2 (Mono.up hle ho)
  have hup := up_push (ro := true) (n := T.H.objs.length) q.neat [o1] fun lo hm => absurd (List.mem_singleton.mp hm).symm (n1 lo)
  have hw := (a2.pair _ List.mem_cons_self).1
  let S1 : St := ⟨(S'.m.objs.length, h2.objs.length) :: S'.P, { S'.m with objs := S'.m.objs ++ [o1] }⟩
  let f1 : List (PKey × XV) × CSt Prim → MM (XV × CSt Prim) := fun q => M.bind (fillObj S'.m.objs.length q.1) fun _ => M.pure (.ho S'.m.objs.length, q.2)
  let f2 : List (PKey × XV) × CSt Prim → MM (XV × CSt Prim) := fun q => M.bind (fillObj h2.objs.length q.1) fun _ => M.pure (.ho h2.objs.length, q.2)
  -- the last step fills an object that the evaluation made itself
  have hfill : ∀ q h c, Up true T.H.objs.length S1.m h → Link T.H.objs.length c h → Fi T.C1 true T.H.objs.length h c (dbm (f1 q) h) := by
    intro q h c hh hl
    have := u_fillObj (ro := true) hh.2.1 ((hh.1.own_eq (by simp [S1])).trans hw) q.1
    exact ⟨this.1, hl.up this.1⟩
  have hFi : ∀ c, Link T.H.objs.length c S1.m → Fi T.C1 true T.H.objs.length S1.m c (dbm (M.bind (m1 (.ho S'.m.objs.length)) f1) S1.m) := fun c hl => by
    rw [dbm_bind, bind_rest]
    refine Fi.seq (Fine.dbm (hU1 _) S1.m c hup.2.1 hl) hfill
  refine Runs.stepF (S' := S1) (m := dbm (M.bind (m1 (.ho S'.m.objs.length)) f1)) (p2 := dbm (M.bind (m2 (.ho h2.objs.length)) f2) { h2 with objs := h2.objs ++ [o2] }) a1 hup hFi fun u' => ?_
  rw [dbm_bind, dbm_bind, bind_rest, bind_rest]
  refine Twin.runBind (fun c hl => Fine.dbm (hU1 _) S1.m c hup.2.1 hl) ((hm S1 (St.trans hle a1) _ _ (NewR.vr ⟨_, _, rfl, rfl, List.mem_cons_self⟩)).runs a2 u') hfill (fun _ h => h.elim) ?_
  intro S2 l2 p p' h' hp q' u'' c rs r c' _ hs _ _ _
  obtain ⟨p, st⟩ := p; obtain ⟨p', st'⟩ := p'
  have hmem := l2.1 _ List.mem_cons_self
  obtain ⟨-, -, x, y, e1, e2, e3⟩ := q'.pair _ hmem
  have b := q'.set hmem (o1' := x.fill p) (o2' := y.fill p') e1 e2 (fun v => by cases x <;> simp [HObj.fill]) (fun v => by cases y <;> simp [HObj.fill]) (by
    cases x <;> cases y <;> try exact e3.elim
    · exact ⟨e3.1, hp.1, e3.2.2⟩
    all_goals exact e3)
  simp only [dbm, f1, f2, M.bind, fillObj, M.pure, Prg.bind, dbl, e1, e2] at hs ⊢
  cases hs
  exact ⟨_, .ok _ _, b.1, rfl, ⟨NewR.vr ⟨_, _, rfl, rfl, hmem⟩, Mono.up b.1 hp.2⟩, b.2, fun d => ⟨[], d, .ret _ _, rfl⟩⟩

theorem nofOrd (a : Bool) (ps : List (PKey × XV)) (n : Nat) : NoF (.ord a ps n) := fun _ e => by cases e

/-- The length of an array, as Clone uses it (step 1.d.ii of sec-snapshot-clone). -/
def cntOf (l : XV) : Nat := match l with | .prim q => E0.O.toU32 q | _ => 0

/-- What Clone does with an object that it has not copied yet, by its kind. -/
def cloneO (fuel : Nat) (v orig : XV) (cl : List (XV × XV)) (unc : Nat) (k : Option OKind) (arr : Bool) (da : Nat) : MM (XV × CSt Prim) :=
  let rc : XV → CSt Prim → MM (XV × CSt Prim) := fun x st => clone E0 fuel x .undef st
  let add : XV → List (XV × XV) := fun c => (v, c) :: (if orig = .undef then cl else (orig, c) :: cl)
  if k = some .map then M.bind (allocObj (.mapOf v)) fun c => M.pure (c, (cl, unc))
  else if k = some .set then M.bind (allocObj (.setOf v)) fun c => M.pure (c, (cl, unc))
  else if arr then M.bind (vGet E0 v PKey.length) fun l => M.bind (allocObj (.ord true [] (cntOf l))) fun c =>
    M.bind (cloneIdx E0 rc v (List.range (cntOf l)) [] (add c, unc)) fun q => M.bind (fillObj (hoIdx c) q.1) fun _ => M.pure (c, q.2)
  else if k = some .plain then M.bind (allocObj (.ord false [] 0)) fun c => M.bind (vKeys E0 v) fun ks =>
    M.bind (cloneKeys E0 rc v ks [] (add c, unc)) fun q => M.bind (fillObj (hoIdx c) q.1) fun _ => M.pure (c, q.2)
  else if k = some .date then M.bind (allocObj (.dateOf da)) fun c => M.pure (c, (cl, unc))
  else M.pure (v, (cl, unc + 1))

theorem clone_eq (fuel : Nat) (v orig : XV) (cl : List (XV × XV)) (unc : Nat) (h : HH) (h1 : v ≠ .undef) (h3 : ∀ p, v ≠ .prim p) :
    clone E0 (fuel + 1) v orig (cl, unc) h = match clLookup cl v with
      | some c => M.pure (c, (cl, unc)) h
      | none => cloneO fuel v orig cl unc (vKind E0 h v) (vIsArray E0 h v) (dateAddr h v) h := by
  cases v
  case undef => exact absurd rfl h1
  case prim p => exact absurd rfl (h3 p)
  case ext a => simp only [clone]; cases clLookup cl (.ext a) <;> rfl
  all_goals
    simp only [clone, M.bind_eq, M.pure_eq]
    cases clLookup cl _ with
    | some c => rfl
    | none =>
      simp only [cloneO]
      generalize vKind E0 h _ = k
      cases k with
      | none => simp only [reduceCtorEq, ite_false]; split <;> first | rfl | exact congrFun (congrArg (M.bind _) (funext fun l => by cases l <;> rfl)) h
      | some k =>
        cases k <;> simp only [reduceCtorEq, ite_false, ite_true, Option.some.injEq] <;> first
          | rfl
          | (split <;> first | rfl | exact congrFun (congrArg (M.bind _) (funext fun l => by cases l <;> rfl)) h)

theorem kind_map {h : HH} {v : XV} (hk : vKind E0 h v = some .map) : NoF (.mapOf v) := fun _ e => by cases e; cases hk

theorem u_cloneO (fuel : Nat) (v orig : XV) (cl : List (XV × XV)) (unc : Nat) (k : Option OKind) (arr : Bool) (da : Nat) (hk : k = some .map → NoF (.mapOf v)) :
    U1 T (cloneO fuel v orig cl unc k arr da) := by
  have hrc : ∀ x st, U1 T (clone E0 fuel x .undef st) := fun x st => u_clone fuel x .undef st
  have := u_cloneIdx (ro := true) (n := T.H.objs.length) _ hrc; have := u_cloneKeys (ro := true) (n := T.H.objs.length) _ hrc
  have := @u_vGet true T.H.objs.length; have := @u_vKeys true T.H.objs.length
  unfold cloneO
  dsimp only
  split
  · exact .bind (fun _ => .pure _) (.allocObj _ (hk ‹_›))
  split
  · u_auto
  split
  · exact .bind (fun l => u_new _ (by intro _ e; cases e) (fun _ => by u_auto) fun i r h hh hi => u_fillObj hh hi r.1) (by u_auto)
  split
  · exact u_new2 _ (by intro _ e; cases e) (fun _ => by u_auto) (fun _ _ => by u_auto) fun i r h hh hi => u_fillObj hh hi r.1
  u_auto

theorem nilR {S : St} : PsR T S [] [] := trivial
theorem orNil {S : St} (a : Bool) (n : Nat) : OR T S (.ord a [] n) (.ord a [] n) := ⟨rfl, trivial, rfl⟩

theorem tm_clone : ∀ (fuel : Nat) (S : St) (v w orig orig' : XV) (st st' : CSt Prim), VR T S v w → VR T S orig orig' → CS T S st st' →
    TM T (XC T) S (clone E0 fuel v orig st) (clone E0 fuel w orig' st')
  | 0, _, _, _, _, _, _, _, _, _, hs => .pure ⟨trivial, hs⟩
  | fuel + 1, S, v, w, orig, orig', (cl, unc), (cl', unc'), hv, ho, hs => by
    refine .of (u_clone _ _ _ _) fun S' hle h2 q u => ?_
    obtain ⟨hs, he⟩ := hs
    simp only at hs he
    subst he
    have hv' := Mono.up hle hv
    have hs' := Mono.up hle hs
    have ho' := Mono.up hle ho
    by_cases hp : v = .undef ∨ ∃ p, v = .prim p
    · rcases hp with rfl | ⟨p, rfl⟩ <;> cases w <;> simp only [VR] at hv
      · exact TM.runs (.pure ⟨trivial, hs', rfl⟩) q u
      · subst hv; exact TM.runs (.pure ⟨rfl, hs', rfl⟩) q u
    have p1 : v ≠ .undef := fun e => hp (.inl e)
    have p2 : ∀ p, v ≠ .prim p := fun p e => hp (.inr ⟨p, e⟩)
    have p3 : w ≠ .undef := by rintro rfl; cases v <;> simp_all [VR]
    have p4 : ∀ p, w ≠ .prim p := by rintro p rfl; cases v <;> simp_all [VR]
    have hl := clLookup_rel q u hv' hs'
    have hd : vKind E0 S'.m v = some .date → dateAddr S'.m v = dateAddr h2 w := by
      cases v <;> cases w <;> simp only [VR] at hv' <;> intro hk <;> try rfl
      · cases hk
      · obtain ⟨o1, o2, e1, e2, e3⟩ := q.obj u (.inl rfl) hv'
        simp only [dateAddr, e1, e2]
        cases o1 <;> cases o2 <;> first | exact e3.elim | rfl | exact e3
    simp only [dbm_at]
    rw [clone_eq fuel v orig cl unc S'.m p1 p2, clone_eq fuel w orig' cl' unc h2 p3 p4, ← vKind_rel q u hv', ← vIsArray_rel q u hv']
    have hmap := kind_map (h := S'.m) (v := v)
    have hmap' : vKind E0 S'.m v = some .map → NoF (.mapOf w) := fun hk => kind_map (h := h2) ((vKind_rel q u hv') ▸ hk)
    revert hl
    cases clLookup cl v <;> cases clLookup cl' w <;> intro hl <;> try exact hl.elim
    rotate_left
    · exact TM.runs (.pure ⟨hl, hs', rfl⟩) q u
    dsimp only
    generalize vKind E0 S'.m v = k at hd hmap hmap'
    generalize vIsArray E0 S'.m v = arr
    refine TM.runs (m1 := cloneO fuel v orig cl unc k arr (dateAddr S'.m v)) (m2 := cloneO fuel w orig' cl' unc k arr (dateAddr h2 w)) ?_ q u
    have hrc : ∀ x st, U1 T (clone E0 fuel x .undef st) := fun x st => u_clone fuel x .undef st
    have hrc' : ∀ S1, S' ≤ S1 → ∀ x y st st', VR T S1 x y → CS T S1 st st' → TM T (XC T) S1 (clone E0 fuel x .undef st) (clone E0 fuel y .undef st') :=
      fun S1 _ x y st st' hx hst => tm_clone fuel S1 x y .undef .undef st st' hx trivial hst
    have hu1 := u_cloneIdx (ro := true) (n := T.H.objs.length) _ hrc; have hu2 := u_cloneKeys (ro := true) (n := T.H.objs.length) _ hrc
    have hu3 := @u_vGet true T.H.objs.length; have hu4 := @u_vKeys true T.H.objs.length
    have hadd : ∀ S1, S' ≤ S1 → ∀ c c', VR T S1 c c' → CS T S1 ((v, c) :: (if orig = .undef then cl else (orig, c) :: cl), unc) ((w, c') :: (if orig' = .undef then cl' else (orig', c') :: cl'), unc) := by
      intro S1 l1 c c' hc
      refine ⟨⟨⟨Mono.up l1 hv', hc⟩, ?_⟩, rfl⟩
      by_cases e : orig = .undef
      · have e' : orig' = .undef := by subst e; cases orig' <;> first | rfl | exact ho'.elim
        rw [ite_eq_left e, ite_eq_left e']; exact Mono.up l1 hs'
      · have e' : orig' ≠ .undef := by rintro rfl; cases orig <;> first | exact e rfl | exact ho'.elim
        rw [ite_eq_right e, ite_eq_right e']; exact ⟨⟨Mono.up l1 ho', hc⟩, Mono.up l1 hs'⟩
    have hend : ∀ S1, S' ≤ S1 → ∀ c c', VR T S1 c c' → TM T (XC T) S1 (M.pure (c, (cl, unc))) (M.pure (c', (cl', unc))) := fun S1 l1 c c' hc => .pure ⟨hc, Mono.up l1 hs', rfl⟩
    have nset : ∀ x : XV, NoF (.setOf x) := fun _ _ e => by cases e
    have ndate : ∀ x : Nat, NoF (.dateOf x) := fun _ _ e => by cases e
    unfold cloneO
    dsimp only
    split
    · exact .bind (fun _ => .pure _) hend (tm_alloc (hmap ‹_›) (hmap' ‹_›) trivial)
    split
    · exact .bind (fun _ => .pure _) hend (tm_alloc (nset _) (nset _) trivial)
    split
    · refine .bind (fun l => u_new _ (nofOrd _ _ _) (fun _ => by u_auto) fun i r h hh hi => u_fillObj hh hi r.1) (fun S1 l1 a b hab => ?_) (tm_vGet hv' PKey.length)
      have e : cntOf a = cntOf b := by
        cases a <;> cases b <;> first | rfl | exact hab.elim | (cases hab; rfl)
      rw [e]
      exact tm_new (nofOrd _ _ _) (nofOrd _ _ _) (orNil _ _) (u_new _ (nofOrd _ _ _) (fun _ => by u_auto) fun i r h hh hi => u_fillObj hh hi r.1) (fun _ => by u_auto)
        fun S2 l2 c c' hc => tm_cloneIdx hrc hrc' hv' _ S2 (St.trans l1 l2) _ _ _ _ nilR (hadd S2 (St.trans l1 l2) c c' hc)
    split
    · simp only [← bind_assoc (vKeys E0 v), ← bind_assoc (vKeys E0 w)]
      refine tm_new (nofOrd _ _ _) (nofOrd _ _ _) (orNil _ _) (u_new _ (nofOrd _ _ _) (fun _ => by u_auto) fun i r h hh hi => u_fillObj hh hi r.1) (fun _ => by u_auto) fun S2 l2 c c' hc => ?_
      refine .bind (fun _ => by u_auto) (fun S3 l3 a b e => ?_) (tm_vKeys (Mono.up l2 hv'))
      cases (show a = b from e)
      exact tm_cloneKeys hrc hrc' hv' _ S3 (St.trans l2 l3) _ _ _ _ nilR (hadd S3 (St.trans l2 l3) c c' (Mono.up l3 hc))
    split
    · exact .bind (fun _ => .pure _) hend (tm_alloc (ndate _) (ndate _) (hd ‹_›))
    · exact .pure ⟨hv', hs', rfl⟩

/-- `$state.snapshot` (sec-snapshot). -/
theorem tm_snapshot (fuel : Nat) (b : Bool) {v w : XV} (hv : VR T S v w) : TM T (VR T) S (snapshot E0 fuel b v) (snapshot E0 fuel b w) := by
  unfold snapshot
  simp only [M.bind_eq, M.pure_eq]
  refine .bind (fun _ => by u_auto) (fun S1 l1 a a' ha => ?_) (tm_clone fuel S v w .undef .undef ([], 0) ([], 0) hv trivial ⟨trivial, rfl⟩)
  obtain ⟨c, cl, unc⟩ := a; obtain ⟨c', cl', unc'⟩ := a'
  obtain ⟨h1, -, h3⟩ := ha
  simp only at h1 h3
  subst h3
  dsimp only
  split
  · exact .bind (fun _ => .pure _) (fun S2 l2 _ _ _ => .pure (Mono.up l2 h1)) (tm_warn _)
  · exact .pure h1

end

end SvelteReactivity.Pkg00Front30
