/-
  Annex D.1, package 00-front-30: every expression does the same in two evaluations, if the signals that the first one read hold the same
  values (conformance.runtime.client; sec-get, sec-updatereaction, reactivity.derived.memo). `evalN_twin` is the theorem; what it says about the
  programs of the store is in `Pkg00Front30Again.lean`.

  Clause references: sec-get, sec-untrack, sec-updatederived, sec-checkmutation, sec-state-fields-runtime-client.
-/
import SvelteReactivity.Pkg00Front30TwinJs

namespace SvelteReactivity.Pkg00Front30

open SvelteReactivity.StateExt
open SvelteReactivity.Pkg04State05 (putKey objSet objDel ordSet ordDel setVarX proxySetX)
open SvelteReactivity.Pkg04State06 (beginRun backTo newRun)

set_option linter.unusedSimpArgs false

section
variable {C : Cx} {T : Two C} {S : St} {α β γ δ : Type} {A : St → α → β → Prop} {B : St → γ → δ → Prop} {h2 : HH}

/-! ## Changes of objects -/

theorem lset_id {α : Type} {o : α} : ∀ {l : List α} {i : Nat}, l[i]? = some o → lset l i o = l
  | _ :: _, 0, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; rw [h]; rfl
  | _ :: l, i + 1, h => by simp only [List.getElem?_cons_succ] at h; simp only [lset, lset_id h]

/-- The operation replaces the object `a` by `g` of it. -/
def Sets (m : MM Unit) (a : Nat) (g : HObj Prim → HObj Prim) : Prop :=
  (∀ h o, h.objs[a]? = some o → m h = .ret (.ok () { h with objs := lset h.objs a (g o) })) ∧ (∀ h, h.objs[a]? = none → m h = .ret (.ok () h)) ∧ ∀ o v, o = .mapOf v ↔ g o = .mapOf v

theorem Sets.step {m : MM Unit} {a : Nat} {g : HObj Prim → HObj Prim} (s : Sets m a g) {f : Unit → J γ} {h : HH} {o : HObj Prim} (ho : h.objs[a]? = some o) :
    bindJ (lift m) f h = f () { h with objs := lset h.objs a (g o) } := by
  unfold bindJ lift
  rw [bind_rest, bind_rest, raw_eq]
  unfold dbm
  rw [s.1 h o ho]
  rfl

/-- What `setEls` does with an object. -/
def elsG (f : List (PKey × XV) → List (PKey × XV)) (o : HObj Prim) : HObj Prim := match Rec.dec o with
  | some r => ({ r with els := f r.els } : Rec).enc
  | none => o

theorem sets_setEls (a : Nat) (f : List (PKey × XV) → List (PKey × XV)) : Sets (setEls a f) a (elsG f) := by
  refine ⟨fun h o ho => ?_, fun h ho => by simp only [setEls, recAt, ho, Option.bind_none], fun o v => ?_⟩
  · simp only [setEls, recAt, ho, Option.bind_some, elsG]
    cases Rec.dec o with
    | some r => rfl
    | none => simp only [lset_id ho]; cases h; rfl
  · unfold elsG
    split
    · rename_i r hr; exact ⟨fun e => (by subst e; cases hr), fun e => (by cases e)⟩
    · exact Iff.rfl

theorem sets_objSet (a : Nat) (k : PKey) (v : XV) : Sets (objSet E0 a k v) a (fun o => ordSet E0 o k v) :=
  ⟨fun h o ho => by simp only [objSet, ho], fun h ho => by simp only [objSet, ho], fun _ _ => ordSet_map⟩

theorem sets_objDel (a : Nat) (k : PKey) : Sets (objDel a k) a (fun o => ordDel o k) :=
  ⟨fun h o ho => by simp only [objDel, ho], fun h ho => by simp only [objDel, ho], fun _ _ => ordDel_map⟩

theorem elsG_rel {f1 f2 : List (PKey × XV) → List (PKey × XV)} (hf : ∀ ps qs, PsR T S ps qs → PsR T S (f1 ps) (f2 qs)) {o1 o2 : HObj Prim} (ho : OR T S o1 o2) :
    OR T S (elsG f1 o1) (elsG f2 o2) := by
  have := dec_rel ho
  unfold elsG
  revert this
  cases Rec.dec o1 <;> cases Rec.dec o2 <;> intro h <;> try exact h.elim
  · exact ho
  · exact or_enc ⟨h.1, h.2.1, hf _ _ h.2.2⟩

theorem ordSet_rel {k : PKey} {v w : XV} (hv : VR T S v w) {o1 o2 : HObj Prim} (ho : OR T S o1 o2) : OR T S (ordSet E0 o1 k v) (ordSet E0 o2 k w) := by
  cases o1 <;> cases o2 <;> try exact ho.elim
  · rename_i arr ps n _ qs _
    obtain ⟨rfl, ho, rfl⟩ := ho
    simp only [ordSet]
    split
    · cases v <;> cases w <;> try exact hv.elim
      case prim.prim p q =>
        cases (show p = q from hv)
        exact ⟨rfl, filter_rel ho fun k => match k with | .idx n => decide (n < E0.O.toU32 p) | _ => true, rfl⟩
      all_goals exact ⟨rfl, ho, rfl⟩
    · exact ⟨rfl, putKey_rel ho k hv, rfl⟩
  all_goals exact ho

theorem ordDel_rel {k : PKey} {o1 o2 : HObj Prim} (ho : OR T S o1 o2) : OR T S (ordDel o1 k) (ordDel o2 k) := by
  cases o1 <;> cases o2 <;> try exact ho.elim
  · obtain ⟨rfl, ho, rfl⟩ := ho
    simp only [ordDel]
    split
    · exact ⟨rfl, ho, rfl⟩
    · exact ⟨rfl, filter_rel ho fun x => decide (x ≠ k), rfl⟩
  all_goals exact ho

/-- A change of an object: both evaluations may change it, or the first one ends with `ban`. -/
theorem TJ.onto {v : XV} {a b : Nat} (hv : v = .ho a ∨ v = .ext a) (hr : AR T S v a b) {m1 m2 : MM Unit} {g1 g2 : HObj Prim → HObj Prim} (s1 : Sets m1 a g1) (s2 : Sets m2 b g2)
    (hg : ∀ S', S ≤ S' → ∀ o1 o2, OR T S' o1 o2 → OR T S' (g1 o1) (g2 o2)) {f1 : Unit → J γ} {f2 : Unit → J δ} (hF : ∀ u, F1 T (f1 u))
    (hf : ∀ S', S ≤ S' → TJ T B S' (f1 ()) (f2 ())) : TJ T B S (T.C1.onto a (Pkg00Front30.bindJ (Pkg00Front30.lift m1) f1)) (T.C2.onto b (Pkg00Front30.bindJ (Pkg00Front30.lift m2) f2)) := by
  have hup : ∀ h, Neat h → (true = true → Own T.H.objs.length h a = true) → UA true T.H.objs.length h m1 := by
    intro h hh ho
    cases hoa : h.objs[a]? with
    | some o => unfold UA; rw [s1.1 h o hoa]; exact ⟨up_obj hh hoa (s1.2.2 o) ho, fun _ => trivial⟩
    | none => unfold UA; rw [s1.2.1 h hoa]; exact ⟨.refl hh, fun _ => trivial⟩
  refine Twin.look (.onto (mode1 T) hup hF) fun S' l h2 q u => ?_
  have hr' : AR T S' v a b := by
    rcases hv with rfl | rfl
    · exact Mono.up (A := VR T) (a := .ho a) (b := .ho b) l hr
    · exact Mono.up (A := VR T) (a := .ext a) (b := .ext b) l hr
  show Runs _ _ _ _ ((if T.C1.may S'.m a then _ else _ : J γ) S'.m) ((if T.C2.may h2 b then _ else _ : J δ) h2)
  rcases hr' with ⟨rfl, hk, ha⟩ | hp
  · have := (See.kept u (hv.imp (· ▸ hk) (· ▸ hk)) ha).1
    rw [ite_eq_right (show ¬ T.C1.may S'.m a = true from fun h => by rw [show T.C1.may S'.m a = Own T.H.objs.length S'.m a from rfl, this] at h; cases h)]
    exact TJ.ban.run S' (St.refl _) h2 q u
  · obtain ⟨w1, w2, o1, o2, e1, e2, e3⟩ := q.pair _ hp
    have w3 : T.C2.may h2 b = true := by
      show Own T.G.objs.length h2 b = true
      simp only [Own, q.un2 b w2 (lt_of_getElem?_some e2), Bool.not_false, Bool.and_true, decide_eq_true_eq]
      exact w2
    rw [ite_eq_left (show T.C1.may S'.m a = true from w1), ite_eq_left w3, s1.step e1, s2.step e2]
    obtain ⟨k1, k2⟩ := q.set hp e1 e2 (s1.2.2 o1) (s2.2.2 o2) (hg S' l o1 o2 e3)
    have hu := up_obj (ro := true) (n := T.H.objs.length) q.neat e1 (s1.2.2 o1) fun _ => w1
    exact Runs.stepF k1 hu (fun c hl => hF () _ c hu.2.1 hl) fun u' => (hf _ (St.trans l k1)).run _ (St.refl _) _ k2 u'

theorem TJ.onto' {v : XV} {a b : Nat} (hv : v = .ho a ∨ v = .ext a) (hr : AR T S v a b) {m1 m2 : MM Unit} {g1 g2 : HObj Prim → HObj Prim} (s1 : Sets m1 a g1) (s2 : Sets m2 b g2)
    (hg : ∀ S', S ≤ S' → ∀ o1 o2, OR T S' o1 o2 → OR T S' (g1 o1) (g2 o2)) : TJ T EqR S (T.C1.onto a (Pkg00Front30.lift m1)) (T.C2.onto b (Pkg00Front30.lift m2)) := by
  have : ∀ m : MM Unit, Pkg00Front30.lift m = Pkg00Front30.bindJ (Pkg00Front30.lift m) okJ := by
    intro m
    funext h
    unfold Pkg00Front30.bindJ
    rw [bind_rest, prg_ret]
    funext r
    rcases r with ⟨_ | _, _⟩ | _ <;> rfl
  rw [this m1, this m2]
  exact TJ.onto hv hr s1 s2 hg (fun _ => .ok _) fun _ _ => TJ.ok (A := EqR) rfl

/-! ## The operations of the language -/

/-- An equal answer on both sides. -/
theorem TJ.eq {a b : α} (h : a = b) : TJ T EqR S (okJ a) (okJ b) := .ok (A := EqR) h

theorem opt_undef {v w : Option XV} (h : OptR (VR T) S v w) : VR T S (v.getD .undef) (w.getD .undef) := by
  cases v <;> cases w <;> first | exact h.elim | exact h | trivial

/-- The property on the prototype chain. -/
theorem findP_rel (q : See T S h2) (u : Rest T S.m) (k : PKey) : ∀ (n : Nat) {a b : Nat}, VR T S (.ext a) (.ext b) → OptR (VR T) S (findP S.m k n a) (findP h2 k n b)
  | 0, _, _, _ => trivial
  | n + 1, a, b, hv => by
    have h1 := rec_rel q u hv
    unfold findP
    revert h1
    cases recAt S.m a <;> cases recAt h2 b <;> intro h1 <;> try exact h1.elim
    · trivial
    rename_i r1 r2
    dsimp only
    have h3 := propOf_rel h1.2.2 k
    revert h3
    cases propOf r1.els k <;> cases propOf r2.els k <;> intro h3 <;> try exact h3.elim
    · dsimp only
      have h4 := propOf_rel h1.2.2 clsK
      revert h4
      cases propOf r1.els clsK <;> cases propOf r2.els clsK <;> intro h4 <;> try exact h4.elim
      · trivial
      rename_i c c'
      cases c <;> cases c' <;> first | exact h4.elim | exact findP_rel q u k n h4 | trivial
    · exact h3

theorem onChain_rel (q : See T S h2) (u : Rest T S.m) {p p' : XV} (hp : VR T S p p') : ∀ (n : Nat) {v w : XV}, VR T S v w → onChain S.m p n v = onChain h2 p' n w
  | 0, _, _, _ => rfl
  | n + 1, v, w, hv => by
    cases v <;> cases w <;> try exact hv.elim
    case ext.ext a b =>
      have h1 := rec_rel q u hv
      unfold onChain
      revert h1
      cases recAt S.m a <;> cases recAt h2 b <;> intro h1 <;> try exact h1.elim
      · rfl
      rename_i r1 r2
      dsimp only
      have h4 := propOf_rel h1.2.2 clsK
      revert h4
      cases propOf r1.els clsK <;> cases propOf r2.els clsK <;> intro h4 <;> try exact h4.elim
      · rfl
      · dsimp only
        rw [onChain_rel q u hp n h4, decide_eq_decide.mpr (q.one u h4 hp)]
    all_goals rfl

theorem slotOf_rel (q : See T S h2) (u : Rest T S.m) {t t' : XV} (ht : VR T S t t') (s : Nat) : OptR (VR T) S (slotOf S.m t s) (slotOf h2 t' s) := by
  cases t <;> cases t' <;> try exact ht.elim
  case ext.ext a b =>
    have h1 := rec_rel q u ht
    unfold slotOf
    dsimp only
    revert h1
    cases recAt S.m a <;> cases recAt h2 b <;> intro h1 <;> first | exact h1.elim | exact True.intro | exact propOf_rel h1.2.2 _
  all_goals trivial

theorem recP_rel (q : See T S h2) (u : Rest T S.m) {t t' : XV} (ht : VR T S t t') (k : PKey) : VR T S (recP S.m t k) (recP h2 t' k) := by
  cases t <;> cases t' <;> try exact ht.elim
  case ext.ext a b =>
    have h1 := rec_rel q u ht
    unfold recP
    dsimp only
    revert h1
    cases recAt S.m a <;> cases recAt h2 b <;> intro h1 <;> first | exact h1.elim | exact True.intro | exact opt_undef (propOf_rel h1.2.2 _)
  all_goals trivial

theorem ownV_rel (q : See T S h2) (u : Rest T S.m) {a b : Nat} (ht : VR T S (.ho a) (.ho b)) (k : PKey) : VR T S (ownV S.m a k) (ownV h2 b k) := by
  obtain ⟨o1, o2, e1, e2, e3⟩ := q.obj u (.inl rfl) ht
  unfold ownV
  rw [e1, e2]
  cases o1 <;> cases o2 <;> first | exact e3.elim | exact opt_undef (propOf_rel e3.2.1 _) | trivial

/-- Two classes with the scopes of their members. -/
def CR (T : Two C) (S : St) (x y : Nat × List (PKey × XV) × Scope) : Prop := x.1 = y.1 ∧ PsR T S x.2.1 y.2.1 ∧ PsR T S x.2.2 y.2.2

theorem clsAt_rel (q : See T S h2) (u : Rest T S.m) {t t' : XV} (ht : VR T S t t') : OptR (CR T) S (clsAt S.m t) (clsAt h2 t') := by
  cases t <;> cases t' <;> try exact ht.elim
  case ext.ext a b =>
    have h1 := rec_rel q u ht
    unfold clsAt
    dsimp only
    revert h1
    cases recAt S.m a <;> cases recAt h2 b <;> intro h1 <;> try exact h1.elim
    · exact True.intro
    rename_i r1 r2
    obtain ⟨kd, id, els⟩ := r1; obtain ⟨kd', id', els'⟩ := r2
    obtain ⟨e1, e2, h1⟩ := h1
    simp only at e1 e2 h1
    subst e1 e2
    cases kd <;> try exact True.intro
    dsimp only
    have h4 := propOf_rel h1 ctorK
    revert h4
    cases propOf els ctorK <;> cases propOf els' ctorK <;> intro h4 <;> try exact h4.elim
    · exact True.intro
    rename_i c c'
    cases c <;> cases c' <;> try exact h4.elim
    case ext.ext c c' =>
      dsimp only
      have h5 := rec_rel q u h4
      revert h5
      cases recAt S.m c <;> cases recAt h2 c' <;> intro h5 <;> first | exact h5.elim | exact True.intro | exact ⟨rfl, h1, h5.2.2⟩
    all_goals exact True.intro
  all_goals exact True.intro

theorem TJ.withCell {v w : Option XV} (h : OptR (VR T) S v w) {f1 : Nat → Option XV → J γ} {f2 : Nat → Option XV → J δ} (hF : ∀ a x, F1 T (f1 a x))
    (hf : ∀ S', S ≤ S' → ∀ a b x y, VR T S' (.ho a) (.ho b) → OptR (VR T) S' x y → TJ T B S' (f1 a x) (f2 b y)) : TJ T B S (withCell v f1) (withCell w f2) := by
  cases v <;> cases w <;> try exact h.elim
  · exact .ban
  rename_i v w
  cases v <;> cases w <;> try exact h.elim
  case ho.ho a b =>
    unfold Pkg00Front30.withCell
    refine TJ.withH (.withH fun _ => hF _ _) fun S1 l1 h2 q u => ?_
    have h := Mono.up (A := VR T) (a := .ho a) (b := .ho b) l1 h
    refine hf S1 l1 a b _ _ h ?_
    obtain ⟨o1, o2, e1, e2, e3⟩ := q.obj u (.inl rfl) h
    rw [e1, e2]
    cases o1 <;> cases o2 <;> first | exact e3.elim | exact propOf_rel e3.2.1 _ | trivial
  all_goals exact .ban

/-- [[Delete]]. -/
theorem tj_delV {o o' : XV} (ho : VR T S o o') (k : PKey) : TJ T EqR S (delV T.C1 o k) (delV T.C2 o' k) := by
  cases o <;> cases o' <;> try exact ho.elim
  case undef.undef => exact .typeErr
  case prim.prim p q => exact .typeErr
  case prx.prx => exact .ban
  case ho.ho a b => exact TJ.onto' (.inl rfl) ho (sets_objDel _ _) (sets_objDel _ _) fun S' l o1 o2 h => ordDel_rel h
  case ext.ext a b =>
    exact TJ.onto' (.inr rfl) ho (sets_setEls _ _) (sets_setEls _ _) fun S1 l1 o1 o2 h => elsG_rel (fun ps qs h => filter_rel h fun x => decide (x ≠ k)) h

theorem optSome_rel {ps qs : List (PKey × XV)} (h : PsR T S ps qs) (k : PKey) : (propOf ps k).isSome = (propOf qs k).isSome := by
  have := propOf_rel h k
  revert this
  cases propOf ps k <;> cases propOf qs k <;> intro h <;> first | exact h.elim | rfl

/-- [[HasProperty]]. -/
theorem tj_hasV {o o' : XV} (ho : VR T S o o') (k : PKey) : TJ T EqR S (hasV T.C1 o k) (hasV T.C2 o' k) := by
  have hF := @fine_hasV T.C1 true T.H.objs.length o k
  cases o <;> cases o' <;> try exact ho.elim
  case undef.undef => exact .typeErr
  case prim.prim p q => exact .typeErr
  case prx.prx => exact TJ.lift (tm_vHas ho k)
  case ho.ho => exact TJ.lift (tm_vHas ho k)
  case ext.ext a b =>
    unfold hasV
    refine TJ.withH hF fun S' l h2 q u => .eq ?_
    have h1 := findP_rel q u k C.loops (Mono.up (A := VR T) (a := .ext a) (b := .ext b) l ho)
    revert h1
    show OptR (VR T) S' (findP S'.m k C.loops a) (findP h2 k C.loops b) → (findP S'.m k C.loops a).isSome = (findP h2 k C.loops b).isSome
    cases findP S'.m k C.loops a <;> cases findP h2 k C.loops b <;> intro h <;> first | exact h.elim | rfl

/-- The own enumerable String keys. -/
theorem tj_keysV {o o' : XV} (ho : VR T S o o') : TJ T EqR S (keysV o) (keysV o') := by
  have hF := @fine_keysV T.C1 true T.H.objs.length o
  cases o <;> cases o' <;> try exact ho.elim
  case undef.undef => exact .typeErr
  case prim.prim p q =>
    cases (show p = q from ho)
    cases p <;> first | exact .typeErr | exact .eq rfl
  case prx.prx => exact TJ.lift (tm_vKeys ho)
  case ho.ho => exact TJ.lift (tm_vKeys ho)
  case ext.ext a b =>
    unfold keysV
    refine TJ.withH hF fun S' l h2 q u => .eq ?_
    have h1 := rec_rel q u (Mono.up (A := VR T) (a := .ext a) (b := .ext b) l ho)
    revert h1
    cases recAt S'.m a <;> cases recAt h2 b <;> intro h1 <;> try exact h1.elim
    · rfl
    · rename_i r1 r2
      obtain ⟨kd, id, els⟩ := r1; obtain ⟨kd', id', els'⟩ := r2
      obtain ⟨e1, e2, h1⟩ := h1
      simp only at e1 e2 h1
      subst e1 e2
      cases kd <;> try rfl
      exact keys_rel (filter_rel h1 PKey.isStr)

theorem tj_isArr {v w : XV} (hv : VR T S v w) : TJ T EqR S (isArr v) (isArr w) :=
  TJ.withH (fine_isArr v) fun _ l _ q u => .eq (vIsArray_rel q u (Mono.up l hv))

theorem isFn_rel (q : See T S h2) (u : Rest T S.m) {v w : XV} (hv : VR T S v w) : isFn S.m v = isFn h2 w := by
  cases v <;> cases w <;> try exact hv.elim
  case ext.ext a b =>
    have h1 := rec_rel q u hv
    revert h1
    simp only [isFn]
    cases recAt S.m a <;> cases recAt h2 b <;> intro h1 <;> try exact h1.elim
    · rfl
    · rename_i r1 r2
      obtain ⟨kd, id, els⟩ := r1; obtain ⟨kd', id', els'⟩ := r2
      obtain ⟨e1, e2, h1⟩ := h1
      simp only at e1
      subst e1
      cases kd <;> rfl
  all_goals rfl

theorem typeofV_rel (q : See T S h2) (u : Rest T S.m) {v w : XV} (hv : VR T S v w) : typeofV S.m v = typeofV h2 w := by
  cases v <;> cases w <;> try exact hv.elim
  case prim.prim p p' => cases (show p = p' from hv); cases p <;> rfl
  case ext.ext a b =>
    have h1 := rec_rel q u hv
    revert h1
    simp only [typeofV]
    cases recAt S.m a <;> cases recAt h2 b <;> intro h1 <;> try exact h1.elim
    · rfl
    · rename_i r1 r2
      obtain ⟨kd, id, els⟩ := r1; obtain ⟨kd', id', els'⟩ := r2
      obtain ⟨e1, e2, h1⟩ := h1
      simp only at e1
      subst e1
      cases kd <;> rfl
  all_goals rfl

theorem truthyV_rel {v w : XV} (hv : VR T S v w) : truthyV v = truthyV w := by
  cases v <;> cases w <;> first | exact hv.elim | rfl | (cases (show _ = _ from hv); rfl)

theorem nullish_rel {v w : XV} (hv : VR T S v w) : nullish v = nullish w := by
  cases v <;> cases w <;> first | exact hv.elim | rfl | (cases (show _ = _ from hv); rfl)

/-- Identity, and the comparison of primitives (IsStrictlyEqual). -/
theorem strictV_rel (q : See T S h2) (u : Rest T S.m) {v w v' w' : XV} (hv : VR T S v w) (hv' : VR T S v' w') : strictV v v' = strictV w w' := by
  have h1 := q.one u hv hv'
  cases v <;> cases w <;> try exact hv.elim
  all_goals
    cases v' <;> cases w' <;> try exact hv'.elim
  all_goals first
    | rfl
    | (cases (show _ = _ from hv); cases (show _ = _ from hv'); rfl)
    | (simp only [strictV, xjEq]; simp only [XJ.ext.injEq, XJ.prx.injEq, XJ.ho.injEq] at h1; exact decide_eq_decide.mpr h1)

theorem al_self {l : List XV} (h : ∀ v ∈ l, ∃ p, v = .prim p) : Al (VR T) S l l := by
  induction l with
  | nil => trivial
  | cons v l ih =>
    obtain ⟨p, rfl⟩ := h v List.mem_cons_self
    exact ⟨rfl, ih fun v hv => h v (List.mem_cons_of_mem _ hv)⟩

theorem al_len {l m : List XV} (h : Al (VR T) S l m) : l.length = m.length := by
  induction l generalizing m with
  | nil => cases m with | nil => rfl | cons => exact h.elim
  | cons v l ih => cases m with
    | nil => exact h.elim
    | cons w m => simp only [List.length_cons, ih h.2]

theorem tj_arrJ {l m : List XV} (h : Al (VR T) S l m) : TJ T (VR T) S (arrJ l) (arrJ m) := by
  have key : ∀ {l m : List XV} (i : Nat), Al (VR T) S l m → PsR T S ((l.zipIdx i).map fun q => (.idx q.2, q.1)) ((m.zipIdx i).map fun q => (.idx q.2, q.1)) := by
    intro l
    induction l with
    | nil => intro m i h; cases m with | nil => trivial | cons => exact h.elim
    | cons v l ih => intro m i h; cases m with
      | nil => exact h.elim
      | cons w m => exact ⟨⟨rfl, h.1⟩, ih (i + 1) h.2⟩
  exact TJ.lift (tm_alloc (nofOrd _ _ _) (nofOrd _ _ _) ⟨rfl, key 0 h, al_len h⟩)

theorem tj_obj {ps qs : List (PKey × XV)} (h : PsR T S ps qs) : TJ T (VR T) S (lift (allocObj (.ord false ps 0))) (lift (allocObj (.ord false qs 0))) :=
  TJ.lift (tm_alloc (nofOrd _ _ _) (nofOrd _ _ _) ⟨rfl, h, rfl⟩)

theorem tj_fn {k : Kind} {n : Nat} {ps qs : List (PKey × XV)} (h : PsR T S ps qs) :
    TJ T (fun S a b => VR T S (.ext a) (.ext b)) S (lift (allocRec ⟨k, n, ps⟩)) (lift (allocRec ⟨k, n, qs⟩)) :=
  haveI : Mono (fun S a b => VR T S (.ext a) (.ext b)) := ⟨fun h k => Mono.up (A := VR T) h k⟩
  TJ.lift (tm_allocRec ⟨rfl, rfl, h⟩)

/-! ## Evaluation -/

theorem consR0 {x : PKey} {v w : XV} (hv : VR T S v w) {ρ ρ' : Scope} (hρ : PsR T S ρ ρ') : PsR T S ((x, v) :: ρ) ((x, w) :: ρ') := ⟨⟨rfl, hv⟩, hρ⟩

theorem tj_declC (x : Nat) {v w : XV} (hv : VR T S v w) {ρ ρ' : Scope} (hρ : PsR T S ρ ρ') : TJ T (PsR T) S (declC x v ρ) (declC x w ρ') :=
  .bindJ (fun _ => .ok _) (fun S1 l1 a b h => .ok (A := PsR T) ⟨⟨rfl, h⟩, by up⟩) (tj_obj ⟨⟨rfl, hv⟩, trivial⟩)

/-- What is known about the evaluation with a smaller bound. -/
def EvT (T : Two C) (ev1 ev2 : Run) : Prop := ∀ (S : St) (e : Ex) (ρ ρ' : Scope), PsR T S ρ ρ' → TJ T (VR T) S (ev1 e ρ) (ev2 e ρ')

variable {ev1 ev2 : Run} (hf : ∀ e ρ, F1 T (ev1 e ρ)) (hev : EvT T ev1 ev2)
include hf hev

omit hf in
theorem tj_appE {f f' t t' : XV} (hg : VR T S f f') (ht : VR T S t t') {vs ws : List XV} (hv : Al (VR T) S vs ws) : TJ T (VR T) S (appE ev1 f t vs) (appE ev2 f' t' ws) := by
  refine hev S _ _ _ ⟨⟨rfl, ht⟩, ⟨rfl, hg⟩, ?_⟩
  clear hev hg ht
  induction vs generalizing ws with
  | nil => cases ws with | nil => trivial | cons => exact hv.elim
  | cons v vs ih => cases ws with
    | nil => exact hv.elim
    | cons w ws => exact ⟨⟨rfl, hv.1⟩, ih hv.2⟩

/-- The value of a property for a receiver. -/
theorem tj_useG {t t' v w : XV} (ht : VR T S t t') (hv : VR T S v w) : TJ T (VR T) S (useG ev1 t v) (useG ev2 t' w) := by
  have hF := fine_useG hf t v
  cases v <;> cases w <;> try exact hv.elim
  case ext.ext a b =>
    unfold useG
    refine TJ.withH hF fun S' l h2 q u => ?_
    have ht := Mono.up l ht
    have hv := Mono.up (A := VR T) (a := .ext a) (b := .ext b) l hv
    have h1 := rec_rel q u hv
    revert h1
    cases recAt S'.m a <;> cases recAt h2 b <;> intro h1 <;> try exact h1.elim
    · exact .ok (A := VR T) hv
    rename_i r1 r2
    obtain ⟨kd, id, els⟩ := r1; obtain ⟨kd', id', els'⟩ := r2
    obtain ⟨e1, e2, h1⟩ := h1
    simp only at e1 e2 h1
    subst e1 e2
    cases kd <;> try exact .ok (A := VR T) hv
    · dsimp only
      have h3 := propOf_rel h1 getK
      revert h3
      cases propOf els getK <;> cases propOf els' getK <;> intro h3 <;> try exact h3.elim
      · exact .ok (A := VR T) trivial
      · exact tj_appE hev h3 ht trivial
    · exact TJ.withSig (slotOf_rel q u ht _) (fun s => .lift (u_getVar s)) fun S1 l1 s hs => TJ.lift (tm_getVar hs)
    · exact TJ.withSig (slotOf_rel q u ht _) (fun s => .lift (u_getVar s)) fun S1 l1 s hs => TJ.lift (tm_getVar hs)
    · exact tj_withDer (slotOf_rel q u ht _)
  all_goals exact .ok (A := VR T) hv

/-- [[Get]]. -/
theorem tj_getV {v w : XV} (hv : VR T S v w) (k : PKey) : TJ T (VR T) S (getV T.C1 ev1 v k) (getV T.C2 ev2 w k) := by
  have hF := fine_getV (C := T.C1) hf v k
  cases v <;> cases w <;> try exact hv.elim
  case undef.undef => exact .typeErr
  case prim.prim p q =>
    cases (show p = q from hv)
    cases p with
    | null => exact .typeErr
    | str s =>
      refine TJ.ok (A := VR T) ?_
      split
      · split <;> trivial
      · split <;> trivial
    | _ => exact .ok (A := VR T) trivial
  case prx.prx i j => exact .bindJ (fun _ => fine_useG hf _ _) (fun S1 l1 a b h => tj_useG hf hev (Mono.up l1 hv) h) (TJ.lift (tm_vGet hv k))
  case ho.ho i j => exact .bindJ (fun _ => fine_useG hf _ _) (fun S1 l1 a b h => tj_useG hf hev (Mono.up l1 hv) h) (TJ.lift (tm_vGet hv k))
  case ext.ext a b =>
    unfold getV
    refine TJ.withH hF fun S' l h2 q u => ?_
    have hv := Mono.up (A := VR T) (a := .ext a) (b := .ext b) l hv
    have h1 := findP_rel q u k C.loops hv
    show TJ T (VR T) S' (match findP S'.m k C.loops a with | some v => _ | none => _) (match findP h2 k C.loops b with | some v => _ | none => _)
    revert h1
    cases findP S'.m k C.loops a <;> cases findP h2 k C.loops b <;> intro h1 <;> try exact h1.elim
    · exact .ok (A := VR T) trivial
    · exact tj_useG hf hev hv h1

/-- A write to a property. -/
theorem tj_useS {t t' v w x y : XV} (ht : VR T S t t') (hw : VR T S v w) (hv : VR T S x y) {m1 m2 : J Unit} (ho : ∀ S', S ≤ S' → TJ T EqR S' m1 m2) :
    TJ T EqR S (useS T.C1 ev1 t v x m1) (useS T.C2 ev2 t' w y m2) := by
  have hF := fine_useS (mode1 T) hf t v x (ho S (St.refl S)).fine
  cases v <;> cases w <;> try exact hw.elim
  case ext.ext a b =>
    unfold useS
    refine TJ.withH hF fun S' l h2 q u => ?_
    have h1 := rec_rel q u (Mono.up (A := VR T) (a := .ext a) (b := .ext b) l hw)
    revert h1
    cases recAt S'.m a <;> cases recAt h2 b <;> intro h1 <;> try exact h1.elim
    · exact ho S' l
    rename_i r1 r2
    obtain ⟨kd, id, els⟩ := r1; obtain ⟨kd', id', els'⟩ := r2
    obtain ⟨e1, e2, h1⟩ := h1
    simp only at e1 e2 h1
    subst e1 e2
    cases kd <;> try exact ho S' l
    · dsimp only
      have h3 := propOf_rel h1 setK
      revert h3
      cases propOf els setK <;> cases propOf els' setK <;> intro h3 <;> try exact h3.elim
      · exact .typeErr
      · exact .bindJ (fun _ => .ok _) (fun _ _ _ _ _ => .eq rfl) (tj_appE hev h3 (by up) ⟨by up, trivial⟩)
    · exact TJ.withSig (slotOf_rel q u (by up) _) (fun s => .ban) fun S1 l1 s hs => .ban
    · exact TJ.withSig (slotOf_rel q u (by up) _) (fun s => .ban) fun S1 l1 s hs => .ban
    · exact .ban
  all_goals exact ho S (St.refl S)

/-- [[Set]]. -/
theorem tj_setV {o o' : XV} (ho : VR T S o o') (k : PKey) {v w : XV} (hv : VR T S v w) : TJ T EqR S (setV T.C1 ev1 o k v) (setV T.C2 ev2 o' k w) := by
  have hF := fine_setV (mode1 T) hf o k v
  cases o <;> cases o' <;> try exact ho.elim
  case undef.undef => exact .typeErr
  case prim.prim p q => exact .typeErr
  case prx.prx => exact .ban
  case ho.ho a b =>
    unfold setV
    refine TJ.withH hF fun S' l h2 q u => ?_
    have ho := Mono.up (A := VR T) (a := .ho a) (b := .ho b) l ho
    exact tj_useS hf hev ho (ownV_rel q u ho k) (Mono.up l hv) fun S1 l1 => TJ.onto' (.inl rfl) (Mono.up (A := VR T) (a := .ho a) (b := .ho b) l1 ho)
      (sets_objSet _ _ _) (sets_objSet _ _ _) fun S2 l2 o1 o2 h => ordSet_rel (Mono.up (St.trans l (St.trans l1 l2)) hv) h
  case ext.ext a b =>
    unfold setV
    refine TJ.withH hF fun S' l h2 q u => ?_
    have ho := Mono.up (A := VR T) (a := .ext a) (b := .ext b) l ho
    have hv := Mono.up l hv
    have h1 := rec_rel q u ho
    have gen : TJ T EqR S' (useS T.C1 ev1 (.ext a) ((findP S'.m k C.loops a).getD .undef) v (T.C1.onto a (lift (setEls a fun els => putKey els k v))))
        (useS T.C2 ev2 (.ext b) ((findP h2 k C.loops b).getD .undef) w (T.C2.onto b (lift (setEls b fun els => putKey els k w)))) :=
      tj_useS hf hev ho (opt_undef (findP_rel q u k _ ho)) hv fun S1 l1 => TJ.onto' (.inr rfl) (Mono.up (A := VR T) (a := .ext a) (b := .ext b) l1 ho)
        (sets_setEls _ _) (sets_setEls _ _) fun S2 l2 o1 o2 h => elsG_rel (fun ps qs h => putKey_rel h k (Mono.up (St.trans l1 l2) hv)) h
    revert h1
    cases recAt S'.m a <;> cases recAt h2 b <;> intro h1 <;> try exact h1.elim
    · exact gen
    rename_i r1 r2
    obtain ⟨kd, id, els⟩ := r1; obtain ⟨kd', id', els'⟩ := r2
    obtain ⟨e1, e2, h1⟩ := h1
    simp only at e1 e2 h1
    subst e1 e2
    cases kd <;> first | exact .ban | exact gen

/-- `super[k]`. -/
theorem tj_supV {o o' t t' : XV} (ho : VR T S o o') (ht : VR T S t t') (k : PKey) : TJ T (VR T) S (supV T.C1 ev1 o t k) (supV T.C2 ev2 o' t' k) := by
  refine TJ.withH (fine_supV hf o t k) fun S' l h2 q u => ?_
  have h1 := recP_rel q u (Mono.up l ho) clsK
  revert h1
  cases recP S'.m o clsK <;> cases recP h2 o' clsK <;> intro h1 <;> try exact h1.elim
  case ext.ext a b =>
    have h1 := findP_rel q u k C.loops h1
    show TJ T (VR T) S' (match findP S'.m k C.loops a with | some v => _ | none => _) (match findP h2 k C.loops b with | some v => _ | none => _)
    revert h1
    cases findP S'.m k C.loops a <;> cases findP h2 k C.loops b <;> intro h1 <;> try exact h1.elim
    · exact .ok (A := VR T) trivial
    · exact tj_useG hf hev (Mono.up l ht) h1
  all_goals exact .ok (A := VR T) trivial

theorem tj_readAll {o o' : XV} : ∀ (ks : List PKey) {S : St}, VR T S o o' → TJ T (PsR T) S (readAll T.C1 ev1 o ks) (readAll T.C2 ev2 o' ks)
  | [], _, _ => .ok (A := PsR T) trivial
  | k :: ks, S, ho => by
    have := fine_readAll (C := T.C1) hf o ks
    unfold readAll
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (tj_getV hf hev ho k)
    exact .bindJ (fun _ => .ok _) (fun S2 l2 a b h => .ok (A := PsR T) ⟨⟨rfl, by up⟩, h⟩) (tj_readAll ks (by up))

theorem tj_lenV {o o' : XV} (ho : VR T S o o') : TJ T EqR S (lenV T.C1 ev1 o) (lenV T.C2 ev2 o') :=
  .bindJ (fun _ => .ok _) (fun S1 l1 v w hv => .eq (by cases v <;> cases w <;> first | exact hv.elim | rfl | (cases (show _ = _ from hv); rfl))) (tj_getV hf hev ho _)

theorem tj_itemsA {o o' : XV} : ∀ (f i : Nat) {S : St}, VR T S o o' → TJ T (Al (VR T)) S (itemsA T.C1 ev1 o f i) (itemsA T.C2 ev2 o' f i)
  | 0, _, _, _ => .ban
  | f + 1, i, S, ho => by
    have := fine_itemsA (C := T.C1) hf o f (i + 1); have := fine_getV (C := T.C1) hf o
    unfold itemsA
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 a b e => ?_) (tj_lenV hf hev ho)
    cases (show a = b from e)
    split
    · refine .bindJ (fun _ => by fine_auto) (fun S2 l2 v w hv => ?_) (tj_getV hf hev (by up) _)
      exact .bindJ (fun _ => .ok _) (fun S3 l3 a b h => .ok (A := Al (VR T)) ⟨by up, h⟩) (tj_itemsA f (i + 1) (by up))
    · exact .ok (A := Al (VR T)) trivial

omit hf hev in
theorem isStrV_rel {v w : XV} (hv : VR T S v w) : isStrV v = isStrV w := by
  cases v <;> cases w <;> first | exact hv.elim | rfl | (cases (show _ = _ from hv); rfl)

omit hf hev in
theorem isObj_rel {v w : XV} (hv : VR T S v w) : isObj v = isObj w := by
  cases v <;> cases w <;> first | exact hv.elim | rfl

/-- The values that an iterator gives. -/
theorem tj_drain {it it' nx nx' : XV} : ∀ (f : Nat) (m : Option Nat) {S : St}, VR T S it it' → VR T S nx nx' →
    TJ T (Al (VR T)) S (drain T.C1 ev1 it nx f m) (drain T.C2 ev2 it' nx' f m)
  | 0, _, _, _, _ => .ban
  | f + 1, m, S, h1, h2 => by
    have g1 := fine_drain (C := T.C1) hf it nx f; have g2 := fine_getV (C := T.C1) hf; have g3 := fine_appE (C := T.C1) hf
    have step : ∀ m' : Option Nat, TJ T (Al (VR T)) S (bindJ (appE ev1 nx it []) fun r => if isObj r then
          bindJ (getV T.C1 ev1 r (.str "done")) fun d => if truthyV d then okJ [] else
            bindJ (getV T.C1 ev1 r (.str "value")) fun v => bindJ (drain T.C1 ev1 it nx f m') fun vs => okJ (v :: vs)
        else typeErr) (bindJ (appE ev2 nx' it' []) fun r => if isObj r then
          bindJ (getV T.C2 ev2 r (.str "done")) fun d => if truthyV d then okJ [] else
            bindJ (getV T.C2 ev2 r (.str "value")) fun v => bindJ (drain T.C2 ev2 it' nx' f m') fun vs => okJ (v :: vs)
        else typeErr) := by
      intro m'
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 r r' hr => ?_) (tj_appE hev h2 h1 trivial)
      rw [isObj_rel hr]
      split
      · refine .bindJ (fun _ => by fine_auto) (fun S2 l2 d d' hd => ?_) (tj_getV hf hev hr _)
        rw [truthyV_rel hd]
        split
        · exact .ok (A := Al (VR T)) trivial
        · refine .bindJ (fun _ => by fine_auto) (fun S3 l3 v w hv => ?_) (tj_getV hf hev (by up) _)
          exact .bindJ (fun _ => .ok _) (fun S4 l4 a b h => .ok (A := Al (VR T)) ⟨by up, h⟩) (tj_drain f m' (by up) (by up))
      · exact .typeErr
    rcases m with _ | _ | m
    · exact step none
    · simp only [drain]
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 r r' hr => ?_) (tj_getV hf hev h1 _)
      rw [nullish_rel hr]
      split
      · exact .ok (A := Al (VR T)) trivial
      · refine .bindJ (fun _ => by fine_auto) (fun S2 l2 a b h => ?_) (tj_appE hev hr (by up) trivial)
        rw [isObj_rel h]
        split
        · exact .ok (A := Al (VR T)) trivial
        · exact .typeErr
    · exact step (some m)

theorem tj_itemsV (m : Option Nat) {v w : XV} (hv : VR T S v w) : TJ T (Al (VR T)) S (itemsV T.C1 ev1 m v) (itemsV T.C2 ev2 m w) := by
  have g1 := fine_itemsA (C := T.C1) hf; have g2 := fine_drain (C := T.C1) hf; have g3 := fine_getV (C := T.C1) hf; have g4 := fine_appE (C := T.C1) hf
  have g5 := @fine_isArr T.C1 true T.H.objs.length
  have gen : TJ T (Al (VR T)) S (bindJ (getV T.C1 ev1 v iterK) fun f => if nullish f then bindJ (isArr v) fun b => if b then itemsA T.C1 ev1 v C.loops 0 else typeErr
        else bindJ (appE ev1 f v []) fun it => if isObj it then bindJ (getV T.C1 ev1 it (.str "next")) fun nx => drain T.C1 ev1 it nx C.loops m else typeErr)
      (bindJ (getV T.C2 ev2 w iterK) fun f => if nullish f then bindJ (isArr w) fun b => if b then itemsA T.C2 ev2 w C.loops 0 else typeErr
        else bindJ (appE ev2 f w []) fun it => if isObj it then bindJ (getV T.C2 ev2 it (.str "next")) fun nx => drain T.C2 ev2 it nx C.loops m else typeErr) := by
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 a b h => ?_) (tj_getV hf hev hv _)
    rw [nullish_rel h]
    split
    · refine .bindJ (fun _ => by fine_auto) (fun S2 l2 a b e => ?_) (tj_isArr (by up))
      cases (show a = b from e)
      split
      · exact tj_itemsA hf hev _ 0 (by up)
      · exact .typeErr
    · refine .bindJ (fun _ => by fine_auto) (fun S2 l2 a b h' => ?_) (tj_appE hev h (by up) trivial)
      rw [isObj_rel h']
      split
      · exact .bindJ (fun _ => by fine_auto) (fun S3 l3 _ _ hn => tj_drain hf hev _ m (by up) hn) (tj_getV hf hev h' _)
      · exact .typeErr
  cases v <;> cases w <;> try exact hv.elim
  case undef.undef => exact .typeErr
  case prim.prim p q =>
    cases (show p = q from hv)
    cases p <;> try exact .typeErr
    exact .ok (A := Al (VR T)) (al_self fun v hv => by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hv; exact ⟨_, rfl⟩)
  all_goals exact gen

omit hf in
theorem tj_dflt (d : Option Ex) {ρ ρ' : Scope} (hρ : PsR T S ρ ρ') {v w : XV} (hv : VR T S v w) : TJ T (VR T) S (dflt ev1 d ρ v) (dflt ev2 d ρ' w) := by
  cases v <;> cases w <;> try exact hv.elim
  · cases d with
    | none => exact .ok (A := VR T) trivial
    | some e => exact hev S e ρ ρ' hρ
  all_goals exact .ok (A := VR T) hv

theorem tj_matchP (f : Nat) : ∀ (p : Pt) {S : St} {v w : XV} {ρ ρ' : Scope}, VR T S v w → PsR T S ρ ρ' → TJ T (PsR T) S (matchP T.C1 f ev1 p v ρ) (matchP T.C2 f ev2 p w ρ')
  | .done, _, _, _, _, _, _, hρ => .ok (A := PsR T) hρ
  | .var x, _, _, _, _, _, hv, hρ => .ok (A := PsR T) ⟨⟨rfl, hv⟩, hρ⟩
  | .cell x, _, _, _, _, _, hv, hρ => tj_declC x hv hρ
  | .sig raw x, _, _, _, _, _, _, _ => .ban
  | .prop k d p q, S, v, w, ρ, ρ', hv, hρ => by
    have := fine_matchP (mode1 T) hf f p; have := fine_matchP (mode1 T) hf f q; have := fine_dflt hf
    simp only [matchP]
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 a b h1 => ?_) (tj_getV hf hev hv k)
    refine .bindJ (fun _ => by fine_auto) (fun S2 l2 a b h2 => ?_) (tj_dflt hev d (by up) h1)
    refine .bindJ (fun _ => by fine_auto) (fun S3 l3 a b h3 => ?_) (tj_matchP f p h2 (by up))
    exact tj_matchP f q (by up) h3
  | .elem i d p q, S, v, w, ρ, ρ', hv, hρ => by
    have := fine_matchP (mode1 T) hf f p; have := fine_matchP (mode1 T) hf f q; have := fine_dflt hf; have := fine_getV (C := T.C1) hf v
    simp only [matchP]
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 a b e => ?_) (tj_lenV hf hev hv)
    cases (show a = b from e)
    refine .bindJ (A := VR T) (fun _ => by fine_auto) (fun S2 l2 x y h1 => ?_) (by
      split
      · exact tj_getV hf hev (by up) _
      · exact .ok (A := VR T) trivial)
    refine .bindJ (fun _ => by fine_auto) (fun S3 l3 a b h2 => ?_) (tj_dflt hev d (by up) h1)
    refine .bindJ (fun _ => by fine_auto) (fun S4 l4 a b h3 => ?_) (tj_matchP f p h2 (by up))
    exact tj_matchP f q (by up) h3
  | .restO used p, S, v, w, ρ, ρ', hv, hρ => by
    have := fine_matchP (mode1 T) hf f p; have := fine_readAll (C := T.C1) hf v
    simp only [matchP]
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 a b e => ?_) (tj_keysV hv)
    cases (show a = b from e)
    refine .bindJ (fun _ => by fine_auto) (fun S2 l2 a b h1 => ?_) (tj_readAll hf hev _ (by up))
    exact .bindJ (fun _ => by fine_auto) (fun S3 l3 a b h2 => tj_matchP f p h2 (by up)) (tj_obj h1)
  | .restA i p, S, v, w, ρ, ρ', hv, hρ => by
    have := fine_matchP (mode1 T) hf f p; have := @fine_arrJ T.C1 true T.H.objs.length
    simp only [matchP]
    refine .bindJ (fun _ => by fine_auto) (fun S2 l2 a b h1 => ?_) (tj_itemsA hf hev _ i hv)
    exact .bindJ (fun _ => by fine_auto) (fun S3 l3 a b h2 => tj_matchP f p h2 (by up)) (tj_arrJ h1)
  | .iter m p, S, v, w, ρ, ρ', hv, hρ => by
    have := fine_matchP (mode1 T) hf f p; have := @fine_arrJ T.C1 true T.H.objs.length; have := fine_itemsV (C := T.C1) hf m v
    simp only [matchP]
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 a b e => ?_) (tj_isArr hv)
    cases (show a = b from e)
    split
    · exact tj_matchP f p (by up) (by up)
    · refine .bindJ (fun _ => by fine_auto) (fun S2 l2 a b h1 => ?_) (tj_itemsV hf hev m (by up))
      exact .bindJ (fun _ => by fine_auto) (fun S3 l3 a b h2 => tj_matchP f p h2 (by up)) (tj_arrJ h1)

omit hf hev in
theorem al_head {l m : List XV} (h : Al (VR T) S l m) : VR T S (l.headD .undef) (m.headD .undef) ∧ Al (VR T) S l.tail m.tail := by
  cases l <;> cases m <;> first | exact h.elim | exact ⟨trivial, trivial⟩ | exact h

theorem tj_bindArgs (f : Nat) : ∀ (ps : List (Pt × Option Ex)) (r : Option Nat) {S : St} {vs ws : List XV} {ρ ρ' : Scope}, Al (VR T) S vs ws → PsR T S ρ ρ' →
    TJ T (PsR T) S (bindArgs T.C1 f ev1 ps r vs ρ) (bindArgs T.C2 f ev2 ps r ws ρ')
  | [], none, _, _, _, _, _, _, hρ => .ok (A := PsR T) hρ
  | [], some x, _, _, _, _, _, hv, hρ => .bindJ (fun _ => .ok _) (fun S1 l1 a b h => .ok (A := PsR T) ⟨⟨rfl, h⟩, by up⟩) (tj_arrJ hv)
  | (p, d) :: ps, r, S, vs, ws, ρ, ρ', hv, hρ => by
    have := fine_matchP (mode1 T) hf f p; have := fine_bindArgs (mode1 T) hf f ps r
    unfold bindArgs
    have h0 := al_head hv
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 a b h1 => ?_) (tj_dflt hev d hρ h0.1)
    refine .bindJ (fun _ => by fine_auto) (fun S2 l2 a b h2 => ?_) (tj_matchP hf hev f p h1 (by up))
    exact tj_bindArgs f ps r (by have := h0.2; up) h2

omit hf hev in
theorem tj_fnEnd {m1 m2 : J XV} (h : TJ T (VR T) S m1 m2) : TJ T (VR T) S (fnEnd m1) (fnEnd m2) :=
  Twin.bind (fun r => by rcases r with (_ | _ | _ | _) | a <;> exact .pure _) (fun r e h => by cases e; exact ⟨_, rfl, rfl⟩) (fun S' l a b hab => by
    rcases a with (_ | _ | _ | _) | a <;> rcases b with (_ | _ | _ | _) | b <;> try exact hab.elim
    · exact TJ.end_ hab
    · exact TJ.ok (A := VR T) hab
    · exact TJ.end_ hab
    · exact TJ.ban
    · exact TJ.ok (A := VR T) trivial) h

omit hf hev in
theorem tj_tryJ {m1 m2 : J XV} {f1 f2 : XV → J XV} (hF : ∀ v, F1 T (f1 v)) (h : TJ T (VR T) S m1 m2) (hf : ∀ S', S ≤ S' → ∀ a b, VR T S' a b → TJ T (VR T) S' (f1 a) (f2 b)) :
    TJ T (VR T) S (tryJ m1 f1) (tryJ m2 f2) :=
  Twin.bind (fun r => by rcases r with (_ | _ | _ | _) | a <;> first | exact hF _ | exact .pure _) (fun r e h => by cases e; exact ⟨_, rfl, rfl⟩) (fun S' l a b hab => by
    rcases a with (_ | _ | _ | _) | a <;> rcases b with (_ | _ | _ | _) | b <;> try exact hab.elim
    · exact hf S' l _ _ hab
    · exact TJ.end_ hab
    · exact TJ.end_ hab
    · exact TJ.ban
    · exact TJ.ok (A := VR T) hab) h

omit hf hev in
theorem tj_labJ {l : Nat} {m1 m2 : J XV} (h : TJ T (VR T) S m1 m2) : TJ T (VR T) S (labJ l m1) (labJ l m2) :=
  Twin.bind (fun r => by rcases r with (_ | _ | _ | _) | a <;> dsimp only <;> first | exact .fin _ | exact .ok _ | (split <;> first | exact .ok _ | exact .fin _)) (fun r e h => by cases e; exact ⟨_, rfl, rfl⟩) (fun S' l a b hab => by
    rcases a with (_ | _ | _ | _) | a <;> rcases b with (_ | _ | _ | _) | b <;> try exact hab.elim
    · exact TJ.end_ hab
    · exact TJ.end_ hab
    · cases (show _ = _ from hab)
      dsimp only
      split
      · exact TJ.ok (A := VR T) trivial
      · exact TJ.end_ (A := VR T) rfl
    · exact TJ.ban
    · exact TJ.ok (A := VR T) hab) h

omit hf hev in
theorem tj_finJ {m1 m2 b1 b2 : J XV} (h : TJ T (VR T) S m1 m2) (hb : ∀ S', S ≤ S' → TJ T (VR T) S' b1 b2) : TJ T (VR T) S (finJ m1 b1) (finJ m2 b2) := by
  have hF := (hb S (St.refl S)).fine
  refine Twin.bind (fun r => by rcases r with (_ | _ | _ | _) | a <;> dsimp only <;> first | exact .ban | exact .bindJ (fun _ => .fin _) hF | exact .bindJ (fun _ => .ok _) hF)
    (fun r e h => by cases e; exact ⟨_, rfl, rfl⟩) (fun S' l a b hab => ?_) h
  rcases a with (_ | _ | _ | _) | a <;> rcases b with (_ | _ | _ | _) | b <;> try exact hab.elim
  · exact TJ.bindJ (A := VR T) (fun _ => .fin _) (fun S1 l1 _ _ _ => TJ.end_ (Mono.up (A := VR T) l1 hab)) (hb S' l)
  · exact TJ.bindJ (A := VR T) (fun _ => .fin _) (fun S1 l1 _ _ _ => TJ.end_ (Mono.up (A := VR T) l1 hab)) (hb S' l)
  · exact TJ.bindJ (A := VR T) (fun _ => .fin _) (fun S1 l1 _ _ _ => TJ.end_ hab) (hb S' l)
  · exact TJ.ban
  · exact TJ.bindJ (A := VR T) (fun _ => .ok _) (fun S1 l1 _ _ _ => TJ.ok (A := VR T) (Mono.up (A := VR T) l1 hab)) (hb S' l)

omit hf hev in
theorem tj_loopJ {c1 c2 b1 b2 : J XV} : ∀ (n : Nat) {S : St}, (∀ S', S ≤ S' → TJ T (VR T) S' c1 c2) → (∀ S', S ≤ S' → TJ T (VR T) S' b1 b2) → TJ T (VR T) S (loopJ c1 b1 n) (loopJ c2 b2 n)
  | 0, _, _, _ => .ban
  | n + 1, S, hc, hb => by
    have f1 := (hc S (St.refl S)).fine; have f2 := (hb S (St.refl S)).fine; have f3 := Fine.loopJ f1 f2 n
    unfold loopJ
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hc S (St.refl S))
    rw [truthyV_rel hv]
    split
    · exact .bindJ (fun _ => f3) (fun S2 l2 _ _ _ => tj_loopJ n (fun S' l => hc S' (St.trans l1 (St.trans l2 l))) fun S' l => hb S' (St.trans l1 (St.trans l2 l))) (hb S1 l1)
    · exact .ok (A := VR T) trivial

theorem tj_callF (f c : Nat) {ρ ρ' : Scope} (hρ : PsR T S ρ ρ') {t t' : XV} (ht : VR T S t t') {vs ws : List XV} (hv : Al (VR T) S vs ws) :
    TJ T (VR T) S (callF T.C1 f ev1 c ρ t vs) (callF T.C2 f ev2 c ρ' t' ws) := by
  unfold callF
  dsimp only
  refine tj_fnEnd (.bindJ (fun _ => hf _ _) (fun S1 l1 a b h => hev S1 _ _ _ h) (tj_bindArgs hf hev f _ _ hv ?_))
  show PsR T S (if (C.fns c).arrow = true then ρ else _) (if (C.fns c).arrow = true then ρ' else _)
  split
  · exact hρ
  · exact ⟨⟨rfl, ht⟩, hρ⟩

theorem tj_callV (f : Nat) {g g' : XV} (hg : VR T S g g') {t t' : XV} (ht : VR T S t t') {vs ws : List XV} (hv : Al (VR T) S vs ws) :
    TJ T (VR T) S (callV T.C1 f ev1 g t vs) (callV T.C2 f ev2 g' t' ws) := by
  refine TJ.withH (fine_callV (mode1 T) hf f g t vs) fun S' l h2 q u => ?_
  replace hg := Mono.up l hg
  cases g <;> cases g' <;> try exact hg.elim
  case ext.ext a b =>
    have h1 := rec_rel q u hg
    dsimp only
    revert h1
    cases recAt S'.m a <;> cases recAt h2 b <;> intro h1 <;> try exact h1.elim
    · exact .typeErr
    · rename_i r1 r2
      obtain ⟨kd, id, els⟩ := r1; obtain ⟨kd', id', els'⟩ := r2
      obtain ⟨e1, e2, h1⟩ := h1
      simp only at e1 e2 h1
      subst e1 e2
      cases kd <;> try exact .typeErr
      exact tj_callF hf hev f id h1 (by up) (by up)
  all_goals exact .typeErr

omit hf hev in
theorem tj_onlyP {v w : XV} (hv : VR T S v w) : TJ T EqR S (onlyP v) (onlyP w) := by
  cases v <;> cases w <;> try exact hv.elim
  case undef.undef => exact .eq rfl
  case prim.prim p q => cases (show p = q from hv); exact .eq rfl
  all_goals exact .typeErr

omit hf hev in
theorem tj_primS (p : Option Prim) : TJ T EqR S (primS p) (primS p) := by
  cases p with
  | none => exact .eq rfl
  | some p => unfold primS; dsimp only; split <;> first | exact .eq rfl | exact .typeErr

theorem tj_stdStr (f : Nat) {v w : XV} (hv : VR T S v w) : TJ T EqR S (stdStr T.C1 f ev1 v) (stdStr T.C2 f ev2 w) := by
  refine TJ.withH (fine_stdStr (mode1 T) hf f v) fun S2 l2 h2 q u => ?_
  replace hv := Mono.up l2 hv
  have e1 := isFn_rel q u hv; have e2 := typeofV_rel q u hv; have e3 := vIsArray_rel q u hv
  have hlib : T.C2.lib (.str "join") = T.C1.lib (.str "join") := rfl
  rw [hlib]
  cases v <;> cases w <;> try exact hv.elim
  case ext.ext a b => dsimp only; rw [e1, e2]; exact .eq rfl
  all_goals
    cases T.C1.lib (.str "join") with
    | none => exact .eq rfl
    | some j =>
      dsimp only
      rw [e3]
      split
      · exact .bindJ (fun _ => fine_onlyP _) (fun S1 l1 a b h => tj_onlyP h) (tj_callF hf hev f j (ρ := []) (ρ' := []) (vs := []) (ws := []) trivial hv trivial)
      · exact .eq rfl

theorem tj_tryP {v w : XV} (hv : VR T S v w) (k : PKey) {a1 a2 b1 b2 : J (Option Prim)} (ha : ∀ S', S ≤ S' → TJ T EqR S' a1 a2) (hb : ∀ S', S ≤ S' → TJ T EqR S' b1 b2) :
    TJ T EqR S (tryP T.C1 ev1 v k a1 b1) (tryP T.C2 ev2 w k a2 b2) := by
  have f1 := (ha S (St.refl S)).fine; have f2 := (hb S (St.refl S)).fine
  have f3 := fine_appE (C := T.C1) hf; have f4 := @fine_onlyP T.C1 true T.H.objs.length
  refine .bindJ (fun _ => by fine_auto) (fun S1 l1 a b h => ?_) (tj_getV hf hev hv k)
  refine TJ.withH (by fine_auto) fun S2 l2 h2 q u => ?_
  have h := Mono.up l2 h
  have l := St.trans l1 l2
  rw [isFn_rel q u h, nullish_rel h]
  split
  · refine .bindJ (fun _ => by fine_auto) (fun S3 l3 a b h => ?_) (tj_appE hev h (Mono.up l hv) trivial)
    rw [isObj_rel h]
    split
    · exact hb S3 (St.trans l l3)
    · exact tj_onlyP h
  · split
    · exact ha S2 l
    · exact hb S2 l

/-- ToPrimitive. -/
theorem tj_primV (f : Nat) (hint : String) {v w : XV} (hv : VR T S v w) : TJ T EqR S (primV T.C1 f ev1 hint v) (primV T.C2 f ev2 hint w) := by
  have gen : TJ T EqR S (bindJ (getV T.C1 ev1 v primK) fun f' => if nullish f' then
        (if hint = "string" then tryP T.C1 ev1 v (.str "toString") (stdStr T.C1 f ev1 v) (tryP T.C1 ev1 v (.str "valueOf") typeErr typeErr)
         else tryP T.C1 ev1 v (.str "valueOf") (tryP T.C1 ev1 v (.str "toString") (stdStr T.C1 f ev1 v) typeErr) (tryP T.C1 ev1 v (.str "toString") (stdStr T.C1 f ev1 v) typeErr))
        else bindJ (appE ev1 f' v [.prim (.str hint)]) onlyP)
      (bindJ (getV T.C2 ev2 w primK) fun f' => if nullish f' then
        (if hint = "string" then tryP T.C2 ev2 w (.str "toString") (stdStr T.C2 f ev2 w) (tryP T.C2 ev2 w (.str "valueOf") typeErr typeErr)
         else tryP T.C2 ev2 w (.str "valueOf") (tryP T.C2 ev2 w (.str "toString") (stdStr T.C2 f ev2 w) typeErr) (tryP T.C2 ev2 w (.str "toString") (stdStr T.C2 f ev2 w) typeErr))
        else bindJ (appE ev2 f' w [.prim (.str hint)]) onlyP) := by
    have std : ∀ S', S ≤ S' → TJ T EqR S' (stdStr T.C1 f ev1 v) (stdStr T.C2 f ev2 w) := fun S' l => tj_stdStr hf hev f (Mono.up l hv)
    have err : ∀ S', S ≤ S' → TJ T EqR S' (typeErr : J (Option Prim)) (typeErr : J (Option Prim)) := fun _ _ => .typeErr
    have a : ∀ S', S ≤ S' → _ := fun S' l => tj_tryP (S := S') hf hev (Mono.up l hv) (.str "valueOf") (fun S1 l1 => err S1 (St.trans l l1)) fun S1 l1 => err S1 (St.trans l l1)
    have b : ∀ S', S ≤ S' → _ := fun S' l => tj_tryP (S := S') hf hev (Mono.up l hv) (.str "toString") (fun S1 l1 => std S1 (St.trans l l1)) fun S1 l1 => err S1 (St.trans l l1)
    have c : ∀ S', S ≤ S' → _ := fun S' l => tj_tryP (S := S') hf hev (Mono.up l hv) (.str "toString") (fun S1 l1 => std S1 (St.trans l l1)) fun S1 l1 => a S1 (St.trans l l1)
    have d : ∀ S', S ≤ S' → _ := fun S' l => tj_tryP (S := S') hf hev (Mono.up l hv) (.str "valueOf") (fun S1 l1 => b S1 (St.trans l l1)) fun S1 l1 => b S1 (St.trans l l1)
    refine .bindJ (fun x => ?_) (fun S1 l1 x y h => ?_) (tj_getV hf hev hv _)
    · split
      · split
        · exact (c S (St.refl S)).fine
        · exact (d S (St.refl S)).fine
      · exact .bindJ (fun _ => fine_onlyP _) (fine_appE hf _ _ _)
    · rw [nullish_rel h]
      split
      · split
        · exact c S1 l1
        · exact d S1 l1
      · exact .bindJ (fun _ => fine_onlyP _) (fun S2 l2 a b h => tj_onlyP h) (tj_appE hev h (by up) ⟨rfl, trivial⟩)
  cases v <;> cases w <;> try exact hv.elim
  case undef.undef => exact .eq rfl
  case prim.prim p q => cases (show p = q from hv); exact .eq rfl
  all_goals exact gen

/-- ToString. -/
theorem tj_strV (f : Nat) {v w : XV} (hv : VR T S v w) : TJ T EqR S (strV T.C1 f ev1 v) (strV T.C2 f ev2 w) :=
  .bindJ (fun _ => fine_primS _) (fun _ _ a b e => (show a = b from e) ▸ tj_primS a) (tj_primV hf hev f _ hv)

theorem tj_keyV (f : Nat) {v w : XV} (hv : VR T S v w) : TJ T EqR S (keyV T.C1 f ev1 v) (keyV T.C2 f ev2 w) := by
  have := @fine_primS T.C1 true T.H.objs.length
  refine .bindJ (fun _ => by fine_auto) (fun S1 l1 a b e => ?_) (tj_primV hf hev f _ hv)
  cases (show a = b from e)
  split
  · exact .eq rfl
  · exact .bindJ (fun _ => .ok _) (fun _ _ a b e => .eq (by rw [show a = b from e])) (tj_primS _)

theorem tj_looseV (f : Nat) {a a' b b' : XV} (ha : VR T S a a') (hb : VR T S b b') : TJ T EqR S (looseV T.C1 f ev1 a b) (looseV T.C2 f ev2 a' b') := by
  have := fine_primV (mode1 T) hf f
  unfold looseV
  rw [nullish_rel ha, nullish_rel hb, isObj_rel ha, isObj_rel hb]
  split
  · exact .eq rfl
  split
  · refine Twin.pureI fun S' l h2 q u => ?_
    have h := strictV_rel q u (Mono.up l ha) (Mono.up l hb)
    revert h
    cases a <;> cases a' <;> try exact ha.elim
    all_goals cases b <;> cases b' <;> try exact hb.elim
    all_goals first
      | exact fun h => h
      | (intro _; cases (show _ = _ from ha); cases (show _ = _ from hb); exact rfl)
  · refine .bindJ (fun _ => by fine_auto) (fun S1 l1 p p' e => ?_) (tj_primV hf hev f _ ha)
    cases (show p = p' from e)
    refine .bindJ (fun _ => by fine_auto) (fun S2 l2 q q' e => ?_) (tj_primV hf hev f _ (by up))
    cases (show q = q' from e)
    exact .eq rfl

omit hf hev in
theorem tj_instV {a a' b b' : XV} (ha : VR T S a a') (hb : VR T S b b') : TJ T (VR T) S (instV T.C1 a b) (instV T.C2 a' b') := by
  refine TJ.withH (fine_instV a b) fun S' l h2 q u => ?_
  replace hb := Mono.up l hb
  cases b <;> cases b' <;> try exact hb.elim
  case ext.ext b b' =>
    have h1 := rec_rel q u hb
    dsimp only
    revert h1
    cases recAt S'.m b <;> cases recAt h2 b' <;> intro h1 <;> try exact h1.elim
    · exact .typeErr
    rename_i r1 r2
    obtain ⟨kd, id, els⟩ := r1; obtain ⟨kd', id', els'⟩ := r2
    obtain ⟨e1, e2, h1⟩ := h1
    simp only at e1 e2 h1
    subst e1 e2
    cases kd <;> try exact .typeErr
    exact .ok (A := VR T) (congrArg (fun x : Bool => Prim.bool x) (onChain_rel q u (opt_undef (propOf_rel h1 protoK)) C.loops (Mono.up l ha)))
  all_goals exact .typeErr

theorem tj_binV (f : Nat) (op : String) {a a' b b' : XV} (ha : VR T S a a') (hb : VR T S b b') : TJ T (VR T) S (binV T.C1 f ev1 op a b) (binV T.C2 f ev2 op a' b') := by
  have := fine_primV (mode1 T) hf f
  unfold binV
  split
  · exact Twin.pureI fun S' l h2 q u => (congrArg (fun x : Bool => Prim.bool x) (strictV_rel q u (Mono.up l ha) (Mono.up l hb)) : Prim.bool (strictV a b) = .bool (strictV a' b'))
  split
  · exact Twin.pureI fun S' l h2 q u => (congrArg (fun x : Bool => Prim.bool !x) (strictV_rel q u (Mono.up l ha) (Mono.up l hb)) : Prim.bool (!strictV a b) = .bool (!strictV a' b'))
  split
  · exact .bindJ (fun _ => .ok _) (fun S1 l1 a b e => .ok (A := VR T) (by rw [show a = b from e]; exact rfl)) (tj_looseV hf hev f ha hb)
  split
  · exact .bindJ (fun _ => .ok _) (fun S1 l1 a b e => .ok (A := VR T) (by rw [show a = b from e]; exact rfl)) (tj_looseV hf hev f ha hb)
  split
  · exact tj_instV ha hb
  dsimp only
  refine .bindJ (fun _ => by fine_auto) (fun S1 l1 p p' e => ?_) (tj_primV hf hev f _ ha)
  cases (show p = p' from e)
  refine .bindJ (fun _ => by fine_auto) (fun S2 l2 q q' e => ?_) (tj_primV hf hev f _ (by up))
  cases (show q = q' from e)
  split
  · exact .ok (A := VR T) rfl
  · exact .throwN _ _

theorem tj_unV (f : Nat) (op : String) {v w : XV} (hv : VR T S v w) : TJ T (VR T) S (unV T.C1 f ev1 op v) (unV T.C2 f ev2 op w) := by
  unfold unV
  split
  · rw [truthyV_rel hv]; exact .ok (A := VR T) rfl
  split
  · exact TJ.withH (by fine_auto) fun S1 l1 h2 q u => .ok (A := VR T) (by rw [typeofV_rel q u (Mono.up l1 hv)]; exact rfl)
  split
  · exact .ok (A := VR T) trivial
  refine .bindJ (fun _ => by fine_auto) (fun S1 l1 p p' e => ?_) (tj_primV hf hev f _ hv)
  cases (show p = p' from e)
  split
  · split
    · exact .ok (A := VR T) rfl
    · split
      · exact .ok (A := VR T) rfl
      · exact .typeErr
  · split
    · exact .ok (A := VR T) rfl
    · exact .typeErr
  · exact .ok (A := VR T) rfl

theorem tj_listV (f : Nat) : ∀ (es : List (Bool × Ex)) {S : St} {ρ ρ' : Scope}, PsR T S ρ ρ' → TJ T (Al (VR T)) S (listV T.C1 f ev1 ρ es) (listV T.C2 f ev2 ρ' es)
  | [], _, _, _, _ => .ok (A := Al (VR T)) trivial
  | (sp, e) :: es, S, ρ, ρ', hρ => by
    have := fine_listV hf f ρ es; have := fine_itemsV (C := T.C1) hf
    unfold listV
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S e _ _ hρ)
    refine .bindJ (A := Al (VR T)) (fun _ => by fine_auto) (fun S2 l2 a b h2 => ?_) (by
      split
      · exact tj_itemsV hf hev none hv
      · exact .ok (A := Al (VR T)) ⟨hv, trivial⟩)
    exact .bindJ (fun _ => .ok _) (fun S3 l3 a b h3 => .ok (A := Al (VR T)) (append_rel (by up) h3)) (tj_listV f es (by up))

omit hf hev in
theorem foldl_rel : ∀ {kvs kws ps qs : List (PKey × XV)}, PsR T S kvs kws → PsR T S ps qs →
    PsR T S (kvs.foldl (fun a q => putKey a q.1 q.2) ps) (kws.foldl (fun a q => putKey a q.1 q.2) qs)
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | (k, v) :: _, (k', w) :: _, _, _, h, h' => by
    obtain ⟨⟨h1, h3⟩, h4⟩ := h
    simp only at h1 h3
    subst h1
    have := foldl_rel h4 (putKey_rel h' k h3)
    exact this

theorem tj_propsV (f : Nat) : ∀ (kvs : List (Option Ex × Ex)) {S : St} {ρ ρ' : Scope} {ps qs : List (PKey × XV)}, PsR T S ρ ρ' → PsR T S ps qs →
    TJ T (PsR T) S (propsV T.C1 f ev1 ρ kvs ps) (propsV T.C2 f ev2 ρ' kvs qs)
  | [], _, _, _, _, _, _, h => .ok (A := PsR T) h
  | (some k, e) :: r, S, ρ, ρ', ps, qs, hρ, h => by
    have := fine_propsV (mode1 T) hf f ρ r; have := fine_keyV (mode1 T) hf f
    unfold propsV
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S k _ _ hρ)
    refine .bindJ (fun _ => by fine_auto) (fun S2 l2 a b e' => ?_) (tj_keyV hf hev f hv)
    cases (show a = b from e')
    refine .bindJ (fun _ => by fine_auto) (fun S3 l3 v w hv => ?_) (hev S2 e _ _ (by up))
    exact tj_propsV f r (by up) (putKey_rel (by up) a hv)
  | (none, e) :: r, S, ρ, ρ', ps, qs, hρ, h => by
    have := fine_propsV (mode1 T) hf f ρ r; have := @fine_keysV T.C1 true T.H.objs.length; have := fine_readAll (C := T.C1) hf
    unfold propsV
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S e _ _ hρ)
    rw [nullish_rel hv]
    split
    · exact tj_propsV f r (by up) (by up)
    · refine .bindJ (fun _ => by fine_auto) (fun S2 l2 a b e' => ?_) (tj_keysV hv)
      cases (show a = b from e')
      refine .bindJ (fun _ => by fine_auto) (fun S3 l3 a b h3 => ?_) (tj_readAll hf hev _ (by up))
      exact tj_propsV f r (by up) (foldl_rel h3 (by up))

omit hf hev in
theorem tj_halfJ {ρ ρ' : Scope} (hρ : PsR T S ρ ρ') (k : PKey) (f : Option Nat) : TJ T (PsR T) S (halfJ ρ k f) (halfJ ρ' k f) := by
  cases f with
  | none => exact .ok (A := PsR T) trivial
  | some f => exact .bindJ (fun _ => .ok _) (fun S1 l1 a b h => .ok (A := PsR T) ⟨⟨rfl, h⟩, trivial⟩) (tj_fn hρ)

omit hf hev in
theorem tj_memJ {ρ ρ' : Scope} (hρ : PsR T S ρ ρ') (m : MemK) : TJ T (VR T) S (memJ ρ m) (memJ ρ' m) := by
  have := @fine_halfJ T.C1 true T.H.objs.length
  cases m with
  | meth f => exact .bindJ (fun _ => .ok _) (fun S1 l1 a b h => .ok (A := VR T) h) (tj_fn hρ)
  | acc g s =>
    unfold memJ
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 a b h => ?_) (tj_halfJ hρ _ g)
    refine .bindJ (fun _ => by fine_auto) (fun S2 l2 a b h' => ?_) (tj_halfJ (by up) _ s)
    exact .bindJ (fun _ => .ok _) (fun S1 l1 a b h => .ok (A := VR T) h) (tj_fn (append_rel (by up) h'))

omit hf hev in
theorem tj_memsJ : ∀ (ms : List (PKey × MemK)) {S : St} {ρ ρ' : Scope}, PsR T S ρ ρ' → TJ T (PsR T) S (memsJ ρ ms) (memsJ ρ' ms)
  | [], _, _, _, _ => .ok (A := PsR T) trivial
  | (k, f) :: ms, S, ρ, ρ', hρ => by
    have := @fine_memsJ T.C1 true T.H.objs.length ρ ms
    unfold memsJ
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 a b h => ?_) (tj_memJ hρ f)
    exact .bindJ (fun _ => .ok _) (fun S2 l2 x y h' => .ok (A := PsR T) ⟨⟨rfl, Mono.up l2 h⟩, h'⟩) (tj_memsJ ms (by up))

omit hf hev in
theorem tj_sigsJ : ∀ (fs : List (PKey × FieldK × Ex)) {S : St}, TJ T (PsR T) S (sigsJ fs) (sigsJ fs)
  | [], _ => .ok (A := PsR T) trivial
  | (_, .plain, _) :: fs, _ => tj_sigsJ fs
  | (k, .state _ _, _) :: fs, S => by
    have := @fine_sigsJ T.C1 true T.H.objs.length fs
    unfold sigsJ
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 a b h => ?_) (tj_fn (ps := []) (qs := []) trivial)
    exact .bindJ (fun _ => .ok _) (fun S2 l2 x y h' => .ok (A := PsR T) ⟨⟨rfl, Mono.up (A := VR T) l2 h⟩, h'⟩) (tj_sigsJ fs)
  | (k, .der _ _, _) :: fs, S => by
    have := @fine_sigsJ T.C1 true T.H.objs.length fs
    unfold sigsJ
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 a b h => ?_) (tj_fn (ps := []) (qs := []) trivial)
    exact .bindJ (fun _ => .ok _) (fun S2 l2 x y h' => .ok (A := PsR T) ⟨⟨rfl, Mono.up (A := VR T) l2 h⟩, h'⟩) (tj_sigsJ fs)

theorem tj_fieldsJ {a b : Nat} : ∀ (fs : List (PKey × FieldK × Ex)) {S : St} {ρ ρ' : Scope}, VR T S (.ext a) (.ext b) → PsR T S ρ ρ' →
    TJ T EqR S (fieldsJ T.C1 ev1 a ρ fs) (fieldsJ T.C2 ev2 b ρ' fs)
  | [], _, _, _, _, _ => .eq rfl
  | (k, .plain, e) :: fs, S, ρ, ρ', ha, hρ => by
    have h0 := fine_fieldsJ (mode1 T) hf a ρ fs
    unfold fieldsJ
    refine .bindJ (fun v => ?_) (fun S1 l1 v w hv => ?_) (hev S e _ _ hρ)
    · exact .bindJ (fun _ => h0) (.onto' (mode1 T) fun _ hh hi => u_setEls hh hi _)
    · refine .bindJ (A := EqR) (fun _ => h0) (fun S2 l2 _ _ _ => tj_fieldsJ fs (by up) (by up)) ?_
      exact TJ.onto' (.inr rfl) (Mono.up (A := VR T) l1 ha) (sets_setEls _ _) (sets_setEls _ _) fun S1 l1 o1 o2 h => elsG_rel (fun ps qs h => putKey_rel h k (Mono.up l1 hv)) h
  | (k, .state raw slot, e) :: fs, S, ρ, ρ', ha, hρ => by
    have h0 := fine_fieldsJ (mode1 T) hf a ρ fs
    unfold fieldsJ
    refine .bindJ (fun v => .bindJ (fun _ => h0) .ban) (fun S1 l1 v w hv => ?_) (hev S e _ _ hρ)
    exact .bindJ (A := EqR) (fun _ => h0) (fun S2 l2 _ _ _ => tj_fieldsJ fs (by up) (by up)) .ban
  | (k, .der slot code, e) :: fs, S, ρ, ρ', ha, hρ => by
    have h0 := fine_fieldsJ (mode1 T) hf a ρ fs
    unfold fieldsJ
    exact .bindJ (A := EqR) (fun _ => h0) (fun S2 l2 _ _ _ => tj_fieldsJ fs (by up) (by up)) .ban

omit hf hev in
theorem linkL_rel {v w : XV} (hv : VR T S v w) : PsR T S (linkL v) (linkL w) := by
  cases v <;> cases w <;> first | exact hv.elim | exact ⟨⟨rfl, hv⟩, trivial⟩ | trivial

/-- Two pairs of values. -/
def PR2 (T : Two C) (S : St) (x y : XV × XV) : Prop := VR T S x.1 y.1 ∧ VR T S x.2 y.2

omit hf hev in
instance : Mono (PR2 T) := ⟨fun h k => ⟨Mono.up h k.1, Mono.up h k.2⟩⟩

omit hf in
theorem tj_parentJ {ρ ρ' : Scope} (hρ : PsR T S ρ ρ') (e : Option Ex) : TJ T (PR2 T) S (parentJ ev1 ρ e) (parentJ ev2 ρ' e) := by
  cases e with
  | none => exact .ok (A := PR2 T) ⟨trivial, trivial⟩
  | some e =>
    unfold parentJ
    refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S e _ _ hρ)
    refine TJ.withH (by fine_auto) fun S' l h2 q u => ?_
    replace hv := Mono.up l hv
    cases v <;> cases w <;> try exact hv.elim
    case ext.ext a b =>
      have h1 := rec_rel q u hv
      dsimp only
      revert h1
      cases recAt S'.m a <;> cases recAt h2 b <;> intro h1 <;> try exact h1.elim
      · exact .typeErr
      rename_i r1 r2
      obtain ⟨kd, id, els⟩ := r1; obtain ⟨kd', id', els'⟩ := r2
      obtain ⟨e1, e2, h1⟩ := h1
      simp only at e1 e2 h1
      subst e1 e2
      cases kd <;> try exact .typeErr
      exact .ok (A := PR2 T) ⟨hv, opt_undef (propOf_rel h1 protoK)⟩
    all_goals exact .typeErr

omit hf hev in
theorem tj_addEls {a b : Nat} (ha : VR T S (.ext a) (.ext b)) {ps qs : List (PKey × XV)} (h : PsR T S ps qs) :
    TJ T EqR S (T.C1.onto a (lift (setEls a fun els => els ++ ps))) (T.C2.onto b (lift (setEls b fun els => els ++ qs))) :=
  TJ.onto' (.inr rfl) ha (sets_setEls _ _) (sets_setEls _ _) fun _ l1 _ _ ho => elsG_rel (fun _ _ h' => append_rel h' (Mono.up l1 h)) ho

/-- The evaluation of a class. -/
theorem tj_clsJ (c : Nat) {ρ ρ' : Scope} (hρ : PsR T S ρ ρ') : TJ T (VR T) S (clsJ T.C1 ev1 c ρ) (clsJ T.C2 ev2 c ρ') := by
  have f1 := fine_parentJ (C := T.C1) hf; have f2 := @fine_memsJ T.C1 true T.H.objs.length; have f3 := @fine_sigsJ T.C1 true T.H.objs.length
  have f4 := fine_fieldsJ (mode1 T) hf; have hm := mode1 T
  unfold clsJ
  dsimp only
  show TJ T (VR T) S (bindJ (parentJ ev1 ρ (C.cls c).parent) _) (bindJ (parentJ ev2 ρ' (C.cls c).parent) _)
  refine .bindJ (fun _ => by fine_auto) (fun S1 l1 q q' hq => ?_) (tj_parentJ hev hρ _)
  refine .bindJ (fun _ => by fine_auto) (fun S2 l2 a a' ha => ?_) (tj_fn (linkL_rel hq.1))
  refine .bindJ (fun _ => by fine_auto) (fun S3 l3 p p' hp => ?_) (tj_fn (consR0 ha (linkL_rel (Mono.up l2 hq.2))))
  have h0 : PsR T S3 (match (C.cls c).name with | some x => (.idx x, .ext a) :: ρ | none => ρ) (match (C.cls c).name with | some x => (.idx x, .ext a') :: ρ' | none => ρ') := by
    have h1 : PsR T S3 ρ ρ' := by up
    split
    · exact ⟨⟨rfl, Mono.up (A := VR T) l3 ha⟩, h1⟩
    · exact h1
  have ha3 := Mono.up (A := VR T) l3 ha
  have hP : PsR T S3 ((homeK, .ext p) :: _) ((homeK, .ext p') :: _) := ⟨⟨rfl, hp⟩, h0⟩
  have hS : PsR T S3 ((homeK, .ext a) :: _) ((homeK, .ext a') :: _) := ⟨⟨rfl, ha3⟩, h0⟩
  refine .bindJ (fun _ => by fine_auto) (fun S4 l4 ms ms' hms => ?_) (tj_memsJ (C.cls c).meths hP)
  refine .bindJ (fun _ => by fine_auto) (fun S5 l5 fs fs' hfs => ?_) (tj_sigsJ (C.cls c).fields)
  refine .bindJ (fun _ => by fine_auto) (fun S6 l6 _ _ _ => ?_) (tj_addEls (Mono.up (A := VR T) (St.trans l4 l5) hp) (append_rel (Mono.up l5 hms) hfs))
  have l36 := St.trans l4 (St.trans l5 l6)
  refine .bindJ (fun _ => by fine_auto) (fun S7 l7 e e' he => ?_) (tj_fn (Mono.up l36 hP))
  have l37 := St.trans l36 l7
  refine .bindJ (fun _ => by fine_auto) (fun S8 l8 ss ss' hss => ?_) (tj_memsJ (C.cls c).statics (Mono.up l37 hS))
  refine .bindJ (fun _ => by fine_auto) (fun S9 l9 sf sf' hsf => ?_) (tj_sigsJ (C.cls c).sfields)
  have l39 := St.trans l37 (St.trans l8 l9)
  have ha9 := Mono.up (A := VR T) l39 ha3
  refine .bindJ (fun _ => by fine_auto) (fun S10 l10 _ _ _ => ?_) (tj_addEls ha9
    ⟨⟨rfl, Mono.up (A := VR T) (St.trans l8 l9) he⟩, ⟨rfl, Mono.up (A := VR T) l39 hp⟩, append_rel (Mono.up l9 hss) hsf⟩)
  have ha10 := Mono.up (A := VR T) l10 ha9
  exact .bindJ (fun _ => .ok _) (fun S11 l11 _ _ _ => .ok (A := VR T) (Mono.up (A := VR T) l11 ha10))
    (tj_fieldsJ hf hev (C.cls c).sfields ha10 ⟨⟨rfl, ha10⟩, Mono.up (St.trans l39 l10) hS⟩)

theorem tj_ownF {c c' t t' : XV} (hc : VR T S c c') (ht : VR T S t t') : TJ T EqR S (ownF T.C1 ev1 c t) (ownF T.C2 ev2 c' t') := by
  refine TJ.withH (fine_ownF (mode1 T) hf c t) fun S' l h2 q u => ?_
  have h1 := clsAt_rel q u (Mono.up l hc)
  replace ht := Mono.up l ht
  revert h1
  cases clsAt S'.m c <;> cases clsAt h2 c' <;> intro h1 <;> try exact h1.elim
  · exact .typeErr
  rename_i x y
  obtain ⟨id, els, ρ⟩ := x; obtain ⟨id', els', ρ'⟩ := y
  obtain ⟨e, -, h1⟩ := h1
  simp only at e h1
  subst e
  have key : TJ T EqR S' (if (T.C1.cls id).fields.isEmpty then okJ () else banJ) (if (T.C2.cls id).fields.isEmpty then okJ () else banJ) := by
    show TJ T EqR S' (if (C.cls id).fields.isEmpty then okJ () else banJ) (if (C.cls id).fields.isEmpty then okJ () else banJ)
    split
    · exact .eq rfl
    · exact .ban
  cases t <;> cases t' <;> try exact ht.elim
  case ext.ext a b =>
    have h3 := rec_rel q u ht
    dsimp only
    revert h3
    cases recAt S'.m a <;> cases recAt h2 b <;> intro h3 <;> try exact h3.elim
    · exact key
    rename_i r1 r2
    obtain ⟨kd, i, xs⟩ := r1; obtain ⟨kd', i', ys⟩ := r2
    obtain ⟨e1, e2, -⟩ := h3
    simp only at e1 e2
    subst e1 e2
    cases kd <;> try exact key
    exact tj_fieldsJ hf hev (C.cls id).fields ht ⟨⟨rfl, ht⟩, h1⟩
  all_goals exact key

omit hf hev in
theorem obj_or {v w t t' : XV} (h : VR T S v w) (ht : VR T S t t') : VR T S (if isObj v then v else t) (if isObj w then w else t') := by
  rw [isObj_rel h]; split
  · exact h
  · exact ht

/-- [[Construct]]. -/
theorem tj_constrJ (f : Nat) {vs ws : List XV} {t t' : XV} : ∀ (m : Nat) {S : St} {c c' : XV}, VR T S c c' → VR T S t t' → Al (VR T) S vs ws →
    TJ T (VR T) S (constrJ T.C1 f ev1 m c t vs) (constrJ T.C2 f ev2 m c' t' ws)
  | 0, _, _, _, _, _, _ => .ban
  | m + 1, S, c, c', hc, ht, hv => by
    have f1 := fine_ownF (mode1 T) hf; have f2 := fine_callF (mode1 T) hf f; have f3 := fine_constrJ (mode1 T) hf f t vs
    refine TJ.withH (fine_constrJ (mode1 T) hf f t vs (m + 1) c) fun S' l h2 q u => ?_
    have h1 := clsAt_rel q u (Mono.up l hc)
    have hc := Mono.up l hc; have ht := Mono.up l ht; have hv := Mono.up l hv
    revert h1
    cases clsAt S'.m c <;> cases clsAt h2 c' <;> intro h1 <;> try exact h1.elim
    · exact .typeErr
    rename_i x y
    obtain ⟨id, els, ρ⟩ := x; obtain ⟨id', els', ρ'⟩ := y
    obtain ⟨e, h1, h3⟩ := h1
    simp only at e h1 h3
    subst e
    have h4 := propOf_rel h1 clsK
    show TJ T (VR T) S' (match (C.cls id).ctor, propOf els clsK with | some f', none => _ | some f', some _ => _ | none, none => _ | none, some p => _)
      (match (C.cls id).ctor, propOf els' clsK with | some f', none => _ | some f', some _ => _ | none, none => _ | none, some p => _)
    revert h4
    cases propOf els clsK <;> cases propOf els' clsK <;> intro h4 <;> try exact h4.elim
    · cases (C.cls id).ctor with
      | none => exact .bindJ (fun _ => .ok _) (fun S1 l1 _ _ _ => .ok (A := VR T) (Mono.up l1 ht)) (tj_ownF hf hev hc ht)
      | some g =>
        exact .bindJ (fun _ => by fine_auto) (fun S1 l1 _ _ _ => .bindJ (fun _ => .ok _) (fun S2 l2 _ _ h => .ok (A := VR T) (obj_or h (Mono.up (St.trans l1 l2) ht))) (tj_callF hf hev f g (by up) (by up) (by up))) (tj_ownF hf hev hc ht)
    · cases (C.cls id).ctor with
      | none => exact .bindJ (fun _ => by fine_auto) (fun S1 l1 _ _ h => .bindJ (fun _ => .ok _) (fun S2 l2 _ _ _ => .ok (A := VR T) (Mono.up l2 h)) (tj_ownF hf hev (by up) h)) (tj_constrJ f m h4 ht hv)
      | some g => exact .bindJ (fun _ => .ok _) (fun S1 l1 _ _ h => .ok (A := VR T) (obj_or h (Mono.up l1 ht))) (tj_callF hf hev f g h3 ht hv)

theorem tj_newV (f : Nat) {c c' : XV} (hc : VR T S c c') {vs ws : List XV} (hv : Al (VR T) S vs ws) : TJ T (VR T) S (newV T.C1 f ev1 c vs) (newV T.C2 f ev2 c' ws) := by
  have f3 := fine_constrJ (mode1 T) hf f
  refine TJ.withH (fine_newV (mode1 T) hf f c vs) fun S' l h2 q u => ?_
  have h1 := clsAt_rel q u (Mono.up l hc)
  revert h1
  cases clsAt S'.m c <;> cases clsAt h2 c' <;> intro h1 <;> try exact h1.elim
  · exact .typeErr
  rename_i x y
  obtain ⟨id, els, ρ⟩ := x; obtain ⟨id', els', ρ'⟩ := y
  refine .bindJ (fun _ => by fine_auto) (fun S1 l1 a b h => ?_) (tj_fn (linkL_rel (opt_undef (propOf_rel h1.2.1 protoK))))
  exact tj_constrJ hf hev f _ (Mono.up (St.trans l l1) hc) h (Mono.up (St.trans l l1) hv)

theorem tj_supC (f : Nat) {o o' t t' : XV} (ho : VR T S o o') (ht : VR T S t t') {vs ws : List XV} (hv : Al (VR T) S vs ws) :
    TJ T (VR T) S (supC T.C1 f ev1 o t vs) (supC T.C2 f ev2 o' t' ws) := by
  have f3 := fine_constrJ (mode1 T) hf f; have f1 := fine_ownF (mode1 T) hf
  refine TJ.withH (fine_supC (mode1 T) hf f o t vs) fun S' l h2 q u => ?_
  have h1 := recP_rel q u (Mono.up l ho) conK
  have h3 := recP_rel q u h1 clsK
  have ht := Mono.up l ht
  dsimp only
  refine .bindJ (fun _ => by fine_auto) (fun S1 l1 _ _ h => ?_) (tj_constrJ hf hev f _ h3 ht (Mono.up l hv))
  exact .bindJ (fun _ => .ok _) (fun S2 l2 _ _ _ => .ok (A := VR T) (Mono.up l2 h)) (tj_ownF hf hev (Mono.up l1 h1) h)

theorem tj_callM (f : Nat) {o o' : XV} (ho : VR T S o o') (k : PKey) {vs ws : List XV} (hv : Al (VR T) S vs ws) : TJ T (VR T) S (callM T.C1 f ev1 o k vs) (callM T.C2 f ev2 o' k ws) := by
  have h4 := fine_callF (mode1 T) hf f; have h5 := fine_callV (mode1 T) hf f
  have hlib : T.C2.lib k = T.C1.lib k := rfl
  refine .bindJ (fun _ => by fine_auto) (fun S1 l1 a b h => ?_) (tj_getV hf hev ho k)
  refine TJ.withH (by fine_auto) fun S2 l2 h2 q u => ?_
  have ho := Mono.up (St.trans l1 l2) ho
  have hv := Mono.up (St.trans l1 l2) hv
  have ha := Mono.up l2 h
  rw [hlib]
  have gen := tj_callV hf hev f ha ho hv
  cases a <;> cases b <;> try exact ha.elim
  · cases T.C1.lib k with
    | none => exact gen
    | some j =>
      dsimp only
      rw [vIsArray_rel q u ho, isStrV_rel ho]
      split
      · exact tj_callF hf hev f j (ρ := []) (ρ' := []) trivial ho hv
      · exact .typeErr
  all_goals exact gen

end

section
variable {C : Cx} {T : Two C} {S : St}

/-! ## Every expression -/

/-- `console.log` changes the log only, which no evaluation reads. -/
theorem tj_log (l : String) (v w : XV) : TJ T (VR T) S (fun h => .ret (.ok (.ok .undef) { h with log := h.log ++ [l ++ " " ++ showV h v] }))
    (fun h => .ret (.ok (.ok .undef) { h with log := h.log ++ [l ++ " " ++ showV h w] })) := by
  refine ⟨fine_log _, fun S' hle h2 q u c rs r c' _ hs _ _ _ => ?_⟩
  cases hs
  have hu := up_flags (ro := true) (n := T.H.objs.length) (h := S'.m) (h' := { S'.m with log := S'.m.log ++ [l ++ " " ++ showV S'.m v] }) q.neat rfl rfl rfl rfl
  obtain ⟨a1, a2⟩ := q.grow hu (fun _ _ => rfl) (q.firm.flags rfl rfl rfl rfl) rfl rfl rfl rfl
  exact ⟨_, .ok (.ok .undef) { h2 with log := h2.log ++ [l ++ " " ++ showV h2 w] }, a1, rfl, trivial, a2.flag2 rfl rfl rfl rfl rfl rfl rfl, fun d => ⟨[], d, .ret _ _, rfl⟩⟩

theorem consR {x : PKey} {v w : XV} (hv : VR T S v w) {ρ ρ' : Scope} (hρ : PsR T S ρ ρ') : PsR T S ((x, v) :: ρ) ((x, w) :: ρ') := ⟨⟨rfl, hv⟩, hρ⟩

/-- **A second evaluation with unchanged signals does the same** (sec-get, sec-updatereaction, reactivity.derived.memo): for every expression, every
    bound, and every two related scopes. Its hypotheses are those of `Two`, and that the functions of the host do so (`HostSame`). -/
theorem evalN_twin (hH : HostOk C) (hS : HostSame C) : ∀ f : Nat, EvT T (evalN T.C1 f) (evalN T.C2 f)
  | 0, _, _, _, _, _ => .throwN _ _
  | f + 1, S, e, ρ, ρ', hρ => by
    have ih := evalN_fine (mode1 T) (show HostOk T.C1 from hH) f
    have hev := evalN_twin hH hS f
    have hvar : ∀ x, OptR (VR T) S (propOf ρ (.idx x)) (propOf ρ' (.idx x)) := fun x => propOf_rel hρ _
    have f1 := fine_getV (C := T.C1) ih; have f2 := fine_setV (mode1 T) ih; have f3 := fine_delV (mode1 T); have f4 := @fine_hasV T.C1 true T.H.objs.length
    have f5 := @fine_keysV T.C1 true T.H.objs.length; have f6 := @fine_declC T.C1 true T.H.objs.length; have f8 := fine_matchP (mode1 T) ih f
    have f9 := @fine_arrJ T.C1 true T.H.objs.length; have f10 := fine_listV ih f ρ; have f11 := fine_propsV (mode1 T) ih f ρ; have f12 := fine_keyV (mode1 T) ih f
    have f13 := fine_callV (mode1 T) ih f; have f14 := fine_callM (mode1 T) ih f; have f15 := fine_newV (mode1 T) ih f; have f16 := fine_unV (mode1 T) ih f
    have f17 := fine_binV (mode1 T) ih f; have f18 := fine_strV (mode1 T) ih f
    have g1 := fine_clsJ (mode1 T) ih; have g2 := @fine_memJ T.C1 true T.H.objs.length ρ; have g3 := fine_supV (C := T.C1) ih; have g4 := fine_supC (mode1 T) ih f
    have hthis : VR T S ((propOf ρ (.str "this")).getD .undef) ((propOf ρ' (.str "this")).getD .undef) := opt_undef (propOf_rel hρ _)
    have hhome : VR T S ((propOf ρ homeK).getD .undef) ((propOf ρ' homeK).getD .undef) := opt_undef (propOf_rel hρ _)
    have f19 : ∀ g vs, F1 T (lift (C.host g vs)) := fun g vs => .lift (hH true _ g vs)
    cases e with
    | undef => exact .ok (A := VR T) trivial
    | lit p => exact .ok (A := VR T) rfl
    | this => exact .ok (A := VR T) (opt_undef (propOf_rel hρ _))
    | var x =>
      have := hvar x
      simp only [evalN]
      revert this
      cases propOf ρ (.idx x) <;> cases propOf ρ' (.idx x) <;> intro h <;> first | exact h.elim | exact .ban | exact .ok (A := VR T) h
    | cell x =>
      simp only [evalN]
      refine TJ.withCell (hvar x) (fun a w => by fine_auto) fun S1 l1 a b v w _ h => ?_
      cases v <;> cases w <;> first | exact h.elim | exact .throwN _ _ | exact .ok (A := VR T) h
    | sig x => exact TJ.withSig (hvar x) (fun s => .lift (u_getVar s)) fun S1 l1 s hs => TJ.lift (tm_getVar hs)
    | der x => exact tj_withDer (hvar x)
    | letv x e b => exact .bindJ (fun _ => ih _ _) (fun S1 l1 v w hv => hev S1 b _ _ (consR hv (by up))) (hev S e _ _ hρ)
    | letC x e b =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S e _ _ hρ)
      exact .bindJ (fun _ => ih _ _) (fun S2 l2 a b h => hev S2 _ _ _ h) (tj_declC x hv (by up))
    | letS raw x e b => exact .bindJ (fun _ => .bindJ (fun _ => ih _ _) .ban) (fun S1 l1 v w hv => .bindJ (A := PsR T) (fun _ => ih _ _) (fun S2 l2 a b h => hev S2 _ _ _ h) .ban) (hev S e _ _ hρ)
    | letD x g b => exact .ban
    | letP p e b =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S e _ _ hρ)
      exact .bindJ (fun _ => ih _ _) (fun S2 l2 a b h => hev S2 _ _ _ h) (tj_matchP ih hev f p hv (by up))
    | asgC x e =>
      have hm := mode1 T
      simp only [evalN]
      refine .bindJ (fun _ => .withCell fun a w => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S e _ _ hρ)
      refine TJ.withCell (Mono.up l1 (hvar x)) (fun a w => by fine_auto) fun S2 l2 a b v' w' h h' => ?_
      cases v' <;> cases w' <;> try exact h'.elim
      · exact .throwN _ _
      · exact TJ.onto (.inl rfl) h (sets_objSet _ _ _) (sets_objSet _ _ _) (fun S3 l3 o1 o2 h => ordSet_rel (Mono.up (St.trans l2 l3) hv) h) (fun _ => .ok _) fun S3 l3 => .ok (A := VR T) (by up)
    | letU x b => exact .bindJ (fun _ => ih _ _) (fun S1 l1 v w hv => hev S1 b _ _ (consR hv (by up))) (tj_obj (ps := []) (qs := []) trivial)
    | iniC x e =>
      have hm := mode1 T
      refine .bindJ (fun _ => .withCell fun a w => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S e _ _ hρ)
      refine TJ.withCell (Mono.up l1 (hvar x)) (fun a w => by fine_auto) fun S2 l2 a b v' w' h _ => ?_
      exact TJ.onto (.inl rfl) h (sets_objSet _ _ _) (sets_objSet _ _ _) (fun S3 l3 o1 o2 h => ordSet_rel (Mono.up (St.trans l2 l3) hv) h) (fun _ => .ok _) fun S3 l3 => .ok (A := VR T) (by up)
    | asgD x e => exact .bindJ (fun _ => .ban) (fun S1 l1 v w hv => .ban) (hev S e _ _ hρ)
    | asgS raw x e =>
      exact .bindJ (fun _ => .withSig fun _ => .ban) (fun S1 l1 v w hv => TJ.withSig (Mono.up l1 (hvar x)) (fun _ => .ban) fun _ _ _ _ => .ban) (hev S e _ _ hρ)
    | arr es => exact .bindJ (fun _ => by fine_auto) (fun S1 l1 a b h => tj_arrJ h) (tj_listV ih hev f es hρ)
    | obj kvs => exact .bindJ (fun _ => by fine_auto) (fun S1 l1 a b h => tj_obj h) (tj_propsV ih hev f kvs hρ nilR)
    | get o k =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S o _ _ hρ)
      refine .bindJ (fun _ => by fine_auto) (fun S2 l2 v w hv => ?_) (hev S1 k _ _ (by up))
      exact .bindJ (fun _ => by fine_auto) (fun S3 l3 a b e => (show a = b from e) ▸ tj_getV ih hev (by up) a) (tj_keyV ih hev f hv)
    | opt o x b =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S o _ _ hρ)
      rw [nullish_rel hv]
      split
      · exact .ok (A := VR T) trivial
      · exact hev S1 b _ _ (consR hv (by up))
    | set o k e =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S o _ _ hρ)
      refine .bindJ (fun _ => by fine_auto) (fun S2 l2 v w hv => ?_) (hev S1 k _ _ (by up))
      refine .bindJ (fun _ => by fine_auto) (fun S3 l3 a b e' => ?_) (tj_keyV ih hev f hv)
      cases (show a = b from e')
      refine .bindJ (fun _ => by fine_auto) (fun S4 l4 v w hv => ?_) (hev S3 e _ _ (by up))
      exact .bindJ (fun _ => .ok _) (fun S5 l5 _ _ _ => .ok (A := VR T) (by up)) (tj_setV ih hev (by up) a hv)
    | del o k =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S o _ _ hρ)
      refine .bindJ (fun _ => by fine_auto) (fun S2 l2 v w hv => ?_) (hev S1 k _ _ (by up))
      refine .bindJ (fun _ => by fine_auto) (fun S3 l3 a b e' => ?_) (tj_keyV ih hev f hv)
      cases (show a = b from e')
      exact .bindJ (fun _ => .ok _) (fun S5 l5 _ _ _ => .ok (A := VR T) rfl) (tj_delV (by up) a)
    | has k o =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S k _ _ hρ)
      refine .bindJ (fun _ => by fine_auto) (fun S2 l2 v w hv' => ?_) (hev S1 o _ _ (by up))
      refine .bindJ (fun _ => by fine_auto) (fun S3 l3 a b e' => ?_) (tj_keyV ih hev f (by up))
      cases (show a = b from e')
      exact .bindJ (fun _ => .ok _) (fun S5 l5 a b e => .ok (A := VR T) (by rw [show a = b from e]; exact rfl)) (tj_hasV (by up) a)
    | keys o =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S o _ _ hρ)
      refine .bindJ (fun _ => by fine_auto) (fun S3 l3 a b e' => ?_) (tj_keysV hv)
      cases (show a = b from e')
      exact tj_arrJ (al_self fun v hv => by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hv; exact ⟨_, rfl⟩)
    | fn g => exact .bindJ (fun _ => .ok _) (fun S1 l1 a b h => .ok (A := VR T) h) (tj_fn hρ)
    | cls c => exact tj_clsJ ih hev c hρ
    | acc g s => simp only [evalN]; exact tj_memJ hρ (.acc g s)
    | sup k =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S k _ _ hρ)
      exact .bindJ (fun _ => by fine_auto) (fun S3 l3 a b e => (show a = b from e) ▸ tj_supV ih hev (by up) (by up) a) (tj_keyV ih hev f hv)
    | supC as => exact .bindJ (fun _ => by fine_auto) (fun S1 l1 a b h => tj_supC ih hev f (by up) (by up) h) (tj_listV ih hev f as hρ)
    | app =>
      refine tj_callV ih hev f (opt_undef (hvar 0)) hthis ?_
      have h2 : PsR T S (ρ.drop 2) (ρ'.drop 2) := by
        rcases ρ with _ | ⟨_, _ | ⟨_, ρ⟩⟩ <;> rcases ρ' with _ | ⟨_, _ | ⟨_, ρ'⟩⟩ <;> first | exact hρ.elim | exact hρ.2.elim | trivial | exact hρ.2.2
      revert h2
      generalize ρ.drop 2 = l
      generalize ρ'.drop 2 = l'
      intro h2
      induction l generalizing l' with
      | nil => cases l' with | nil => trivial | cons => exact h2.elim
      | cons x l ihl => cases l' with
        | nil => exact h2.elim
        | cons y l' => exact ⟨h2.1.2, ihl _ h2.2⟩
    | callT g t as =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S g _ _ hρ)
      refine .bindJ (fun _ => by fine_auto) (fun S2 l2 v w hv => ?_) (hev S1 t _ _ (by up))
      exact .bindJ (fun _ => by fine_auto) (fun S3 l3 a b h => tj_callV ih hev f (by up) (by up) h) (tj_listV ih hev f as (by up))
    | call g as =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S g _ _ hρ)
      exact .bindJ (fun _ => by fine_auto) (fun S2 l2 a b h => tj_callV ih hev f (by up) (show VR T S2 .undef .undef from trivial) h) (tj_listV ih hev f as (by up))
    | callM o k as =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S o _ _ hρ)
      refine .bindJ (fun _ => by fine_auto) (fun S2 l2 v w hv => ?_) (hev S1 k _ _ (by up))
      refine .bindJ (fun _ => by fine_auto) (fun S3 l3 a b e' => ?_) (tj_keyV ih hev f hv)
      cases (show a = b from e')
      exact .bindJ (fun _ => by fine_auto) (fun S4 l4 _ _ h => tj_callM ih hev f (by up) a h) (tj_listV ih hev f as (by up))
    | new c as =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S c _ _ hρ)
      exact .bindJ (fun _ => by fine_auto) (fun S2 l2 a b h => tj_newV ih hev f (by up) h) (tj_listV ih hev f as (by up))
    | un op e => exact .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => tj_unV ih hev f op hv) (hev S e _ _ hρ)
    | bin op a b =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S a _ _ hρ)
      exact .bindJ (fun _ => by fine_auto) (fun S2 l2 _ _ h => tj_binV ih hev f op (by up) h) (hev S1 b _ _ (by up))
    | str e =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S e _ _ hρ)
      exact .bindJ (fun _ => .ok _) (fun S2 l2 a b e => .ok (A := VR T) (by rw [show a = b from e]; exact rfl)) (tj_strV ih hev f hv)
    | and a b =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S a _ _ hρ)
      rw [truthyV_rel hv]
      split
      · exact hev S1 b _ _ (by up)
      · exact .ok (A := VR T) hv
    | or a b =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S a _ _ hρ)
      rw [truthyV_rel hv]
      split
      · exact .ok (A := VR T) hv
      · exact hev S1 b _ _ (by up)
    | coal a b =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S a _ _ hρ)
      rw [nullish_rel hv]
      split
      · exact hev S1 b _ _ (by up)
      · exact .ok (A := VR T) hv
    | cond c a b =>
      refine .bindJ (fun _ => by fine_auto) (fun S1 l1 v w hv => ?_) (hev S c _ _ hρ)
      rw [truthyV_rel hv]
      split
      · exact hev S1 a _ _ (by up)
      · exact hev S1 b _ _ (by up)
    | seq a b => exact .bindJ (fun _ => ih _ _) (fun S1 l1 v w hv => hev S1 b _ _ (by up)) (hev S a _ _ hρ)
    | thr e => exact .bindJ (fun _ => .fin _) (fun S1 l1 v w hv => .end_ hv) (hev S e _ _ hρ)
    | try_ a x b => exact tj_tryJ (fun _ => ih _ _) (hev S a _ _ hρ) fun S1 l1 v w hv => hev S1 b _ _ (consR hv (by up))
    | ret e => exact .bindJ (fun _ => .fin _) (fun S1 l1 v w hv => .end_ hv) (hev S e _ _ hρ)
    | whl c b => exact tj_loopJ _ (fun S1 l1 => hev S1 c _ _ (by up)) fun S1 l1 => hev S1 b _ _ (by up)
    | lab l e => exact tj_labJ (hev S e _ _ hρ)
    | brk l => exact .end_ (A := VR T) rfl
    | fin a b => exact tj_finJ (hev S a _ _ hρ) fun S1 l1 => hev S1 b _ _ (by up)
    | untrack e => exact .untrack (hev S e _ _ hρ)
    | snap e => exact .bindJ (fun _ => .lift (u_snapshot _ _ _)) (fun S1 l1 v w hv => TJ.lift (tm_snapshot C.loops true hv)) (hev S e _ _ hρ)
    | eager e => exact hev S e _ _ hρ
    | host g as => exact .bindJ (fun _ => f19 _ _) (fun S1 l1 a b h => TJ.lift (hS T S1 g a b h)) (tj_listV ih hev f as hρ)
    | print l e => exact .bindJ (fun _ => fine_log _) (fun S1 l1 v w hv => tj_log l v w) (hev S e _ _ hρ)

end

end SvelteReactivity.Pkg00Front30
