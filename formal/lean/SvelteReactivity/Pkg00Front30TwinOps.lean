/-
  Annex D.1, package 00-front-30: the operations of the runtime do the same in two evaluations of one program (`Twin`), if the signals
  that the first one read hold the same values.

  A property source that the first evaluation created when it read a property (sec-createpropertysource) exists in the second one,
  with the same number, so both read the same signals with a dependency; the second one can look at more sources without one
  (sec-stateproxyownkeys).

  Clause references: sec-get, sec-stateproxyget, sec-stateproxyhas, sec-stateproxygetownproperty, sec-stateproxyownkeys, sec-createpropertysource,
  sec-createstateproxy, sec-snapshot-clone.
-/
import SvelteReactivity.Pkg00Front30TwinHeap

namespace SvelteReactivity.Pkg00Front30

open SvelteReactivity.StateExt
open SvelteReactivity.Pkg04State05 (putKey objSet objDel ordSet ordDel)
open SvelteReactivity.Pkg04State06 (beginRun backTo newRun)

set_option linter.unusedSimpArgs false

/-! ## Operations over the signals -/

/-- An operation of the runtime over the signals of the store. -/
def dbm {α : Type} (m : MM α) : MM α := fun h => dbl (m h)

theorem dbl_bind {α β : Type} {f : α → Prg (SV Prim) β} : ∀ p : Prg (SV Prim) α, dbl (p.bind f) = (dbl p).bind fun a => dbl (f a)
  | .ret _ => rfl
  | .get _ k => by simp only [Prg.bind, dbl, dbl_bind (k _)]
  | .peek _ k => by simp only [Prg.bind, dbl, dbl_bind (k _)]
  | .set _ _ k => by simp only [Prg.bind, dbl, dbl_bind k]

theorem dbm_bind {α β : Type} (m : MM α) (f : α → MM β) : dbm (M.bind m f) = M.bind (dbm m) fun a => dbm (f a) := by
  funext h
  show dbl (M.bind m f h) = _
  rw [bind_rest, bind_rest, dbl_bind]
  show _ = (dbl (m h)).bind _
  congr 1; funext r; cases r <;> rfl

theorem pure_bind {α β : Type} (a : α) (f : α → MM β) : M.bind (M.pure a) f = f a := rfl

theorem Fine.dbm {C : Cx} {ro : Bool} {n : Nat} {α : Type} {m : MM α} (hm : U ro n m) : Fine C ro n (dbm m) := by
  intro h c hh hl
  obtain ⟨h1, h2⟩ := hm h hh hl.len
  unfold Pkg00Front30.dbm
  generalize m h = p at h1 h2
  induction p generalizing c with
  | ret r => exact ⟨h1, hl.up h1⟩
  | get s k ih =>
    refine ⟨src_ne s, fun v c' hc => ?_⟩
    rw [hc.2.2 (derOf_src C s)]
    exact ih v c hl (h1 v) fun e => h2 e v
  | peek s k ih =>
    refine ⟨fun e => absurd e (src_ne s), fun _ v c' hc => ?_⟩
    rw [hc.2.2 (derOf_src C s)]
    exact ih v c hl (h1 v) fun e => h2 e v
  | set s v k ih =>
    refine ⟨fun e => absurd e (src_ne s), fun _ => ?_⟩
    cases ro with
    | true => exact (h2 rfl).elim
    | false =>
      refine ⟨rfl, fun c' hc => ?_⟩
      rw [hc.2.2 (derOf_src C s)]
      exact ih c hl h1 fun e => by cases e

section
variable {C : Cx} (T : Two C)

/-- Two operations of the runtime do the same. -/
abbrev TM {α β : Type} (A : St → α → β → Prop) (S : St) (m1 : MM α) (m2 : MM β) : Prop := Twin T (fun _ => False) A S (dbm m1) (dbm m2)

/-- The operation writes nothing, in the mode of the first evaluation. -/
abbrev U1 {α : Type} (m : MM α) : Prop := U true T.H.objs.length m

end

section
variable {C : Cx} {T : Two C} {S : St} {α β γ δ : Type} {A : St → α → β → Prop} {B : St → γ → δ → Prop}

theorem TM.bind {m1 : MM α} {m2 : MM β} {f1 : α → MM γ} {f2 : β → MM δ} (hF : ∀ a, U1 T (f1 a))
    (hf : ∀ S', S ≤ S' → ∀ a b, A S' a b → TM T B S' (f1 a) (f2 b)) (hm : TM T A S m1 m2) : TM T B S (M.bind m1 f1) (M.bind m2 f2) := by
  unfold TM; rw [dbm_bind, dbm_bind]
  exact Twin.bind (fun a => .dbm (hF a)) (fun _ h => h.elim) hf hm

theorem TM.pure [Mono A] {a : α} {b : β} (h : A S a b) : TM T A S (M.pure a) (M.pure b) := Twin.pure h

theorem TM.here {f1 : HH → MM α} {f2 : HH → MM β} (hf : U1 T fun h => f1 h h)
    (h : ∀ S', S ≤ S' → ∀ h2, See T S' h2 → Rest T S'.m → TM T A S' (f1 S'.m) (f2 h2)) : TM T A S (fun h => f1 h h) (fun h => f2 h h) :=
  Twin.here (f1 := fun h => dbm (f1 h)) (f2 := fun h => dbm (f2 h)) (.dbm hf) h

/-- The two runs from two memories that the evaluations have now. -/
theorem TM.runs {m1 : MM α} {m2 : MM β} (h : TM T A S m1 m2) {h2 : HH} (k : See T S h2) (u : Rest T S.m) :
    Runs T (fun _ => False) A S (dbm m1 S.m) (dbm m2 h2) := h.run S (St.refl _) h2 k u

theorem TM.of {m1 : MM α} {m2 : MM β} (hf : U1 T m1)
    (h : ∀ S', S ≤ S' → ∀ h2, See T S' h2 → Rest T S'.m → Runs T (fun _ => False) A S' (dbm m1 S'.m) (dbm m2 h2)) : TM T A S m1 m2 := ⟨.dbm hf, h⟩

/-- The second evaluation can look at more sources, without a dependency. -/
theorem Runs.peek2 {bad : α → Prop} {p1 : Prg (SV Prim) (Res Prim α)} {h2 : HH} {s : Nat} {f : SV Prim → MM β}
    (h : Runs T bad A S p1 (dbm (f (M.resolve h2 s (T.v2 (src s)))) h2)) : Runs T bad A S p1 (dbm (M.bind (M.peekS s) f) h2) := by
  intro c rs r c' hl hs hr hu hb
  obtain ⟨S', r2, a1, a2, a3, a4, a5⟩ := h c rs r c' hl hs hr hu hb
  refine ⟨S', r2, a1, a2, a3, a4, fun d => ?_⟩
  obtain ⟨rs2, d', b1, b2⟩ := a5 d
  exact ⟨(false, src s) :: rs2, d', Says.look (src_ne s) rfl b1, by simpa [Reads.tracked] using b2⟩

/-- What both evaluations find in the source `s`. -/
def SrcR (T : Two C) (s : Nat) (S : St) (a b : SV Prim) : Prop :=
  a = b ∧ T.R (src s) ∧ s < S.m.nsrc ∧ a = M.resolve S.m s (T.v1 (src s)) ∧ b = M.resolve T.G s (T.v2 (src s)) ∧ ∀ v, a = .js v → VR T S v v

instance {s : Nat} : Mono (SrcR T s) where
  up := fun h k => ⟨k.1, k.2.1, Nat.lt_of_lt_of_le k.2.2.1 h.2.nsrc, k.2.2.2.1.trans (h.2.res k.2.2.1 _).symm, k.2.2.2.2.1, fun v e => Mono.up h (k.2.2.2.2.2 v e)⟩

theorem srcR {h2 : HH} (k : See T S h2) (u : Rest T S.m) {s : Nat} (hs : s < S.m.nsrc) (hr : T.R (src s)) :
    SrcR T s S (M.resolve S.m s (T.v1 (src s))) (M.resolve h2 s (T.v2 (src s))) := by
  have e2 : M.resolve h2 s (T.v2 (src s)) = M.resolve T.G s (T.v2 (src s)) := by simp only [M.resolve, k.ini2]
  have e3 := (T.same s hr (Nat.lt_of_lt_of_le hs u.1.nsrc)).trans (u.1.toLow.res hs _)
  rw [e2]
  exact ⟨e3.symm, hr, hs, rfl, rfl, fun v e => .self (T.srcK s v hr (Nat.lt_of_lt_of_le hs u.1.nsrc) ((u.1.toLow.res hs _).trans e)) (k.firm.srcs s v hs e)⟩

/-- A read of a source, with a dependency or in `untrack` (sec-get). -/
theorem tm_getS {s : Nat} (hs : s < S.m.nsrc) : TM T (SrcR T s) S (M.getS s) (M.getS s) := by
  refine .of (.getS s) fun S' h h2 k u => ?_
  have hs := Nat.lt_of_lt_of_le hs h.2.nsrc
  intro c rs r c' hl hr hR hf hb
  have e1 : (h2.untrack = true ∨ s ∈ h2.owned) ↔ (S'.m.untrack = true ∨ s ∈ S'.m.owned) := by rw [k.unt, k.own1, k.own2]
  unfold dbm M.getS at hr ⊢
  by_cases hc : S'.m.untrack = true ∨ s ∈ S'.m.owned
  · rw [ite_eq_left hc] at hr
    cases hr with
    | look h0 hg hr =>
      cases hr
      refine ⟨S', .ok _ h2, St.refl _, rfl, srcR k u hs (hR _ List.mem_cons_self), k, fun d => ⟨[(false, src s)], d, ?_, rfl⟩⟩
      rw [ite_eq_left (e1.mpr hc)]
      exact .look (src_ne s) rfl (.ret _ _)
  · rw [ite_eq_right hc] at hr
    cases hr with
    | get h0 hg hr =>
      cases hr
      refine ⟨S', .ok _ h2, St.refl _, rfl, srcR k u hs (hR _ List.mem_cons_self), k, fun d => ⟨[(true, src s)], d, ?_, rfl⟩⟩
      rw [ite_eq_right fun h => hc (e1.mp h)]
      exact .get (src_ne s) rfl (.ret _ _)

theorem tm_peekS {s : Nat} (hs : s < S.m.nsrc) : TM T (SrcR T s) S (M.peekS s) (M.peekS s) := by
  refine .of (.peekS s) fun S' h h2 k u => ?_
  have hs := Nat.lt_of_lt_of_le hs h.2.nsrc
  intro c rs r c' hl hr hR hf hb
  unfold dbm M.peekS at hr ⊢
  cases hr with
  | look h0 hg hr =>
    cases hr
    exact ⟨S', .ok _ h2, St.refl _, rfl, srcR k u hs (hR _ List.mem_cons_self), k, fun d => ⟨[(false, src s)], d, .look (src_ne s) rfl (.ret _ _), rfl⟩⟩

theorem decode_rel {s : Nat} {a b : SV Prim} (h : SrcR T s S a b) : VR T S (decode a) (decode b) := by
  obtain ⟨rfl, -, -, -, -, h⟩ := h
  cases a <;> first | trivial | exact h _ rfl

/-- A read of a state variable. -/
theorem tm_getVar {s : Nat} (hs : s < S.m.nsrc) : TM T (VR T) S (getVar s) (getVar s) :=
  .bind (fun _ => .pure _) (fun _ _ _ _ h => .pure (decode_rel h)) (tm_getS hs)

/-! ## The first read of a property creates its source -/

theorem ex_low {a b : HH} (h : Up true T.H.objs.length a b) {v : XV} (hv : Ex' a v) : Ex' b v := hv.low h.1.toLow

/-- `Firm` after a growth that changes no object, if the new sources and proxies refer to something that exists. -/
theorem Firm.grow {m m' : HH} (hf : Firm T.v1 m) (hu : Up true T.H.objs.length m m') (ho : m'.objs = m.objs)
    (hp : ∀ i r, m.prx.length ≤ i → m'.prx[i]? = some r → Ex' m' r.target) (hs : ∀ s v, m.nsrc ≤ s → s < m'.nsrc → M.resolve m' s (T.v1 (src s)) = .js v → Ex' m' v) : Firm T.v1 m' := by
  refine ⟨fun i r hr => ?_, fun a arr ps n ha q hq => ex_low hu (hf.objs a arr ps n (ho ▸ ha) q hq), fun s v h1 h2 => ?_⟩
  · by_cases hi : i < m.prx.length
    · obtain ⟨l, hl⟩ := hu.1.prx i _ (List.getElem?_eq_getElem hi)
      rw [hr] at hl; cases hl
      exact ex_low hu (hf.prx i m.prx[i] (List.getElem?_eq_getElem hi))
    · exact hp i r (Nat.le_of_not_lt hi) hr
  · by_cases hi : s < m.nsrc
    · exact ex_low hu (hf.srcs s v hi ((hu.1.toLow.res hi _).symm.trans h2))
    · exact hs s v (Nat.le_of_not_lt hi) h1 h2

/-- The memory after CreateSource, for a source that no reaction owns. -/
def newS (m : HH) (v : SV Prim) : HH := { m with nsrc := m.nsrc + 1, owned := if false = true then m.owned ++ [m.nsrc] else m.owned, inits := m.inits ++ [(m.nsrc, v)] }

variable {h2 : HH}

theorem See.source (h : See T S h2) (v : SV Prim) (hv : ∀ x, v = .js x → Ex' S.m x) :
    S ≤ ⟨S.P, newS S.m v⟩ ∧ See T ⟨S.P, newS S.m v⟩ h2 ∧ Up true T.H.objs.length S.m (newS S.m v) ∧ M.resolve (newS S.m v) S.m.nsrc (T.v1 (src S.m.nsrc)) = v := by
  have hu := up_newSrc (ro := true) (n := T.H.objs.length) h.neat false v
  have hr : M.resolve (newS S.m v) S.m.nsrc (T.v1 (src S.m.nsrc)) = v := by
    rw [T.fresh _ h.low1.nsrc]; exact initOf_last h.neat.keys
  have hf : Firm T.v1 (newS S.m v) := h.firm.grow hu rfl (fun i r hi hr => absurd (lt_of_getElem?_some hr) (Nat.not_lt.mpr hi)) fun s x h1 h3 h4 => by
    have : s = S.m.nsrc := by simp only [newS] at h3; omega
    subst this
    exact ex_low hu (hv x (hr.symm.trans h4))
  obtain ⟨a, b⟩ := h.grow (m := newS S.m v) hu (fun _ _ => rfl) hf rfl rfl rfl rfl
  exact ⟨a, b, hu, hr⟩

theorem See.proxy (h : See T S h2) (r : PR Prim) (hv : r.version < S.m.nsrc) (hs : ∀ q ∈ r.sources, q.2 < S.m.nsrc) (ht : Ex' S.m r.target) :
    S ≤ ⟨S.P, { S.m with prx := S.m.prx ++ [r] }⟩ ∧ See T ⟨S.P, { S.m with prx := S.m.prx ++ [r] }⟩ h2 ∧ Up true T.H.objs.length S.m { S.m with prx := S.m.prx ++ [r] } := by
  have hu := up_proxy (ro := true) (n := T.H.objs.length) h.neat r hv hs
  have hf := h.firm.grow hu rfl (fun i q hi hr => by
    have := lt_of_getElem?_some hr
    simp only [List.length_append, List.length_singleton] at this
    have e : i = S.m.prx.length := by omega
    subst e
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hr
    cases hr
    exact ex_low hu ht) fun s x h1 h3 h4 => by simp only at h3; omega
  obtain ⟨a, b⟩ := h.grow hu (fun _ _ => rfl) hf rfl rfl rfl rfl
  exact ⟨a, b, hu⟩

theorem See.addS (h : See T S h2) {i : Nat} {r : PR Prim} (hr : S.m.prx[i]? = some r) (k : PKey) {s : Nat} (hs : s < S.m.nsrc) :
    let m := { S.m with prx := lset S.m.prx i { r with sources := r.sources ++ [(k, s)] } }
    S ≤ ⟨S.P, m⟩ ∧ See T ⟨S.P, m⟩ h2 ∧ Up true T.H.objs.length S.m m := by
  intro m
  have hu := up_addSource (ro := true) (n := T.H.objs.length) h.neat hr k hs
  have hf := h.firm.grow hu rfl (fun j q hi hq => by
    have := lt_of_getElem?_some hq
    simp only [lset_len] at this
    omega) fun s x h1 h3 h4 => by simp only at h3; omega
  obtain ⟨a, b⟩ := h.grow hu (fun _ _ => rfl) hf rfl rfl rfl rfl
  exact ⟨a, b, hu⟩

theorem srcOf_append (l l' : List (PKey × Nat)) (k : PKey) : srcOf (l ++ l') k = match srcOf l k with | some s => some s | none => srcOf l' k := by
  induction l with
  | nil => rfl
  | cons a l ih => obtain ⟨a, b⟩ := a; simp only [List.cons_append, srcOf]; split <;> simp_all

theorem srcOf_mem {l : List (PKey × Nat)} {k : PKey} {s : Nat} (h : srcOf l k = some s) : (k, s) ∈ l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    simp only [srcOf] at h
    split at h
    · rename_i e; cases h; rw [e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- The state proxy that the first evaluation gets for the value of a property. -/
theorem proxify_eq (h : See T S h2) (x : XV) (hx : Ex' S.m x) : ∃ S' x', S ≤ S' ∧ See T S' h2 ∧ Up true T.H.objs.length S.m S'.m ∧ Ex' S'.m x' ∧
    (∀ (i : Nat) (r : PR Prim), S.m.prx[i]? = some r → S'.m.prx[i]? = some r) ∧ proxifyO E0 false x S.m = .ret (.ok x' S'.m) := by
  unfold proxifyO
  split
  · exact ⟨S, x, St.refl _, h, .refl h.neat, hx, fun _ _ h => h, rfl⟩
  · have push : ∀ (S' : St) (r : PR Prim), (∀ (i : Nat) (r : PR Prim), S.m.prx[i]? = some r → S'.m.prx[i]? = some r) → ∀ (i : Nat) (q : PR Prim), S.m.prx[i]? = some q →
        (S'.m.prx ++ [r])[i]? = some q := fun S' r hS i q hq =>
      (List.getElem?_append_left (lt_of_getElem?_some (hS i q hq))).trans (hS i q hq)
    split
    · obtain ⟨a1, a2, a3, -⟩ := h.source (.ver 0) (fun _ e => by cases e)
      obtain ⟨b1, b2, b3⟩ := a2.proxy ⟨x, [], S.m.nsrc, false, 0⟩ (Nat.lt_succ_self _) (by simp) (ex_low a3 hx)
      exact ⟨_, .prx S.m.prx.length, St.trans a1 b1, b2, a3.trans b3, by simp [Ex', newS], push ⟨S.P, newS S.m (.ver 0)⟩ _ fun _ _ h => h, rfl⟩
    · obtain ⟨a1, a2, a3, -⟩ := h.source (.ver 0) (fun _ e => by cases e)
      obtain ⟨c1, c2, c3, -⟩ := a2.source (.js (.prim (E0.O.ofNat (tLen E0 S.m.objs x)))) (fun _ e => by cases e; trivial)
      obtain ⟨b1, b2, b3⟩ := c2.proxy ⟨x, [(PKey.length, S.m.nsrc + 1)], S.m.nsrc, true, 0⟩ (by simp only [newS]; omega) (by simp [newS]) (ex_low c3 (ex_low a3 hx))
      exact ⟨_, .prx S.m.prx.length, St.trans a1 (St.trans c1 b1), b2, (a3.trans c3).trans b3, by simp [Ex', newS],
        push ⟨S.P, newS (newS S.m (.ver 0)) _⟩ _ fun _ _ h => h, rfl⟩
    · exact ⟨S, x, St.refl _, h, .refl h.neat, hx, fun _ _ h => h, rfl⟩

/-- The proxy `i` has a source for the key `k`. -/
def Has (i : Nat) (k : PKey) (S : St) : Prop := ∃ r s, S.m.prx[i]? = some r ∧ srcOf r.sources k = some s

theorem Has.up {i : Nat} {k : PKey} {S S' : St} (h : S ≤ S') (hs : Has i k S) : Has i k S' := by
  obtain ⟨r, s, h1, h3⟩ := hs
  obtain ⟨l, h4⟩ := h.2.prx i r h1
  exact ⟨_, s, h4, by simp only [srcOf_append, h3]⟩

theorem tHas_eq (os : List (HObj Prim)) (t : XV) (k : PKey) : tHas E0 os t k = (tGop E0 os t k).isSome := by
  cases t <;> try rfl
  exact Bool.or_false _

theorem has_tracked (os : List (HObj Prim)) (t : XV) (k : PKey) : (!tHas E0 os t k || tracked E0 os t k) = true := by
  rw [tHas_eq]
  unfold tracked
  cases t <;> try rfl
  simp only [tGop]
  split
  · split
    · rfl
    · cases propOf _ k <;> rfl
  · rfl

/-- **The first read of a property creates its source** (sec-createpropertysource): what `initial` and `createProp` do in the first evaluation. The source
    has a new number, and it is `~missing~` exactly if the target does not have the key. -/
theorem make (h : See T S h2) (hu : Rest T S.m) {i : Nat} {r : PR Prim} {k : PKey} (hr : S.m.prx[i]? = some r) (hs : srcOf r.sources k = none) (ht : VR T S r.target r.target) :
    ∃ S' s, S ≤ S' ∧ See T S' h2 ∧ Up true T.H.objs.length S.m S'.m ∧ (∃ r', S'.m.prx[i]? = some r' ∧ srcOf r'.sources k = some s) ∧ s < S'.m.nsrc ∧
      (M.resolve S'.m s (T.v1 (src s)) = .missing ↔ tHas E0 S.m.objs r.target k = false) ∧
      ∀ {γ : Type} (f : Nat → MM γ), M.bind (initial E0 r.born r.target k (tHas E0 S.m.objs r.target k)) (fun init => M.bind (createProp i k init) f) S.m = f s S'.m := by
  have hown : ∀ m : HH, m.run = S.m.run → ownAs m r.born = false := by
    intro m e
    obtain ⟨l, hl⟩ := hu.1.prx i r hr
    have := T.born i _ hl
    rw [← h.run1] at this
    simp only [ownAs, e]
    rcases this with this | this <;> simp only at this <;> simp [this]
  -- the initial value
  have h1 : ∃ S' v, S ≤ S' ∧ See T S' h2 ∧ Up true T.H.objs.length S.m S'.m ∧ (∀ x, v = .js x → Ex' S'.m x) ∧ S'.m.prx[i]? = some r ∧
      (v = .missing ↔ tHas E0 S.m.objs r.target k = false) ∧ S'.m.run = S.m.run ∧ initial E0 r.born r.target k (tHas E0 S.m.objs r.target k) S.m = .ret (.ok v S'.m) := by
    cases hh : tHas E0 S.m.objs r.target k with
    | false => exact ⟨S, .missing, St.refl _, h, .refl h.neat, (fun _ e => by cases e), hr, by simp, rfl, rfl⟩
    | true =>
      have hx : Ex' S.m (descV (tGop E0 S.m.objs r.target k)) := by
        have := tGop_rel h hu ht k
        revert this
        cases tGop E0 S.m.objs r.target k with
        | none => intro _; trivial
        | some d =>
          cases tGop E0 h2.objs r.target k with
          | none => exact fun h => h.elim
          | some d' => cases d <;> cases d' <;> intro hd <;> first | exact h.ex hd.1 | exact hd.elim
      obtain ⟨S', x', a1, a2, a3, a4, a5, a6⟩ := proxify_eq h _ hx
      refine ⟨S', .js x', a1, a2, a3, (fun _ e => by cases e; exact a4), a5 i r hr, by simp, a2.run1.trans h.run1.symm, ?_⟩
      simp only [initial, ite_true, M.bind_eq, M.pure_eq]
      show M.bind (tGet E0 r.target k r.target) _ S.m = _
      rw [bind_rest, tGet_eq]
      show M.bind (fun h => proxifyO E0 (ownAs h r.born) _ h) _ S.m = _
      rw [bind_rest]
      simp only [hown S.m rfl, a6]
      rfl
  obtain ⟨S1, v, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h1
  obtain ⟨b1, b2, b3, b4⟩ := a2.source v a4
  obtain ⟨c1, c2, c3⟩ := b2.addS (i := i) (r := r) a5 k (s := S1.m.nsrc) (Nat.lt_succ_self _)
  refine ⟨_, S1.m.nsrc, St.trans a1 (St.trans b1 c1), c2, (a3.trans b3).trans c3, ⟨_, lset_self _ _ _ _ a5, by simp [srcOf_append, hs, srcOf]⟩, Nat.lt_succ_self _, ?_, fun f => ?_⟩
  · rw [c1.2.res (Nat.lt_succ_self _), b4]; exact a6
  · rw [bind_rest, a8]
    show M.bind (createProp i k v) f S1.m = _
    rw [bind_rest]
    have : createProp i k v S1.m = .ret (.ok S1.m.nsrc { newS S1.m v with prx := lset S1.m.prx i { r with sources := r.sources ++ [(k, S1.m.nsrc)] } }) := by
      unfold createProp
      simp only [M.bind, M.newSrc, Prg.bind, addSource, M.pure, prxAt, a5, hown S1.m a7]
      rfl
    rw [this]
    rfl

end

end SvelteReactivity.Pkg00Front30
