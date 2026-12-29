/-
  Annex D.1, package 00-front-30: the memories of two evaluations of one program (`Pkg00Front30Twin.lean`): related values lead to related
  objects and to the same proxies, and `See` is kept when an evaluation creates or changes an object.

  Clause references: sec-state-proxy-records, sec-createpropertysource, sec-createstateproxy, sec-stateproxyownkeys, sec-snapshot-clone.
-/
import SvelteReactivity.Pkg00Front30Twin

namespace SvelteReactivity.Pkg00Front30

open SvelteReactivity.StateExt
open SvelteReactivity.Pkg04State05 (putKey objSet objDel ordSet ordDel)
open SvelteReactivity.Pkg04State06 (beginRun backTo newRun)

set_option linter.unusedSimpArgs false

section
variable {C : Cx} {T : Two C} {S : St} {h2 : HH}

theorem Low.res {a b : HH} (h : Low a b) {s : Nat} (hs : s < a.nsrc) (v : SV Prim) : M.resolve b s v = M.resolve a s v := by
  cases v <;> simp only [M.resolve]
  exact h.inits s hs

namespace See

theorem ex (h : See T S h2) {v w : XV} (hv : VR T S v w) : Ex' S.m v := by
  cases v <;> cases w <;> simp only [VR] at hv <;> first
    | trivial
    | exact hv.2.2
    | (rcases hv with hv | hv
       · exact hv.2.2
       · obtain ⟨-, -, o1, -, e, -⟩ := h.pair _ hv; exact lt_of_getElem?_some e)

theorem _root_.SvelteReactivity.Pkg00Front30.VR.self {v : XV} (hk : T.K v) (he : Ex' S.m v) : VR T S v v := by
  cases v with
  | undef => trivial
  | prim p => exact rfl
  | prx i => exact ⟨rfl, hk, he⟩
  | ho i | ext i => exact .inl ⟨rfl, hk, he⟩

/-- An object that is not a pair was not made by the first evaluation itself. -/
theorem kept (hu : Rest T S.m) {a : Nat} (hk : T.K (.ho a) ∨ T.K (.ext a)) (ha : a < S.m.objs.length) : Own T.H.objs.length S.m a = false ∧ a < T.G.objs.length :=
  ⟨(hu.1.own_eq ha).symm.trans (T.objs a hk (Nat.lt_of_lt_of_le ha hu.1.objs)).1, Nat.lt_of_lt_of_le ha (Nat.le_trans hu.1.objs T.low.objs)⟩

theorem same (h : See T S h2) (hu : Rest T S.m) {a : Nat} (hk : T.K (.ho a) ∨ T.K (.ext a)) (ha : a < S.m.objs.length) :
    ∃ o, S.m.objs[a]? = some o ∧ h2.objs[a]? = some o ∧ OR T S o o := by
  obtain ⟨h1, h3⟩ := kept hu hk ha
  have hf := hu.2.2 rfl a ha h1
  have hs := List.getElem?_eq_getElem ha
  refine ⟨_, hs, (h.old2 a h3).trans ((T.objs a hk (Nat.lt_of_lt_of_le ha hu.1.objs)).2.trans (hf.trans hs)), ?_⟩
  generalize S.m.objs[a] = o at hs
  cases o with
  | ord arr ps n =>
    refine ⟨rfl, ?_, rfl⟩
    have hK := T.objK a arr ps n hk (hf.trans hs)
    have hE := h.firm.objs a arr ps n hs
    clear hs
    induction ps with
    | nil => trivial
    | cons q ps ih => exact ⟨⟨rfl, .self (hK q List.mem_cons_self) (hE q List.mem_cons_self)⟩,
        ih (fun q hq => hK q (List.mem_cons_of_mem _ hq)) (fun q hq => hE q (List.mem_cons_of_mem _ hq))⟩
  | dateOf a => exact rfl
  | _ => trivial

theorem obj (h : See T S h2) (hu : Rest T S.m) {v : XV} {a b : Nat} (hv : v = .ho a ∨ v = .ext a) (hr : AR T S v a b) :
    ∃ o1 o2, S.m.objs[a]? = some o1 ∧ h2.objs[b]? = some o2 ∧ OR T S o1 o2 := by
  rcases hr with ⟨rfl, hk, ha⟩ | hr
  · obtain ⟨o, h1, h3, h4⟩ := h.same hu (hv.imp (· ▸ hk) (· ▸ hk)) ha
    exact ⟨o, o, h1, h3, h4⟩
  · exact (h.pair _ hr).2.2

/-- The proxy of the first evaluation and the same one in the second one: it can have more property sources, and those that are new since the
    start are the properties of the target. -/
theorem prox (h : See T S h2) (hu : Rest T S.m) {i : Nat} (hk : T.K (.prx i)) (hi : i < S.m.prx.length) :
    ∃ r l, S.m.prx[i]? = some r ∧ h2.prx[i]? = some { r with sources := r.sources ++ l } ∧ VR T S r.target r.target ∧ r.version < S.m.nsrc ∧
      (∀ q ∈ r.sources, q.2 < S.m.nsrc) ∧ (T.R (src r.version) → ∀ q ∈ l, M.resolve h2 q.2 (T.v2 (src q.2)) = .missing ↔ tGop E0 h2.objs r.target q.1 = none) := by
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨l1, h3⟩ := hu.1.prx i _ hr
  obtain ⟨l2, h4⟩ := T.low.prx i _ h3
  have ht := T.prxK i _ hk h3
  refine ⟨_, l1 ++ l2, hr, by rw [h.prx2, h4]; simp, .self ht (h.firm.prx i _ hr), (h.neat.srcs i _ hr).1, (h.neat.srcs i _ hr).2, fun hR q hq => ?_⟩
  have hc := T.keys i _ q.1 q.2 h4 hR (by
    simp only [List.append_assoc]
    split
    · rename_i r0 h0
      obtain ⟨l0, h5⟩ := h.low1.prx i r0 h0
      rw [hr] at h5
      have h6 : (S.m.prx[i]).sources = r0.sources ++ l0 := by rw [Option.some.inj h5]
      rw [h6, List.append_assoc, List.drop_left' rfl]
      exact List.mem_append_right _ hq
    · exact List.mem_append_right _ hq)
  have e1 : M.resolve h2 q.2 (T.v2 (src q.2)) = M.resolve T.G q.2 (T.v2 (src q.2)) := by simp only [M.resolve, h.ini2]
  have e2 : tGop E0 h2.objs (S.m.prx[i]).target q.1 = tGop E0 T.G.objs (S.m.prx[i]).target q.1 := by
    have := h.firm.prx i _ hr
    generalize (S.m.prx[i]).target = t at ht this
    cases t with
    | ho a => simp only [tGop, h.old2 a (kept hu (.inl ht) this).2]
    | _ => rfl
  rw [e1, e2]; exact hc

/-- Related values are equal together: an identity is an identity on both sides. -/
theorem one (h : See T S h2) (hu : Rest T S.m) {v w v' w' : XV} (hv : VR T S v w) (hv' : VR T S v' w') : v = v' ↔ w = w' := by
  have key : ∀ (f : Nat → XV), (∀ a, T.K (f a) → T.K (.ho a) ∨ T.K (.ext a)) → ∀ a b a' b', AR T S (f a) a b → AR T S (f a') a' b' → (a = a' ↔ b = b') := by
    intro f hf a b a' b' h1 h3
    have cross : ∀ a b a' b', a = b → T.K (f a) → a < S.m.objs.length → (a', b') ∈ S.P → (a ≠ a' ∧ b ≠ b') := by
      intro a b a' b' e k1 k2 k3
      obtain ⟨c1, c2⟩ := kept hu (hf _ k1) k2
      obtain ⟨d1, d2, -⟩ := h.pair _ k3
      refine ⟨fun e => ?_, fun e' => ?_⟩
      · subst e; rw [c1] at d1; cases d1
      · subst e; subst e'; exact absurd d2 (Nat.not_le.mpr c2)
    rcases h1 with ⟨e, k1, k2⟩ | h1 <;> rcases h3 with ⟨e', k1', k2'⟩ | h3
    · subst e; subst e'; exact Iff.rfl
    · have := cross a b a' b' e k1 k2 h3; exact ⟨fun e => absurd e this.1, fun e => absurd e this.2⟩
    · have := cross a' b' a b e' k1' k2' h1; exact ⟨fun e => absurd e.symm this.1, fun e => absurd e.symm this.2⟩
    · exact h.inj _ h1 _ h3
  cases v <;> cases w <;> simp only [VR] at hv <;> cases v' <;> cases w' <;> simp only [VR] at hv' <;>
    simp only [reduceCtorEq, XJ.prim.injEq, XJ.ho.injEq, XJ.ext.injEq, XJ.prx.injEq, hv, hv']
  · exact key .ext (fun _ h => .inr h) _ _ _ _ hv hv'
  · exact key .ho (fun _ h => .inl h) _ _ _ _ hv hv'

/-- The first evaluation goes on: the objects that it had are the same. -/
theorem grow (h : See T S h2) {m : HH} (hu : Up true T.H.objs.length S.m m) (hs : Same S.m.objs.length S.m m) (hf : Firm T.v1 m)
    (f1 : m.rx = S.m.rx) (f2 : m.untrack = S.m.untrack) (f3 : m.owned = S.m.owned) (f4 : m.run = S.m.run) : S ≤ ⟨S.P, m⟩ ∧ See T ⟨S.P, m⟩ h2 := by
  have hle : S ≤ ⟨S.P, m⟩ := ⟨fun _ h => h, hu.1.toLow⟩
  refine ⟨hle, { low1 := h.low1.trans hu.1.toLow, neat := hu.2.1, firm := hf, prx2 := h.prx2, ini2 := h.ini2, nsrc2 := h.nsrc2, old2 := h.old2, len2 := h.len2, un2 := h.un2, pair := ?_, inj := h.inj,
                 rx1 := by rw [f1]; exact h.rx1, rx2 := h.rx2, unt := by rw [f2]; exact h.unt, own1 := by rw [f3]; exact h.own1, own2 := h.own2, run1 := by rw [f4]; exact h.run1 }⟩
  intro q hq
  obtain ⟨a, b, o1, o2, c, d, e⟩ := h.pair q hq
  have hl := lt_of_getElem?_some c
  exact ⟨(hu.1.own_eq hl).trans a, b, o1, o2, (hs _ hl).trans c, d, Mono.up hle e⟩

/-- A change of the second memory that touches no object. -/
theorem flag2 (h : See T S h2) {m : HH} (g1 : m.prx = h2.prx) (g2 : m.objs = h2.objs) (g3 : m.nsrc = h2.nsrc) (g4 : m.inits = h2.inits) (f1 : m.rx = h2.rx)
    (f2 : m.untrack = h2.untrack) (f3 : m.owned = h2.owned) : See T S m :=
  { h with prx2 := g1.trans h.prx2, ini2 := g4.trans h.ini2, nsrc2 := g3.trans h.nsrc2, old2 := by rw [g2]; exact h.old2, len2 := by rw [g2]; exact h.len2,
           un2 := by rw [g2]; exact h.un2, pair := by rw [g2]; exact h.pair, rx2 := by rw [f1]; exact h.rx2, unt := by rw [f2]; exact h.unt, own2 := by rw [f3]; exact h.own2 }

end See

/-- The rest of the memory does not matter for `Firm`. -/
theorem Firm.flags {v1 : Nat → SV Prim} {h h' : HH} (hf : Firm v1 h) (g1 : h'.prx = h.prx) (g2 : h'.objs = h.objs) (g3 : h'.nsrc = h.nsrc) (g4 : h'.inits = h.inits) : Firm v1 h' := by
  have ex : ∀ v, Ex' h v → Ex' h' v := fun v hv => by cases v <;> simp_all [Ex']
  refine ⟨fun i r hr => ex _ (hf.prx i r (g1 ▸ hr)), fun a arr ps n ho q hq => ex _ (hf.objs a arr ps n (g2 ▸ ho) q hq), fun s v hs hv => ex _ (hf.srcs s v (g3 ▸ hs) ?_)⟩
  simpa only [M.resolve, g4] using hv

/-! ### Objects: creation and change -/

theorem Al.imp {α β : Type} {A : St → α → β → Prop} {Q : α → Prop} (hq : ∀ a b, A S a b → Q a) : ∀ {l : List α} {m : List β}, Al A S l m → ∀ a ∈ l, Q a
  | [], _, _, _, h => by cases h
  | a :: l, b :: m, h, x, hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hq _ _ h.1) (Al.imp hq h.2 x)

/-- No fence. -/
def NoF (o : HObj Prim) : Prop := ∀ lo, o ≠ .mapOf (.ext lo)

/-- The memories after both evaluations have created an object. -/
theorem See.push (h : See T S h2) {o1 o2 : HObj Prim} (n1 : NoF o1) (n2 : NoF o2) (ho : OR T S o1 o2) :
    let S' : St := ⟨(S.m.objs.length, h2.objs.length) :: S.P, { S.m with objs := S.m.objs ++ [o1] }⟩
    S ≤ S' ∧ See T S' { h2 with objs := h2.objs ++ [o2] } := by
  intro S'
  have hup := up_push (ro := true) (n := T.H.objs.length) h.neat [o1] fun lo hm => absurd (List.mem_singleton.mp hm).symm (n1 lo)
  have hle : S ≤ S' := ⟨fun _ h => List.mem_cons_of_mem _ h, hup.1.toLow⟩
  have h1l : ∀ {a}, a < S.m.objs.length → (S.m.objs ++ [o1])[a]? = S.m.objs[a]? := fun ha => List.getElem?_append_left ha
  have h2l : ∀ {a}, a < h2.objs.length → (h2.objs ++ [o2])[a]? = h2.objs[a]? := fun ha => List.getElem?_append_left ha
  have hold : ∀ q ∈ S.P, q.1 < S.m.objs.length ∧ q.2 < h2.objs.length := fun q hq => by
    obtain ⟨-, -, _, _, a, b, -⟩ := h.pair q hq; exact ⟨lt_of_getElem?_some a, lt_of_getElem?_some b⟩
  refine ⟨hle, { h with low1 := h.low1.trans hup.1.toLow, neat := hup.2.1, firm := ?_, old2 := ?_, len2 := ?_, un2 := ?_, pair := ?_, inj := ?_ }⟩
  · refine ⟨fun i r hr => (h.firm.prx i r hr).low hup.1.toLow, fun a arr ps n ha q hq => ?_, fun s v hs hv => (h.firm.srcs s v hs hv).low hup.1.toLow⟩
    simp only [S'] at ha
    by_cases hl : a < S.m.objs.length
    · rw [h1l hl] at ha; exact (h.firm.objs a arr ps n ha q hq).low hup.1.toLow
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hl)] at ha
      have := List.mem_singleton.mp (List.mem_of_getElem? ha)
      subst this
      cases o2 <;> simp only [OR] at ho
      exact (Al.imp (Q := fun q => Ex' S.m q.2) (fun _ _ k => h.ex k.2) ho.2.1 q hq).low hup.1.toLow
  · exact fun a ha => (h2l (Nat.lt_of_lt_of_le ha h.len2)).trans (h.old2 a ha)
  · simp only [List.length_append]; exact Nat.le_trans h.len2 (Nat.le_add_right _ _)
  · intro b hb hl
    by_cases hlt : b < h2.objs.length
    · exact (fenced_push (fun lo hm => absurd (List.mem_singleton.mp hm).symm (n2 lo)) hlt).trans (h.un2 b hb hlt)
    · have : b = h2.objs.length := by simp only [List.length_append, List.length_singleton] at hl; omega
      subst this; exact fenced_new n2
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨?_, h.len2, o1, o2, by simp [S'], by simp, Mono.up hle ho⟩
      simp only [Own, S', fenced_new n1, Bool.not_false, Bool.and_true, decide_eq_true_eq]
      exact h.low1.objs
    · obtain ⟨a, b, x, y, c, d, e⟩ := h.pair q hq
      exact ⟨(hup.1.own_eq (hold q hq).1).trans a, b, x, y, (h1l (hold q hq).1).trans c, (h2l (hold q hq).2).trans d, Mono.up hle e⟩
  · intro q hq q' hq'
    rcases List.mem_cons.mp hq with rfl | hq <;> rcases List.mem_cons.mp hq' with rfl | hq'
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · have := hold q' hq'; simp only; omega
    · have := hold q hq; simp only; omega
    · exact h.inj q hq q' hq'

theorem lset_len {α : Type} (o : α) : ∀ (l : List α) (i : Nat), (lset l i o).length = l.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => by simp only [lset, List.length_cons, lset_len o l i]

/-- The memories after both evaluations have changed a pair of objects. -/
theorem See.set (h : See T S h2) {a b : Nat} (hp : (a, b) ∈ S.P) {o1 o2 o1' o2' : HObj Prim} (e1 : S.m.objs[a]? = some o1) (e2 : h2.objs[b]? = some o2)
    (n1 : ∀ v, o1 = .mapOf v ↔ o1' = .mapOf v) (n2 : ∀ v, o2 = .mapOf v ↔ o2' = .mapOf v) (ho : OR T S o1' o2') :
    S ≤ ⟨S.P, { S.m with objs := lset S.m.objs a o1' }⟩ ∧ See T ⟨S.P, { S.m with objs := lset S.m.objs a o1' }⟩ { h2 with objs := lset h2.objs b o2' } := by
  obtain ⟨w1, w2, -⟩ := h.pair _ hp
  have hup := up_obj (ro := true) (n := T.H.objs.length) h.neat e1 n1 fun _ => w1
  have hle : S ≤ ⟨S.P, { S.m with objs := lset S.m.objs a o1' }⟩ := ⟨fun _ h => h, hup.1.toLow⟩
  refine ⟨hle, { h with low1 := h.low1.trans hup.1.toLow, neat := hup.2.1, firm := ?_, old2 := ?_, len2 := ?_, un2 := ?_, pair := ?_ }⟩
  · refine ⟨fun i r hr => (h.firm.prx i r hr).low hup.1.toLow, fun c arr ps n hc q hq => ?_, fun s v hs hv => (h.firm.srcs s v hs hv).low hup.1.toLow⟩
    simp only at hc
    by_cases e : c = a
    · subst e
      rw [lset_self _ _ _ _ e1] at hc; cases hc
      cases o2' <;> simp only [OR] at ho
      exact (Al.imp (Q := fun q => Ex' S.m q.2) (fun _ _ k => h.ex k.2) ho.2.1 q hq).low hup.1.toLow
    · rw [lset_getElem?_ne _ _ _ _ e] at hc; exact (h.firm.objs c arr ps n hc q hq).low hup.1.toLow
  · exact fun c hc => (lset_getElem?_ne _ _ _ _ (by simp only at w2; omega)).trans (h.old2 c hc)
  · simp only [lset_len]; exact h.len2
  · intro c hc hl
    simp only [lset_len] at hl
    exact (fenced_set e2 n2 c).trans (h.un2 c hc hl)
  · intro q hq
    obtain ⟨x, y, p1, p2, c, d, e⟩ := h.pair q hq
    have hinj := h.inj q hq _ hp
    refine ⟨(hup.1.own_eq (lt_of_getElem?_some c)).trans x, y, ?_⟩
    by_cases hq1 : q.1 = a
    · have hq2 := hinj.mp hq1
      simp only at hq2
      rw [hq1, hq2]
      exact ⟨o1', o2', lset_self _ _ _ _ e1, lset_self _ _ _ _ e2, Mono.up hle ho⟩
    · exact ⟨p1, p2, (lset_getElem?_ne _ _ _ _ hq1).trans c, (lset_getElem?_ne _ _ _ _ fun hq2 => hq1 (hinj.mpr hq2)).trans d, Mono.up hle e⟩

/-! ### The answers about a target and a value are the same -/

/-- Two property descriptors. -/
def DV (T : Two C) (S : St) : Desc Prim → Desc Prim → Prop
  | .data v w e c, .data v' w' e' c' => VR T S v v' ∧ w = w' ∧ e = e' ∧ c = c' ∧ w = true
  | _, _ => False

instance : Mono (DV T) where
  up := fun {S S' a b} h hv => by
    cases a <;> cases b <;> simp only [DV] at hv ⊢
    exact ⟨Mono.up h hv.1, hv.2⟩

theorem propOf_rel {ps qs : List (PKey × XV)} (h : PsR T S ps qs) (k : PKey) : OptR (VR T) S (propOf ps k) (propOf qs k) := by
  induction ps generalizing qs with
  | nil => cases qs with | nil => trivial | cons => exact h.elim
  | cons p ps ih => cases qs with
    | nil => exact h.elim
    | cons q qs =>
      obtain ⟨⟨h1, h3⟩, h4⟩ := h
      obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
      simp only at h1 h3
      subst h1
      simp only [propOf]
      split
      · exact h3
      · exact ih h4

theorem keys_rel {ps qs : List (PKey × XV)} (h : PsR T S ps qs) : ps.map (·.1) = qs.map (·.1) := by
  induction ps generalizing qs with
  | nil => cases qs with | nil => rfl | cons => exact h.elim
  | cons p ps ih => cases qs with
    | nil => exact h.elim
    | cons q qs => simp only [List.map_cons, ih h.2, h.1.1]

theorem filter_rel {ps qs : List (PKey × XV)} (h : PsR T S ps qs) (f : PKey → Bool) : PsR T S (ps.filter fun q => f q.1) (qs.filter fun q => f q.1) := by
  induction ps generalizing qs with
  | nil => cases qs with | nil => trivial | cons => exact h.elim
  | cons p ps ih => cases qs with
    | nil => exact h.elim
    | cons q qs =>
      simp only [List.filter_cons, h.1.1]
      split
      · exact ⟨h.1, ih h.2⟩
      · exact ih h.2

theorem putKey_rel {ps qs : List (PKey × XV)} (h : PsR T S ps qs) (k : PKey) {v w : XV} (hv : VR T S v w) : PsR T S (putKey ps k v) (putKey qs k w) := by
  induction ps generalizing qs with
  | nil => cases qs with | nil => exact ⟨⟨rfl, hv⟩, trivial⟩ | cons => exact h.elim
  | cons p ps ih => cases qs with
    | nil => exact h.elim
    | cons q qs =>
      obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
      obtain ⟨⟨h1, h3⟩, h4⟩ := h
      simp only at h1 h3
      subst h1
      simp only [putKey]
      split
      · exact ⟨⟨rfl, hv⟩, h4⟩
      · exact ⟨⟨rfl, h3⟩, ih h4⟩

theorem append_rel {α β : Type} {A : St → α → β → Prop} : ∀ {a a' : List α} {b b' : List β}, Al A S a b → Al A S a' b' → Al A S (a ++ a') (b ++ b')
  | [], _, [], _, _, k => k
  | _ :: _, _, _ :: _, _, h, k => ⟨h.1, append_rel h.2 k⟩

variable (h : See T S h2) (hu : Rest T S.m)
include h hu

theorem tGop_rel {t t' : XV} (ht : VR T S t t') (k : PKey) : OptR (DV T) S (tGop E0 S.m.objs t k) (tGop E0 h2.objs t' k) := by
  cases t <;> cases t' <;> simp only [VR] at ht <;> try trivial
  obtain ⟨o1, o2, e1, e2, e3⟩ := h.obj hu (.inl rfl) ht
  simp only [tGop, e1, e2]
  cases o1 <;> cases o2 <;> simp only [OR] at e3 <;> try trivial
  obtain ⟨rfl, e4, rfl⟩ := e3
  simp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have := propOf_rel e4 k
    revert this
    cases propOf _ k <;> cases propOf _ k <;> intro this <;> first | exact this.elim | exact ⟨this, rfl, rfl, rfl, rfl⟩ | trivial

theorem tHas_rel {t t' : XV} (ht : VR T S t t') (k : PKey) : tHas E0 S.m.objs t k = tHas E0 h2.objs t' k := by
  have := tGop_rel h hu ht k
  cases t <;> cases t' <;> simp only [VR] at ht <;> try rfl
  simp only [tHas]
  revert this
  cases tGop E0 S.m.objs _ k <;> cases tGop E0 h2.objs _ k <;> intro this <;> first | exact this.elim | rfl

theorem tKeys_rel {t t' : XV} (ht : VR T S t t') : tKeys E0 S.m.objs t = tKeys E0 h2.objs t' := by
  cases t <;> cases t' <;> simp only [VR] at ht <;> try rfl
  obtain ⟨o1, o2, e1, e2, e3⟩ := h.obj hu (.inl rfl) ht
  simp only [tKeys, e1, e2]
  cases o1 <;> cases o2 <;> simp only [OR] at e3 <;> try trivial
  obtain ⟨rfl, e4, rfl⟩ := e3
  have k1 := keys_rel (filter_rel e4 fun k => match k with | .idx _ => true | _ => false)
  have k2 := keys_rel (filter_rel e4 fun k => match k with | .idx _ => false | _ => true)
  have : ∀ (a b a' b' m : List PKey), a = a' → b = b' → (a ++ m) ++ b = (a' ++ m) ++ b' := fun _ _ _ _ _ e e' => by rw [e, e']
  exact this _ _ _ _ _ k1 k2

theorem kindOf_rel {t t' : XV} (ht : VR T S t t') : kindOf E0 S.m.objs t = kindOf E0 h2.objs t' := by
  cases t <;> cases t' <;> simp only [VR] at ht <;> try rfl
  obtain ⟨o1, o2, e1, e2, e3⟩ := h.obj hu (.inl rfl) ht
  simp only [kindOf, e1, e2]
  cases o1 <;> cases o2 <;> simp only [OR] at e3 <;> try rfl
  rename_i a _ _ _ _ _
  obtain ⟨rfl, -, -⟩ := e3
  cases a <;> rfl

theorem vIsArray_rel {v w : XV} (hv : VR T S v w) : vIsArray E0 S.m v = vIsArray E0 h2 w := by
  have hk := kindOf_rel h hu hv
  cases v <;> cases w <;> simp only [VR] at hv <;> try rfl
  · obtain ⟨rfl, k1, k2⟩ := hv
    obtain ⟨r, l, e1, e2, -⟩ := h.prox hu k1 k2
    simp only [vIsArray, proxyOf, prxAt, e1, e2]
  · simp only [vIsArray, proxyOf, hk]

theorem vKind_rel {v w : XV} (hv : VR T S v w) : vKind E0 S.m v = vKind E0 h2 w := by
  have hk := kindOf_rel h hu hv
  cases v <;> cases w <;> simp only [VR] at hv <;> try rfl
  · obtain ⟨rfl, k1, k2⟩ := hv
    obtain ⟨r, l, e1, e2, e3, -⟩ := h.prox hu k1 k2
    simp only [vKind, proxyOf, prxAt, e1, e2, kindOf_rel h hu e3]
  · simp only [vKind, proxyOf, hk]

/-! ### Records -/

/-- Two records. -/
def RecR (T : Two C) (S : St) (a b : Rec) : Prop := a.kind = b.kind ∧ a.id = b.id ∧ PsR T S a.els b.els

omit h hu in
theorem dec_rel {o1 o2 : HObj Prim} (ho : OR T S o1 o2) : OptR (RecR T) S (Rec.dec o1) (Rec.dec o2) := by
  cases o1 <;> cases o2 <;> simp only [OR] at ho <;> try trivial
  rename_i a ps n b qs m
  obtain ⟨rfl, ho, rfl⟩ := ho
  cases a
  · cases ps <;> cases qs <;> try exact ho.elim
    · trivial
    · rename_i p ps q qs
      obtain ⟨⟨h1, h3⟩, h4⟩ := ho
      obtain ⟨k, v⟩ := p; obtain ⟨k', v'⟩ := q
      simp only at h1 h3
      subst h1
      cases v <;> cases v' <;> simp only [VR] at h3
      case prim => subst h3; unfold Rec.dec; split <;> simp_all [OptR, RecR]
      all_goals (simp only [Rec.dec]; trivial)
  · trivial

theorem rec_rel {a b : Nat} (hv : VR T S (.ext a) (.ext b)) : OptR (RecR T) S (recAt S.m a) (recAt h2 b) := by
  obtain ⟨o1, o2, e1, e2, e3⟩ := h.obj hu (.inr rfl) hv
  simp only [recAt, e1, e2, Option.bind_some]
  exact dec_rel e3

end

end SvelteReactivity.Pkg00Front30
