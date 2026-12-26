/-
  Annex D.1, package 06-props-08: Clone as a depth-first search (see `Pkg06Props08Deep.lean`).

  Clause references: sec-evaluateinspect, sec-snapshot-clone.
-/
import SvelteReactivity.Pkg06Props08Deep

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg06Props08

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg14ElementDirectives06

variable {P : Type} [DecidableEq P] (E : Env P) (it : List (HObj P) → XJ P → List Nat)

/-- The node is the copy of an array or plain object. -/
def Node.isOrd : Node P → Bool
  | .ord _ _ _ => true
  | _ => false

/-- `c` is what Clone returns for `v` (sec-snapshot-clone), when the Map `cloned` is `cl` and the copies are
  `ns`: `v` itself for a primitive value, an EventTarget and an object that StructuredClone cannot
  copy; a copy of its kind; for an array or plain object (the only entries of `cloned`, see `Ent`), the
  copy that `cloned` holds for it. For a Map, Set or Date, the signals that its contents read are
  among `T`. -/
inductive Img (h : H P) (T : List Nat) (cl : List (XJ P × CV P)) (ns : List (Node P)) : XJ P → CV P → Prop
  | keep (v : XJ P) : cls E h v = .keep → Img h T cl ns v (.val v)
  | map (v : XJ P) (j : Nat) : cls E h v = .map → (∀ s ∈ it h.objs v, s ∈ T) → ns[j]? = some (.mapOf v) → Img h T cl ns v (.node j)
  | set (v : XJ P) (j : Nat) : cls E h v = .set → (∀ s ∈ it h.objs v, s ∈ T) → ns[j]? = some (.setOf v) → Img h T cl ns v (.node j)
  | date (v : XJ P) (j : Nat) : cls E h v = .date → (∀ s ∈ it h.objs v, s ∈ T) → ns[j]? = some (.dateOf (dateAddr h v)) → Img h T cl ns v (.node j)
  | inst (v : XJ P) (a j : Nat) : cls E h v = .inst a → ns[j]? = some (.inst a) → Img h T cl ns v (.node j)
  | shared (v : XJ P) (c : CV P) : seen cl v = some c → Img h T cl ns v c

/-- The property `k` of `v` has been read, and `ps` holds the image of the value that it holds. -/
structure KDone (σ : Nat → SV P) (h : H P) (T : List Nat) (cl : List (XJ P × CV P)) (ns : List (Node P)) (ps : List (PKey × CV P))
    (v : XJ P) (k : PKey) : Prop where
  read : KRead E σ h T v k
  val : ∀ x, Holds E σ h v k x → Here E h x ∧ ∃ c, (k, c) ∈ ps ∧ Img E it h T cl ns x c

/-- The entry `q` of a copy of `v` is right: if the property holds a value, the entry is the image of that value. -/
structure Right (σ : Nat → SV P) (h : H P) (T : List Nat) (cl : List (XJ P × CV P)) (ns : List (Node P)) (v : XJ P) (q : PKey × CV P) : Prop where
  read : KRead E σ h T v q.1
  val : ∀ x, Holds E σ h v q.1 x → Here E h x ∧ Img E it h T cl ns x q.2

/-- The copy `ord arr ps n` of the array or plain object `v` is complete, `v` has been read completely, and the
  copy has only properties that `v` has (elements below its length that are present; enumerable
  String properties). -/
def Full (σ : Nat → SV P) (h : H P) (T : List Nat) (cl : List (XJ P × CV P)) (ns : List (Node P)) (v : XJ P) (arr : Bool)
    (ps : List (PKey × CV P)) (n : Nat) : Prop :=
  (cls E h v = .array ∧ arr = true ∧ KRead E σ h T v PKey.length ∧ (∀ x, Holds E σ h v PKey.length x → n = lenJ E x) ∧
    (∀ m, m < n → KAll E h T v (.idx m) ∧ KDone E it σ h T cl ns ps v (.idx m)) ∧
    ∀ q ∈ ps, (∃ m, m < n ∧ q.1 = .idx m) ∧ Present E σ h v q.1 ∧ Right E it σ h T cl ns v q) ∨
  (cls E h v = .plain ∧ arr = false ∧ (∀ i r, proxyOf E v = some i → prxAt h i = some r → r.version ∈ T ∧ ∀ k, KeyIn E σ h T r k) ∧
    (∀ k, EnumProp E σ h v k → KDone E it σ h T cl ns ps v k) ∧ ∀ q ∈ ps, EnumProp E σ h v q.1 ∧ Right E it σ h T cl ns v q)

/-- The entry `(v, c)` of `cloned` is complete; its copy has a number from `b` on. -/
structure Ent (σ : Nat → SV P) (h : H P) (T : List Nat) (cl : List (XJ P × CV P)) (ns : List (Node P)) (b : Nat) (v : XJ P) (c : CV P) : Prop where
  here : Here E h v
  node : ∃ j arr ps n, c = .node j ∧ b ≤ j ∧ ns[j]? = some (.ord arr ps n) ∧ Full E it σ h T cl ns v arr ps n

/-- Entries and copies are only added. -/
structure Step (st st' : CS P) : Prop where
  cl : ∀ x c, seen st.1 x = some c → seen st'.1 x = some c
  ns : ∀ (j : Nat) nd, st.2[j]? = some nd → st'.2[j]? = some nd

/-- What a completed part of Clone has added to `st`: complete entries, and copies whose properties hold
  images of values. -/
structure Acc (σ : Nat → SV P) (h : H P) (T : List Nat) (st st' : CS P) : Prop where
  step : Step st st'
  ents : ∀ x c, seen st'.1 x = some c → seen st.1 x = some c ∨ Ent E it σ h T st'.1 st'.2 st.2.length x c
  filled : ∀ (j : Nat) a ps n, st.2.length ≤ j → st'.2[j]? = some (.ord a ps n) → ∀ q ∈ ps, ∃ x, Here E h x ∧ Img E it h T st'.1 st'.2 x q.2

variable {E} {it} {σ : Nat → SV P}

theorem Step.len {st st' : CS P} (a : Step st st') : st.2.length ≤ st'.2.length := by
  rcases Nat.lt_or_ge st'.2.length st.2.length with h | h
  · have := a.ns st'.2.length _ (List.getElem?_eq_getElem h)
    exact absurd (List.getElem?_eq_some_iff.mp this).1 (Nat.lt_irrefl _)
  · exact h

theorem cls_later {h h' : H P} (a : Later E σ h h') {v : XJ P} (hv : Here E h v) : cls E h' v = cls E h v ∧ dateAddr h' v = dateAddr h v := by
  have hk : vKind E h' v = vKind E h v := by
    unfold vKind
    split
    · rename_i i hi
      obtain ⟨r, hr⟩ := hv i hi
      obtain ⟨r', hr', ht, _⟩ := a.prx i r hr
      simp only [hr, hr', ht, a.objs]
    · rw [a.objs]
  constructor
  · unfold cls isEventTarget; rw [hk, a.objs]
  · unfold dateAddr; rw [a.objs]

theorem Img.mono {h h' : H P} (a : Later E σ h h') {T T' : List Nat} (hTT : ∀ s ∈ T, s ∈ T') {cl cl' : List (XJ P × CV P)} {ns ns' : List (Node P)}
    (hcl : ∀ x c, seen cl x = some c → seen cl' x = some c) (hns : ∀ (j : Nat) nd, ns[j]? = some nd → nd.isOrd = false → ns'[j]? = some nd)
    {v : XJ P} (hv : Here E h v) {c : CV P} (i : Img E it h T cl ns v c) : Img E it h' T' cl' ns' v c := by
  obtain ⟨h1, h2⟩ := cls_later a hv
  cases i with
  | keep hc => exact .keep v (h1.trans hc)
  | map j hc hr hj => exact .map v j (h1.trans hc) (by rw [a.objs]; exact fun s hs => hTT s (hr s hs)) (hns j _ hj rfl)
  | set j hc hr hj => exact .set v j (h1.trans hc) (by rw [a.objs]; exact fun s hs => hTT s (hr s hs)) (hns j _ hj rfl)
  | date j hc hr hj => exact .date v j (h1.trans hc) (by rw [a.objs]; exact fun s hs => hTT s (hr s hs)) (by rw [h2]; exact hns j _ hj rfl)
  | inst b j hc hj => exact .inst v b j (h1.trans hc) (hns j _ hj rfl)
  | shared _ hs => exact .shared v c (hcl v c hs)

theorem Img.weaken {h : H P} {T T' : List Nat} (hTT : ∀ s ∈ T, s ∈ T') {cl : List (XJ P × CV P)} {ns : List (Node P)} {v : XJ P} {c : CV P}
    (i : Img E it h T cl ns v c) : Img E it h T' cl ns v c := by
  cases i with
  | keep hc => exact .keep v hc
  | map j hc hr hj => exact .map v j hc (fun s hs => hTT s (hr s hs)) hj
  | set j hc hr hj => exact .set v j hc (fun s hs => hTT s (hr s hs)) hj
  | date j hc hr hj => exact .date v j hc (fun s hs => hTT s (hr s hs)) hj
  | inst b j hc hj => exact .inst v b j hc hj
  | shared _ hs => exact .shared v c hs

theorem KDone.mono {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {T T' : List Nat} (hTT : ∀ s ∈ T, s ∈ T')
    {cl cl' : List (XJ P × CV P)} {ns ns' : List (Node P)} {ps ps' : List (PKey × CV P)}
    (hcl : ∀ x c, seen cl x = some c → seen cl' x = some c) (hns : ∀ (j : Nat) nd, ns[j]? = some nd → nd.isOrd = false → ns'[j]? = some nd)
    (hps : ∀ q ∈ ps, q ∈ ps') {v : XJ P} (hv : Here E h v) {k : PKey} (d : KDone E it σ h T cl ns ps v k) : KDone E it σ h' T' cl' ns' ps' v k := by
  refine ⟨d.read.later o a hTT hv, fun x hx => ?_⟩
  obtain ⟨h1, c, h2, h3⟩ := d.val x (hx.back o a hv d.read)
  exact ⟨h1.fwd E a, c, hps _ h2, h3.mono a hTT hcl hns h1⟩

theorem Right.mono {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {T T' : List Nat} (hTT : ∀ s ∈ T, s ∈ T')
    {cl cl' : List (XJ P × CV P)} {ns ns' : List (Node P)}
    (hcl : ∀ x c, seen cl x = some c → seen cl' x = some c) (hns : ∀ (j : Nat) nd, ns[j]? = some nd → nd.isOrd = false → ns'[j]? = some nd)
    {v : XJ P} (hv : Here E h v) {q : PKey × CV P} (d : Right E it σ h T cl ns v q) : Right E it σ h' T' cl' ns' v q := by
  refine ⟨d.read.later o a hTT hv, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := d.val x (hx.back o a hv d.read)
  exact ⟨h1.fwd E a, h2.mono a hTT hcl hns h1⟩

theorem Full.mono (hT : TLaws E.T) {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {T T' : List Nat} (hTT : ∀ s ∈ T, s ∈ T')
    {cl cl' : List (XJ P × CV P)} {ns ns' : List (Node P)}
    (hcl : ∀ x c, seen cl x = some c → seen cl' x = some c) (hns : ∀ (j : Nat) nd, ns[j]? = some nd → nd.isOrd = false → ns'[j]? = some nd)
    {v : XJ P} (hv : Here E h v) {arr : Bool} {ps : List (PKey × CV P)} {n : Nat} (f : Full E it σ h T cl ns v arr ps n) : Full E it σ h' T' cl' ns' v arr ps n := by
  have hc := (cls_later a hv).1
  rcases f with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h7⟩
  · exact Or.inl ⟨hc.trans h1, h2, h3.later o a hTT hv, fun x hx => h4 x (hx.back o a hv h3), fun m hm =>
      ⟨(h5 m hm).1.later o a hTT hv, (h5 m hm).2.mono o a hTT hcl hns (fun _ hq => hq) hv⟩, fun q hq =>
      ⟨(h6 q hq).1, (h6 q hq).2.1.fwd o a, (h6 q hq).2.2.mono o a hTT hcl hns hv⟩⟩
  · refine Or.inr ⟨hc.trans h1, h2, fun i r' hi hr' => ?_, fun k hk => (h4 k (hk.back hT o a hv)).mono o a hTT hcl hns (fun _ hq => hq) hv, fun q hq =>
      ⟨(h7 q hq).1.fwd hT o a, (h7 q hq).2.mono o a hTT hcl hns hv⟩⟩
    obtain ⟨r, hr⟩ := hv i hi
    obtain ⟨h5, h6⟩ := h3 i r hi hr
    exact ⟨by rw [(a.same hr hr').2]; exact hTT _ h5, fun k => (h6 k).later hT o a hr hr' hTT⟩

theorem Ent.mono (hT : TLaws E.T) {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {T T' : List Nat} (hTT : ∀ s ∈ T, s ∈ T')
    {cl cl' : List (XJ P × CV P)} {ns ns' : List (Node P)} {b b' : Nat} (hb : b' ≤ b)
    (hcl : ∀ x c, seen cl x = some c → seen cl' x = some c) (hns : ∀ (j : Nat) nd, ns[j]? = some nd → (nd.isOrd = true → b ≤ j) → ns'[j]? = some nd)
    {v : XJ P} {c : CV P} (e : Ent E it σ h T cl ns b v c) : Ent E it σ h' T' cl' ns' b' v c := by
  obtain ⟨h1, j, arr, ps, n, h2, h3, h4, h5⟩ := e
  exact ⟨h1.fwd E a, j, arr, ps, n, h2, Nat.le_trans hb h3, hns j _ h4 (fun _ => h3),
    h5.mono hT o a hTT hcl (fun j nd hj hn => hns j nd hj (fun hc => by rw [hn] at hc; cases hc)) h1⟩

theorem Step.refl (st : CS P) : Step st st := ⟨fun _ _ h => h, fun _ _ h => h⟩
theorem Step.trans {a b c : CS P} (h1 : Step a b) (h2 : Step b c) : Step a c :=
  ⟨fun x d h => h2.cl x d (h1.cl x d h), fun j nd h => h2.ns j nd (h1.ns j nd h)⟩

theorem Acc.refl {h : H P} {T : List Nat} (st : CS P) : Acc E it σ h T st st :=
  ⟨Step.refl st, fun _ _ h => Or.inl h, fun _ _ _ _ hj hs => absurd (List.getElem?_eq_some_iff.mp hs).1 (Nat.not_lt.mpr hj)⟩

theorem Acc.trans (hT : TLaws E.T) {h1 h2 : H P} (o : Ok E σ h1) (o2 : Ok E σ h2) (a : Later E σ h1 h2) {T1 T2 T : List Nat} (t1 : ∀ s ∈ T1, s ∈ T) (t2 : ∀ s ∈ T2, s ∈ T)
    {st st1 st2 : CS P} (p : Acc E it σ h1 T1 st st1) (q : Acc E it σ h2 T2 st1 st2) : Acc E it σ h2 T st st2 := by
  refine ⟨p.step.trans q.step, fun x c hx => ?_, fun j ar ps n hj hs qq hq => ?_⟩
  · rcases q.ents x c hx with h3 | h3
    · rcases p.ents x c h3 with h4 | h4
      · exact Or.inl h4
      · exact Or.inr (h4.mono hT o a t1 (Nat.le_refl _) q.step.cl (fun j nd hj _ => q.step.ns j nd hj))
    · exact Or.inr (h3.mono hT o2 (Later.refl E σ h2) t2 p.step.len (fun _ _ h => h) (fun _ _ hj _ => hj))
  · rcases Nat.lt_or_ge j st1.2.length with hlt | hge
    · have h6 := List.getElem?_eq_getElem hlt
      have h3 := q.step.ns j _ h6
      rw [hs] at h3; rw [← h3] at h6
      obtain ⟨x, h4, h5⟩ := p.filled j ar ps n hj h6 qq hq
      exact ⟨x, h4.fwd E a, h5.mono a t1 q.step.cl (fun j nd hj _ => q.step.ns j nd hj) h4⟩
    · obtain ⟨x, h4, h5⟩ := q.filled j ar ps n hge hs qq hq
      exact ⟨x, h4, h5.weaken t2⟩

variable {eq : Nat → SV P → SV P → Bool}

/-- What a completed Clone guarantees: see `Acc` and `Img`. -/
def CPost (E : Env P) (it : List (HObj P) → XJ P → List Nat) (σ : Nat → SV P) (h : H P) (v : XJ P) (st : CS P) (res : Res P (CV P × CS P)) (T : List Nat) : Prop :=
  (Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ q h', res = .ok q h' → Acc E it σ h' T st q.2 ∧ Img E it h' T q.2.1 q.2.2 v q.1

/-- What the loops over the keys of an object guarantee; `Q` is about the keys. -/
def LPost (E : Env P) (it : List (HObj P) → XJ P → List Nat) (σ : Nat → SV P) (h : H P) (st : CS P) (Q : H P → List Nat → CS P → List (PKey × CV P) → Prop)
    (res : Res P (List (PKey × CV P) × CS P)) (T : List Nat) : Prop :=
  (Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ q h', res = .ok q h' → Acc E it σ h' T st q.2 ∧
    (∀ p ∈ q.1, ∃ x, Here E h' x ∧ Img E it h' T q.2.1 q.2.2 x p.2) ∧ Q h' T q.2 q.1

/-- One property: [[Get]], Clone of the value, then the loop `rest`. -/
theorem oneKey (hT : TLaws E.T) {os : List (HObj P)} (hF : GettersRead E os) {rc : XJ P → CS P → M P (CV P × CS P)}
    (hrc : ∀ (x : XJ P) (st : CS P) (h : H P), Ok E σ h → h.objs = os → Here E h x → Wp eq σ (rc x st) h (CPost E it σ h x st))
    (v : XJ P) (k : PKey) (rest : CS P → M P (List (PKey × CV P) × CS P)) {Q : H P → List Nat → CS P → List (PKey × CV P) → Prop}
    (hrest : ∀ (st : CS P) (h : H P), Ok E σ h → h.objs = os → Here E h v → Wp eq σ (rest st) h (LPost E it σ h st Q)) (st : CS P) {h : H P} (o : Ok E σ h) (hos : h.objs = os) (hv : Here E h v) :
    Wp eq σ (M.bind (vGet E v k) (fun x => M.bind (rc x st) (fun r => M.bind (rest r.2) (fun q => M.pure ((k, r.1) :: q.1, q.2))))) h
      (LPost E it σ h st (fun h' T st' ps => KDone E it σ h' T st'.1 st'.2 ps v k ∧
        ∃ T' ps' c, (∀ s ∈ T', s ∈ T) ∧ ps = (k, c) :: ps' ∧ Right E it σ h' T st'.1 st'.2 v (k, c) ∧ Q h' T' st' ps')) := by
  refine Wp.bind ((vGet_holds hT hF o hos v hv k).mono (fun r1 T1 ⟨⟨⟨o1, l1⟩, x1⟩, g1, g2⟩ => ?_))
  cases r1 with
  | err e h1 => exact ⟨⟨o1, l1⟩, fun _ _ he => by cases he⟩
  | ok x h1 =>
    simp only [Res.mem] at o1 l1 g1 g2
    have hx := x1 x h1 rfl
    refine Wp.bind ((hrc x st h1 o1 (l1.objs.trans hos) hx).mono (fun r2 T2 ⟨⟨o2, l2⟩, p2⟩ => ?_))
    have l12 := l1.trans E o1 l2
    cases r2 with
    | err e h2 => exact ⟨⟨o2, l12⟩, fun _ _ he => by cases he⟩
    | ok q2 h2 =>
      obtain ⟨a2, i2⟩ := p2 q2 h2 rfl
      simp only [Res.mem] at o2 l2 l12
      refine Wp.bind ((hrest q2.2 h2 o2 (l12.objs.trans hos) (hv.fwd E l12)).mono (fun r3 T3 ⟨⟨o3, l3⟩, p3⟩ => ?_))
      have l123 := l12.trans E o2 l3
      cases r3 with
      | err e h3 => exact ⟨⟨o3, l123⟩, fun _ _ he => by cases he⟩
      | ok q3 h3 =>
        obtain ⟨a3, f3, k3⟩ := p3 q3 h3 rfl
        simp only [Res.mem] at o3 l3 l123
        refine Wp.pure ⟨⟨o3, l123⟩, fun q h' he => ?_⟩
        cases he
        have hx3 := hx.fwd E (l2.trans E o2 l3)
        have i3 : Img E it h3 (T1 ++ (T2 ++ (T3 ++ []))) q3.2.1 q3.2.2 x q2.1 := i2.mono l3 (fun s hs => by simp [hs]) a3.step.cl (fun j nd hj _ => a3.step.ns j nd hj) (hx.fwd E l2)
        refine ⟨a2.trans hT o2 o3 l3 (fun s hs => by simp [hs]) (fun s hs => by simp [hs]) a3, fun p hp => ?_, ⟨?_, fun y hy => ?_⟩, T3, q3.1, q2.1, fun s hs => by simp [hs], rfl, ⟨?_, fun y hy => ?_⟩, k3⟩
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨x, hx3, i3⟩
          · obtain ⟨y, h4, h5⟩ := f3 p hp
            exact ⟨y, h4, h5.weaken (fun s hs => by simp [hs])⟩
        · exact g2.later o1 (l2.trans E o2 l3) (fun s hs => by simp [hs]) (hv.fwd E l1)
        · have := g1 y (hy.back o1 (l2.trans E o2 l3) (hv.fwd E l1) g2)
          cases this
          exact ⟨hx3, q2.1, List.mem_cons_self, i3⟩
        · exact g2.later o1 (l2.trans E o2 l3) (fun s hs => by simp [hs]) (hv.fwd E l1)
        · have := g1 y (hy.back o1 (l2.trans E o2 l3) (hv.fwd E l1) g2)
          cases this
          exact ⟨hx3, i3⟩

/-- Step 1.d.iii of Clone reads every index, present or not, and copies those that are present
  (sec-snapshot-clone). -/
theorem cloneIdx_reads (hT : TLaws E.T) {os : List (HObj P)} (hF : GettersRead E os) {rc : XJ P → CS P → M P (CV P × CS P)}
    (hrc : ∀ (x : XJ P) (st : CS P) (h : H P), Ok E σ h → h.objs = os → Here E h x → Wp eq σ (rc x st) h (CPost E it σ h x st)) (v : XJ P) :
    ∀ (ns : List Nat) (st : CS P) (h : H P), Ok E σ h → h.objs = os → Here E h v → Wp eq σ (cloneIdxC E rc v ns st) h
      (LPost E it σ h st (fun h' T st' ps => (∀ m ∈ ns, KAll E h' T v (.idx m) ∧ KDone E it σ h' T st'.1 st'.2 ps v (.idx m)) ∧
        ∀ q ∈ ps, (∃ m ∈ ns, q.1 = .idx m) ∧ Present E σ h' v q.1 ∧ Right E it σ h' T st'.1 st'.2 v q))
  | [], st, h, o, _, _ => Wp.pure ⟨⟨o, Later.refl E σ h⟩, fun q h' he => by
      cases he; exact ⟨Acc.refl st, by simp, by simp⟩⟩
  | n :: ns, st, h, o, hos, hv => by
    unfold cloneIdxC
    refine Wp.bind ((Wp.and (vHas_holds hT o v hv (.idx n)) (vHas_present hT o v hv (.idx n))).mono ?_)
    rintro _ T1 ⟨⟨b, h1, rfl, o1, l1, a1, b1⟩, c0⟩
    have c0 := c0 b h1 rfl
    have hos1 := l1.objs.trans hos
    have v1 := hv.fwd E l1
    have wk : ∀ {h' : H P} {T T' : List Nat} {st' : CS P} {ps ps' : List (PKey × CV P)}, Ok E σ h' → Here E h' v → (∀ s ∈ T, s ∈ T') → (∀ p ∈ ps, p ∈ ps') → ∀ m,
        (KAll E h' T v (.idx m) ∧ KDone E it σ h' T st'.1 st'.2 ps v (.idx m)) → KAll E h' T' v (.idx m) ∧ KDone E it σ h' T' st'.1 st'.2 ps' v (.idx m) :=
      fun {h' _ _ _ _ _} o' v' ht hp m ⟨x, y⟩ => ⟨x.later o' (Later.refl E σ h') ht v', y.mono o' (Later.refl E σ h') ht (fun _ _ h => h) (fun _ _ h _ => h) hp v'⟩
    cases b with
    | true =>
      refine (oneKey hT hF hrc v (.idx n) (cloneIdxC E rc v ns) (cloneIdx_reads hT hF hrc v ns) st o1 hos1 v1).mono (fun res T ⟨⟨o2, l2⟩, p2⟩ => ⟨⟨o2, l1.trans E o1 l2⟩, fun q h' he => ?_⟩)
      obtain ⟨c1, c2, c3, T', ps', c, c4, hps, c7, c6, c8⟩ := p2 q h' he
      have c5 : ∀ p ∈ ps', p ∈ q.1 := fun p hp => by rw [hps]; exact List.mem_cons_of_mem _ hp
      subst he
      simp only [Res.mem] at o2 l2
      have v2 := v1.fwd E l2
      refine ⟨Acc.trans hT o2 o2 (Later.refl E σ h') (fun s hs => List.mem_append_right _ hs) (T2 := []) (by simp) c1 (Acc.refl _), fun p hp => (by obtain ⟨x, h4, h5⟩ := c2 p hp; exact ⟨x, h4, h5.weaken (fun s hs => List.mem_append_right _ hs)⟩), fun m hm => ?_, fun p hp => ?_⟩
      rotate_left
      · rw [hps] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨⟨n, List.mem_cons_self, rfl⟩, (c0 rfl).fwd o1 l2, c7.mono o2 (Later.refl E σ h') (fun s hs => List.mem_append_right _ hs) (fun _ _ h => h) (fun _ _ h _ => h) v2⟩
        · obtain ⟨⟨m, d1, d2⟩, d3, d4⟩ := c8 p hp
          exact ⟨⟨m, List.mem_cons_of_mem _ d1, d2⟩, d3, d4.mono o2 (Later.refl E σ h') (fun s hs => List.mem_append_right _ (c4 s hs)) (fun _ _ h => h) (fun _ _ h _ => h) v2⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨a1.later o1 l2 (fun s hs => List.mem_append_left _ hs) v1, c3.mono o2 (Later.refl E σ h') (fun s hs => List.mem_append_right _ hs) (fun _ _ h => h) (fun _ _ h _ => h) (fun _ h => h) v2⟩
      · exact wk o2 v2 (fun s hs => List.mem_append_right _ (c4 s hs)) c5 m (c6 m hm)
    | false =>
      refine (cloneIdx_reads hT hF hrc v ns st h1 o1 hos1 v1).mono (fun res T ⟨⟨o2, l2⟩, p2⟩ => ⟨⟨o2, l1.trans E o1 l2⟩, fun q h' he => ?_⟩)
      obtain ⟨c1, c2, c3, c8⟩ := p2 q h' he
      subst he
      simp only [Res.mem] at o2 l2
      have v2 := v1.fwd E l2
      refine ⟨Acc.trans hT o2 o2 (Later.refl E σ h') (fun s hs => List.mem_append_right _ hs) (T2 := []) (by simp) c1 (Acc.refl _), fun p hp => (by obtain ⟨x, h4, h5⟩ := c2 p hp; exact ⟨x, h4, h5.weaken (fun s hs => List.mem_append_right _ hs)⟩), fun m hm => ?_, fun p hp => ?_⟩
      rotate_left
      · obtain ⟨⟨m, d1, d2⟩, d3, d4⟩ := c8 p hp
        exact ⟨⟨m, List.mem_cons_of_mem _ d1, d2⟩, d3, d4.mono o2 (Later.refl E σ h') (fun s hs => List.mem_append_right _ hs) (fun _ _ h => h) (fun _ _ h _ => h) v2⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · have ka := a1.later o1 l2 (T' := T1 ++ T) (fun s hs => List.mem_append_left _ hs) v1
        refine ⟨ka, ka.read, fun x hx => ?_⟩
        have := b1 x (hx.back o1 l2 v1 a1.read)
        cases this
      · exact wk o2 v2 (fun s hs => List.mem_append_right _ hs) (fun _ h => h) m (c3 m hm)

/-- Step 1.e.iii of Clone reads every key of the list (sec-snapshot-clone). -/
theorem cloneKeys_reads (hT : TLaws E.T) {os : List (HObj P)} (hF : GettersRead E os) {rc : XJ P → CS P → M P (CV P × CS P)}
    (hrc : ∀ (x : XJ P) (st : CS P) (h : H P), Ok E σ h → h.objs = os → Here E h x → Wp eq σ (rc x st) h (CPost E it σ h x st)) (v : XJ P) :
    ∀ (ks : List PKey) (st : CS P) (h : H P), Ok E σ h → h.objs = os → Here E h v → Wp eq σ (cloneKeysC E rc v ks st) h
      (LPost E it σ h st (fun h' T st' ps => (∀ k ∈ ks, KDone E it σ h' T st'.1 st'.2 ps v k) ∧ ∀ q ∈ ps, q.1 ∈ ks ∧ Right E it σ h' T st'.1 st'.2 v q))
  | [], st, h, o, _, _ => Wp.pure ⟨⟨o, Later.refl E σ h⟩, fun q h' he => by
      cases he; exact ⟨Acc.refl st, by simp, by simp⟩⟩
  | k :: ks, st, h, o, hos, hv => by
    unfold cloneKeysC
    refine (oneKey hT hF hrc v k (cloneKeysC E rc v ks) (cloneKeys_reads hT hF hrc v ks) st o hos hv).mono (fun res T ⟨⟨o2, l2⟩, p2⟩ => ⟨⟨o2, l2⟩, fun q h' he => ?_⟩)
    obtain ⟨c1, c2, c3, T', ps', c, c4, hps, c7, c6, c8⟩ := p2 q h' he
    have c5 : ∀ p ∈ ps', p ∈ q.1 := fun p hp => by rw [hps]; exact List.mem_cons_of_mem _ hp
    subst he
    simp only [Res.mem] at o2 l2
    refine ⟨c1, c2, fun m hm => ?_, fun p hp => ?_⟩
    rotate_left
    · rw [hps] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨List.mem_cons_self, c7⟩
      · exact ⟨List.mem_cons_of_mem _ (c8 p hp).1, (c8 p hp).2.mono o2 (Later.refl E σ h') c4 (fun _ _ h => h) (fun _ _ h _ => h) (hv.fwd E l2)⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact c3
    · exact (c6 m hm).mono o2 (Later.refl E σ h') c4 (fun _ _ h => h) (fun _ _ h _ => h) c5 (hv.fwd E l2)

/-- Closes an entry: the copy number `st.2.length` gets its properties. -/
theorem close (hT : TLaws E.T) {h : H P} (o : Ok E σ h) {T T1 : List Nat} (t1 : ∀ s ∈ T1, s ∈ T) {v : XJ P} (hv : Here E h v) {st st1 : CS P} (hs : seen st.1 v = none)
    {arr : Bool} {n0 n : Nat} {ps : List (PKey × CV P)}
    (a : Acc E it σ h T1 ((v, .node st.2.length) :: st.1, st.2 ++ [.ord arr [] n0]) st1)
    (hp : ∀ p ∈ ps, ∃ x, Here E h x ∧ Img E it h T1 st1.1 st1.2 x p.2) (f : Full E it σ h T st1.1 st1.2 v arr ps n) :
    Acc E it σ h T st (st1.1, lset st1.2 st.2.length (.ord arr ps n)) ∧ Img E it h T st1.1 (lset st1.2 st.2.length (.ord arr ps n)) v (.node st.2.length) := by
  have hlen : st.2.length < st1.2.length := by have := a.step.len; simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
  have h0 : st1.2[st.2.length]? = some (.ord arr [] n0) := a.step.ns _ _ (by simp)
  have hget := fun j => lset_get st1.2 st.2.length j (.ord arr ps n) hlen
  have hns : ∀ (j : Nat) nd, st1.2[j]? = some nd → (nd.isOrd = true → st.2.length + 1 ≤ j) → (lset st1.2 st.2.length (.ord arr ps n))[j]? = some nd := by
    intro j nd hj hn
    have : j ≠ st.2.length := by
      rintro rfl
      rw [h0] at hj; cases hj
      have := hn rfl; omega
    rw [hget, ite_eq_right this]; exact hj
  have hns' : ∀ (j : Nat) nd, st1.2[j]? = some nd → nd.isOrd = false → (lset st1.2 st.2.length (.ord arr ps n))[j]? = some nd :=
    fun j nd hj hn => hns j nd hj (fun h => by rw [hn] at h; cases h)
  have hself : seen st1.1 v = some (.node st.2.length) := a.step.cl v _ (by simp [seen])
  have r := Later.refl E σ h
  refine ⟨⟨⟨fun x c hx => a.step.cl x c ?_, fun j nd hj => ?_⟩, fun x c hx => ?_, fun j ar ps' n' hj hs' p hp' => ?_⟩, .shared v _ hself⟩
  · simp only [seen]
    split
    · rename_i he; subst he; rw [hs] at hx; cases hx
    · exact hx
  · have hlt := lt_of_some hj
    rw [hget, ite_eq_right (Nat.ne_of_lt hlt)]
    exact a.step.ns j nd (by dsimp only; rw [List.getElem?_append_left hlt]; exact hj)
  · rcases a.ents x c hx with h1 | h1
    · simp only [seen] at h1
      split at h1
      · rename_i he; subst he; cases h1
        exact Or.inr ⟨hv, st.2.length, arr, ps, n, rfl, Nat.le_refl _, by rw [hget, ite_eq_left rfl], f.mono hT o r (fun _ h => h) (fun _ _ h => h) hns' hv⟩
      · exact Or.inl h1
    · refine Or.inr (h1.mono hT o r t1 ?_ (fun _ _ h => h) ?_)
      · simp
      · simp only [List.length_append, List.length_cons, List.length_nil]; exact hns
  · have up : ∀ q : PKey × CV P, (∃ x, Here E h x ∧ Img E it h T1 st1.1 st1.2 x q.2) → ∃ x, Here E h x ∧ Img E it h T st1.1 (lset st1.2 st.2.length (.ord arr ps n)) x q.2 :=
      fun q ⟨x, h1, h2⟩ => ⟨x, h1, h2.mono r t1 (fun _ _ h => h) hns' h1⟩
    rw [hget] at hs'
    split at hs'
    · cases hs'; exact up p (hp p hp')
    · rename_i hne
      exact up p (a.filled j ar ps' n' (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) hs' p hp')

theorem cls_undef (h : H P) : cls E h .undef = .keep := rfl
theorem cls_prim (h : H P) (p : P) : cls E h (.prim p) = .keep := rfl

/-- Reading a list of signals only reads them. -/
theorem readAll_reads {h : H P} (o : Ok E σ h) : ∀ l : List Nat, Wp eq σ (readAll l) h (fun res T => res = .ok () h ∧ ∀ s ∈ l, s ∈ T)
  | [] => Wp.pure ⟨rfl, by simp⟩
  | s :: l => by
    unfold readAll
    refine Wp.bind (Wp.getS o.untrack o.owned ((readAll_reads o l).mono (fun r T ⟨h1, h2⟩ => ⟨h1, fun x hx => ?_⟩)))
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · exact List.mem_append_right _ (h2 x hx)

/-- **InspectSnapshot reads completely every array and plain object that it copies, and copies them**
  (Clone, sec-snapshot-clone, sec-evaluateinspect). -/
theorem cloneC_reads (hT : TLaws E.T) {os : List (HObj P)} (hF : GettersRead E os) : ∀ (n : Nat) (v : XJ P) (st : CS P) (h : H P), Ok E σ h → h.objs = os → Here E h v →
    Wp eq σ (cloneC E it n v st) h (CPost E it σ h v st) := by
  intro n
  induction n with
  | zero => exact fun v st h o _ hv => Wp.throw ⟨⟨o, Later.refl E σ h⟩, fun _ _ he => by cases he⟩
  | succ n ih =>
    intro v st h o hos hv
    have r := Later.refl E σ h
    have ret : ∀ c, Img E it h [] st.1 st.2 v c → Wp eq σ (M.pure (c, st)) h (CPost E it σ h v st) := fun c hc =>
      Wp.pure ⟨⟨o, r⟩, fun q h' he => by cases he; exact ⟨Acc.refl st, hc⟩⟩
    have new : ∀ (T : List Nat) (nd : Node P), nd.isOrd = false → Img E it h T st.1 (st.2 ++ [nd]) v (.node st.2.length) →
        Wp eq σ (M.pure (.node st.2.length, (st.1, st.2 ++ [nd]))) h (fun r' T' => CPost E it σ h v st r' (T ++ T')) := fun T nd hn hc =>
      Wp.pure ⟨⟨o, r⟩, fun q h' he => by
        cases he
        refine ⟨⟨⟨fun _ _ h => h, fun j nd' hj => ?_⟩, fun _ _ h => Or.inl h, fun j a ps m hj hs => ?_⟩, hc.weaken (fun s hs => List.mem_append_left _ hs)⟩
        · dsimp only; rw [List.getElem?_append_left (lt_of_some hj)]; exact hj
        · dsimp only at hs
          rw [List.getElem?_append_right hj] at hs
          have : j - st.2.length = 0 := by have := lt_of_some hs; simp at this; omega
          rw [this] at hs; cases hs; cases hn⟩
    have iter : ∀ nd : Node P, nd.isOrd = false → (∀ T, (∀ s ∈ it h.objs v, s ∈ T) → Img E it h T st.1 (st.2 ++ [nd]) v (.node st.2.length)) →
        Wp eq σ (M.bind (readAll (it h.objs v)) (fun _ => M.pure (.node st.2.length, (st.1, st.2 ++ [nd])))) h (CPost E it σ h v st) := fun nd hn hc => by
      refine Wp.bind ((readAll_reads o _).mono ?_)
      rintro _ T ⟨rfl, hT'⟩
      exact new T nd hn (hc T hT')
    have obj : (∀ st', cloneC E it (n + 1) v st' h = (match seen st'.1 v with
        | some c => M.pure (c, st') h
        | none => match cls E h v with
          | .map => M.bind (readAll (it h.objs v)) (fun _ => M.pure (.node st'.2.length, (st'.1, st'.2 ++ [.mapOf v]))) h
          | .set => M.bind (readAll (it h.objs v)) (fun _ => M.pure (.node st'.2.length, (st'.1, st'.2 ++ [.setOf v]))) h
          | .array => M.bind (vGet E v PKey.length) (fun l =>
              M.bind (cloneIdxC E (cloneC E it n) v (List.range (lenJ E l))
                  ((v, .node st'.2.length) :: st'.1, st'.2 ++ [.ord true [] (lenJ E l)]))
                (fun q => M.pure (.node st'.2.length, (q.2.1, lset q.2.2 st'.2.length (.ord true q.1 (lenJ E l)))))) h
          | .plain => M.bind (vKeys E v) (fun ks =>
              M.bind (cloneKeysC E (cloneC E it n) v ks
                  ((v, .node st'.2.length) :: st'.1, st'.2 ++ [.ord false [] 0]))
                (fun q => M.pure (.node st'.2.length, (q.2.1, lset q.2.2 st'.2.length (.ord false q.1 0))))) h
          | .date => M.bind (readAll (it h.objs v)) (fun _ => M.pure (.node st'.2.length, (st'.1, st'.2 ++ [.dateOf (dateAddr h v)]))) h
          | .inst a => M.pure (.node st'.2.length, (st'.1, st'.2 ++ [.inst a])) h
          | .keep => M.pure (.val v, st') h)) →
        Wp eq σ (cloneC E it (n + 1) v st) h (CPost E it σ h v st) := by
      intro he
      cases hs : seen st.1 v with
      | some c =>
        refine Wp.congr (m' := M.pure (c, st)) (by rw [he, hs]) (ret c (.shared v c hs))
      | none =>
        cases hc : cls E h v with
        | map => exact Wp.congr (by rw [he, hs, hc]) (iter _ rfl (fun T hT' => .map v _ hc hT' (by simp)))
        | set => exact Wp.congr (by rw [he, hs, hc]) (iter _ rfl (fun T hT' => .set v _ hc hT' (by simp)))
        | date => exact Wp.congr (by rw [he, hs, hc]) (iter _ rfl (fun T hT' => .date v _ hc hT' (by simp)))
        | inst a => exact Wp.congr (m' := M.pure (.node st.2.length, (st.1, st.2 ++ [.inst a]))) (by rw [he, hs, hc]) (new [] _ rfl (.inst v a _ hc (by simp)))
        | keep => exact Wp.congr (m' := M.pure (.val v, st)) (by rw [he, hs, hc]) (ret _ (.keep v hc))
        | array =>
          refine Wp.congr (by rw [he, hs, hc]) (Wp.bind ((vGet_holds hT hF o hos v hv PKey.length).mono (fun r1 T1 ⟨⟨⟨o1, l1⟩, x1⟩, g1, g2⟩ => ?_)))
          cases r1 with
          | err e h1 => exact ⟨⟨o1, l1⟩, fun _ _ he => by cases he⟩
          | ok l h1 =>
            simp only [Res.mem] at o1 l1 g1 g2
            have v1 := hv.fwd E l1
            refine Wp.bind ((cloneIdx_reads hT hF ih v _ _ h1 o1 (l1.objs.trans hos) v1).mono (fun r2 T2 ⟨⟨o2, l2⟩, p2⟩ => ?_))
            have l12 := l1.trans E o1 l2
            cases r2 with
            | err e h2 => exact ⟨⟨o2, l12⟩, fun _ _ he => by cases he⟩
            | ok q2 h2 =>
              obtain ⟨a2, f2, k2, k3⟩ := p2 q2 h2 rfl
              simp only [Res.mem] at o2 l2 l12
              have v2 := hv.fwd E l12
              refine Wp.pure ⟨⟨o2, l12⟩, fun q h' he => ?_⟩
              cases he
              have hc2 : cls E h2 v = .array := (cls_later l12 hv).1.trans hc
              refine close hT o2 (fun s hs => by simp [hs]) v2 hs a2 f2 (Or.inl ⟨hc2, rfl, g2.later o1 l2 (fun s hs => by simp [hs]) v1, fun x hx => ?_, fun m hm => ?_, fun q hq => ?_⟩)
              · have := g1 x (hx.back o1 l2 v1 g2); cases this; rfl
              · obtain ⟨b1, b2⟩ := k2 m (List.mem_range.mpr hm)
                exact ⟨b1.later o2 (Later.refl E σ h2) (fun s hs => by simp [hs]) v2, b2.mono o2 (Later.refl E σ h2) (fun s hs => by simp [hs]) (fun _ _ h => h) (fun _ _ h _ => h) (fun _ h => h) v2⟩
              · obtain ⟨⟨m, d1, d2⟩, d3, d4⟩ := k3 q hq
                exact ⟨⟨m, List.mem_range.mp d1, d2⟩, d3, d4.mono o2 (Later.refl E σ h2) (fun s hs => by simp [hs]) (fun _ _ h => h) (fun _ _ h _ => h) v2⟩
        | plain =>
          refine Wp.congr (by rw [he, hs, hc]) (Wp.bind ((Wp.and (vKeys_reads hT o v hv) (vKeys_sound hT o v hv)).mono (fun r1 T1 ⟨⟨⟨o1, l1⟩, g1⟩, g4⟩ => ?_)))
          cases r1 with
          | err e h1 => exact ⟨⟨o1, l1⟩, fun _ _ he => by cases he⟩
          | ok ks h1 =>
            simp only [Res.mem] at o1 l1
            obtain ⟨g2, g3⟩ := g1 ks h1 rfl
            have g4 := g4 ks h1 rfl
            have v1 := hv.fwd E l1
            refine Wp.bind ((cloneKeys_reads hT hF ih v _ _ h1 o1 (l1.objs.trans hos) v1).mono (fun r2 T2 ⟨⟨o2, l2⟩, p2⟩ => ?_))
            have l12 := l1.trans E o1 l2
            cases r2 with
            | err e h2 => exact ⟨⟨o2, l12⟩, fun _ _ he => by cases he⟩
            | ok q2 h2 =>
              obtain ⟨a2, f2, k2, k3⟩ := p2 q2 h2 rfl
              simp only [Res.mem] at o2 l2 l12
              have v2 := hv.fwd E l12
              refine Wp.pure ⟨⟨o2, l12⟩, fun q h' he => ?_⟩
              cases he
              have hc2 : cls E h2 v = .plain := (cls_later l12 hv).1.trans hc
              refine close hT o2 (fun s hs => by simp [hs]) v2 hs a2 f2 (Or.inr ⟨hc2, rfl, fun i r2 hi hr2 => ?_, fun k hk => ?_, fun q hq => ?_⟩)
              · obtain ⟨r1, hr1⟩ := v1 i hi
                obtain ⟨b1, b2⟩ := g2 i r1 hi hr1
                exact ⟨by rw [(l2.same hr1 hr2).2]; exact List.mem_append_left _ b1, fun k => (b2 k).later hT o1 l2 hr1 hr2 (fun s hs => List.mem_append_left _ hs)⟩
              · exact (k2 k (g3 k (hk.back hT o l12 hv))).mono o2 (Later.refl E σ h2) (fun s hs => by simp [hs]) (fun _ _ h => h) (fun _ _ h _ => h) (fun _ h => h) v2
              · exact ⟨(g4 _ (k3 q hq).1).fwd hT o l12, (k3 q hq).2.mono o2 (Later.refl E σ h2) (fun s hs => by simp [hs]) (fun _ _ h => h) (fun _ _ h _ => h) v2⟩
    cases v with
    | undef => exact Wp.congr (m' := M.pure (.val .undef, st)) rfl (ret _ (.keep _ rfl))
    | prim p => exact Wp.congr (m' := M.pure (.val (.prim p), st)) rfl (ret _ (.keep _ rfl))
    | ext a => exact obj (fun _ => rfl)
    | prx i => exact obj (fun _ => rfl)
    | ho i => exact obj (fun _ => rfl)

end SvelteReactivity.Pkg06Props08
