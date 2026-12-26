/-
  Annex D.1, package 06-props-08: InspectSnapshot (sec-evaluateinspect) as a whole.

  * `snap_reads`: what a completed InspectSnapshot has read and returns.
  * `inspect_deep`, `deep_update` (inspect.deep): the run depends on the signals of every state proxy that
    an inspected value reaches (`Reach`), so an operation that changes one of them runs the `$inspect`.
  * The results on the copies are in `Pkg06Props08Iso.lean`.

  Clause references: sec-evaluateinspect, sec-snapshot-clone, sec-state-snapshot,
  sec-inspect-rune-client, sec-stateproxyset, sec-stateproxydelete.
-/
import SvelteReactivity.Pkg06Props08Clone

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg06Props08

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg14ElementDirectives06

variable {P : Type} [DecidableEq P] {E : Env P} {it : List (HObj P) → XJ P → List Nat} {σ : Nat → SV P} {eq : Nat → SV P → SV P → Bool}

/-! ### The list of the inspected values -/

/-- Clone copies the object `v` anew each time that it meets it (steps 1.b, 1.c, 1.f and 3 of
  sec-snapshot-clone). -/
def Anew (E : Env P) (h : H P) (v : XJ P) : Prop := cls E h v ≠ .array ∧ cls E h v ≠ .plain ∧ cls E h v ≠ .keep

/-- The entries of `cloned` are arrays and plain objects, with copies that exist. -/
theorem Acc.range {h : H P} {T : List Nat} {st : CS P} (a : Acc E it σ h T ([], []) st) {x : XJ P} {c : CV P} (hx : seen st.1 x = some c) :
    (cls E h x = .array ∨ cls E h x = .plain) ∧ ∃ j, c = .node j ∧ j < st.2.length := by
  rcases a.ents x c hx with h1 | ⟨_, j, arr, ps, n, h2, _, h4, h5⟩
  · cases h1
  · refine ⟨?_, j, h2, lt_of_some h4⟩
    rcases h5 with h5 | h5
    · exact Or.inl h5.1
    · exact Or.inr h5.1

theorem Img.range {h : H P} {T : List Nat} {st : CS P} (a : Acc E it σ h T ([], []) st) {v : XJ P} {j : Nat} (i : Img E it h T st.1 st.2 v (.node j)) : j < st.2.length := by
  cases i with
  | map _ _ _ hj => exact lt_of_some hj
  | set _ _ _ hj => exact lt_of_some hj
  | date _ _ _ hj => exact lt_of_some hj
  | inst _ _ _ hj => exact lt_of_some hj
  | shared _ hs => obtain ⟨_, j', h1, h2⟩ := a.range hs; cases h1; exact h2

theorem cloneC_new (n : Nat) (v : XJ P) (st : CS P) (h : H P) (hv : Anew E h v) (hs : seen st.1 v = none) :
    cloneC E it n v st h = .ret (.err .rangeError h) ∨
      ∃ nd l, cloneC E it n v st h = M.bind (readAll l) (fun _ => M.pure (.node st.2.length, (st.1, st.2 ++ [nd]))) h := by
  obtain ⟨h1, h2, h3⟩ := hv
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    refine Or.inr ?_
    have go : ∀ v : XJ P, seen st.1 v = none → cls E h v ≠ .array → cls E h v ≠ .plain → cls E h v ≠ .keep → (∀ p, v ≠ .prim p) → v ≠ .undef →
        ∃ nd l, cloneC E it (n + 1) v st h = M.bind (readAll l) (fun _ => M.pure (.node st.2.length, (st.1, st.2 ++ [nd]))) h := by
      intro v hs h1 h2 h3 h4 h5
      cases hc : cls E h v with
      | array => exact absurd hc h1
      | plain => exact absurd hc h2
      | keep => exact absurd hc h3
      | map => cases v <;> first | exact absurd rfl h5 | exact absurd rfl (h4 _) | exact ⟨_, _, by simp only [cloneC, hs, hc]; rfl⟩
      | set => cases v <;> first | exact absurd rfl h5 | exact absurd rfl (h4 _) | exact ⟨_, _, by simp only [cloneC, hs, hc]; rfl⟩
      | date => cases v <;> first | exact absurd rfl h5 | exact absurd rfl (h4 _) | exact ⟨_, _, by simp only [cloneC, hs, hc]; rfl⟩
      | inst a => cases v <;> first | exact absurd rfl h5 | exact absurd rfl (h4 _) | exact ⟨_, [], by simp only [cloneC, hs, hc]; rfl⟩
    exact go v hs h1 h2 h3 (fun p hp => by subst hp; exact h3 rfl) (fun hp => by subst hp; exact h3 rfl)

/-- The copies of a list of values: each is the image of its value; an object that Clone copies anew has a
  copy with a number higher than that of every copy before it. -/
def LList (E : Env P) (it : List (HObj P) → XJ P → List Nat) (σ : Nat → SV P) (h : H P) (vs : List (XJ P)) (st : CS P) (res : Res P (List (CV P) × CS P)) (T0 T : List Nat) : Prop :=
  (Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ q h', res = .ok q h' → Acc E it σ h' (T0 ++ T) ([], []) q.2 ∧ Step st q.2 ∧
    q.1.length = vs.length ∧ ∀ (p : Nat) v, vs[p]? = some v → ∃ c, q.1[p]? = some c ∧ Here E h' v ∧ Img E it h' (T0 ++ T) q.2.1 q.2.2 v c ∧
      (Anew E h v → ∃ j, c = .node j ∧ st.2.length ≤ j ∧ ∀ (p' j' : Nat), p' < p → q.1[p']? = some (.node j') → j' < j)

theorem cloneL_reads (hT : TLaws E.T) {os : List (HObj P)} (hF : GettersRead E os) (n : Nat) : ∀ (vs : List (XJ P)) (st : CS P) (h : H P) (T0 : List Nat), Ok E σ h → h.objs = os →
    Acc E it σ h T0 ([], []) st → (∀ v ∈ vs, Here E h v) → Wp eq σ (cloneL E it n vs st) h (fun res T => LList E it σ h vs st res T0 T)
  | [], st, h, T0, o, _, a, _ => Wp.pure ⟨⟨o, Later.refl E σ h⟩, fun q h' he => by
      cases he; exact ⟨by rw [List.append_nil]; exact a, Step.refl _, rfl, fun p v hp => by simp at hp⟩⟩
  | v :: vs, st, h, T0, o, hos, a, hv => by
    unfold cloneL
    have hv0 := hv v List.mem_cons_self
    have hn : Wp eq σ (cloneC E it n v st) h (fun res _ => ∀ q h', res = .ok q h' → Anew E h v → q.1 = .node st.2.length) := by
      by_cases hA : Anew E h v
      · have hs : seen st.1 v = none := by
          cases hs : seen st.1 v with
          | none => rfl
          | some c => obtain ⟨hc, _⟩ := a.range hs; rcases hc with hc | hc
                      · exact absurd hc hA.1
                      · exact absurd hc hA.2.1
        rcases cloneC_new n v st h hA hs with h1 | ⟨nd, l, h1⟩
        · exact Wp.run h1 (fun _ _ he => by cases he)
        · refine Wp.congr h1 (Wp.bind ((readAll_reads o l).mono ?_))
          rintro _ T' ⟨rfl, _⟩
          exact Wp.pure (fun _ _ he _ => by cases he; rfl)
      · exact ⟨(cloneC_reads hT hF n v st h o hos hv0).1, fun _ _ _ hA' => absurd hA' hA⟩
    refine Wp.bind ((Wp.and (cloneC_reads hT hF n v st h o hos hv0) hn).mono (fun r1 T1 ⟨⟨⟨o1, l1⟩, p1⟩, n1⟩ => ?_))
    cases r1 with
    | err e h1 => exact ⟨⟨o1, l1⟩, fun _ _ he => by cases he⟩
    | ok q1 h1 =>
      obtain ⟨a1, i1⟩ := p1 q1 h1 rfl
      have n1 := n1 q1 h1 rfl
      simp only [Res.mem] at o1 l1
      have a1' : Acc E it σ h1 (T0 ++ T1) ([], []) q1.2 := a.trans hT o o1 l1 (fun s hs => List.mem_append_left _ hs) (fun s hs => List.mem_append_right _ hs) a1
      refine Wp.bind ((cloneL_reads hT hF n vs q1.2 h1 (T0 ++ T1) o1 (l1.objs.trans hos) a1' (fun x hx => (hv x (List.mem_cons_of_mem _ hx)).fwd E l1)).mono (fun r2 T2 ⟨⟨o2, l2⟩, p2⟩ => ?_))
      have l12 := l1.trans E o1 l2
      cases r2 with
      | err e h2 => exact ⟨⟨o2, l12⟩, fun _ _ he => by cases he⟩
      | ok q2 h2 =>
        obtain ⟨b1, b2, b3, b4⟩ := p2 q2 h2 rfl
        simp only [Res.mem] at o2 l2 l12
        refine Wp.pure ⟨⟨o2, l12⟩, fun q h' he => ?_⟩
        cases he
        refine ⟨by simpa [List.append_assoc] using b1, a1.step.trans b2, by simp [b3], fun p x hp => ?_⟩
        cases p with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp
          exact ⟨q1.1, rfl, hv0.fwd E l12, i1.mono l2 (fun s hs => by simp [hs]) b2.cl (fun j nd hj _ => b2.ns j nd hj) (hv0.fwd E l1),
            fun hA => ⟨_, n1 hA, Nat.le_refl _, fun p' _ hp' => absurd hp' (Nat.not_lt_zero p')⟩⟩
        | succ p =>
          simp only [List.getElem?_cons_succ] at hp
          obtain ⟨c, c1, c2, c3, c4⟩ := b4 p x hp
          refine ⟨c, by simpa using c1, c2, c3.weaken (fun s hs => by simpa [List.append_assoc] using hs), fun hA => ?_⟩
          have hA1 : Anew E h1 x := by
            unfold Anew; rw [(cls_later l1 (hv x (List.mem_cons_of_mem _ (List.mem_of_getElem? hp)))).1]; exact hA
          obtain ⟨j, d1, d2, d3⟩ := c4 hA1
          refine ⟨j, d1, Nat.le_trans a1.step.len d2, fun p' j' hp' hq' => ?_⟩
          cases p' with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hq'
            rw [hq'] at i1
            exact Nat.lt_of_lt_of_le ((i1.weaken (fun s hs => List.mem_append_right _ hs)).range a1') d2
          | succ p' => exact d3 p' j' (Nat.lt_of_succ_lt_succ hp') (by simpa using hq')

/-- What a completed InspectSnapshot of `vals` from the memory `h1` has done: `h'` is the memory after its
  reads of the sources `T`, `q` the values and the copies. -/
structure Snapped (E : Env P) (it : List (HObj P) → XJ P → List Nat) (fuel : Nat) (σ : Nat → SV P) (h1 : H P) (vals : List (XJ P)) (T : List Nat) (q : List (CV P) × CS P) (h' : H P) : Prop where
  run : ((cloneL E it fuel vals ([], []) h1).exec (eqs E) σ).1 = .ok q h'
  ok : Ok E σ h'
  later : Later E σ h1 h'
  acc : Acc E it σ h' T ([], []) q.2
  len : q.1.length = vals.length
  at_ : ∀ (p : Nat) v, vals[p]? = some v → ∃ c, q.1[p]? = some c ∧ Here E h' v ∧ Img E it h' T q.2.1 q.2.2 v c ∧
    (Anew E h1 v → ∃ j, c = .node j ∧ ∀ (p' j' : Nat), p' < p → q.1[p']? = some (.node j') → j' < j)

/-- **What InspectSnapshot reads and returns (sec-evaluateinspect).** It changes no source; when it
  completes, its values are the copies `q`, which are new objects of the memory. -/
theorem snap_reads (C : Ctx P) (hT : TLaws C.E.T) {vals : List (XJ P)} {h1 : H P} {σ : Nat → SV P} (hF : GettersRead C.E h1.objs) (o : Ok C.E σ h1) (hv : ∀ v ∈ vals, Here C.E h1 v) :
    Wp (eqs C.E) σ (snapC C vals) h1 (fun res T => ∀ cs h2, res = .ok cs h2 → ∃ q h', Snapped C.E C.iter C.fuel σ h1 vals T q h' ∧
      cs = q.1.map (CV.out C.at_ h'.objs.length q.2.2) ∧ h2 = commit C.at_ q.2.2 h') := by
  unfold snapC
  have w := cloneL_reads (eq := eqs C.E) (it := C.iter) hT hF C.fuel vals ([], []) h1 [] o rfl (Acc.refl _) hv
  refine Wp.bind ((Wp.and w (R := fun r _ => ((cloneL C.E C.iter C.fuel vals ([], []) h1).exec (eqs C.E) σ).1 = r) ⟨w.1, rfl⟩).mono (fun r T ⟨⟨⟨o1, l1⟩, p1⟩, e1⟩ => ?_))
  cases r with
  | err e h' => exact fun _ _ he => by cases he
  | ok q h' =>
    obtain ⟨a1, _, a3, a4⟩ := p1 q h' rfl
    refine Wp.run rfl (fun cs h2 he => ?_)
    cases he
    refine ⟨q, h', ⟨e1, o1, l1, by simpa using a1, a3, fun p v hp => ?_⟩, rfl, rfl⟩
    obtain ⟨c, c1, c2, c3, c4⟩ := a4 p v hp
    exact ⟨c, c1, c2, by simpa using c3, fun hA => by obtain ⟨j, d1, _, d3⟩ := c4 hA; exact ⟨j, d1, d3⟩⟩

/-! ### Changes at any depth (inspect.deep) -/

/-- `w` is `v` or a value nested in it at any depth (inspect.deep), in the memory `h`: an element of an
  array below its length, or the value of an enumerable String property of a plain object. The
  objects on the way may be state proxies or not. -/
inductive Reach (E : Env P) (σ : Nat → SV P) (h : H P) (v : XJ P) : XJ P → Prop
  | self : Reach E σ h v v
  | elem {w l x : XJ P} {m : Nat} : Reach E σ h v w → cls E h w = .array → Holds E σ h w PKey.length l → m < lenJ E l →
      Holds E σ h w (.idx m) x → Reach E σ h v x
  | prop {w x : XJ P} {k : PKey} : Reach E σ h v w → cls E h w = .plain → EnumProp E σ h w k → Holds E σ h w k x → Reach E σ h v x

/-- `s` is a signal of `w`: if `w` is a Map or Set, one that iterating over it reads (a `SvelteMap`, for
  example); if it is a Date, one that its time value reads (a `SvelteDate`); if it is a state proxy (sec-state-proxy-records), of an object, its [[Version]], which
  an addition or a removal of a property changes, or the source of an own String property; of an
  array, the source of its `length` or of an index below it. -/
def Sig (E : Env P) (it : List (HObj P) → XJ P → List Nat) (σ : Nat → SV P) (h : H P) (w : XJ P) (s : Nat) : Prop :=
  ((cls E h w = .map ∨ cls E h w = .set ∨ cls E h w = .date) ∧ s ∈ it h.objs w) ∨ ∃ i r, proxyOf E w = some i ∧ prxAt h i = some r ∧
    ((cls E h w = .plain ∧ (s = r.version ∨ ∃ k, OwnKey E σ h r k ∧ srcOf r.sources k = some s)) ∨
     (cls E h w = .array ∧ ∃ l, Holds E σ h w PKey.length l ∧ (srcOf r.sources PKey.length = some s ∨ ∃ m, m < lenJ E l ∧ srcOf r.sources (.idx m) = some s)))

theorem Img.ent {h : H P} {T : List Nat} {st : CS P} (a : Acc E it σ h T ([], []) st) {v : XJ P} {c : CV P} (i : Img E it h T st.1 st.2 v c)
    (hc : cls E h v = .array ∨ cls E h v = .plain) : seen st.1 v = some c ∧ ∃ j arr ps n, c = .node j ∧ st.2[j]? = some (.ord arr ps n) ∧ Full E it σ h T st.1 st.2 v arr ps n := by
  have no : ∀ k, cls E h v = k → k ≠ .array → k ≠ .plain → False := fun k h1 h2 h3 => by
    rcases hc with hc | hc
    · exact h2 (h1.symm.trans hc)
    · exact h3 (h1.symm.trans hc)
  cases i with
  | keep hk => exact (no _ hk (by simp) (by simp)).elim
  | map _ hk _ _ => exact (no _ hk (by simp) (by simp)).elim
  | set _ hk _ _ => exact (no _ hk (by simp) (by simp)).elim
  | date _ hk _ _ => exact (no _ hk (by simp) (by simp)).elim
  | inst _ _ hk => exact (no _ hk (by simp) (by simp)).elim
  | shared _ hs =>
    rcases a.ents v c hs with h1 | ⟨_, j, arr, ps, n, h2, _, h4, h5⟩
    · cases h1
    · exact ⟨hs, j, arr, ps, n, h2, h4, h5⟩

/-- Everything that is reached has an image among the copies. -/
theorem Reach.img {h : H P} {T : List Nat} {st : CS P} (a : Acc E it σ h T ([], []) st) {v w : XJ P} {c : CV P} (hv : Here E h v) (i : Img E it h T st.1 st.2 v c)
    (r : Reach E σ h v w) : Here E h w ∧ ∃ c', Img E it h T st.1 st.2 w c' := by
  induction r with
  | self => exact ⟨hv, c, i⟩
  | elem _ hc hl hm hx ih =>
    obtain ⟨_, c', i'⟩ := ih
    obtain ⟨_, j, arr, ps, n, _, _, f⟩ := i'.ent a (Or.inl hc)
    rcases f with ⟨_, _, _, h4, h5, _⟩ | ⟨h1, _⟩
    · obtain ⟨h6, c2, _, h7⟩ := (h5 _ (by rw [h4 _ hl]; exact hm)).2.val _ hx
      exact ⟨h6, c2, h7⟩
    · rw [hc] at h1; cases h1
  | prop _ hc hk hx ih =>
    obtain ⟨_, c', i'⟩ := ih
    obtain ⟨_, j, arr, ps, n, _, _, f⟩ := i'.ent a (Or.inr hc)
    rcases f with ⟨h1, _⟩ | ⟨_, _, _, h4, _⟩
    · rw [hc] at h1; cases h1
    · obtain ⟨h6, c2, _, h7⟩ := (h4 _ hk).val _ hx
      exact ⟨h6, c2, h7⟩

/-- Every signal of a state proxy that is reached has been read. -/
theorem Reach.sig {h : H P} {T : List Nat} {st : CS P} (a : Acc E it σ h T ([], []) st) {v w : XJ P} {c : CV P} (hv : Here E h v) (i : Img E it h T st.1 st.2 v c)
    (r : Reach E σ h v w) {s : Nat} (hs : Sig E it σ h w s) : s ∈ T := by
  obtain ⟨_, c', i'⟩ := r.img a hv i
  rcases hs with ⟨hc, hs⟩ | hs
  · cases i' with
    | map _ _ hr _ => exact hr s hs
    | set _ _ hr _ => exact hr s hs
    | keep hk => rw [hk] at hc; rcases hc with hc | hc | hc <;> cases hc
    | date _ _ hr _ => exact hr s hs
    | inst _ _ hk _ => rw [hk] at hc; rcases hc with hc | hc | hc <;> cases hc
    | shared _ hs => obtain ⟨hk, _⟩ := a.range hs; rcases hk with hk | hk <;> rw [hk] at hc <;> rcases hc with hc | hc | hc <;> cases hc
  obtain ⟨k, rr, h1, h2, hs⟩ := hs
  rcases hs with ⟨hc, hs⟩ | ⟨hc, l, hl, hs⟩
  · obtain ⟨_, j, arr, ps, n, _, _, f⟩ := i'.ent a (Or.inr hc)
    rcases f with ⟨h3, _⟩ | ⟨_, _, h3, _⟩
    · rw [hc] at h3; cases h3
    · obtain ⟨h4, h5⟩ := h3 k rr h1 h2
      rcases hs with rfl | ⟨key, h6, h7⟩
      · exact h4
      · obtain ⟨s', h8, h9⟩ := h5 key h6 (Or.inr (by rw [h7]; rfl))
        rw [h7] at h8; cases h8; exact h9
  · obtain ⟨_, j, arr, ps, n, _, _, f⟩ := i'.ent a (Or.inl hc)
    rcases f with ⟨_, _, h3, h4, h5, _⟩ | ⟨h3, _⟩
    · rcases hs with hs | ⟨m, hm, hs⟩
      · simp only [Holds, h1] at hl
        obtain ⟨r2, h6, hl⟩ := hl
        rw [h2] at h6; cases h6
        simp only [hs] at hl
        obtain ⟨s', h8, h9⟩ := h3 k rr h1 h2 (Or.inr ⟨s, hs, by rw [hl]; simp⟩)
        rw [hs] at h8; cases h8; exact h9
      · obtain ⟨s', h8, h9⟩ := (h5 m (by rw [h4 l hl]; exact hm)).1 k rr h1 h2 (Or.inr (Or.inr (by rw [hs]; rfl)))
        rw [hs] at h8; cases h8; exact h9
    · rw [hc] at h3; cases h3

/-- Every property of a state proxy that is reached has a signal: an own String property of an object that a
  write can change, and every index below the length of an array, also one that is absent. -/
theorem Reach.has_sig {h : H P} {T : List Nat} {st : CS P} (a : Acc E it σ h T ([], []) st) {v w : XJ P} {c : CV P} (hv : Here E h v) (i : Img E it h T st.1 st.2 v c)
    (r : Reach E σ h v w) {j : Nat} {rr : PR P} (h1 : proxyOf E w = some j) (h2 : prxAt h j = some rr) :
    (cls E h w = .plain → ∀ k, OwnKey E σ h rr k → StateExt.tracked E h.objs rr.target k = true → ∃ s, srcOf rr.sources k = some s ∧ Sig E it σ h w s) ∧
    (cls E h w = .array → ∀ l m, Holds E σ h w PKey.length l → m < lenJ E l → (tHas E h.objs rr.target (.idx m) = false ∨ StateExt.tracked E h.objs rr.target (.idx m) = true) →
      ∃ s, srcOf rr.sources (.idx m) = some s ∧ Sig E it σ h w s) := by
  obtain ⟨_, c', i'⟩ := r.img a hv i
  refine ⟨fun hc k hk ht => ?_, fun hc l m hl hm ht => ?_⟩
  · obtain ⟨_, _, arr, ps, n, _, _, f⟩ := i'.ent a (Or.inr hc)
    rcases f with ⟨h3, _⟩ | ⟨_, _, h3, _⟩
    · rw [hc] at h3; cases h3
    · obtain ⟨s, h5, _⟩ := (h3 j rr h1 h2).2 k hk (Or.inl ht)
      exact ⟨s, h5, Or.inr ⟨j, rr, h1, h2, Or.inl ⟨hc, Or.inr ⟨k, hk, h5⟩⟩⟩⟩
  · obtain ⟨_, _, arr, ps, n, _, _, f⟩ := i'.ent a (Or.inl hc)
    rcases f with ⟨_, _, _, h4, h5, _⟩ | ⟨h3, _⟩
    · obtain ⟨s, h8, _⟩ := (h5 m (by rw [h4 l hl]; exact hm)).1 j rr h1 h2 (ht.imp id Or.inl)
      exact ⟨s, h8, Or.inr ⟨j, rr, h1, h2, Or.inr ⟨hc, l, hl, Or.inr ⟨m, hm, h8⟩⟩⟩⟩
    · rw [hc] at h3; cases h3

/-- The run depends on what the copy of the inspected values reads. -/
theorem inspRun_deps (C : Ctx P) (i : Nat) (I : Inspect P) (b : Bool) (h : H P) (σ : Nat → SV P) {vals : List (XJ P)} {h1 : H P}
    (ht : ((I.thunk h).exec (eqs C.E) σ).1 = .ok vals h1) :
    ∀ s ∈ Prg.Act.tracked ((snapC C vals h1).exec (eqs C.E) ((I.thunk h).exec (eqs C.E) σ).2.2).2.1, s ∈ (inspRun C i I b h σ).deps := by
  intro s hs
  unfold inspRun
  simp only [ht]
  split
  · exact List.mem_append_right _ hs
  · split
    · split
      · simp [hs]
      · split
        · simp [hs]
        · split <;> simp [hs]
    · split <;> simp [hs]

/-- **An `$inspect` depends on all the state that the inspected values reach (inspect.deep).** Every run,
  initial or not, whose inspected expressions complete with `vals` in the memory `h1`, and whose
  copy completes: for every state proxy `w` that a value of `vals` reaches at any depth (`Reach`, in
  the memory `h'` that the reads of the copy leave; `h2` is `h'` with the copies added), every
  signal of `w` (`Sig`) is a dependency of the run, and every property of `w` has a signal. `Ok` says
  that the run has created no state so far, `GettersRead` that the getters of the objects
  only read; the callback may do anything. -/
theorem inspect_deep (C : Ctx P) (hT : TLaws C.E.T) (i : Nat) (I : Inspect P) (b : Bool) (h : H P) (σ : Nat → SV P)
    {vals : List (XJ P)} {h1 : H P} {σ1 : Nat → SV P} (ht : ((I.thunk h).exec (eqs C.E) σ).1 = .ok vals h1) (hσ : ((I.thunk h).exec (eqs C.E) σ).2.2 = σ1)
    (hF : GettersRead C.E h1.objs) (o : Ok C.E σ1 h1) (hv : ∀ v ∈ vals, Here C.E h1 v) {cs : List (XJ P)} {h2 : H P} (hs : ((snapC C vals h1).exec (eqs C.E) σ1).1 = .ok cs h2) :
    ∃ h' ns, h2 = commit C.at_ ns h' ∧ Later C.E σ1 h1 h' ∧ ∀ v ∈ vals, ∀ w, Reach C.E σ1 h' v w →
      (∀ s, Sig C.E C.iter σ1 h' w s → s ∈ (inspRun C i I b h σ).deps) ∧
      ∀ j r, proxyOf C.E w = some j → prxAt h' j = some r →
        (cls C.E h' w = .plain → ∀ k, OwnKey C.E σ1 h' r k → StateExt.tracked C.E h'.objs r.target k = true → ∃ s, srcOf r.sources k = some s ∧ Sig C.E C.iter σ1 h' w s) ∧
        (cls C.E h' w = .array → ∀ l m, Holds C.E σ1 h' w PKey.length l → m < lenJ C.E l →
          (tHas C.E h'.objs r.target (.idx m) = false ∨ StateExt.tracked C.E h'.objs r.target (.idx m) = true) → ∃ s, srcOf r.sources (.idx m) = some s ∧ Sig C.E C.iter σ1 h' w s) := by
  obtain ⟨_, w2⟩ := snap_reads C hT hF o hv
  obtain ⟨q, h', p, _, e2⟩ := w2 cs h2 hs
  refine ⟨h', q.2.2, e2, p.later, fun v hm w r => ?_⟩
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨c, _, c2, c3, _⟩ := p.at_ n v hn
  refine ⟨fun s hsg => inspRun_deps C i I b h σ ht s ?_, fun j rr h3 h4 => r.has_sig p.acc c2 c3 h3 h4⟩
  rw [hσ]
  exact r.sig p.acc c2 c3 hsg

/-- **A change at any depth calls the callback (inspect.deep).** With the run of `inspect_deep` as the last
  run of the `$inspect` number `i` (its record in the state `w` has the dependencies of that run), an
  operation of the program that changes a signal of a state proxy that an inspected value reached
  runs the `$inspect` exactly once before it returns; `with_update` gives the call. -/
theorem deep_update {α : Type} (C : Ctx P) (hT : TLaws C.E.T) (i : Nat) (b : Bool) (h : H P) (σ : Nat → SV P)
    (w : W P) (x : Insp P) (hx : w.insps[i]? = some x) (hr : x.rcd.deps = (inspRun C i x.I b h σ).deps)
    {vals : List (XJ P)} {h1 : H P} {σ1 : Nat → SV P} (ht : ((x.I.thunk h).exec (eqs C.E) σ).1 = .ok vals h1) (hσ : ((x.I.thunk h).exec (eqs C.E) σ).2.2 = σ1)
    (hF : GettersRead C.E h1.objs) (o : Ok C.E σ1 h1) (hv : ∀ v ∈ vals, Here C.E h1 v) {cs : List (XJ P)} {h2 : H P} (hs : ((snapC C vals h1).exec (eqs C.E) σ1).1 = .ok cs h2) :
    ∃ h' ns, h2 = commit C.at_ ns h' ∧ ∀ v ∈ vals, ∀ u, Reach C.E σ1 h' v u → ∀ s, Sig C.E C.iter σ1 h' u s →
      ∀ m : M P α, s ∈ changes (eqs C.E) w.σ (m w.h) → w.deferred = false → (settle C (after C.E m w)).1 = none →
        OneRun C i { x with rcd := x.rcd.mark (changes (eqs C.E) w.σ (m w.h)) } none (after C.E m w) (opStep C m w).2 := by
  obtain ⟨h', ns, e2, _, p⟩ := inspect_deep C hT i x.I b h σ ht hσ hF o hv hs
  exact ⟨h', ns, e2, fun v hm u r s hsg m hc hd hok => (op_runs C m w i x hx hd (Or.inl ⟨s, hc, by rw [hr]; exact (p v hm u r).1 s hsg⟩) hok).2⟩

end SvelteReactivity.Pkg06Props08
