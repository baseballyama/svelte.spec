/-
  Annex D.1, package 10-template-tags-14: further changes of the value of an argument after which a debug tag logs again (req debug.rerun, req debug.legacy-rerun), and the order of the calls on the server (req debug.server).

  * `delete_rerun`: a property that the last run copied is deleted. `length_rerun`: the length of an array is assigned.
  * `contents_rerun`, `method_rerun`, `index_rerun`: any code, a mutating method, or an assignment of an index, that changes the contents of an array.
  * `hole_dep`: the tag also depends on the indices at which an array has no element, so that filling a hole logs again.
  * `legacy_change_rerun`, `legacy_mutate_rerun`: in legacy mode, any handler that changes the variable, and an assignment to a property of its value.
  * `server_calls`: on the server each call of `console.log` is followed by a `debugger` statement.

  Clause references: sec-renderdebugtag, sec-debug-tag-server, sec-stateproxydelete, sec-stateproxyset, sec-state-proxy-arrays, sec-stateproxyhas, sec-safeequals.
-/
import SvelteReactivity.Pkg10TemplateTags14Reqs
import SvelteReactivity.Pkg04State09Reqs

namespace SvelteReactivity.Pkg10TemplateTags14

open SvelteReactivity SvelteReactivity.Pkg04State11
open SvelteReactivity.StateExt hiding CSt
open SvelteReactivity.Pkg04State05 (cur delVal objSet mayWrite_of)
open SvelteReactivity.Pkg04State06 (Ev Stays StaysAt EnvSrc SrcInv SrcAt Sourced Gets prm_src)
open SvelteReactivity.Pkg04State08 (Ok NoSetter setValY delete_run length_run Holds ver_moved vHas_eq)
open SvelteReactivity.Pkg04State09 (Base Runs Later RepR Affected Arr CmpOk Meth proxyOps valOps Holding OutR)
open SvelteReactivity.Pkg06Props06 (safeEq setSafe)
open SvelteReactivity.Pkg06Props08 (CV)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {C : Ctx P} {md : Mode}

/-! ### State proxies -/

section proxies
variable {s : S P} {i : Nat} {t : Tag P} {h0 h1 : H P} {σ0 : Nat → SV P} {l : List (XJ P × XJ P)} {B : Acts P} {i' : Nat} {r : PR P} {x n : Nat} {k : PKey} {pre post : List (M P Unit)}

/-- **Deleting a property that the last run read makes a debug tag log again** (req debug.rerun). `x` is the source of the property `k` of the state proxy `i'`, or its [[Version]]; `deep_dep` says that the tag depends on them for every
  state proxy that the snapshot met, at any depth. The property was not deleted before (`hc`). -/
theorem delete_rerun (L : Last C .runes s i t h0 σ0 l B h1) (hd : DerOk s) (hR : ReadsAll C s) (hr : prxAt s.h i' = some r) (hx : x ∈ t.rcd.deps) {o : XJ P} (ho : proxyOf C.E o = some i') (hm : Handlers (pre ++ delVal C.E o k :: post))
    (hok : Ok C.E (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ)
    (hc : (srcOf r.sources k = some x ∧ cur (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ x ≠ .missing) ∨ (r.version = x ∧ (srcOf r.sources k).isSome = true))
    (h : (flush C .runes (n + 1) (acts C .runes (pre ++ delVal C.E o k :: post) s)).1 = none) : Again C .runes n (pre ++ delVal C.E o k :: post) s i 1 := by
  obtain ⟨r1, a1, a2, _, a4⟩ := (acts_kept (C := C) (md := .runes) (fun m hm' => hm m (List.mem_append_left _ hm')) s).1.prx i' r hr
  have hs1 : (srcOf r1.sources k).isSome = true := by
    rcases hc with ⟨h2, _⟩ | ⟨_, h2⟩
    · rw [a4 k x h2]; rfl
    · obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 h2
      rw [a4 k q e]; rfl
  have a1' : prxAt (endRun (acts C .runes pre s).h) i' = some r1 := a1
  obtain ⟨q, h', σ', e1, w⟩ := delete_run (E := C.E) (eq := eqOf C.E.O .runes) (fun _ _ _ => rfl) hok ho a1' (mayWrite_of _ _ (.inl rfl)) (.inl hs1)
  refine dep_rerun n hm hd hR L.tag L.live L.fresh h hx (e1.changes (fun he => ?_))
  rcases hc with ⟨h2, h3⟩ | ⟨rfl, _⟩
  · have h2 := a4 k x h2
    have : q = x := by
      rcases w.slot.src with h4 | ⟨h4, _⟩
      · rw [h2] at h4; exact (Option.some.inj h4).symm
      · rw [h2] at h4; cases h4
    subst this
    have h5 := w.slot.cur (E := C.E) (hok.src a1' h2) he
    rw [w.gone] at h5
    exact h3 h5.symm
  · rw [← a2] at he
    exact ver_moved (eq := eqOf C.E.O .runes) (fun _ _ _ => rfl) w.slot (hok.ver a1') w.ver he

/-- **Any code that changes the contents of an array makes a debug tag log again that read what it changes** (req debug.rerun). The state proxy `i'` holds the contents `A` when the piece of code `m` runs, and `A'` after it (`RepR`,
  `Pkg04State09Rep.lean`: what a program reads from it is what it would read from an ordinary array with these contents), and the length or the element with the key `k` differs (`Affected`; a hole differs from every element). The tag depends
  on the source of `k` (`deep_dep` for the length and the elements, `hole_dep` for the holes). -/
theorem contents_rerun (hB : Base C.E (eqOf C.E.O .runes)) (L : Last C .runes s i t h0 σ0 l B h1) (hd : DerOk s) (hR : ReadsAll C s) (hr : prxAt s.h i' = some r) (hk : srcOf r.sources k = some x) (hx : x ∈ t.rcd.deps) {m : M P Unit}
    (hm : Handlers (pre ++ m :: post)) (hok : Ok C.E (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ) {r1 r2 : PR P} {A A' : Arr (XJ P)} (R : RepR C.E (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ i' r1 A) {h' : H P} {σ' : Nat → SV P}
    (hrun : Runs (eqOf C.E.O .runes) m (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ () h' σ') (hl : Later (endRun (acts C .runes pre s).h) h') (R' : RepR C.E h' σ' i' r2 A') (ha : Affected C.E.O k A A')
    (h : (flush C .runes (n + 1) (acts C .runes (pre ++ m :: post) s)).1 = none) : Again C .runes n (pre ++ m :: post) s i 1 := by
  obtain ⟨r3, a1, _, _, a4⟩ := (acts_kept (C := C) (md := .runes) (fun m hm' => hm m (List.mem_append_left _ hm')) s).1.prx i' r hr
  have a1' : prxAt (endRun (acts C .runes pre s).h) i' = some r3 := a1
  rw [R.rec_] at a1'; cases a1'
  have hs := a4 k x hk
  refine dep_rerun n hm hd hR L.tag L.live L.fresh h hx ?_
  refine (Pkg04State06.changes_or_same (eq := eqOf C.E.O .runes) x (m (endRun (acts C .runes pre s).h)) (acts C .runes pre s).σ).resolve_right (fun h3 => ?_)
  obtain ⟨D, e1⟩ := hrun
  rw [e1] at h3
  obtain ⟨r4, b1, _, _, b2⟩ := hl.stays.prx i' r1 R.rec_
  rw [R'.rec_] at b1; cases b1
  have hs' := b2 _ _ hs
  have hc : cur h' σ' x = cur (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ x := hl.cur (hok.src R.rec_ hs) h3
  rcases ha with ⟨j, rfl, ha⟩ | ⟨rfl, ha⟩
  · refine ha h' ⟨Pkg04State09.slotV (cur h' σ' x), ?_, ?_⟩
    · have h4 := (R.els j).imp (fun _ _ h => h.later hl)
      unfold Pkg04State09.elem at h4
      simp only [hs] at h4
      rw [hc]; exact h4
    · have h4 := R'.els j
      unfold Pkg04State09.elem at h4
      simp only [hs'] at h4
      exact h4
  · obtain ⟨ls, q, b1, b2, b3⟩ := R.len
    obtain ⟨ls', q', c1, c2, c3⟩ := R'.len
    rw [hs] at b1; cases b1
    rw [hs'] at c1; cases c1
    rw [c2, b2] at hc; cases hc
    exact ha ((b3.u32 hB.prim R.small).symm.trans (c3.u32 hB.prim R'.small))

/-- **`push`, `pop`, `shift`, `unshift`, `splice`, `sort`, `reverse`, `fill` and `copyWithin`** (req debug.rerun): `A'` are the contents that the method `f` gives for an ordinary array with the contents `A`. -/
theorem method_rerun (hB : Base C.E (eqOf C.E.O .runes)) (L : Last C .runes s i t h0 σ0 l B h1) (hd : DerOk s) (hR : ReadsAll C s) (hr : prxAt s.h i' = some r) (hk : srcOf r.sources k = some x) (hx : x ∈ t.rcd.deps) {o : XJ P} (ho : proxyOf C.E o = some i')
    {cmp : XJ P → XJ P → M P Bool} {le : XJ P → XJ P → Bool} (hC : CmpOk C.E (eqOf C.E.O .runes) i' cmp le) (f : Meth (XJ P)) (hm : Handlers (pre ++ M.bind (f.run (proxyOps C.E o cmp)) (fun _ => M.pure ()) :: post))
    (hok : Ok C.E (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ) {r1 : PR P} {A A' : Arr (XJ P)} (R : RepR C.E (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ i' r1 A) {b : Pkg04State09.Out (XJ P)} (hf : f.run (valOps le) A = some (b, A'))
    (ha : Affected C.E.O k A A') (h : (flush C .runes (n + 1) (acts C .runes (pre ++ M.bind (f.run (proxyOps C.E o cmp)) (fun _ => M.pure ()) :: post) s)).1 = none) :
    Again C .runes n (pre ++ M.bind (f.run (proxyOps C.E o cmp)) (fun _ => M.pure ()) :: post) s i 1 := by
  obtain ⟨a, h', σ', a1, ⟨_, r', R', _⟩, a3, _⟩ := Pkg04State09.run_sim hB ho hC (.refl (endRun (acts C .runes pre s).h) f) _ _ A (.refl _) ⟨hok, r1, R, mayWrite_of _ _ (.inl rfl)⟩ b A' hf
  exact contents_rerun hB L hd hR hr hk hx hm hok R (a1.bind (.pure _ _ _)) a3 R' ha h

/-- **`o[j] = v` for an index `j` at which the array has no element** (req debug.rerun), at or beyond the length, or a hole: the tag depends on the source of `length`, which grows in the first case, or on that of the index. -/
theorem index_rerun (hB : Base C.E (eqOf C.E.O .runes)) (L : Last C .runes s i t h0 σ0 l B h1) (hd : DerOk s) (hR : ReadsAll C s) (hr : prxAt s.h i' = some r) (hk : srcOf r.sources k = some x) (hx : x ∈ t.rcd.deps) {o : XJ P} (ho : proxyOf C.E o = some i')
    {j : Nat} (hj : j + 1 < 2 ^ 32) (v : XJ P) (hm : Handlers (pre ++ setValY C.E o (.idx j) v :: post)) (hok : Ok C.E (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ) {r1 : PR P} {A : Arr (XJ P)}
    (R : RepR C.E (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ i' r1 A) (hc : (k = .length ∧ A.len ≤ j) ∨ (k = .idx j ∧ A.el j = none))
    (h : (flush C .runes (n + 1) (acts C .runes (pre ++ setValY C.E o (.idx j) v :: post) s)).1 = none) : Again C .runes n (pre ++ setValY C.E o (.idx j) v :: post) s i 1 := by
  obtain ⟨h', σ', s', a, b, c, d, _⟩ := Pkg04State09.set_index hB ho hok R (mayWrite_of _ _ (.inl rfl)) hj (.refl C.E.O (endRun (acts C .runes pre s).h) v)
  refine contents_rerun hB L hd hR hr hk hx hm hok R a b d ?_ h
  rcases hc with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · exact .inr ⟨rfl, by simp only [Arr.set]; omega⟩
  · exact .inl ⟨j, rfl, .hole _ (by rw [h1]; simp [Arr.set])⟩

/-- **`o.length = p`** (req debug.rerun): the length of an array, on which the tag depends (`deep_dep`), is assigned the value `p`, whose conversion gives another length `j`. -/
theorem length_rerun (hB : Base C.E (eqOf C.E.O .runes)) (L : Last C .runes s i t h0 σ0 l B h1) (hd : DerOk s) (hR : ReadsAll C s) (hr : prxAt s.h i' = some r) (ha : r.isArray = true) (hk : srcOf r.sources .length = some x) (hx : x ∈ t.rcd.deps) {o : XJ P}
    (ho : proxyOf C.E o = some i') {p : P} {j : Nat} (hv : ∀ h, toLen C.E (.prim p) h = .ret (.ok j h)) (hm : Handlers (pre ++ setValY C.E o .length (.prim p) :: post)) (hok : Ok C.E (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ)
    (hc : cur (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ x ≠ .missing ∧ ¬ Holds C.E.O (cur (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ x) (.prim (C.E.O.ofNat j)))
    (hn : ∀ r1, prxAt (acts C .runes pre s).h i' = some r1 → NoSetter C.E (endRun (acts C .runes pre s).h) r1 .length)
    (h : (flush C .runes (n + 1) (acts C .runes (pre ++ setValY C.E o .length (.prim p) :: post) s)).1 = none) : Again C .runes n (pre ++ setValY C.E o .length (.prim p) :: post) s i 1 := by
  obtain ⟨r1, a1, _, a3, a4⟩ := (acts_kept (C := C) (md := .runes) (fun m hm' => hm m (List.mem_append_left _ hm')) s).1.prx i' r hr
  have b2 := hn r1 a1
  have a1' : prxAt (endRun (acts C .runes pre s).h) i' = some r1 := a1
  have hs := a4 _ x hk
  obtain ⟨h', σ', e1, w⟩ := length_run hB.good hB.fresh hB.laws (fun _ _ _ => rfl) hok ho a1' (mayWrite_of _ _ (.inl rfl)) (a3.trans ha) hs hc.1 b2 (hv _)
  exact dep_rerun n hm hd hR L.tag L.live L.fresh h hx (e1.changes (w.hit hok a1' hs (q := some .length) hs (.inl ⟨rfl, hc.2⟩)))
end proxies

/-! ### Holes -/

/-- **A test for a property through a state proxy** in a run that did not create the proxy, outside `untrack` (sec-stateproxyhas): it reads the source of the property with a Get, which the proxy has afterwards, or the property exists. -/
theorem has_gets {E : Env P} {eq : Nat → SV P → SV P → Bool} (hE : EnvSrc E) {h : H P} (hi : SrcInv h) (hu : h.untrack = false) (hrx : h.rx.isSome = true) {i : Nat} {r : PR P} (hr : prxAt h i = some r) (hb : r.born ≠ h.run) (k : PKey) (σ : Nat → SV P) :
    (∃ s r', prxAt ((phas E i k h).exec eq σ).1.mem i = some r' ∧ srcOf r'.sources k = some s ∧ Gets eq s (phas E i k h) σ) ∨ ((phas E i k h).exec eq σ).1 = .ok true h := by
  have fin : ∀ {h1 : H P} {r1 : PR P} {s : Nat} (b : Bool), SrcInv h1 → SameRun h h1 → prxAt h1 i = some r1 → r1.born = r.born → srcOf r1.sources k = some s →
      ((M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else b)) h1).exec eq σ).1.mem = h1 ∧ Gets eq s (M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else b)) h1) σ := by
    intro h1 r1 s b i1 s1 hr1 hb1 hs
    have h2 := i1.foreign (by rw [s1.rx]; exact hrx) i r1 hr1 (by rw [hb1, s1.run]; exact hb) (k, s) (by
      revert hs
      generalize r1.sources = l
      intro hs
      induction l with
      | nil => cases hs
      | cons a l ih =>
        obtain ⟨k', s'⟩ := a
        unfold srcOf at hs
        split at hs
        · rename_i h3; cases hs; subst h3; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hs))
    have h2 : s ∉ h1.owned := h2
    have h3 : h1.untrack = false := s1.untrack.trans hu
    unfold Gets M.getS
    simp only [M.bind, h2, h3, Bool.false_eq_true, or_self, ite_false, Prg.bind, M.pure, Prg.exec, Res.mem, Prg.Act.tracked, List.mem_cons, true_or, and_self]
  cases hs : srcOf r.sources k with
  | some s =>
    have hp : ((phas E i k h).exec eq σ).1 = ((M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else (decide (M.resolve h s (σ s) ≠ .missing) || tHas E h.objs r.target k))) h).exec eq σ).1 ∧
        (Gets eq s (M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else (decide (M.resolve h s (σ s) ≠ .missing) || tHas E h.objs r.target k))) h) σ → Gets eq s (phas E i k h) σ) := by
      unfold Gets
      simp only [phas, hr, hs, Option.isSome_some, Bool.true_or, ite_true, M.bind, M.peekS, M.pure, Prg.bind, Prg.exec, Prg.Act.tracked]
      exact ⟨trivial, id⟩
    obtain ⟨a1, a2⟩ := fin (decide (M.resolve h s (σ s) ≠ .missing) || tHas E h.objs r.target k) hi (.refl h) hr rfl hs
    exact .inl ⟨s, r, by rw [hp.1, a1]; exact hr, hs, hp.2 a2⟩
  | none =>
    by_cases hk : tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true
    · obtain ⟨v, h1, e1, hr1⟩ := Pkg04State06.initial_ret (E := E) hr hk
      obtain ⟨h2, e2, hr2⟩ := Pkg04State06.createProp_ret i k v h1 hr1
      have hc : (!(tHas E h.objs r.target k) || tracked E h.objs r.target k) = true := by rcases hk with h | h <;> simp [h]
      have hrx' : inReaction h = true := hrx
      have hp : phas E i k h = M.bind (M.getS h1.nsrc) (fun v => M.pure (if v = .missing then false else tHas E h.objs r.target k)) h2 := by
        simp only [phas, hr, hs, hc, hrx', Option.isSome_none, Bool.false_or, Bool.and_self, ite_true, M.bind, M.pure, Prg.bind, e1, e2]
      have a1 := (prm_src hE).initial r.born r.target k (tHas E h.objs r.target k) h hi
      rw [e1] at a1
      obtain ⟨b1, _, b3⟩ := a1
      have a2 := SrcAt.createProp i k v h1 b1
      rw [e2] at a2
      obtain ⟨c1, _, c3⟩ := a2
      have hs2 : srcOf (r.sources ++ [(k, h1.nsrc)]) k = some h1.nsrc := Pkg04State06.srcOf_append hs
      obtain ⟨d1, d2⟩ := fin (tHas E h.objs r.target k) c1 (b3.trans c3) hr2 rfl hs2
      exact .inl ⟨h1.nsrc, _, by rw [hp]; exact (congrArg (fun q => prxAt q i) d1).trans hr2, hs2, by rw [hp]; exact d2⟩
    · right
      simp only [not_or, Bool.not_eq_false, Bool.not_eq_true] at hk
      simp only [phas, hr, hs, hk.1, hk.2, Option.isSome_none, Bool.not_true, Bool.or_self, Bool.and_false, Bool.false_eq_true, ite_false, M.bind, M.pure, Prg.bind, Prg.exec]

/-- The same for a test during a snapshot, at any depth, that found nothing. -/
theorem absent_tracked {eq : Nat → SV P → SV P → Bool} {warn : Bool} {v w : XJ P} {s s' : Cf P} {A : Acts P} {W : Whole P} {c : CV P} (hK : Keeps C.E) (T : Taken C eq warn v s w A s' W c) (hi : InRun s.h) {x : XJ P} {i : Nat}
    (hx : proxyOf C.E x = some i) (hbase : C.K.base x = .prx i) {rc : PR P} (hr : prxAt W.s1.h i = some rc) (hb : rc.born ≠ s.h.run) {k : PKey} (hd : Rd C eq W x (vHas C.E x k) false) :
    ∃ n, srcOf rc.sources k = some n ∧ n ∈ Prg.Act.tracked A := by
  obtain ⟨s2, A0, B, A1, s3, g0, hrun, g1, hA, s0, B0, B1, g2, g3, hc⟩ := hd
  have hreal : real C s2.h x = true := (getProto_kept (goes_kind hK.kind g3) (cls_real hc (by cases x <;> first | rfl | cases hbase))).2.2
  obtain ⟨r0, hr0⟩ : ∃ r0, prxAt s2.h i = some r0 := by
    unfold real at hreal; rw [hbase] at hreal
    cases hp : prxAt s2.h i with
    | none => simp only [hp] at hreal; cases hreal
    | some r0 => exact ⟨r0, rfl⟩
  have g2' : Goes C eq s2 (B ++ A1) W.s1 := .step (.has x k) hrun g1
  obtain ⟨r1, e1, e2, e3⟩ := (goes_kind hK.kind g2').prx i r0 hr0
  rw [hr] at e1; cases e1
  rw [T.s0] at g0
  obtain ⟨k1, k2, k3, k4, _⟩ := goes_src hK.src g0 hi.srcs
  unfold Run at hrun
  rw [vHas_eq hx] at hrun
  rcases has_gets (eq := eq) hK.src k1 (by rw [k4]; exact hi.untrack) (by rw [k2]; exact hi.rx) hr0 (by rw [← e3, k3]; exact hb) k s2.σ with ⟨n, r', a1, a2, a5⟩ | a
  · rw [hrun] at a1
    unfold Gets at a5
    rw [hrun] at a5
    obtain ⟨r2, b1, _, _, b4⟩ := (goes_stays hK.stays g1).prx i r' a1
    rw [hr] at b1; cases b1
    exact ⟨n, b4 k n a2, by rw [← T.acts, hA]; exact tracked_mid a5⟩
  · rw [hrun] at a; cases a

/-- **The debug tag depends on every index at which an array that it copied has no element** (req debug.rerun), at any depth: with `deep_dep`, which is about the length and the elements, it depends on the source of every index below the length. So
  `index_rerun` applies to an assignment that fills a hole. `x` is the state proxy of the array and `y` its copy, as in `deep_dep`. -/
theorem hole_dep {s : S P} {i : Nat} {t : Tag P} {h0 h1 : H P} {σ0 : Nat → SV P} {l : List (XJ P × XJ P)} {B : Acts P} (L : Last C .runes s i t h0 σ0 l B h1) (hf : Follows C t.args) (hs : SrcsOk h0) {j : Nat} {v w : XJ P} (hj : l[j]? = some (v, w)) :
    ∃ W c s2 s3 B2, Taken C (eqOf C.E.O .runes) C.E.dev v s2 w B2 s3 W c ∧ Kept h0 W.s1.h ∧ Kept W.s1.h s.h ∧ ∀ {x y : XJ P} {i' : Nat} {r : PR P}, proxyOf C.E x = some i' → C.K.base x = .prx i' →
      prxAt W.s1.h i' = some r → r.born ≠ h0.run + 1 → Is C (eqOf C.E.O .runes) W x .array → Cp C (eqOf C.E.O .runes) W x y →
        ∃ p ps len, y = .ho p ∧ s3.h.objs[p]? = some (.ord true ps len) ∧ ∀ m, m < len → PKey.idx m ∉ ps.map (·.1) → ∃ n ∈ t.rcd.deps, srcOf r.sources (.idx m) = some n := by
  obtain ⟨σ1, r⟩ := L.run
  have hlt : j < t.args.length := by rw [← r.length]; exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨_, h⟩ := logged_within (s0 := ⟨startRun .effect h0, σ0⟩) r hf (.start hs)
  obtain ⟨s1, s2, s3, B1, B2, _, q1, _, e, q3, _, q2⟩ := h j _ _ _ (List.getElem?_eq_getElem hlt) hj
  have q1 : Run (eqOf C.E.O .runes) (snapshotCall C [] v) s2 w B2 s3 := q1
  obtain ⟨W, c, T⟩ := snapshot_taken C _ (show Run (eqOf C.E.O .runes) (snapshot C C.E.dev v) s2 w B2 s3 by simpa [snapshotCall] using q1)
  have k1 : Stays s2.h W.s1.h := by have := goes_stays hf.keeps.stays T.goes; exact this
  have k2 : Kept W.s1.h s3.h := by rw [T.mem]; exact ⟨Nat.le_refl _, fun _ _ => rfl, fun _ r hr => ⟨r, hr, rfl, rfl, fun _ _ h => h⟩⟩
  have k0 : Kept h0 s2.h := by have := Kept.of e.stays; exact ⟨this.nsrc, this.inits, this.prx⟩
  refine ⟨W, c, s2, s3, B2, T, k0.trans (.of k1), (k2.trans (.of q3)).trans L.kept, fun {x y i' rc} hx hbase hr hb ha hcp => ?_⟩
  have hb' : rc.born ≠ s2.h.run := by rw [e.run]; exact hb
  obtain ⟨d, hs, rfl⟩ := entry_of hf.keeps.kind T (.inl rfl) ha hcp
  cases T.cl _ _ hs with
  | @array ln j ps _ _ hl hn he =>
    refine ⟨_, _, _, by simp only [out, hn], T.node hn, fun m hm hk => ?_⟩
    have key : ∀ {ns : List Nat} {ps : List (PKey × CV P)}, Elems C (eqOf C.E.O .runes) W x ns ps → ∀ m ∈ ns, PKey.idx m ∉ ps.map (·.1) → Rd C (eqOf C.E.O .runes) W x (vHas C.E x (.idx m)) false := by
      intro ns ps he
      induction he with
      | nil => intro m h; cases h
      | hole h1 _ ih => exact fun m h hk => (List.mem_cons.1 h).elim (fun e => e ▸ h1) (fun h => ih m h hk)
      | elem _ _ _ _ ih =>
        intro m h hk
        simp only [List.map_cons, List.mem_cons, not_or] at hk
        exact (List.mem_cons.1 h).elim (fun e => absurd (by rw [e]) hk.1) (fun h => ih m h hk.2)
    have hk' : PKey.idx m ∉ ps.map (·.1) := by
      intro h
      obtain ⟨q, h1, h2⟩ := List.mem_map.1 h
      refine hk ?_
      simp only [List.map_map, List.mem_map]
      exact ⟨q, h1, h2⟩
    obtain ⟨n, a, b⟩ := absent_tracked hf.keeps T e.inrun hx hbase hr hb' (key he m (List.mem_range.2 hm) hk')
    exact ⟨n, by rw [L.deps]; exact q2 n b, a⟩
  | plain _ h' => have := is_unique hf.keeps.kind ha h' (by simp) (by simp); cases this
  | orig _ h' => have := is_unique hf.keeps.kind ha h' (by simp) (by simp); cases this

/-! ### Legacy mode -/

section legacy
variable {s : S P} {i : Nat} {t : Tag P} {h0 h1 : H P} {σ0 : Nat → SV P} {l : List (XJ P × XJ P)} {B : Acts P} {n x : Nat} {pre post : List (M P Unit)}

/-- **Any code that changes the variable of an argument makes a debug tag log again** (req debug.legacy-rerun, req debug.rerun): one of the pieces of code before the next flush performs a Set of `x` with a value that [[Equals]] of the mode
  tells apart from the current one (`Prg.Changes`), among whatever else it does. -/
theorem legacy_change_rerun (L : Last C md s i t h0 σ0 l B h1) (hf : Follows C t.args) (hs : SrcsOk h0) (hd : DerOk s) (hR : ReadsAll C s) {a : Arg P} (ha : a ∈ t.args) (hx : a.read = getVar x) (hlt : x < h0.nsrc) {m : M P Unit}
    (hm : Handlers (pre ++ m :: post)) (hc : (m (endRun (acts C md pre s).h)).Changes (eqOf C.E.O md) x (acts C md pre s).σ) (h : (flush C md (n + 1) (acts C md (pre ++ m :: post) s)).1 = none) : Again C md n (pre ++ m :: post) s i 1 :=
  dep_rerun n hm hd hR L.tag L.live L.fresh h (var_dep L hf hs ha hx hlt) hc

/-- **A mutation `x.k = v` in legacy mode** (req debug.legacy-rerun): the value of the variable `x` is the object `j`; the assignment writes its property and then assigns the same object to `x`. SafeEquals finds an object never equal, also to
  itself (sec-safeequals), so the tag logs again whatever `v` is. -/
theorem legacy_mutate_rerun (L : Last C .legacy s i t h0 σ0 l B h1) (hf : Follows C t.args) (hs : SrcsOk h0) (hd : DerOk s) (hR : ReadsAll C s) {a : Arg P} (ha : a ∈ t.args) (hx : a.read = getVar x) (hlt : x < h0.nsrc) {j : Nat} {k : PKey} {v : XJ P}
    (hm : Handlers (pre ++ M.bind (objSet C.E j k v) (fun _ => setSafe C.E.O x (.ho j)) :: post)) (hv : (acts C .legacy pre s).σ x = .js (.ho j))
    (h : (flush C .legacy (n + 1) (acts C .legacy (pre ++ M.bind (objSet C.E j k v) (fun _ => setSafe C.E.O x (.ho j)) :: post) s)).1 = none) : Again C .legacy n (pre ++ M.bind (objSet C.E j k v) (fun _ => setSafe C.E.O x (.ho j)) :: post) s i 1 := by
  refine legacy_change_rerun L hf hs hd hR ha hx hlt hm ?_ h
  have hk : Kept h0 h1 := by
    obtain ⟨σ1, r⟩ := L.run
    have := Kept.of (logged_within (s0 := ⟨startRun .effect h0, σ0⟩) r hf (.start hs)).1
    exact ⟨this.nsrc, this.inits, this.prx⟩
  have hk2 := (acts_kept (C := C) (md := .legacy) (fun m hm' => hm m (List.mem_append_left _ hm')) s).1
  have hlt' : x < (acts C .legacy pre s).h.nsrc := Nat.lt_of_lt_of_le hlt (Nat.le_trans hk.nsrc (Nat.le_trans L.kept.nsrc hk2.nsrc))
  have key : ∀ h : H P, h.nsrc = (acts C .legacy pre s).h.nsrc → (setSafe C.E.O x (.ho j) h).Changes (eqOf C.E.O .legacy) x (acts C .legacy pre s).σ := fun h hn => by
    have e : x < h.nsrc := by rw [hn]; exact hlt'
    simp only [setSafe, Prg.Changes, hv, M.resolve, safeEq, e, and_self, ite_true, or_false, true_and]
    rfl
  unfold M.bind objSet
  split <;> exact key _ rfl
end legacy

/-! ### The server -/

/-- **On the server a debug tag calls `console.log` once, when it is rendered, and then executes a `debugger` statement** (req debug.server), for any template: without the markup, what the server does is this pair for each debug tag that is rendered,
  in document order. The tags in an `{#each}` block are rendered once for each item, with the values that the arguments have for this item. -/
theorem server_calls (h : H P) (ns : List (Node P)) : calls (renderL h ns) = (shownL h ns).flatMap (fun args => [.log (objS h args []), .debugger]) := server_callsL h ns

end SvelteReactivity.Pkg10TemplateTags14
