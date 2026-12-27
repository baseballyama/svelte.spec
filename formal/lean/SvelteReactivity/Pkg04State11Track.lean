/-
  Annex D.1, package 04-state-11: a reaction that takes a snapshot depends on everything that the snapshot copied (req state.snapshot.tracking).

  * `read_tracked`: a read of a property through a state proxy during a snapshot that a reaction takes is a Get of the source of the property (sec-stateproxyget), at any depth, also when the snapshot creates the nested proxy by its first read.
  * `copied_tracked`: so every property that the copy of a state proxy has was read with a Get, and so was the length of an array.
  * `keys_tracked`: the keys of a state proxy of a plain object are read with a Get of its [[Version]].
  * `snapshot_depends`: after the run of the reaction, [[Deps]] has these sources. `Pkg04State08.set_reruns` says that an assignment to such a property then runs the reaction again.

  Clause references: sec-snapshot-clone, sec-stateproxyget, sec-stateproxyownkeys, sec-updatereaction.
-/
import SvelteReactivity.Pkg04State11Flat

namespace SvelteReactivity.Pkg04State11

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State07
open SvelteReactivity.Pkg04State06 (Prm Ev Stays StaysAt EnvStays prm_stays SrcAt SrcInv EnvSrc prm_src Sourced Gets prop_read)
open SvelteReactivity.Pkg04State08 (Reader srcAt runEff_mem srcAt_stays vGet_eq vOwnKeys_eq pownKeys_eq keys_run Watch)
open SvelteReactivity.Pkg06Props08 (CV seen lenJ)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {C : Ctx P} {eq : Nat → SV P → SV P → Bool}
variable {warn : Bool} {v r : XJ P} {s s' : Cf P} {A : Acts P} {W : Whole P} {c : CV P}

theorem goes_stays (hE : EnvStays C.E) {s s' : Cf P} {B : Acts P} (g : Goes C eq s B s') : Stays s.h s'.h :=
  goes_rel Stays.refl (fun _ _ _ => Stays.trans) (prm_stays hE) (fun hm h => all_attempt (hm h)) (fun h p σ hp => Prg.All.exec eq σ p hp) g

/-- What the steps of a run keep of the sources and of the run (`Pkg04State06.SrcAt`). -/
def SrcKept (h h' : H P) : Prop := SrcInv h → SrcInv h' ∧ h'.rx = h.rx ∧ h'.run = h.run ∧ h'.untrack = h.untrack ∧ h.nsrc ≤ h'.nsrc ∧ ∀ s ∈ h'.owned, s ∈ h.owned ∨ h.nsrc ≤ s

theorem goes_src (hE : EnvSrc C.E) {s s' : Cf P} {B : Acts P} (g : Goes C eq s B s') : SrcKept s.h s'.h := by
  refine goes_rel (R := SrcKept) (fun _ h => ⟨h, rfl, rfl, rfl, Nat.le_refl _, fun _ h => .inl h⟩) (fun a b c h1 h2 h => ?_) (prm_src hE) (fun hm h hi => ?_) (fun h p σ hp hi => ?_) g
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1 h
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2 a1
    exact ⟨b1, b2.trans a2, b3.trans a3, b4.trans a4, Nat.le_trans a5 b5, fun s hs => (b6 s hs).elim (a6 s) (fun h => .inr (Nat.le_trans a5 h))⟩
  · exact Prg.All.bind (fun r hr => by cases r <;> exact hr) _ (hm h hi)
  · obtain ⟨h1, _, h3⟩ := Prg.All.exec eq σ p (hp hi)
    exact ⟨h1, h3.rx, h3.run, h3.untrack, h3.nsrc, h3.newOwned⟩

theorem tracked_mid {n : Nat} {A0 B A1 : Acts P} (h : n ∈ Prg.Act.tracked B) : n ∈ Prg.Act.tracked (A0 ++ (B ++ A1)) := by
  rw [tracked_append, tracked_append]; exact List.mem_append_right _ (List.mem_append_left _ h)

/-- The reaction that takes the snapshot: it runs, outside `untrack`, and the sources of the proxies exist. -/
structure InRun (h : H P) : Prop where
  rx : h.rx.isSome = true
  untrack : h.untrack = false
  srcs : SrcInv h

/-- At the start of a run of a reaction. -/
theorem InRun.start {h : H P} (hs : ∀ i r, prxAt h i = some r → ∀ ks ∈ r.sources, ks.2 < h.nsrc) (kd : RK) : InRun (startRun kd h) :=
  ⟨rfl, rfl, ⟨fun _ h => absurd h List.not_mem_nil, hs, fun _ _ _ _ _ _ _ => List.not_mem_nil⟩⟩

/-- The program: its functions keep the kinds of the objects, the sources, and the run. -/
structure Keeps (E : Env P) : Prop where
  kind : EnvKind E
  src : EnvSrc E
  stays : EnvStays E

/-- **A read of a property of a state proxy during the snapshot is tracked** (req state.snapshot.tracking). `x` is the state proxy `i` or a user Proxy over it, at any depth, whether it existed when the run started or a read of the snapshot created
  it; `rc` is its record at the end, and the run is not the one that created it (`hb`; sources that a run creates are owned by it, sec-reactivity-owned-sources). Then the source `n` of the property was read with a Get, and the value read is that of this
  source; or the property is one that a state proxy does not read through a source: an accessor, whose getter reads what it reads, a non-writable property, or an inherited one (step 5 of sec-stateproxyget). -/
theorem read_tracked (hK : Keeps C.E) (T : Taken C eq warn v s r A s' W c) (hi : InRun s.h) {x z : XJ P} {i : Nat} (hx : proxyOf C.E x = some i) (hbase : C.K.base x = .prx i) {rc : PR P} (hr : prxAt W.s1.h i = some rc) (hb : rc.born ≠ s.h.run)
    {k : PKey} (hd : Rd C eq W x (vGet C.E x k) z) :
    (∃ n, srcOf rc.sources k = some n ∧ n ∈ Prg.Act.tracked A) ∨ During C eq W (fun h => ∃ r0, prxAt h i = some r0 ∧ r0.target = rc.target ∧ ¬ Sourced C.E h r0 k) := by
  obtain ⟨s2, A0, B, A1, s3, g0, hrun, g1, hA, s0, B0, B1, g2, g3, hc⟩ := hd
  -- the proxy exists at the time of the read
  have hreal : real C s2.h x = true := (getProto_kept (goes_kind hK.kind g3) (cls_real hc (by cases x <;> first | rfl | cases hbase))).2.2
  have h2 : ∃ r0, prxAt s2.h i = some r0 := by
    unfold real at hreal; rw [hbase] at hreal
    cases hp : prxAt s2.h i with
    | none => simp only [hp] at hreal; cases hreal
    | some r0 => exact ⟨r0, rfl⟩
  obtain ⟨r0, hr0⟩ := h2
  have g2' : Goes C eq s2 (B ++ A1) W.s1 := .step (.get x k) hrun g1
  obtain ⟨r1, e1, e2, e3⟩ := (goes_kind hK.kind g2').prx i r0 hr0
  rw [hr] at e1; cases e1
  rw [T.s0] at g0
  obtain ⟨k1, k2, k3, k4, _⟩ := goes_src hK.src g0 hi.srcs
  by_cases hs : Sourced C.E s2.h r0 k
  · left
    obtain ⟨n, r', h', a1, a2, a3, a4, a5⟩ := prop_read (eq := eq) hK.src k1 (by rw [k4]; exact hi.untrack) (by rw [k2]; exact hi.rx) hr0 (by rw [← e3, k3]; exact hb) hs s2.σ
    unfold Run at hrun
    rw [vGet_eq hx] at hrun
    rw [hrun] at a3
    cases a3
    unfold Gets at a5
    rw [hrun] at a5
    obtain ⟨r2, b1, _, _, b4⟩ := (goes_stays hK.stays g1).prx i r' a1
    rw [hr] at b1; cases b1
    exact ⟨n, b4 k n a2, by rw [← T.acts, hA]; exact tracked_mid a5⟩
  · right
    exact ⟨s2, A0, B ++ A1, by rw [T.s0]; exact g0, g2', r0, hr0, e2.symm, hs⟩

/-- `a` was read through the source of `x[k]`, or the property is an accessor, non-writable or inherited. -/
def Tracked (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (W : Whole P) (A : Acts P) (i : Nat) (rc : PR P) (k : PKey) : Prop :=
  (∃ n, srcOf rc.sources k = some n ∧ n ∈ Prg.Act.tracked A) ∨ During C eq W (fun h => ∃ r0, prxAt h i = some r0 ∧ r0.target = rc.target ∧ ¬ Sourced C.E h r0 k)

theorem propOf_key {k : PKey} {z : XJ P} : ∀ {ps : List (PKey × XJ P)}, propOf ps k = some z → (k, z) ∈ ps
  | [], h => by cases h
  | (k', z') :: ps, h => by
    unfold propOf at h
    split at h
    · rename_i e; cases h; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (propOf_key h)

/-- **Every property that the snapshot copies of a state proxy was read with a Get** (req state.snapshot.tracking): `x` is a state proxy that the snapshot met, at any depth, and `y` its copy, which has the property `k`. For an array this is also so for `length`. -/
theorem copied_tracked (hK : Keeps C.E) (T : Taken C eq warn v s r A s' W c) (hi : InRun s.h) {x y : XJ P} {i : Nat} (hx : proxyOf C.E x = some i) (hbase : C.K.base x = .prx i) {rc : PR P} (hr : prxAt W.s1.h i = some rc) (hb : rc.born ≠ s.h.run)
    (hcp : Cp C eq W x y) :
    (Is C eq W x .plain → ∃ t ps, y = .ho t ∧ s'.h.objs[t]? = some (.ord false ps 0) ∧ ∀ k ∈ ps.map (·.1), Tracked C eq W A i rc k) ∧
    (Is C eq W x .array → ∃ t ps len, y = .ho t ∧ s'.h.objs[t]? = some (.ord true ps len) ∧ Tracked C eq W A i rc PKey.length ∧ ∀ k ∈ ps.map (·.1), Tracked C eq W A i rc k) := by
  constructor
  · intro h
    obtain ⟨t, ps, ks, ⟨h1, _⟩, h2, _, _, h5⟩ := plain_copied hK.kind T h hcp
    refine ⟨t, ps, h1, h2, fun k hk => ?_⟩
    obtain ⟨⟨k', z'⟩, a, rfl⟩ := List.mem_map.1 hk
    obtain ⟨z, b, _⟩ := h5 k' z' a
    exact read_tracked hK T hi hx hbase hr hb b
  · intro h
    obtain ⟨d, hs, rfl⟩ := entry_of hK.kind T (.inl rfl) h hcp
    cases T.cl _ _ hs with
    | @array l j ps _ _ hl hn he =>
      refine ⟨_, _, _, by simp only [out, hn], T.node hn, read_tracked hK T hi hx hbase hr hb hl, fun k hk => ?_⟩
      have key : ∀ {ns : List Nat} {ps : List (PKey × CV P)}, Elems C eq W x ns ps → ∀ q ∈ ps, ∃ z, Rd C eq W x (vGet C.E x q.1) z := by
        intro ns ps he
        induction he with
        | nil => intro q h; cases h
        | hole _ _ ih => exact ih
        | elem _ hg _ _ ih => exact fun q h => (List.mem_cons.1 h).elim (fun e => by rw [e]; exact ⟨_, hg⟩) (ih q)
      simp only [List.map_map] at hk
      obtain ⟨q, a, rfl⟩ := List.mem_map.1 hk
      obtain ⟨z, b⟩ := key he q a
      exact read_tracked hK T hi hx hbase hr hb b
    | plain _ h' => have := is_unique hK.kind h h' (by simp) (by simp); cases this
    | orig _ h' => have := is_unique hK.kind h h' (by simp) (by simp); cases this

/-- **The snapshot of a state proxy of a plain object also reads its set of keys with a Get** of [[Version]] (req state.snapshot.tracking, sec-stateproxyownkeys), so a new or a deleted property runs the reaction again. The proxy existed when the snapshot started. -/
theorem keys_tracked (hK : Keeps C.E) (T : Taken C eq warn v s r A s' W c) (hi : InRun s.h) {x : XJ P} {i : Nat} (hx : proxyOf C.E x = some i) {rc : PR P} (hr : prxAt s.h i = some rc) (hn : rc.version < s.h.nsrc)
    (ho : rc.version ∉ s.h.owned) {ks : List PKey} (hd : Rd C eq W x (vKeys C.E x) ks) : rc.version ∈ Prg.Act.tracked A := by
  obtain ⟨s2, A0, B, A1, s3, g0, hrun, g1, hA, _⟩ := hd
  rw [T.s0] at g0
  obtain ⟨_, _, _, k4, _, h1⟩ := goes_src hK.src g0 hi.srcs
  obtain ⟨r2, b1, b2, _⟩ := (goes_stays hK.stays g0).prx i rc hr
  have hov : r2.version ∉ s2.h.owned := by rw [b2]; exact fun h => (h1 _ h).elim ho (fun h => Nat.not_lt.2 h hn)
  -- the first step of the enumeration
  obtain ⟨tk, B1, s4, B2, r1, _, rfl⟩ := (show Run eq (M.bind (vOwnKeys C.E x) (vKeys.go C.E x)) s2 ks B s3 from hrun).bind
  have h3 : rc.version ∈ Prg.Act.tracked B1 := by
    unfold Run at r1
    rw [vOwnKeys_eq hx] at r1
    unfold pownKeys at r1
    simp only [b1, M.bind_eq, M.bind, M.getS, k4.trans hi.untrack, hov, Bool.false_eq_true, or_self, ite_false, Prg.bind, Prg.exec] at r1
    have := congrArg (fun q => q.2.1) r1
    simp only at this
    rw [← this, b2]
    simp [Prg.Act.tracked]
  rw [← T.acts, hA]
  exact tracked_mid (by rw [tracked_append]; exact List.mem_append_left _ h3)

/-! ### [[Deps]] -/

/-- **A reaction that takes a snapshot of a state proxy depends on every property that it copies** (req state.snapshot.tracking). The function of the effect `e` evaluates `$state.snapshot(v)` and then does anything (`f`). Every source that the snapshot read with a Get
  (`copied_tracked`, `keys_tracked`) is in [[Deps]] of the effect after the run (sec-updatereaction), and the proxy `i` still has the source for the key `k`. -/
theorem snapshot_depends {g : Graph (SV P)} (hv : g.variant = .spec) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) {ign : List String} {e : Nat} {kd : RK} {f : XJ P → M P Unit} (hf : ∀ a, Ev StaysAt (f a))
    (hge : g.eff e = react kd (M.bind (snapshotCall C ign v) f)) {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h) (hrun : Run g.srcEquals (snapshotCall C ign v) ⟨startRun kd h, st.src.val⟩ r A s') {i n : Nat} {k : PKey} {rc : PR P}
    (hr : prxAt s'.h i = some rc) (hs : srcOf rc.sources k = some n) (ht : n ∈ Prg.Act.tracked A) : Reader (runEff g e st) e i (some k) n := by
  have hd := react_run_deps g hv e kd _ hge st h hm
  have hmem := runEff_mem hc hge hm
  unfold Run at hrun
  rw [Pkg04State06.bind_ok hrun] at hd hmem
  simp only [tracked_append] at hd
  have hst : Stays s'.h (((f r s'.h).exec g.srcEquals s'.σ).1.mem) := Prg.All.exec g.srcEquals s'.σ _ (hf r s'.h)
  obtain ⟨r', c1, c2⟩ := srcAt_stays (q := some k) hst hr hs
  exact ⟨by rw [hd]; exact Pkg04State06.mem_map_sigs (List.mem_append_left _ ht), _, r', hmem, c1, c2⟩

/-- **The whole statement for one property** (req state.snapshot.tracking): an effect whose function takes a snapshot of `v`; `x` is a state proxy that the snapshot met (`Cp`, for example `v` itself), that this run did not create; the copy of `x`
  has the property `k`. After the run the effect depends on the source of `x[k]`, or the property is an accessor, non-writable or inherited. -/
theorem effect_depends (hK : Keeps C.E) {g : Graph (SV P)} (hv : g.variant = .spec) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) {ign : List String} {e : Nat} {kd : RK} {f : XJ P → M P Unit} (hf : ∀ a, Ev StaysAt (f a))
    (hge : g.eff e = react kd (M.bind (snapshotCall C ign v) f)) {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h) (hsrc : ∀ i r, prxAt h i = some r → ∀ ks ∈ r.sources, ks.2 < h.nsrc)
    (T : Taken C g.srcEquals (C.E.dev && !(ign.contains uncloneable)) v ⟨startRun kd h, st.src.val⟩ r A s' W c) (hrun : Run g.srcEquals (snapshotCall C ign v) ⟨startRun kd h, st.src.val⟩ r A s')
    {x y : XJ P} {i : Nat} (hx : proxyOf C.E x = some i) (hbase : C.K.base x = .prx i) {rc : PR P} (hr : prxAt W.s1.h i = some rc) (hb : rc.born ≠ h.run + 1) (hcp : Cp C g.srcEquals W x y)
    (hcls : Is C g.srcEquals W x .plain ∨ Is C g.srcEquals W x .array) {t len : Nat} {arr : Bool} {ps : List (PKey × XJ P)} (hy : y = .ho t) (ho : s'.h.objs[t]? = some (.ord arr ps len)) {k : PKey} (hk : k ∈ ps.map (·.1)) :
    (∃ n, Reader (runEff g e st) e i (some k) n) ∨ During C g.srcEquals W (fun h => ∃ r0, prxAt h i = some r0 ∧ r0.target = rc.target ∧ ¬ Sourced C.E h r0 k) := by
  have hr' : prxAt s'.h i = some rc := by rw [T.mem]; exact hr
  have key : Tracked C g.srcEquals W A i rc k := by
    rcases hcls with h1 | h1
    · obtain ⟨t', ps', e1, e2, e3⟩ := (copied_tracked hK T (InRun.start hsrc kd) hx hbase hr hb hcp).1 h1
      rw [hy] at e1; cases e1; rw [ho] at e2; cases e2; exact e3 k hk
    · obtain ⟨t', ps', _, e1, e2, _, e3⟩ := (copied_tracked hK T (InRun.start hsrc kd) hx hbase hr hb hcp).2 h1
      rw [hy] at e1; cases e1; rw [ho] at e2; cases e2; exact e3 k hk
  exact key.imp (fun ⟨n, h1, h2⟩ => ⟨n, snapshot_depends hv hc hf hge hm hrun hr' h1 h2⟩) id

end SvelteReactivity.Pkg04State11
