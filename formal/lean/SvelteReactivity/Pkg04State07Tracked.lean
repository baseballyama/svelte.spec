/-
  Annex D.1, package 04-state-07: what a reaction reads of a nested state proxy, and the prototype of state proxies.

  * `nested_read`, `nested_depends` (req state.proxy.get-deep-tracked): a reaction that did not create the outer proxy and
    reads the nested one for the first time does not own the sources of the nested proxy, and depends on what it reads of it.
    `nested_push_reruns`: `p.a.push(4)` then schedules it.
  * `proto_kept` (req state.proxy.prototype): the prototype and IsArray of a state proxy are those of its target, for as long as the
    program runs.
  * `prototype_fixed` (req state.proxy.prototype-fixed).

  Clause references: sec-stateproxyget, sec-createstateproxy, sec-createpropertysource, sec-reactivity-owned-sources,
  sec-updatereaction, sec-stateproxysetprototypeof.
-/
import SvelteReactivity.Pkg04State07Distinct

namespace SvelteReactivity.Pkg04State07

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.Pkg04State06 (Prm Ev EnvStays EnvSrc StaysAt prm_stays prm_src bind_ok SrcInv Gets mono_gets mono_changes prop_read Sourced isTracked Lengths Done)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {K : Heap P} {eq : Nat → SV P → SV P → Bool}

/-! ### Nested reads in a reaction -/

/-- **The first read of a nested object in a run of a reaction** (req state.proxy.get-deep-tracked). `h` is the memory in a run of a reaction
  (`hrx`, `hrun`) outside `untrack`, `i` a state proxy that this run did not create (`hb`), and `k` a data property whose value `x` is a plain object
  or array that nothing has read. The read gives a new state proxy `n` none of whose sources the run owns, and whose record says that no run
  created it. So the read of every property `k'` of `n` that has a source is a Get of that source: a dependency. -/
theorem nested_read (hE : EnvOk E) (hT : E.T = K.toT) (hKo : K.Ok) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ)
    (hi : SrcInv h) (hu : h.untrack = false) (hrx : h.rx.isSome = true) (hrun : h.run ≠ 0) {r : PR P} (hr : prxAt h i = some r) (hb : r.born ≠ h.run) {k : PKey}
    (hs : srcOf r.sources k = none) {x : XJ P} {e c : Bool} (hx : tGop E h.objs r.target k = some (.data x true e c)) (hp : Proxyable K h x) :
    ∃ n h1 B r1, (vGet E o k h).exec eq σ = (.ok (.prx n) h1, B, σ) ∧ prxAt h n = none ∧ prxAt h1 n = some r1 ∧ r1.target = x ∧ r1.isArray = K.isArray h x ∧ r1.born = 0 ∧
      (r1.isArray = true → ∃ s, srcOf r1.sources .length = some s) ∧ h1.objs = h.objs ∧ (∀ k' s, (k', s) ∈ r1.sources → s ∉ h1.owned) ∧
      ∀ k', Sourced E h1 r1 k' → ∃ s r2 h2, prxAt h2 n = some r2 ∧ srcOf r2.sources k' = some s ∧
        ((vGet E (.prx n) k' h1).exec eq σ).1 = .ok (val h2 σ s) h2 ∧ ((vGet E (.prx n) k' h1).exec eq σ).2.2 = σ ∧ Gets eq s (vGet E (.prx n) k' h1) σ := by
  obtain ⟨h1, B, r1, e1, e2, e3, e4, e5, e6, e7, _⟩ := get_deep (eq := eq) hE hT hKo ho hk hr hs hx hp
  have hbn : r1.born = 0 := by rw [e6]; simp [ownAs, hb]
  have a1 := Prg.All.exec eq σ _ ((prm_src hE.src).vGet o k h hi)
  rw [e1] at a1
  obtain ⟨i1, _, s1⟩ := a1
  have hob : h1.objs = h.objs := by
    have hL : TLaws E.T := by rw [hT]; exact Heap.laws K
    obtain ⟨_, _, h1', _, _, _, _, g1, g2, _⟩ := get_holds hL ho hk.fresh hr hs hx eq
    rw [e1] at g2; cases g2; exact g1
  have hrx1 : h1.rx.isSome = true := by have := s1.rx; simp only [Res.mem] at this; rw [this]; exact hrx
  have hr1 : h1.run = h.run := s1.run
  have hb1 : r1.born ≠ h1.run := by rw [hbn, hr1]; exact Ne.symm hrun
  refine ⟨_, h1, B, r1, e1, e2, e3, e4, e5, hbn, e7, hob, fun k' s hs => i1.foreign hrx1 _ r1 e3 hb1 _ hs, fun k' hk' => ?_⟩
  have hu1 : h1.untrack = false := by have := s1.untrack; simp only [Res.mem] at this; rw [this]; exact hu
  exact prop_read hE.src i1 hu1 hrx1 e3 hb1 hk' σ

theorem srcInv_start {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) (k : RK) : SrcInv (startRun k h) :=
  ⟨fun _ hs => absurd hs List.not_mem_nil, fun i r hr ks hs => (hk.wf.srcs _ ((allSrcs_mem hr).2 ks hs)).2, fun _ _ _ _ _ _ _ => List.not_mem_nil⟩

theorem ok_start {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) (k : RK) : Ok E (startRun k h) σ :=
  ⟨⟨hk.wf.pos, hk.wf.prx, hk.wf.srcs, hk.wf.nodup⟩, ⟨hk.fresh.unset, hk.fresh.inits, fun _ h => absurd h List.not_mem_nil, hk.fresh.pos⟩⟩

/-- **A reaction depends on what it reads of a nested object, also at the first read** (req state.proxy.get-deep-tracked), on the machine. The
  function of the effect `e` reads `o.k.k'` and then does anything (`f`). The proxy `i` of `o` was created before the run (`hb`), and nothing has read `o.k`.
  After the run, [[Deps]] of the effect has the source of `k'` of the new proxy `n`. -/
theorem nested_depends (hE : EnvOk E) (hT : E.T = K.toT) (hKo : K.Ok) (g : Graph (SV P)) (hv : g.variant = .spec) {kd : RK} {ef : Nat} {o : XJ P} {k k' : PKey} {f : XJ P → M P Unit}
    (hge : g.eff ef = react kd (M.bind (vGet E o k) (fun v => M.bind (vGet E v k') f))) {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h) (hk : Ok E h st.src.val)
    {i : Nat} (ho : proxyOf E o = some i) {r : PR P} (hr : prxAt h i = some r) (hb : r.born ≤ h.run) (hs : srcOf r.sources k = none) {x : XJ P} {e c : Bool}
    (hx : tGop E h.objs r.target k = some (.data x true e c)) (hp : Proxyable K h x)
    (hk' : tHas E h.objs x k' = false ∨ tracked E h.objs x k' = true ∨ (K.isArray h x = true ∧ k' = .length)) :
    ∃ n s r2 h1 h2 B, prxAt h n = none ∧ (vGet E o k (startRun kd h)).exec g.srcEquals st.src.val = (.ok (.prx n) h1, B, st.src.val) ∧
      ((vGet E (.prx n) k' h1).exec g.srcEquals st.src.val).1 = .ok (val h2 st.src.val s) h2 ∧ prxAt h2 n = some r2 ∧ r2.target = x ∧ srcOf r2.sources k' = some s ∧
      Sig.src s ∈ sigs ((runEff g ef st).effDeps ef) := by
  have h1k := ok_start hk kd
  have hmo : StateExt.Mono E h (startRun kd h) := ⟨fun j r hr => ⟨r, hr, rfl, rfl, rfl, fun _ h => h⟩, fun j o ho => ⟨o, ho, rfl⟩, Nat.le_refl _⟩
  have hc : Proxyable K (startRun kd h) x := hp.mono hmo hKo
  obtain ⟨n, h1, B, r1, e1, e2, e3, e4, e5, _, e7, e8, _, e9⟩ := nested_read (eq := g.srcEquals) hE hT hKo ho h1k (srcInv_start hk kd) rfl rfl (Nat.succ_ne_zero _)
    (h := startRun kd h) (r := r) hr (Nat.ne_of_lt (Nat.lt_succ_of_le hb)) hs (x := x) hx hc
  have hsr : Sourced E h1 r1 k' := by
    unfold Pkg04State06.Sourced
    rw [e8, e4]
    rcases hk' with h2 | h2 | ⟨h2, rfl⟩
    · exact .inr (.inl h2)
    · exact .inr (.inr h2)
    · exact .inl (e7 (by rw [e5]; exact h2))
  obtain ⟨s, r2, h2, f1, f2, f3, f4, f5⟩ := e9 k' hsr
  have hk1 : Ok E h1 st.src.val := by
    have := h1k.op (eq := g.srcEquals) ((prm_good hE.good).vGet o k (startRun kd h)) ((prm_fresh hE.fresh).vGet o k (startRun kd h))
    rw [e1] at this; exact this
  have ht : r2.target = x := by
    have := (Prg.All.exec g.srcEquals st.src.val _ ((prm_good hE.good).vGet (.prx n) k' h1 hk1.wf)).2
    rw [f3] at this
    obtain ⟨r2', c1, c2, _⟩ := this.prx n r1 e3
    simp only [Res.mem] at c1
    rw [f1] at c1; cases c1; exact c2.trans e4
  refine ⟨n, s, r2, h1, h2, B, e2, e1, f3, f1, ht, f2, ?_⟩
  rw [react_run_deps g hv ef _ _ hge st h hm]
  exact Pkg04State06.mem_map_sigs ((mono_gets (eq := g.srcEquals) s).bindAfter e1 ((mono_gets s).bindFirst f5))

/-- **`o.k.push(v)` re-runs the reactions that depend on `o.k.length`** (req state.proxy.get-deep-tracked): in a memory in which the property `k` of the
  proxy `i` holds the array proxy `n`, a script or an event handler that pushes to it schedules every live effect that depends on the source of
  the `length` of `n`, which `nested_depends` puts into [[Deps]]. `m` is the length of the array; `hdone` says that `push` completes. -/
theorem nested_push_reruns (hE : EnvOk E) (hO : Lengths E.O) {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hEq : ∀ s v w, g.srcEquals s v w = svEq E.O v w)
    {st : St (SV P)} (hx : SReach g st) {h : H P} (hm : st.src.val cell = .mem h) {o : XJ P} {i n : Nat} {k : PKey} (ho : proxyOf E o = some i)
    (hh : Holds h st.src.val i k (.prx n)) {r : PR P} (hr : prxAt h n = some r) (ha : r.isArray = true) {s : Nat} (hl : srcOf r.sources .length = some s) (hs : s < h.nsrc)
    {m : Nat} (hm1 : m + 1 < 2 ^ 32) (hlen : Pkg04State05.cur h st.src.val s = .js (.prim (E.O.ofNat m))) {v : XJ P} (hdone : Done g.srcEquals st.src.val (pushVal E (.prx n) v (endRun h)))
    {e : Nat} (he : e < g.nEff) (hlv : st.live e = true) (hhd : e ∉ st.held) (hd : ∃ d ∈ st.effDeps e, d.sig = .src s) :
    e ∈ (topRun g (top (M.bind (vGet E o k) (fun a => M.bind (pushVal E a v) (fun _ => M.pure ())))) st).sched := by
  refine top_write_schedules hgr hrm hx hm _ s e he hlv hhd hd ?_
  have hh' : Holds (endRun h) st.src.val i k (.prx n) := hh
  obtain ⟨B, e1⟩ := hh'.read ho g.srcEquals
  exact (mono_changes (eq := g.srcEquals) s).bindAfter e1 ((mono_changes (eq := g.srcEquals) s).bindFirst
    (Pkg04State06.push_changes hE.stays hO hEq (ov := .prx n) rfl (h := endRun h) hr ha hl (.inl rfl) hs hm1 hlen hdone))

/-! ### Prototypes -/

/-- The target of a state proxy is no user Proxy around a state proxy. -/
theorem target_base (hT : E.T = K.toT) (hKo : K.Ok) {h : H P} (hw : WF E h) {i : Nat} {r : PR P} (hr : prxAt h i = some r) :
    (∀ j, K.base r.target ≠ .prx j) ∧ ∀ j, K.base r.target = .ho j → j < h.objs.length := by
  have hk := hw.prx i r hr
  cases ht : r.target with
  | ext a =>
    rw [ht] at hk
    simp only [kindOf, hT, Heap.toT, Option.some.injEq, Heap.kind] at hk
    cases hm : K.mark a with
    | no =>
      obtain ⟨b, hb⟩ := hKo.traps a hm
      simp only [Heap.base, hb]
      exact ⟨fun j h => (by cases h), fun j h => (by cases h)⟩
    | «at» j => rw [hm] at hk; cases hb : r.isArray <;> rw [hb] at hk <;> cases hk
    | yes => rw [hm] at hk; cases hb : r.isArray <;> rw [hb] at hk <;> cases hk
  | ho a =>
    refine ⟨fun j h => (by cases h), fun j hj => ?_⟩
    cases hj
    rw [ht] at hk
    by_cases hl : a < h.objs.length
    · exact hl
    · simp only [kindOf, List.getElem?_eq_none (Nat.le_of_not_lt hl)] at hk
      cases hb : r.isArray <;> rw [hb] at hk <;> cases hk
  | prx a => rw [ht] at hk; simp [kindOf] at hk
  | _ => exact ⟨fun j h => (by cases h), fun j h => (by cases h)⟩

/-- **A state proxy has the prototype of its target, and is an array if and only if its target is** (req state.proxy.prototype), in every memory that a
  program reaches, also through a user Proxy around it. The [[IsArray]] field of its record says the same. -/
theorem proto_target (hT : E.T = K.toT) (hKo : K.Ok) {h : H P} (hw : WF E h) {i : Nat} {r : PR P} (hr : prxAt h i = some r) {o : XJ P} (ho : K.base o = .prx i) :
    K.getProto h o = K.getProto h r.target ∧ K.isArray h o = K.isArray h r.target ∧ K.isArray h o = r.isArray := by
  obtain ⟨hb, _⟩ := target_base hT hKo hw hr
  have e1 : K.getProto h o = K.getProto h r.target := by
    unfold Heap.getProto
    rw [ho]
    simp only [hr]
  have e2 : K.isArray h o = K.isArray h r.target := by
    unfold Heap.isArray
    rw [ho]
    simp only [hr]
  refine ⟨e1, e2, e2.trans ?_⟩
  have hk := hw.prx i r hr
  cases ht : r.target with
  | ext a =>
    rw [ht] at hk hb
    simp only [kindOf, hT, Heap.toT, Option.some.injEq, Heap.kind] at hk
    cases hm : K.mark a with
    | no =>
      rw [(getProto_ext hKo hm h).2]
      simp only [hm] at hk
      cases h3 : K.call a <;> cases h4 : (K a).comp <;> cases h5 : Heap.proxyableProto (K.proto a) <;> cases h6 : K.isArr a <;> cases h7 : r.isArray <;>
        simp_all
    | «at» j => rw [hm] at hk; cases hb : r.isArray <;> rw [hb] at hk <;> cases hk
    | yes => rw [hm] at hk; cases hb : r.isArray <;> rw [hb] at hk <;> cases hk
  | ho a =>
    rw [ht] at hk
    simp only [kindOf] at hk
    simp only [Heap.isArray, Heap.base, Heap.arrO]
    cases hh : h.objs[a]? with
    | none => rw [hh] at hk; cases hb : r.isArray <;> rw [hb] at hk <;> cases hk
    | some ob =>
      rw [hh] at hk
      cases ob with
      | ord arr p l => cases arr <;> cases hb : r.isArray <;> rw [hb] at hk <;> first | rfl | cases hk
      | _ => cases hb : r.isArray <;> rw [hb] at hk <;> cases hk
  | _ => rw [ht] at hk; cases hb : r.isArray <;> rw [hb] at hk <;> cases hk

/-- **The prototype of `$state(v)`** (req state.proxy.prototype): the variable holds a state proxy whose prototype is that of `v`, and `Array.isArray` gives for it what
  it gives for `v`: after the declaration and after any operations that follow it. For an object `v` that is not an array but has the
  prototype %Array.prototype%, the state proxy is not an array. -/
theorem proto_kept (hE : EnvOk E) (hT : E.T = K.toT) (hKo : K.Ok) {v : XJ P} {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) (hp : Proxyable K h v) (as : List (Act P)) :
    ∃ s h1 n, stateVar E false v h = .ret (.ok s h1) ∧ val h1 σ s = .prx n ∧ prxAt h n = none ∧
      K.getProto (after E eq as h1 σ).1 (.prx n) = K.getProto h v ∧ K.isArray (after E eq as h1 σ).1 (.prx n) = K.isArray h v := by
  obtain ⟨s, h1, e1, _, _, _, _, a4, _, _, _, r, a6, a7, _⟩ := state_new hE hT hKo hk hp
  have hk1 := ok_state hE hk e1
  have hm : StateExt.Mono E h h1 := by have := (prm_good hE.good).stateVar false v h hk.wf; rw [e1] at this; exact this.2
  have hm2 : StateExt.Mono E h1 (after E eq as h1 σ).1 := runActs_mono hE as hk1
  have hk2 : Ok E (after E eq as h1 σ).1 (after E eq as h1 σ).2 := runActs_ok hE as hk1
  obtain ⟨r', c1, c2, _⟩ := hm2.prx _ r a6
  obtain ⟨d1, d2, _⟩ := proto_target hT hKo hk2.wf c1 (o := .prx _) rfl
  obtain ⟨b1, b2⟩ := target_base hT hKo hk1.wf a6
  have b3 : ∀ j, K.base r.target = .ho j → j < h.objs.length := by
    intro j hj
    by_cases hl : j < h.objs.length
    · exact hl
    · exfalso
      have := hp.proto
      rw [a7] at hj
      unfold Heap.getProto at this
      rw [hj] at this
      simp only [Heap.protoO, List.getElem?_eq_none (Nat.le_of_not_lt hl)] at this
      cases this
  obtain ⟨g1, g2⟩ := kept_proto (K := K) (StateExt.Mono.trans E hm hm2) b1 b3
  rw [c2, a7] at d1 d2
  rw [a7] at g1 g2
  exact ⟨s, h1, _, e1, a4, by simp [prxAt], d1.trans g1, d2.trans g2⟩

variable (J : Js P)

/-- **The prototype of a state proxy cannot be set** (req state.proxy.prototype-fixed): `Object.setPrototypeOf(o, v)` and `Reflect.setPrototypeOf(o, v)`, for a state
  proxy or a user Proxy around one, throw `state_prototype_fixed` for every object `v` and for null, also when `v` is the prototype that the
  proxy has; nothing is read, written or changed. -/
theorem prototype_fixed (reflect : Bool) {o : XJ P} {i : Nat} (ho : K.base o = .prx i) {v : XJ P} (hv : isObj v = true ∨ J.isNullV v = true) (h : H P) :
    setProtoOf K J reflect o v h = .ret (.err (.rt "state_prototype_fixed") h) := by
  have h1 : isObj o = true := by cases o <;> first | rfl | cases ho
  have h2 : (isObj v || J.isNullV v) = true := by rcases hv with hv | hv <;> simp [hv]
  unfold setProtoOf
  rw [h1, h2, ho]
  rfl

/-- The same for the statement of a program, whatever its expressions do first: the exception leaves the memory and the sources as the expressions left
  them. -/
theorem prototype_fixed_run (reflect : Bool) {eo ev : Ex P} {ρ : Bds P} {o v : XJ P} {i : Nat} {h h1 h2 : H P} {σ σ1 σ2 : Nat → SV P} {B1 B2 : List (Prg.Act (SV P))}
    (e1 : (evalE E K J ρ eo h).exec eq σ = (.ok o h1, B1, σ1)) (e2 : (evalE E K J ρ ev h1).exec eq σ1 = (.ok v h2, B2, σ2)) (ho : K.base o = .prx i)
    (hv : isObj v = true ∨ J.isNullV v = true) :
    (evalS E K J ρ (.setProto reflect eo ev) h).exec eq σ = (.err (.rt "state_prototype_fixed") h2, B1 ++ B2, σ2) := by
  unfold evalS
  rw [bind_ok e1, bind_ok e2]
  have : (M.bind (setProtoOf K J reflect o v) (fun _ => M.pure ρ) h2 : Prg (SV P) (Res P (Bds P))) = .ret (.err (.rt "state_prototype_fixed") h2) := by
    unfold M.bind; rw [prototype_fixed J reflect ho hv]; rfl
  simp only [this, Prg.exec, List.append_nil]

end SvelteReactivity.Pkg04State07
