/-
  Annex D.1, package 04-state-07: the first read through a state proxy after changes through another one (req state.proxy.distinct).

  `Pkg04State07Distinct` compares two reads of a path, one before and one after the changes. Here nothing has read the path before:

  * `RawPath`: a path of the target objects, without state proxies.
  * `unread_walk`: the first read of a path through a state proxy gives what the target objects have at its end, or a new state proxy for it.
  * `independent_unread`: also after any changes through another state proxy, whatever object the two were made for.
  * `distinct_unread`: for two `$state` declarations with one object.

  Clause references: sec-createstateproxy, sec-stateproxyget, sec-state-proxy-records.
-/
import SvelteReactivity.Pkg04State07Distinct

namespace SvelteReactivity.Pkg04State07

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.Pkg04State06 (bind_ok getVar_run)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {K : Heap P} {eq : Nat → SV P → SV P → Bool}

/-! ### Paths of the target objects -/

/-- The target objects lead from `x` along the keys to `z`: every key is a writable own data property, whose value is a plain object or array
  except at the end; at the end the key may also be absent (`miss`), or the `length` of an array (`len`). -/
inductive RawPath (E : Env P) (K : Heap P) (h : H P) : XJ P → List PKey → XJ P → Prop
  | prop {x y : XJ P} {k : PKey} {e c : Bool} : tGop E h.objs x k = some (.data y true e c) → RawPath E K h x [k] y
  | miss {x : XJ P} {k : PKey} : tHas E h.objs x k = false → RawPath E K h x [k] .undef
  | len {x y : XJ P} {k : PKey} {e c : Bool} : tGop E h.objs x k = some (.data y true e c) → Proxyable K h y → K.isArray h y = true →
      RawPath E K h x [k, .length] (.prim (E.O.ofNat (tLen E h.objs y)))
  | step {x y z : XJ P} {k k' : PKey} {ks : List PKey} {e c : Bool} : tGop E h.objs x k = some (.data y true e c) → Proxyable K h y →
      (k' ≠ .length ∨ K.isArray h y = false) → RawPath E K h y (k' :: ks) z → RawPath E K h x (k :: k' :: ks) z

/-- A read gave for `z` what CreateStateProxy gives for it: `z` itself, or a state proxy with the target `z` that did not exist in `h`. -/
def Conv (K : Heap P) (h h' : H P) (z w : XJ P) : Prop :=
  (¬ Proxyable K h z ∧ w = z) ∨ (Proxyable K h z ∧ ∃ n r, w = .prx n ∧ h.prx.length ≤ n ∧ prxAt h' n = some r ∧ r.target = z)

theorem Proxyable.base_ne (hKo : K.Ok) {h : H P} {v : XJ P} (hp : Proxyable K h v) : (∀ i, K.base v ≠ .prx i) ∧ ∀ i, K.base v = .ho i → i < h.objs.length := by
  refine ⟨fun i hb => ?_, fun i hb => ?_⟩
  · cases v with
    | prx j => exact absurd hp.mark (by simp [isStateP])
    | ext a =>
      obtain ⟨b, hb'⟩ := hKo.traps a ((mark_beq a).1 hp.mark)
      simp only [Heap.base] at hb; rw [hb'] at hb; cases hb
    | _ => cases hb
  · by_cases hl : i < h.objs.length
    · exact hl
    · exfalso
      have := hp.proto
      unfold Heap.getProto at this
      rw [hb] at this
      simp only [Heap.protoO, List.getElem?_eq_none (Nat.le_of_not_lt hl)] at this
      cases this

theorem Proxyable.objs (hKo : K.Ok) {h h' : H P} (ho : h'.objs = h.objs) {v : XJ P} (hp : Proxyable K h v) : Proxyable K h' v ∧ K.isArray h' v = K.isArray h v := by
  obtain ⟨hb, _⟩ := hp.base_ne hKo
  have e : K.getProto h' v = K.getProto h v ∧ K.isArray h' v = K.isArray h v := by
    unfold Heap.getProto Heap.isArray
    cases hv : K.base v with
    | prx i => exact absurd hv (hb i)
    | _ => simp only [ho, and_self]
  exact ⟨⟨hp.obj, hp.mark, hp.exports, hp.call, by rw [e.1]; exact hp.proto⟩, e.2⟩

theorem Conv.back (hKo : K.Ok) {h h1 h' : H P} (ho : h1.objs = h.objs) (hl : h.prx.length ≤ h1.prx.length) {z w : XJ P} (hc : Conv K h1 h' z w) : Conv K h h' z w := by
  rcases hc with ⟨h2, h3⟩ | ⟨h2, n, r, h3, h4, h5⟩
  · exact .inl ⟨fun hp => h2 (hp.objs hKo ho).1, h3⟩
  · exact .inr ⟨(h2.objs hKo ho.symm).1, n, r, h3, Nat.le_trans hl h4, h5⟩

/-- The objects of a path keep their properties while the program runs, as long as it does not write them. -/
theorem RawPath.mono (hKo : K.Ok) {h h' : H P} (hm : StateExt.Mono E h h') (ho : ∀ (i : Nat) (o : HObj P), h.objs[i]? = some o → h'.objs[i]? = some o) {x z : XJ P} {ks : List PKey}
    (hp : RawPath E K h x ks z) : (∀ a, x = .ho a → a < h.objs.length) → RawPath E K h' x ks z := by
  have same : ∀ {x : XJ P}, (∀ a, x = .ho a → a < h.objs.length) → ∀ k, tGop E h'.objs x k = tGop E h.objs x k ∧ tHas E h'.objs x k = tHas E h.objs x k := by
    intro x hx k
    cases x with
    | ho a =>
      have e : h'.objs[a]? = h.objs[a]? := by rw [List.getElem?_eq_getElem (hx a rfl)]; exact ho a _ (List.getElem?_eq_getElem (hx a rfl))
      have h1 : tGop E h'.objs (.ho a) k = tGop E h.objs (.ho a) k := by simp only [tGop, e]
      exact ⟨h1, by simp only [tHas, h1, hoProto, e]⟩
    | _ => exact ⟨rfl, rfl⟩
  have alloc : ∀ {y : XJ P}, Proxyable K h y → ∀ a, y = .ho a → a < h.objs.length := fun hy a ha => (hy.base_ne hKo).2 a (by rw [ha]; rfl)
  have arr : ∀ {y : XJ P}, Proxyable K h y → K.isArray h' y = K.isArray h y := fun hy => (kept_proto hm (hy.base_ne hKo).1 (hy.base_ne hKo).2).2
  induction hp with
  | prop h1 => exact fun hx => .prop (by rw [(same hx _).1]; exact h1)
  | miss h1 => exact fun hx => .miss (by rw [(same hx _).2]; exact h1)
  | @len x y k e c h1 h2 h3 =>
    intro hx
    have e : tLen E h'.objs y = tLen E h.objs y := by unfold tLen; rw [(same (alloc h2) _).1]
    rw [← e]
    exact .len (by rw [(same hx _).1]; exact h1) (h2.mono hm hKo) (by rw [arr h2]; exact h3)
  | step h1 h2 h3 _ ih => exact fun hx => .step (by rw [(same hx _).1]; exact h1) (h2.mono hm hKo) (by rw [arr h2]; exact h3) (ih (alloc h2))

/-! ### The first read of a path -/

/-- The `length` of a new array proxy is that of its target (step 7.a of sec-createstateproxy). -/
theorem made_length (hT : E.T = K.toT) (hKo : K.Ok) (own : Bool) {v : XJ P} {h h' : H P} {σ : Nat → SV P} {w : XJ P} (hf : Fresh h σ) (hp : Proxyable K h v)
    (ha : K.isArray h v = true) (he : proxifyO E own v h = .ret (.ok w h')) : val h' σ (h.nsrc + 1) = .prim (E.O.ofNat (tLen E h.objs v)) := by
  rw [proxifyO_steps hT hKo] at he
  have h4 : ¬ (callable K v = true ∨ Heap.proxyableProto (K.getProto h v) = false) := by
    rw [hp.call, hp.proto]; simp
  unfold createSP at he
  simp only [hp.obj, hp.mark, hp.exports, h4, Bool.true_eq_false, Bool.false_eq_true, ite_false, ha] at he
  simp only [mkProxyO, M.bind_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, ite_true] at he
  cases he
  unfold val cur M.resolve
  rw [hf.unset _ (Nat.le_succ _)]
  have key : ∀ (l : List (Nat × SV P)) (v : SV P), (∀ q ∈ l, q.1 < h.nsrc + 1) → M.initOf (l ++ [(h.nsrc + 1, v)]) (h.nsrc + 1) = v := by
    intro l v
    induction l with
    | nil => intro _; simp [M.initOf]
    | cons a l ih =>
      intro hl
      simp only [List.cons_append, M.initOf]
      rw [ite_eq_right (Nat.ne_of_lt (hl a (.head _)))]
      exact ih (fun q hq => hl q (.tail _ hq))
  simp only
  rw [key]
  · rfl
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact Nat.lt_succ_of_lt (hf.inits q hq)
    · cases List.mem_singleton.1 hq; exact Nat.lt_succ_self _

/-- The first read of an absent property (steps 4.b and 5.b of sec-stateproxyget). -/
theorem get_absent {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {h : H P} {σ : Nat → SV P} (hf : Fresh h σ) {r : PR P} (hr : prxAt h i = some r) {k : PKey}
    (hs : srcOf r.sources k = none) (hx : tHas E h.objs r.target k = false) (eq : Nat → SV P → SV P → Bool) :
    ∃ h' B, (vGet E o k h).exec eq σ = (.ok .undef h', B, σ) := by
  obtain ⟨h', e5, _, h6, _⟩ := createProp_val (k := k) (v := .missing) hr hf
  have hp : vGet E o k h = M.bind (M.getS h.nsrc) (fun v => M.pure (decode v)) h' := by
    unfold vGet
    rw [ho]
    simp only [pget, hr, hs, hx, Bool.not_false, Bool.true_or, ite_true, initial, Bool.false_eq_true, ite_false]
    show M.bind (createProp i k .missing) _ h = _
    simp only [M.bind, e5, Prg.bind]
  obtain ⟨a1, a2, _⟩ := getVar_run (eq := eq) h' σ h.nsrc
  refine ⟨h', ((getVar h.nsrc h').exec eq σ).2.1, ?_⟩
  rw [hp]
  refine Prod.ext (a1.trans ?_) (Prod.ext rfl a2)
  unfold val; rw [h6]; rfl

/-- The first read of a data property whose value is a plain object or array gives a state proxy that has no sources, except for the `length` of an
  array, which holds the length of the target. -/
theorem get_first (hE : EnvOk E) (hT : E.T = K.toT) (hKo : K.Ok) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ)
    {r : PR P} (hr : prxAt h i = some r) {k : PKey} (hs : srcOf r.sources k = none) {y : XJ P} {e c : Bool}
    (hx : tGop E h.objs r.target k = some (.data y true e c)) (hp : Proxyable K h y) (eq : Nat → SV P → SV P → Bool) :
    ∃ h' B r', (vGet E o k h).exec eq σ = (.ok (.prx h.prx.length) h', B, σ) ∧ Ok E h' σ ∧ h'.objs = h.objs ∧ h.prx.length ≤ h'.prx.length ∧
      prxAt h' h.prx.length = some r' ∧ r'.target = y ∧ (∀ k', (k' ≠ .length ∨ K.isArray h y = false) → srcOf r'.sources k' = none) ∧
      (K.isArray h y = true → ∃ s, srcOf r'.sources .length = some s ∧ val h' σ s = .prim (E.O.ofNat (tLen E h.objs y))) := by
  have hL : TLaws E.T := by rw [hT]; exact Heap.laws K
  obtain ⟨pv, h1, h', B, e1, e2, e3, e4, e5, ⟨_, e6⟩, _⟩ := get_holds hL ho hk.fresh hr hs hx eq
  obtain ⟨h1', r', e7, m⟩ := made hT hKo (ownAs h r.born) hp
  rw [e1] at e7; cases e7
  have hk' : Ok E h' σ := by
    have := hk.op (eq := eq) ((prm_good hE.good).vGet o k h) ((prm_fresh hE.fresh).vGet o k h)
    rw [e5] at this; exact this
  refine ⟨h', B, r', e5, hk', e4, by rw [e3, m.prx]; simp, e2 _ r' (Nat.ne_of_gt (prxAt_lt hr)) (by simp [prxAt, m.prx]), m.target, fun k' hk' => ?_, fun ha => ?_⟩
  · rw [m.sources, m.isArray]
    rcases hk' with hk' | hk'
    · split
      · simp [srcOf, Ne.symm hk']
      · rfl
    · rw [hk']; rfl
  · have ha' : r'.isArray = true := by rw [m.isArray]; exact ha
    refine ⟨h.nsrc + 1, by rw [m.sources, ha']; rfl, ?_⟩
    rw [e6 _ (by rw [m.nsrc, ha']; exact Nat.lt_succ_self _)]
    exact made_length hT hKo _ hk.fresh hp ha e1

/-- **The first read of a path** gives what the target objects have at its end, or a new state proxy for it. `hs`: nothing has read or written the first property
  through the proxy. -/
theorem unread_walk (hE : EnvOk E) (hT : E.T = K.toT) (hKo : K.Ok) {h0 : H P} {x z : XJ P} {ks : List PKey} (hp : RawPath E K h0 x ks z) :
    ∀ {h : H P} {σ : Nat → SV P} {o : XJ P} {i : Nat} {r : PR P}, h.objs = h0.objs → proxyOf E o = some i → Ok E h σ → prxAt h i = some r → r.target = x →
      (∀ k, ks.head? = some k → srcOf r.sources k = none) → ∃ w h' B, (walk E ks o h).exec eq σ = (.ok w h', B, σ) ∧ Conv K h h' z w := by
  have hL : TLaws E.T := by rw [hT]; exact Heap.laws K
  induction hp with
  | @prop x y k e c h1 =>
    intro h σ o i r hob ho hk hr ht hs
    have hx : tGop E h.objs r.target k = some (.data y true e c) := by rw [hob, ht]; exact h1
    by_cases hy : Proxyable K h y
    · obtain ⟨h', B, r', a1, _, _, _, a2, a3, _⟩ := get_first hE hT hKo ho hk hr (hs k rfl) hx hy eq
      exact ⟨_, h', _, by unfold walk; rw [bind_ok a1]; rfl, .inr ⟨hy, _, r', rfl, Nat.le_refl _, a2, a3⟩⟩
    · obtain ⟨pv, h1', h', B, e1, _, _, _, e5, _⟩ := get_holds hL ho hk.fresh hr (hs k rfl) hx eq
      rw [(kept_iff hT hKo _ y h).2 hy] at e1; cases e1
      exact ⟨_, h', _, by unfold walk; rw [bind_ok e5]; rfl, .inl ⟨hy, rfl⟩⟩
  | @miss x k h1 =>
    intro h σ o i r hob ho hk hr ht hs
    obtain ⟨h', B, e⟩ := get_absent ho hk.fresh hr (hs k rfl) (by rw [hob, ht]; exact h1) eq
    exact ⟨_, h', _, by unfold walk; rw [bind_ok e]; rfl, .inl ⟨fun hy => absurd hy.obj (by simp [isObj]), rfl⟩⟩
  | @len x y k e c h1 h2 h3 =>
    intro h σ o i r hob ho hk hr ht hs
    obtain ⟨hy, ha⟩ := h2.objs hKo hob
    obtain ⟨h', B, r', a1, _, _, _, a2, a3, _, a4⟩ := get_first hE hT hKo ho hk hr (hs k rfl) (y := y) (e := e) (c := c) (by rw [hob, ht]; exact h1) hy eq
    obtain ⟨s, b1, b2⟩ := a4 (ha.trans h3)
    obtain ⟨B2, b3⟩ := Pkg04State06.vGet_source (E := E) (eq := eq) σ (ov := .prx h.prx.length) rfl a2 b1
    refine ⟨_, h', _, by unfold walk; rw [bind_ok a1]; unfold walk; rw [bind_ok b3]; rfl, .inl ⟨fun hy => absurd hy.obj (by simp [isObj]), ?_⟩⟩
    rw [b2, hob]
  | @step x y z k k' ks e c h1 h2 h3 _ ih =>
    intro h σ o i r hob ho hk hr ht hs
    obtain ⟨hy, ha⟩ := h2.objs hKo hob
    obtain ⟨h', B, r', a1, a5, a6, a7, a2, a3, a4, _⟩ := get_first hE hT hKo ho hk hr (hs k rfl) (y := y) (e := e) (c := c) (by rw [hob, ht]; exact h1) hy eq
    obtain ⟨w, h2', B2, b1, b2⟩ := ih (h := h') (σ := σ) (o := .prx h.prx.length) (a6.trans hob) rfl a5 a2 a3 (fun k'' hk'' => by
      cases hk''; exact a4 _ (by rw [ha]; exact h3))
    exact ⟨w, h2', _, by unfold walk; rw [bind_ok a1, b1], b2.back hKo a6 a7⟩

/-! ### After changes through another proxy -/

/-- **The changes made through one proxy are not observed by the first read through the other** (req state.proxy.distinct). `a` and `b` are two state proxies through
  which nothing has been read yet. The program may read a path through `b` (`Reads`, also the empty path), then performs any statements on paths that
  start at `a`, and then reads a path through `b` whose first property nothing has read (`hs`). The read gives what the target objects of `b` had
  at the end of the path before the statements (`RawPath`): the value, `undefined` for an absent property, the length of an array, or a new state
  proxy for the object. -/
theorem independent_unread (hE : EnvOk E) (hF : Plain E) (hT : E.T = K.toT) (hKo : K.Ok) {a b : Nat} (hab : a ≠ b) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ)
    (hc : Clean E h.objs) (ha : a < h.prx.length) (hb : b < h.prx.length) (hba : Blank E h σ a) (hbb : Blank E h σ b) {ks : List PKey} {w : XJ P} {h1 : H P}
    (hr : Reads E eq σ h (.prx b) ks w h1) {as : List (PAct P)} (hv : ∀ x ∈ as, proxyOf E x.value = none) {r : PR P} (hr1 : prxAt h1 b = some r)
    {k : PKey} {ks' : List PKey} {z : XJ P} (hs : srcOf r.sources k = none) (hp : RawPath E K h1 r.target (k :: ks') z) :
    let q := (runP E (.prx a) as h1).exec eq σ
    ∃ v h' B, (walk E (k :: ks') (.prx b) q.1.mem).exec eq q.2.2 = (.ok v h', B, q.2.2) ∧ Conv K q.1.mem h' z v := by
  intro q
  have hL : TLaws E.T := by rw [hT]; exact Heap.laws K
  obtain ⟨hk1, hR⟩ := other_ran hE hF hL hab hk hc ha hb hba hbb hr hv
  have hb1 := prxAt_lt hr1
  have hrq : prxAt q.1.mem b = some r := hR.grow.other b r hr1 (fun hh => hh.elim (Ne.symm hab) (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hb1 h)))
  have ho : ∀ i o, h1.objs[i]? = some o → q.1.mem.objs[i]? = some o := fun i o hi => hR.grow.objs i o hi (fun h => h)
  have hm : StateExt.Mono E h1 q.1.mem := ⟨fun j r hj => by
      obtain ⟨r', c1, c2, c3, c4, _, _, c7⟩ := hR.grow.keep j r hj
      exact ⟨r', c1, c2, c4, c3, fun ks hks => c7 _ _ hks⟩,
    fun j o hj => ⟨o, ho j o hj, by simp only [kindOf, hj, ho j o hj]⟩, hR.grow.nsrc⟩
  have hal : ∀ a, r.target = .ho a → a < h1.objs.length := fun a hh => by
    have := hk1.wf.prx b r hr1
    rw [hh] at this
    by_cases hl : a < h1.objs.length
    · exact hl
    · simp only [kindOf, List.getElem?_eq_none (Nat.le_of_not_lt hl)] at this
      cases hi : r.isArray <;> rw [hi] at this <;> cases this
  exact unread_walk (eq := eq) hE hT hKo (hp.mono hKo hm ho hal) rfl rfl hR.inside.ok hrq rfl (fun k' hk' => by cases hk'; exact hs)

/-- **Two `$state` declarations with one object, of which only one is written** (req state.proxy.distinct): `let p = $state(v), q = $state(v)`, then any statements
  through the one, and then the first read of any path through the other: it gives what the object `v` has there. -/
theorem distinct_unread (hE : EnvOk E) (hF : Plain E) (hT : E.T = K.toT) (hKo : K.Ok) {v : XJ P} {h : H P} {σ : Nat → SV P} (hk : Ok E h σ)
    (hc : Clean E h.objs) (hp : Proxyable K h v) :
    ∃ a b s s' h1 h2, a ≠ b ∧ s ≠ s' ∧ stateVar E false v h = .ret (.ok s h1) ∧ stateVar E false v h1 = .ret (.ok s' h2) ∧
      val h2 σ s = .prx a ∧ val h2 σ s' = .prx b ∧
      ∀ p q, (p = a ∧ q = b ∨ p = b ∧ q = a) → ∀ k ks z, (k ≠ .length ∨ K.isArray h v = false) → RawPath E K h2 v (k :: ks) z →
        ∀ as : List (PAct P), (∀ x ∈ as, proxyOf E x.value = none) →
          let c := (runP E (.prx p) as h2).exec eq σ
          ∃ w h' B, (walk E (k :: ks) (.prx q) c.1.mem).exec eq c.2.2 = (.ok w h', B, c.2.2) ∧ Conv K c.1.mem h' z w := by
  obtain ⟨s, h1, e1, a1, _, a2, a3, a4, a5, _, _, ra, r1, r2, _, r3, _⟩ := state_new hE hT hKo hk hp
  have hk1 := ok_state hE hk e1
  have hm : StateExt.Mono E h h1 := by have := (prm_good hE.good).stateVar false v h hk.wf; rw [e1] at this; exact this.2
  obtain ⟨hp1, hia⟩ := hp.objs hKo a3
  obtain ⟨s', h2, e2, b1, b0, b2, b3, b4, b5, b6, b7, rb, q1, q2, _, q3, q4⟩ := state_new hE hT hKo hk1 hp1
  have hk2 := ok_state hE hk1 e2
  have hne : h.prx.length ≠ h1.prx.length := by rw [a2]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
  have hl1 : h.prx.length < h1.prx.length := by rw [a2]; exact Nat.lt_succ_self _
  have hla : h.prx.length < h2.prx.length := by rw [b2, a2]; omega
  have hlb : h1.prx.length < h2.prx.length := by rw [b2]; omega
  have hba := b6 h.prx.length hl1 a5
  have hc2 : Clean E h2.objs := by rw [b3, a3]; exact hc
  have ra2 : prxAt h2 h.prx.length = some ra := by rw [q4 _ hl1]; exact r1
  refine ⟨_, _, s, s', h1, h2, hne, Nat.ne_of_lt (Nat.lt_of_lt_of_le a1 b0), e1, e2, (b7 s a1).trans a4, b4, fun p q hpq k ks z hkl hz as hv => ?_⟩
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact independent_unread hE hF hT hKo hne hk2 hc2 hla hlb hba b5 (.nil _ _) hv q1 (q3 k (by rw [hia]; exact hkl)) (by rw [q2]; exact hz)
  · exact independent_unread hE hF hT hKo (Ne.symm hne) hk2 hc2 hlb hla b5 hba (.nil _ _) hv ra2 (r3 k hkl) (by rw [r2]; exact hz)

end SvelteReactivity.Pkg04State07
