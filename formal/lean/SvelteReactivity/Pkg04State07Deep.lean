/-
  Annex D.1, package 04-state-07: nested state proxies.

  * `get_deep` (req state.proxy.get-deep): the first read of a property whose value is a plain object or array gives a new state
    proxy for it, and every later read gives the same proxy, until an operation assigns the property.
    `get_deep_assigned`: the same for an object that the program has assigned.
  * `shared_initial` (req state.proxy.shared-initial): two properties that refer to one object give two proxies.
  * `links_run`, `cycle` (req state.proxy.cycle): after any assignments of proxies to properties of proxies, a walk along these
    links, of any length and through any cycle, returns the same proxies.

  Clause references: sec-stateproxyget, sec-stateproxyset, sec-createstateproxy, sec-createpropertysource.
-/
import SvelteReactivity.Pkg04State07State

namespace SvelteReactivity.Pkg04State07

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.Pkg04State06 (Prm Ev EnvStays EnvSrc StaysAt prm_stays prm_src bind_ok)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {K : Heap P} {eq : Nat → SV P → SV P → Bool}

/-- The memory and the values after a sequence of operations. -/
def after (E : Env P) (eq : Nat → SV P → SV P → Bool) (as : List (Act P)) (h : H P) (σ : Nat → SV P) : H P × (Nat → SV P) :=
  (((runActs E as h).exec eq σ).1.mem, ((runActs E as h).exec eq σ).2.2)

/-- No operation of the sequence assigns the property `k` of the proxy `i`: none assigns it, deletes it, or changes it as an index of an
  array through `length` or `push` (`touches`). An operation may read every property, also this one, may write every other
  property of every proxy, assign every variable, and start and end runs of reactions. -/
def Avoids (E : Env P) (as : List (Act P)) (h : H P) (i : Nat) (k : PKey) : Prop :=
  ∀ s, SrcAt h i k s → ∀ a ∈ as, (∃ o k', a = .get o k') ∨ a.Within E (but i k s)

theorem holds_run (hE : EnvOk E) {i : Nat} {k : PKey} {v : XJ P} {s : Nat} : ∀ (as : List (Act P)) {h : H P} {σ : Nat → SV P}, Ok E h σ → SrcAt h i k s → val h σ s = v →
    (∀ a ∈ as, (∃ o k', a = .get o k') ∨ a.Within E (but i k s)) → SrcAt (after E eq as h σ).1 i k s ∧ val (after E eq as h σ).1 (after E eq as h σ).2 s = v
  | [], _, _, _, h1, h2, _ => ⟨h1, h2⟩
  | a :: as, h, σ, hk, h1, h2, ha => by
    have hstep : SrcAt ((a.run E h).exec eq σ).1.mem i k s ∧ val ((a.run E h).exec eq σ).1.mem ((a.run E h).exec eq σ).2.2 s = v := by
      by_cases hw : a.Within E (but i k s)
      · exact Holds.foot hk.wf h1 h2 (Act.foot hE.foot (fun _ => trivial) hw h)
      · obtain ⟨o, k', rfl⟩ := (ha a (.head _)).resolve_right hw
        have hd : proxyOf E o = some i ∧ k' = k := Classical.byContradiction fun hn => hw (fun j hj hh => hn ⟨by rw [hj, hh.1], hh.2⟩)
        obtain ⟨ho, rfl⟩ := hd
        have hh : Holds h σ i k' v := ⟨s, h1, h2⟩
        obtain ⟨B, e⟩ := hh.read ho eq
        obtain ⟨e1, e2⟩ : (((Act.get o k' : Act P).run E h).exec eq σ).1.mem = ((vGet E o k' h).exec eq σ).1.mem ∧
          (((Act.get o k' : Act P).run E h).exec eq σ).2.2 = ((vGet E o k' h).exec eq σ).2.2 := attempt_exec (eq := eq) _ σ
        rw [e1, e2, e]; exact ⟨h1, h2⟩
    unfold after
    rw [(runActs_cons a as h σ).1, (runActs_cons a as h σ).2]
    exact holds_run hE as (act_ok hE a hk) hstep.1 hstep.2 (fun b hb => ha b (.tail _ hb))

/-- A property that holds a value gives it at every later read, as long as no operation touches the property. -/
theorem holds_after (hE : EnvOk E) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat} {k : PKey} {v : XJ P} (hv : Holds h σ i k v)
    {as : List (Act P)} (ha : Avoids E as h i k) : Holds (after E eq as h σ).1 (after E eq as h σ).2 i k v := by
  obtain ⟨s, h1, h2⟩ := hv
  obtain ⟨h3, h4⟩ := holds_run hE as hk h1 h2 (ha s h1)
  exact ⟨s, h3, h4⟩

/-- **Deep reads** (req state.proxy.get-deep). The state proxy `i` (reached through `o`: the proxy or a user Proxy around it) has a
  target whose data property `k` has the value `x`, a plain object or array that may be proxied, and nothing has read or written
  the property yet. The read returns a state proxy that did not exist, whose target is `x`, and after any operations that do not
  touch the property (`Avoids`), in whichever reactions, a read returns the same state proxy and does nothing else. -/
theorem get_deep (hE : EnvOk E) (hT : E.T = K.toT) (hKo : K.Ok) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ)
    {r : PR P} (hr : prxAt h i = some r) {k : PKey} (hs : srcOf r.sources k = none) {x : XJ P} {e c : Bool}
    (hx : tGop E h.objs r.target k = some (.data x true e c)) (hp : Proxyable K h x) :
    ∃ h' B r', (vGet E o k h).exec eq σ = (.ok (.prx h.prx.length) h', B, σ) ∧
      prxAt h h.prx.length = none ∧ prxAt h' h.prx.length = some r' ∧ r'.target = x ∧ r'.isArray = K.isArray h x ∧ r'.born = (if ownAs h r.born then h.run else 0) ∧
      (r'.isArray = true → ∃ s, srcOf r'.sources .length = some s) ∧
      ∀ as, Avoids E as h' i k → ∃ B', (vGet E o k (after E eq as h' σ).1).exec eq (after E eq as h' σ).2 =
        (.ok (.prx h.prx.length) (after E eq as h' σ).1, B', (after E eq as h' σ).2) := by
  have hL : TLaws E.T := by rw [hT]; exact Heap.laws K
  obtain ⟨pv, h1, h', B, e1, e2, e3, e4, e5, _, hh⟩ := get_holds hL ho hk.fresh hr hs hx eq
  obtain ⟨h1', r', e6, m⟩ := made hT hKo (ownAs h r.born) hp
  rw [e1] at e6; cases e6
  have hne : prxAt h h.prx.length = none := by simp [prxAt]
  have hlt := prxAt_lt hr
  have h1r : prxAt h1 h.prx.length = some r' := by simp [prxAt, m.prx]
  have hk' : Ok E h' σ := by
    have := hk.op (eq := eq) ((prm_good hE.good).vGet o k h) ((prm_fresh hE.fresh).vGet o k h)
    rw [e5] at this; exact this
  exact ⟨h', B, r', e5, hne, e2 _ r' (Nat.ne_of_gt hlt) h1r, m.target, m.isArray, m.born, fun ha => ⟨h.nsrc + 1, by rw [m.sources, ha]; rfl⟩, fun as ha => (holds_after hE hk' hh ha).read ho eq⟩

/-- **Two properties of the target that refer to one object give two proxies** (req state.proxy.shared-initial): the reads of `k1` and `k2`
  return `a` and `b`, which are different, both with the target `x`; and later reads of the two properties return them again. -/
theorem shared_initial (hE : EnvOk E) (hT : E.T = K.toT) (hKo : K.Ok) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ)
    {r : PR P} (hr : prxAt h i = some r) {k1 k2 : PKey} (hne : k1 ≠ k2) (hs1 : srcOf r.sources k1 = none) (hs2 : srcOf r.sources k2 = none)
    {x : XJ P} {e1 e2 c1 c2 : Bool} (hx1 : tGop E h.objs r.target k1 = some (.data x true e1 c1)) (hx2 : tGop E h.objs r.target k2 = some (.data x true e2 c2))
    (hp : Proxyable K h x) :
    ∃ a b h1 h2 B1 B2 r1 r2, a ≠ b ∧ (vGet E o k1 h).exec eq σ = (.ok (.prx a) h1, B1, σ) ∧ (vGet E o k2 h1).exec eq σ = (.ok (.prx b) h2, B2, σ) ∧
      prxAt h1 a = some r1 ∧ r1.target = x ∧ prxAt h2 b = some r2 ∧ r2.target = x ∧
      ∀ as, Avoids E as h2 i k1 → Avoids E as h2 i k2 →
        (∃ B, (vGet E o k1 (after E eq as h2 σ).1).exec eq (after E eq as h2 σ).2 = (.ok (.prx a) (after E eq as h2 σ).1, B, (after E eq as h2 σ).2)) ∧
        ∃ B, (vGet E o k2 (after E eq as h2 σ).1).exec eq (after E eq as h2 σ).2 = (.ok (.prx b) (after E eq as h2 σ).1, B, (after E eq as h2 σ).2) := by
  have hL : TLaws E.T := by rw [hT]; exact Heap.laws K
  obtain ⟨pv, h0, h1, B1, d1, d2, d3, d4, d5, ⟨⟨s, d6⟩, _⟩, hh1⟩ := get_holds hL ho hk.fresh hr hs1 hx1 eq
  obtain ⟨h0', r1, d7, m⟩ := made hT hKo (ownAs h r.born) hp
  rw [d1] at d7; cases d7
  have hk1 : Ok E h1 σ := by
    have := hk.op (eq := eq) ((prm_good hE.good).vGet o k1 h) ((prm_fresh hE.fresh).vGet o k1 h)
    rw [d5] at this; exact this
  have hs2' : srcOf (r.sources ++ [(k1, s)]) k2 = none := by
    have : ∀ l : List (PKey × Nat), srcOf l k2 = none → srcOf (l ++ [(k1, s)]) k2 = none := by
      intro l
      induction l with
      | nil => intro _; simp [srcOf, hne]
      | cons a l ih =>
        intro h1
        simp only [List.cons_append, srcOf] at h1 ⊢
        split at h1
        · cases h1
        · rename_i hx; simp only [hx, ite_false]; exact ih h1
    exact this _ hs2
  have hp1 : Proxyable K h1 x := ⟨hp.obj, hp.mark, hp.exports, hp.call, by
    have hpr := hp.proto
    unfold Heap.getProto at hpr ⊢
    rw [d4]
    revert hpr
    cases hb : K.base x with
    | prx j =>
      exfalso
      cases x with
      | prx j' => exact absurd hp.mark (by simp [isStateP])
      | ext a =>
        obtain ⟨b, hb'⟩ := hKo.traps a ((mark_beq a).1 hp.mark)
        simp only [Heap.base] at hb; rw [hb'] at hb; cases hb
      | _ => cases hb
    | _ => exact id⟩
  obtain ⟨h2, B2, r2, f1, _, f3, f4, _⟩ := get_deep (eq := eq) (k := k2) hE hT hKo ho hk1 d6 hs2' (x := x) (e := e2) (c := c2) (by rw [d4]; exact hx2) hp1
  have hk2 : Ok E h2 σ := by
    have := hk1.op (eq := eq) ((prm_good hE.good).vGet o k2 h1) ((prm_fresh hE.fresh).vGet o k2 h1)
    rw [f1] at this; exact this
  have hav : ∀ s', SrcAt h1 i k1 s' → Foot E (but i k1 s') h1 (vGet E o k2 h1) := fun s' _ => .vGet hE.foot (fun _ _ => trivial) (fun j hj => by
    rw [ho] at hj; cases hj; exact fun hh => hne hh.2.symm)
  have hh2 : Holds h2 σ i k1 (.prx h.prx.length) := by
    obtain ⟨s', g1, g2⟩ := hh1
    have := Holds.foot (eq := eq) hk1.wf g1 g2 (hav s' g1)
    rw [f1] at this; exact ⟨s', this⟩
  have h1r : prxAt h1 h.prx.length = some r1 := d2 _ r1 (Nat.ne_of_gt (prxAt_lt hr)) (by simp [prxAt, m.prx])
  have hh3 : Holds h2 σ i k2 (.prx h1.prx.length) := by
    obtain ⟨pv', h0', h2', B2', g1, _, _, _, g5, _, g7⟩ := get_holds hL ho hk1.fresh d6 hs2' (e := e2) (c := c2) (by rw [d4]; exact hx2) eq
    rw [f1] at g5; cases g5; exact g7
  exact ⟨h.prx.length, h1.prx.length, h1, h2, B1, B2, r1, r2, by rw [d3, m.prx]; simp, d5, f1, h1r, m.target, f3, f4,
    fun as a1 a2 => ⟨(holds_after hE hk2 hh2 a1).read ho eq, (holds_after hE hk2 hh3 a2).read ho eq⟩⟩

/-- **An assigned object is read back as one state proxy** (req state.proxy.get-deep): after `o.k = x` with a plain object or array `x`, every read
  of the property gives the same state proxy, which did not exist before, until an operation touches the property. -/
theorem get_deep_assigned (hE : EnvOk E) (hT : E.T = K.toT) (hKo : K.Ok) (hEq : ∀ s v w, eq s v w = svEq E.O v w) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i)
    {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {r : PR P} (hr : prxAt h i = some r) {k : PKey} (hks : Settable E h.objs r k)
    (hl : ¬ (r.isArray = true ∧ k = .length)) (hm : MayWrite r.version h) {x : XJ P} (hp : ∀ h' : H P, h'.objs = h.objs → Proxyable K h' x) :
    let q := (setVal E o k x h).exec eq σ
    Holds q.1.mem q.2.2 i k (.prx h.prx.length) ∧
      ∀ as, Avoids E as q.1.mem i k → ∃ B', (vGet E o k (after E eq as q.1.mem q.2.2).1).exec eq (after E eq as q.1.mem q.2.2).2 =
        (.ok (.prx h.prx.length) (after E eq as q.1.mem q.2.2).1, B', (after E eq as q.1.mem q.2.2).2) := by
  intro q
  have hx : ∀ p, x ≠ .prim p := fun p h1 => by have := (hp h rfl).obj; rw [h1] at this; cases this
  obtain ⟨pv, s, ⟨h0, h1, e1, e2, e3⟩, hs⟩ := set_holds hE.foot hEq ho hk.wf hk.fresh hr hks hl hm hx
  obtain ⟨h1', r', e4, m⟩ := made hT hKo (inReaction h0) (hp h0 e3)
  have e1 : proxifyO E (inReaction h0) x h0 = .ret (.ok pv h1) := e1
  rw [e1] at e4; cases e4
  rw [e2] at hs
  have hh : Holds q.1.mem q.2.2 i k (.prx h.prx.length) := ⟨s, hs.src, hs.val⟩
  have hk' : Ok E q.1.mem q.2.2 := hk.op ((prm_good hE.good).setVal o k x h) ((prm_fresh hE.fresh).setVal o k x h)
  exact ⟨hh, fun as ha => (holds_after hE hk' hh ha).read ho eq⟩

/-! ### Cycles -/

/-- `o.k = p` for state proxies `o` and `p`, given by their numbers. -/
abbrev Link : Type := Nat × PKey × Nat

/-- The assignment of a link. -/
def Link.act (l : Link) : Act P := .set (.prx l.1) l.2.1 (.prx l.2.2)

/-- `o.k1.k2. … .kn` (sec-stateproxyget). -/
def walk (E : Env P) : List PKey → XJ P → M P (XJ P)
  | [], o => M.pure o
  | k :: ks, o => M.bind (vGet E o k) (walk E ks)

/-- The links lead from `i` along the keys to `j`. -/
inductive Path (L : List Link) : Nat → List PKey → Nat → Prop
  | nil (i : Nat) : Path L i [] i
  | cons {i m j : Nat} {k : PKey} {ks : List PKey} : (i, k, m) ∈ L → Path L m ks j → Path L i (k :: ks) j

theorem objs_dep {os os' : List (HObj P)} {t : XJ P} (h : ∀ a, t = .ho a → os'[a]? = os[a]?) (r : PR P) (ht : r.target = t) (k : PKey) :
    Settable E os r k → Settable E os' r k := by
  have h1 : ∀ k, tGop E os' t k = tGop E os t k := fun k => by
    cases t with
    | ho a => simp only [tGop, h a rfl]
    | _ => rfl
  have h2 : ∀ k, tHas E os' t k = tHas E os t k := fun k => by
    cases t with
    | ho a => simp only [tHas, h1, hoProto, h a rfl]
    | _ => rfl
  have h3 : ∀ k, tInh E os' t k = tInh E os t k := fun k => by
    cases t with
    | ho a => simp only [tInh, h1, hoProto, h a rfl]
    | _ => rfl
  subst ht
  unfold Settable inhIgnored tracked
  rw [h1, h2, h3]; exact id

/-- What an assignment needs: the proxy exists, and the property is one that is written through a source. -/
def Ready (E : Env P) (h : H P) (i : Nat) (k : PKey) : Prop := ∃ r, prxAt h i = some r ∧ Settable E h.objs r k

/-- The area of everything but the ordinary objects. -/
def noObj : Area := ⟨fun _ => True, fun _ _ => True, fun _ => True, fun _ => False⟩

theorem Ready.grow {h h' : H P} (hw : WF E h) (g : Grow E noObj h h') {i : Nat} {k : PKey} (hr : Ready E h i k) : Ready E h' i k := by
  obtain ⟨r, h1, h2⟩ := hr
  obtain ⟨r', c1, c2, _, _, _, c6, _⟩ := g.keep i r h1
  refine ⟨r', c1, Settable.grow (objs_dep (fun a ha => ?_) r rfl k h2) c2 c6⟩
  have := hw.prx i r h1
  rw [ha] at this
  cases ho : h.objs[a]? with
  | none => simp only [kindOf, ho] at this; cases hb : r.isArray <;> rw [hb] at this <;> cases this
  | some o => exact g.objs a o ho (fun h => h)

/-- The state after the assignment of links: each of them holds. -/
theorem links_run (hE : EnvOk E) (hEq : ∀ s v w, eq s v w = svEq E.O v w) : ∀ (L D : List Link) {h : H P} {σ : Nat → SV P}, Ok E h σ →
    (h.rx = none ∨ h.rx = some .effect) → (∀ l ∈ L, l.2.1 ≠ .length ∧ Ready E h l.1 l.2.1) → (∀ d ∈ D, d.2.1 ≠ .length ∧ Holds h σ d.1 d.2.1 (.prx d.2.2)) →
    (D ++ L).Pairwise (fun a b => ¬ (a.1 = b.1 ∧ a.2.1 = b.2.1)) →
    ∀ l ∈ D ++ L, Holds (after E eq (L.map Link.act) h σ).1 (after E eq (L.map Link.act) h σ).2 l.1 l.2.1 (.prx l.2.2)
  | [], D, h, σ, _, _, _, hD, _ => fun l hl => (hD l (by simpa using hl)).2
  | (i, k, j) :: L, D, h, σ, hk, hrx, hL, hD, hP => by
    obtain ⟨hkl, r, hr, hset⟩ := hL _ (.head _)
    have hv : ∀ p, (.prx j : XJ P) ≠ .prim p := fun p h => by cases h
    have hold : Holds ((setVal E (.prx i) k (.prx j) h).exec eq σ).1.mem ((setVal E (.prx i) k (.prx j) h).exec eq σ).2.2 i k (.prx j) :=
      stored_prop hE.foot (proxy_kept j) hv hEq rfl hk.wf hk.fresh hr hset (fun hh => hkl hh.2) (mayWrite_of _ _ hrx)
    obtain ⟨a1, a2⟩ : (((Act.set (.prx i) k (.prx j) : Act P).run E h).exec eq σ).1.mem = ((setVal E (.prx i) k (.prx j) h).exec eq σ).1.mem ∧
        (((Act.set (.prx i) k (.prx j) : Act P).run E h).exec eq σ).2.2 = ((setVal E (.prx i) k (.prx j) h).exec eq σ).2.2 := attempt_exec (eq := eq) _ σ
    have hk' := act_ok (eq := eq) hE (Act.set (.prx i) k (.prx j)) hk
    have hho : ∀ a, (.prx i : XJ P) = .ho a → False := fun a h => by cases h
    have hg := ((Foot.setVal (A := noObj) (h := h) (k := k) hE.foot (o := .prx i) (v := .prx j) (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ => trivial)
      (fun a ha => (hho a ha).elim)).exec (eq := eq) (pre_all (fun _ => trivial) h) σ).1
    have hst := Prg.All.exec eq σ _ ((prm_stays hE.stays).setVal (.prx i) k (.prx j) h)
    have ih := links_run hE hEq L (D ++ [(i, k, j)]) (h := (((Act.set (.prx i) k (.prx j) : Act P).run E h).exec eq σ).1.mem)
      (σ := (((Act.set (.prx i) k (.prx j) : Act P).run E h).exec eq σ).2.2) hk' (by
        rw [a1, hst.rx]; exact hrx) (fun l hl => ?_) (fun d hd => ?_) (by simpa using hP)
    · unfold after
      rw [List.map_cons, (runActs_cons _ _ _ _).1, (runActs_cons _ _ _ _).2]
      exact fun l hl => ih l (by simpa using hl)
    · refine ⟨(hL l (.tail _ hl)).1, ?_⟩
      rw [a1]; exact (hL l (.tail _ hl)).2.grow hk.wf hg
    · rw [a1, a2]
      rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨d1, s, d2, d3⟩ := hD d hd
        refine ⟨d1, s, Holds.foot (eq := eq) hk.wf d2 d3 (.setVal hE.foot (fun _ _ => trivial) (fun a ha k' ht => ?_) (fun _ _ => trivial) (fun a ha => (hho a ha).elim))⟩
        cases ha
        have hne := (List.pairwise_append.1 hP).2.2 d hd (i, k, j) (.head _)
        cases ht with
        | self => exact fun hh => hne ⟨hh.1.symm, hh.2.symm⟩
        | grow _ => exact fun hh => d1 hh.2.symm
        | cut n hn => exact absurd hn hkl
      · cases List.mem_singleton.1 hd
        exact ⟨hkl, hold⟩

/-- A walk along links that hold returns the proxy at their end. -/
theorem walk_path {L : List Link} {h : H P} {σ : Nat → SV P} (hL : ∀ l ∈ L, Holds h σ l.1 l.2.1 (.prx l.2.2)) {i j : Nat} {ks : List PKey}
    (hp : Path L i ks j) : ∃ B, (walk E ks (.prx i) h).exec eq σ = (.ok (.prx j) h, B, σ) := by
  induction hp with
  | nil i => exact ⟨[], rfl⟩
  | cons hm _ ih =>
    obtain ⟨B1, e1⟩ := (hL _ hm).read (E := E) (o := .prx _) rfl eq
    obtain ⟨B2, e2⟩ := ih
    refine ⟨B1 ++ B2, ?_⟩
    unfold walk
    rw [bind_ok e1, e2]

/-- **State proxies in cycles** (req state.proxy.cycle). The program assigns state proxies to properties of state proxies (the links `L`, each to
  a property of its own; a proxy may be linked to itself, directly or through others) and then does anything that does not touch these
  properties (`as`). A read along any path of links, however often it goes through a cycle, returns the proxy that was assigned at its end,
  changes nothing, and creates no proxy. -/
theorem cycle (hE : EnvOk E) (hEq : ∀ s v w, eq s v w = svEq E.O v w) {L : List Link} {h : H P} {σ : Nat → SV P} (hk : Ok E h σ)
    (hrx : h.rx = none ∨ h.rx = some .effect) (hL : ∀ l ∈ L, l.2.1 ≠ .length ∧ Ready E h l.1 l.2.1) (hP : L.Pairwise (fun a b => ¬ (a.1 = b.1 ∧ a.2.1 = b.2.1)))
    {as : List (Act P)} (ha : ∀ l ∈ L, Avoids E as (after E eq (L.map Link.act) h σ).1 l.1 l.2.1) {i j : Nat} {ks : List PKey} (hp : Path L i ks j) :
    let q := after E eq (L.map Link.act) h σ
    let q' := after E eq as q.1 q.2
    ∃ B, (walk E ks (.prx i) q'.1).exec eq q'.2 = (.ok (.prx j) q'.1, B, q'.2) := by
  intro q q'
  have h1 := links_run hE hEq L [] hk hrx hL (fun d hd => absurd hd List.not_mem_nil) (by simpa using hP)
  exact walk_path (fun l hl => holds_after hE (runActs_ok hE _ hk) (h1 l (by simpa using hl)) (ha l hl)) hp

/-- `p.self = p`: then `p.self === p`, and `p.self.self. … .self === p`. -/
theorem cycle_self (hE : EnvOk E) (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ)
    (hrx : h.rx = none ∨ h.rx = some .effect) {i : Nat} {k : PKey} (hkl : k ≠ .length) (hr : Ready E h i k) (n : Nat) :
    let q := after E eq [.set (.prx i) k (.prx i)] h σ
    ∃ B, (walk E (List.replicate n k) (.prx i) q.1).exec eq q.2 = (.ok (.prx i) q.1, B, q.2) := by
  have hp : ∀ n, Path [(i, k, i)] i (List.replicate n k) i := fun n => by
    induction n with
    | zero => exact .nil i
    | succ n ih => exact .cons (.head _) ih
  have := cycle (eq := eq) (L := [(i, k, i)]) (as := []) hE hEq hk hrx (fun l hl => by cases List.mem_singleton.1 hl; exact ⟨hkl, hr⟩)
    (List.pairwise_singleton _ _) (fun _ _ _ _ _ h => absurd h List.not_mem_nil) (hp n)
  exact this

end SvelteReactivity.Pkg04State07
