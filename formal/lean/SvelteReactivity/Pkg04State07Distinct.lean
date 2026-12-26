/-
  Annex D.1, package 04-state-07: two state proxies of one object (req state.proxy.distinct).

  * `distinct_proxies`, `distinct_states`: two calls of CreateStateProxy with one object, whatever happens in between, give two
    proxies, whose sources are different.
  * `region C`: the area of a set of proxies. `Closed`: the properties of the proxies of the set hold no proxy outside it.
    `closed_step`, `walk_region`: a program that starts at a proxy of a closed set stays in it.
  * `other_ran`: the statements on paths from the one proxy stay among it and new proxies.
  * `independent`: what the program reads at any depth through the one proxy is the same after any writes at any depth through the
    other. `independent_quiet`: these writes schedule no reaction that depends only on what is read through the other.

  Clause references: sec-createstateproxy, sec-state-proxy-records, sec-stateproxyget, sec-stateproxyset, sec-stateproxydelete,
  sec-markreactions.
-/
import SvelteReactivity.Pkg04State07Deep

namespace SvelteReactivity.Pkg04State07

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.Pkg04State06 (Prm Ev EnvStays EnvSrc StaysAt prm_stays prm_src bind_ok changes_or_same)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {K : Heap P} {eq : Nat → SV P → SV P → Bool}

/-! ### Two proxies -/

theorem prx_kept (hE : EnvOk E) (as : List (Act P)) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) :
    Grow E ⟨fun _ => True, fun _ _ => True, fun _ => True, fun _ => True⟩ h (after E eq as h σ).1 :=
  ((runActs_foot (A := ⟨fun _ => True, fun _ _ => True, fun _ => True, fun _ => True⟩) hE.foot (fun _ => trivial) (as := as) (fun a _ => by
    cases a with
    | get o k => exact fun _ _ => trivial
    | set o k v => exact ⟨fun _ _ _ _ => trivial, fun _ _ => trivial⟩
    | del o k => exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
    | push o v => exact ⟨fun _ _ => ⟨trivial, fun _ => trivial⟩, fun _ _ => trivial⟩
    | _ => trivial) h).exec (eq := eq) (pre_all (fun _ => trivial) h) σ).1

/-- **Each call of CreateStateProxy with a proxyable object creates a state proxy** (req state.proxy.distinct): the second call, after any
  operations `as`, gives another proxy than the first. Both have the target `v`, and no source of the one is a source of the
  other. -/
theorem distinct_proxies (hE : EnvOk E) (hT : E.T = K.toT) (hKo : K.Ok) {v : XJ P} (own own' : Bool) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ)
    (hp : Proxyable K h v) (as : List (Act P)) :
    ∃ a b h1 h3 ra rb, proxifyO E own v h = .ret (.ok (.prx a) h1) ∧ proxifyO E own' v (after E eq as h1 σ).1 = .ret (.ok (.prx b) h3) ∧ a ≠ b ∧
      prxAt h a = none ∧ prxAt (after E eq as h1 σ).1 b = none ∧
      prxAt h3 a = some ra ∧ prxAt h3 b = some rb ∧ ra.target = v ∧ rb.target = v ∧ ra.version ≠ rb.version ∧
      ∀ k k' s s', (k, s) ∈ ra.sources → (k', s') ∈ rb.sources → s ≠ s' := by
  obtain ⟨h1, r1, e1, m1⟩ := made hT hKo own hp
  have hk1 : Ok E h1 σ := by
    have := hk.op (eq := eq) (good_proxifyO E own v h) (fun eq σ => fresh_proxifyO E own v eq σ h)
    rw [e1] at this; exact this
  have hmo : StateExt.Mono E h h1 := by have := (good_proxifyO E own v h hk.wf); rw [e1] at this; exact this.2
  have g := prx_kept (eq := eq) hE as hk1
  have hk2 : Ok E (after E eq as h1 σ).1 (after E eq as h1 σ).2 := runActs_ok hE as hk1
  have hp2 : Proxyable K (after E eq as h1 σ).1 v := hp.mono (StateExt.Mono.trans E hmo (runActs_mono (eq := eq) hE as hk1)) hKo
  obtain ⟨h3, r3, e3, m3⟩ := made hT hKo own' hp2
  have hk3 : Ok E h3 (after E eq as h1 σ).2 := by
    have := hk2.op (eq := eq) (good_proxifyO E own' v _) (fun eq σ => fresh_proxifyO E own' v eq σ _)
    rw [e3] at this; exact this
  have hr1 : prxAt h1 h.prx.length = some r1 := by simp [prxAt, m1.prx]
  obtain ⟨ra, c1, c2, _⟩ := g.keep _ _ hr1
  have hlt := prxAt_lt c1
  have c3 : prxAt h3 h.prx.length = some ra := by
    simp only [prxAt] at c1 ⊢; rw [m3.prx, List.getElem?_append_left (lt_of_getElem?_some c1)]; exact c1
  have c4 : prxAt h3 (after E eq as h1 σ).1.prx.length = some r3 := by simp [prxAt, m3.prx]
  have hne : h.prx.length ≠ (after E eq as h1 σ).1.prx.length := Nat.ne_of_lt hlt
  refine ⟨_, _, h1, h3, ra, r3, e1, e3, hne, by simp [prxAt], by simp [prxAt], c3, c4, c2.trans m1.target, m3.target, fun hh => ?_, fun k k' s s' h1 h2 hh => ?_⟩
  · exact hne (nodup_proxy hk3.wf c3 c4 (s := ra.version) List.mem_cons_self (by rw [hh]; exact List.mem_cons_self))
  · subst hh
    exact hne (nodup_proxy hk3.wf c3 c4 (s := s) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, h1, rfl⟩)) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, h2, rfl⟩)))

/-! ### Regions -/

/-- The area of a set of proxies: these proxies and their properties. -/
def region (C : Nat → Prop) : Area := ⟨C, fun j _ => C j, fun _ => False, fun _ => False⟩

/-- The properties of the proxies of the set hold no proxy outside the set. -/
def Closed (E : Env P) (C : Nat → Prop) (h : H P) (σ : Nat → SV P) : Prop :=
  ∀ i r, prxAt h i = some r → C i → ∀ k s, (k, s) ∈ r.sources → InS E (region C) (σ s) ∧ InS E (region C) (M.initOf h.inits s)

theorem Closed.cur {C : Nat → Prop} {h : H P} {σ : Nat → SV P} (hc : Closed E C h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) (hi : C i) {k : PKey} {s : Nat}
    (hs : (k, s) ∈ r.sources) : InS E (region C) (Pkg04State05.cur h σ s) := by
  obtain ⟨h1, h2⟩ := hc i r hr hi k s hs
  unfold Pkg04State05.cur M.resolve
  cases hx : σ s with
  | unset => exact h2
  | _ => rw [hx] at h1; exact h1

theorem inS_unset {A : Area} : InS E A (.unset : SV P) := fun x h => by cases h

theorem inS_initOf {A : Area} {n s : Nat} (hs : n ≤ s) : ∀ (l l' : List (Nat × SV P)), (∀ q ∈ l, q.1 < n) → (∀ q ∈ l', InS E A q.2) → InS E A (M.initOf (l ++ l') s)
  | [], [], _, _ => inS_unset
  | [], q :: l', _, h => by
    simp only [List.nil_append, M.initOf]
    split
    · exact h q (.head _)
    · exact inS_initOf hs [] l' (fun _ h => absurd h List.not_mem_nil) (fun q hq => h q (.tail _ hq))
  | q :: l, l', h1, h2 => by
    simp only [List.cons_append, M.initOf]
    rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le (h1 q (.head _)) hs))]
    exact inS_initOf hs l l' (fun q hq => h1 q (.tail _ hq)) h2

/-- An operation of a closed set keeps it closed. -/
theorem closed_step {α : Type} {C : Nat → Prop} {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) (hc : Closed E C h σ) (hp : Pre E (region C) h) {p : Prg (SV P) (Res P α)}
    (hf : Foot E (region C) h p) : Closed E C (p.exec eq σ).1.mem (p.exec eq σ).2.2 := by
  obtain ⟨g, _⟩ := hf.exec (eq := eq) hp σ
  have hw := Wr.exec eq p σ (hf hp).1
  obtain ⟨l, h1, h2⟩ := g.inits
  intro i r' hr' hi k s hs
  rcases (g.new i r' hr').2 k s hs with ⟨r, h3, h4⟩ | h3
  · obtain ⟨h5, h6⟩ := hc i r h3 hi k s h4
    refine ⟨(hw s).elim (fun h => by rw [h]; exact h5) (·.2), ?_⟩
    rw [h1, initOf_append s h.nsrc (hk.wf.srcs s ((allSrcs_mem h3).2 _ h4)).2 _ _ (fun q hq => (h2 q hq).1)]
    exact h6
  · refine ⟨(hw s).elim (fun h => by rw [h, hk.fresh.unset s h3]; exact inS_unset) (·.2), ?_⟩
    rw [h1]
    exact inS_initOf h3 _ _ hk.fresh.inits (fun q hq => (h2 q hq).2)

/-- The accessors of the targets return no state proxy, and the inherited properties of the targets hold none. A hypothesis about the
  program, which `independent` needs: through such a value the two proxies would share a proxy. -/
structure Plain (E : Env P) : Prop where
  fns : ∀ f t args h, (E.fns f t args h).All (fun r => ∀ a h', r = .ok a h' → proxyOf E a = none)
  inh : ∀ os t k v w e c, tInh E os t k = some (.data v w e c) → proxyOf E v = none

/-- A state between two operations of a program in the set `C`. -/
structure Inside (E : Env P) (C : Nat → Prop) (h : H P) (σ : Nat → SV P) : Prop where
  ok : Ok E h σ
  closed : Closed E C h σ
  new : ∀ j, h.prx.length ≤ j → C j
  clean : Clean E h.objs

theorem Inside.pre {C : Nat → Prop} {h : H P} {σ : Nat → SV P} (hi : Inside E C h σ) : Pre E (region C) h := ⟨hi.new, .inr hi.clean⟩

theorem same_objs {C : Nat → Prop} {h h' : H P} (hw : WF E h) (g : Grow E (region C) h h') (hn : ¬ ∀ j, C j) (hp : Pre E (region C) h) : Clean E h'.objs :=
  (g.pre hp).2.resolve_left hn

theorem Inside.op {α : Type} {C : Nat → Prop} (hn : ¬ ∀ j, C j) {h : H P} {σ : Nat → SV P} (hi : Inside E C h σ) {p : Prg (SV P) (Res P α)}
    (hf : Foot E (region C) h p) (h1 : GoodAt E h p) (h2 : FreshAt h p) : Inside E C (p.exec eq σ).1.mem (p.exec eq σ).2.2 := by
  have g := (hf.exec (eq := eq) hi.pre σ).1
  exact ⟨hi.ok.op h1 h2, closed_step hi.ok hi.closed hi.pre hf, fun j hj => hi.new j (Nat.le_trans g.len hj), (g.pre hi.pre).2.resolve_left hn⟩

/-- A value read from a proxy of a closed set is no proxy outside the set. -/
theorem vGet_in (hF : Plain E) {C : Nat → Prop} {h : H P} {σ : Nat → SV P} (hi : Inside E C h σ) {o : XJ P} (ho : In E (region C) o)
    (hE : EnvOk E) (k : PKey) {v : XJ P} {h' : H P} (he : ((vGet E o k h).exec eq σ).1 = .ok v h') : In E (region C) v := by
  have hget : ∀ (t : XJ P) (recv : XJ P), ((tGet E t k recv h).exec eq σ).1 = .ok v h' → In E (region C) v := by
    intro t recv he m hm
    have key : ∀ d : Option (Desc P), (∀ v w e c, d = some (.data v w e c) → proxyOf E v = none) →
        ((((match d with
          | some (.data v _ _ _) => M.pure v
          | some (.acc (some g) _ _ _) => E.fns g recv []
          | _ => M.pure .undef : M P (XJ P)) h)).exec eq σ).1 = .ok v h' → proxyOf E v = none := by
      intro d hd he
      rcases d with _ | ⟨v', w, e, c⟩ | ⟨_ | g, st, e, c⟩
      · cases he; rfl
      · cases he; exact hd _ _ _ _ rfl
      · cases he; rfl
      · exact Prg.All.exec eq σ _ (hF.fns g recv [] h) _ _ he
    have : proxyOf E v = none := by
      simp only [tGet] at he
      split at he
      · rename_i d hd
        exact key (some d) (fun v w e c hh => by cases hh; exact hi.clean _ _ _ _ _ _ hd) he
      · exact key _ (fun v w e c hh => hF.inh _ _ _ _ _ _ _ hh) he
    rw [this] at hm; cases hm
  unfold vGet at he
  cases hp : proxyOf E o with
  | none =>
    rw [hp] at he
    cases o with
    | ext a => exact hget _ _ he
    | ho a => exact hget _ _ he
    | _ => cases he; exact fun m hm => by cases hm
  | some i =>
    rw [hp] at he
    have hCi : C i := ho i hp
    simp only [pget] at he
    cases hr : prxAt h i with
    | none => rw [hr] at he; cases he; exact fun m hm => by cases hm
    | some r =>
      rw [hr] at he
      simp only at he
      have fin : ∀ {h1 : H P} {r1 : PR P} {s : Nat}, Closed E C h1 σ → prxAt h1 i = some r1 → (k, s) ∈ r1.sources →
          ((M.bind (M.getS s) (fun v => M.pure (decode v)) h1).exec eq σ).1 = .ok v h' → In E (region C) v := by
        intro h1 r1 s hc hr1 hs he
        have := (Pkg04State06.getVar_run (eq := eq) h1 σ s).1
        have he : (((getVar s h1 : Prg (SV P) (Res P (XJ P)))).exec eq σ).1 = .ok v h' := he
        rw [this] at he; cases he
        have h2 := hc.cur hr1 hCi hs
        unfold val
        intro m hm
        cases hx : cur h' σ s with
        | js y => rw [hx] at hm; exact h2 y hx m hm
        | _ => rw [hx] at hm; cases hm
      cases hs : srcOf r.sources k with
      | some s => rw [hs] at he; exact fin hi.closed hr (Rows46Gap.srcOf_mem _ _ _ hs) he
      | none =>
        rw [hs] at he
        simp only at he
        split at he
        · rename_i hc
          obtain ⟨w, h1, e1, _, h3, g, _⟩ := initial_grow (A := region C) hi.pre r.born r.target k (by
            cases h1 : tHas E h.objs r.target k <;> cases h2 : tracked E h.objs r.target k <;> simp_all)
          obtain ⟨r1, c1, _⟩ := g.keep i r hr
          obtain ⟨h2, e2, f1, _, _, g2⟩ := createProp_grow (E := E) (A := region C) (k := k) c1 hCi h3
          have ho1 : Foot E (region C) h (initial E r.born r.target k (tHas E h.objs r.target k) h) := by rw [e1]; exact .ret g
          have hk1 : Ok E h1 σ := by
            have := hi.ok.op (eq := eq) ((prm_good hE.good).initial r.born r.target k (tHas E h.objs r.target k) h) ((prm_fresh hE.fresh).initial r.born r.target k (tHas E h.objs r.target k) h)
            rw [e1] at this; exact this
          have hc1 : Closed E C h1 σ := by have := closed_step (eq := eq) hi.ok hi.closed hi.pre ho1; rw [e1] at this; exact this
          have ho2 : Foot E (region C) h1 (createProp i k w h1) := by rw [e2]; exact .ret g2
          have hc2 : Closed E C h2 σ := by have := closed_step (eq := eq) hk1 hc1 (g.pre hi.pre) ho2; rw [e2] at this; exact this
          rw [bind_ret e1, bind_ret e2] at he
          exact fin hc2 f1 (List.mem_append_right _ List.mem_cons_self) he
        · exact hget _ _ he

/-- What a sequence of two operations changes, one of them changes. -/
theorem changes_bind {α β : Type} (m : M P α) (f : α → M P β) (h : H P) (σ : Nat → SV P) (s : Nat) (hc : (M.bind m f h).Changes eq s σ) :
    (m h).Changes eq s σ ∨ ∃ a h1 σ1 B, (m h).exec eq σ = (.ok a h1, B, σ1) ∧ (f a h1).Changes eq s σ1 := by
  have key : ∀ (p : Prg (SV P) (Res P α)) (g : Res P α → Prg (SV P) (Res P β)) (σ : Nat → SV P), (p.bind g).Changes eq s σ →
      p.Changes eq s σ ∨ (g (p.exec eq σ).1).Changes eq s (p.exec eq σ).2.2 := by
    intro p g
    induction p with
    | ret a => exact fun σ h => .inr h
    | get t k ih => exact fun σ h => ih (σ t) σ h
    | peek t k ih => exact fun σ h => ih (σ t) σ h
    | set t v k ih =>
      intro σ h
      rcases h with h | h
      · exact .inl (.inl h)
      · exact (ih _ h).imp .inr id
  rcases key _ _ _ hc with h1 | h1
  · exact .inl h1
  · right
    cases hx : (m h).exec eq σ with
    | mk r p =>
      obtain ⟨B, σ1⟩ := p
      rw [hx] at h1
      cases r with
      | ok a h2 => exact ⟨a, h2, σ1, B, rfl, h1⟩
      | err e h2 => exact h1.elim

/-- A program that starts at a proxy of a closed set stays in it. -/
theorem walk_region (hE : EnvOk E) (hF : Plain E) {C : Nat → Prop} (hn : ¬ ∀ j, C j) : ∀ (ks : List PKey) {o : XJ P} {h : H P} {σ : Nat → SV P}, Inside E C h σ → In E (region C) o →
    Inside E C ((walk E ks o h).exec eq σ).1.mem ((walk E ks o h).exec eq σ).2.2 ∧ Grow E (region C) h ((walk E ks o h).exec eq σ).1.mem ∧
      (∀ s, s < h.nsrc → ¬ (region C).Has h s → ¬ (walk E ks o h).Changes eq s σ) ∧
      ∀ v h', ((walk E ks o h).exec eq σ).1 = .ok v h' → In E (region C) v
  | [], o, h, σ, hi, ho => ⟨hi, .refl h, fun _ _ _ h => h, fun v h' he => by cases he; exact ho⟩
  | k :: ks, o, h, σ, hi, ho => by
    have hf : Foot E (region C) h (vGet E o k h) := .vGet hE.foot ho ho
    have h1 := hi.op (eq := eq) hn hf ((prm_good hE.good).vGet o k h) ((prm_fresh hE.fresh).vGet o k h)
    obtain ⟨g, hq⟩ := hf.exec (eq := eq) hi.pre σ
    have hin := fun v h' => vGet_in (eq := eq) (σ := σ) hF hi ho hE k (v := v) (h' := h')
    have hch := changes_bind (eq := eq) (vGet E o k) (walk E ks) h σ
    unfold walk
    cases hx : (vGet E o k h).exec eq σ with
    | mk r p =>
      obtain ⟨B, σ1⟩ := p
      rw [hx] at h1 g hin
      cases r with
      | err e h' =>
        rw [bind_err' hx]
        exact ⟨h1, g, fun s hs hn hh => (hch s hh).elim (hq s hs hn).1 (fun ⟨a, h2, σ2, C, e, _⟩ => by rw [hx] at e; cases e), fun v h' he => by cases he⟩
      | ok w h' =>
        rw [bind_ok hx]
        obtain ⟨a1, a2, a3, a4⟩ := walk_region hE hF hn ks h1 (hin w h' rfl)
        refine ⟨a1, g.trans a2, fun s hs hn hh => (hch s hh).elim (hq s hs hn).1 (fun ⟨a, h2, σ2, C, e, h3⟩ => ?_), a4⟩
        rw [hx] at e; cases e
        exact a3 s (Nat.lt_of_lt_of_le hs g.nsrc) (fun hh => (g.has hh).elim hn (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hs h))) h3

/-! ### Programs through a proxy -/

/-- A statement of a program on a path of properties that starts at a variable `p`: a read of `p.k1.….kn`, `p.k1.….kn.k = v`,
  `delete p.k1.….kn.k`, and `p.k1.….kn.push(v)`, for paths that end at a state proxy (a path that ends at another object writes that object,
  which is not state). -/
inductive PAct (P : Type) where
  | get (ks : List PKey)
  | set (ks : List PKey) (k : PKey) (v : XJ P)
  | del (ks : List PKey) (k : PKey)
  | push (ks : List PKey) (v : XJ P)

/-- The last step of the statement. -/
def PAct.last (E : Env P) : PAct P → XJ P → M P Unit
  | .get _, _ => M.pure ()
  | .set _ k v, o => if (proxyOf E o).isSome then setVal E o k v else M.pure ()
  | .del _ k, o => if (proxyOf E o).isSome then delVal E o k else M.pure ()
  | .push _ v, o => if (proxyOf E o).isSome then M.bind (pushVal E o v) (fun _ => M.pure ()) else M.pure ()

/-- The path of the statement. -/
def PAct.path : PAct P → List PKey
  | .get ks | .set ks _ _ | .del ks _ | .push ks _ => ks

/-- The value that the statement stores. -/
def PAct.value : PAct P → XJ P
  | .set _ _ v | .push _ v => v
  | _ => .undef

/-- The statement, performed on the value `p`. -/
def PAct.run (E : Env P) (p : XJ P) (a : PAct P) : M P Unit := M.bind (walk E a.path p) (a.last E)

/-- The statements in order; an exception ends the program. -/
def runP (E : Env P) (p : XJ P) : List (PAct P) → M P Unit
  | [] => M.pure ()
  | a :: as => M.bind (a.run E p) (fun _ => runP E p as)

theorem not_ho {o : XJ P} (h : (proxyOf E o).isSome = true) {i : Nat} (ho : o = .ho i) : False := by subst ho; cases h

theorem last_foot (hE : EnvOk E) {C : Nat → Prop} (a : PAct P) (hv : In E (region C) a.value) {o : XJ P} (ho : In E (region C) o) (h : H P) :
    Foot E (region C) h (a.last E o h) ∧ GoodAt E h (a.last E o h) ∧ FreshAt h (a.last E o h) := by
  have G := prm_good hE.good
  have F := prm_fresh hE.fresh
  cases a with
  | get ks => exact ⟨.pure _, G.pure _ h, F.pure _ h⟩
  | set ks k v =>
    simp only [PAct.last]
    split
    · rename_i hs
      exact ⟨.setVal hE.foot ho (fun i hi _ _ => ho i hi) hv (fun i hi => (not_ho hs hi).elim), G.setVal o k v h, F.setVal o k v h⟩
    · exact ⟨.pure _, G.pure _ h, F.pure _ h⟩
  | del ks k =>
    simp only [PAct.last]
    split
    · rename_i hs
      exact ⟨.delVal hE.foot ho (fun i hi => ho i hi) (fun i hi => (not_ho hs hi).elim), G.delVal o k h, F.delVal o k h⟩
    · exact ⟨.pure _, G.pure _ h, F.pure _ h⟩
  | push ks v =>
    simp only [PAct.last]
    split
    · rename_i hs
      exact ⟨.bind (.pushVal hE.foot ho (fun i hi => ⟨ho i hi, fun _ => ho i hi⟩) hv (fun i hi => (not_ho hs hi).elim)) (fun _ _ _ => .pure _),
        G.bind (fun _ => G.pure _) (G.pushVal o v) h, F.bind (fun _ => F.pure _) (F.pushVal o v) h⟩
    · exact ⟨.pure _, G.pure _ h, F.pure _ h⟩

/-- What a run in the region does. -/
structure Ran {α : Type} (E : Env P) (eq : Nat → SV P → SV P → Bool) (C : Nat → Prop) (h : H P) (σ : Nat → SV P) (p : Prg (SV P) (Res P α)) : Prop where
  inside : Inside E C (p.exec eq σ).1.mem (p.exec eq σ).2.2
  grow : Grow E (region C) h (p.exec eq σ).1.mem
  quiet : ∀ s, s < h.nsrc → ¬ (region C).Has h s → ¬ p.Changes eq s σ

theorem Ran.of {α : Type} {C : Nat → Prop} (hn : ¬ ∀ j, C j) {h : H P} {σ : Nat → SV P} (hi : Inside E C h σ) {p : Prg (SV P) (Res P α)}
    (hf : Foot E (region C) h p) (h1 : GoodAt E h p) (h2 : FreshAt h p) : Ran E eq C h σ p :=
  ⟨hi.op hn hf h1 h2, (hf.exec hi.pre σ).1, fun s hs hh => ((hf.exec hi.pre σ).2 s hs hh).1⟩

theorem Ran.bind {α β : Type} {C : Nat → Prop} {h : H P} {σ : Nat → SV P} {m : M P α} {f : α → M P β} (h1 : Ran E eq C h σ (m h))
    (h2 : ∀ a h' B σ', (m h).exec eq σ = (.ok a h', B, σ') → Inside E C h' σ' → Ran E eq C h' σ' (f a h')) : Ran E eq C h σ (M.bind m f h) := by
  have hch := changes_bind (eq := eq) m f h σ
  cases hx : (m h).exec eq σ with
  | mk r p =>
    obtain ⟨B, σ1⟩ := p
    obtain ⟨a1, a2, a3⟩ := h1
    rw [hx] at a1 a2
    cases r with
    | err e h' =>
      refine ⟨by rw [bind_err' hx]; exact a1, by rw [bind_err' hx]; exact a2, fun s hs hn hh => (hch s hh).elim (a3 s hs hn) (fun ⟨a, h2, σ2, C, e, _⟩ => ?_)⟩
      rw [hx] at e; cases e
    | ok w h' =>
      obtain ⟨b1, b2, b3⟩ := h2 w h' B σ1 hx a1
      refine ⟨by rw [bind_ok hx]; exact b1, by rw [bind_ok hx]; exact a2.trans b2, fun s hs hn hh => (hch s hh).elim (a3 s hs hn) (fun ⟨a, h2, σ2, C, e, h3⟩ => ?_)⟩
      rw [hx] at e; cases e
      exact b3 s (Nat.lt_of_lt_of_le hs a2.nsrc) (fun hh => (a2.has hh).elim hn (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hs h))) h3

theorem runP_region (hE : EnvOk E) (hF : Plain E) {C : Nat → Prop} (hn : ¬ ∀ j, C j) {p : XJ P} (hp : In E (region C) p) : ∀ (as : List (PAct P)),
    (∀ a ∈ as, proxyOf E a.value = none) → ∀ {h : H P} {σ : Nat → SV P}, Inside E C h σ → Ran E eq C h σ (runP E p as h)
  | [], _, h, σ, hi => ⟨hi, .refl h, fun _ _ _ h => h⟩
  | a :: as, ha, h, σ, hi => by
    unfold runP
    refine Ran.bind (Ran.bind (m := walk E a.path p) ?_ (fun o h1 B σ1 e i1 => ?_)) (fun _ h1 _ σ1 _ i1 => runP_region hE hF hn hp as (fun b hb => ha b (.tail _ hb)) i1)
    · obtain ⟨a1, a2, a3, _⟩ := walk_region (eq := eq) hE hF hn a.path hi hp
      exact ⟨a1, a2, a3⟩
    · have ho := (walk_region (eq := eq) hE hF hn a.path hi hp).2.2.2 o h1 (by rw [e])
      obtain ⟨b1, b2, b3⟩ := last_foot hE (C := C) a (fun m hm => by rw [ha a (.head _)] at hm; cases hm) ho h1
      exact Ran.of hn i1 b1 b2 b3

/-! ### Independence -/

/-- A read of a path of data properties: every step reads a property of a state proxy that has a source, or whose value is that of a writable own
  data property of the target (steps 3 and 4 of sec-stateproxyget). `w` is the value at the end. -/
inductive Reads (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) : H P → XJ P → List PKey → XJ P → H P → Prop
  | nil (h : H P) (v : XJ P) : Reads E eq σ h v [] v h
  | cons {h h1 h2 : H P} {o v w : XJ P} {i : Nat} {r : PR P} {k : PKey} {ks : List PKey} {B : List (Prg.Act (SV P))} :
      proxyOf E o = some i → prxAt h i = some r → ((∃ s, srcOf r.sources k = some s) ∨ ∃ x e c, tGop E h.objs r.target k = some (.data x true e c)) →
      (vGet E o k h).exec eq σ = (.ok v h1, B, σ) → Reads E eq σ h1 v ks w h2 → Reads E eq σ h o (k :: ks) w h2

/-- `Reads` is the walk of the program. -/
theorem Reads.walk {σ : Nat → SV P} {h h' : H P} {v w : XJ P} {ks : List PKey} (hr : Reads E eq σ h v ks w h') : ∃ B, (walk E ks v h).exec eq σ = (.ok w h', B, σ) := by
  induction hr with
  | nil h v => exact ⟨[], rfl⟩
  | @cons h h1 h2 o v w i r k ks B _ _ _ he _ ih =>
    obtain ⟨B, e⟩ := ih
    have := bind_ok (f := Pkg04State07.walk E ks) he
    rw [e] at this
    exact ⟨_, this⟩

/-- Every property of the path has been read: it holds the next value, and every proxy of the path satisfies `D`. -/
inductive Seen (E : Env P) (D : Nat → Prop) (h : H P) (σ : Nat → SV P) : XJ P → List PKey → XJ P → Prop
  | nil (v : XJ P) : Seen E D h σ v [] v
  | cons {o v w : XJ P} {i : Nat} {k : PKey} {ks : List PKey} : proxyOf E o = some i → D i → Holds h σ i k v → Seen E D h σ v ks w → Seen E D h σ o (k :: ks) w

theorem Seen.walk {D : Nat → Prop} {h : H P} {σ : Nat → SV P} {v w : XJ P} {ks : List PKey} (hs : Seen E D h σ v ks w) :
    ∃ B, (walk E ks v h).exec eq σ = (.ok w h, B, σ) := by
  induction hs with
  | nil v => exact ⟨[], rfl⟩
  | cons ho _ hh _ ih =>
    obtain ⟨B1, e1⟩ := hh.read ho eq
    obtain ⟨B, e⟩ := ih
    refine ⟨B1 ++ B, ?_⟩
    unfold Pkg04State07.walk
    rw [bind_ok e1, e]

/-- A read does not change the value of any property that has a source. -/
theorem holds_read (hE : EnvOk E) {h h' : H P} {σ : Nat → SV P} (hk : Ok E h σ) {o v : XJ P} {k : PKey} {B : List (Prg.Act (SV P))}
    (he : (vGet E o k h).exec eq σ = (.ok v h', B, σ)) {i : Nat} {k' : PKey} {x : XJ P} (hh : Holds h σ i k' x) : Holds h' σ i k' x := by
  obtain ⟨s, h1, h2⟩ := hh
  have hf : Foot E ⟨fun _ => True, fun _ _ => True, fun _ => True, fun _ => True⟩ h (vGet E o k h) := .vGet hE.foot (fun _ _ => trivial) (fun _ _ => trivial)
  have g := (hf.exec (eq := eq) (pre_all (fun _ => trivial) h) σ).1
  rw [he] at g
  obtain ⟨r, _, _, hlt⟩ := id h1
  refine ⟨s, h1.grow g, ?_⟩
  obtain ⟨l, h3, h4⟩ := g.inits
  have h3 : h'.inits = h.inits ++ l := h3
  rw [← h2]
  unfold val cur M.resolve
  cases σ s <;> simp only
  rw [h3, initOf_append s h.nsrc hlt _ _ (fun q hq => (h4 q hq).1)]

theorem Reads.seen (hE : EnvOk E) (hF : Plain E) (hL : TLaws E.T) {D : Nat → Prop} (hn : ¬ ∀ j, D j) {σ : Nat → SV P} {h h' : H P} {v w : XJ P} {ks : List PKey}
    (hr : Reads E eq σ h v ks w h') : Inside E D h σ → In E (region D) v →
    Inside E D h' σ ∧ Grow E (region D) h h' ∧ (∀ i k x, Holds h σ i k x → Holds h' σ i k x) ∧ Seen E (fun j => D j ∧ j < h'.prx.length) h' σ v ks w := by
  induction hr with
  | nil h v => exact fun hi _ => ⟨hi, .refl h, fun _ _ _ h => h, .nil v⟩
  | @cons h h1 h2 o v w i r k ks B ho hr hk he _ ih =>
    intro hi hv
    have hf : Foot E (region D) h (vGet E o k h) := .vGet hE.foot hv hv
    have R := Ran.of (eq := eq) hn hi hf ((prm_good hE.good).vGet o k h) ((prm_fresh hE.fresh).vGet o k h)
    have hin := vGet_in (eq := eq) (σ := σ) hF hi hv hE k (v := v) (h' := h1) (by rw [he])
    have i1 := R.inside
    have g1 := R.grow
    rw [he] at i1 g1
    obtain ⟨j1, j2, j3, j4⟩ := ih i1 hin
    have hh : Holds h1 σ i k v := by
      cases hs : srcOf r.sources k with
      | some s =>
        have hlt := (hi.ok.wf.srcs s ((allSrcs_mem hr).2 _ (Rows46Gap.srcOf_mem _ _ _ hs))).2
        have hh : Holds h σ i k (val h σ s) := ⟨s, ⟨r, hr, hs, hlt⟩, rfl⟩
        obtain ⟨B', e'⟩ := hh.read ho eq
        rw [he] at e'; cases e'; exact hh
      | none =>
        obtain ⟨x, e, c, hx⟩ := hk.resolve_left (fun ⟨s, h⟩ => by rw [hs] at h; cases h)
        obtain ⟨pv, _, h1', B', _, _, _, _, e5, _, hh⟩ := get_holds hL ho hi.ok.fresh hr hs hx eq
        rw [he] at e5; cases e5; exact hh
    have hli : i < h2.prx.length := Nat.lt_of_lt_of_le (prxAt_lt hr) (Nat.le_trans g1.len j2.len)
    exact ⟨j1, g1.trans j2, fun i' k' x h3 => j3 _ _ _ (holds_read hE hi.ok he h3), .cons ho ⟨hv i ho, hli⟩ (j3 _ _ _ hh) j4⟩

/-- The sources of the proxy hold no state proxy: nothing has been read or written through it, apart from primitives. -/
def Blank (E : Env P) (h : H P) (σ : Nat → SV P) (i : Nat) : Prop := ∀ r, prxAt h i = some r → ∀ k s, (k, s) ∈ r.sources →
  ∀ A : Area, InS E A (σ s) ∧ InS E A (M.initOf h.inits s)

/-- After a read of a path through `b`, statements on paths that start at `a` stay among `a` and the proxies that they create. -/
theorem other_ran (hE : EnvOk E) (hF : Plain E) (hL : TLaws E.T) {a b : Nat} (hab : a ≠ b) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) (hc : Clean E h.objs)
    (ha : a < h.prx.length) (hb : b < h.prx.length) (hba : Blank E h σ a) (hbb : Blank E h σ b) {ks : List PKey} {w : XJ P} {h1 : H P}
    (hr : Reads E eq σ h (.prx b) ks w h1) {as : List (PAct P)} (hv : ∀ x ∈ as, proxyOf E x.value = none) :
    Ok E h1 σ ∧ Ran E eq (fun j => j = a ∨ h1.prx.length ≤ j) h1 σ (runP E (.prx a) as h1) := by
  let D : Nat → Prop := fun j => j = b ∨ h.prx.length ≤ j
  have hDn : ¬ ∀ j, D j := fun hh => (hh a).elim hab (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ha h))
  have iD : Inside E D h σ := ⟨hk, fun i r hr hi k s hs => by
    rcases hi with hi | hi
    · rw [hi] at hr; exact hbb r hr k s hs _
    · exact absurd (prxAt_lt hr) (Nat.not_lt.2 hi), fun j hj => .inr hj, hc⟩
  obtain ⟨j1, j2, _, j4⟩ := hr.seen hE hF hL hDn iD (fun m hm => by cases hm; exact .inl rfl)
  have hra : ∀ r, prxAt h1 a = some r → prxAt h a = some r := fun r hr => by
    obtain ⟨r0, h0⟩ : ∃ r0, prxAt h a = some r0 := ⟨_, List.getElem?_eq_getElem ha⟩
    have := j2.other a r0 h0 (fun hh => hh.elim hab (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ha h)))
    rw [hr] at this; cases this; exact h0
  let C : Nat → Prop := fun j => j = a ∨ h1.prx.length ≤ j
  have hb1 : b < h1.prx.length := Nat.lt_of_lt_of_le hb j2.len
  have hCn : ¬ ∀ j, C j := fun hh => (hh b).elim (Ne.symm hab) (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hb1 h))
  have iC : Inside E C h1 σ := ⟨j1.ok, fun i r hr hi k s hs => by
    rcases hi with rfl | hi
    · have h0 := hra r hr
      obtain ⟨b1, b2⟩ := hba r h0 k s hs (region C)
      refine ⟨b1, ?_⟩
      obtain ⟨l, h3, h4⟩ := j2.inits
      rw [h3, initOf_append s h.nsrc (hk.wf.srcs s ((allSrcs_mem h0).2 _ hs)).2 _ _ (fun q hq => (h4 q hq).1)]
      exact b2
    · exact absurd (prxAt_lt hr) (Nat.not_lt.2 hi), fun j hj => .inr hj, j1.clean⟩
  exact ⟨j1.ok, runP_region (eq := eq) hE hF hCn (p := .prx a) (fun m hm => by cases hm; exact .inl rfl) as hv iC⟩

/-- **The changes made through one proxy are not observed through the other** (req state.proxy.distinct), at any depth. `a` and `b` are two state
  proxies through which nothing has been read yet. The program reads a path of data properties through `b` (`Reads`: `w` is the value), and then
  performs any statements on paths that start at `a`: reads, assignments of values that are no state proxies, deletions, `push`. The
  same path read through `b` afterwards gives the same value, and the read changes nothing. Moreover no property source and no
  [[Version]] of a proxy that the path visits is changed. -/
theorem independent (hE : EnvOk E) (hF : Plain E) (hL : TLaws E.T) {a b : Nat} (hab : a ≠ b) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) (hc : Clean E h.objs)
    (ha : a < h.prx.length) (hb : b < h.prx.length) (hba : Blank E h σ a) (hbb : Blank E h σ b) {ks : List PKey} {w : XJ P} {h1 : H P}
    (hr : Reads E eq σ h (.prx b) ks w h1) {as : List (PAct P)} (hv : ∀ x ∈ as, proxyOf E x.value = none) :
    let q := (runP E (.prx a) as h1).exec eq σ
    (∃ B, (walk E ks (.prx b) q.1.mem).exec eq q.2.2 = (.ok w q.1.mem, B, q.2.2)) ∧
      ∃ D : Nat → Prop, D b ∧ Seen E D h1 σ (.prx b) ks w ∧ ∀ j r, D j → prxAt h1 j = some r → prxAt q.1.mem j = some r ∧
        ∀ s, (s = r.version ∨ ∃ k, (k, s) ∈ r.sources) → ¬ (runP E (.prx a) as h1).Changes eq s σ := by
  intro q
  let D : Nat → Prop := fun j => j = b ∨ h.prx.length ≤ j
  have hDn : ¬ ∀ j, D j := fun hh => (hh a).elim hab (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ha h))
  have iD : Inside E D h σ := ⟨hk, fun i r hr hi k s hs => by
    rcases hi with hi | hi
    · rw [hi] at hr; exact hbb r hr k s hs _
    · exact absurd (prxAt_lt hr) (Nat.not_lt.2 hi), fun j hj => .inr hj, hc⟩
  obtain ⟨j1, j2, _, j4⟩ := hr.seen hE hF hL hDn iD (fun m hm => by cases hm; exact .inl rfl)
  let C : Nat → Prop := fun j => j = a ∨ h1.prx.length ≤ j
  have R : Ran E eq C h1 σ (runP E (.prx a) as h1) := (other_ran hE hF hL hab hk hc ha hb hba hbb hr hv).2
  have hb1 : b < h1.prx.length := Nat.lt_of_lt_of_le hb j2.len
  have hDC : ∀ j, (D j ∧ j < h1.prx.length) → ¬ C j := fun j ⟨h2, h3⟩ hh => by
    rcases hh with rfl | hh
    · exact h2.elim hab (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ha h))
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h3 hh)
  have hno : ∀ j r s, ¬ C j → prxAt h1 j = some r → s ∈ r.version :: r.sources.map (·.2) → ¬ (region C).Has h1 s := by
    intro j r s hj hr hs hh
    rcases hh with ⟨j', r', hr', h2⟩ | h2
    · have : j = j' := nodup_proxy j1.ok.wf hr hr' hs (by
        rcases h2 with ⟨_, h2⟩ | ⟨k', _, h2⟩
        · rw [h2]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, h2, rfl⟩))
      subst this
      rcases h2 with ⟨h2, _⟩ | ⟨_, h2, _⟩ <;> exact hj h2
    · exact h2
  have hlt : ∀ j r s, prxAt h1 j = some r → s ∈ r.version :: r.sources.map (·.2) → s < h1.nsrc := by
    intro j r s hr hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact (j1.ok.wf.srcs _ (allSrcs_mem hr).1).2
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
      exact (j1.ok.wf.srcs _ ((allSrcs_mem hr).2 x hx)).2
  have hold : ∀ i k x, ¬ C i → Holds h1 σ i k x → Holds q.1.mem q.2.2 i k x := by
    rintro i k x hi ⟨s, ⟨r, h2, h3, h4⟩, h5⟩
    have hm : s ∈ r.version :: r.sources.map (·.2) := List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, Rows46Gap.srcOf_mem _ _ _ h3, rfl⟩)
    have hq := (changes_or_same (eq := eq) s _ σ).resolve_left (R.quiet s h4 (hno i r s hi h2 hm))
    refine ⟨s, SrcAt.grow ⟨r, h2, h3, h4⟩ R.grow, ?_⟩
    obtain ⟨l, h6, h7⟩ := R.grow.inits
    rw [← h5]
    unfold val cur M.resolve
    show decode (match ((runP E (.prx a) as h1).exec eq σ).2.2 s with | .unset => _ | v => v) = _
    rw [hq]
    cases σ s <;> simp only
    show decode (M.initOf ((runP E (.prx a) as h1).exec eq σ).1.mem.inits s) = _
    rw [h6, initOf_append s h1.nsrc h4 _ _ (fun q hq => (h7 q hq).1)]
  have trans : ∀ {v w : XJ P} {ks : List PKey}, Seen E (fun j => D j ∧ j < h1.prx.length) h1 σ v ks w → Seen E (fun j => D j ∧ j < h1.prx.length) q.1.mem q.2.2 v ks w := by
    intro v w ks hs
    induction hs with
    | nil v => exact .nil v
    | cons h2 h3 h4 _ ih => exact .cons h2 h3 (hold _ _ _ (hDC _ h3) h4) ih
  refine ⟨(trans j4).walk, fun j => D j ∧ j < h1.prx.length, ⟨.inl rfl, hb1⟩, j4, fun j r hj hr => ⟨R.grow.other j r hr (hDC j hj), fun s hs => ?_⟩⟩
  have hm : s ∈ r.version :: r.sources.map (·.2) := by
    rcases hs with rfl | ⟨k, hs⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hs, rfl⟩)
  exact R.quiet s (hlt j r s hr hm) (hno j r s (hDC j hj) hr hm)

/-- A new state proxy is blank. -/
theorem blank_new {own : Bool} {v : XJ P} {h h' : H P} {σ : Nat → SV P} {r : PR P} (hk : Ok E h σ) (m : Made K own v h h' r) : Blank E h' σ h.prx.length := by
  intro r' hr k s hs A
  have : r' = r := by simp [prxAt, m.prx] at hr; exact hr.symm
  subst this
  rw [m.sources] at hs
  obtain ⟨p, hi⟩ := m.inits
  split at hs
  · rename_i harr
    obtain ⟨_, rfl⟩ : k = .length ∧ s = h.nsrc + 1 := by simpa using hs
    refine ⟨by rw [hk.fresh.unset _ (Nat.le_succ _)]; exact inS_unset, ?_⟩
    rw [hi]
    refine inS_initOf (Nat.le_succ _) _ _ hk.fresh.inits (fun q hq => ?_)
    simp only [harr, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact fun x hx => by cases hx
    · exact fun x hx => by cases hx; exact fun m hm => by cases hm
  · cases hs

/-- A proxy that another call of CreateStateProxy does not touch stays blank. -/
theorem blank_other {own : Bool} {v : XJ P} {h h' : H P} {σ : Nat → SV P} {r : PR P} (hk : Ok E h σ) (m : Made K own v h h' r) {i : Nat} (hi : i < h.prx.length)
    (hb : Blank E h σ i) : Blank E h' σ i := by
  intro r' hr k s hs A
  have hr' : prxAt h i = some r' := by
    simp only [prxAt] at hr ⊢; rw [m.prx, List.getElem?_append_left hi] at hr; exact hr
  obtain ⟨b1, b2⟩ := hb r' hr' k s hs A
  obtain ⟨p, h1⟩ := m.inits
  refine ⟨b1, ?_⟩
  rw [h1, initOf_append s h.nsrc (hk.wf.srcs s ((allSrcs_mem hr').2 _ hs)).2 _ _ (fun q hq => ?_)]
  · exact b2
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact Nat.le_refl _
    · split at hq
      · cases List.mem_singleton.1 hq; exact Nat.le_succ _
      · cases hq

theorem blank_inits {h h' : H P} {σ : Nat → SV P} (hk : Ok E h σ) (h1 : h'.prx = h.prx) (l : List (Nat × SV P)) (h2 : h'.inits = h.inits ++ l) (h3 : ∀ q ∈ l, h.nsrc ≤ q.1)
    {i : Nat} (hb : Blank E h σ i) : Blank E h' σ i := by
  intro r hr k s hs A
  have hr' : prxAt h i = some r := by simp only [prxAt] at hr ⊢; rw [h1] at hr; exact hr
  obtain ⟨b1, b2⟩ := hb r hr' k s hs A
  exact ⟨b1, by rw [h2, initOf_append s h.nsrc (hk.wf.srcs s ((allSrcs_mem hr').2 _ hs)).2 _ _ h3]; exact b2⟩

theorem ok_state (hE : EnvOk E) {v : XJ P} {h h' : H P} {s : Nat} {σ : Nat → SV P} (hk : Ok E h σ) (he : stateVar E false v h = .ret (.ok s h')) : Ok E h' σ := by
  have := hk.op (eq := fun _ _ _ => false) ((prm_good hE.good).stateVar false v h) ((prm_fresh hE.fresh).stateVar false v h)
  rw [he] at this; exact this

/-- `let x = $state(v)` for a proxyable `v`: the new variable holds a new proxy, which is blank; the other proxies stay blank. -/
theorem state_new (hE : EnvOk E) (hT : E.T = K.toT) (hKo : K.Ok) {v : XJ P} {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) (hp : Proxyable K h v) :
    ∃ s h', stateVar E false v h = .ret (.ok s h') ∧ s < h'.nsrc ∧ h.nsrc ≤ s ∧ h'.prx.length = h.prx.length + 1 ∧ h'.objs = h.objs ∧ val h' σ s = .prx h.prx.length ∧ Blank E h' σ h.prx.length ∧
      (∀ i, i < h.prx.length → Blank E h σ i → Blank E h' σ i) ∧ (∀ t, t < h.nsrc → val h' σ t = val h σ t) ∧
      ∃ r, prxAt h' h.prx.length = some r ∧ r.target = v ∧ r.isArray = K.isArray h v ∧
        (∀ k, (k ≠ .length ∨ K.isArray h v = false) → srcOf r.sources k = none) ∧ ∀ i, i < h.prx.length → prxAt h' i = prxAt h i := by
  obtain ⟨h0, r, e0, m⟩ := made hT hKo (inReaction h) hp
  have hk0 : Ok E h0 σ := by
    have := hk.op (eq := fun _ _ _ => false) (good_proxifyO E (inReaction h) v h) (fun eq σ => fresh_proxifyO E (inReaction h) v eq σ h)
    rw [e0] at this; exact this
  let h' : H P := { h0 with nsrc := h0.nsrc + 1, owned := if inReaction h0 then h0.owned ++ [h0.nsrc] else h0.owned, inits := h0.inits ++ [(h0.nsrc, .js (.prx h.prx.length))] }
  have e : stateVar E false v h = .ret (.ok h0.nsrc h') := by
    show M.bind (proxify E v) (fun pv => M.bind M.getH (fun h => M.newSrc (.js pv) (inReaction h))) h = _
    rw [bind_ret (show proxify E v h = _ from e0)]; rfl
  have hle : h.nsrc ≤ h0.nsrc := by rw [m.nsrc]; exact Nat.le_add_right _ _
  have hq : ∀ q ∈ [(h0.nsrc, (.js (.prx h.prx.length) : SV P))], h0.nsrc ≤ q.1 := fun q hq => by cases List.mem_singleton.1 hq; exact Nat.le_refl _
  refine ⟨h0.nsrc, h', e, Nat.lt_succ_self _, hle, by show h0.prx.length = _; rw [m.prx]; simp, m.objs, ?_, blank_inits (h' := h') hk0 rfl _ rfl hq (blank_new hk m),
    fun i hi hb => blank_inits (h' := h') hk0 rfl _ rfl hq (blank_other hk m hi hb), fun t ht => ?_, r, by show h0.prx[_]? = _; rw [m.prx]; simp, m.target, m.isArray,
    fun k hk' => ?_, fun i hi => by show h0.prx[_]? = _; rw [m.prx, List.getElem?_append_left hi]; rfl⟩
  · unfold val
    rw [new_cur (h' := h') hk0.fresh (inReaction h0) (.js (.prx h.prx.length)) rfl]; rfl
  · obtain ⟨p, h1⟩ := m.inits
    unfold val cur M.resolve
    cases σ t <;> simp only
    show decode (M.initOf (h0.inits ++ _) t) = _
    rw [initOf_append t h0.nsrc (Nat.lt_of_lt_of_le ht hle) _ _ hq, h1, initOf_append t h.nsrc ht _ _ (fun q hq => ?_)]
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Nat.le_refl _
    · split at hq
      · cases List.mem_singleton.1 hq; exact Nat.le_succ _
      · cases hq
  · rw [m.sources, m.isArray]
    rcases hk' with hk' | hk'
    · split
      · simp [srcOf, Ne.symm hk']
      · rfl
    · rw [hk']; rfl

/-- **Two `$state` declarations with one object** (req state.proxy.distinct): `let p = $state(v), q = $state(v)`. The variables `s` and `s'` hold
  different proxies `a` and `b`; the program reads any path of data properties through `b`, writes any paths through `a`, and reads the
  path through `b` again: the value is the same. By symmetry (`independent` holds for all `a ≠ b`) the same is true with the two
  exchanged. -/
theorem distinct_states (hE : EnvOk E) (hF : Plain E) (hT : E.T = K.toT) (hKo : K.Ok) {v : XJ P} {h : H P} {σ : Nat → SV P} (hk : Ok E h σ)
    (hc : Clean E h.objs) (hp : Proxyable K h v) :
    ∃ a b s s' h1 h2, a ≠ b ∧ s ≠ s' ∧ stateVar E false v h = .ret (.ok s h1) ∧ stateVar E false v h1 = .ret (.ok s' h2) ∧
      val h2 σ s = .prx a ∧ val h2 σ s' = .prx b ∧
      ∀ p q, (p = a ∧ q = b ∨ p = b ∧ q = a) → ∀ ks w h3, Reads E eq σ h2 (.prx q) ks w h3 → ∀ as : List (PAct P), (∀ x ∈ as, proxyOf E x.value = none) →
        let c := (runP E (.prx p) as h3).exec eq σ
        ∃ B, (walk E ks (.prx q) c.1.mem).exec eq c.2.2 = (.ok w c.1.mem, B, c.2.2) := by
  have hL : TLaws E.T := by rw [hT]; exact Heap.laws K
  obtain ⟨s, h1, e1, a1, _, a2, a3, a4, a5, _, _, _⟩ := state_new hE hT hKo hk hp
  have hk1 := ok_state hE hk e1
  have hm : StateExt.Mono E h h1 := by have := (prm_good hE.good).stateVar false v h hk.wf; rw [e1] at this; exact this.2
  obtain ⟨s', h2, e2, b1, b0, b2, b3, b4, b5, b6, b7, _⟩ := state_new hE hT hKo hk1 (hp.mono hm hKo)
  have hk2 := ok_state hE hk1 e2
  have hne : h.prx.length ≠ h1.prx.length := by rw [a2]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
  have hla : h.prx.length < h2.prx.length := by rw [b2, a2]; omega
  have hlb : h1.prx.length < h2.prx.length := by rw [b2]; omega
  have hba := b6 h.prx.length (by rw [a2]; exact Nat.lt_succ_self _) a5
  have hc2 : Clean E h2.objs := by rw [b3, a3]; exact hc
  refine ⟨_, _, s, s', h1, h2, hne, Nat.ne_of_lt (Nat.lt_of_lt_of_le a1 b0), e1, e2, (b7 s a1).trans a4, b4, fun p q hpq ks w h3 hr as hv => ?_⟩
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (independent hE hF hL hne hk2 hc2 hla hlb hba b5 hr hv).1
  · exact (independent hE hF hL (Ne.symm hne) hk2 hc2 hlb hla b5 hba hr hv).1

/-- **The writes through one proxy re-run no reaction that depends only on the other** (req state.proxy.distinct): on the machine, a script or an event
  handler that performs statements on paths that start at the proxy `a` schedules no effect whose dependencies are sources of proxies
  outside a closed set `C` that has `a`, or other sources that exist and belong to no proxy of `C`. -/
theorem independent_quiet (hE : EnvOk E) (hF : Plain E) {g : Graph (SV P)} {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h) {C : Nat → Prop} (hn : ¬ ∀ j, C j)
    (hi : Inside E C (endRun h) st.src.val) {a : Nat} (ha : C a) {as : List (PAct P)} (hv : ∀ x ∈ as, proxyOf E x.value = none) {e : Nat}
    (hd : StateExt.Rows46Fin.SrcDeps st e (fun s => s ≠ cell ∧ s < h.nsrc ∧ ¬ (region C).Has (endRun h) s)) (hs : e ∈ (topRun g (top (runP E (.prx a) as)) st).sched) : e ∈ st.sched := by
  have R := runP_region (eq := g.srcEquals) hE hF hn (p := .prx a) (fun m hm => by cases hm; exact ha) as hv hi
  exact StateExt.Rows46Fin.top_quiet st h hm _ e (fun d hdm => by
    obtain ⟨x, h1, h2, h3, h4⟩ := hd d hdm
    exact ⟨x, h1, h2, R.quiet x h3 h4⟩) hs

end SvelteReactivity.Pkg04State07
