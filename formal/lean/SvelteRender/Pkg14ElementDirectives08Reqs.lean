/-
  Annex D.6 (SvelteRender), work package 14-element-directives-08: the requirements of attachment keys,
  spread attachments and attachments on components, for every oracle, template, scope and sequence of
  operations, with or without an error boundary.

  * attach.key: `key_mount`, `kid_runs_as_tag`, `key_no_attribute`; attach.key.update: `key_update_same`,
    `key_update_other`, `key_update_falsy`, `key_update_throws`;
  * attach.component.prop: `component_prop`, `component_keys_instance`; attach.component.spread:
    `component_spread`, `component_destroy`, `component_swap`; attach.component.update:
    `component_update`; attach.component.stable: `component_stable`, `component_stable_many`,
    `component_stable_throws`; attach.component.unused: `component_unused`.

  The theorems about a flush are about a page `Steady`; `steady_run` gives that for the pages of `run`.
-/
import SvelteRender.Pkg14ElementDirectives08Life
import SvelteRender.Pkg14ElementDirectives07Reqs

namespace SvelteRender.Pkg14ElementDirectives08

open SvelteCore
open SvelteStatic (Mode)
open SvelteRender.Integ (PKey getP)
open SvelteRender.Pkg14ElementDirectives05 (HM hostH)
open SvelteRender.Pkg14ElementDirectives07 (Ev Deps Phase callClean changed assign notifies Laws)

section
variable {V H : Type} {W : World V H}

/-! ## The call of an attachment -/

/-- The attachment `v` is called once, with undefined as this value and « el », and returns; `g` is the
    returned function, if it is callable (sec-applyattachment step 3.e.i, attach.call, attach.cleanup). -/
def Called (W : World V H) (sc : Scope V) (el v : V) (evs : List (Ev V)) (g : Option V) : Prop :=
  ∃ h r h', (W.O.call (hostH sc) v W.O.undefined [el] : HM V H V) h = (.ok r, h') ∧
    evs = [.call v W.O.undefined [el], .ret r (W.O.isCallable h' r)] ∧
    g = if W.O.isCallable h' r then some r else none

/-- A value is applied as an attachment (sec-applyattachment step 3.e): it is called if it is truthy, and
    nothing happens otherwise. -/
def Does (W : World V H) (sc : Scope V) (el v : V) (evs : List (Ev V)) (g : Option V) : Prop :=
  if W.O.toBoolean v then Called W sc el v evs g else evs = [] ∧ g = none

/-- The same for a property value: the function `PV.wrap` evaluates the attachment expression first. -/
def Applies (W : World V H) (sc : Scope V) (el : V) (n : PV V) (evs : List (Ev V)) (g : Option V) : Prop :=
  match n with
  | .js v => Called W sc el v evs g
  | .wrap _ e => ∃ v h h', (W.O.evaluate (hostH sc) e : HM V H V) h = (.ok v, h') ∧ Does W sc el v evs g

theorem callAtt_called {sc : Scope V} {el v : V} {h : H} (hok : (callAtt W sc el v h).err = none) :
    Called W sc el v (callAtt W sc el v h).evs (callAtt W sc el v h).clean := by
  unfold callAtt at hok ⊢
  split at hok
  · rename_i hc
    rw [ite_eq_left hc]
    cases hr : (W.O.call (hostH sc) v W.O.undefined [el] : HM V H V) h with
    | mk r h' =>
      rw [hr] at hok
      cases r with
      | error e => cases hok
      | ok r => exact ⟨h, r, h', hr, rfl, rfl⟩
  · cases hok

theorem callPV_applies {sc : Scope V} {el : V} {n : PV V} {h : H} (hok : (callPV W sc el n h).err = none) :
    Applies W sc el n (callPV W sc el n h).evs (callPV W sc el n h).clean := by
  cases n with
  | js v => exact callAtt_called hok
  | wrap k e =>
    unfold callPV at hok ⊢
    dsimp only at hok ⊢
    unfold Applies Does
    cases hr : (W.O.evaluate (hostH sc) e : HM V H V) h with
    | mk r h' =>
      rw [hr] at hok
      cases r with
      | error e => cases hok
      | ok v =>
        dsimp only at hok ⊢
        refine ⟨v, h, h', hr, ?_⟩
        by_cases hv : W.O.toBoolean v = true
        · rw [ite_eq_left hv] at hok
          rw [ite_eq_left hv, ite_eq_left hv]
          exact callAtt_called hok
        · rw [ite_eq_right hv, ite_eq_right hv]
          exact ⟨rfl, rfl⟩

theorem runKid_applies {sc : Scope V} {el : V} {c : Kid V} {h : H} (hok : (runKid W sc el c h).err = none) :
    ∃ evs, (runKid W sc el c h).evs = evClean W c.clean ++ evs ∧
      Applies W sc el c.fn evs (runKid W sc el c h).clean := by
  unfold runKid at hok ⊢
  dsimp only at hok ⊢
  split at hok
  · cases hok
  · rename_i ht
    exact ⟨_, by rw [callClean_evs], callPV_applies hok⟩

/-- **The effect of an attachment under a key is that of an attach tag** (attach.component.spread, attach.key):
    a run does what `runTag` of package 14-element-directives-07 does for an attach tag of an element whose
    expression has the value `v`, also when something throws. -/
theorem kid_runs_as_tag (sc : Scope V) (el v : V) (c : Kid V) (h : H) (e : Js) (d : Bool) (hf : c.fn = .js v) :
    let r := Pkg14ElementDirectives07.runTag W.O (hostH sc) el ⟨e, v, some ⟨v, c.clean, d⟩⟩ h
    (runKid W sc el c h).evs = r.evs ∧ (runKid W sc el c h).heap = r.heap ∧ (runKid W sc el c h).err = r.err ∧
      (runKid W sc el c h).clean = r.att.cleanup? := by
  unfold runKid Pkg14ElementDirectives07.runTag
  dsimp only
  rw [hf]
  cases (callClean W.O (hostH sc) c.clean h).2.2 with
  | some x => exact ⟨rfl, rfl, rfl, rfl⟩
  | none =>
    dsimp only [callPV]
    unfold callAtt
    split
    · split
      · rename_i hr; simp [hr, Pkg14ElementDirectives07.Att.cleanup?]
      · rename_i hr; simp [hr, Pkg14ElementDirectives07.Att.cleanup?]
    · exact ⟨by simp, rfl, rfl, rfl⟩

/-! ## The attachments under a key, in a flush -/

/-- What ApplySpreadAttachments and the `user` effects do to the attachment `x`, whose effect and events were
    `s`, when nothing throws. -/
theorem pass_view {b : Bool} {cs : List String} {r : Page V H} {x : Nat × Nat} {prev : Option (Obj V)} {next : Obj V}
    {s : Option (Kid V) × List (Ev V)} (hr : Listed r) (hv : r.view x = attTrans W x prev next s)
    (h1 : (exec W b (userPass W cs r) r).2 = none) (h2 : (exec W b (userPass W cs r) r).1.phase ≠ .gone) :
    (gone W next x.2 = true → (exec W b (userPass W cs r) r).1.view x = tear W s) ∧
    (∀ n, getP next (.att x.2) = some n → truthy W n = true → isNew W prev x.2 n = true →
      ∃ evs g own, Applies W r.sc (W.el x.1) n evs g ∧ (exec W b (userPass W cs r) r).1.view x =
        (some ⟨x, n, g, own, false⟩, s.2 ++ evClean W (s.1.bind (·.clean)) ++ evs)) ∧
    (∀ n, getP next (.att x.2) = some n → truthy W n = true → isNew W prev x.2 n = false →
      ((∀ c, s.1 = some c → wants W cs c = false) → (exec W b (userPass W cs r) r).1.view x = s) ∧
      ∀ c, s.1 = some c → wants W cs c = true → ∃ evs g own, Applies W r.sc (W.el x.1) c.fn evs g ∧
        (exec W b (userPass W cs r) r).1.view x =
          (some ⟨x, c.fn, g, own, false⟩, s.2 ++ evClean W c.clean ++ evs)) := by
  have hu := userPass_view hr x h1 h2
  have key : ∀ t : Option (Kid V) × List (Ev V), r.view x = t →
      match t.1 with
      | none => (exec W b (userPass W cs r) r).1.view x = t
      | some c => if wants W cs c then ∃ evs g own, Applies W r.sc (W.el x.1) c.fn evs g ∧
          (exec W b (userPass W cs r) r).1.view x = (some ⟨x, c.fn, g, own, false⟩, t.2 ++ evClean W c.clean ++ evs)
        else (exec W b (userPass W cs r) r).1.view x = t := by
    intro t ht
    have hk : r.kidAt x = t.1 := congrArg Prod.fst ht
    have hl : r.logAt x = t.2 := congrArg Prod.snd ht
    rw [hk] at hu
    cases h : t.1 with
    | none => rw [h] at hu; exact hu.trans ht
    | some c =>
      rw [h] at hu
      dsimp only at hu ⊢
      split
      · rename_i hw
        rw [ite_eq_left hw] at hu
        obtain ⟨h', he, hu⟩ := hu
        obtain ⟨evs, h3, h4⟩ := runKid_applies he
        exact ⟨evs, _, _, h4, by rw [hu, h3, hl, List.append_assoc]⟩
      · rename_i hw
        rw [ite_eq_right hw] at hu
        exact hu.trans ht
  have key := key _ hv
  refine ⟨fun hg => ?_, fun n hn ht hi => ?_, fun n hn ht hi => ?_⟩
  · have ha : attTrans W x prev next s = tear W s := by
      unfold attTrans
      unfold gone at hg
      cases hn : getP next (.att x.2) with
      | none => rfl
      | some n =>
        rw [hn] at hg
        have : truthy W n = false := by simpa using hg
        simp [this]
    rw [ha] at key
    exact key
  · have ha : attTrans W x prev next s = (some ⟨x, n, none, [], true⟩, (tear W s).2) := by
      unfold attTrans
      rw [hn]
      simp [ht, hi]
    rw [ha] at key
    have hw : wants W cs ⟨x, n, none, [], true⟩ = true := by simp [wants]
    dsimp only at key
    rw [ite_eq_left hw] at key
    obtain ⟨evs, g, own, h3, h4⟩ := key
    exact ⟨evs, g, own, h3, by rw [h4]; simp [evClean, tear]⟩
  · have ha : attTrans W x prev next s = s := by
      unfold attTrans
      rw [hn]
      simp [ht, hi]
    rw [ha] at key
    refine ⟨fun hc => ?_, fun c hc hw => ?_⟩
    · cases h : s.1 with
      | none => rw [h] at key; exact key
      | some c =>
        rw [h] at key
        dsimp only at key
        rwa [ite_eq_right (by rw [hc c h]; simp)] at key
    · rw [hc] at key
      dsimp only at key
      rwa [ite_eq_left hw] at key

theorem flush_quiet {b : Bool} {cs : List String} {p : Page V H} (h1 : (flush W b cs p).2 = none)
    (h2 : (flush W b cs p).1.phase = .shown) : (refresh W b (stale W cs) p).2 = none ∧
      (refresh W b (stale W cs) p).1.phase = .shown ∧
      flush W b cs p = exec W b (userPass W cs (refresh W b (stale W cs) p).1) (refresh W b (stale W cs) p).1 := by
  unfold flush at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  split at h1
  · rename_i h3 h4; exact ⟨h3, h4, rfl⟩
  · rename_i hn
    split at h2
    · rename_i h4; exact absurd h4 (hn h1)
    · exact absurd h2 (hn h1)

theorem mount_quiet {b : Bool} {p : Page V H} {T : Tmpl Js}
    (h2 : (mountOn W b p T).1.phase = .shown) : (refresh W b (fun _ => true) (p.enter W T)).2 = none ∧
      (refresh W b (fun _ => true) (p.enter W T)).1.phase = .built ∧
      mountOn W b p T = exec W b (userPass W [] { (refresh W b (fun _ => true) (p.enter W T)).1 with phase := .shown })
        { (refresh W b (fun _ => true) (p.enter W T)).1 with phase := .shown } := by
  unfold mountOn at h2 ⊢
  dsimp only at h2 ⊢
  split at h2
  · rename_i h3 h4; exact ⟨h3, h4, rfl⟩
  · cases h2

/-! ## The merged objects of the page -/

/-- What a step does to the element at position `j`. -/
def hostStep (W : World V H) (j : Nat) (s : HostSt V) : Cmd V → HostSt V
  | .merge i o => if i = j then ⟨some o, Unify.Spread.apply W.so W.ek s.dom.1 s.dom.2 (strs o)⟩ else s
  | _ => s

theorem doCmd_host (p : Page V H) (c : Cmd V) (j : Nat) :
    (doCmd W p c).1.hosts[j]? = p.hosts[j]?.map (fun s => hostStep W j s c) := by
  have hs : p.hosts[j]? = p.hosts[j]?.map (fun s => s) := by simp
  have hd : ∀ y, (destroyAt W p y).1.hosts = p.hosts := by intro y; unfold destroyAt; split <;> rfl
  cases c with
  | merge i o =>
    show (p.hosts.modify i _)[j]? = _
    rw [List.getElem?_modify]
    cases p.hosts[j]? with
    | none => rfl
    | some s =>
      by_cases h : i = j <;> simp [hostStep, h]
  | destroy y => exact (congrArg (·[j]?) (hd y)).trans hs
  | apply y n =>
    refine Eq.trans ?_ hs
    unfold doCmd; dsimp only
    split <;> exact congrArg (·[j]?) (hd y)
  | run y => unfold doCmd; dsimp only; split <;> exact hs

/-- Whether a step gives the element at position `j` its new merged object. -/
def Cmd.merges (j : Nat) : Cmd V → Bool
  | .merge i _ => decide (i = j)
  | _ => false

theorem doAll_host (j : Nat) : ∀ (cs : List (Cmd V)) (p : Page V H),
    (doAll W cs p).hosts[j]? = p.hosts[j]?.map (fun s => (cs.filter (Cmd.merges j)).foldl (hostStep W j) s)
  | [], p => by show p.hosts[j]? = _; simp
  | c :: cs, p => by
    show (doAll W cs (doCmd W p c).1).hosts[j]? = _
    rw [doAll_host j cs, doCmd_host, Option.map_map]
    congr 1
    funext s
    cases h : c.merges j with
    | true => rw [List.filter_cons_of_pos h]; rfl
    | false =>
      rw [List.filter_cons_of_neg (by simp [h])]
      have : hostStep W j s c = s := by
        cases c with
        | merge i o =>
          have hi : ¬ i = j := by simpa [Cmd.merges] using h
          exact ite_eq_right hi
        | _ => rfl
      show List.foldl _ (hostStep W j s c) _ = _
      rw [this]

theorem planHost_merges (p : Page V H) (i j : Nat) (prev : Option (Obj V)) (next : Obj V) :
    (planHost W p i prev next).filter (Cmd.merges j) = if i = j then [.merge i next] else [] := by
  unfold planHost
  have : (planAtt W (p.hb + i) prev next ((p.keys.filter (·.1 = p.hb + i)).map (·.2))).filter (Cmd.merges j) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    unfold planAtt at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; simp [Cmd.merges]
    · obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hc
      unfold planProp at hq
      split at hq
      · split at hq
        · rw [List.mem_singleton] at hq; subst hq; simp [Cmd.merges]
        · cases hq
      · cases hq
  by_cases h : i = j
  · rw [List.filter_cons_of_pos (by simp [Cmd.merges, h]), this, ite_eq_left h]
  · rw [List.filter_cons_of_neg (by simp [Cmd.merges, h]), this, ite_eq_right h]

theorem exec_runs_hosts (b : Bool) (cs : List String) (p : Page V H) (h1 : (exec W b (userPass W cs p) p).2 = none)
    (h2 : (exec W b (userPass W cs p) p).1.phase ≠ .gone) : (exec W b (userPass W cs p) p).1.hosts = p.hosts := by
  rw [(exec_quiet b _ p h1 h2).2, userPass_ids]
  generalize (p.kids.filter (wants W cs)).map (·.id) = ids
  unfold doAll
  induction ids generalizing p with
  | nil => rfl
  | cons y ids ih =>
    rw [List.map_cons, List.foldl_cons]
    exact (exec_runs_aux ids _).trans (by unfold doCmd; dsimp only; split <;> rfl)
where
  exec_runs_aux : ∀ (ids : List (Nat × Nat)) (p : Page V H),
      ((ids.map Cmd.run).foldl (fun p c => (doCmd W p c).1) p).hosts = p.hosts
    | [], _ => rfl
    | y :: ids, p => by
      rw [List.map_cons, List.foldl_cons, exec_runs_aux ids]
      unfold doCmd; dsimp only; split <;> rfl

/-- After the `block` effects each element has its new merged object as `previous`, and the attributes that
    ApplySpreadAttributes made from it. -/
theorem refresh_host {b : Bool} {sel : Site → Bool} {p : Page V H} {j : Nat} {s : HostSt V} {next : Obj V}
    (h1 : (refresh W b sel p).2 = none) (h2 : (refresh W b sel p).1.phase ≠ .gone) (hs : p.hosts[j]? = some s)
    (hn : (hostObjs W (evalSites W p.sc p.base sel p.tmpl.sites p.vals p.heap).1 p.base p.tmpl)[j]? = some next) :
    (refresh W b sel p).1.hosts[j]? = some ⟨some next, Unify.Spread.apply W.so W.ek s.dom.1 s.dom.2 (strs next)⟩ := by
  unfold refresh at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  split at h1
  · rename_i e hr
    rw [hr] at h2
    rcases fail_ends (W := W) b (evaled W sel p) e with h | h
    · exact absurd h1 h
    · exact absurd h h2
  · rename_i hr
    rw [hr] at h2
    dsimp only at h2
    rw [(exec_quiet b _ _ h1 h2).2, doAll_host]
    show p.hosts[j]?.map _ = _
    rw [hs, Option.map_some]
    congr 1
    unfold blockPass
    have := flatMap_at (fun q : (HostSt V × Obj V) × Nat => planHost W (evaled W sel p) q.2 q.1.1.obj q.1.2)
      (Cmd.merges j) j (p.hosts.zip (hostObjs W (evaled W sel p).vals p.base p.tmpl)) 0 (s, next)
      (by rw [List.getElem?_zip_eq_some]; exact ⟨hs, hn⟩) (by
        intro q hq
        rw [planHost_merges, ite_eq_right (by omega)])
    rw [this, planHost_merges, ite_eq_left (by simp)]
    simp [hostStep]

/-! ## attach.key: attributes -/

/-- An object without its Symbol-keyed properties. -/
def dropSymbols (o : Obj V) : Obj V := o.filter (fun p => match p.1 with | .str _ => true | _ => false)

theorem strs_dropSymbols (o : Obj V) : strs (dropSymbols o) = strs o := by
  unfold strs dropSymbols
  induction o with
  | nil => rfl
  | cons p o ih =>
    obtain ⟨q, n⟩ := p
    cases q with
    | str s => rw [List.filter_cons_of_pos (by rfl), List.filterMap_cons, List.filterMap_cons, ih]
    | _ => rw [List.filter_cons_of_neg (by simp), ih]; rfl

/-- The attributes of an element are those that ApplySpreadAttributes makes from a sequence of objects. -/
def Drawn (W : World V H) (s : HostSt V) : Prop :=
  ∃ os : List (Obj V), s.dom = Unify.Spread.runs W.so W.ek (os.map strs)

theorem drawn_closed : Closed W (fun p : Page V H => ∀ s ∈ p.hosts, Drawn W s) where
  destroy p y h := by
    have : (doCmd W p (.destroy y)).1.hosts = p.hosts := by unfold doCmd destroyAt; dsimp only; split <;> rfl
    rw [this]; exact h
  handled _ _ h := h
  phase _ _ h := h
  drop _ h := h

theorem drawn_cmd (p : Page V H) (c : Cmd V) (h : ∀ s ∈ p.hosts, Drawn W s) : ∀ s ∈ (doCmd W p c).1.hosts, Drawn W s := by
  intro s hs
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
  rw [doCmd_host, Option.map_eq_some_iff] at hj
  obtain ⟨t, ht, rfl⟩ := hj
  obtain ⟨os, ho⟩ := h t (List.mem_of_getElem? ht)
  cases c with
  | merge i o =>
    unfold hostStep
    dsimp only
    split
    · refine ⟨os ++ [o], ?_⟩
      show Unify.Spread.apply _ _ _ _ _ = _
      rw [ho]
      unfold Unify.Spread.runs
      rw [List.map_append, List.foldl_append]
      rfl
    · exact ⟨os, ho⟩
  | _ => exact ⟨os, ho⟩

theorem drawn_refresh (b : Bool) (sel : Site → Bool) (p : Page V H) (h : ∀ s ∈ p.hosts, Drawn W s) :
    ∀ s ∈ (refresh W b sel p).1.hosts, Drawn W s := by
  unfold refresh
  dsimp only
  split
  · exact fail_closed drawn_closed b (evaled W sel p) _ h
  · exact exec_closed drawn_closed b _ (evaled W sel p) (fun c _ q hq => drawn_cmd q c hq) h

theorem drawn_mount (b : Bool) (p : Page V H) (T : Tmpl Js) : ∀ s ∈ (mountOn W b p T).1.hosts, Drawn W s := by
  have h := drawn_refresh (W := W) b (fun _ => true) (p.enter W T) (by
    intro s hs
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
    exact ⟨[], rfl⟩)
  unfold mountOn
  dsimp only
  split
  · exact exec_closed drawn_closed b _ _ (fun c _ q hq => drawn_cmd q c hq) h
  · exact h

theorem drawn_step (b : Bool) (m : Mode) (a : Act V) (p : Page V H) (h : ∀ s ∈ p.hosts, Drawn W s) :
    ∀ s ∈ (step W b m p a).1.hosts, Drawn W s := by
  cases a with
  | write sets =>
    unfold step; dsimp only
    split
    · unfold flush; dsimp only
      split
      · exact exec_closed drawn_closed b _ _ (fun c _ q hq => drawn_cmd q c hq) (drawn_refresh b _ _ h)
      · exact drawn_refresh b _ _ h
    · exact h
  | remove => exact remove_closed drawn_closed b p h
  | unmount => exact remove_closed drawn_closed false p h
  | swap T =>
    unfold step; dsimp only
    split
    · split
      · exact drawn_mount b _ T
      · exact remove_closed drawn_closed b p h
    · exact h

theorem drawn_steps (b : Bool) (m : Mode) : ∀ (as : List (Act V)) (p : Page V H), (∀ s ∈ p.hosts, Drawn W s) →
    ∀ s ∈ (steps W b m p as).1.hosts, Drawn W s
  | [], _, h => h
  | a :: as, p, h => drawn_steps b m as _ (drawn_step b m a p h)

/-- **A property under a Symbol key is not set as an attribute** (attach.key), on every page: the element is
    what ApplySpreadAttributes makes from the merged objects without their Symbol-keyed properties, and each
    content attribute comes from a String key of one of them, to which it is the normalized name. -/
theorem key_no_attribute (b : Bool) (m : Mode) (T : Tmpl Js) (sc : Scope V) (h : H) (k0 : Nat) (as : List (Act V))
    {s : HostSt V} (hs : s ∈ (run W b m T sc h k0 as).1.hosts) :
    ∃ os : List (Obj V), s.dom = Unify.Spread.runs W.so W.ek (os.map strs) ∧
      s.dom = Unify.Spread.runs W.so W.ek ((os.map dropSymbols).map strs) ∧
      ∀ name v, s.dom.1.attrs name = some v → ∃ k, W.ek.norm k = name ∧ ∃ o ∈ os, k ∈ objectKeys o := by
  obtain ⟨os, ho⟩ := drawn_steps b m as _ (drawn_mount b (blank W sc h k0) T) s hs
  refine ⟨os, ho, ?_, fun name v hv => ?_⟩
  · rw [ho, List.map_map]
    congr 1
    exact List.map_congr_left (fun o _ => (strs_dropSymbols o).symm)
  · rw [ho] at hv
    obtain ⟨k, hk, hg⟩ := Unify.Spread.spread_attrs_reach _ _ _ _ _ hv
    refine ⟨k, hg.1.symm, ?_⟩
    simp only [Unify.Spread.seqKeys, List.mem_flatMap, List.mem_map] at hk
    obtain ⟨l, ⟨o, hoo, rfl⟩, ⟨q, hq, rfl⟩⟩ := hk
    refine ⟨o, hoo, ?_⟩
    unfold strs at hq
    unfold objectKeys
    rw [List.mem_filterMap] at hq ⊢
    obtain ⟨⟨a, n⟩, hp, he⟩ := hq
    refine ⟨_, hp, ?_⟩
    split at he
    · rename_i heq
      cases he
      rw [Prod.mk.injEq] at heq
      dsimp only
      rw [heq.1]
    · cases he

/-! ## attach.key and attach.key.update -/

theorem hostObjs_get {vals : Nat → PV V} {b j : Nat} {T : Tmpl Site} {next : Obj V}
    (h : (hostObjs W vals b T)[j]? = some next) : ∃ g, T.hosts[j]? = some g ∧
      next = hostObj W vals (propsAt (propsOf W vals b T.comps) (some g.owner)) g.parts := by
  unfold hostObjs at h
  rw [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g, h1, h2.symm⟩

theorem hostObjs_some {vals : Nat → PV V} {b j : Nat} {T : Tmpl Site} {g : Host Site} (h : T.hosts[j]? = some g) :
    (hostObjs W vals b T)[j]? = some (hostObj W vals (propsAt (propsOf W vals b T.comps) (some g.owner)) g.parts) := by
  unfold hostObjs
  rw [List.getElem?_map, h]; rfl

/-- The merged objects of a page after a mount or a flush are those of the values of the expressions. -/
def InObj (W : World V H) (p : Page V H) (j : Nat) (next : Obj V) : Prop :=
  (hostObjs W p.vals p.base p.tmpl)[j]? = some next ∧ p.hosts[j]?.bind (·.obj) = some next

/-- What a mount does to the attachments of its elements. -/
theorem mount_view {b : Bool} {p : Page V H} {T : Tmpl Js} (hp : Core p) (h1 : (mountOn W b p T).2 = none)
    (h2 : (mountOn W b p T).1.phase = .shown) {j : Nat} {g : Host Site} (hg : (number T).1.hosts[j]? = some g) :
    ∃ next, InObj W (mountOn W b p T).1 j next ∧ ∀ k,
      (gone W next k = true → (mountOn W b p T).1.view ((mountOn W b p T).1.att j k) = (none, [])) ∧
      ∀ n, getP next (.att k) = some n → truthy W n = true → ∃ evs g own,
        Applies W (mountOn W b p T).1.sc (W.el ((mountOn W b p T).1.hb + j)) n evs g ∧
        (mountOn W b p T).1.view ((mountOn W b p T).1.att j k) =
          (some ⟨(mountOn W b p T).1.att j k, n, g, own, false⟩, evs) := by
  obtain ⟨h3, h4, h5⟩ := mount_quiet h2
  rw [h5] at h1 h2 ⊢
  have he := enter_core (W := W) T hp
  have hh := enter_hosts (W := W) p T
  have hf := frame_parts (refresh_frame (W := W) b (fun _ => true) (p.enter W T))
  have hc := refresh_core (W := W) (b := b) (sel := fun _ => true) he hh.1
  generalize hr : refresh W b (fun _ => true) (p.enter W T) = r at *
  have hs : (p.enter W T).hosts[j]? = some ⟨none, Unify.Spread.ElS.init, []⟩ := by
    show ((number T).1.hosts.map _)[j]? = _
    rw [List.getElem?_map, hg]; rfl
  have hn := hostObjs_some (W := W) (vals := (evalSites W (p.enter W T).sc (p.enter W T).base (fun _ => true)
    (p.enter W T).tmpl.sites (p.enter W T).vals (p.enter W T).heap).1) (b := (p.enter W T).base) (T := (p.enter W T).tmpl) hg
  generalize hnx : hostObj W _ _ g.parts = next at hn
  have h4' : (refresh W b (fun _ => true) (p.enter W T)).1.phase ≠ .gone := by rw [hr, h4]; simp
  have h3' : (refresh W b (fun _ => true) (p.enter W T)).2 = none := by rw [hr]; exact h3
  have hho := refresh_host h3' h4' hs hn
  rw [hr] at hho
  have hq : (exec W b (userPass W [] { r.1 with phase := .shown }) { r.1 with phase := .shown }).1.phase ≠ .gone := by
    rw [h2]; simp
  have hfe := frame_parts (exec_frame (W := W) b (userPass W [] { r.1 with phase := .shown }) { r.1 with phase := .shown })
  refine ⟨next, ⟨?_, ?_⟩, fun k => ?_⟩
  · rw [hfe.2.2.1, hfe.2.2.2.1, hfe.2.1]
    show (hostObjs W r.1.vals r.1.base r.1.tmpl)[j]? = _
    rw [hf.2.2.1, hf.2.2.2.1, hf.2.1]
    exact hn
  · rw [exec_runs_hosts b [] _ h1 hq]
    show r.1.hosts[j]?.bind _ = _
    rw [hho]; rfl
  · have hv := (refresh_view he h3' h4' hs hn k).2
    have hem : (p.enter W T).view ((p.enter W T).att j k) = (none, []) :=
      hp.bound _ (Nat.le_add_right _ _)
    rw [hr, hem] at hv
    have hx : (exec W b (userPass W [] { r.1 with phase := .shown }) { r.1 with phase := .shown }).1.att j k =
        (p.enter W T).att j k := by
      unfold Page.att
      rw [hfe.2.2.2.2.2.1]
      show (r.1.hb + j, k) = _
      rw [hf.2.2.2.2.2.1]
    rw [hx]
    have hl : Listed { r.1 with phase := .shown } := hc.listed
    have hpv := pass_view (b := b) (cs := []) (r := { r.1 with phase := .shown }) hl hv h1 hq
    refine ⟨fun hg' => by rw [hpv.1 hg']; rfl, fun n hn' ht => ?_⟩
    obtain ⟨evs, g', own, h6, h7⟩ := hpv.2.1 n hn' ht rfl
    refine ⟨evs, g', own, ?_, by rw [h7]; rfl⟩
    rw [hfe.1, hfe.2.2.2.2.2.1]
    show Applies W r.1.sc (W.el (r.1.hb + j)) n evs g'
    rw [hf.2.2.2.2.2.1]
    exact h6

/-- **attach.key**: on a mount without an exception, the value under an attachment key of the merged object of
    an element is called once with the element, if it is truthy (any String-keyed or other Symbol-keyed
    property is not called: the events of the page are those of attachment keys); nothing happens for a falsy
    value or a missing property. -/
theorem key_mount {b : Bool} {p : Page V H} {T : Tmpl Js} (hp : Core p) (h1 : (mountOn W b p T).2 = none)
    (h2 : (mountOn W b p T).1.phase = .shown) {j : Nat} {next : Obj V} (hn : InObj W (mountOn W b p T).1 j next)
    (k : Nat) :
    match getP next (.att k) with
    | some (.js v) => Does W (mountOn W b p T).1.sc (W.el ((mountOn W b p T).1.hb + j)) v
        ((mountOn W b p T).1.logAt ((mountOn W b p T).1.att j k))
        (pend none ((mountOn W b p T).1.logAt ((mountOn W b p T).1.att j k)))
    | some (.wrap _ e) => ∃ v h h', (W.O.evaluate (hostH (mountOn W b p T).1.sc) e : HM V H V) h = (.ok v, h') ∧
        Does W (mountOn W b p T).1.sc (W.el ((mountOn W b p T).1.hb + j)) v
          ((mountOn W b p T).1.logAt ((mountOn W b p T).1.att j k))
          (pend none ((mountOn W b p T).1.logAt ((mountOn W b p T).1.att j k)))
    | none => (mountOn W b p T).1.logAt ((mountOn W b p T).1.att j k) = [] := by
  have htm : (mountOn W b p T).1.tmpl = (number T).1 := by
    obtain ⟨_, _, h5⟩ := mount_quiet h2
    rw [h5, (frame_parts (exec_frame b _ _)).2.1]
    exact (frame_parts (refresh_frame b _ _)).2.1
  obtain ⟨g, hg, _⟩ := hostObjs_get hn.1
  rw [htm] at hg
  obtain ⟨next', hn', hv⟩ := mount_view hp h1 h2 hg
  have : next' = next := by
    have := hn'.1.symm.trans hn.1
    exact Option.some.inj this
  subst this
  have hlink := (inv_mountOn (W := W) b T hp).linked ((mountOn W b p T).1.att j k)
  have hfalsy : gone W next' k = true → (mountOn W b p T).1.logAt ((mountOn W b p T).1.att j k) = [] :=
    fun h => congrArg Prod.snd ((hv k).1 h)
  have hap : ∀ n, getP next' (.att k) = some n → truthy W n = true →
      Applies W (mountOn W b p T).1.sc (W.el ((mountOn W b p T).1.hb + j)) n
        ((mountOn W b p T).1.logAt ((mountOn W b p T).1.att j k))
        (pend none ((mountOn W b p T).1.logAt ((mountOn W b p T).1.att j k))) := by
    intro n h3 h4
    obtain ⟨evs, g', own, h5, h6⟩ := (hv k).2 n h3 h4
    unfold Linked at hlink
    rw [h6] at hlink
    have h7 : (mountOn W b p T).1.logAt ((mountOn W b p T).1.att j k) = evs := congrArg Prod.snd h6
    rw [h7]
    have hlink : pend none evs = g' := hlink
    rw [hlink]; exact h5
  cases hk : getP next' (.att k) with
  | none => exact hfalsy (by unfold gone; rw [hk]; rfl)
  | some n =>
    cases n with
    | wrap a e => exact hap _ hk rfl
    | js v =>
      dsimp only
      unfold Does
      by_cases ht : W.O.toBoolean v = true
      · rw [ite_eq_left ht]; exact hap _ hk ht
      · rw [ite_eq_right ht]
        have : (mountOn W b p T).1.logAt ((mountOn W b p T).1.att j k) = [] := hfalsy (by
          unfold gone; rw [hk]
          show (!(W.O.toBoolean v)) = true
          simpa using ht)
        rw [this]; exact ⟨rfl, rfl⟩

/-- What a flush does to the attachments of the elements. -/
theorem flush_view {b : Bool} {cs : List String} {p : Page V H} (hp : Inv p) (h1 : (flush W b cs p).2 = none)
    (h2 : (flush W b cs p).1.phase = .shown) {j : Nat} {s : HostSt V} (hs : p.hosts[j]? = some s) :
    ∃ next, InObj W (flush W b cs p).1 j next ∧ (flush W b cs p).1.hb = p.hb ∧ (flush W b cs p).1.sc = p.sc ∧ ∀ k,
      (gone W next k = true → (flush W b cs p).1.view (p.att j k) = tear W (p.view (p.att j k))) ∧
      (∀ n, getP next (.att k) = some n → truthy W n = true → isNew W s.obj k n = true →
        ∃ evs g own, Applies W p.sc (W.el (p.hb + j)) n evs g ∧ (flush W b cs p).1.view (p.att j k) =
          (some ⟨p.att j k, n, g, own, false⟩, p.logAt (p.att j k) ++ evClean W (pend none (p.logAt (p.att j k))) ++ evs)) ∧
      (∀ n, getP next (.att k) = some n → truthy W n = true → isNew W s.obj k n = false →
        ((∀ c, p.kidAt (p.att j k) = some c → wants W cs c = false) →
          (flush W b cs p).1.view (p.att j k) = p.view (p.att j k)) ∧
        ∀ c, p.kidAt (p.att j k) = some c → wants W cs c = true → ∃ evs g own, Applies W p.sc (W.el (p.hb + j)) c.fn evs g ∧
          (flush W b cs p).1.view (p.att j k) =
            (some ⟨p.att j k, c.fn, g, own, false⟩, p.logAt (p.att j k) ++ evClean W (pend none (p.logAt (p.att j k))) ++ evs)) := by
  obtain ⟨h3, h4, h5⟩ := flush_quiet h1 h2
  rw [h5] at h1 h2 ⊢
  have hf := frame_parts (refresh_frame (W := W) b (stale W cs) p)
  have hc := refresh_core (W := W) (b := b) (sel := stale W cs) hp.core hp.hosts
  have hj : j < p.tmpl.hosts.length := by
    rw [← hp.len]; exact (List.getElem?_eq_some_iff.mp hs).1
  have hn := hostObjs_some (W := W) (vals := (evalSites W p.sc p.base (stale W cs) p.tmpl.sites p.vals p.heap).1)
    (b := p.base) (T := p.tmpl) (List.getElem?_eq_getElem hj)
  generalize hnx : hostObj W _ _ _ = next at hn
  have h4' : (refresh W b (stale W cs) p).1.phase ≠ .gone := by rw [h4]; simp
  have hho := refresh_host h3 h4' hs hn
  have hv := fun k => (refresh_view hp.core h3 h4' hs hn k).2
  generalize hr : refresh W b (stale W cs) p = r at *
  have hq : (exec W b (userPass W cs r.1) r.1).1.phase ≠ .gone := by rw [h2]; simp
  have hfe := frame_parts (exec_frame (W := W) b (userPass W cs r.1) r.1)
  refine ⟨next, ⟨?_, ?_⟩, hfe.2.2.2.2.2.1.trans hf.2.2.2.2.2.1, hfe.1.trans hf.1, fun k => ?_⟩
  · rw [hfe.2.2.1, hfe.2.2.2.1, hfe.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.1]
    exact hn
  · rw [exec_runs_hosts b cs _ h1 hq, hho]; rfl
  · have hpv := pass_view (b := b) (cs := cs) hc.listed (hv k) h1 hq
    have hl : pend none (p.logAt (p.att j k)) = (p.kidAt (p.att j k)).bind (·.clean) := hp.linked _
    rw [hf.1] at hpv
    refine ⟨hpv.1, ?_, fun n hn' ht hi => ⟨(hpv.2.2 n hn' ht hi).1, fun c hk hw => ?_⟩⟩
    · rw [hl]; exact hpv.2.1
    · rw [hl, hk]; exact (hpv.2.2 n hn' ht hi).2 c hk hw

/-- **attach.key.update, the same value**: a value that is strictly equal to the one that the previous merged
    object had under the key is not applied again, and the attachment is not cleaned up. (The hypothesis on
    `own`: no signal that the attachment itself read has changed, attach.tracking.) -/
theorem key_update_same {b : Bool} {cs : List String} {p : Page V H} (hp : Inv p) (hsh : p.phase = .shown)
    (h1 : (flush W b cs p).2 = none) (h2 : (flush W b cs p).1.phase = .shown) {j k : Nat} {s : HostSt V} {prev next : Obj V}
    (hs : p.hosts[j]? = some s) (hpr : s.obj = some prev) (hn : InObj W (flush W b cs p).1 j next) {n o : PV V}
    (h3 : getP next (.att k) = some n) (h4 : getP prev (.att k) = some o) (ht : truthy W n = true)
    (he : strictEq W n o = true) (hown : ∀ c, p.kidAt (p.att j k) = some c → (fnDeps W c.fn ++ c.own).any cs.contains = false) :
    (flush W b cs p).1.logAt (p.att j k) = p.logAt (p.att j k) := by
  obtain ⟨next', hn', _, _, hv⟩ := flush_view hp h1 h2 hs
  cases Option.some.inj (hn'.1.symm.trans hn.1)
  have hi : isNew W s.obj k n = false := by unfold isNew; rw [hpr]; dsimp only; rw [h4]; simp [he]
  refine congrArg Prod.snd (((hv k).2.2 n h3 ht hi).1 fun c hc => ?_)
  unfold wants
  rw [hp.due hsh c (kidAt_some hc).1, hown c hc]; rfl

/-- **attach.key.update, another value**: a truthy value that is not strictly equal to the previous one, or
    under a key that the previous merged object did not have, is applied after the cleanup of the previous
    attachment: the function that its last call returned is called, if there is one, and then the new value. -/
theorem key_update_other {b : Bool} {cs : List String} {p : Page V H} (hp : Inv p)
    (h1 : (flush W b cs p).2 = none) (h2 : (flush W b cs p).1.phase = .shown) {j k : Nat} {s : HostSt V} {prev next : Obj V}
    (hs : p.hosts[j]? = some s) (hpr : s.obj = some prev) (hn : InObj W (flush W b cs p).1 j next) {v : V}
    (h3 : getP next (.att k) = some (.js v)) (ht : W.O.toBoolean v = true)
    (he : ∀ o, getP prev (.att k) = some o → strictEq W (.js v) o = false) :
    ∃ evs, Called W p.sc (W.el (p.hb + j)) v evs (pend none ((flush W b cs p).1.logAt (p.att j k))) ∧
      (flush W b cs p).1.logAt (p.att j k) =
        p.logAt (p.att j k) ++ evClean W (pend none (p.logAt (p.att j k))) ++ evs := by
  obtain ⟨next', hn', _, _, hv⟩ := flush_view hp h1 h2 hs
  cases Option.some.inj (hn'.1.symm.trans hn.1)
  have hi : isNew W s.obj k (.js v) = true := by
    unfold isNew; rw [hpr]; dsimp only
    cases h4 : getP prev (.att k) with
    | none => rfl
    | some o => dsimp only; rw [he o h4]; rfl
  obtain ⟨evs, g, own, h5, h6⟩ := (hv k).2.1 _ h3 ht hi
  have hl : Linked ((flush W b cs p).1.view (p.att j k)) := (inv_flush b cs hp).linked _
  unfold Linked at hl
  rw [h6] at hl
  have h7 : (flush W b cs p).1.logAt (p.att j k) = _ := congrArg Prod.snd h6
  refine ⟨evs, ?_, h7⟩
  rw [h7]
  have hl : pend none _ = g := hl
  rw [hl]; exact h5

/-- **attach.key.update, a falsy value or no property**: the previous attachment is cleaned up, and nothing is
    applied. -/
theorem key_update_falsy {b : Bool} {cs : List String} {p : Page V H} (hp : Inv p)
    (h1 : (flush W b cs p).2 = none) (h2 : (flush W b cs p).1.phase = .shown) {j k : Nat} {s : HostSt V} {next : Obj V}
    (hs : p.hosts[j]? = some s) (hn : InObj W (flush W b cs p).1 j next)
    (h3 : ∀ n, getP next (.att k) = some n → truthy W n = false) :
    (flush W b cs p).1.logAt (p.att j k) = p.logAt (p.att j k) ++ evClean W (pend none (p.logAt (p.att j k))) ∧
      (flush W b cs p).1.kidAt (p.att j k) = none := by
  obtain ⟨next', hn', _, _, hv⟩ := flush_view hp h1 h2 hs
  cases Option.some.inj (hn'.1.symm.trans hn.1)
  have hg : gone W next k = true := by
    unfold gone
    cases h : getP next (.att k) with
    | none => rfl
    | some n =>
      show (!(truthy W n)) = true
      rw [h3 n h]; rfl
  have h4 := (hv k).1 hg
  have hl : pend none (p.logAt (p.att j k)) = (p.kidAt (p.att j k)).bind (·.clean) := hp.linked _
  exact ⟨by rw [hl]; exact congrArg Prod.snd h4, congrArg Prod.fst h4⟩

/-- **attach.key.update, an exception of the cleanup**: when the returned function throws, the new value is not
    called, whatever remains to be done (`cs`): the element is destroyed by the boundary, or the flush ends with
    the exception. -/
theorem key_update_throws (b : Bool) (p : Page V H) (x : Nat × Nat) (n : PV V) (cs : List (Cmd V)) {c : Kid V}
    {e : Err V} (hc : p.kidAt x = some c) (he : (callClean W.O (hostH p.sc) c.clean p.heap).2.2 = some e) :
    (exec W b (.apply x n :: cs) p).1.view x = (none, p.logAt x ++ evClean W c.clean) ∧
      ((exec W b (.apply x n :: cs) p).2 ≠ none ∨ (exec W b (.apply x n :: cs) p).1.phase = .gone) := by
  have h1 : (doCmd W p (.destroy x)).2 = some e := by rw [destroy_some hc]; exact he
  have h2 : exec W b (.apply x n :: cs) p = fail W b (doCmd W p (.destroy x)).1 e := by
    show (match (doCmd W p (.apply x n)).2 with | none => _ | some e => _) = _
    rw [apply_err h1]
  rw [h2]
  refine ⟨?_, fail_ends _ _ _⟩
  refine fail_kept (P := fun s => s = ((none, p.logAt x ++ evClean W c.clean) : Option (Kid V) × List (Ev V)))
    ⟨fun s h => by rw [h]; simp [tear, evClean], fun s h => by rw [h]; rfl⟩ b _ e ?_
  rw [destroy_view, ite_eq_left rfl]
  unfold tear Page.view
  rw [hc]; rfl

/-! ## attach.component.prop -/

theorem getsOf_attach (n : Nat) : ∀ (cs : List (Comp Site)) (i : Nat) (c : Comp Site) (s : Site), cs[i]? = some c →
    CItem.attach s ∈ c.items → s.n = n → at? (getsOf n cs) (some i) = true := by
  unfold getsOf
  suffices ∀ (cs : List (Comp Site)) (gs : List Bool), (∀ i, i < gs.length →
      (cs.foldl (fun gs c => gs ++ [c.items.any (CItem.gives n (at? gs c.parent))]) gs).getD i false = gs.getD i false) ∧
      ∀ i c s, cs[i]? = some c → CItem.attach s ∈ c.items → s.n = n →
        (cs.foldl (fun gs c => gs ++ [c.items.any (CItem.gives n (at? gs c.parent))]) gs).getD (gs.length + i) false = true by
    intro cs i c s h1 h2 h3
    have := (this cs []).2 i c s h1 h2 h3
    rw [List.length_nil, Nat.zero_add] at this
    exact this
  intro cs
  induction cs with
  | nil => intro gs; exact ⟨fun _ _ => rfl, fun i c s h => by simp at h⟩
  | cons d cs ih =>
    intro gs
    have h := ih (gs ++ [d.items.any (CItem.gives n (at? gs d.parent))])
    refine ⟨fun i hi => ?_, fun i c s h1 h2 h3 => ?_⟩
    · rw [List.foldl_cons, h.1 i (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
        ← List.getD_eq_getElem?_getD]
    · rw [List.foldl_cons]
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
        subst h1
        rw [h.1 _ (by simp), List.getD_eq_getElem?_getD]
        simp only [Nat.add_zero, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some]
        exact List.any_eq_true.mpr ⟨_, h2, by simp [CItem.gives, h3]⟩
      | succ i =>
        have := h.2 i c s (by simpa using h1) h2 h3
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- What `run` keeps about the template and the keys: the expressions have different numbers, the keys of the
    instance are below the next one, and they are new ones. -/
structure Keys (b0 : Nat) (p : Page V H) : Prop where
  nodup : (p.tmpl.sites.map (·.n)).Nodup
  lt : ∀ s ∈ p.tmpl.sites, p.base + s.n < p.next
  new : b0 ≤ p.base

theorem keys_frame {b0 : Nat} {p q : Page V H} (h1 : q.tmpl = p.tmpl) (h2 : q.base = p.base) (h3 : q.next = p.next)
    (h : Keys b0 p) : Keys b0 q := ⟨by rw [h1]; exact h.nodup, by rw [h1, h2, h3]; exact h.lt, by rw [h2]; exact h.new⟩

theorem mountOn_parts (b : Bool) (p : Page V H) (T : Tmpl Js) : (mountOn W b p T).1.tmpl = (number T).1 ∧
    (mountOn W b p T).1.base = p.next ∧ (mountOn W b p T).1.next = p.next + (number T).2 ∧
    (mountOn W b p T).1.hb = p.nextHost ∧ (mountOn W b p T).1.sc = p.sc := by
  have hf := frame_parts (refresh_frame (W := W) b (fun _ => true) (p.enter W T))
  unfold mountOn
  dsimp only
  split
  · have he := frame_parts (exec_frame (W := W) b (userPass W [] { (refresh W b (fun _ => true) (p.enter W T)).1 with phase := .shown })
      { (refresh W b (fun _ => true) (p.enter W T)).1 with phase := .shown })
    exact ⟨he.2.1.trans hf.2.1, he.2.2.2.1.trans hf.2.2.2.1, he.2.2.2.2.1.trans hf.2.2.2.2.1,
      he.2.2.2.2.2.1.trans hf.2.2.2.2.2.1, he.1.trans hf.1⟩
  · exact ⟨hf.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.1⟩

theorem keys_mount (b : Bool) {b0 : Nat} (p : Page V H) (T : Tmpl Js) (h : b0 ≤ p.next) :
    Keys b0 (mountOn W b p T).1 ∧ b0 ≤ (mountOn W b p T).1.next := by
  obtain ⟨h1, h2, h3, _⟩ := mountOn_parts (W := W) b p T
  refine ⟨⟨by rw [h1]; exact number_nodup T, fun s hs => ?_, by rw [h2]; exact h⟩, by rw [h3]; omega⟩
  rw [h1] at hs
  rw [h2, h3]
  have := number_lt T hs
  omega

theorem flush_parts (b : Bool) (cs : List String) (p : Page V H) : (flush W b cs p).1.tmpl = p.tmpl ∧
    (flush W b cs p).1.base = p.base ∧ (flush W b cs p).1.next = p.next ∧ (flush W b cs p).1.hb = p.hb ∧
    (flush W b cs p).1.sc = p.sc := by
  have hf := frame_parts (refresh_frame (W := W) b (stale W cs) p)
  unfold flush
  dsimp only
  split
  · have he := frame_parts (exec_frame (W := W) b (userPass W cs (refresh W b (stale W cs) p).1) (refresh W b (stale W cs) p).1)
    exact ⟨he.2.1.trans hf.2.1, he.2.2.2.1.trans hf.2.2.2.1, he.2.2.2.2.1.trans hf.2.2.2.2.1,
      he.2.2.2.2.2.1.trans hf.2.2.2.2.2.1, he.1.trans hf.1⟩
  · exact ⟨hf.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.1⟩

/-- **The keys of an instance are created once** (attach.component.prop): an operation that does not create
    another instance keeps the template and the keys; the instance of another component has keys that no
    instance had before. -/
theorem component_keys_instance (b : Bool) (m : Mode) (p : Page V H) (a : Act V) :
    ((step W b m p a).1.tmpl = p.tmpl ∧ (step W b m p a).1.base = p.base ∧ (step W b m p a).1.next = p.next) ∨
    (∃ T, a = .swap T ∧ (step W b m p a).1.tmpl = (number T).1 ∧ (step W b m p a).1.base = p.next ∧
      (step W b m p a).1.next = p.next + (number T).2) := by
  have hr : ∀ l, (remove W l p).1.tmpl = p.tmpl ∧ (remove W l p).1.base = p.base ∧ (remove W l p).1.next = p.next :=
    fun l => have h := frame_parts (remove_frame (W := W) l p); ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  cases a with
  | write sets =>
    left
    unfold step; dsimp only
    split
    · have h := flush_parts (W := W) b (changed W.O m p.sc sets) { p with sc := assign p.sc sets }
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    · exact ⟨rfl, rfl, rfl⟩
  | remove => exact .inl (hr b)
  | unmount => exact .inl (hr false)
  | swap T =>
    unfold step; dsimp only
    split
    · split
      · right
        have h := mountOn_parts (W := W) b (remove W b p).1 T
        exact ⟨T, rfl, h.1, h.2.1.trans (hr b).2.2, by rw [h.2.2.1, (hr b).2.2]⟩
      · exact .inl (hr b)
    · exact .inl ⟨rfl, rfl, rfl⟩

theorem keys_step (b : Bool) (m : Mode) (a : Act V) {b0 : Nat} {p : Page V H} (h : Keys b0 p ∧ b0 ≤ p.next) :
    Keys b0 (step W b m p a).1 ∧ b0 ≤ (step W b m p a).1.next := by
  rcases component_keys_instance (W := W) b m p a with h' | ⟨T, _, h1, h2, h3⟩
  · exact ⟨keys_frame h'.1 h'.2.1 h'.2.2 h.1, by rw [h'.2.2]; exact h.2⟩
  · refine ⟨⟨by rw [h1]; exact number_nodup T, fun s hs => ?_, by rw [h2]; exact h.2⟩, by rw [h3]; have := h.2; omega⟩
    rw [h1] at hs
    rw [h2, h3]
    have := number_lt T hs
    omega

theorem keys_run (b : Bool) (m : Mode) (T : Tmpl Js) (sc : Scope V) (h : H) (k0 : Nat) (as : List (Act V)) :
    Keys k0 (run W b m T sc h k0 as).1 := by
  suffices ∀ (as : List (Act V)) (p : Page V H), Keys k0 p ∧ k0 ≤ p.next → Keys k0 (steps W b m p as).1 from
    this as _ (keys_mount b (blank W sc h k0) T (Nat.le_refl _))
  intro as
  induction as with
  | nil => exact fun _ h => h.1
  | cons a as ih => exact fun p h => ih _ (keys_step b m a h)

/-- The attach tags of a component tag. -/
def attachSites (items : List (CItem Site)) : List Site :=
  items.filterMap (fun i => match i with | .attach s => some s | _ => none)

/-- **attach.component.prop**: on every page, the props object of each component instance has, for each attach
    tag of its component tag, a property whose key is an attachment key, with the value of the tag; the keys of
    different tags are different, and none is a key that a value of the program has; and `Object.keys` of the
    props object does not list them: it is that of the same tag without its attach tags. -/
theorem component_prop (b : Bool) (m : Mode) (T : Tmpl Js) (sc : Scope V) (h : H) (k0 : Nat) (as : List (Act V))
    (hW : OldKeys W k0) {i : Nat} {c : Comp Site} (hc : (run W b m T sc h k0 as).1.tmpl.comps[i]? = some c) :
    let p := (run W b m T sc h k0 as).1
    let P := propsAt (propsOf W p.vals p.base p.tmpl.comps) (some i)
    (∀ s ∈ attachSites c.items, getP P (.att (p.base + s.n)) = some (p.vals s.n) ∧ k0 ≤ p.base + s.n ∧
      ∀ v, ∀ q ∈ W.own v, q.1 ≠ .att (p.base + s.n)) ∧
    (p.tmpl.comps.flatMap (fun c => (attachSites c.items).map (fun s => p.base + s.n))).Nodup ∧
    ∃ Q, P = compObj W p.vals p.base Q c.items ∧
      objectKeys P = objectKeys (compObj W p.vals p.base Q (c.items.filter (fun i => !i.isAttach))) := by
  intro p P
  have hk : Keys k0 p := keys_run b m T sc h k0 as
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · have hs' : CItem.attach s ∈ c.items := by
      unfold attachSites at hs
      obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hs
      cases i with
      | attach t => cases he; exact hi
      | part q => cases he
    refine ⟨?_, by have := hk.new; omega, fun v q hq he => ?_⟩
    · have := ((props_spec (W := W) (vals := p.vals) s.n hW hk.new p.tmpl.comps).2.2 (some i)).2
      rw [getsOf_attach s.n _ i c s hc hs' rfl, ite_eq_left rfl] at this
      exact this
    · have := hW v q hq _ he
      have := hk.new
      omega
  · have hsub : (p.tmpl.comps.flatMap (fun c => attachSites c.items)).Sublist p.tmpl.sites := by
      unfold Tmpl.sites
      refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
      generalize p.tmpl.comps = cs
      induction cs with
      | nil => exact List.Sublist.refl _
      | cons c cs ih =>
        rw [List.flatMap_cons, List.flatMap_cons]
        refine List.Sublist.append ?_ ih
        generalize c.items = is
        unfold attachSites
        induction is with
        | nil => exact List.Sublist.refl _
        | cons i is ih2 =>
          rw [List.flatMap_cons]
          cases i with
          | attach s => exact List.Sublist.cons_cons s ih2
          | part q => exact List.Sublist.trans ih2 (List.sublist_append_right _ _)
    have hn : ((p.tmpl.comps.flatMap (fun c => attachSites c.items)).map (·.n)).Nodup := (hsub.map _).nodup hk.nodup
    have e : p.tmpl.comps.flatMap (fun c => (attachSites c.items).map (fun s => p.base + s.n)) =
        ((p.tmpl.comps.flatMap (fun c => attachSites c.items)).map (·.n)).map (p.base + ·) := by
      rw [List.map_map, List.map_flatMap]; rfl
    rw [e]
    exact List.Pairwise.map _ (fun a b hab h => hab (by omega)) hn
  · have hp : ∀ (cs : List (Comp Site)) (ps : List (Obj V)) (i : Nat) (c : Comp Site), cs[i]? = some c →
        ∃ Q, (cs.foldl (fun ps c => ps ++ [compObj W p.vals p.base (propsAt ps c.parent) c.items]) ps).getD (ps.length + i) [] =
          compObj W p.vals p.base Q c.items := by
      intro cs
      have hold : ∀ (cs : List (Comp Site)) (ps : List (Obj V)) (i : Nat), i < ps.length →
          (cs.foldl (fun ps c => ps ++ [compObj W p.vals p.base (propsAt ps c.parent) c.items]) ps).getD i [] = ps.getD i [] := by
        intro cs
        induction cs with
        | nil => exact fun _ _ _ => rfl
        | cons d cs ih =>
          intro ps i hi
          rw [List.foldl_cons, ih _ _ (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
            ← List.getD_eq_getElem?_getD]
      induction cs with
      | nil => intro ps i c h; simp at h
      | cons d cs ih =>
        intro ps i c hc
        rw [List.foldl_cons]
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
          subst hc
          rw [hold _ _ _ (by simp)]
          exact ⟨propsAt ps d.parent, by rw [List.getD_eq_getElem?_getD]; simp⟩
        | succ i =>
          obtain ⟨Q, hQ⟩ := ih (ps ++ [compObj W p.vals p.base (propsAt ps d.parent) d.items]) i c (by simpa using hc)
          refine ⟨Q, ?_⟩
          rw [← hQ]
          congr 1
          simp; omega
    obtain ⟨Q, hQ⟩ := hp p.tmpl.comps [] i c hc
    have hQ : P = compObj W p.vals p.base Q c.items := by
      rw [← hQ, List.length_nil, Nat.zero_add]; rfl
    exact ⟨Q, hQ, by rw [hQ]; exact objectKeys_comp _ _ _ _⟩

end

end SvelteRender.Pkg14ElementDirectives08
