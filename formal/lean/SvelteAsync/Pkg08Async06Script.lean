/-
  Annex D.9 (SvelteAsync), work package 08-async-06: effects and deriveds declared after a top-level `await`
  (async.script.effects-after-await).

  * The context. `G` is the runtime's global context, which every piece of running code can change, and the
    scripts of any number of components, whose steps run interleaved. `script_as_sync`: every declaration
    is made in the component and under the effect in which the component was initialised, in the order of the
    script, exactly as by the script without its awaits.
  * The runs. `late_same`: in the machine of `Pkg08Async06.lean`, `$effect`s declared after an await run as if they
    were declared before it; `effects_current` covers `$effect.pre` and `$derived`.
-/
import SvelteAsync.Pkg08Async06Effects

namespace SvelteAsync.Full.Pkg08Async06

open SvelteAsync.Full.Pkg08Async05 (TSt mark TLoop)

set_option linter.unusedSectionVars false

/-! ## The context -/

/-- The current component context and the active effect (sec-runscriptsteps step 1). -/
structure Ctx where
  comp : Nat
  eff : Nat
  deriving DecidableEq, Repr

/-- What a script declares (async.script.effects-after-await). -/
inductive DKind where
  | user
  | pre
  | derived
  deriving DecidableEq, Repr

/-- A top-level statement of an instance script (sec-async-script-steps): a declaration, or a suspending
  await. -/
inductive Cmd where
  | decl (k : DKind) (id : Nat)
  | await
  deriving DecidableEq, Repr

/-- A declaration that was made: by which script, what, and in which context. -/
structure Made where
  by_ : Nat
  k : DKind
  id : Nat
  ctx : Ctx
  deriving DecidableEq, Repr

/-- A script (sec-runscriptsteps): what is left of it; the context that it captured at its first await; whether its
  component is destroyed; whether it has started. -/
structure Scr where
  todo : List Cmd
  saved : Option Ctx := none
  dead : Bool := false
  live : Bool := false

/-- The runtime: the current context, `none` when no component is being initialised and no effect is active; the
  scripts; what they declared; and the scripts that failed with `effect_orphan`. -/
structure G where
  amb : Option Ctx := none
  scr : Nat → Scr
  made : List Made := []
  orphan : List Nat := []

/-- Run the statements of script `c` until its next await (sec-runscriptsteps): a declaration is made in the
  current context, whatever that is; without one it throws `effect_orphan`, and the script ends. -/
def seg (c : Nat) (amb : Option Ctx) : List Cmd → List Cmd × List Made × Bool
  | [] => ([], [], false)
  | .await :: l => (l, [], false)
  | .decl k id :: l =>
    match amb with
    | none => ([], [], true)
    | some x => let r := seg c amb l; (r.1, ⟨c, k, id, x⟩ :: r.2.1, r.2.2)

def G.put (g : G) (c : Nat) (s : Scr) (r : List Cmd × List Made × Bool) (amb : Option Ctx) : G :=
  { amb := amb, scr := fun d => if d = c then s else g.scr d, made := g.made ++ r.2.1,
    orphan := if r.2.2 then g.orphan ++ [c] else g.orphan }

/-- What can happen (sec-async-script-runtime): a component is initialised in a context; the promise of the last
  await of a script settles; other code runs and leaves any context behind; a component is destroyed. -/
inductive GEv where
  | init (c : Nat) (x : Ctx)
  | settle (c : Nat)
  | other (amb : Option Ctx)
  | destroy (c : Nat)

/-- * `init`: the context is set for the time of the initialisation, and the script captures it;
    * `settle`: if the component is not destroyed, the captured context is restored, the next statements run, and
      the context is unset again (sec-runscriptsteps step 3.a). -/
def gstep (g : G) : GEv → G
  | .init c x =>
    let s := g.scr c
    if s.live then g
    else let r := seg c (some x) s.todo
         g.put c { s with todo := r.1, saved := some x, live := true } r g.amb
  | .settle c =>
    let s := g.scr c
    if s.live && !s.dead then
      let g1 := { g with amb := s.saved }
      let r := seg c g1.amb s.todo
      g1.put c { s with todo := r.1 } r none
    else g
  | .other a => { g with amb := a }
  | .destroy c => { g with scr := fun d => if d = c then { g.scr d with dead := true } else g.scr d }

def grun (g : G) (es : List GEv) : G := es.foldl gstep g

/-- The programs before anything has happened. -/
def ginit (prog : Nat → List Cmd) : G := { scr := fun c => { todo := prog c } }

/-- The script without its awaits. -/
def noAwait (l : List Cmd) : List Cmd := l.filter (fun s => decide (s ≠ .await))

/-- What script `c` declared, in this order. -/
def madeBy (g : G) (c : Nat) : List Made := g.made.filter (fun m => decide (m.by_ = c))

/-- The declarations of a list of statements, in the context `x`. -/
def declsIn (c : Nat) (x : Ctx) (l : List Cmd) : List Made :=
  l.filterMap (fun s => match s with | .decl k id => some ⟨c, k, id, x⟩ | .await => none)

theorem seg_some (c : Nat) (x : Ctx) : ∀ l, (seg c (some x) l).2.1 ++ declsIn c x (seg c (some x) l).1 = declsIn c x l ∧
    (seg c (some x) l).2.2 = false ∧ ∀ m ∈ (seg c (some x) l).2.1, m.by_ = c
  | [] => ⟨rfl, rfl, by simp [seg]⟩
  | .await :: l => ⟨rfl, rfl, by simp [seg]⟩
  | .decl k id :: l => by
    obtain ⟨h1, h2, h3⟩ := seg_some c x l
    refine ⟨?_, h2, ?_⟩
    · simp only [seg, List.cons_append, h1]; rfl
    · intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · rfl
      · exact h3 m hm

theorem seg_by (c : Nat) (a : Option Ctx) (l : List Cmd) : ∀ m ∈ (seg c a l).2.1, m.by_ = c := by
  cases a with
  | some x => exact (seg_some c x l).2.2
  | none => cases l with
    | nil => simp [seg]
    | cons s l => cases s <;> simp [seg]

theorem seg_sync (c : Nat) (x : Ctx) : ∀ l, seg c (some x) (noAwait l) = ([], declsIn c x l, false)
  | [] => rfl
  | .await :: l => seg_sync c x l
  | .decl k id :: l => by
    have : noAwait (.decl k id :: l) = .decl k id :: noAwait l := by simp [noAwait]
    rw [this]; simp only [seg, seg_sync c x l]; rfl

/-- The state of script `c`, initialised in `x`. -/
structure SInv (prog : Nat → List Cmd) (c : Nat) (x : Ctx) (g : G) : Prop where
  live : (g.scr c).live = true
  saved : (g.scr c).saved = some x
  made : madeBy g c ++ declsIn c x (g.scr c).todo = declsIn c x (prog c)
  ok : c ∉ g.orphan

theorem madeBy_put {g : G} {c d : Nat} {s : Scr} {r : List Cmd × List Made × Bool} {a : Option Ctx} (hr : ∀ m ∈ r.2.1, m.by_ = d) :
    madeBy (g.put d s r a) c = madeBy g c ++ (if d = c then r.2.1 else []) := by
  simp only [madeBy, G.put, List.filter_append]
  congr 1
  split
  · rename_i h; exact List.filter_eq_self.2 (fun m hm => by simp [hr m hm, h])
  · rename_i h; exact List.filter_eq_nil_iff.2 (fun m hm => by simp [hr m hm, h])

/-- Before script `c` starts. -/
structure SPre (prog : Nat → List Cmd) (c : Nat) (g : G) : Prop where
  live : (g.scr c).live = false
  todo : (g.scr c).todo = prog c
  made : madeBy g c = []
  ok : c ∉ g.orphan

theorem put_other {g : G} {c d : Nat} (h : d ≠ c) {s : Scr} {r : List Cmd × List Made × Bool} {a : Option Ctx} (hr : ∀ m ∈ r.2.1, m.by_ = d) :
    (g.put d s r a).scr c = g.scr c ∧ madeBy (g.put d s r a) c = madeBy g c ∧ (c ∉ g.orphan → c ∉ (g.put d s r a).orphan) := by
  refine ⟨ite_eq_right (fun h' => h h'.symm), by rw [madeBy_put hr, ite_eq_right h, List.append_nil], fun ho => ?_⟩
  simp only [G.put]; split
  · simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨ho, fun h' => h h'.symm⟩
  · exact ho

/-- What a step of anything else leaves of script `c`. -/
theorem gstep_other {g : G} {c : Nat} {e : GEv} (h1 : ∀ x, e ≠ .init c x) (h2 : e ≠ .settle c) :
    ((gstep g e).scr c).live = (g.scr c).live ∧ ((gstep g e).scr c).todo = (g.scr c).todo ∧ ((gstep g e).scr c).saved = (g.scr c).saved ∧
      madeBy (gstep g e) c = madeBy g c ∧ (c ∉ g.orphan → c ∉ (gstep g e).orphan) := by
  cases e with
  | init d y =>
    have hd : d ≠ c := fun h => h1 y (h ▸ rfl)
    simp only [gstep]; split
    · exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩
    · obtain ⟨e1, e2, e3⟩ := put_other (g := g) (s := { g.scr d with todo := (seg d (some y) (g.scr d).todo).1, saved := some y, live := true })
        (a := g.amb) hd (seg_by d (some y) (g.scr d).todo)
      rw [e1, e2]; exact ⟨rfl, rfl, rfl, rfl, e3⟩
  | settle d =>
    have hd : d ≠ c := fun h => h2 (h ▸ rfl)
    simp only [gstep]; split
    · obtain ⟨e1, e2, e3⟩ := put_other (g := { g with amb := (g.scr d).saved }) (s := { g.scr d with todo := (seg d (g.scr d).saved (g.scr d).todo).1 })
        (a := none) hd (seg_by d (g.scr d).saved (g.scr d).todo)
      rw [e1, e2]; exact ⟨rfl, rfl, rfl, rfl, e3⟩
    · exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩
  | other a => exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩
  | destroy d =>
    simp only [gstep]
    split <;> exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩

theorem gstep_inv {prog : Nat → List Cmd} {c : Nat} {x : Ctx} {g : G} (i : SInv prog c x g) (e : GEv) : SInv prog c x (gstep g e) := by
  by_cases h1 : ∃ y, e = .init c y
  · obtain ⟨y, rfl⟩ := h1
    simp only [gstep, i.live, ite_true]; exact i
  · by_cases h2 : e = .settle c
    · subst h2
      simp only [gstep, i.live, i.saved, Bool.true_and]
      split
      · obtain ⟨g1, g2, g3⟩ := seg_some c x (g.scr c).todo
        refine ⟨by simp [G.put], by simp [G.put], ?_, ?_⟩
        · rw [madeBy_put g3, ite_eq_left rfl]
          simp only [G.put, ite_true, List.append_assoc, g1]
          exact i.made
        · simp only [G.put, g2]; exact i.ok
      · exact i
    · obtain ⟨e1, e2, e3, e4, e5⟩ := gstep_other (g := g) (fun y h => h1 ⟨y, h⟩) h2
      exact ⟨e1.trans i.live, e3.trans i.saved, by rw [e2, e4]; exact i.made, e5 i.ok⟩

theorem grun_inv {prog : Nat → List Cmd} {c : Nat} {x : Ctx} : ∀ (es : List GEv) {g : G}, SInv prog c x g → SInv prog c x (grun g es)
  | [], _, h => h
  | e :: es, _, h => grun_inv es (gstep_inv h e)

theorem grun_pre {prog : Nat → List Cmd} {c : Nat} : ∀ (es : List GEv) {g : G}, (∀ x, .init c x ∉ es) → SPre prog c g → SPre prog c (grun g es)
  | [], _, _, h => h
  | e :: es, g, he, h => by
    refine grun_pre es (fun x hx => he x (List.mem_cons_of_mem _ hx)) ?_
    by_cases h2 : e = .settle c
    · subst h2; simp only [gstep, h.live, Bool.false_and]; exact h
    · obtain ⟨e1, e2, _, e4, e5⟩ := gstep_other (g := g) (fun y hy => he y (hy ▸ List.mem_cons_self)) h2
      exact ⟨e1.trans h.live, e2.trans h.todo, e4.trans h.made, e5 h.ok⟩

/-- **After a top-level await, the component context and the owning effect are those of the initialisation**
  (async.script.effects-after-await). Take any scripts, and any interleaving of what can happen: the
  initialisation of components, settlements in any order, other code that leaves any context behind, and
  destructions. Let the component `c` be initialised in `x`, and let `sync` be the initialisation of the same
  script without its awaits. Then
  * no declaration of `c` fails with `effect_orphan`;
  * the `$effect`, `$effect.pre` and `$derived` declarations of `c` made so far, with the component context and the
    effect that owns each, are the first ones of `sync`, in the same order; what is missing is what
    follows the await at which the script is suspended;
  * when nothing is left of the script, they are all those of `sync`. -/
theorem script_as_sync (prog : Nat → List Cmd) (c : Nat) (x : Ctx) (es es' : List GEv) (h : ∀ y, .init c y ∉ es) :
    let g := grun (ginit prog) (es ++ .init c x :: es')
    let sync := gstep (ginit (fun d => noAwait (prog d))) (.init c x)
    c ∉ g.orphan ∧ madeBy g c ++ declsIn c x (g.scr c).todo = madeBy sync c ∧
      ((g.scr c).todo = [] → madeBy g c = madeBy sync c) := by
  have p : SPre prog c (grun (ginit prog) es) := grun_pre es h ⟨rfl, rfl, rfl, List.not_mem_nil⟩
  have i0 : SInv prog c x (gstep (grun (ginit prog) es) (.init c x)) := by
    obtain ⟨g1, g2, g3⟩ := seg_some c x (prog c)
    simp only [gstep, p.live, p.todo]
    refine ⟨by simp [G.put], by simp [G.put], ?_, by simp only [G.put, g2]; exact p.ok⟩
    rw [ite_eq_right Bool.false_ne_true, madeBy_put g3, ite_eq_left rfl, p.made]
    simp only [G.put, ite_true, List.nil_append]; exact g1
  have i := grun_inv es' i0
  have e : grun (ginit prog) (es ++ .init c x :: es') = grun (gstep (grun (ginit prog) es) (.init c x)) es' := by
    simp [grun, List.foldl_append]
  have hs : madeBy (gstep (ginit (fun d => noAwait (prog d))) (.init c x)) c = declsIn c x (prog c) := by
    simp only [gstep, ginit, seg_sync]
    rw [ite_eq_right Bool.false_ne_true, madeBy_put (by simp [declsIn]; intro m s _; cases s <;> simp; rintro rfl; rfl), ite_eq_left rfl]
    rfl
  intro g sync
  have key : madeBy g c ++ declsIn c x (g.scr c).todo = madeBy sync c := by
    show madeBy (grun _ _) c ++ _ = _
    rw [hs]; show _ ++ declsIn c x ((grun _ _).scr c).todo = _
    rw [e]; exact i.made
  refine ⟨by show c ∉ (grun _ _).orphan; rw [e]; exact i.ok, key, fun ht => ?_⟩
  rw [ht] at key
  simpa [declsIn] using key

/-! ## The runs -/

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- The program in which every `$effect` is declared before the first await (async.script.effects-after-await). -/
def early (Q : Prog V) : Prog V :=
  { Q with rx := fun i => { Q.rx i with gate := if (Q.rx i).kind.deferred then [] else (Q.rx i).gate } }

theorem early_wf {Q : Prog V} (hQ : Q.WF) : (early Q).WF :=
  ⟨hQ.comp, hQ.drv, hQ.body, fun i g hg => by
    simp only [early] at hg
    split at hg
    · cases hg
    · exact hQ.gate i g hg⟩

theorem early_dval (Q : Prog V) (s : Pkg08Async03.FSt V) (pc : Nat → Nat) (d : Nat) : dval (early Q) s pc d = dval Q s pc d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rw [dval, dval]
    show Option.map _ (RP.run _ (Q.drv d)) = _
    congr 2
    funext k
    cases k with
    | key k => rfl
    | pend B => rfl
    | drv e =>
      simp only
      split
      · rename_i h; exact ih e h
      · rfl

theorem early_wo (Q : Prog V) (s : Pkg08Async03.FSt V) (pc : Nat → Nat) : wo (early Q) s pc = wo Q s pc := by
  funext k
  cases k with
  | key k => rfl
  | pend B => rfl
  | drv d => exact early_dval Q s pc d

theorem early_visit {Q : Prog V} (hQ : Q.WF) {x : XSt V} (h : TLoop Q.P x.t) (i : Nat) : visit (early Q) x i = visit Q x i := by
  have hf : fire (early Q) x i = fire Q x i := by unfold fire; rw [early_wo]; rfl
  unfold visit
  rw [hf, early_wo, show mayRun (early Q) x i = mayRun Q x i from rfl]
  split
  · rename_i hm
    have hc : created (early Q) x.t.s i = created Q x.t.s i := by
      cases hk : (Q.rx i).kind.deferred with
      | false => simp only [created, early, hk]; rfl
      | true =>
        have hB : Base Q.P.A x.t.s.st := (Pkg08Async03.floop_inv hQ.comp (Pkg08Async05.tloop_floop h)).inv.base
        rw [created_shown hQ hB ((mayRun_spec hm).2 hk)]
        simp [created, early, hk]
    rw [hc]
  · rfl

theorem early_fold {Q : Prog V} (hQ : Q.WF) : ∀ (l : List Nat) {x : XSt V}, TLoop Q.P x.t →
    l.foldl (visit (early Q)) x = l.foldl (visit Q) x
  | [], _, _ => rfl
  | i :: l, x, h => by
    simp only [List.foldl_cons, early_visit hQ h]
    exact early_fold hQ l (by rw [(visit_t Q x i).1]; exact h)

theorem early_put {Q : Prog V} (hQ : Q.WF) {x : XSt V} {t : TSt V} (h : TLoop Q.P t) : put (early Q) x t = put Q x t :=
  early_fold hQ (order Q) (x := { x with t := t }) h

theorem early_stab {Q : Prog V} (hQ : Q.WF) : ∀ (n : Nat) {x : XSt V}, TLoop Q.P x.t → xstab (early Q) n x = xstab Q n x
  | 0, _, _ => rfl
  | n + 1, x, h => by
    simp only [xstab]
    rw [show (early Q).P = Q.P from rfl]
    cases he : Pkg08Async03.fadvance Q.P x.t.s with
    | none => rfl
    | some s' =>
      have ht : TLoop Q.P (mark Q.P s' x.t.cm) := .next h he
      simp only
      rw [early_put hQ ht, early_stab hQ n (by rw [put_t]; exact ht)]

theorem early_do {Q : Prog V} (hQ : Q.WF) {x : XSt V} (h : XReach Q x) (e : XIn V) : xdo (early Q) x e = xdo Q x e := by
  have tx := xreach_t h
  have tl := xloop_t (xreach_loop h)
  cases e with
  | tick => exact early_fold hQ (order Q) (x := { x with pc := countNow Q x.t.s }) tl
  | destroy is => rfl
  | inp e =>
    have t1 : TLoop Q.P (mark Q.P (Pkg08Async03.fstart Q.P x.t.s e) x.t.cm) := .start e tx
    have t2 : TLoop Q.P (mark Q.P (Pkg08Async03.ffirst Q.P x.t.s e) (put Q x (mark Q.P (Pkg08Async03.fstart Q.P x.t.s e) x.t.cm)).t.cm) := by
      rw [put_t]; exact .first e tx
    simp only [xdo, xin]
    rw [show (early Q).P = Q.P from rfl, early_put hQ t1, early_put hQ t2, early_stab hQ _ (by rw [put_t]; exact t2)]

/-- **`$effect`s declared after a top-level await run as if they were declared before it**
  (async.script.effects-after-await): the execution of the program, all its runs, their order, their values
  and the aborts of their signals, is the one of the program in which no `$effect` waits for a step of its script.
  (An `$effect` waits for the content of its component to show, and that needs all the steps.) -/
theorem late_same {Q : Prog V} (hQ : Q.WF) (es : List (XIn V)) :
    xrun (early Q) (xmount (early Q)) es = xrun Q (xmount Q) es := by
  have hm : xmount (early Q) = xmount Q := by
    have t0 : TLoop Q.P (mark Q.P (Pkg08Async03.finit0 Q.P) []) := .init
    have h0 : xinit0 (early Q) = xinit0 Q := early_put hQ t0
    unfold xmount; rw [h0]
    exact early_stab hQ _ (by rw [show (xinit0 Q).t = _ from put_t _ _ _]; exact t0)
  rw [hm]
  suffices hs : ∀ (es : List (XIn V)) {x : XSt V}, XReach Q x → xrun (early Q) x es = xrun Q x es from hs es .init
  intro es
  induction es with
  | nil => intro x _; rfl
  | cons e es ih =>
    intro x h
    show xrun (early Q) (xdo (early Q) x e) es = xrun Q (xdo Q x e) es
    rw [early_do hQ h]; exact ih (.step e h)

/-- **When the content of a component shows, all that its script declared has run** (async.script.effects-after-await):
  an `$effect`, `$effect.pre` or `$derived` that shown content reads, declared after any steps, has run, and
  its last run is the run that it would make now. For `$effect.pre` and `$derived` this holds as soon as the steps
  before the declaration have settled and the values that it reads are there. -/
theorem late_runs {Q : Prog V} {x : XSt V} (h : XLoop Q x) {i : Nat} (hi : i < Q.nR) (hd : x.dead i = false)
    (hk : (Q.rx i).kind.deferred = false) (hg : ∀ g ∈ (Q.rx i).gate, (ko Q x.t.s (.asy g)).isSome = true)
    {o : List (RKey × V) × Bool × V} (ho : (Q.rx i).body.run (wo Q x.t.s x.pc) = some o) :
    ∃ c, x.cur i = some c ∧ .run c ∈ x.log ∧ o = (c.deps, c.sig, c.val) := by
  have := xloop_fresh h i hi (by simp [mayRun, hd, hk])
  unfold Idle at this
  split at this
  · rename_i c hc
    obtain ⟨g1, g2⟩ := (xloop_inv h).cur i c hc
    refine ⟨c, hc, g2, ?_⟩
    rcases this with h1 | h1
    · have := ((xloop_inv h).rcd c g2).1
      rw [g1] at this
      have := run_cons this (consR_iff.1 h1)
      rw [ho] at this; exact Option.some.inj this
    · rw [ho] at h1; cases h1
  · rw [show created Q x.t.s i = true from List.all_eq_true.2 hg] at this
    rcases this with h1 | h1
    · cases h1
    · rw [ho] at h1; cases h1

end SvelteAsync.Full.Pkg08Async06
