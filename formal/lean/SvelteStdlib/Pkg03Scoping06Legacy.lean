/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-06: reassigned store names in legacy mode
  (store.sub.legacy-reassigned-let) and store subscriptions during server rendering (store.sub.server).
-/
import SvelteStdlib.Pkg03Scoping06Pattern

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg03Scoping06

open Pkg03Scoping05 hiding init flush batch rounds visit visit_runs flush_runs doOp Op runs

variable {E : Env} {α β : Type}

/-! ## Which store names are legacy state -/

/-- store.sub.legacy-reassigned-let, the classification: in legacy mode, a store name that is declared by `let` in the instance
    script or in the module script, is no prop, and is assigned in any code of the component, is legacy state, whether
    or not the template references it. The store name is then held in a source. -/
theorem legacy_let_is_state (c : Comp) (E : Env) (n : Nat) (hl : c.legacy = true) (hk : (c.decl n).kind = .let_) (hp : (c.decl n).prop = false)
    {e : Expr} (he : e ∈ c.code) (ha : e.assigns n = true) :
    c.isLegacyState n = true ∧ ((c.env E).sub n).ref = .sig n := by
  have h : c.isLegacyState n = true := by
    have : c.assigned n = true := List.any_eq_true.2 ⟨e, he, ha⟩
    simp [Comp.isLegacyState, Comp.storeLet, hl, hp, hk, this]
  exact ⟨h, by simp [Comp.env, Comp.ref, h]⟩

/-- The converse: the store case holds only for these declarations. A store name that is not assigned, or a `const`
    or `var` that is not legacy state by step 3 of IsLegacyState (sec-islegacystate), is an ordinary variable. -/
theorem legacy_state_only (c : Comp) (n : Nat) (h : c.isLegacyState n = true) :
    c.legacy = true ∧ (c.decl n).prop = false ∧ c.assigned n = true ∧
    ((c.decl n).kind = .let_ ∨ ((c.decl n).modul = false ∧ (c.decl n).used = true)) := by
  simp only [Comp.isLegacyState, Comp.storeLet, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, ⟨⟨h3, h4⟩, h5⟩ | ⟨⟨h3, _⟩, h4⟩⟩ := h
  · exact ⟨h1, h2, h4, .inr ⟨h3, h5⟩⟩
  · exact ⟨h1, h2, h4, .inl h3⟩

/-- store.sub.legacy-reassigned-let: in runes mode no store name is promoted. -/
theorem runes_no_state (c : Comp) (E : Env) (n : Nat) (hl : c.legacy = false) : c.isLegacyState n = false ∧ ((c.env E).sub n).ref = .var n := by
  have h : c.isLegacyState n = false := by simp [Comp.isLegacyState, hl]
  exact ⟨h, by simp [Comp.env, Comp.ref, h]⟩

mutual

/-- "Assigned" includes every name of AssignedNames (sec-assignednames) of a destructuring target. -/
theorem Pat.assigns_names {n : Nat} : ∀ p : Pat, .base (.name n) ∈ p.names → p.assigns n = true
  | .tgt r path, h => by
    unfold Pat.names at h; unfold Pat.assigns
    split at h
    · rename_i c; simp at h; simp [← h, c]
    · simp at h
  | .dflt p e, h => by unfold Pat.names at h; unfold Pat.assigns; rw [p.assigns_names h]; rfl
  | .arr es, h => by unfold Pat.names at h; unfold Pat.assigns; exact es.assigns_names h
  | .obj ps, h => by unfold Pat.names at h; unfold Pat.assigns; exact ps.assigns_names h

theorem Elems.assigns_names {n : Nat} : ∀ es : Elems, .base (.name n) ∈ es.names → es.assigns n = true
  | .nil, h => by simp [Elems.names] at h
  | .skip es, h => by unfold Elems.names at h; unfold Elems.assigns; exact es.assigns_names h
  | .elem p es, h => by
    unfold Elems.names at h; unfold Elems.assigns
    rcases List.mem_append.1 h with h | h
    · rw [p.assigns_names h]; rfl
    · rw [es.assigns_names h]; simp
  | .rest p, h => by unfold Elems.names at h; unfold Elems.assigns; exact p.assigns_names h

theorem Props.assigns_names {n : Nat} : ∀ ps : Props, .base (.name n) ∈ ps.names → ps.assigns n = true
  | .nil, h => by simp [Props.names] at h
  | .prop k p ps, h => by
    unfold Props.names at h; unfold Props.assigns
    rcases List.mem_append.1 h with h | h
    · rw [p.assigns_names h]; rfl
    · rw [ps.assigns_names h]; simp
  | .rest p, h => by unfold Props.names at h; unfold Props.assigns; exact p.assigns_names h

end

/-! ## The assignment of a store name -/

theorem assignName_ver {cfg : Cfg} {md : Mode} (hd : md.der = false) {i m k : Nat} {v : Val} {st : St}
    (hne : strictEq (st.cell (.sig k)).val v = false) : (st.cell (.sig k)).ver < ((assignName cfg md i m k v st).2.2.cell (.sig k)).ver := by
  have ss : setSrc md st (.sig k) v = (.ok .undef, writeSrc md st (.sig k) v) := by
    unfold setSrc; simp only [hd, Bool.false_eq_true, ite_false, srcEq, hne]
  have lt : (st.cell (.sig k)).ver < ((writeSrc md st (.sig k) v).cell (.sig k)).ver := by simp [writeSrc, upd]
  unfold assignName; rw [ss]; dsimp only
  split
  · have g := (grow_note (.assign i m v) (writeSrc md st (.sig k) v)).trans (grow_release cfg md i m _)
    split <;> rename_i e <;> rw [e] at g
    · exact Nat.lt_of_lt_of_le lt (g.ver _)
    · have g2 : Grow _ (dropRec i m _) := ((g.trans (grow_silent _ (.rcd i m) .undef)).trans (grow_setRec _ i m ⟨.null, none, none⟩)).trans (grow_note (.drop i m) _)
      exact Nat.lt_of_lt_of_le lt (g2.ver _)
  · exact lt

/-- An assignment `S = e` of a store name that is held in a source gives the source a new version if the value is another
    one, whether or not the unsubscriber of the previous store throws. -/
theorem name_assign {md : Mode} (hd : md.der = false) {n k : Nat} {e : Expr} {v : JV} {w w1 : W} {d1 : List Dep}
    (href : (E.sub n).ref = .sig k) (he : eval E md e w = (.ok v, d1, w1)) (hne : strictEq (w1.st.cell (.sig k)).val (enc v) = false) :
    let r := (eval E md (.assign .eq (.base (.name n)) [] e) w).2.2
    r.eff = w1.eff ∧ Grow w1.st r.st ∧ (w1.st.cell (.sig k)).ver < (r.st.cell (.sig k)).ver := by
  have h : eval E md (.assign .eq (.base (.name n)) [] e) w = assignVar E md (.eq (eval E md e)) (.name n) [] w := by rw [eval_assign]; rfl
  have wv : writeVar E md (.name n) v = (do let _ ← act E md (.assign (E.sub n).inst (E.sub n).n k (enc v)); pure ()) := by
    unfold writeVar; dsimp only; rw [href]
  dsimp only
  rw [h, assignVar_nil, bind_ok (a := (v, v, true)) (ds := d1 ++ []) (w1 := w1) (by rw [compute_eq]; exact bind_ok he)]
  have goal : ((do writeVar E md (.name n) v; pure v : M JV) w1).2.2 =
      { w1 with st := (assignName E.cfg md (E.sub n).inst (E.sub n).n k (enc v) w1.st).2.2 } := by
    rw [wv]
    have a : (act E md (.assign (E.sub n).inst (E.sub n).n k (enc v)) w1).2.2 =
      { w1 with st := (assignName E.cfg md (E.sub n).inst (E.sub n).n k (enc v) w1.st).2.2 } := rfl
    rcases q : act E md (.assign (E.sub n).inst (E.sub n).n k (enc v)) w1 with ⟨r, ds, w2⟩
    rw [q] at a
    cases r with
    | ok u => rw [bind_ok (bind_ok q)]; exact a
    | error x => rw [bind_err (bind_err q)]; exact a
  change ((do writeVar E md (.name n) v; pure v : M JV) w1).2.2.eff = w1.eff ∧ Grow w1.st ((do writeVar E md (.name n) v; pure v : M JV) w1).2.2.st ∧
    _ < (((do writeVar E md (.name n) v; pure v : M JV) w1).2.2.st.cell (.sig k)).ver
  rw [goal]
  exact ⟨rfl, grow_assignName _ _ _ _ _ _ _, assignName_ver hd hne⟩

/-- store.sub.legacy-reassigned-let: after the assignment `S = e` of another store in a component that holds `S` in a source
    (`legacy_let_is_state`), the next flush runs every effect that has read `S` or `$S`. -/
theorem legacy_reassign_updates {md : Mode} (hd : md.der = false) {n k j : Nat} {e : Expr} {v : JV} {w w1 : W} {d1 : List Dep} {d : Dep}
    (href : (E.sub n).ref = .sig k) (he : eval E md e w = (.ok v, d1, w1)) (hne : strictEq (w1.st.cell (.sig k)).val (enc v) = false)
    (hl : 0 < E.limit) (hj : j < E.nEff) (ho : (w1.eff j).on = true) (hm : d ∈ (w1.eff j).deps) (hx : d.on = .src (.sig k))
    (hv : d.ver ≤ (w1.st.cell (.sig k)).ver) :
    let r := (eval E md (.assign .eq (.base (.name n)) [] e) w).2.2
    Outdated r j ∧ New r.st (flush E r).st (.runE j) := by
  obtain ⟨h1, _, h3⟩ := name_assign hd href he hne
  have o : Outdated (eval E md (.assign .eq (.base (.name n)) [] e) w).2.2 j :=
    ⟨by rw [h1]; exact ho, d, by rw [h1]; exact hm, _, hx, Nat.lt_of_le_of_lt hv h3⟩
  exact ⟨o, flush_runs hl hj o⟩

/-- An effect that has read `$S` depends on the source of `S`: the hypothesis of `legacy_reassign_updates`. -/
theorem reader_depends_name {j n k : Nat} {w u : W} (href : (E.sub n).ref = .sig k)
    (hs : Reads E .effect n (E.eff j) { w with st := note (.runE j) w.st } u) :
    ((runEffect E j w).eff j).on = true ∧ ∃ d ∈ ((runEffect E j w).eff j).deps, d.on = .src (.sig k) ∧ d.ver ≤ ((runEffect E j w).st.cell (.sig k)).ver := by
  let w0 : W := { w with st := note (.runE j) w.st }
  obtain ⟨g, hk⟩ := reads_run hs
  have g0 : Grow u.st (readSub E .effect n u).2.2.st :=
    keeps_readSub (grow_stable u.st) (fun _ => trivial) (fun _ _ _ => trivial) .effect n u (Grow.refl _)
  have ed : ((runEffect E j w).eff j) = ⟨true, true, (eval E .effect (E.eff j) w0).2.1⟩ := by unfold runEffect; simp [upd, w0]
  rw [ed]
  have rf : refVal E .effect n u = (.ok (u.st.cell (.sig k)).val, [⟨.src (.sig k), (u.st.cell (.sig k)).ver, .code⟩], u) := by
    rw [refVal_sig href]; rfl
  refine ⟨rfl, _, hk ⟨.src (.sig k), (u.st.cell (.sig k)).ver, .code⟩ ?_, rfl, ?_⟩
  · unfold readSub; rw [bind_ok rf]; exact List.mem_append_left _ (List.mem_singleton.2 rfl)
  · exact ((g0.trans g).trans (noteExn_grow _ _ _)).ver _

/-! ## Points of runs in a flush -/

theorem reach_steps {cfg : Cfg} {a b : St} (h : Reach cfg a) (k : Steps cfg [] a b) : Reach cfg b := by
  obtain ⟨C, sig, cur, h⟩ := h
  exact ⟨C, sig, cur, h.trans (k.more fun c hc => by simp at hc)⟩

theorem reach_fresh {ds : List Dep} {st : St} (h : Reach E.cfg st) : Reach E.cfg (fresh E ds st).2 :=
  reach_steps h (steps_depsOk (fun j st => steps_readDer _ _ _ _) ds st)

theorem reach_noteExn {cfg : Cfg} {st : St} (h : Reach cfg st) (heap : Nat → Obj) (r : Except Exn α) : Reach cfg (noteExn heap r st) := by
  cases r
  · exact reach_note h rfl
  · exact h

theorem reach_runEffect {w : W} (h : Reach E.cfg w.st) (j : Nat) : Reach E.cfg (runEffect E j w).st :=
  reach_noteExn (eval_reach _ _ (reach_note h rfl)) _ _

theorem reach_visit {w : W} (h : Reach E.cfg w.st) (j : Nat) : Reach E.cfg (visit E w j).st := by
  unfold visit; dsimp only; split
  · split
    · split
      · exact reach_fresh h
      · exact reach_runEffect (reach_fresh h) j
    · exact reach_runEffect h j
  · exact h

theorem reach_visits (es : List Nat) : ∀ {w : W}, Reach E.cfg w.st → Reach E.cfg (es.foldl (visit E) w).st := by
  induction es with
  | nil => exact fun h => h
  | cons j es ih => exact fun h => ih (reach_visit h j)

theorem reach_rounds (k : Nat) : ∀ {w : W}, Reach E.cfg w.st → Reach E.cfg (rounds E k w).st := by
  induction k with
  | zero => exact fun h => h
  | succ k ih =>
    intro w h; unfold rounds; dsimp only; split
    · exact reach_visits _ h
    · exact ih (reach_visits _ h)

theorem reach_flush {w : W} (h : Reach E.cfg w.st) : Reach E.cfg (flush E w).st := reach_rounds _ h

/-- Every program stays at points of runs of the machine of Pkg03Scoping05. -/
theorem reach_runProg (ops : List Op) (sig cur : Nat → Val) (heap : Nat → Obj) (nobj : Nat) (loc : Nat → JV) :
    Reach E.cfg (runProg E ops (start sig cur heap nobj loc)).st := by
  suffices h : ∀ w, Reach E.cfg w.st → Reach E.cfg (runProg E ops w).st from
    h _ ⟨[], sig, cur, .refl⟩
  intro w hw
  induction ops generalizing w with
  | nil => exact hw
  | cons o ops ih =>
    refine ih _ ?_
    cases o with
    | code e => exact reach_noteExn (eval_reach _ e hw) _ _
    | input p v => exact reach_noteExn (keeps_bindSet reach_stable .handler p v w hw) _ _
    | mount j => exact hw
    | flush => exact reach_flush hw
    | close i => exact reach_close hw i

/-! ## The previous store and the new store -/

/-- The world in which a visit in `a` begins to run the effect `j`. -/
def entry (E : Env) (a : W) (j : Nat) : W :=
  { a with st := note (.runE j) (if (a.eff j).ran then (fresh E (a.eff j).deps a.st).2 else a.st) }

/-- The world in which the first batch of a flush from `w` runs the effect `j`: after the visits of the effects before it. -/
def arrive (E : Env) (w : W) (j : Nat) : W := entry E ((List.range j).foldl (visit E) w) j

theorem visit_entry {a : W} {j : Nat} (o : Outdated a j) : Grow (eval E .effect (E.eff j) (entry E a j)).2.2.st (visit E a j).st := by
  unfold visit entry; dsimp only
  rw [ite_eq_left o.1]
  split
  · rw [fresh_outdated o.2]
    exact noteExn_grow _ _ _
  · exact noteExn_grow _ _ _

theorem entry_grow (a : W) (j : Nat) : Grow a.st (entry E a j).st := by
  unfold entry; dsimp only
  refine Grow.trans ?_ (grow_note _ _)
  split
  · exact fresh_grow _ _
  · exact Grow.refl _

theorem reach_entry {a : W} (h : Reach E.cfg a.st) (j : Nat) : Reach E.cfg (entry E a j).st := by
  unfold entry; dsimp only
  refine reach_note ?_ rfl
  split
  · exact reach_fresh h
  · exact h

theorem visits_other (es : List Nat) (j : Nat) (hj : j ∉ es) : ∀ w, (es.foldl (visit E) w).eff j = w.eff j := by
  induction es with
  | nil => exact fun _ => rfl
  | cons i es ih =>
    intro w
    exact (ih (fun h => hj (List.mem_cons_of_mem _ h)) _).trans (visit_other w i j fun h => hj (h ▸ List.mem_cons_self))

/-- The flush evaluates the code of an outdated effect from that world. -/
theorem flush_from_arrive {w : W} {j : Nat} (hl : 0 < E.limit) (hj : j < E.nEff) (h : Outdated w j) :
    Grow (eval E .effect (E.eff j) (arrive E w j)).2.2.st (flush E w).st := by
  obtain ⟨k, hk⟩ : ∃ k, E.nEff = j + 1 + k := ⟨E.nEff - (j + 1), by omega⟩
  have split : List.range E.nEff = List.range j ++ j :: (List.range k).map (j + 1 + ·) := by
    rw [hk, List.range_add, List.range_succ]; simp
  refine Grow.trans ?_ (batch_grow_flush hl w)
  unfold batch; rw [split, List.foldl_append, List.foldl_cons]
  refine Grow.trans ?_ (visits_grow _ _)
  have e : ((List.range j).foldl (visit E) w).eff j = w.eff j := visits_other _ j (by simp) w
  exact visit_entry ⟨by rw [e]; exact h.1, by rw [e]; exact h.2.grow (visits_grow _ _)⟩

theorem unsubCount_grow {a b : St} (g : Grow a b) (h : Nat) : unsubCount h a.log ≤ unsubCount h b.log := by
  obtain ⟨l, hl⟩ := g.log
  unfold unsubCount; rw [hl, List.countP_append]; omega

/-- store.sub.legacy-reassigned-let, the subscriptions: let `j` be an effect that reads `$S` (in the world `u`) and that the flush runs because `S` has been
    reassigned (`legacy_reassign_updates`), and let `S` hold the store `s2` at this evaluation. If its evaluation of
    `$S` completes, then after the flush there is a subscription to `s2`, and every subscription of `$S` to another store
    (the previous one) has been ended by exactly one call of its unsubscriber. -/
theorem legacy_switch {w u : W} {j n k s2 : Nat} {y : JV} (hr : Reach E.cfg w.st) (hf : E.cfg.fixed = true) (hl : 0 < E.limit) (hj : j < E.nEff)
    (ho : Outdated w j) (hs : Reads E .effect n (E.eff j) (arrive E w j) u) (href : (E.sub n).ref = .sig k) (hv : (u.st.cell (.sig k)).val = .obj s2)
    (hg : u.st.gone (E.sub n).inst = false) (hy : (readSub E .effect n u).1 = .ok y) :
    New w.st (flush E w).st (.runE j) ∧
    (∃ h, .sub h (E.sub n).inst (E.sub n).n s2 ∈ (flush E w).st.log) ∧
    ∀ h s' o, .sub h (E.sub n).inst (E.sub n).n s' ∈ w.st.log → s' ≠ s2 → (u.st.sub h).res = some o → (target h o).isSome = true →
      unsubCount h (flush E w).st.log = 1 := by
  refine ⟨flush_runs hl hj ho, ?_⟩
  have ra : Reach E.cfg u.st := (reads_before hs).2 (reach_entry (reach_visits _ hr) j)
  have ga : Grow w.st u.st := ((visits_grow _ w).trans (entry_grow _ j)).trans (reads_before hs).1
  have g1 := (reads_run hs).1.trans (flush_from_arrive hl hj ho)
  have rfl' := reach_flush hr
  have mostOne := fun h => unsubscribe_at_most_once rfl' hf h
  revert hv hg hy g1 ra ga hs
  generalize u = a
  intro hs hv hg hy ra ga g1
  have rf : refVal E .effect n a = (.ok (.obj s2), [⟨.src (.sig k), (a.st.cell (.sig k)).ver, .code⟩], a) := by
    rw [refVal_sig href, ← hv]; rfl
  rcases e : storeGet E.cfg .effect (E.sub n).inst (E.sub n).n (.obj s2) a.st with ⟨q, ds, st⟩
  rw [readSub_eq rf e] at hy g1
  cases q with
  | err x => simp at hy
  | ok u =>
    simp only at g1
    have I := ra.inv hf
    by_cases hp : prevStore (E.sub n).inst (E.sub n).n a.st.log = .obj s2
    · have ge : Grow a.st st := by have := grow_storeGet E.cfg .effect (E.sub n).inst (E.sub n).n (.obj s2) a.st; rw [e] at this; exact this
      have hs' : (a.st.tbl (E.sub n).inst (E.sub n).n).store = .obj s2 := by rw [I.prv]; exact hp
      constructor
      · cases hc : (a.st.tbl (E.sub n).inst (E.sub n).n).cur with
        | none => exact absurd hs' ((I.nocur _ _ hc).2 s2)
        | some h =>
          have c := I.cur _ _ h hc
          have m := I.mem2 h c.1 c.2.2.2.1
          rw [c.2.1, c.2.2.1] at m
          have := c.2.2.2.2.1; rw [hs'] at this; injection this with this; rw [← this] at m
          exact ⟨h, g1.mem (ge.mem m)⟩
      · intro h s' o hm hne ho' ht
        have hm := ga.mem hm
        have one := ended_once ra hf hm ho' ht fun hu => by
          have c := I.cur _ _ h (I.uns _ _ h hu).1
          have := c.2.2.2.2.1
          rw [hs', (I.mem1 _ _ _ _ hm).2.2.2.1] at this; injection this with this; exact hne this.symm
        have := unsubCount_grow (ge.trans g1) h
        have := mostOne h
        omega
    · have c := store_change ra hf hg hp e
      refine ⟨⟨_, g1.mem c.1⟩, fun h s' o hm hne ho' ht => ?_⟩
      have one := c.2.2.2.2 h s' o (ga.mem hm) ho' ht
      have := unsubCount_grow g1 h
      have := mostOne h
      omega

/-- store.sub.legacy-reassigned-let, runes mode: the assignment of a store name that is an ordinary variable (`runes_no_state`)
    changes the variable only. When every effect is up to date, the next flush runs nothing. -/
theorem runes_reassign_inert {md : Mode} {n x : Nat} {e : Expr} {v : JV} {w w1 : W} {d1 : List Dep} (href : (E.sub n).ref = .var x)
    (he : eval E md e w = (.ok v, d1, w1)) (hu : UpToDate E w1) :
    let r := (eval E md (.assign .eq (.base (.name n)) [] e) w).2.2
    r = { w1 with loc := upd w1.loc x v } ∧ flush E r = r := by
  have h : eval E md (.assign .eq (.base (.name n)) [] e) w = assignVar E md (.eq (eval E md e)) (.name n) [] w := by rw [eval_assign]; rfl
  have wv : writeVar E md (.name n) v = fun w => (.ok (), [], { w with loc := upd w.loc x v }) := by
    unfold writeVar; dsimp only; rw [href]
  have key : (eval E md (.assign .eq (.base (.name n)) [] e) w).2.2 = { w1 with loc := upd w1.loc x v } := by
    rw [h, assignVar_nil, bind_ok (a := (v, v, true)) (ds := d1 ++ []) (w1 := w1) (by rw [compute_eq]; exact bind_ok he)]
    change ((do writeVar E md (.name n) v; pure v : M JV) w1).2.2 = _
    rw [bind_ok (a := ()) (ds := []) (w1 := { w1 with loc := upd w1.loc x v }) (by rw [wv])]; rfl
  exact ⟨key, flush_upToDate (by rw [key]; exact hu)⟩

/-! ## Server rendering -/

/-- The subscriptions of a name in a table of a log, newest first. -/
def subsOf (i m : Nat) (st : St) : List Nat := st.log.filterMap (Ev.subs i m)

/-- store.sub.server, reads: an evaluation of `$name` during the rendering of an instance subscribes exactly once if the record of
    `$name` in the table of the instance does not hold the store, and not at all if it does; it returns
    the most recent value `u` that the store has passed to the subscriber (as store.sub.value says). -/
theorem server_read {md : Mode} (ht : md.tear = false) {n s : Nat} {y : JV} {w w0 w' : W} {d0 d : List Dep} (hr : Reach E.cfg w0.st)
    (hf : E.cfg.fixed = true) (hc : E.cfg.callable s = true) (hg : w0.st.gone (E.sub n).inst = false) (hs : refVal E md n w = (.ok (.obj s), d0, w0))
    (h : readSub E md n w = (.ok y, d, w')) :
    let i := (E.sub n).inst
    let m := (E.sub n).n
    (prevStore i m w0.st.log = .obj s → subsOf i m w'.st = subsOf i m w0.st) ∧
    (prevStore i m w0.st.log ≠ .obj s → subsOf i m w'.st = w0.st.nsub :: subsOf i m w0.st ∧ .sub w0.st.nsub i m s ∈ w'.st.log) ∧
    ∃ k u, lastSub i m w'.st.log = some k ∧ .sub k i m s ∈ w'.st.log ∧ y = dec u ∧ u.same ((lastRun k w'.st.log).getD .undef) := by
  dsimp only
  rcases e : storeGet E.cfg md (E.sub n).inst (E.sub n).n (.obj s) w0.st with ⟨q, ds, st⟩
  rw [readSub_eq hs e] at h
  cases q with
  | err x => simp at h
  | ok u =>
    simp only [Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨hy, _, rfl⟩ := h
    refine ⟨fun hp => ?_, fun hp => ?_, ?_⟩
    · have k := (same_store_no_call hr hf (md := md) hg (.obj hc) hp).1
      rw [e] at k; unfold subsOf; rw [k]; simp [List.filterMap_cons, Ev.subs]
    · have en : (ended E.cfg md (E.sub n).inst (E.sub n).n (.obj s) w0.st).1 = none := by
        have k := storeGet_change (md := md) (i := (E.sub n).inst) (n := (E.sub n).n) (.obj hc) hg (by rw [(hr.inv hf).prv]; exact hp)
        rw [e] at k
        rcases q : ended E.cfg md (E.sub n).inst (E.sub n).n (.obj s) w0.st with ⟨z, dz, sz⟩
        rw [q] at k
        cases z with
        | none => rfl
        | some z => simp at k
      obtain ⟨l, l', h1, h2, _⟩ := first_evaluation_subscribes hr hf (md := md) hc hg hp en
      rw [e] at h1; simp only at h1
      have none' : ∀ l'' : List Ev, (∀ e ∈ l'', e ∈ l ++ l') → l''.filterMap (Ev.subs (E.sub n).inst (E.sub n).n) = [] := by
        intro l'' hl
        rw [List.filterMap_eq_nil_iff]
        intro ev hev
        cases ev with
        | sub h i' n' s' => exact absurd (hl _ hev) (h2 h i' n' s')
        | _ => rfl
      refine ⟨?_, by show _ ∈ st.log; rw [h1]; simp⟩
      unfold subsOf; show st.log.filterMap _ = _
      rw [h1, List.filterMap_append, List.filterMap_cons, List.filterMap_append, none' l fun e h => List.mem_append_left _ h,
        none' l' fun e h => List.mem_append_right _ h]
      simp [Ev.subs]
    · obtain ⟨k, a, b, c⟩ := store_value hr hf e hg fun t => by rw [ht] at t; simp at t
      exact ⟨k, u, a, b, hy.symm, c⟩

/-- store.sub.server, the number of subscriptions: once per store value and instance. If the store name of `$name` keeps its value
    `v`, the whole rendering, or any program, subscribes at most once in the table of the instance. -/
theorem server_once (hf : E.cfg.fixed = true) {st : St} (hr : Reach E.cfg st) (i m : Nat) (v : Val) (hv : ∀ u, .get i m u ∈ st.log → u = v)
    (hd : .drop i m ∉ st.log) : (subsOf i m st).length ≤ 1 := subscribe_at_most_once hr hf i m v hv hd

/-- The end of an instance: every subscription of its table has been ended by exactly one call. -/
theorem close_ends (hf : E.cfg.fixed = true) {st : St} (hr : Reach E.cfg st) (i : Nat) {h m s : Nat} {o : RObj}
    (hm : .sub h i m s ∈ (close E.cfg i st).log) (ho : ((close E.cfg i st).sub h).res = some o) (ht : (target h o).isSome = true) :
    unsubCount h (close E.cfg i st).log = 1 := unsubscribe_destroy (reach_close hr i) hf (close_gone i st) hm ho ht

/-- store.sub.server, the end: when the rendering of the instance `i` has finished, every subscription that it created (whatever
    code it ran, child instances included) has been ended by exactly one call of its unsubscriber. -/
theorem server_unsubscribed (hf : E.cfg.fixed = true) {md : Mode} {i : Nat} {body : Expr} {x : JV} {w w' : W} {d : List Dep} (hr : Reach E.cfg w.st)
    (h : eval E md (.comp i body) w = (.ok x, d, w')) {k m s : Nat} {o : RObj} (hm : .sub k i m s ∈ w'.st.log)
    (ho : (w'.st.sub k).res = some o) (ht : (target k o).isSome = true) : unsubCount k w'.st.log = 1 := by
  have rb := eval_reach md body hr
  rcases e : eval E md body w with ⟨r, ds, w1⟩
  rw [eval] at h; unfold rendered at h; dsimp only at h; rw [e] at h rb
  cases r with
  | ok v =>
    simp only [Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
    exact close_ends hf rb i hm ho ht
  | error v => simp at h

/-- The same for a rendering that throws, in an implementation that unsubscribes then (`Env.unwind`); store.sub.server
    speaks only about a component that has finished rendering. -/
theorem server_unsubscribed_throw (hf : E.cfg.fixed = true) (hu : E.unwind = true) {md : Mode} {i : Nat} {body : Expr} {x : Exn} {w w' : W} {d : List Dep}
    (hr : Reach E.cfg w.st) (h : eval E md (.comp i body) w = (.error x, d, w')) {k m s : Nat} {o : RObj} (hm : .sub k i m s ∈ w'.st.log)
    (ho : (w'.st.sub k).res = some o) (ht : (target k o).isSome = true) : unsubCount k w'.st.log = 1 := by
  have rb := eval_reach md body hr
  rcases e : eval E md body w with ⟨r, ds, w1⟩
  rw [eval] at h; unfold rendered at h; dsimp only at h; rw [e] at h rb
  cases r with
  | ok v => simp at h
  | error v =>
    simp only [hu, ite_true, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
    exact close_ends hf rb i hm ho ht

/-- store.sub.server, development mode: the evaluation throws `store_invalid_shape` exactly for a store name that holds neither
    `undefined`, `null` nor an object with a callable `subscribe` (store.sub.invalid-shape). -/
theorem server_shape {md : Mode} {n : Nat} {s : Val} {w w0 : W} {d0 : List Dep} (hs : refVal E md n w = (.ok s, d0, w0)) :
    (readSub E md n w).1 = .error (.code "store_invalid_shape") ↔
      E.cfg.dev = true ∧ s ≠ .undef ∧ s ≠ .null ∧ ∀ o, s = .obj o → E.cfg.callable o = false := by
  rw [← invalid_shape (md := md) (i := (E.sub n).inst) (n := (E.sub n).n) (st := w0.st)]
  rcases e : storeGet E.cfg md (E.sub n).inst (E.sub n).n s w0.st with ⟨q, ds, st⟩
  rw [readSub_eq hs e]
  cases q <;> simp

/-- store.sub.server, assignments: `$name = e` calls `set` on the server as on the client, and the next evaluation gives the value
    (`assign_store`, `read_after_sets`; compound, update and member assignments: `compound_store`, `update_store`, `mutate_store`,
    which hold for every `md`). -/
theorem server_assign {i n s : Nat} {e : Expr} {v : JV} {w w0 w1 : W} {d0 d1 : List Dep} (hc : E.cfg.callable s = true)
    (hs : refVal E .handler n w = (.ok (.obj s), d0, w0)) (he : eval E .handler e w0 = (.ok v, d1, w1))
    (hn : (callSet E.cfg .handler s (enc v) w1.st).1 = .ok .undef) :
    let r := eval E .handler (.comp i (.assign .eq (.base (.sub n)) [] e)) w
    r.1 = .ok v ∧ ∃ st, calls st = (s, enc v) :: calls w1.st ∧ r.2.2.st = close E.cfg i st := by
  have k := assign_store hc hs he
  rcases z : eval E .handler (.assign .eq (.base (.sub n)) [] e) w with ⟨r, ds, w2⟩
  have kv := k.value hn
  rw [z] at k kv; simp only at kv; subst kv
  have : eval E .handler (.comp i (.assign .eq (.base (.sub n)) [] e)) w = (.ok v, ds, { w2 with st := close E.cfg i w2.st }) := by
    rw [eval]; unfold rendered; dsimp only; rw [z]
  dsimp only; rw [this]
  exact ⟨rfl, w2.st, k.1, rfl⟩

end Pkg03Scoping06
end SvelteStdlib
