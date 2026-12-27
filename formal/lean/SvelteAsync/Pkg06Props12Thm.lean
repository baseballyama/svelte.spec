/-
  Annex D.9 (SvelteAsync), work package 06-props-12: the theorems about inspect.fork. A fork causes no
  `"update"` call when it is created, when it is discarded, and when other writes are flushed while it is
  pending; `commit()` causes exactly one call of each `$inspect` that reads a signal which it changes.
-/
import SvelteAsync.Pkg06Props12World

namespace SvelteAsync.Pkg06Props12

open SvelteReactivity (Sig Prog)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## The pass over the eager effects -/

/-- The dependencies recorded in `o` are current in `o'` exactly if no signal read in `o` differs. -/
theorem cons_snap (o o' : Sig → V) (es : List (Prog V)) :
    cons o' (snap o es) = true ↔ ∀ s ∈ sigs o es, o s = o' s := by
  rw [cons_iff]
  simp only [snap, List.mem_map]
  constructor
  · intro h s hs
    exact (h (s, o s) ⟨s, hs, rfl⟩).symm
  · rintro h p ⟨s, hs, rfl⟩
    exact (h s hs).symm

/-- A run whose dependencies are current would read the same signals with the same values. -/
theorem snap_congr {o o' : Sig → V} {es : List (Prog V)} (h : ∀ s ∈ sigs o es, o s = o' s) :
    snap o' es = snap o es := by
  have hr : sigs o' es = sigs o es := by
    unfold sigs at h ⊢
    induction es with
    | nil => rfl
    | cons p es ih =>
      simp only [List.flatMap_cons, List.mem_append] at h ⊢
      rw [(Prog.eval_congr o o' p (fun s hs => h s (.inl hs))).2, ih (fun s hs => h s (.inr hs))]
  unfold snap
  rw [hr]
  exact List.map_congr_left (fun s hs => by rw [h s hs])

/-- Every eager effect has last run with the values of the world `o`. -/
def Cur (o : Sig → V) (s : ISt V) : Prop := ∀ I ∈ s.ins, I.deps = snap o I.exprs

theorem changed_iff (o o' : Sig → V) (I : Insp V) :
    changed o o' I = true ↔ ∃ s ∈ sigs o I.exprs, o s ≠ o' s := by
  simp [changed]

/-- An eager effect that is current in `o` runs in `o'` exactly if a signal that it reads changed. -/
theorem runI_eq {o o' : Sig → V} {I : Insp V} (h : I.deps = snap o I.exprs) :
    runI o' I = ({ I with deps := snap o' I.exprs },
      if changed o o' I then [⟨I.id, false, vals o' I.exprs⟩] else []) := by
  unfold runI
  by_cases hc : cons o' I.deps = true
  · have hc' := hc
    rw [h, cons_snap] at hc'
    have : changed o o' I = false := by
      rw [Bool.eq_false_iff]
      intro hx
      obtain ⟨s, hs, hne⟩ := (changed_iff o o' I).1 hx
      exact hne (hc' s hs)
    rw [ite_eq_left hc, this, snap_congr hc', ← h]
    rfl
  · have : changed o o' I = true := by
      rw [changed_iff]
      rw [h, cons_snap] at hc
      simpa using hc
    rw [ite_eq_right hc, this]
    rfl

theorem cur_pass {o o' : Sig → V} {s : ISt V} (h : Cur o s) : Cur o' (pass s o') := by
  intro I hI
  simp only [pass, List.mem_map] at hI
  obtain ⟨J, hJ, rfl⟩ := hI
  rw [runI_eq (h J hJ)]

/-- The calls of one pass: one `"update"` for each eager effect that reads a changed signal. -/
theorem pass_calls {o o' : Sig → V} {s : ISt V} (h : Cur o s) :
    (pass s o').calls = s.calls ++
      (s.ins.filter (changed o o')).map (fun I => ⟨I.id, false, vals o' I.exprs⟩) := by
  simp only [pass]
  congr 1
  have : ∀ l : List (Insp V), (∀ I ∈ l, I.deps = snap o I.exprs) → l.flatMap (fun I => (runI o' I).2) =
      (l.filter (changed o o')).map (fun I => ⟨I.id, false, vals o' I.exprs⟩) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons I l ih =>
      rw [List.flatMap_cons, ih (fun J hJ => hl J (List.mem_cons_of_mem _ hJ)), runI_eq (hl I List.mem_cons_self)]
      cases hc : changed o o' I <;> simp [hc]
  exact this s.ins h

/-- A pass in a world in which every eager effect reads the same values does nothing. -/
theorem pass_id {o o' : Sig → V} {s : ISt V} (h : Cur o s)
    (hs : ∀ I ∈ s.ins, ∀ x ∈ sigs o I.exprs, o x = o' x) : pass s o' = s := by
  have hid : ∀ I ∈ s.ins, runI o' I = (I, []) := by
    intro I hI
    unfold runI
    rw [ite_eq_left (by rw [h I hI, cons_snap]; exact hs I hI)]
  unfold pass
  have h1 : s.ins.map (fun I => (runI o' I).1) = s.ins := by
    conv => rhs; rw [← List.map_id s.ins]
    exact List.map_congr_left (fun I hI => by rw [hid I hI]; rfl)
  have h2 : s.ins.flatMap (fun I => (runI o' I).2) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro I hI
    rw [hid I hI]
  rw [h1, h2, List.append_nil]

theorem foldl_pass_id {o : Sig → V} {s : ISt V} (h : Cur o s) : ∀ (l : List (Sig → V)),
    (∀ o' ∈ l, ∀ I ∈ s.ins, ∀ x ∈ sigs o I.exprs, o x = o' x) → l.foldl pass s = s
  | [], _ => rfl
  | o' :: l, hl => by
    rw [List.foldl_cons, pass_id h (hl o' List.mem_cons_self)]
    exact foldl_pass_id h l (fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem cur_foldl {s : ISt V} : ∀ (l : List (Sig → V)) (o o' : Sig → V), Cur o s →
    Cur o' ((l ++ [o']).foldl pass s) := by
  intro l
  induction l generalizing s with
  | nil => intro o o' h; exact cur_pass h
  | cons x l ih => intro o o' h; exact ih x o' (cur_pass h)

theorem foldl_pass_base (l : List (Sig → V)) : ∀ s : ISt V, (l.foldl pass s).base = s.base := by
  induction l with
  | nil => intro s; rfl
  | cons o l ih => intro s; rw [List.foldl_cons, ih]; rfl

/-! ## Reachable states -/

theorem ireach_base {A : App V} {s : ISt V} (h : IReach A s) : Reach A s.base := by
  induction h with
  | init => exact .init
  | step e _ ih =>
    cases e with
    | ev e => exact .step _ ih
    | inspect es => exact ih

/-- In every reachable state, the last run of every eager effect read the values that the real world has
  now: no `"update"` call is missing, and none is made later for a change that has passed. -/
theorem ireach_cur {A : App V} (hA : A.variant = .model) {s : ISt V} (h : IReach A s) :
    Cur (world A s.base) s := by
  induction h with
  | init => intro I hI; simp [iinit] at hI
  | @step s e h ih =>
    cases e with
    | ev e0 =>
      let e := drop A s.base e0
      have hw : world A (step A s.base e) = world A (pre s.base e) := by
        unfold world; rw [eagerSrc_step hA (ireach_base h) e]
      show Cur (world A (step A s.base e)) _
      rw [hw]
      have := cur_foldl ((parts e).map (fun x => world A (pre s.base x))) _ (world A (pre s.base e)) ih
      simpa [istep, worlds, Cur] using this
    | inspect es =>
      intro I hI
      simp only [istep, List.mem_append, List.mem_singleton] at hI
      rcases hI with hI | rfl
      · exact ih I hI
      · rfl

/-- An input after each of whose writes every eager effect reads the values it has read causes no call. -/
theorem quiet_event {A : App V} (hA : A.variant = .model) {s : ISt V} (h : IReach A s) (e : Event V)
    (hq : ∀ x ∈ parts (drop A s.base e) ++ [drop A s.base e], ∀ I ∈ s.ins, ∀ y ∈ sigs (world A s.base) I.exprs,
      world A s.base y = world A (pre s.base x) y) :
    (istep A s (.ev e)).calls = s.calls := by
  simp only [istep]
  rw [foldl_pass_id (ireach_cur hA h)]
  intro o' ho'
  simp only [worlds, List.mem_map] at ho'
  obtain ⟨x, hx, rfl⟩ := ho'
  exact hq x hx

/-! ## The fork is not committed -/

/-- **Creating a fork causes no call** (inspect.fork): whatever the function of the fork writes, and
  whatever is inspected, no callback is called when `fork(fn)` runs, after any of its writes. -/
theorem fork_silent {A : App V} (hA : A.variant = .model) {s : ISt V} (h : IReach A s) (t : Nat)
    (ws : List (Nat × V)) : (istep A s (.ev (.fork t ws))).calls = s.calls := by
  apply quiet_event hA h
  intro x hx I _ y _
  have : ∃ ws', x = .fork t ws' := by
    simp only [drop, parts, List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨n, _, rfl⟩ | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨ws', rfl⟩ := this
  unfold world
  rw [eagerSrc_fork hA (ireach_base h)]

/-- **Discarding a fork causes no call** (inspect.fork). -/
theorem discard_silent {A : App V} (hA : A.variant = .model) {s : ISt V} (h : IReach A s) (t : Nat) :
    (istep A s (.ev (.discard t))).calls = s.calls := by
  apply quiet_event hA h
  intro x hx I _ y _
  simp only [drop, parts, List.nil_append, List.mem_singleton] at hx
  subst hx
  unfold world
  rw [eagerSrc_discard hA (ireach_base h)]

/-- The settlement of async work, also of a fork, causes no call, although it can commit batches. -/
theorem resolve_silent {A : App V} (hA : A.variant = .model) {s : ISt V} (h : IReach A s) (r : Rid) (v : V) :
    (istep A s (.ev (.resolve r v))).calls = s.calls := by
  apply quiet_event hA h
  intro x hx I _ y _
  simp only [drop, parts, List.nil_append, List.mem_singleton] at hx
  subst hx
  unfold world
  rw [eagerSrc_resolve hA (ireach_base h)]

theorem keep_mem : ∀ {ws : List (Nat × V)} (src : Nat → V) {p : Nat × V}, p ∈ keep src ws → p ∈ ws
  | [], _, _, h => by simp [keep] at h
  | (i, v) :: ws, src, p, h => by
    unfold keep at h
    split at h
    · exact List.mem_cons_of_mem _ (keep_mem _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (keep_mem _ h)

/-- The sources after a list of writes. -/
def assign (src : Nat → V) (ws : List (Nat × V)) : Nat → V :=
  ws.foldl (fun s p => fun j => if j = p.1 then p.2 else s j) src

/-- The writes that `keep` leaves out change nothing (sec-internalset, step 1): the sources have the same
  values after the writes that it keeps. -/
theorem keep_assign : ∀ (ws : List (Nat × V)) (src : Nat → V), assign src (keep src ws) = assign src ws
  | [], _ => rfl
  | (i, v) :: ws, src => by
    unfold keep
    split
    · next h =>
      rw [keep_assign ws src]
      have : (fun j => if j = i then v else src j) = src := by
        funext j
        by_cases hj : j = i
        · simp [hj, h]
        · simp [hj]
      show assign src ws = assign (fun j => if j = i then v else src j) ws
      rw [this]
    · exact keep_assign ws _

/-- The write of the sources `is` is unrelated to `I`: no signal that `I` reads has another value when only
  these sources have other values. -/
def Unrelated (A : App V) (st : St V) (is : List Nat) (I : Insp V) : Prop :=
  ∀ src : Nat → V, (∀ i, i ∉ is → src i = eagerSrc A st i) →
    ∀ y ∈ sigs (world A st) I.exprs, ov A src y = world A st y

/-- **Flushing an unrelated write causes no call** (inspect.fork): in every reachable state, with any
  forks pending, an update that writes only sources on which no inspected expression depends calls no
  callback, neither when the writes are made nor when they are flushed. -/
theorem unrelated_silent {A : App V} (hA : A.variant = .model) {s : ISt V} (h : IReach A s) (t : Nat)
    (ws : List (Nat × V)) (hu : ∀ I ∈ s.ins, Unrelated A s.base (ws.map (·.1)) I) :
    (istep A s (.ev (.update t ws))).calls = s.calls := by
  apply quiet_event hA h
  intro x hx I hI y hy
  have : ∃ ws', x = .update t ws' ∧ ∀ p ∈ ws', p ∈ ws := by
    simp only [drop, parts, List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨n, _, rfl⟩ | rfl
    · exact ⟨_, rfl, fun p hp => keep_mem _ (List.mem_of_mem_take hp)⟩
    · exact ⟨_, rfl, fun p hp => keep_mem _ hp⟩
  obtain ⟨ws', rfl, hsub⟩ := this
  refine (hu I hI _ (fun i hi => ?_) y hy).symm
  apply eagerSrc_update hA (ireach_base h)
  intro p hp he
  exact hi (List.mem_map.2 ⟨p, hsub p hp, he⟩)

/-! ## The fork is invisible -/

/-- The simulation `Rel` of `Fork.lean`, with the same eager effects and calls. -/
structure IRel (t : Nat) (sf sn : ISt V) : Prop where
  base : Rel t sf.base sn.base
  ins : sf.ins = sn.ins
  calls : sf.calls = sn.calls

theorem rel_eagerSrc (A : App V) {t : Nat} {sf sn : St V} (R : Rel t sf sn) :
    eagerSrc A sf = eagerSrc A sn := by
  have hreal : realWs sf = realWs sn := by
    unfold realWs
    rw [← R.bs, filter_fl]
    intro b hb hf
    exact R.ne hb (by simpa using hf)
  unfold eagerSrc
  rw [hreal, R.done]

theorem foldl_pass_eq : ∀ (l : List (Sig → V)) {a b : ISt V}, a.ins = b.ins → a.calls = b.calls →
    (l.foldl pass a).ins = (l.foldl pass b).ins ∧ (l.foldl pass a).calls = (l.foldl pass b).calls
  | [], _, _, h, h' => ⟨h, h'⟩
  | o :: l, a, b, h, h' => foldl_pass_eq l (a := pass a o) (b := pass b o) (by simp [pass, h]) (by simp [pass, h, h'])

theorem rel_worlds (A : App V) {t : Nat} {sf sn : St V} (R : Rel t sf sn) {e : Event V} (he : Avoids t e) :
    worlds A sf e = worlds A sn e := by
  unfold worlds
  apply List.map_congr_left
  intro x hx
  have hax : Avoids t x := by
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · cases e <;> simp only [parts, List.mem_map, List.not_mem_nil] at hx
      · obtain ⟨_, _, rfl⟩ := hx; exact he
      · obtain ⟨_, _, rfl⟩ := hx; exact he
    · exact he
  unfold world
  rw [rel_eagerSrc A (rel_pre R x hax)]

theorem avoids_drop (A : App V) (st : St V) {t : Nat} {e : Event V} (h : Avoids t e) : Avoids t (drop A st e) := by
  cases e <;> exact h

theorem rel_drop (A : App V) {t : Nat} {sf sn : St V} (R : Rel t sf sn) (e : Event V) :
    drop A sf e = drop A sn e := by
  cases e <;> simp only [drop] <;> rw [rel_eagerSrc A R]

theorem irel_step (A : App V) (hA : A.variant = .model) {t : Nat} {sf sn : ISt V} (R : IRel t sf sn)
    {e : IEvent V} (he : IAvoids t e) : IRel t (istep A sf e) (istep A sn e) := by
  cases e with
  | ev e =>
    have he' := avoids_drop A sn.base he
    obtain ⟨h1, h2⟩ := foldl_pass_eq (worlds A sn.base (drop A sn.base e)) R.ins R.calls
    refine ⟨?_, ?_, ?_⟩ <;> simp only [istep] <;> rw [rel_drop A R.base]
    · exact rel_step A hA R.base _ he'
    all_goals rw [rel_worlds A R.base he']
    · exact h1
    · exact h2
  | inspect es =>
    have hw : world A sf.base = world A sn.base := by unfold world; rw [rel_eagerSrc A R.base]
    refine ⟨R.base, ?_, ?_⟩ <;> simp only [istep] <;> rw [hw, R.ins]
    rw [R.calls]

theorem irel_exec (A : App V) (hA : A.variant = .model) {t : Nat} : ∀ (es : List (IEvent V)) {sf sn : ISt V},
    IRel t sf sn → (∀ e ∈ es, IAvoids t e) → IRel t (iexec A sf es) (iexec A sn es)
  | [], _, _, R, _ => R
  | e :: es, _, _, R, h =>
    irel_exec A hA es (irel_step A hA R (h e List.mem_cons_self)) (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem irel_fork (A : App V) (hA : A.variant = .model) {s : ISt V} (h : IReach A s) {t : Nat}
    (ht : s.base.clock ≤ t) (ws : List (Nat × V)) : IRel t (istep A s (.ev (.fork t ws))) s := by
  have hid : (worlds A s.base (.fork t (keep (eagerSrc A s.base) ws))).foldl pass s = s := by
    apply foldl_pass_id (ireach_cur hA h)
    intro o' ho' I _ y _
    simp only [worlds, parts, List.mem_map, List.mem_append, List.mem_singleton] at ho'
    obtain ⟨x, ⟨n, _, rfl⟩ | rfl, rfl⟩ := ho' <;> unfold world <;> rw [eagerSrc_fork hA (ireach_base h)]
  refine ⟨rel_fork A hA (ireach_base h) ht _, ?_, ?_⟩ <;> simp only [istep, drop] <;> rw [hid]

theorem ireach_exec {A : App V} : ∀ (es : List (IEvent V)) {s : ISt V}, IReach A s → IReach A (iexec A s es)
  | [], _, h => h
  | e :: es, _, h => ireach_exec es (.step e h)

theorem iexec_append (A : App V) : ∀ (es es' : List (IEvent V)) (s : ISt V),
    iexec A s (es ++ es') = iexec A (iexec A s es) es'
  | [], _, _ => rfl
  | e :: es, es', s => iexec_append A es es' (istep A s e)

theorem rel_discard (A : App V) (hA : A.variant = .model) {t : Nat} {sf sn : St V} (R : Rel t sf sn)
    (hn : Reach A sn) : Rel t (step A sf (.discard t)) sn := by
  have R1 : Rel t (pre sf (.discard t)) sn := by
    simp only [pre]
    cases hf : findFork sf t with
    | none => exact R
    | some f =>
      refine ⟨R.done, R.shown, R.dom, R.hist, ?_, ?_, R.clock⟩
      · rw [← R.bs]
        unfold fl
        rw [List.filter_filter]
        exact List.filter_congr (fun b _ => by simp)
      · intro b hb _
        exact R.fork b (List.mem_filter.1 hb).1 (by assumption)
  have := rel_settle A hA (rel_revalAll A R1)
  rwa [settle_revalAll_id A hA hn] at this

/-- **A pending fork is invisible to `$inspect`** (inspect.fork): in every reachable state, for all writes
  of the fork and all later inputs that do not commit or discard it (updates of any source, their flushes,
  other forks, settlements, new `$inspect`s), the calls of the callbacks so far are the same as without the
  fork, with the same values and in the same order. -/
theorem fork_invisible {A : App V} (hA : A.variant = .model) {s : ISt V} (h : IReach A s) {t : Nat}
    (ht : s.base.clock ≤ t) (ws : List (Nat × V)) (es : List (IEvent V)) (hes : ∀ e ∈ es, IAvoids t e) :
    (iexec A s (.ev (.fork t ws) :: es)).calls = (iexec A s es).calls :=
  (irel_exec A hA es (irel_fork A hA h ht ws) hes).calls

/-- **A discarded fork leaves no trace in the calls** (inspect.fork): the same, when the fork is discarded
  after `es` and other inputs `es'` follow. -/
theorem discard_invisible {A : App V} (hA : A.variant = .model) {s : ISt V} (h : IReach A s) {t : Nat}
    (ht : s.base.clock ≤ t) (ws : List (Nat × V)) (es es' : List (IEvent V))
    (hes : ∀ e ∈ es, IAvoids t e) (hes' : ∀ e ∈ es', IAvoids t e) :
    (iexec A s (.ev (.fork t ws) :: es ++ .ev (.discard t) :: es')).calls = (iexec A s (es ++ es')).calls := by
  have R := irel_exec A hA es (irel_fork A hA h ht ws) hes
  have hr : IReach A (iexec A s (.ev (.fork t ws) :: es)) := ireach_exec _ h
  have hn := ireach_base (ireach_exec es h)
  have hid : (worlds A (iexec A s (.ev (.fork t ws) :: es)).base (.discard t)).foldl pass
      (iexec A s (.ev (.fork t ws) :: es)) = iexec A s (.ev (.fork t ws) :: es) := by
    apply foldl_pass_id (ireach_cur hA hr)
    intro o' ho' I _ y _
    simp only [worlds, parts, List.nil_append, List.map_cons, List.map_nil, List.mem_singleton] at ho'
    subst ho'
    unfold world
    rw [eagerSrc_discard hA (ireach_base hr)]
  have R' : IRel t (istep A (iexec A s (.ev (.fork t ws) :: es)) (.ev (.discard t))) (iexec A s es) := by
    refine ⟨rel_discard A hA R.base hn, ?_, ?_⟩ <;> simp only [istep, drop] <;> rw [hid]
    · exact R.ins
    · exact R.calls
  rw [iexec_append, iexec_append]
  exact (irel_exec A hA es' R' hes').calls

/-! ## The fork is committed -/

/-- **`commit()` calls the callbacks** (inspect.fork): in every reachable state, `commit()` adds to the
  calls exactly one `"update"` for each `$inspect` that reads a signal (a source, or a derived) whose value
  the commit changes, with the values of its expressions after the commit, and no other call. These calls are
  made by the synchronous part of `commit()`, also while async work of the fork is pending. -/
theorem commit_calls {A : App V} (hA : A.variant = .model) {s : ISt V} (h : IReach A s) (t : Nat) :
    let o := world A s.base
    let o' := world A (pre s.base (.commitFork t))
    (istep A s (.ev (.commitFork t))).calls =
      s.calls ++ (s.ins.filter (changed o o')).map (fun I => ⟨I.id, false, vals o' I.exprs⟩) := by
  simp only [istep, drop, worlds, parts, List.nil_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  exact pass_calls (ireach_cur hA h)

/-- The numbers of the `$inspect`s are distinct: each is its position. -/
theorem ids_nodup {A : App V} {s : ISt V} (h : IReach A s) :
    s.ins.map (·.id) = List.range s.ins.length := by
  have hf : ∀ (l : List (Sig → V)) (a : ISt V), (l.foldl pass a).ins.map (·.id) = a.ins.map (·.id) := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons o l ih =>
      intro a
      rw [List.foldl_cons, ih]
      simp only [pass, List.map_map]
      apply List.map_congr_left
      intro I _
      simp only [Function.comp, runI]
      split <;> rfl
  induction h with
  | init => rfl
  | @step s e _ ih =>
    cases e with
    | ev e =>
      have h1 := hf (worlds A s.base (drop A s.base e)) s
      have h2 := congrArg List.length h1
      simp only [List.length_map] at h2
      simp only [istep]
      rw [h1, h2, ih]
    | inspect es => simp [istep, ih, List.range_succ]

theorem filter_id {l : List (Insp V)} (hn : (l.map (·.id)).Nodup) (p : Insp V → Bool) {I : Insp V}
    (hI : I ∈ l) (hp : p I = true) : (l.filter p).filter (fun J => decide (J.id = I.id)) = [I] := by
  induction l with
  | nil => simp at hI
  | cons J l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 hI with rfl | hI
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos (by simp)]
      congr 1
      rw [List.filter_eq_nil_iff]
      intro K hK
      simp only [decide_eq_true_eq]
      exact fun he => hn.1 ⟨K, (List.mem_filter.1 hK).1, he⟩
    · have hne : J.id ≠ I.id := fun he => hn.1 ⟨I, hI, he.symm⟩
      by_cases hj : p J = true
      · rw [List.filter_cons_of_pos hj, List.filter_cons_of_neg (by simpa using hne)]
        exact ih hn.2 hI
      · rw [List.filter_cons_of_neg hj]
        exact ih hn.2 hI

/-- **Committing the fork applies the write, which causes an `"update"` call** (inspect.fork): if an
  inspected expression reads a source that the fork wrote, no later batch has written the source, and the
  value differs from the current one, `commit()` calls the callback of that `$inspect` exactly once, with
  `"update"` and values in which the source has the value written in the fork. -/
theorem commit_update {A : App V} (hA : A.variant = .model) {s : ISt V} (h : IReach A s) {t : Nat}
    {f : Batch V} (hf : findFork s.base t = some f) {w : W V} (hw : w ∈ f.ws)
    (hlast : ∀ w' ∈ s.base.hist, w'.src = w.src → w'.bid ≤ t) (hne : w.val ≠ eagerSrc A s.base w.src)
    {I : Insp V} (hI : I ∈ s.ins) (hr : Sig.src w.src ∈ sigs (world A s.base) I.exprs) :
    ∃ new, (istep A s (.ev (.commitFork t))).calls = s.calls ++ new ∧
      ∃ o' : Sig → V, new.filter (fun c => decide (c.id = I.id)) = [⟨I.id, false, vals o' I.exprs⟩] ∧
        o' = world A (istep A s (.ev (.commitFork t))).base ∧ o' (.src w.src) = w.val := by
  refine ⟨_, commit_calls hA h t, world A (pre s.base (.commitFork t)), ?_, ?_, ?_⟩
  · have hov : ∀ st : St V, world A st (.src w.src) = eagerSrc A st w.src := fun _ => rfl
    have hc : changed (world A s.base) (world A (pre s.base (.commitFork t))) I = true := by
      rw [changed_iff]
      refine ⟨_, hr, ?_⟩
      rw [hov, hov, commit_applies hA (ireach_base h) hf hw hlast]
      exact fun he => hne he.symm
    have hn : (s.ins.map (·.id)).Nodup := by rw [ids_nodup h]; exact List.nodup_range
    rw [List.filter_map]
    have := filter_id hn _ hI hc
    simp only [Function.comp_def]
    rw [this]
    rfl
  · show _ = world A (step A s.base _)
    unfold world
    rw [eagerSrc_step hA (ireach_base h)]
    rfl
  · exact commit_applies hA (ireach_base h) hf hw hlast

/-- **A commit that changes nothing causes no call** (inspect.fork, inspect.unchanged,
  async.fork.commit-order): if every source that the fork wrote has been written by a later batch, or
  already has the value written in the fork, `commit()` calls no callback. -/
theorem commit_superseded {A : App V} (hA : A.variant = .model) {s : ISt V} (h : IReach A s) {t : Nat}
    {f : Batch V} (hf : findFork s.base t = some f)
    (hs : ∀ w ∈ f.ws, (∃ w' ∈ s.base.hist, w'.src = w.src ∧ t < w'.bid) ∨ w.val = eagerSrc A s.base w.src) :
    (istep A s (.ev (.commitFork t))).calls = s.calls := by
  have hR := ireach_base h
  have he : eagerSrc A (pre s.base (.commitFork t)) = eagerSrc A s.base := by
    funext i
    by_cases hl : ∃ w ∈ s.base.hist, w.src = i ∧ t < w.bid
    · exact commit_keeps hA hR hf (.inr hl)
    · by_cases hw : ∃ w ∈ f.ws, w.src = i
      · obtain ⟨w, hw, rfl⟩ := hw
        rcases hs w hw with h' | h'
        · exact absurd h' hl
        · rw [commit_applies hA hR hf hw, h']
          intro w' hw' hs'
          exact Nat.le_of_not_lt (fun hlt => hl ⟨w', hw', hs', hlt⟩)
      · exact commit_keeps hA hR hf (.inl (fun w hwf hws => hw ⟨w, hwf, hws⟩))
  apply quiet_event hA h
  intro x hx I _ y _
  simp only [drop, parts, List.nil_append, List.mem_singleton] at hx
  subst hx
  unfold world
  rw [he]

/-- `commit()` of a fork that was discarded or committed causes no call. -/
theorem commit_gone {A : App V} (hA : A.variant = .model) {s : ISt V} (h : IReach A s) {t : Nat}
    (hf : findFork s.base t = none) : (istep A s (.ev (.commitFork t))).calls = s.calls := by
  apply quiet_event hA h
  intro x hx I _ y _
  simp only [drop, parts, List.nil_append, List.mem_singleton] at hx
  subst hx
  simp only [pre, hf]

end SvelteAsync.Pkg06Props12
