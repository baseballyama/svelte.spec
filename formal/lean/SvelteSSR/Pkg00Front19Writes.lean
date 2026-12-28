/-
  Annex D.7 (SvelteSSR), work package 00-front-19: whole runs of components whose effects write
  (conformance.runtime.client, conformance.profile.hydration).

  `client_batch` says which user effects may run and in what order, but not which ones have to run. `RunsW` says it for
  whole runs: it keeps the sources that the last run of each user effect saw (`Past.seen`). In a batch each user effect
  has its turn; a new one runs, and one that ran before runs if what it read is stale both when the user effects start
  and at its turn, and only if it is stale at its turn. A flush goes on until nothing is stale (`Still`). `client_all`:
  the trace of every component and all operations is such a run. `hydrate_all`: also after hydration.
-/
import SvelteSSR.Pkg00Front19Run

namespace SvelteSSR.Pkg00Front19

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## The specification -/

/-- What a run of the user effect reads if it starts with the sources `S`: only a `$effect` has dependencies. A
    function that writes reads its later expressions with the new values. -/
def readsOf (x : Spec) (S : Store) : List Dep :=
  if x.k = .user then (runActs (some x.t) true x.fn S).2.2 else []

/-- The document and the effects between two operations: whether the user effects have run (`late`), the sources that
    the last traversal left (`S0`), and those with which the last run of each user effect started. -/
structure Past where
  late : Bool
  S0 : Store
  seen : Tag → Store

/-- The dependencies of each user effect. -/
def Past.reads (b : Past) (x : Spec) : List Dep := if b.late then readsOf x (b.seen x.t) else []

/-- The effect `t` ran with the sources `S`. -/
def saw (σ : Tag → Store) (t : Tag) (S : Store) : Tag → Store := fun u => if u = t then S else σ u

/-- The user effects of a batch take their turns (sec-runusereffects), when the traversal left the sources `S1` and
    the document `d`. The arguments after the turns: which sources each effect saw and the current sources, before and
    after, with the side effects in between.
    * `run`: a new effect, or one that is dirty now, is torn down and runs with the current sources; what it writes is
      seen by the effects after it.
    * `skip`: an `onDestroy` callback waits for the destruction. Another effect does not run only if nothing that it
      read had changed when the user effects started, or nothing that it read is changed now. (An effect that only a
      write of this batch makes dirty runs in the next one, unless a source behind it was written before.) -/
inductive UserW (S1 : Store) (d : List (DNode Unit)) :
    List (Spec × Bool) → (Tag → Store) → Store → List Ev → (Tag → Store) → Store → Prop
  | nil {σ : Tag → Store} {S : Store} : UserW S1 d [] σ S [] σ S
  | run {x : Spec} {new : Bool} {xs : List (Spec × Bool)} {σ σ' : Tag → Store} {S S' : Store} {evs : List Ev} :
      x.k ≠ .destroy → (new = true ∨ stale S (readsOf x (σ x.t)) = true) →
      UserW S1 d xs (saw σ x.t S) (runActs (some x.t) true x.fn S).1 evs σ' S' →
      UserW S1 d ((x, new) :: xs) σ S (((if new then [] else stopsOf true [x]) ++ .run x.t x.l d ::
        (runActs (some x.t) true x.fn S).2.1) ++ evs) σ' S'
  | skip {x : Spec} {new : Bool} {xs : List (Spec × Bool)} {σ σ' : Tag → Store} {S S' : Store} {evs : List Ev} :
      x.k = .destroy ∨ new = false ∧ (stale S1 (readsOf x (σ x.t)) = false ∨ stale S (readsOf x (σ x.t)) = false) →
      UserW S1 d xs σ S evs σ' S' → UserW S1 d ((x, new) :: xs) σ S evs σ' S'

/-- A batch (sec-processbatch) that starts with the sources `S`: its traversal gives the new instances their first
    values, writes nothing else, leaves `S1` and does `upd`; then the user effects take their turns, see the
    document for `S1`, and leave `S'` and `b'`. Whether the tree is traversed again depends on what the effects read. -/
def BatchW (p : AppX) (b : Past) (S : Store) (evs : List Ev) (b' : Past) (S' : Store) : Prop :=
  ∃ u, evs = (p.at b.late b.S0 b'.S0).upd ++ u ∧ b'.late = true ∧
    (∀ I ∈ (p.at b.late b.S0 b'.S0).news, InitOk b'.S0 I) ∧
    Same (fun s => ∀ I ∈ (p.at b.late b.S0 b'.S0).news, s.1 ≠ I.L) S b'.S0 ∧
    UserW b'.S0 (p.view b'.S0) ((p.at b.late b.S0 b'.S0).turns (p.sem (semA b.reads b.late b.S0 S)).redo)
      b.seen b'.S0 u b'.seen S'

/-- Nothing waits for a batch: the document is the one for the current sources, no `pre` effect or block has anything
    to do, and every user effect has run and has read nothing that has changed since. -/
structure Still (p : AppX) (b : Past) (S : Store) : Prop where
  view : p.view b.S0 = p.view S
  upd : (p.at b.late b.S0 S).upd = []
  user : ∀ x ∈ (p.at b.late b.S0 S).effs0, x.k ≠ .pre → b.late = true ∧ stale S (readsOf x (b.seen x.t)) = false

/-- A flush of at most `k` batches (sec-flushbatch). It ends (`true`) when nothing waits, and only the bound stops it
    earlier. -/
inductive FlushW (p : AppX) : Nat → Past → Store → List Ev → Past → Store → Bool → Prop
  | still {k : Nat} {b : Past} {S : Store} : Still p b S → FlushW p k b S [] b S true
  | bound {b : Past} {S : Store} : FlushW p 0 b S [] b S false
  | batch {k : Nat} {b b1 b' : Past} {S S1 S' : Store} {e1 e2 : List Ev} {fin : Bool} : BatchW p b S e1 b1 S1 →
      FlushW p k b1 S1 e2 b' S' fin → FlushW p (k + 1) b S (e1 ++ e2) b' S' fin

/-- `RunsX` for components whose effects may write. -/
inductive RunsW (p : AppX) : Option Past → Store → List Op → List (List Ev × List (DNode Unit)) → Prop
  | nil {d : Option Past} {S : Store} : RunsW p d S [] []
  | event {b : Past} {S : Store} {o : Op} {e : Event} {ops : List Op} {tr : List (List Ev × List (DNode Unit))} {r : Ran} :
      o.fires = some e → r = runActs none true (dispatch e ((p.at b.late b.S0 S).clicks [])).flatten S →
      RunsW p (some b) r.1 ops tr → RunsW p (some b) S (o :: ops) ((r.2.1, p.view b.S0) :: tr)
  | write {b : Past} {S : Store} {s : Src} {v : Val} {ops : List Op} {tr : List (List Ev × List (DNode Unit))} :
      RunsW p (some b) (S.set s v) ops tr → RunsW p (some b) S (.write s v :: ops) (([], p.view b.S0) :: tr)
  | flush {b b' : Past} {S S' : Store} {k : Nat} {fin : Bool} {ops : List Op} {evs : List Ev}
      {tr : List (List Ev × List (DNode Unit))} : FlushW p k b S evs b' S' fin → RunsW p (some b') S' ops tr →
      RunsW p (some b) S (.flush k :: ops) ((evs, p.view b'.S0) :: tr)
  | unmount {b : Past} {S : Store} {ops : List Op} {tr : List (List Ev × List (DNode Unit))} : RunsW p .none S ops tr →
      RunsW p (some b) S (.unmount :: ops) ((stopsOf b.late (p.at b.late b.S0 S).effs0, []) :: tr)
  | goneWrite {S : Store} {s : Src} {v : Val} {ops : List Op} {tr : List (List Ev × List (DNode Unit))} :
      RunsW p .none (S.set s v) ops tr → RunsW p .none S (.write s v :: ops) (([], []) :: tr)
  | gone {S : Store} {o : Op} {ops : List Op} {tr : List (List Ev × List (DNode Unit))} : (∀ s v, o ≠ .write s v) →
      RunsW p .none S ops tr → RunsW p .none S (o :: ops) (([], []) :: tr)

/-! ## Every user effect has a place of its own -/

theorem prefix_inj {L p : Path} {a b : Nat} (h : L ++ [a] <+: p) (h' : L ++ [b] <+: p) : a = b := by
  have := (List.prefix_of_prefix_length_le h h' (by simp)).eq_of_length (by simp)
  simpa using this

theorem script_tags {pre : Bool} {L : Path} : ∀ {ss : List Stmt} {j : Nat} {env : Env},
    ∀ x ∈ scriptEffs pre L j env ss, x.t.1 = L ∧ j ≤ x.t.2
  | [], _, _, x, h => by simp [scriptEffs] at h
  | s :: ss, j, env, x, h => by
    simp only [scriptEffs, List.mem_append] at h
    rcases h with h | h
    · cases s with
      | eff k l fn td =>
        simp only at h
        split at h
        · cases List.mem_singleton.mp h; exact ⟨rfl, Nat.le_refl _⟩
        · cases h
      | _ => simp at h
    · have := script_tags x h; exact ⟨this.1, by omega⟩

theorem script_nodup {pre : Bool} {L : Path} : ∀ {ss : List Stmt} {j : Nat} {env : Env},
    ((scriptEffs pre L j env ss).map (·.t)).Nodup
  | [], _, _ => by simp [scriptEffs]
  | s :: ss, j, env => by
    simp only [scriptEffs, List.map_append]
    refine List.nodup_append.mpr ⟨?_, script_nodup, ?_⟩
    · cases s <;> simp
      split <;> simp
    · intro a ha b hb hab
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      have h2 := (script_tags y hy).2
      cases s with
      | eff k l fn td =>
        simp only [List.mem_map] at ha
        obtain ⟨x, hx, rfl⟩ := ha
        split at hx
        · cases List.mem_singleton.mp hx
          rw [← hab] at h2; simp only [specOf] at h2; omega
        · cases hx
      | _ => simp at ha

mutual
/-- The place of a user effect is in the content of its instance. -/
theorem late_tags (S : Store) : ∀ (t : Tm) (L : Path) (env : Env), ∀ x ∈ lateEffs S t L env, L <+: x.t.1
  | .text _, _, _, x, h => by simp [lateEffs, effs] at h
  | .el _ _ _ kids, L, env, x, h => by
    obtain ⟨j, _, h⟩ := late_tagsL S kids L 0 env x (by simpa only [lateEffs, effs, lateEffsL] using h)
    exact (List.prefix_append ..).trans h
  | .ifb c a b, L, env, x, h => by
    simp only [lateEffs, effs] at h
    split at h
    · obtain ⟨j, _, h⟩ := late_tagsL S a _ 0 env x h
      exact (List.prefix_append ..).trans ((List.prefix_append ..).trans h)
    · obtain ⟨j, _, h⟩ := late_tagsL S b _ 0 env x h
      exact (List.prefix_append ..).trans ((List.prefix_append ..).trans h)
  | .each keyed c body, L, env, x, h => by
    simp only [lateEffs, effs, List.filter_flatMap, List.mem_flatMap] at h
    obtain ⟨k, _, h⟩ := h
    obtain ⟨j, _, h⟩ := late_tagsL S body _ 0 _ x h
    exact (List.prefix_append ..).trans ((List.prefix_append ..).trans h)
  | .comp props script body, L, env, x, h => by
    simp only [lateEffs, effs, List.filter_append, late_script, ite_true, List.nil_append, Bool.false_eq_true, ite_false,
      List.mem_append] at h
    rcases h with h | h
    · obtain ⟨j, _, h⟩ := late_tagsL S body L 0 _ x h
      exact (List.prefix_append ..).trans h
    · rw [(script_tags x h).1]; exact List.prefix_refl _

theorem late_tagsL (S : Store) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env), ∀ x ∈ lateEffsL S ts L i env,
    ∃ j, i ≤ j ∧ L ++ [j] <+: x.t.1
  | [], _, _, _, x, h => by simp [lateEffsL, effsL] at h
  | t :: ts, L, i, env, x, h => by
    simp only [lateEffsL, effsL, List.filter_append, List.mem_append] at h
    rcases h with h | h
    · exact ⟨i, Nat.le_refl _, late_tags S t _ env x h⟩
    · obtain ⟨j, hj, h⟩ := late_tagsL S ts L (i + 1) env x h
      exact ⟨j, by omega, h⟩
end

theorem flat_nodup {L : Path} {f : Nat → List Spec} (h1 : ∀ k, ((f k).map (·.t)).Nodup)
    (h2 : ∀ k, ∀ x ∈ f k, L ++ [k] <+: x.t.1) : ∀ {ks : List Nat}, ks.Nodup → ((ks.flatMap f).map (·.t)).Nodup
  | [], _ => by simp
  | k :: ks, h => by
    obtain ⟨hk, h⟩ := List.nodup_cons.mp h
    simp only [List.flatMap_cons, List.map_append]
    refine List.nodup_append.mpr ⟨h1 k, flat_nodup h1 h2 h, fun a ha b hb hab => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    obtain ⟨j, hj, hy⟩ := List.mem_flatMap.mp hy
    exact hk (prefix_inj (h2 k x hx) (hab ▸ h2 j y hy) ▸ hj)

mutual
/-- No two user effects of a component have the same place. -/
theorem late_nodup (S : Store) : ∀ (t : Tm) (L : Path) (env : Env), ((lateEffs S t L env).map (·.t)).Nodup
  | .text _, _, _ => by simp [lateEffs, effs]
  | .el _ _ _ kids, L, env => late_nodupL S kids L 0 env
  | .ifb c a b, L, env => by
    simp only [lateEffs, effs]
    split
    · exact late_nodupL S a _ 0 env
    · exact late_nodupL S b _ 0 env
  | .each keyed c body, L, env => by
    simp only [lateEffs, effs, List.filter_flatMap]
    refine flat_nodup (L := L) (f := fun k => lateEffsL S body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]))
      (fun k => late_nodupL S body _ 0 _) (fun k x hx => ?_) (keysOf_nodup _ _)
    obtain ⟨j, _, h⟩ := late_tagsL S body _ 0 _ x hx
    exact (List.prefix_append ..).trans h
  | .comp props script body, L, env => by
    simp only [lateEffs, effs, List.filter_append, late_script, ite_true, List.nil_append, Bool.false_eq_true, ite_false,
      List.map_append]
    refine List.nodup_append.mpr ⟨late_nodupL S body L 0 _, script_nodup, fun a ha b hb hab => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    obtain ⟨j, _, h⟩ := late_tagsL S body L 0 _ x hx
    rw [hab, (script_tags y hy).1] at h
    have := h.length_le
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega

theorem late_nodupL (S : Store) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env),
    ((lateEffsL S ts L i env).map (·.t)).Nodup
  | [], _, _, _ => by simp [lateEffsL, effsL]
  | t :: ts, L, i, env => by
    simp only [lateEffsL, effsL, List.filter_append, List.map_append]
    refine List.nodup_append.mpr ⟨late_nodup S t _ env, late_nodupL S ts L (i + 1) env, fun a ha b hb hab => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    obtain ⟨j, hj, h⟩ := late_tagsL S ts L (i + 1) env y hy
    have := prefix_inj (late_tags S t _ env x hx) (hab ▸ h)
    omega
end

mutual
/-- The turns are a rearrangement of the tree order. -/
theorem queue_perm (re : Bool) : ∀ n : Node, (queueN re n).Perm (lateN n)
  | .text .. => .refl _
  | .el _ _ _ kids => queue_permL re kids
  | .ifb _ _ _ _ _ _ _ _ _ kids => queue_permL re kids
  | .each _ _ _ _ _ _ _ _ items => by
    simp only [queueN, lateN]
    split
    · exact queue_permL re items
    · exact queue_permI re items
  | .item _ _ _ kids => queue_permL re kids
  | .inst _ _ _ tpl lates => (queue_permL re tpl).append_right lates

theorem queue_permL (re : Bool) : ∀ ns : List Node, (queueL re ns).Perm (lateL ns)
  | [] => .refl _
  | n :: ns => (queue_perm re n).append (queue_permL re ns)

theorem queue_permI (re : Bool) : ∀ ns : List Node, (queueI re true ns ++ queueI re false ns).Perm (lateL ns)
  | [] => .refl _
  | n :: ns => by
    have h1 := queue_perm re n
    have h2 := queue_permI re ns
    simp only [queueI, lateL]
    cases n.isNew
    · simp only [Bool.false_eq_true, ite_false, ite_true, List.nil_append]
      refine .trans ?_ (h1.append h2)
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    · simp only [Bool.true_eq_false, ite_false, ite_true, List.nil_append, List.append_assoc]
      exact h1.append h2
end

/-! ## What the machine knows about a user effect -/

/-- The dependencies of the effect are those of a run with the sources that it saw. A derived among them had its value
    after its sources had the versions of `cs`, before now. -/
def Known (σ : Tag → Store) (S : Store) (n : ENode) : Prop :=
  core n.deps = core (readsOf n.spec (σ n.spec.t)) ∧
    ∀ e v cs, .memo e v cs ∈ n.deps → ∃ Sb Sd, Ext Sb Sd ∧ Ext Sd S ∧ cs = e.cells Sb ∧ v = e.eval Sd

theorem Known.next {σ σ' : Tag → Store} {S S' : Store} {n : ENode} (h : Known σ S n) (he : Ext S S')
    (ht : σ' n.spec.t = σ n.spec.t) : Known σ' S' n :=
  ⟨ht ▸ h.1, fun e v cs hm => by
    obtain ⟨Sb, Sd, h1, h2, h3⟩ := h.2 e v cs hm
    exact ⟨Sb, Sd, h1, h2.trans he, h3⟩⟩

theorem cells_ver {S : Store} {c : Src × Nat} : ∀ {e : CE}, c ∈ e.cells S → c.2 = S.ver c.1
  | .lit _, h => by simp [CE.cells] at h
  | .get _, h => by simp [CE.cells] at h; subst h; rfl
  | .memo _ e, h | .prop e, h | .nth e _, h | .un _ e, h => cells_ver (e := e) h
  | .add a b, h | .cat a b, h | .eq a b, h => by
    simp only [CE.cells, List.mem_append] at h
    exact h.elim (cells_ver (e := a)) (cells_ver (e := b))
  | .cond c' a b, h => by
    simp only [CE.cells, List.mem_append] at h
    rcases h with h | h
    · exact cells_ver (e := c') h
    · split at h
      · exact cells_ver (e := a) h
      · exact cells_ver (e := b) h

/-- If nothing behind a derived was written since the versions of `Sb`, it has the value that was read. -/
theorem same_value {Sb Sd S : Store} {e : CE} (h1 : Ext Sb Sd) (h2 : Ext Sd S)
    (h : ((e.cells Sb).any fun c => S.ver c.1 != c.2) = false) : e.eval Sd = e.eval S := by
  refine (cells_clean h1 (e := e) (List.any_eq_false.mpr fun c hc => ?_)).symm.trans (cells_clean (h1.trans h2) h)
  have := List.any_eq_false.mp h c hc
  have hv := cells_ver hc
  have a := (h1 c.1).1
  have b := (h2 c.1).1
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this ⊢
  omega

/-- What is dirty is scheduled. -/
theorem known_touched {σ : Tag → Store} {S S' : Store} {n : ENode} (h : Known σ S n) (he : Ext S S')
    (hs : stale S' n.deps = true) : touched S' n.deps = true := by
  simp only [stale, touched, List.any_eq_true] at hs ⊢
  obtain ⟨d, hd, hs⟩ := hs
  refine ⟨d, hd, ?_⟩
  cases d with
  | cell s n => exact hs
  | memo e v cs =>
    obtain ⟨Sb, Sd, h1, h2, rfl, rfl⟩ := h.2 e v cs hd
    simp only [Dep.stale, ne_eq, decide_eq_true_eq] at hs
    simp only [Dep.touched]
    by_cases hc : ((e.cells Sb).any fun c => S'.ver c.1 != c.2) = true
    · exact hc
    · exact absurd (same_value h1 (h2.trans he) (by simpa using hc)).symm hs

theorem runActs_memo {t : Option Tag} {w : Bool} {e : CE} {v : Val} {cs : List (Src × Nat)} : ∀ {fn : List CAct} {S : Store},
    .memo e v cs ∈ (runActs t w fn S).2.2 → ∃ Sb, Ext Sb (runActs t w fn S).1 ∧ cs = e.cells Sb ∧ v = e.eval Sb
  | [], _, h => by simp [runActs] at h
  | .log _ _ :: as, S, h => by
    simp only [runActs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact ⟨S, runActs_ext t w as S, reads_memo h⟩
    · exact runActs_memo h
  | .set _ _ :: as, _, h => runActs_memo (fn := as) h
  | .skip :: as, _, h => runActs_memo (fn := as) h

/-- The effect at a turn: new, or with a known last run. -/
def TurnW (σ : Tag → Store) (S : Store) (x : Spec × Bool) (n : ENode) : Prop :=
  n.spec = x.1 ∧ if x.2 then n.ran = false else n.ran = true ∧ Known σ S n

theorem TurnW.next {σ σ' : Tag → Store} {S S' : Store} {x : Spec × Bool} {n : ENode} (h : TurnW σ S x n) (he : Ext S S')
    (ht : σ' x.1.t = σ x.1.t) : TurnW σ' S' x n := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split
  · rename_i hx; simpa only [hx, ite_true] using h2
  · rename_i hx
    simp only [hx, Bool.false_eq_true, ite_false] at h2
    exact ⟨h2.1, h2.2.next he (by rw [h.1]; exact ht)⟩

/-- An effect that has just run. -/
theorem known_run (σ : Tag → Store) (x : Spec) (S : Store) (m : Bool) :
    Known (saw σ x.t S) (runActs (some x.t) true x.fn S).1
      ⟨x, true, m, if x.k = .user then (runActs (some x.t) true x.fn S).2.2 else []⟩ := by
  refine ⟨by simp [readsOf, saw], fun e v cs hm => ?_⟩
  dsimp only at hm
  split at hm
  · obtain ⟨Sb, h1, h2⟩ := runActs_memo hm; exact ⟨Sb, Sb, .refl _, h1, h2⟩
  · cases hm

/-- **The user effects of a batch, also when they write** (sec-runusereffects). -/
theorem userEs_w {S1 : Store} (d : List (DNode Unit)) : ∀ {xs : List (Spec × Bool)} {ns : List ENode} {σ : Tag → Store}
    {S : Store}, All2 (TurnW σ S1) xs ns → (xs.map (·.1.t)).Nodup → Ext S1 S →
    ∃ σ', UserW S1 d xs σ S (userEs S1 d ns S).2.1 σ' (userEs S1 d ns S).1 ∧ (∀ t ∉ xs.map (·.1.t), σ' t = σ t) ∧
      ∀ n ∈ (userEs S1 d ns S).2.2, n.ran = true ∧ Known σ' (userEs S1 d ns S).1 n
  | [], [], σ, S, _, _, _ => ⟨σ, .nil, fun _ _ => rfl, by simp [userEs]⟩
  | (x, new) :: xs, n :: ns, σ, S, h, hn, he => by
    cases h with
    | cons h hs =>
      obtain ⟨hx, hn'⟩ := List.nodup_cons.mp hn
      obtain ⟨rfl, h⟩ := h
      dsimp only at h hx
      -- the later effects, after a step that changes only what `n` saw
      have rest : ∀ (σ1 : Tag → Store) (S' : Store), (∀ t, t ≠ n.spec.t → σ1 t = σ t) → Ext S S' →
          ∃ σ', UserW S1 d xs σ1 S' (userEs S1 d ns S').2.1 σ' (userEs S1 d ns S').1 ∧
            (∀ t ∉ xs.map (·.1.t), σ' t = σ1 t) ∧
            ∀ m ∈ (userEs S1 d ns S').2.2, m.ran = true ∧ Known σ' (userEs S1 d ns S').1 m := fun σ1 S' h1 hS =>
        userEs_w d (hs.imp fun y hy m _ hm => hm.next (.refl _) (h1 _ fun hc => hx (hc ▸ List.mem_map_of_mem hy))) hn'
          (he.trans hS)
      -- it runs
      have hrun : n.due S1 S = true → n.spec.k ≠ .destroy → (new = true ∨ stale S (readsOf n.spec (σ n.spec.t)) = true) →
          n.stop = (if new then [] else stopsOf true [n.spec]) →
          ∃ σ', UserW S1 d ((n.spec, new) :: xs) σ S (userEs S1 d (n :: ns) S).2.1 σ' (userEs S1 d (n :: ns) S).1 ∧
            (∀ t ∉ ((n.spec, new) :: xs).map (·.1.t), σ' t = σ t) ∧
            ∀ m ∈ (userEs S1 d (n :: ns) S).2.2, m.ran = true ∧ Known σ' (userEs S1 d (n :: ns) S).1 m := by
        intro hd hk hr hstop
        obtain ⟨σ', h1, h2, h3⟩ := rest (saw σ n.spec.t S) (runActs (some n.spec.t) true n.spec.fn S).1
          (fun t ht => by simp [saw, ht]) (runActs_ext _ _ _ _)
        simp only [userEs, userE, hd, hk, ite_true, ite_false, hstop, List.mem_cons]
        refine ⟨σ', .run hk hr h1, fun t ht => ?_, ?_⟩
        · simp only [List.map_cons, List.mem_cons, not_or] at ht
          rw [h2 t ht.2]; simp [saw, ht.1]
        · rintro m (rfl | hm)
          · exact ⟨rfl, (known_run σ n.spec S _).next (userEs_ext S1 d ns _) (h2 _ hx)⟩
          · exact h3 m hm
      -- it does not run
      have hskip : ∀ m : ENode, m.spec = n.spec → m.ran = true → Known σ S m → userE S1 d n S = (S, [], m) →
          (n.spec.k = .destroy ∨ new = false ∧ (stale S1 (readsOf n.spec (σ n.spec.t)) = false ∨
            stale S (readsOf n.spec (σ n.spec.t)) = false)) →
          ∃ σ', UserW S1 d ((n.spec, new) :: xs) σ S (userEs S1 d (n :: ns) S).2.1 σ' (userEs S1 d (n :: ns) S).1 ∧
            (∀ t ∉ ((n.spec, new) :: xs).map (·.1.t), σ' t = σ t) ∧
            ∀ m ∈ (userEs S1 d (n :: ns) S).2.2, m.ran = true ∧ Known σ' (userEs S1 d (n :: ns) S).1 m := by
        intro m hm hr hk hu hc
        obtain ⟨σ', h1, h2, h3⟩ := rest σ S (fun _ _ => rfl) (.refl _)
        simp only [userEs, hu, List.nil_append, List.mem_cons]
        refine ⟨σ', .skip hc h1, fun t ht => ?_, ?_⟩
        · simp only [List.map_cons, List.mem_cons, not_or] at ht
          exact h2 t ht.2
        · rintro y (rfl | hy)
          · exact ⟨hr, hk.next (userEs_ext S1 d ns _) (by rw [hm]; exact h2 _ hx)⟩
          · exact h3 y hy
      cases new with
      | true =>
        simp only [ite_true] at h
        have hd : n.due S1 S = true := by simp [ENode.due, h]
        by_cases hk : n.spec.k = .destroy
        · refine hskip ⟨n.spec, true, false, []⟩ rfl rfl ⟨by simp [readsOf, hk], by simp⟩ ?_ (.inl hk)
          simp [userE, hd, hk]
        · exact hrun hd hk (.inl rfl) (by simp [ENode.stop, h])
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨hr, hkn⟩ := h
        by_cases hd : n.due S1 S = true
        · have hst : stale S n.deps = true := by
            simp only [ENode.due, hr, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hd; exact hd.2
          rw [stale_core hkn.1] at hst
          have hk : n.spec.k ≠ .destroy := by
            intro hk; simp [readsOf, hk, stale] at hst
          exact hrun hd hk (.inr hst) (by simp [ENode.stop, hr, stopsOf])
        · have hd : n.due S1 S = false := by simpa using hd
          have hd' : touched S1 n.deps = false ∨ stale S n.deps = false := by
            simp only [ENode.due, hr, Bool.not_true, Bool.false_or, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hd
            exact hd.imp (·.1) id
          refine hskip ⟨n.spec, n.ran, false, n.deps.map (·.refresh S1)⟩ rfl hr ⟨(core_refresh _ _).trans hkn.1, ?_⟩ ?_
            (.inr ⟨rfl, ?_⟩)
          · intro e v cs hm
            obtain ⟨y, hy, hm⟩ := List.mem_map.mp hm
            cases y with
            | cell s n => simp [Dep.refresh] at hm
            | memo e' v' cs' =>
              simp only [Dep.refresh, Dep.memo.injEq] at hm
              obtain ⟨rfl, rfl, rfl⟩ := hm
              rcases hd' with hd' | hd'
              · obtain ⟨Sb, Sd, h1, h2, rfl, rfl⟩ := hkn.2 _ _ _ hy
                exact ⟨S1, S1, .refl _, he, rfl, same_value h1 h2 (by simpa [Dep.touched] using List.any_eq_false.mp hd' _ hy)⟩
              · refine ⟨S1, S, he, .refl _, rfl, ?_⟩
                have := List.any_eq_false.mp hd' _ hy
                exact (by simpa [Dep.stale] using this : _ = _).symm
          · simp [userE, hd]
          · rw [← stale_core hkn.1, ← stale_core hkn.1]
            refine hd'.imp (fun ht => ?_) id
            cases hs : stale S1 n.deps with
            | false => rfl
            | true => rw [known_touched hkn (.refl _) hs] at ht; cases ht

/-! ## The machine does it -/

/-- What is known about the user effects between two operations. -/
def KnownAt (b : Past) (S : Store) (n : ENode) : Prop := n.ran = b.late ∧ if b.late then Known b.seen S n else n.deps = []

theorem KnownAt.next {b : Past} {S S' : Store} {n : ENode} (h : KnownAt b S n) (he : Ext S S') : KnownAt b S' n := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split
  · rename_i hb; simp only [hb, ite_true] at h2; exact h2.next he rfl
  · rename_i hb; simpa only [hb, Bool.false_eq_true, ite_false] using h2

theorem KnownAt.core {b : Past} {S : Store} {n : ENode} (h : KnownAt b S n) : core n.deps = core (b.reads n.spec) := by
  have h2 := h.2
  unfold Past.reads
  split
  · rename_i hb; simp only [hb, ite_true] at h2; exact h2.1
  · rename_i hb; simp only [hb, Bool.false_eq_true, ite_false] at h2; rw [h2]

/-- The tree of the component between two operations. -/
abbrev LeftW (q : App) (b : Past) (S : Store) (n : Node) : Prop := Rep (sett b.S0 (KnownAt b S)) q.tm [] [] n

theorem LeftW.next {q : App} {b : Past} {S S' : Store} {n : Node} (h : LeftW q b S n) (he : Ext S S') : LeftW q b S' n :=
  rep_lates _ _ _ _ h fun x hx => by
    obtain ⟨_, _, hy⟩ := all2_mem (late_ok (K := sett b.S0 (KnownAt b S)) (S := b.S0) (fun _ _ _ h => h.2) _ _ _ _ h) hx
    exact hy.2.next he

/-- One batch does what `BatchW` says; the document is the one for the sources that its traversal leaves. -/
theorem batch_w {p : AppX} {b : Past} {S : Store} {n : Node} (h : LeftW p.lower b S n) (he : Ext b.S0 S) :
    ∃ b', BatchW p b S (batch S n).2.1 b' (batch S n).1 ∧ LeftW p.lower b' (batch S n).1 (batch S n).2.2 ∧
      Ext b'.S0 (batch S n).1 ∧ b'.S0 = (trav n S).1 := by
  have d := trav_ev (re := again S n) (U := TurnW b.seen S) (fun _ h => h.1) (fun _ h => ⟨rfl, h.1⟩)
    (fun m h => ⟨rfl, by
      obtain ⟨h1, h2⟩ := h
      cases hb : b.late with
      | false => simp only [Bool.not_false, ite_true]; exact h1.trans hb
      | true =>
        simp only [hb, ite_true] at h2
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        exact ⟨h1.trans hb, h2⟩⟩) p.lower.tm [] [] n S root_env he h _ (.refl _ _)
  obtain ⟨w, r⟩ := trav_ok (g := any) (fun _ _ => trivial) p.lower.tm [] [] n S root_env (old_before root_env he h)
  have hl := late_ok (K := sett _ any) (S := (trav n S).1) (fun _ _ _ h => h.2) _ _ _ _ r
  have hre : again S n = redo b.reads b.S0 S p.lower.tm [] [] := again_ok (fun _ h => h.core) S _ _ _ _ h
  have hv := rep_view (K := sett _ any) (S := (trav n S).1) (fun _ _ _ h => h.2) _ _ _ _ r
  obtain ⟨f1, f2, f3⟩ := user_flat (trav n S).1 (stripList (domN (trav n S).2.2))
    (if again S n then calm (trav n S).2.2 else (trav n S).2.2) (trav n S).1
  rw [calm_if] at f1 f2 f3
  have ht := d.turn
  dsimp only at ht
  have hnd : ((turns (again S n) b.late b.S0 (trav n S).1 p.lower.tm [] []).map (·.1.t)).Nodup := by
    have e1 : (turns (again S n) b.late b.S0 (trav n S).1 p.lower.tm [] []).map (·.1.t) =
        (queueN (again S n) (trav n S).2.2).map (·.spec.t) := by
      generalize queueN (again S n) (trav n S).2.2 = q at ht
      generalize turns (again S n) b.late b.S0 (trav n S).1 p.lower.tm [] [] = xs at ht
      clear f2 f3 f1 d
      induction ht with
      | nil => rfl
      | cons h _ ih => rw [List.map_cons, List.map_cons, ih, h.1]
    have e2 : (lateEffs (trav n S).1 p.lower.tm [] []).map (·.t) = (lateN (trav n S).2.2).map (·.spec.t) := by
      generalize lateN (trav n S).2.2 = q at hl
      generalize lateEffs (trav n S).1 p.lower.tm [] [] = xs at hl
      clear f2 f3 f1 d
      induction hl with
      | nil => rfl
      | cons h _ ih => rw [List.map_cons, List.map_cons, ih, h.1]
    rw [e1, ((queue_perm (again S n) (trav n S).2.2).map _).nodup_iff, ← e2]
    exact late_nodup _ _ _ _
  obtain ⟨σ', u1, -, u3⟩ := userEs_w (stripList (domN (trav n S).2.2))
    (ht.imp fun _ _ _ _ h => h.next w.1 rfl) hnd (.refl _)
  have hs : (batch S n).1 = (userEs (trav n S).1 (stripList (domN (trav n S).2.2)) (queueN (again S n) (trav n S).2.2) (trav n S).1).1 := f1
  refine ⟨⟨true, (trav n S).1, σ'⟩, ⟨(user (trav n S).1 (stripList (domN (trav n S).2.2))
      (if again S n then calm (trav n S).2.2 else (trav n S).2.2) (trav n S).1).2.1, ?_, rfl, ?_, ?_, ?_⟩, ?_, ?_, rfl⟩
  · rw [app_sem]; exact congrArg (· ++ _) d.ev
  · rw [app_sem]; exact d.init
  · rw [app_sem]; exact d.frame
  · rw [app_sem, ← app_ok, semA_ok]
    dsimp only
    rw [← hre, ← view_lower, App.view, ← hv, hs, f2]
    exact u1
  · refine rep_lates _ _ _ _ (user_rep (K := sett (trav n S).1 any) (fun _ => trivial) _ _ _ _ _ _ _ (calm_if_rep _ r)) fun x hx => ?_
    obtain ⟨g1, g2⟩ := u3 x (f3 ▸ (queue_mem _ _ _).mpr hx)
    exact ⟨g1, by simp only [ite_true]; rw [hs]; exact g2⟩
  · exact user_ext _ _ _ _

/-- When nothing waits, `Still` holds. -/
theorem still_w {p : AppX} {b : Past} {S : Store} {n : Node} (h : LeftW p.lower b S n) (he : Ext b.S0 S)
    (hw : waits S n = false) : Still p b S := by
  have hl := late_ok (K := sett b.S0 (KnownAt b S)) (S := b.S0) (fun _ _ _ h => h.2) _ _ _ _ h
  have hold := old_before root_env he h
  obtain ⟨t1, t2, -⟩ := trav_idle n hw
  refine ⟨?_, ?_, fun x hx hk => ?_⟩
  · rw [← view_lower, ← view_lower]
    exact (rep_view (K := sett b.S0 _) (fun _ _ _ h => h.2) _ _ _ _ h).symm.trans
      (rep_view (K := sett S any) (fun _ _ _ h => h.2) _ _ _ _ (rep_clean _ _ _ _ hold hw))
  · have d := trav_ev (re := false) (late := b.late) (U := fun _ _ => True) (fun _ h => h.1) (fun _ _ => trivial)
      (fun _ _ => trivial) p.lower.tm [] [] n S root_env he h S (by rw [t1]; exact .refl _ _)
    rw [app_sem]
    exact d.ev.symm.trans t2
  · rw [app_sem] at hx
    obtain ⟨m, hm, rfl, hr⟩ := hl.mem (List.mem_filter.mpr ⟨hx, by simpa using hk⟩)
    have hm := late_waits n hw m hm
    simp only [ENode.waits, Bool.or_eq_false_iff, Bool.not_eq_false'] at hm
    have hb : b.late = true := hr.1.symm.trans hm.1.1
    refine ⟨hb, ?_⟩
    have h2 := hr.2
    simp only [hb, ite_true] at h2
    rw [← stale_core h2.1]; exact hm.2

/-- **A flush, also when effects write** (sec-flushbatch): it ends exactly when `FlushW` says it. -/
theorem flush_w {p : AppX} : ∀ (k : Nat) {b : Past} {S : Store} {n : Node}, LeftW p.lower b S n → Ext b.S0 S →
    ∃ b', FlushW p k b S (flushN k S n).1.2.1 b' (flushN k S n).1.1 (flushN k S n).2 ∧
      LeftW p.lower b' (flushN k S n).1.1 (flushN k S n).1.2.2 ∧ Ext b'.S0 (flushN k S n).1.1
  | 0, b, S, n, h, he => by
    refine ⟨b, ?_, h, he⟩
    simp only [flushN]
    cases hw : waits S n with
    | false => exact .still (still_w h he hw)
    | true => exact .bound
  | k + 1, b, S, n, h, he => by
    simp only [flushN]
    split
    · obtain ⟨b1, h1, h2, h3, -⟩ := batch_w h he
      obtain ⟨b', g1, g2, g3⟩ := flush_w k h2 h3
      exact ⟨b', .batch h1 g1, g2, g3⟩
    · rename_i hw
      exact ⟨b, .still (still_w h he (by simpa using hw)), h, he⟩

theorem gone_w {p : AppX} : ∀ (ops : List Op) (S : Store), RunsW p none S ops (plain (runOps ops ⟨S, none, [], []⟩).2)
  | [], _ => .nil
  | o :: ops, S => by
    cases o with
    | write s v => exact .goneWrite (gone_w ops _)
    | _ => exact .gone (by simp) (gone_w ops S)

theorem runs_w {p : AppX} : ∀ (ops : List Op) (b : Past) (S : Store) (n : Node), LeftW p.lower b S n → Ext b.S0 S →
    RunsW p (some b) S ops (plain (runOps ops ⟨S, some n, [], []⟩).2)
  | [], _, _, _, _, _ => .nil
  | o :: ops, b, S, n, h, he => by
    have hv : stripList (domN n) = p.view b.S0 :=
      (rep_view (K := sett b.S0 (KnownAt b S)) (fun _ _ _ h => h.2) _ _ _ _ h).trans (view_lower p _)
    have hd : ∀ S, stripList (St.dom ⟨S, some n, [], []⟩) = p.view b.S0 := fun S => by simpa [St.dom] using hv
    have hev : ∀ e, o.fires = some e → RunsW p (some b) S (o :: ops) (plain (runOps (o :: ops) ⟨S, some n, [], []⟩).2) := by
      intro e ho
      have hc := clicks_ok (K := sett b.S0 (KnownAt b S)) (fun _ _ _ h => h.2) _ _ _ _ [] h
      have hx := runActs_ext none true (dispatch e (handlers [] n)).flatten S
      have hc' : (p.at b.late b.S0 S).clicks [] = handlers [] n := by rw [app_sem]; exact hc.symm
      have := RunsW.event (p := p) (b := b) (S := S) (r := runActs none true (dispatch e (handlers [] n)).flatten S) ho
        (by rw [hc']) (runs_w ops b _ n (h.next hx) (he.trans hx))
      simpa only [runOps, run_fires ho, fire, plain, List.map_cons, hd] using this
    cases o with
    | click i => exact hev _ rfl
    | event e => exact hev _ rfl
    | write s v =>
      have := RunsW.write (s := s) (v := v) (runs_w ops b _ n (h.next (ext_set S s v)) (he.trans (ext_set S s v)))
      simpa only [runOps, Op.run, plain, List.map_cons, hd] using this
    | flush k =>
      obtain ⟨b', h1, h2, h3⟩ := flush_w k h he
      have := RunsW.flush h1 (runs_w ops b' _ _ h2 h3)
      have hd' : stripList (St.dom ⟨(flushN k S n).1.1, some (flushN k S n).1.2.2, [], []⟩) = p.view b'.S0 := by
        have hv := (rep_view (K := sett b'.S0 (KnownAt b' _)) (fun _ _ _ h => h.2) _ _ _ _ h2).trans (view_lower p _)
        simpa [St.dom] using hv
      simpa only [runOps, Op.run, plain, List.map_cons, hd'] using this
    | unmount =>
      have := RunsW.unmount (b := b) (gone_w (p := p) ops S)
      rw [app_sem] at this
      dsimp only at this
      rw [← stop_ok (K := sett b.S0 (KnownAt b S)) (fun _ _ _ h => h.2) (fun _ h => h.1) _ _ _ _ h] at this
      simpa [runOps, Op.run, plain, St.dom, stripList] using this

/-- **Any component on the client** (conformance.runtime.client), also when effects write: for all operations, `mount`
    runs the scripts in document order and makes the DOM for the first values, and each operation has the side effects,
    in their order, and leaves the DOM that `RunsW` says. -/
theorem client_all (p : AppX) (ops : List Op) :
    ∃ (S : Store) (evs : List Ev) (tr : List (List Ev × List (DNode Unit))),
      plain (runClient p.lower ops).2 = (evs, p.view S) :: tr ∧ CreatedX p S evs ∧
        RunsW p (some ⟨false, S, fun _ => .empty⟩) S ops tr := by
  obtain ⟨-, h2, h3, h4, -⟩ := inst_ok p.lower.tm [] [] .empty root_env
  have hl : LeftW p.lower ⟨false, (mountApp p.lower).1.S, fun _ => .empty⟩ (mountApp p.lower).1.S
      (inst p.lower.tm [] [] .empty).2.2 :=
    rep_moves _ _ _ _ root_env (now_sett _ fun _ h => ⟨h.1, by simpa using h.2.2⟩) h2
  refine ⟨(mountApp p.lower).1.S, (mountApp p.lower).2, _, ?_, ⟨?_, ?_⟩, runs_w ops _ _ _ hl (.refl _)⟩
  · simp only [runClient, plain, List.map_cons, client_mount]
    rw [← view_lower]
    rfl
  · rw [app_sem]; exact h3
  · rw [app_sem]; exact h4

/-- **Any component after hydration** (conformance.profile.hydration): after `hydrate` on the HTML of `render` with the
    same props, also when effects write, the run is one that `RunsW` allows for the mounted component. -/
theorem hydrate_all (M : Markers) (p : AppX) (h : ReadBack M p) (ops : List Op) :
    ∃ r S evs tr, hydrateOn M p (Pkg00Front11.render M p.lower) (renderHead M p.lower) ops = some r ∧
      plain r.2 = (evs, p.view S) :: tr ∧ CreatedX p S evs ∧ RunsW p (some ⟨false, S, fun _ => .empty⟩) S ops tr := by
  obtain ⟨r, h1, h2⟩ := hydrate_html M p h ops
  obtain ⟨S, evs, tr, h3, h4, h5⟩ := client_all p ops
  exact ⟨r, S, evs, tr, h1, h2.trans h3, h4, h5⟩

/-! ## What the specification requires -/

/-- After a flush that ends, the document is the one for the current sources, and every user effect has run and has read
    nothing that changed since (reactivity.inv.no-lost-updates). -/
theorem flush_still {p : AppX} {k : Nat} {b b' : Past} {S S' : Store} {evs : List Ev}
    (h : FlushW p k b S evs b' S' true) : Still p b' S' := by
  generalize hf : true = fin at h
  induction h with
  | still h => exact h
  | bound => cases hf
  | batch _ _ ih => exact ih hf

/-- The user effects that have not run are not left out: each one but the `onDestroy` callbacks runs in the batch. -/
theorem new_runs {S1 : Store} {d : List (DNode Unit)} {xs : List (Spec × Bool)} {σ σ' : Tag → Store} {S S' : Store}
    {evs : List Ev} (h : UserW S1 d xs σ S evs σ' S') : ∀ x, (x, true) ∈ xs → x.k ≠ .destroy → .run x.t x.l d ∈ evs := by
  induction h with
  | nil => intro x hx; cases hx
  | run _ _ _ ih =>
    intro x hx hk
    rcases List.mem_cons.mp hx with hx | hx
    · cases hx; simp
    · exact List.mem_append_right _ (ih x hx hk)
  | skip hc _ ih =>
    intro x hx hk
    rcases List.mem_cons.mp hx with hx | hx
    · cases hx; simp [hk] at hc
    · exact ih x hx hk

end SvelteSSR.Pkg00Front19
