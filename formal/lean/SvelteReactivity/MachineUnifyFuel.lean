/-
  Annex D.1, the extended machine (sec-annex-d-lean-machine-unify): termination of the machine of
  `MachineEffects.lean`, that is, that a flush returns with enough fuel.

  The machine `go` is a function with fuel: every step consumes one unit of fuel, and with no fuel
  left an exception propagates. Here it is proved that, for an acyclic graph of deriveds
  (`XGraph.Acyclic`, sec-annex-d-lean-acyclic) and effect functions whose synchronous creation of
  effects is well-founded by template (`SpawnWF`: an effect that runs when it is created, a `pre`,
  render, block or root effect, creates only such effects of a smaller template), every task of the
  machine from every well-formed state *halts*: there is an amount of fuel beyond which more fuel
  does not change the result (`go_halts`). That result is a flush that completes, or ends with the
  exception of an effect or with `effect_update_depth_exceeded` (req reactivity.inv.termination).
  The machine has no semantics without fuel to compare it with. The rounds of nested flushes count
  towards the limit of the outermost flush (sec-flushbatch, `rounds_bounded`), which is what bounds
  the flushes; the rest of the recursion is bounded by the structure of the programs and of the
  effect tree.

  `SpawnWF` is sufficient, not necessary: it leaves out programs that terminate although an effect
  that runs when it is created creates, on some branch, an effect of its own or of a larger template
  (recursive components, or a recursion bounded by the value of a source). `go_halts` says nothing
  about them.

  Clause references: sec-flushbatch, sec-processbatch, sec-runeffect, sec-updatereaction,
  sec-createeffect, sec-destroyeffect, sec-destroyeffectchildren, sec-flush,
  sec-reactivity-invariant-termination.
-/
import SvelteReactivity.MachineEffectProofs

set_option linter.unusedSectionVars false

namespace SvelteReactivity.XM

open SvelteReactivity

variable {V X R : Type}

section fuel
variable [Inhabited V] [DecidableEq V] (g : MG V X R)

/-! ### Halting -/

/-- Task `t` halts from state `st` (sec-annex-d-lean-machine-unify): from some amount of fuel on,
  the machine gives the same result `res` (req reactivity.inv.termination). -/
def Halts (t : Task V X) (st : MS V X R) : Prop :=
  ∃ n res, ∀ m, n ≤ m → go g m t st = res

theorem halts_le {t : Task V X} {st : MS V X R} (h : Halts g t st) (k : Nat) :
    ∃ n res, k ≤ n ∧ ∀ m, n ≤ m → go g m t st = res := by
  obtain ⟨n, res, hn⟩ := h
  exact ⟨max n k, res, Nat.le_max_right _ _, fun m hm => hn m (Nat.le_trans (Nat.le_max_left _ _) hm)⟩

/-- A task whose step does not recurse halts with one unit of fuel. -/
theorem halts_of_succ {t : Task V X} {st : MS V X R} (res : MS V X R)
    (h : ∀ m, go g (m + 1) t st = res) : Halts g t st :=
  ⟨1, res, fun m hm => by obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; exact h k⟩

theorem halts_of_eq {t : Task V X} {st : MS V X R} (N : Nat) (res : MS V X R)
    (h : ∀ m, N ≤ m → go g (m + 1) t st = res) : Halts g t st :=
  ⟨N + 1, res, fun m hm => by obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; exact h k (by omega)⟩

/-- `SpawnBelow T p` (sec-createeffect, step 5): every effect that program `p` creates and that runs
  when it is created (not a `user` effect) has a template below `T`. -/
def SpawnBelow (T : Nat) : EP V X → Prop
  | .done _ => True
  | .throw => True
  | .read _ k => ∀ r, SpawnBelow T (k r)
  | .readU _ k => ∀ r, SpawnBelow T (k r)
  | .write _ _ next => SpawnBelow T next
  | .assign _ _ next => SpawnBelow T next
  | .spawn t next => (g.kind t ≠ .user → t < T) ∧ SpawnBelow T next
  | .flush next => SpawnBelow T next
  | .signal next => SpawnBelow T next
  | .tracking k => ∀ b, SpawnBelow T (k b)

/-- The synchronous creation of effects is well-founded (sec-createeffect, step 5): the function of
  every template creates, among the effects that run when they are created, only effects of smaller
  templates; the function of an effect that runs when it is created is below its own template. A
  `user` effect may create any effect: its children run in a later round, which the round limit
  bounds. -/
def SpawnWF : Prop := ∀ t, ∃ T, SpawnBelow g T (g.prog t) ∧ (g.kind t ≠ .user → T ≤ t)

/-! ### The effects with children

  The children of an effect are only removed while effects are destroyed (step 1 of
  sec-destroyeffectchildren and step 6 of sec-destroyeffect); `hasKids` counts the effects that
  still have children, which bounds the depth of the recursion of DestroyEffect. -/

/-- Whether effect `e` has children (a non-empty [[Children]], sec-reactivity-effect-records). -/
def hasKids (st : MS V X R) (e : Nat) : Bool :=
  match st.effs e with
  | some r => !r.kids.isEmpty
  | none => false

/-- The number of effects that have children. -/
def nKids (st : MS V X R) : Nat := (List.range st.next).countP (hasKids st)

/-- The effects that have children in `st'` had children in `st`, and no effect was created. -/
def KSub (st st' : MS V X R) : Prop :=
  st'.next = st.next ∧ ∀ e, hasKids st' e = true → hasKids st e = true

theorem KSub.refl (st : MS V X R) : KSub st st := ⟨rfl, fun _ h => h⟩

theorem KSub.trans {a b c : MS V X R} (h1 : KSub a b) (h2 : KSub b c) : KSub a c :=
  ⟨h2.1.trans h1.1, fun e h => h1.2 e (h2.2 e h)⟩

theorem countP_mono {p q : Nat → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ (l : List Nat), l.countP p ≤ l.countP q
  | [] => Nat.le_refl _
  | a :: l => by
    have ih := countP_mono h l
    simp only [List.countP_cons]
    cases hp : p a <;> cases hq : q a <;> simp <;> try omega
    rw [h a hp] at hq; cases hq

theorem countP_lt {p q : Nat → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ (l : List Nat) (a : Nat), a ∈ l → q a = true → p a = false → l.countP p < l.countP q
  | [], _, ha, _, _ => by cases ha
  | b :: l, a, ha, hq, hp => by
    simp only [List.countP_cons]
    have hm := countP_mono h l
    rcases List.mem_cons.mp ha with hab | hab
    · subst hab; simp [hq, hp]; omega
    · have := countP_lt h l a hab hq hp
      cases hpb : p b <;> cases hqb : q b <;> simp <;> try omega
      rw [h b hpb] at hqb; cases hqb

theorem KSub.le {st st' : MS V X R} (h : KSub st st') : nKids st' ≤ nKids st := by
  unfold nKids; rw [h.1]; exact countP_mono h.2 _

theorem ksub_effs {st st' : MS V X R} (hn : st'.next = st.next)
    (h : ∀ e, st'.effs e = st.effs e) : KSub st st' :=
  ⟨hn, fun e he => by unfold hasKids at he ⊢; rw [h e] at he; exact he⟩

/-- An update of the record of `a` that keeps its children. -/
theorem ksub_oset {st : MS V X R} {a : Nat} {r r' : ER V X} (ha : st.effs a = some r)
    (hk : r'.kids = r.kids) : KSub st { st with effs := oset st.effs a r' } := by
  refine ⟨rfl, fun e he => ?_⟩
  unfold hasKids at he ⊢
  by_cases h : e = a
  · subst h; rw [ha]; simp [oset, hk] at he ⊢; exact he
  · simp only [oset, h, ↓reduceIte] at he; exact he

theorem ksub_oset' {st st' : MS V X R} {a : Nat} {r r' : ER V X} (ha : st.effs a = some r)
    (he : st'.effs = oset st.effs a r') (hn : st'.next = st.next) (hk : r'.kids = r.kids) : KSub st st' := by
  refine ⟨hn, fun e h => ?_⟩
  have := (ksub_oset (r' := r') ha hk).2 e
  unfold hasKids at h this ⊢
  rw [he] at h
  exact this h

theorem wr_next (inRun : Bool) (st : MS V X R) (i : Nat) (v : V) : (wr g inRun st i v).next = st.next := by
  rcases wr_cases g inRun st i v with h | ⟨_, h⟩ | ⟨l', stk', b, h, _⟩ <;> rw [h] <;> rfl

theorem wrList_next (ws : List (Nat × V)) : ∀ (st : MS V X R), (wrList g ws st).next = st.next := by
  induction ws with
  | nil => intro st; rfl
  | cons p ws ih => intro st; show (wrList g ws (wr g false st p.1 p.2)).next = st.next; rw [ih, wr_next]

theorem wrList_ksub (ws : List (Nat × V)) (st : MS V X R) : KSub st (wrList g ws st) :=
  ksub_effs (wrList_next g ws st) (fun e => by rw [wrList_effs])

theorem ksub_wrList {st st' : MS V X R} (h : KSub st st') (ws : List (Nat × V)) : KSub st (wrList g ws st') :=
  h.trans (wrList_ksub g ws st')

theorem abortE_ksub (why : Why) (e : Nat) (st : MS V X R) : KSub st (abortE g why e st) := by
  unfold abortE
  split
  · rename_i r h
    split
    · dsimp only
      refine ksub_wrList g ?_ _
      exact ksub_oset' (r' := { r with req := false }) h rfl rfl rfl
    · exact KSub.refl st
  · exact KSub.refl st

theorem teardownE_ksub (e : Nat) (st : MS V X R) : KSub st (teardownE g e st) := by
  unfold teardownE
  split
  · rename_i r h
    split
    · refine ksub_wrList g ?_ _
      exact ksub_oset' (r' := { r with td := none }) h rfl rfl rfl
    · exact KSub.refl st
  · exact KSub.refl st

theorem clearKids_ksub (e : Nat) (st : MS V X R) : KSub st (clearKids e st) := by
  unfold clearKids
  split
  · rename_i r h
    refine ⟨rfl, fun x hx => ?_⟩
    unfold hasKids at hx ⊢
    simp only [oset] at hx
    by_cases hxe : x = e
    · subst hxe; simp at hx
    · simp only [hxe, ↓reduceIte] at hx; exact hx
  · exact KSub.refl st

/-- Clearing the children of an effect that has children removes it from the count. -/
theorem clearKids_lt {st : MS V X R} {e : Nat} (hlt : e < st.next) (hk : hasKids st e = true) :
    nKids (clearKids e st) < nKids st := by
  have hs := clearKids_ksub e st
  unfold nKids
  rw [hs.1]
  refine countP_lt hs.2 _ e (List.mem_range.mpr hlt) hk ?_
  unfold clearKids hasKids
  unfold hasKids at hk
  split at hk
  · rename_i r h; simp [h, oset]
  · cases hk

theorem detach_ksub (c : Nat) (st : MS V X R) : KSub st (detach c st) := by
  unfold detach
  split
  · rename_i r h; exact ksub_oset h rfl
  · exact KSub.refl st

theorem unlink_ksub (e : Nat) (st : MS V X R) : KSub st (unlink e st) := by
  unfold unlink
  split
  · rename_i r h
    split
    · rename_i p hp
      split
      · rename_i rp hrp
        refine ⟨rfl, fun x hx => ?_⟩
        unfold hasKids at hx ⊢
        simp only [oset] at hx
        by_cases hxp : x = p
        · subst hxp
          rw [hrp]
          simp only [↓reduceIte] at hx
          cases hk : rp.kids with
          | nil => simp [hk] at hx
          | cons _ _ => simp [hk]
        · simp only [hxp, ↓reduceIte] at hx; exact hx
      · exact KSub.refl st
    · exact KSub.refl st
  · exact KSub.refl st

theorem kill_ksub (e : Nat) (st : MS V X R) : KSub st (kill e st) := by
  unfold kill
  split
  · rename_i r h; exact ksub_oset' (r' := { r with dead := true }) h rfl rfl rfl
  · exact KSub.refl st

theorem markDead_ksub (e : Nat) (st : MS V X R) : KSub st (markDead e st) :=
  (unlink_ksub e st).trans (kill_ksub e _)

/-- DestroyEffect and DestroyEffectChildren create no effect and give no effect children. -/
theorem destroy_ksub (n : Nat) : ∀ (st : MS V X R),
    (∀ e, KSub st (go g n (.destroyE e) st)) ∧ (∀ cs, KSub st (go g n (.destroyKids cs) st)) := by
  induction n with
  | zero => intro st; exact ⟨fun _ => ⟨rfl, fun _ h => h⟩, fun _ => ⟨rfl, fun _ h => h⟩⟩
  | succ n ih =>
    intro st
    refine ⟨fun e => ?_, fun cs => ?_⟩
    · rw [go]
      split
      · exact KSub.refl st
      · rename_i r hr
        split
        · exact KSub.refl st
        · exact (clearKids_ksub e st).trans ((ih _).2 r.kids |>.trans
            ((teardownE_ksub g e _).trans (markDead_ksub e _)))
    · cases cs with
      | nil => rw [go]; exact KSub.refl st
      | cons c cs =>
        rw [go]
        refine KSub.trans ?_ ((ih _).2 cs)
        refine (abortE_ksub g .destroy c st).trans ?_
        split
        · split
          · exact detach_ksub c _
          · exact (ih _).1 c
        · exact KSub.refl _

/-! ### The machine keeps well-formedness -/

/-- The effects below `next` that a trivially satisfied form of the invariant `GI` exempts. -/
theorem gi_all {st : MS V X R} (hs : Good g st) {E : List Nat} (hE : ∀ e, e < st.next → e ∈ E) :
    GI E st := by
  intro _ e he hl _ _
  obtain ⟨r, hr, _⟩ := live_some hl
  exact absurd (hE e (hs.2.1 e (by simp [hr]))) he

variable (hg : g.x.Acyclic)
include hg

/-- Every task, with any fuel, from a well-formed state, gives a well-formed state, and keeps the
  discipline of rounds and runs (`go_ok`, with the trivial form of `GI`). -/
theorem go_post (n : Nat) (t : Task V X) {st : MS V X R} (hs : Good g st) :
    Post g st (go g n t st) ∧ ((go g n t st).exc = false → Shape t st (go g n t st)) := by
  have h := go_ok g hg n t st (List.range st.next) hs (gi_all g hs (fun e he => by
    cases t <;> simp [preE, List.mem_range, he]))
  exact ⟨h.1, h.2.2⟩

/-! ### DestroyEffect halts -/

/-- DestroyEffect and DestroyEffectChildren (sec-destroyeffect, sec-destroyeffectchildren) halt:
  DestroyEffect empties the [[Children]] of the effect before it destroys them (step 1 of
  sec-destroyeffectchildren), so each level of the recursion has one effect with children less. -/
theorem destroy_halts (k : Nat) : ∀ (st : MS V X R), Good g st → nKids st ≤ k →
    (∀ e, Halts g (.destroyE e) st) ∧ (∀ cs, Halts g (.destroyKids cs) st) := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
  have hE : ∀ (st : MS V X R), Good g st → nKids st ≤ k → ∀ e, Halts g (.destroyE e) st := by
    intro st hs hk e
    cases hr : st.effs e with
    | none => exact halts_of_eq g 0 st (fun m _ => by rw [go]; simp only [hr])
    | some r =>
      by_cases hd : r.dead = true
      · exact halts_of_eq g 0 st (fun m _ => by rw [go]; simp only [hr, hd, ↓reduceIte])
      · have hlt : e < st.next := hs.2.1 e (by simp [hr])
        cases hkids : r.kids with
        | nil =>
          refine halts_of_eq g 1 (markDead e (teardownE g e (clearKids e st))) (fun m hm => ?_)
          obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
          rw [go]; simp only [hr, hd, hkids, Bool.false_eq_true, ↓reduceIte]; rw [go]
        | cons c cs =>
          have hk1 : hasKids st e = true := by simp [hasKids, hr, hkids]
          have hlt' := clearKids_lt hlt hk1
          have k0 := clearKids_keep g hs e
          obtain ⟨n1, s1, h1⟩ := (ih (nKids (clearKids e st)) (by omega) (clearKids e st) k0.good
            (Nat.le_refl _)).2 (c :: cs)
          refine halts_of_eq g n1 (markDead e (teardownE g e s1)) (fun m hm => ?_)
          rw [go]; simp only [hr, hd, Bool.false_eq_true, ↓reduceIte]; rw [hkids, h1 m hm]
  refine fun st hs hk => ⟨hE st hs hk, fun cs => ?_⟩
  induction cs generalizing st with
  | nil => exact halts_of_eq g 0 st (fun m _ => by rw [go])
  | cons c cs ihc =>
    have k1 := abortE_keep g hs .destroy c
    have q1 := abortE_ksub g .destroy c st
    have hk1 : nKids (abortE g .destroy c st) ≤ k := Nat.le_trans q1.le hk
    cases hc : (abortE g .destroy c st).effs c with
    | none =>
      obtain ⟨n3, s3, h3⟩ := ihc _ k1.good hk1
      refine halts_of_eq g n3 s3 (fun m hm => ?_)
      rw [go]; simp only [hc]; exact h3 m hm
    | some rc =>
      by_cases hroot : g.kind rc.t = .root
      · have k2 := detach_keep g k1.good c
        obtain ⟨n3, s3, h3⟩ := ihc _ k2.good (Nat.le_trans (detach_ksub c _).le hk1)
        refine halts_of_eq g n3 s3 (fun m hm => ?_)
        rw [go]; simp only [hc, hroot, ↓reduceIte]; exact h3 m hm
      · obtain ⟨n2, s2, h2⟩ := hE _ k1.good hk1 c
        have p2 := (go_post g hg n2 (.destroyE c) k1.good).1
        have q2 := (destroy_ksub g n2 (abortE g .destroy c st)).1 c
        rw [h2 n2 (Nat.le_refl _)] at p2 q2
        obtain ⟨n3, s3, h3⟩ := ihc s2 p2.good (Nat.le_trans q2.le hk1)
        refine halts_of_eq g (max n2 n3) s3 (fun m hm => ?_)
        rw [go]; simp only [hc, hroot, ↓reduceIte]
        rw [h2 m (by omega)]; exact h3 m (by omega)

/-! ### Runs halt, given that flushes from later rounds halt -/

/-- Every flush from a well-formed state whose round counter is at least `c` halts. -/
def FlushHalts (c : Nat) : Prop := ∀ st : MS V X R, Good g st → c ≤ st.count → Halts g .flush st

omit hg in
theorem keep_count_le {st st' : MS V X R} {c : Nat} (k : Keep g st st') (h : c ≤ st.count) : c ≤ st'.count := by
  rw [k.count]; exact h

omit hg in
theorem post_count_le {st st' : MS V X R} {c : Nat} (p : Post g st st') (h : c ≤ st.count) : c ≤ st'.count :=
  Nat.le_trans h p.cnt

/-- The functions of effects and CreateEffect halt (sec-updatereaction, sec-createeffect), given
  that the flushes they call halt: by induction on the bound of the templates that run when they
  are created, and on the structure of the program. -/
theorem exec_halts (hw : SpawnWF g) (c : Nat) (hF : FlushHalts g c) (T : Nat) :
    (∀ p, SpawnBelow g T p → ∀ st, Good g st → c ≤ st.count → Halts g (.exec p) st) ∧
      (∀ t, (g.kind t ≠ .user → t < T) → ∀ st, Good g st → c ≤ st.count → Halts g (.spawn t) st) := by
  induction T using Nat.strongRecOn with
  | _ T ih =>
  have hS : ∀ t, (g.kind t ≠ .user → t < T) → ∀ st, Good g st → c ≤ st.count → Halts g (.spawn t) st := by
    intro t ht st hs hc
    cases hsv : g.server with
    | true => exact halts_of_eq g 0 st (fun m _ => by rw [go]; simp [hsv])
    | false =>
      cases hk : g.kind t with
      | user =>
        exact halts_of_eq g 0 (attach (topEff st) st.next (schedule (ensureBatch (create t st)) st.next))
          (fun m _ => by rw [go]; simp only [hsv, hk, Bool.false_eq_true, ↓reduceIte])
      | sync | root =>
        have hlt : t < T := ht (by rw [hk]; simp)
        obtain ⟨T', hb, hT'⟩ := hw t
        have hT'' : T' < T := Nat.lt_of_le_of_lt (hT' (by rw [hk]; simp)) hlt
        obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next)
          (fun e he => List.mem_range.mpr he)) t
        obtain ⟨p3, _, _⟩ := startRun_ok g hg p1.good hl1 g1
        obtain ⟨n2, s2, h2⟩ := (ih T' hT'').1 (g.prog t) hb _ p3.good
          (post_count_le g p3 (post_count_le g p1 hc))
        have p4 := (go_post g hg n2 (.exec (g.prog t)) p3.good).1
        rw [h2 n2 (Nat.le_refl _)] at p4
        cases hx : s2.exc with
        | false =>
          refine halts_of_eq g n2 (attach (topEff st) st.next s2) (fun m hm => ?_)
          rw [go]; simp only [hsv, hk, Bool.false_eq_true, ↓reduceIte]; rw [h2 m hm, hx]; rfl
        | true =>
          obtain ⟨n3, s3, h3⟩ := (destroy_halts g hg (nKids s2) s2 p4.good (Nat.le_refl _)).1 st.next
          refine halts_of_eq g (max n2 n3) s3 (fun m hm => ?_)
          rw [go]; simp only [hsv, hk, Bool.false_eq_true, ↓reduceIte]
          rw [h2 m (by omega), hx]; exact h3 m (by omega)
  refine ⟨fun p => ?_, hS⟩
  induction p with
  | done td => exact fun _ st _ _ => halts_of_eq g 0 _ (fun m _ => by rw [go])
  | throw => exact fun _ st _ _ => halts_of_eq g 0 _ (fun m _ => by rw [go])
  | read s k ih' =>
    intro hp st hs hc
    have k0 := readE_keep g hg hs (tracksTop g st) s
    obtain ⟨n1, s1, h1⟩ := ih' _ (hp _) _ k0.good (keep_count_le g k0 hc)
    exact halts_of_eq g n1 s1 (fun m hm => by rw [go]; exact h1 m hm)
  | readU s k ih' =>
    intro hp st hs hc
    have k0 := readE_keep g hg hs false s
    obtain ⟨n1, s1, h1⟩ := ih' _ (hp _) _ k0.good (keep_count_le g k0 hc)
    exact halts_of_eq g n1 s1 (fun m hm => by rw [go]; exact h1 m hm)
  | write i v next ih' =>
    intro hp st hs hc
    have k0 := wr_keep g hs (tracksTop g st) i v
    obtain ⟨n1, s1, h1⟩ := ih' hp _ k0.good (keep_count_le g k0 hc)
    exact halts_of_eq g n1 s1 (fun m hm => by rw [go]; exact h1 m hm)
  | assign d v next ih' =>
    intro hp st hs hc
    have k0 := asgE_keep g hg hs d v
    obtain ⟨n1, s1, h1⟩ := ih' hp _ k0.good (keep_count_le g k0 hc)
    exact halts_of_eq g n1 s1 (fun m hm => by rw [go]; exact h1 m hm)
  | signal next ih' =>
    intro hp st hs hc
    have k0 := setRq_keep g hs (st := st)
    obtain ⟨n1, s1, h1⟩ := ih' hp _ k0.good (keep_count_le g k0 hc)
    exact halts_of_eq g n1 s1 (fun m hm => by rw [go]; exact h1 m hm)
  | tracking k ih' =>
    intro hp st hs hc
    obtain ⟨n1, s1, h1⟩ := ih' _ (hp _) _ hs hc
    exact halts_of_eq g n1 s1 (fun m hm => by rw [go]; exact h1 m hm)
  | spawn t next ih' =>
    intro hp st hs hc
    obtain ⟨n1, s1, h1⟩ := hS t hp.1 st hs hc
    have p1 := (go_post g hg n1 (.spawn t) hs).1
    rw [h1 n1 (Nat.le_refl _)] at p1
    cases hx : s1.exc with
    | true =>
      exact halts_of_eq g n1 (abruptRun s1) (fun m hm => by rw [go]; simp only [h1 m hm, hx, ↓reduceIte])
    | false =>
      obtain ⟨n2, s2, h2⟩ := ih' hp.2 s1 p1.good (post_count_le g p1 hc)
      refine halts_of_eq g (max n1 n2) s2 (fun m hm => ?_)
      rw [go]; simp only [h1 m (by omega), hx, Bool.false_eq_true, ↓reduceIte]; exact h2 m (by omega)
  | flush next ih' =>
    intro hp st hs hc
    obtain ⟨n1, s1, h1⟩ := hF st hs hc
    have p1 := (go_post g hg n1 .flush hs).1
    rw [h1 n1 (Nat.le_refl _)] at p1
    cases hx : s1.exc with
    | true =>
      exact halts_of_eq g n1 (abruptRun s1) (fun m hm => by rw [go]; simp only [h1 m hm, hx, ↓reduceIte])
    | false =>
      obtain ⟨n2, s2, h2⟩ := ih' hp s1 p1.good (post_count_le g p1 hc)
      refine halts_of_eq g (max n1 n2) s2 (fun m hm => ?_)
      rw [go]; simp only [h1 m (by omega), hx, Bool.false_eq_true, ↓reduceIte]; exact h2 m (by omega)

/-- RunEffect (sec-runeffect) halts, given that the flushes it calls halt. -/
theorem runE_halts (hw : SpawnWF g) (c : Nat) (hF : FlushHalts g c) (e : Nat) (st : MS V X R)
    (hs : Good g st) (hc : c ≤ st.count) : Halts g (.runE e) st := by
  cases hr : st.effs e with
  | none => exact halts_of_eq g 0 st (fun m _ => by rw [go]; simp only [hr])
  | some r =>
    by_cases hd : r.dead = true
    · exact halts_of_eq g 0 st (fun m _ => by rw [go]; simp only [hr, hd, ↓reduceIte])
    · have k0 := clearKids_keep g hs e
      obtain ⟨n1, s1, h1⟩ := (destroy_halts g hg _ _ k0.good (Nat.le_refl _)).2 r.kids
      have p1 := (go_post g hg n1 (.destroyKids r.kids) k0.good).1
      rw [h1 n1 (Nat.le_refl _)] at p1
      have k2 := teardownE_keep g p1.good e
      cases hcond : ((teardownE g e s1).exc || !(teardownE g e s1).live e) with
      | true =>
        refine halts_of_eq g n1 (teardownE g e s1) (fun m hm => ?_)
        rw [go]; simp only [hr, hd, Bool.false_eq_true, ↓reduceIte]; rw [h1 m hm]; simp only [hcond, ↓reduceIte]
      | false =>
        have hl : (teardownE g e s1).live e = true := by
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond; exact hcond.2
        obtain ⟨p3, _, _⟩ := startRun_ok g hg k2.good hl (E := List.range (teardownE g e s1).next)
          (gi_all g k2.good (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
        obtain ⟨T, hb, _⟩ := hw r.t
        obtain ⟨n2, s3, h3⟩ := (exec_halts g hg hw c hF T).1 _ hb _ p3.good
          (post_count_le g p3 (keep_count_le g k2 (post_count_le g p1 (keep_count_le g k0 hc))))
        refine halts_of_eq g (max n1 n2) s3 (fun m hm => ?_)
        rw [go]; simp only [hr, hd, Bool.false_eq_true, ↓reduceIte]; rw [h1 m (by omega)]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact h3 m (by omega)

/-- The rest of a round (step 5.c of sec-processbatch) halts, given that the flushes of the runs
  halt: by induction on the effects of the round not visited yet. -/
theorem round_halts (hw : SpawnWF g) (c : Nat) (hF : FlushHalts g c) (st : MS V X R)
    (hs : Good g st) (hc : c ≤ st.count) : Halts g .round st := by
  cases hx : st.exc with
  | true => exact halts_of_eq g 0 st (fun m _ => by rw [go]; simp only [hx, ↓reduceIte])
  | false =>
  cases hf : st.frames with
  | nil => exact halts_of_eq g 0 st (fun m _ => by rw [go]; simp only [hx, hf, Bool.false_eq_true, ↓reduceIte])
  | cons es fs =>
  induction es generalizing st with
  | nil =>
    exact halts_of_eq g 0 { st with frames := fs }
      (fun m _ => by rw [go]; simp only [hx, hf, Bool.false_eq_true, ↓reduceIte])
  | cons e es ih =>
    have hs1 : Good g ({ st with frames := es :: fs } : MS V X R) := ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
    -- the rest of the round from a state of the round, with no exception
    have hrest : ∀ S : MS V X R, Good g S → c ≤ S.count → S.frames = es :: fs → Halts g .round S := by
      intro S hS hcS hfS
      cases hxS : S.exc with
      | true => exact halts_of_eq g 0 S (fun m _ => by rw [go]; simp only [hxS, ↓reduceIte])
      | false => exact ih S hS hcS hxS hfS
    cases hl : ({ st with frames := es :: fs } : MS V X R).live e with
    | false =>
      obtain ⟨n1, s1, h1⟩ := hrest _ hs1 hc rfl
      refine halts_of_eq g n1 s1 (fun m hm => ?_)
      rw [go, hf]; simp only [show (st.exc = true) = False from by simp [hx], ↓reduceIte]; simp only [hl, Bool.false_eq_true, ↓reduceIte]; exact h1 m hm
    | true =>
      have kd := (isDirtyE_ok g hg hs1 e).1
      have hcd : c ≤ (isDirtyE g e ({ st with frames := es :: fs } : MS V X R)).2.count :=
        keep_count_le g kd hc
      cases hd : (isDirtyE g e ({ st with frames := es :: fs } : MS V X R)).1 with
      | false =>
        obtain ⟨n1, s1, h1⟩ := hrest _ kd.good hcd kd.frames
        refine halts_of_eq g n1 s1 (fun m hm => ?_)
        rw [go, hf]; simp only [show (st.exc = true) = False from by simp [hx], ↓reduceIte]; simp only [hl, hd, Bool.false_eq_true, ↓reduceIte]; exact h1 m hm
      | true =>
        obtain ⟨n1, s1, h1⟩ := runE_halts g hg hw c hF e _ kd.good hcd
        have q1 := go_post g hg n1 (.runE e) kd.good
        rw [h1 n1 (Nat.le_refl _)] at q1
        cases hx1 : s1.exc with
        | true =>
          refine halts_of_eq g (n1 + 1) s1 (fun m hm => ?_)
          rw [go, hf]; simp only [show (st.exc = true) = False from by simp [hx], ↓reduceIte]; simp only [hl, hd, ↓reduceIte]
          rw [h1 m (by omega)]
          obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
          rw [go]; simp only [hx1, ↓reduceIte]
        | false =>
          have hf1 : s1.frames = es :: fs := by rw [(q1.2 hx1).1, kd.frames]
          obtain ⟨n2, s2, h2⟩ := hrest s1 q1.1.good (post_count_le g q1.1 hcd) hf1
          refine halts_of_eq g (max n1 n2) s2 (fun m hm => ?_)
          rw [go, hf]; simp only [show (st.exc = true) = False from by simp [hx], ↓reduceIte]; simp only [hl, hd, ↓reduceIte]; rw [h1 m (by omega)]
          exact h2 m (by omega)

/-! ### Flushes halt -/

/-- A flush whose round counter is beyond the limit halts at once (step 5.a of sec-processbatch). -/
theorem flush_halts_base (c : Nat) (hc : g.limit < c) : FlushHalts g c := by
  intro st _ hcs
  have hlim : g.limit < st.count := Nat.lt_of_lt_of_le hc hcs
  refine halts_of_eq g 0 (go g 1 .flush st) (fun m _ => ?_)
  rw [go, go]; simp only [hlim, ↓reduceIte]

/-- A flush halts if the flushes of later rounds halt: its first round halts, and so does the rest
  of the flush, whose round counter is greater (sec-flushbatch, sec-processbatch). -/
theorem flush_halts_step (hw : SpawnWF g) (c : Nat) (hF1 : FlushHalts g (c + 1)) : FlushHalts g c := by
  intro st hs hc
  by_cases hc1 : c + 1 ≤ st.count
  · exact hF1 st hs hc1
  have hceq : st.count = c := by omega
  by_cases hstop : (g.server = true ∨ st.exc = true) ∨ st.sched = [] ∨ g.limit < st.count
  · refine halts_of_eq g 0 (go g 1 .flush st) (fun m _ => ?_)
    rw [go, go]
    rcases hstop with (h | h) | h | h <;> simp [h]
  · simp only [not_or, Bool.not_eq_true] at hstop
    obtain ⟨⟨hsv, hx⟩, hsc, hlim⟩ := hstop
    have hle : st.count ≤ g.limit := by omega
    have q0 := flushStep_ok g hs hle (gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he))
    have hcS : c + 1 ≤ ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R).count := by
      show c + 1 ≤ st.count + 1; omega
    obtain ⟨n1, s1, h1⟩ := round_halts g hg hw (c + 1) hF1 _ q0.1.good hcS
    have q1 := (go_post g hg n1 .round q0.1.good).1
    rw [h1 n1 (Nat.le_refl _)] at q1
    obtain ⟨n2, s2, h2⟩ := hF1 s1 q1.good (post_count_le g q1 hcS)
    refine halts_of_eq g (max n1 n2) s2 (fun m hm => ?_)
    rw [go]; simp only [hsv, show (st.exc = true) = False from by simp [hx], hsc, hlim, Bool.false_eq_true, ↓reduceIte]
    rw [h1 m (by omega)]; exact h2 m (by omega)

/-- Every flush halts (req reactivity.inv.termination): by induction on the rounds left before the
  limit. -/
theorem flush_halts (hw : SpawnWF g) : FlushHalts g 0 := by
  have : ∀ j, FlushHalts g (g.limit + 1 - j) := by
    intro j
    induction j with
    | zero => exact flush_halts_base g hg (g.limit + 1) (by omega)
    | succ j ih =>
      by_cases hj : j < g.limit + 1
      · have e : g.limit + 1 - j = (g.limit + 1 - (j + 1)) + 1 := by omega
        rw [e] at ih
        exact flush_halts_step g hg hw _ ih
      · have e : g.limit + 1 - (j + 1) = g.limit + 1 - j := by omega
        rw [e]; exact ih
  have h := this (g.limit + 1)
  simpa using h

/-- **The machine halts** (sec-annex-d-lean-machine-unify, req reactivity.inv.termination). For an
  acyclic graph of deriveds and effect functions whose synchronous creation of effects is
  well-founded, every task of the machine from every well-formed state, a function of an effect
  that satisfies the same bound included, halts: there is an amount of fuel from which on the result
  does not change with more fuel: a flush, RunEffect, CreateEffect and DestroyEffect return, normally
  or with an exception of an effect or `effect_update_depth_exceeded`, and do not run out of any
  amount of fuel. `SpawnWF` is a sufficient condition, not a necessary one. -/
theorem go_halts (hw : SpawnWF g) (t : Task V X) (st : MS V X R) (hs : Good g st)
    (hp : ∀ p, t = .exec p → ∃ T, SpawnBelow g T p) : Halts g t st := by
  have hF := flush_halts g hg hw
  cases t with
  | runE e => exact runE_halts g hg hw 0 hF e st hs (Nat.zero_le _)
  | exec p =>
    obtain ⟨T, hb⟩ := hp p rfl
    exact (exec_halts g hg hw 0 hF T).1 p hb st hs (Nat.zero_le _)
  | spawn t => exact (exec_halts g hg hw 0 hF (t + 1)).2 t (fun _ => Nat.lt_succ_self t) st hs (Nat.zero_le _)
  | destroyE e => exact (destroy_halts g hg _ st hs (Nat.le_refl _)).1 e
  | destroyKids cs => exact (destroy_halts g hg _ st hs (Nat.le_refl _)).2 cs
  | flush => exact hF st hs (Nat.zero_le _)
  | round => exact round_halts g hg hw 0 hF st hs (Nat.zero_le _)

/-- An operation from outside any reaction with its fuel replaced by `n`. -/
def TopOp.withFuel : TopOp V → Nat → TopOp V
  | .flush _, n => .flush n
  | .mount t _, n => .mount t n
  | .destroy e _, n => .destroy e n
  | op, _ => op

/-- **Every operation returns with enough fuel** (req reactivity.inv.termination). In every
  reachable state, for an acyclic graph of deriveds and effect functions whose synchronous creation
  of effects is well-founded, every operation from outside any reaction (`flushSync()`, the creation
  and the destruction of an effect root, writes, reads) has an amount of fuel from which on its
  result does not depend on the fuel. -/
theorem top_halts (hw : SpawnWF g) {st : MS V X R} (h : MReach g st) (op : TopOp V) :
    ∃ N, ∀ m, N ≤ m → (op.withFuel m).run g st = (op.withFuel N).run g st := by
  have hs := (mreach_inv g hg h).1
  cases op with
  | flush f =>
    obtain ⟨N, res, hN⟩ := go_halts g hg hw .flush st hs (fun _ h => by cases h)
    exact ⟨N, fun m hm => by simp only [TopOp.withFuel, TopOp.run, hN m hm, hN N (Nat.le_refl _)]⟩
  | mount t f =>
    obtain ⟨N, res, hN⟩ := go_halts g hg hw (.spawn t) st hs (fun _ h => by cases h)
    exact ⟨N, fun m hm => by simp only [TopOp.withFuel, TopOp.run, hN m hm, hN N (Nat.le_refl _)]⟩
  | destroy e f =>
    obtain ⟨N, res, hN⟩ := go_halts g hg hw (.destroyE e) st hs (fun _ h => by cases h)
    exact ⟨N, fun m hm => by simp only [TopOp.withFuel, TopOp.run, hN m hm, hN N (Nat.le_refl _)]⟩
  | set i v => exact ⟨0, fun _ _ => rfl⟩
  | assign d v => exact ⟨0, fun _ _ => rfl⟩
  | get s => exact ⟨0, fun _ _ => rfl⟩
  | disconnect k => exact ⟨0, fun _ _ => rfl⟩

/-- **A flush returns, and when it returns normally every effect is clean** (sec-flush,
  req reactivity.inv.termination, req batch.inv.flush-completeness). In every reachable state, for
  an acyclic graph of deriveds and effect functions whose synchronous creation of effects is
  well-founded, `flushSync()` has a result `res` that every amount of fuel beyond some `N` gives;
  if no exception ends it (neither an exception of an effect nor `effect_update_depth_exceeded`),
  every live effect that a batch dropped earlier did not hold has clean status, has run, and every
  signal its last run read outside `untrack` is up to date with the version that run saw. -/
theorem flush_completes (hw : SpawnWF g) {st : MS V X R} (h : MReach g st) :
    ∃ N res, (∀ m, N ≤ m → go g m .flush st = res) ∧
      (res.exc = false → ∀ e, (settle res).live e = true → e ∉ st.held →
        ∃ r, (settle res).effs e = some r ∧ r.forced = false ∧ r.ran = true ∧ CleanDeps (settle res).d r.deps) := by
  obtain ⟨N, res, hN⟩ := go_halts g hg hw .flush st (mreach_inv g hg h).1 (fun _ h => by cases h)
  refine ⟨N, res, hN, fun hx e hl hnh => ?_⟩
  have hN' := hN N (Nat.le_refl _)
  have := flush_returns_clean g hg h N (by rw [hN']; exact hx) e (by simp only [TopOp.run, hN']; exact hl) hnh
  simpa only [TopOp.run, hN'] using this

end fuel

end SvelteReactivity.XM
