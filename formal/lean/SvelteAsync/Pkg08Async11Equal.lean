/-
  Annex D.9 (SvelteAsync), work package 08-async-11: async.derived.equal on the machine of `Pkg08Async11.lean`.

  `rerun_changed`: a reaction that depends only on an async derived is evaluated again only in a view in which the
  derived has another value than in the evaluation that is replaced. `derived_equal`: a run that resolves to the
  value that the derived has in the view of its batch changes nothing in that view, and an evaluation that a reaction
  started with that value stays the one that the view uses. `derived_equal_input`: when the open batches and the real
  world have no other value for the derived, the whole input, with its merges and commits, starts no evaluation in the
  place of one with that value.
-/
import SvelteAsync.Pkg08Async11Inv

namespace SvelteAsync.Pkg08Async11

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

/-! ## What an evaluation has read -/

theorem below_some {P : Prog V} {v : View V} {j k : Nat} {x : V} (h : below P v j k = some x) :
    k < j ∧ den P v k = some x := by
  unfold below at h; split at h
  · exact ⟨‹_›, h⟩
  · cases h

/-- An evaluation has read the values of its view, and only of reactions created before its own. -/
theorem run_deps {P : Prog V} {v : View V} {j : Nat} : ∀ (b : Body V) (r : Res V), b.run v.src (below P v j) = some r →
    ∀ q ∈ r.deps, depOk P v q = true ∧ ∀ k, q.1 = .nod k → k < j
  | .ret _, r, h, q, hq => by simp only [Body.run, Option.some.injEq] at h; subst h; cases hq
  | .src i k, r, h, q, hq => by
    simp only [Body.run, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨by simp [depOk], fun _ h => by cases h⟩
    · exact run_deps _ x hx q hq
  | .nod m k, r, h, q, hq => by
    simp only [Body.run] at h
    split at h
    · cases h
    · next y hy =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨by simp [depOk, (below_some hy).2], fun _ h => by cases h; exact (below_some hy).1⟩
      · exact run_deps _ x hx q hq
  | .sig k, r, h, q, hq => by
    simp only [Body.run, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact run_deps _ x hx q hq

/-- An evaluation is up to date in a view in which the body has the same evaluation. -/
theorem fresh_of_run {P : Prog V} {v : View V} {j : Nat} {e : Eval V}
    (h : nodeRun P v j = some ⟨e.deps, e.sig, e.val⟩) : fresh P v e = true := by
  simp only [fresh, List.all_eq_true]
  exact fun q hq => (run_deps _ _ h q hq).1

/-- Reaction `j` depends only on `k`: in two views in which `k` has the same value, it evaluates in the same way. -/
def DependsOnly (P : Prog V) (j k : Nat) : Prop :=
  ∀ v v' : View V, den P v k = den P v' k → nodeRun P v j = nodeRun P v' j

/-- A body that reads only reactions of which `R` holds. -/
inductive ReadsOnly (R : Nat → Prop) : Body V → Prop
  | ret (v : V) : ReadsOnly R (.ret v)
  | nod {j : Nat} {k : V → Body V} : R j → (∀ v, ReadsOnly R (k v)) → ReadsOnly R (.nod j k)
  | sig {k : Body V} : ReadsOnly R k → ReadsOnly R (.sig k)

theorem run_congr {s s' : Nat → V} {f f' : Nat → Option V} {R : Nat → Prop} (h : ∀ j, R j → f j = f' j) {b : Body V}
    (hb : ReadsOnly R b) : b.run s f = b.run s' f' := by
  induction hb with
  | ret => rfl
  | @nod j k hj _ ih =>
    simp only [Body.run, h j hj]
    cases f' j with
    | none => rfl
    | some v => simp only [ih v]
  | sig _ ih => simp only [Body.run, ih]

/-- A reaction depends only on `k` if its body reads only `k` and synchronous deriveds that depend only on `k`. -/
theorem dependsOnly_of_reads {P : Prog V} {j k : Nat}
    (h : ReadsOnly (fun m => m = k ∨ (P.kind m ≠ .asy ∧ DependsOnly P m k)) (P.body j)) : DependsOnly P j k := by
  intro v v' hv
  refine run_congr (fun m hm => ?_) h
  unfold below
  split
  · rcases hm with rfl | ⟨h1, h2⟩
    · exact hv
    · have := h2 v v' hv
      rw [den, den, if_neg' h1, if_neg' h1]
      exact congrArg (Option.map Res.val) this
  · rfl
where
  if_neg' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by simp [h]

/-- **async.derived.equal.** In every reachable state: if an evaluation of a reaction that depends only on `k` was
    replaced by another one in a view, then `k` has in this view another value than the replaced evaluation had read.
    So no outcome equal to the value of `k` in the view of a batch makes such a reaction run again. -/
theorem rerun_changed {P : Prog V} {st : St V} (h : Reach P st) {s s0 : Start V} (hs : s ∈ st.log) (hs0 : s0 ∈ st.log)
    (ho : s.old = some s0.ev) {k : Nat} (hd : DependsOnly P s.node k) : den P s.view k ≠ den P s0.view k := by
  intro he
  have g := reach_g h
  obtain ⟨h1, h2⟩ := g.logold s hs _ ho
  have hn : s0.node = s.node := (Has.uniq g h2 ⟨s0, hs0, rfl, rfl⟩ rfl).1.symm
  have h3 := g.logrun s0 hs0
  rw [hn, ← hd _ _ he] at h3
  rw [fresh_of_run h3] at h1; cases h1

/-! ## An outcome equal to the value of the view -/

/-- The value of an async derived in the view of a batch: its last outcome in the batch, else in the latest
    included batch that has one, else the committed one. -/
theorem view_val (P : Prog V) (st : St V) (b : Batch V) (k : Nat) :
    (viewW P st b).val k = (b.w.val k).or (((incl P st b).findSome? (·.w.val k)).or (st.com.val k)) := by
  simp only [viewW, World.over, baseW]
  congr 1
  generalize incl P st b = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.findSome?_cons, ih]
    cases a.w.val k <;> simp

/-- The included batches do not change with an operation on the batch itself that writes no source. -/
theorem incl_map {P : Prog V} {st st' : St V} {b b' : Batch V} (f : Batch V → Batch V) (hbs : st'.bs = st.bs.map f)
    (hf : ∀ x, (f x).id = x.id) (hne : ∀ x, x.id ≠ b.id → f x = x) (hi : b'.id = b.id) (hw : b'.w.wr = b.w.wr) :
    incl P st' b' = incl P st b := by
  unfold incl
  congr 1
  have ho : ∀ a, overlap P a b' = overlap P a b := fun a => by unfold overlap; rw [hw]
  rw [hbs, hi]
  simp only [ho]
  generalize st.bs = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : x.id = b.id
    · have h1 : decide ((f x).id < b.id) = false := by rw [hf, h]; simp
      have h2 : decide (x.id < b.id) = false := by rw [h]; simp
      simp only [List.map_cons, List.filter_cons, h1, h2, Bool.false_and, Bool.false_eq_true, ite_false, ih]
    · rw [List.map_cons, hne x h, List.filter_cons, List.filter_cons, ih]

/-- The batch of a run after the record of its outcome. -/
def recorded (b : Batch V) (k : Nat) (v : V) : Batch V := { b with w := { b.w with val := upd b.w.val k (some v) } }

theorem mem_record {st : St V} {b : Batch V} (hb : b ∈ st.bs) (k id : Nat) (v : V) :
    recorded b k v ∈ (record st b.id k id v).bs := by
  simp only [record, List.mem_map]; exact ⟨b, hb, by simp [recorded]⟩

theorem incl_record (P : Prog V) (st : St V) (b : Batch V) (k id : Nat) (v : V) :
    incl P (record st b.id k id v) (recorded b k v) = incl P st b :=
  incl_map (fun x => if x.id = b.id then { x with w := { x.w with val := upd x.w.val k (some v) } } else x) rfl
    (fun x => by dsimp only; split <;> rfl) (fun x h => by simp [h]) rfl rfl

/-- An outcome equal to the value in the view of the batch leaves the view as it is. -/
theorem record_ctx {P : Prog V} {st : St V} {b : Batch V} {k : Nat} (id : Nat) {v : V}
    (hv : (viewW P st b).val k = some v) :
    ctxOf P (record st b.id k id v) (recorded b k v) = ctxOf P st b := by
  have h1 : (viewW P (record st b.id k id v) (recorded b k v)).view P = (viewW P st b).view P := by
    have hb : baseW P (record st b.id k id v) (recorded b k v) = baseW P st b := by
      unfold baseW; rw [incl_record]; rfl
    unfold viewW at hv ⊢
    rw [hb]
    simp only [World.view, World.over, recorded, View.mk.injEq, true_and] at hv ⊢
    funext j
    by_cases hj : j = k
    · subst hj; rw [hv]; simp [upd]
    · simp [upd, hj]
  unfold ctxOf
  rw [h1, incl_record]; rfl

theorem find_id {P : Prog V} {st : St V} (g : G P st) {b : Batch V} (hb : b ∈ st.bs) :
    st.bs.find? (·.id == b.id) = some b := by
  cases h : st.bs.find? (·.id == b.id) with
  | none => exact absurd (List.find?_eq_none.1 h b hb) (by simp)
  | some x =>
    have h1 : x.id = b.id := by simpa using List.find?_some h
    rw [g.eq (List.mem_of_find?_eq_some h) hb h1]

/-- An up-to-date evaluation is kept, whatever else is evaluated in the view. -/
theorem Steps.keep {P : Prog V} {c : Ctx V} {a a' : Acc V} (h : Steps P c a a') {j : Nat} {e : Eval V}
    (hc : cur c a j = some e) (hf : fresh P c.view e = true) :
    a'.ev j = a.ev j ∧ ∀ s ∈ a'.log, s.node = j → s ∈ a.log := by
  induction h with
  | refl => exact ⟨rfl, fun _ h _ => h⟩
  | @start b i r _ _ hd _ ih =>
    have hij : i ≠ j := by
      rintro rfl
      have : cur c b i = some e := by unfold cur at hc ⊢; rw [ih.1]; exact hc
      rw [due_old hd this] at hf; cases hf
    refine ⟨(upd_ne _ _ (Ne.symm hij)).trans ih.1, fun s hs hn => ?_⟩
    simp only [Pkg08Async11.start, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact absurd hn hij
    · exact ih.2 s hs hn

theorem validate_eq {P : Prog V} {st : St V} (g : G P st) {b : Batch V} (hb : b ∈ st.bs) :
    ∃ a, Steps P (ctxOf P st b) (accOf st b) a ∧ validate P st b.id = put st b.id a := by
  unfold validate; rw [find_id g hb]
  exact ⟨_, visitAll_steps _ _ nodes_lt, rfl⟩

theorem steps_log {P : Prog V} {c : Ctx V} {a a' : Acc V} (h : Steps P c a a') {s : Start V} (hs : s ∈ a.log) :
    s ∈ a'.log := by
  induction h with
  | refl => exact hs
  | start _ _ _ _ ih => exact .tail _ ih

theorem discard_log {P : Prog V} {s : Start V} (t : St V) (i : Nat) (h : s ∈ t.log) : s ∈ (discard P t i).log := by
  unfold discard; split <;> exact h

/-- The starts recorded so far stay recorded. -/
theorem step_log {P : Prog V} {st : St V} (x : Input V) {s : Start V} (hs : s ∈ st.log) : s ∈ (step P st x).log := by
  have hv : ∀ (l : List Nat) (st : St V), s ∈ st.log → s ∈ (validateAll P l st).log := fun l st h =>
    foldl_inv (p := fun t : St V => s ∈ t.log) (fun t i h => by
      unfold validate; split
      · exact h
      · next b _ => exact steps_log (visitAll_steps _ _ nodes_lt) h) _ _ h
  have hcm : ∀ (st : St V) (b : Batch V), s ∈ st.log → s ∈ (commit P st b).log := fun st b h => by
    unfold commit effects
    refine steps_log (visitAll_steps _ _ nodes_lt) (a := comAcc _) ?_
    exact foldl_inv (p := fun t : St V => s ∈ t.log) (fun t i h => discard_log t i h) _ _ h
  have hact : ∀ (st : St V) l st', act P st = some (l, st') → s ∈ st.log → s ∈ st'.log := fun st l st' ha h => by
    unfold act at ha
    split at ha
    · simp only [Option.map_eq_some_iff] at ha
      obtain ⟨_, _, ha⟩ := ha; have e := (Prod.ext_iff.1 ha).2; dsimp only at e; rw [← e]; exact h
    · split at ha
      · cases ha
      · split at ha
        · have e := (Prod.ext_iff.1 (Option.some.inj ha)).2; dsimp only at e; rw [← e]; exact h
        · have e := (Prod.ext_iff.1 (Option.some.inj ha)).2; dsimp only at e; rw [← e]; exact hcm _ _ h
  have hl : ∀ (f : Nat) (l : List Nat) (st : St V), s ∈ st.log → s ∈ (loop P f l st).log := by
    intro f
    induction f with
    | zero => exact fun _ _ h => h
    | succ f ih =>
      intro l st h
      simp only [loop]
      split
      · exact hv l st h
      · next ha => exact ih _ _ (hact _ _ _ ha (hv l st h))
  unfold step run prune
  refine foldl_inv (p := fun t : St V => s ∈ t.log) (fun t j h => by split <;> exact h) _ _ (hl _ _ _ ?_)
  cases x with
  | update ws => simp only [begin]; split <;> exact hs
  | fork ws => exact hs
  | commit i => exact hs
  | discard i => exact discard_log st i hs
  | settle id v => simp only [begin]; split <;> exact hs

/-- **async.derived.equal**, for the view of the batch of the run. The run `id` of the async derived `k` resolves to
    the value `v` that `k` has in the view of its batch `b` (`view_val`: a value that an included open batch gave the
    derived counts). Then the view stays as it is; and if the evaluation that the view uses for a reaction `j` that
    depends only on `k` was made with the value `v`, no evaluation of `j` starts in the view of `b`, and the view keeps
    using this evaluation. Later in the same input, after merges and commits, it is replaced only in a view in which
    the value of `k` is not `v`. -/
theorem derived_equal {P : Prog V} {st : St V} (h : Reach P st) {b : Batch V} (hb : b ∈ st.bs) {k id j : Nat} {v : V}
    (hk : P.kind k = .asy) (ho : owner P st id = some (b.id, k)) (hv : (viewW P st b).val k = some v)
    (hd : DependsOnly P j k) {s0 : Start V} (hs0 : s0 ∈ st.log) (hj : s0.node = j) (hr : den P s0.view k = some v) :
    recorded b k v ∈ (begin P st (.settle id v)).bs ∧
    (viewW P (begin P st (.settle id v)) (recorded b k v)).view P = (viewW P st b).view P ∧
    (cur (ctxOf P st b) (accOf st b) j = some s0.ev →
      let st1 := validateAll P (target P st (.settle id v)) (begin P st (.settle id v))
      (∀ s ∈ st1.log, s.node = j → s ∈ st.log) ∧
      ∃ b1 ∈ st1.bs, b1.id = b.id ∧ cur (ctxOf P st1 b1) (accOf st1 b1) j = some s0.ev) ∧
    ∀ s ∈ (step P st (.settle id v)).log, s.node = j → s.old = some s0.ev → den P s.view k ≠ some v := by
  have g := reach_g h
  have hctx := record_ctx (P := P) (st := st) (b := b) id hv
  have hbeg : begin P st (.settle id v) = record st b.id k id v := by simp only [begin, ho]
  have htar : target P st (.settle id v) = [b.id] := by simp [target, ho]
  rw [hbeg, htar]
  refine ⟨mem_record hb k id v, congrArg Ctx.view hctx, ?_, ?_⟩
  · intro hc
    have g' := g_record g b.id k id v
    obtain ⟨a, ha, he⟩ := validate_eq g' (mem_record hb k id v)
    have hid : (recorded b k v).id = b.id := rfl
    rw [hid] at he
    have hf : fresh P (ctxOf P st b).view s0.ev = true := by
      refine fresh_of_run (j := j) ?_
      rw [hd _ s0.view, ← hj]
      · exact g.logrun s0 hs0
      · rw [hr, den, hk]; exact hv
    rw [hctx] at ha
    have hkeep := ha.keep (j := j) (e := s0.ev) hc hf
    simp only [validateAll, List.foldl_cons, List.foldl_nil, he]
    refine ⟨fun s hs hn => hkeep.2 s hs hn, { recorded b k v with w := { (recorded b k v).w with ev := a.ev }, mrg := a.mrg },
      mem_put.2 (.inl ⟨_, mem_record hb k id v, rfl, rfl⟩), rfl, ?_⟩
    have hin : incl P (put (record st b.id k id v) b.id a)
        { recorded b k v with w := { (recorded b k v).w with ev := a.ev }, mrg := a.mrg } =
        incl P (record st b.id k id v) (recorded b k v) :=
      incl_map (fun x => if x.id = b.id then { x with w := { x.w with ev := a.ev }, mrg := a.mrg } else x) rfl
        (fun x => by dsimp only; split <;> rfl) (fun x hx => ite_eq_right_iff.2 fun h => absurd h hx) rfl rfl
    unfold cur Ctx.base at hc ⊢
    simp only [ctxOf, accOf, hin, incl_record] at hc ⊢
    rw [hkeep.1]; exact hc
  · intro s hs hn ho' he
    exact rerun_changed (Reach.step (.settle id v) h) hs (step_log _ hs0) ho' (hn ▸ hd) (he.trans hr.symm)

/-! ## The whole input -/

/-- The real world and the open batches have no other value than `v` for the async derived `k`, and neither has a
    view in which an evaluation has started after those of `L`. -/
structure Only (k : Nat) (v : V) (L : List (Start V)) (st : St V) : Prop where
  com : ∀ x, st.com.val k = some x → x = v
  bs : ∀ b ∈ st.bs, ∀ x, b.w.val k = some x → x = v
  log : ∀ s ∈ st.log, s ∈ L ∨ ∀ x, s.view.asy k = some x → x = v

theorem Only.view {P : Prog V} {k : Nat} {v : V} {L : List (Start V)} {st : St V} (h : Only k v L st) {b : Batch V}
    (hb : b ∈ st.bs) (x : V) (hx : (viewW P st b).val k = some x) : x = v := by
  rw [view_val] at hx
  cases h1 : b.w.val k with
  | some y => rw [h1] at hx; exact h.bs b hb x (by rw [h1]; simpa using hx)
  | none =>
    rw [h1] at hx
    cases h2 : (incl P st b).findSome? (·.w.val k) with
    | some y =>
      rw [h2] at hx
      obtain ⟨a, ha, h3⟩ := List.exists_of_findSome?_eq_some h2
      exact h.bs a (mem_incl.1 ha).1 x (by rw [h3]; simpa using hx)
    | none => rw [h2] at hx; exact h.com x (by simpa using hx)

theorem Only.steps {P : Prog V} {k : Nat} {v : V} {L : List (Start V)} {c : Ctx V} {a a' : Acc V} (h : Steps P c a a')
    (hc : ∀ x, c.view.asy k = some x → x = v) (hl : ∀ s ∈ a.log, s ∈ L ∨ ∀ x, s.view.asy k = some x → x = v) :
    ∀ s ∈ a'.log, s ∈ L ∨ ∀ x, s.view.asy k = some x → x = v := by
  induction h with
  | refl => exact hl
  | start _ _ _ _ ih =>
    intro s hs
    simp only [Pkg08Async11.start, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact .inr hc
    · exact ih s hs

theorem Only.validate {P : Prog V} {k : Nat} {v : V} {L : List (Start V)} {st : St V} (h : Only k v L st) (i : Nat) :
    Only k v L (validate P st i) := by
  unfold Pkg08Async11.validate
  split
  · exact h
  · next b hb =>
    refine ⟨h.com, fun x hx => ?_, Only.steps (visitAll_steps _ _ nodes_lt)
      (h.view (List.mem_of_find?_eq_some hb)) h.log⟩
    rcases mem_put.1 hx with ⟨y, hy, _, rfl⟩ | ⟨hx, _⟩
    · exact h.bs y hy
    · exact h.bs x hx

theorem Only.discard {P : Prog V} {k : Nat} {v : V} {L : List (Start V)} {st : St V} (h : Only k v L st) (i : Nat) :
    Only k v L (discard P st i) := by
  unfold Pkg08Async11.discard
  split
  · exact h
  · exact ⟨h.com, fun x hx => h.bs x (mem_ne.1 hx).1, h.log⟩

theorem over_val {a b : World V} {k : Nat} {v : V} (ha : ∀ x, a.val k = some x → x = v) (hb : ∀ x, b.val k = some x → x = v)
    (x : V) (h : (a.over b).val k = some x) : x = v := by
  simp only [World.over] at h
  cases h1 : a.val k with
  | some y => rw [h1] at h; exact ha x (by rw [h1]; simpa using h)
  | none => rw [h1] at h; exact hb x (by simpa using h)

theorem Only.act {P : Prog V} {k : Nat} {v : V} {L : List (Start V)} {st : St V} (g : G P st) (h : Only k v L st)
    {l : List Nat} {st' : St V} (ha : act P st = some (l, st')) : Only k v L st' := by
  rcases act_cases g ha with ⟨x, hx, e, he, h1, _, _, _, rfl⟩ | ⟨b, hb, _, _, _, rfl⟩
  · refine ⟨h.com, fun y hy => ?_, h.log⟩
    rcases (mem_merge g he h1).1 hy with rfl | ⟨z, hz, _, _, rfl⟩
    · exact over_val (h.bs x hx) (h.bs e he)
    · exact h.bs z hz
  · have h1 : Only k v L (commitW P st b) := by
      refine ⟨fun x hx => ?_, fun x hx => h.bs x (mem_ne.1 hx).1, h.log⟩
      simp only [commitW] at hx
      split at hx
      · exact over_val (h.bs b hb) h.com x hx
      · cases hx
    have h2 : Only k v L ((covered P st b).foldl (Pkg08Async11.discard P) (commitW P st b)) :=
      foldl_inv (p := Only k v L) (fun _ i h => h.discard i) _ _ h1
    unfold commit effects
    exact ⟨h2.com, h2.bs, Only.steps (visitAll_steps _ _ nodes_lt) h2.com h2.log⟩

theorem Only.loop {P : Prog V} {k : Nat} {v : V} {L : List (Start V)} :
    ∀ (f : Nat) (l : List Nat) {st : St V}, G P st → Only k v L st → Only k v L (loop P f l st)
  | 0, _, _, _, h => h
  | f + 1, l, st, g, h => by
    have hv : Only k v L (validateAll P l st) := foldl_inv (p := Only k v L) (fun _ i h => h.validate i) _ _ h
    have g' := g_validateAll g l
    simp only [Pkg08Async11.loop]
    split
    · exact hv
    · next ha => exact Only.loop f _ (g_act g' ha) (hv.act g' ha)

theorem Only.run {P : Prog V} {k : Nat} {v : V} {L : List (Start V)} {st : St V} (g : G P st) (h : Only k v L st)
    (l : List Nat) : Only k v L (run P l st) := by
  refine foldl_inv (p := Only k v L) (fun st j h => ?_) _ _ (Only.loop _ l g h)
  split
  · refine ⟨h.com, fun x hx => ?_, h.log⟩
    simp only [drop, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact h.bs y hy
  · exact h

/-- **async.derived.equal**, for a whole input. No open batch has another value than `v` for the async derived `k`,
    and neither has the real world; a run of `k` resolves to `v`. Then, with all merges and commits that follow from
    it, no evaluation of a reaction that depends only on `k` starts in the place of one that was made with the value
    `v`, in any view in which `k` still exists. -/
theorem derived_equal_input {P : Prog V} {st : St V} (h : Reach P st) {k j : Nat} (id : Nat) {v : V}
    (hk : P.kind k = .asy) (hcom : ∀ x, st.com.val k = some x → x = v)
    (hbs : ∀ b ∈ st.bs, ∀ x, b.w.val k = some x → x = v) (hid : ∀ i m, owner P st id = some (i, m) → m = k)
    (hd : DependsOnly P j k) {s0 : Start V} (hs0 : s0 ∈ st.log) (hr : den P s0.view k = some v) :
    ∀ s ∈ (step P st (.settle id v)).log, s ∉ st.log → s.node = j → s.old = some s0.ev → s.view.asy k = none := by
  have h0 : Only k v st.log st := ⟨hcom, hbs, fun s hs => .inl hs⟩
  have g := reach_g h
  have h1 : Only k v st.log (begin P st (.settle id v)) := by
    simp only [begin]
    split
    · exact h0
    · next o ho =>
      have hm := hid o.1 o.2 ho
      refine ⟨hcom, fun x hx => ?_, h0.log⟩
      simp only [record, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      split
      · intro x hx
        simp only [hm, upd, ite_true, Option.some.injEq] at hx; exact hx.symm
      · exact hbs y hy
  have h2 := (h1.run (g_begin _ g) (target P st (.settle id v))).log
  intro s hs hn hj ho
  rcases h2 s hs with h3 | h3
  · exact absurd h3 hn
  · have h4 := rerun_changed (Reach.step (.settle id v) h) hs (step_log _ hs0) ho (hj ▸ hd)
    cases h5 : s.view.asy k with
    | none => rfl
    | some x =>
      refine absurd ?_ h4
      rw [hr, den, hk]
      simp [h5, h3 x h5]

end SvelteAsync.Pkg08Async11
