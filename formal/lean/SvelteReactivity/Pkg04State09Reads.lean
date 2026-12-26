/-
  Annex D.1, package 04-state-09: a reaction that calls a method that does not mutate depends on what the method reads (req state.array.non-mutating).

  * `Path`: the run of a program `RP` on the contents of an ordinary array: the keys (`length` and indices) that it reads.
  * `run_path`: on a state proxy, in a reaction, the program reads the sources of those keys and nothing else but what the functions given to it read.
  * `depends`: the reaction then depends on them.
  * the keys that `map`, `filter`, `slice`, `join`, iteration, `includes`, `indexOf`, `find`, `findLast`, `some`, `every` and `at` read.

  Clause references: sec-state-proxy-arrays, sec-stateproxyget, sec-stateproxyhas, sec-updatereaction; ECMA-262 23.1.3.
-/
import SvelteReactivity.Pkg04State09Ops

namespace SvelteReactivity.Pkg04State09

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State08
open SvelteReactivity.Pkg04State05 (cur)
open SvelteReactivity.StateExt.Rows46Gap (srcOf_mem srcOf_lt)
open SvelteReactivity.StateExt.Rows46 (aLen)
open SvelteReactivity.Pkg04State06 (Ev Stays StaysAt bind_ok)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P] {E : Env P} {eq : Nat → SV P → SV P → Bool}

/-! ### The keys that a program reads -/

/-- The run of a program on the contents `A` of an ordinary array, with the keys that it reads in order. A value that is read stands for the element (`Img`), and a user function may give any value. -/
inductive Path (E : Env P) (A : Arr (XJ P)) {α : Type} : RP P α → List PKey → α → Prop
  | ret (a : α) : Path E A (.ret a) [] a
  | len {k : Nat → RP P α} {ks : List PKey} {a : α} : Path E A (k A.len) ks a → Path E A (.len k) (.length :: ks) a
  | has {n : Nat} {k : Bool → RP P α} {ks : List PKey} {a : α} : Path E A (k (A.el n).isSome) ks a → Path E A (.has n k) (.idx n :: ks) a
  | get {n : Nat} {k : XJ P → RP P α} {ks : List PKey} {a : α} (h : H P) (u : XJ P) : Img E.O h u ((A.el n).getD .undef) → Path E A (k u) ks a → Path E A (.get n k) (.idx n :: ks) a
  | call {f : M P (XJ P)} {k : XJ P → RP P α} {ks : List PKey} {a : α} (y : XJ P) : Path E A (k y) ks a → Path E A (.call f k) ks a

/-- The state of a reaction that reads the array state proxy `i`, whose contents are `A`: the proxy was not created by the reaction. -/
structure Reading (E : Env P) (i : Nat) (σ : Nat → SV P) (A : Arr (XJ P)) (h : H P) : Prop where
  ok : Ok E h σ
  rx : h.rx.isSome = true
  rep : ∃ r, RepR E h σ i r A ∧ Watch h r

/-- A user function that a reading program calls: after the memory `h0` it completes, it writes no source, and the array and its contents are kept. It may read any state. -/
def Calm (E : Env P) (eq : Nat → SV P → SV P → Bool) (i : Nat) (σ : Nat → SV P) (A : Arr (XJ P)) (h0 : H P) (f : M P (XJ P)) : Prop :=
  ∀ h, Later h0 h → Reading E i σ A h → ∃ y h' l, Reads eq f h σ y h' l ∧ Later h h' ∧ Reading E i σ A h'

/-- The user functions that a program calls on the array are `Calm`. -/
def Calls (E : Env P) (eq : Nat → SV P → SV P → Bool) (i : Nat) (σ : Nat → SV P) (A : Arr (XJ P)) {α : Type} : H P → RP P α → Prop
  | _, .ret _ => True
  | h0, .len k => Calls E eq i σ A h0 (k A.len)
  | h0, .has n k => Calls E eq i σ A h0 (k (A.el n).isSome)
  | h0, .get n k => ∀ h1 u, Later h0 h1 → Img E.O h1 u ((A.el n).getD .undef) → Calls E eq i σ A h1 (k u)
  | h0, .call f k => Calm E eq i σ A h0 f ∧ ∀ y, Calls E eq i σ A h0 (k y)

section calls
variable {i : Nat} {σ : Nat → SV P} {A : Arr (XJ P)}

theorem Calls.later {α : Type} : ∀ {p : RP P α} {h0 h1 : H P}, Calls E eq i σ A h0 p → Later h0 h1 → Calls E eq i σ A h1 p
  | .ret _, _, _, _, _ => trivial
  | .len k, _, _, h, hl => Calls.later (p := k A.len) h hl
  | .has n k, _, _, h, hl => Calls.later (p := k (A.el n).isSome) h hl
  | .get n k, _, _, h, hl => fun h2 u hl2 hu => h h2 u (hl.trans hl2) hu
  | .call f k, _, _, h, hl => ⟨fun h2 hl2 hr => h.1 h2 (hl.trans hl2) hr, fun y => Calls.later (p := k y) (h.2 y) hl⟩

theorem Calls.bind {α β : Type} : ∀ {p : RP P α} {q : α → RP P β} {h0 : H P}, Calls E eq i σ A h0 p → (∀ h1 a, Later h0 h1 → Calls E eq i σ A h1 (q a)) → Calls E eq i σ A h0 (p.bind q)
  | .ret a, _, h0, _, hq => hq h0 a (.refl h0)
  | .len k, _, _, h, hq => Calls.bind (p := k A.len) h hq
  | .has n k, _, _, h, hq => Calls.bind (p := k (A.el n).isSome) h hq
  | .get n k, _, _, h, hq => fun h1 u hl hu => Calls.bind (p := k u) (h h1 u hl hu) (fun h2 a hl2 => hq h2 a (hl.trans hl2))
  | .call f k, _, _, h, hq => ⟨h.1, fun y => Calls.bind (p := k y) (h.2 y) hq⟩

/-- A function without effects is `Calm`. -/
theorem Calm.pure (h0 : H P) (v : XJ P) : Calm E eq i σ A h0 (M.pure v) := fun h _ hR => ⟨v, h, [], .ret rfl σ, .refl h, hR⟩

/-- The contents are not affected by operations of the same run that change neither the sources nor the record of the proxy. -/
theorem RepR.other {h h' : H P} {r : PR P} (R : RepR E h σ i r A) (hk : Ok E h σ) (hl : Later h h') (hr : prxAt h' i = some r) : RepR E h' σ i r A := by
  have hcur : ∀ {k x}, srcOf r.sources k = some x → cur h' σ x = cur h σ x := fun hx => hl.cur (hk.src R.rec_ hx) rfl
  obtain ⟨ls, q, l1, l2, l3⟩ := R.len
  refine ⟨hr, R.arr, by rw [hl.objs]; exact R.tgt, ⟨ls, q, l1, (hcur l1).trans l2, l3⟩, R.small, fun n => ?_, R.wf, fun n s hs => ?_⟩
  · rw [elem_same (h := h) (σ := σ) (r := r) rfl rfl hl.objs (fun x hx => hcur hx)]
    exact (R.els n).imp (fun _ _ h => h.later hl)
  · rw [hcur hs]; unfold Proxyable; rw [hl.objs]; exact R.vals n s hs

theorem Watch.later {h h' : H P} {r : PR P} (hk : Ok E h σ) (hr : prxAt h i = some r) (hw : Watch h r) (hl : Later h h') : Watch h' r where
  untrack := hl.run.untrack.trans hw.untrack
  born := by have := hw.born; unfold ownAs inReaction at this ⊢; rw [hl.run.rx, hl.run.run]; exact this
  srcs := fun ks hks ho => by
    rcases hl.run.newOwned _ ho with h1 | h1
    · exact hw.srcs ks hks h1
    · exact absurd (hk.wf.srcs _ (by have := (allSrcs_mem hr).2 ks hks; exact this)).2 (Nat.not_lt.2 h1)
  ver := fun ho => by
    rcases hl.run.newOwned _ ho with h1 | h1
    · exact hw.ver h1
    · exact absurd (hk.ver hr) (Nat.not_lt.2 h1)

/-- After a read of an element. -/
theorem Watch.seen {h h' : H P} {r : PR P} {n s : Nat} (hk : Ok E h σ) (hr : prxAt h i = some r) (hw : Watch h r) (hl : Later h h') (hs : Seen E h σ i r (.idx n) s h') :
    Watch h' { r with sources := addKey r.sources (.idx n) s } := by
  have := Watch.later hk hr hw hl
  refine ⟨this.untrack, this.born, fun ks hks => ?_, this.ver⟩
  dsimp only at hks
  unfold addKey at hks
  split at hks
  · exact this.srcs ks hks
  · rcases List.mem_append.1 hks with h1 | h1
    · exact this.srcs ks h1
    · simp only [List.mem_singleton] at h1; subst h1; exact (hs.watched hw).2

variable (hB : Base E eq) {o : XJ P} (ho : proxyOf E o = some i)
include hB ho

/-- **A program that reads the array, on a state proxy in a reaction**: it completes, it writes nothing, and it reads the source of each key that it reads on the ordinary array. -/
theorem run_path {α : Type} : ∀ (p : RP P α) {h : H P}, Reading E i σ A h → Calls E eq i σ A h p →
    ∃ ks a h' l, Path E A p ks a ∧ Reads eq (p.on E o) h σ a h' l ∧ Later h h' ∧ Reading E i σ A h' ∧ ∃ r, prxAt h' i = some r ∧ ∀ k ∈ ks, ∃ s, srcOf r.sources k = some s ∧ s ∈ l
  | .ret a, h, hR, _ => by
    obtain ⟨r, R, _⟩ := hR.rep
    exact ⟨[], a, h, [], .ret a, .ret rfl σ, .refl h, hR, r, R.rec_, fun _ h => by cases h⟩
  | .len k, h, hR, hC => by
    obtain ⟨r, R, hw⟩ := hR.rep
    obtain ⟨ls, l1, a1, a2, a3⟩ := len_read hB ho R
    obtain ⟨ks, a, h', l, b1, b2, b3, b4, r', b5, b6⟩ := run_path (k A.len) hR hC
    refine ⟨_, a, h', l1 ++ l, .len b1, .bind a2 b2, b3, b4, r', b5, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · obtain ⟨r2, c1, _, _, c2⟩ := b3.stays.prx i r R.rec_
      rw [b5] at c1; cases c1
      exact ⟨ls, c2 _ _ a1, List.mem_append_left _ (by rw [a3 hw]; exact List.mem_cons_self)⟩
    · obtain ⟨s, d1, d2⟩ := b6 q hq; exact ⟨s, d1, List.mem_append_right _ d2⟩
  | .has n k, h, hR, hC => by
    obtain ⟨r, R, hw⟩ := hR.rep
    obtain ⟨h1, l1, r1, a1, a2, a3, a4, a5, a6⟩ := has_read hB ho hR.ok R n
    obtain ⟨s, s1, rfl, s3⟩ := a6.resolve_right (fun h => by have := hR.rx; rw [h.1] at this; cases this)
    replace s1 := s1.seen
    have hR1 : Reading E i σ A h1 := ⟨a3, by rw [a2.run.rx]; exact hR.rx, _, a4, Watch.seen hR.ok R.rec_ hw a2 s1⟩
    obtain ⟨ks, a, h', l, b1, b2, b3, b4, r', b5, b6⟩ := run_path (k (A.el n).isSome) hR1 (Calls.later (p := k (A.el n).isSome) hC a2)
    refine ⟨_, a, h', l1 ++ l, .has b1, .bind a1 b2, a2.trans b3, b4, r', b5, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · obtain ⟨r2, c1, _, _, c2⟩ := b3.stays.prx i _ s1.rec_
      rw [b5] at c1; cases c1
      exact ⟨s, c2 _ _ s1.srcOf, List.mem_append_left _ (by rw [s3 hw]; exact List.mem_cons_self)⟩
    · obtain ⟨s, d1, d2⟩ := b6 q hq; exact ⟨s, d1, List.mem_append_right _ d2⟩
  | .get n k, h, hR, hC => by
    obtain ⟨r, R, hw⟩ := hR.rep
    obtain ⟨u, s, h1, l1, a1, a2, a3, s1, a4, s3, a6, _, _⟩ := get_read hB ho hR.ok R n
    replace s1 := s1.seen
    have hR1 : Reading E i σ A h1 := ⟨a3, by rw [a2.run.rx]; exact hR.rx, _, a4, Watch.seen hR.ok R.rec_ hw a2 s1⟩
    obtain ⟨ks, a, h', l, b1, b2, b3, b4, r', b5, b6⟩ := run_path (k u) hR1 (hC h1 u a2 a6)
    refine ⟨_, a, h', l1 ++ l, .get h1 u a6 b1, .bind a1 b2, a2.trans b3, b4, r', b5, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · obtain ⟨r2, c1, _, _, c2⟩ := b3.stays.prx i _ s1.rec_
      rw [b5] at c1; cases c1
      exact ⟨s, c2 _ _ s1.srcOf, List.mem_append_left _ (by rw [s3 hw]; exact List.mem_cons_self)⟩
    · obtain ⟨s, d1, d2⟩ := b6 q hq; exact ⟨s, d1, List.mem_append_right _ d2⟩
  | .call f k, h, hR, hC => by
    obtain ⟨y, h1, l1, a1, a2, a3⟩ := hC.1 h (.refl h) hR
    obtain ⟨ks, a, h', l, b1, b2, b3, b4, r', b5, b6⟩ := run_path (k y) a3 ((hC.2 y).later a2)
    exact ⟨ks, a, h', l1 ++ l, .call y b1, .bind a1 b2, a2.trans b3, b4, r', b5, fun q hq => by obtain ⟨s, d1, d2⟩ := b6 q hq; exact ⟨s, d1, List.mem_append_right _ d2⟩⟩

omit ho in
/-- A function of the element that reads a property of it (`(x) => x.k`), where the element is another state proxy whose property is a writable data property of its target or is absent. -/
theorem Calm.get {h0 : H P} {j : Nat} (hij : j ≠ i) {k : PKey}
    (hk : ∀ h, Later h0 h → Reading E i σ A h → ∃ r, prxAt h j = some r ∧ ((srcOf r.sources k).isSome = true ∨ tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true)) :
    Calm E eq i σ A h0 (vGet E (.prx j) k) := by
  intro h hl hR
  obtain ⟨r, R, hw⟩ := hR.rep
  obtain ⟨rj, h1, h2⟩ := hk h hl hR
  obtain ⟨s, h', l, a, b, c⟩ := get_reads (eq := eq) hB.laws hR.ok.fresh h1 h2
  have b' : Reads eq (vGet E (.prx j) k) h σ (decode (cur h' σ s)) h' l := by rw [vGet_eq (i := j) rfl]; exact b
  obtain ⟨hl', hk'⟩ := (Runs.of_reads b').later (vGet_fit hB _ _) hR.ok a.objs
  have hr' := a.others i r (Ne.symm hij) R.rec_
  exact ⟨_, h', l, b', hl', hk', by rw [hl'.run.rx]; exact hR.rx, r, R.other hR.ok hl' hr', Watch.later hR.ok R.rec_ hw hl'⟩

end calls

/-! ### The dependencies of an effect -/

/-- **The dependencies of a reaction that reads an array** (req state.array.non-mutating): the function of an effect performs any steps `m0`, and then a program that reads the array state proxy `o`, which was not created by this
  run and holds the contents `A` then. After the run the effect depends on the source of each key (`length` or an index) that the program reads on an ordinary array with these contents. -/
theorem depends (hB : Base E eq) {g : Graph (SV P)} (hv : g.variant = .spec) (hg : g.srcEquals = eq) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) {e i : Nat} {kd : RK} {α β : Type}
    {m0 : M P β} {p : RP P α} {o : XJ P} (ho : proxyOf E o = some i) {f : β → α → M P Unit} (hf : ∀ b a, Ev StaysAt (f b a)) (hge : g.eff e = react kd (M.bind m0 (fun b => M.bind (p.on E o) (f b))))
    {st : St (SV P)} {h h1 : H P} (hm : st.src.val cell = .mem h) {b : β} {σ1 : Nat → SV P} (h0 : Runs eq m0 (startRun kd h) st.src.val b h1 σ1) {A : Arr (XJ P)} (hR : Reading E i σ1 A h1)
    (hC : Calls E eq i σ1 A h1 p) : ∃ ks a, Path E A p ks a ∧ ∀ k ∈ ks, ∃ s, Reader (runEff g e st) e i (some k) s := by
  subst hg
  obtain ⟨A0, h0⟩ := h0
  obtain ⟨ks, a, h', l, b1, ⟨B, b2, b3, _⟩, _, _, r', b5, b6⟩ := run_path hB ho p hR hC
  refine ⟨ks, a, b1, fun k hq => ?_⟩
  obtain ⟨s, c1, c2⟩ := b6 k hq
  have hd := react_run_deps g hv e kd _ hge st h hm
  have hmem := runEff_mem hc hge hm
  rw [bind_ok h0, bind_ok b2] at hd hmem
  simp only [tracked_append, b3] at hd
  have hst : Stays h' (((f b a h').exec g.srcEquals σ1).1.mem) := Prg.All.exec g.srcEquals σ1 _ (hf b a h')
  obtain ⟨r2, d1, d2⟩ := srcAt_stays hst b5 (q := some k) c1
  exact ⟨s, by rw [hd]; exact Pkg04State06.mem_map_sigs (List.mem_append_right _ (List.mem_append_left _ c2)), _, r2, hmem, d1, d2⟩

/-- At the start of a run, an array state proxy that was created before is one that the run reads. -/
theorem Reading.start {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} {A : Arr (XJ P)} (hb : r.born ≤ h.run) (R : RepR E h σ i r A) (kd : RK) : Reading E i σ A (startRun kd h) :=
  ⟨hk.start kd, rfl, r, ⟨R.rec_, R.arr, R.tgt, R.len, R.small, R.els, R.wf, R.vals⟩, watch_start hb kd⟩

/-! ### The keys that the methods read -/

section keys
variable {A : Arr (XJ P)}

theorem Path.of_bind {α β : Type} : ∀ {p : RP P α} {q : α → RP P β} {ks : List PKey} {b : β}, Path E A (p.bind q) ks b → ∃ k1 k2 a, ks = k1 ++ k2 ∧ Path E A p k1 a ∧ Path E A (q a) k2 b
  | .ret a, _, ks, _, h => ⟨[], ks, a, rfl, .ret a, h⟩
  | .len k, _, _, _, h => by
    cases h with
    | len h => obtain ⟨k1, k2, a, e, h1, h2⟩ := Path.of_bind (p := k A.len) h; exact ⟨_ :: k1, k2, a, by rw [e]; rfl, .len h1, h2⟩
  | .has n k, _, _, _, h => by
    cases h with
    | has h => obtain ⟨k1, k2, a, e, h1, h2⟩ := Path.of_bind (p := k (A.el n).isSome) h; exact ⟨_ :: k1, k2, a, by rw [e]; rfl, .has h1, h2⟩
  | .get n k, _, _, _, h => by
    cases h with
    | get h' u hu h => obtain ⟨k1, k2, a, e, h1, h2⟩ := Path.of_bind (p := k u) h; exact ⟨_ :: k1, k2, a, by rw [e]; rfl, .get h' u hu h1, h2⟩
  | .call f k, _, _, _, h => by
    cases h with
    | call y h => obtain ⟨k1, k2, a, e, h1, h2⟩ := Path.of_bind (p := k y) h; exact ⟨k1, k2, a, e, .call y h1, h2⟩

/-- The keys that a program reads are those of the indices of a list. -/
def Exactly (ks : List PKey) (ns : List Nat) : Prop := ∀ k, k ∈ ks ↔ ∃ n ∈ ns, k = .idx n

theorem Exactly.nil : Exactly [] [] := fun _ => ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
theorem Exactly.cons {ks : List PKey} {ns : List Nat} (h : Exactly ks ns) (n : Nat) : Exactly (.idx n :: ks) (n :: ns) := fun k => by
  rw [List.mem_cons, h k]
  constructor
  · rintro (rfl | ⟨m, h1, h2⟩)
    · exact ⟨n, List.mem_cons_self, rfl⟩
    · exact ⟨m, List.mem_cons_of_mem _ h1, h2⟩
  · rintro ⟨m, h1, h2⟩
    rcases List.mem_cons.1 h1 with rfl | h1
    · exact .inl h2
    · exact .inr ⟨m, h1, h2⟩
theorem Exactly.twice {ks : List PKey} {ns : List Nat} {n : Nat} (h : Exactly (.idx n :: ks) ns) : Exactly (.idx n :: .idx n :: ks) ns := fun k => by
  rw [← h k]; simp

/-- After the program that read `k1`, the rest reads nothing. -/
theorem Path.rest {α β : Type} {p : RP P α} {f : α → β} {ks : List PKey} {b : β} (h : Path E A (p.bind (fun a => .ret (f a))) ks b) : ∃ a, Path E A p ks a := by
  obtain ⟨k1, k2, a, e, h1, h2⟩ := h.of_bind
  cases h2
  exact ⟨a, by rw [e, List.append_nil]; exact h1⟩

theorem map_keys (f : XJ P → M P (XJ P)) : ∀ (ns : List Nat) {ks : List PKey} {a : List (Option (XJ P))}, Path E A (mapGo f ns) ks a → Exactly ks ns
  | [], _, _, h => by cases h; exact .nil
  | n :: ns, _, _, h => by
    unfold mapGo at h
    cases h with
    | has h =>
      dsimp only at h
      split at h
      · cases h with
        | get h' u hu h => cases h with
          | call y h => obtain ⟨a, h⟩ := h.rest; exact ((map_keys f ns h).cons n).twice
      · obtain ⟨a, h⟩ := h.rest; exact (map_keys f ns h).cons n

theorem filter_keys (truthy : XJ P → Bool) (f : XJ P → M P (XJ P)) : ∀ (ns : List Nat) {ks : List PKey} {a : List (Option (XJ P))}, Path E A (filterGo truthy f ns) ks a → Exactly ks ns
  | [], _, _, h => by cases h; exact .nil
  | n :: ns, _, _, h => by
    unfold filterGo at h
    cases h with
    | has h =>
      dsimp only at h
      split at h
      · cases h with
        | get h' u hu h => cases h with
          | call y h => obtain ⟨a, h⟩ := h.rest; exact ((filter_keys truthy f ns h).cons n).twice
      · exact (filter_keys truthy f ns h).cons n

theorem slice_keys : ∀ (ns : List Nat) {ks : List PKey} {a : List (Option (XJ P))}, Path E A (sliceGo ns) ks a → Exactly ks ns
  | [], _, _, h => by cases h; exact .nil
  | n :: ns, _, _, h => by
    unfold sliceGo at h
    cases h with
    | has h =>
      dsimp only at h
      split at h
      · cases h with
        | get h' u hu h => obtain ⟨a, h⟩ := h.rest; exact ((slice_keys ns h).cons n).twice
      · obtain ⟨a, h⟩ := h.rest; exact (slice_keys ns h).cons n

theorem gather_keys : ∀ (ns : List Nat) {ks : List PKey} {a : List (XJ P)}, Path E A (gatherGo ns) ks a → Exactly ks ns
  | [], _, _, h => by cases h; exact .nil
  | n :: ns, _, _, h => by
    unfold gatherGo at h
    cases h with
    | get h' u hu h => obtain ⟨a, h⟩ := h.rest; exact (gather_keys ns h).cons n

/-- A search reads the indices up to the first element for which the test holds, or all of them. -/
theorem scan_keys (holes : Bool) (p : XJ P → Bool) : ∀ (ns : List Nat) {ks : List PKey} {a : Option Nat}, Path E A (scanGo holes p ns) ks a →
    match a with
    | none => Exactly ks ns
    | some m => ∃ n1 n2, ns = n1 ++ m :: n2 ∧ Exactly ks (n1 ++ [m]) ∧ ∃ h u, Img E.O h u ((A.el m).getD .undef) ∧ p u = true
  | [], _, _, h => by cases h; exact .nil
  | n :: ns, _, a, h => by
    have go : ∀ {ks a}, Path E A (scanGo holes p ns) ks a → match a with
        | none => Exactly (.idx n :: ks) (n :: ns)
        | some m => ∃ n1 n2, n :: ns = n1 ++ m :: n2 ∧ Exactly (.idx n :: ks) (n1 ++ [m]) ∧ ∃ h u, Img E.O h u ((A.el m).getD .undef) ∧ p u = true := by
      intro ks a h
      have := scan_keys holes p ns h
      cases a with
      | none => exact Exactly.cons this n
      | some m => obtain ⟨n1, n2, e, h1, h2⟩ := this; exact ⟨n :: n1, n2, by rw [e]; rfl, h1.cons n, h2⟩
    have hit : ∀ {ks a h' u}, Img E.O h' u ((A.el n).getD .undef) → Path E A (if p u then .ret (some n) else scanGo holes p ns) ks a → match a with
        | none => Exactly (.idx n :: ks) (n :: ns)
        | some m => ∃ n1 n2, n :: ns = n1 ++ m :: n2 ∧ Exactly (.idx n :: ks) (n1 ++ [m]) ∧ ∃ h u, Img E.O h u ((A.el m).getD .undef) ∧ p u = true := by
      intro ks a h' u hu h
      split at h
      · rename_i hp; cases h; exact ⟨[], ns, rfl, Exactly.nil.cons n, h', u, hu, hp⟩
      · exact go h
    unfold scanGo at h
    split at h
    · cases h with
      | get h' u hu h => exact hit hu h
    · cases h with
      | has h =>
        dsimp only at h
        split at h
        · cases h with
          | get h' u hu h =>
            have := hit hu h
            cases a with
            | none => exact this.twice
            | some m => obtain ⟨n1, n2, e, h1, h2⟩ := this; exact ⟨n1, n2, e, h1.twice, h2⟩
        · exact go h

/-- Iteration reads `length` and the indices below it, and nothing else. -/
theorem iter_keys : ∀ (fuel k : Nat), A.len ≤ k + fuel → ∀ {ks : List PKey} {a : List (XJ P)}, Path E A (iterGo fuel A.len k) ks a → ∀ q, q ∈ .length :: ks ↔ q = .length ∨ ∃ n, k ≤ n ∧ n < A.len ∧ q = .idx n
  | 0, k, hk, _, _, h, q => by
    cases h
    simp only [List.mem_singleton]
    exact ⟨.inl, fun h => h.elim id (fun ⟨n, h1, h2, _⟩ => by omega)⟩
  | fuel + 1, k, hk, _, _, h, q => by
    unfold iterGo at h
    split at h
    · rename_i hlt
      cases h with
      | get h' u hu h => cases h with
        | len h =>
          obtain ⟨a, h⟩ := h.rest
          have := iter_keys fuel (k + 1) (by omega) h q
          rw [List.mem_cons, List.mem_cons, this]
          constructor
          · rintro (h | h | h | ⟨n, h1, h2, h3⟩)
            · exact .inl h
            · exact .inr ⟨k, Nat.le_refl _, hlt, h⟩
            · exact .inl h
            · exact .inr ⟨n, by omega, h2, h3⟩
          · rintro (h | ⟨n, h1, h2, h3⟩)
            · exact .inl h
            · by_cases hn : n = k
              · subst hn; exact .inr (.inl h3)
              · exact .inr (.inr (.inr ⟨n, by omega, h2, h3⟩))
    · rename_i hlt
      cases h
      simp only [List.mem_singleton]
      exact ⟨.inl, fun h => h.elim id (fun ⟨n, h1, h2, _⟩ => by omega)⟩

/-- The keys that a method reads: `length`, and the indices of `ns`. -/
def ReadsAll (E : Env P) (A : Arr (XJ P)) {α : Type} (p : RP P α) (ns : List Nat) : Prop := ∀ ks a, Path E A p ks a → ∀ k, k ∈ ks ↔ k = .length ∨ ∃ n ∈ ns, k = .idx n

theorem ReadsAll.of_len {α : Type} {p : Nat → RP P α} {ns : List Nat} (h : ∀ ks a, Path E A (p A.len) ks a → Exactly ks ns) : ReadsAll E A (.len p) ns := by
  intro ks a hp k
  cases hp with
  | len hp => rw [List.mem_cons, h _ _ hp k]

/-- **`map`** (and `forEach` and `reduce`, which read the same), **`filter`, `slice`, `join`** (and `toReversed`, `toSorted`) **and iteration** (`for...of`, spread) read `length` and every index below it, `slice` those
  between its bounds, and nothing else. -/
theorem methods_read (f : XJ P → M P (XJ P)) (truthy : XJ P → Bool) (start : Int) (fin : Option Int) :
    ReadsAll E A (mapR f) (List.range A.len) ∧ ReadsAll E A (filterR truthy f) (List.range A.len) ∧ ReadsAll E A gatherR (List.range A.len) ∧ ReadsAll E A iterR (List.range A.len) ∧
      ReadsAll E A (sliceR start fin) (List.range' (rel A.len start) (relEnd A.len fin - rel A.len start)) := by
  refine ⟨.of_len (fun _ _ => map_keys f _), .of_len (fun _ _ => filter_keys truthy f _), .of_len (fun _ _ => gather_keys _), ?_, .of_len (fun _ _ => slice_keys _)⟩
  intro ks a hp k
  cases hp with
  | len hp => rw [iter_keys A.len 0 (by omega) hp k]; simp

/-- The numbers of an interval up to one of them. -/
theorem range_split : ∀ (n1 : List Nat) {s c m : Nat} {n2 : List Nat}, List.range' s c = n1 ++ m :: n2 → (∀ n, n ∈ n1 ++ [m] ↔ s ≤ n ∧ n ≤ m) ∧ s ≤ m ∧ m < s + c
  | [], s, 0, _, _, h => by cases h
  | [], s, c + 1, m, _, h => by
    rw [List.range'_succ] at h; cases h
    exact ⟨fun n => by simp only [List.nil_append, List.mem_singleton]; omega, Nat.le_refl _, by omega⟩
  | a :: n1, s, 0, _, _, h => by cases h
  | a :: n1, s, c + 1, m, _, h => by
    rw [List.range'_succ, List.cons_append] at h
    injection h with h1 h2
    obtain ⟨h3, h4, h5⟩ := range_split n1 h2
    refine ⟨fun n => ?_, by omega, by omega⟩
    rw [List.cons_append, List.mem_cons, h3 n]; omega

/-- The numbers of an interval from one of them on. -/
theorem range_tail : ∀ (n1 : List Nat) {s c m : Nat} {n2 : List Nat}, List.range' s c = n1 ++ m :: n2 → ∀ n, n ∈ m :: n2 ↔ m ≤ n ∧ n < s + c
  | [], s, c, m, n2, h => fun n => by
    have h' : List.range' s c = m :: n2 := h
    cases c with
    | zero => cases h'
    | succ c =>
      rw [← h', List.mem_range'_1]
      rw [List.range'_succ] at h'; cases h'; exact Iff.rfl
  | a :: n1, s, 0, _, _, h => by cases h
  | a :: n1, s, c + 1, m, _, h => fun n => by
    rw [List.range'_succ, List.cons_append] at h
    injection h with h1 h2
    rw [range_tail n1 h2 n]; omega

/-- **`includes` and `indexOf`, and the searches with a function without effects,** read `length` and the indices from the start up to the first element that they look for, or up to the end. -/
theorem search_reads (holes : Bool) (p : XJ P → Bool) (start : Int) {ks : List PKey} {a : Option Nat} (hp : Path E A (scanR holes p start) ks a) (k : PKey) :
    k ∈ ks ↔ k = .length ∨ ∃ n, rel A.len start ≤ n ∧ n < A.len ∧ (∀ m, a = some m → n ≤ m) ∧ k = .idx n := by
  cases hp with
  | len hp =>
    have h := scan_keys holes p _ hp
    rw [List.mem_cons]
    cases a with
    | none =>
      rw [h k]
      refine or_congr Iff.rfl ⟨fun ⟨n, h1, h2⟩ => ?_, fun ⟨n, h1, h2, _, h3⟩ => ⟨n, ?_, h3⟩⟩
      · rw [List.mem_range'_1] at h1; exact ⟨n, h1.1, by omega, fun _ h => (by cases h), h2⟩
      · rw [List.mem_range'_1]; omega
    | some m =>
      obtain ⟨n1, n2, e, h1, _⟩ := h
      rw [h1 k]
      have key : ∀ n, n ∈ n1 ++ [m] ↔ rel A.len start ≤ n ∧ n < A.len ∧ n ≤ m := by
        obtain ⟨h2, h3, h4⟩ := range_split n1 e
        intro n; rw [h2]; omega
      refine or_congr Iff.rfl ⟨fun ⟨n, h3, h4⟩ => ?_, fun ⟨n, h3, h4, h5, h6⟩ => ⟨n, (key n).2 ⟨h3, h4, h5 m rfl⟩, h6⟩⟩
      obtain ⟨a1, a2, a3⟩ := (key n).1 h3
      exact ⟨n, a1, a2, fun _ h => (by cases h; exact a3), h4⟩

/-- A search with a function reads the indices in its order up to the one where the function gives what it looks for, or all of them. -/
theorem find_keys (holes : Bool) (stop : XJ P → Bool) (f : XJ P → M P (XJ P)) : ∀ (ns : List Nat) {ks : List PKey} {a : Option Nat}, Path E A (findGo holes stop f ns) ks a →
    match a with
    | none => Exactly ks ns
    | some m => ∃ n1 n2, ns = n1 ++ m :: n2 ∧ Exactly ks (n1 ++ [m])
  | [], _, _, h => by cases h; exact .nil
  | n :: ns, _, a, h => by
    have go : ∀ {ks a}, Path E A (findGo holes stop f ns) ks a → match a with
        | none => Exactly (.idx n :: ks) (n :: ns)
        | some m => ∃ n1 n2, n :: ns = n1 ++ m :: n2 ∧ Exactly (.idx n :: ks) (n1 ++ [m]) := by
      intro ks a h
      have := find_keys holes stop f ns h
      cases a with
      | none => exact Exactly.cons this n
      | some m => obtain ⟨n1, n2, e, h1⟩ := this; exact ⟨n :: n1, n2, by rw [e]; rfl, h1.cons n⟩
    have hit : ∀ {ks a u}, Path E A (.call (f u) (fun y => if stop y then .ret (some n) else findGo holes stop f ns)) ks a → match a with
        | none => Exactly (.idx n :: ks) (n :: ns)
        | some m => ∃ n1 n2, n :: ns = n1 ++ m :: n2 ∧ Exactly (.idx n :: ks) (n1 ++ [m]) := by
      intro ks a u h
      cases h with
      | call y h =>
        dsimp only at h
        split at h
        · cases h; exact ⟨[], ns, rfl, Exactly.nil.cons n⟩
        · exact go h
    unfold findGo at h
    split at h
    · cases h with
      | get h' u hu h => exact hit h
    · cases h with
      | has h =>
        dsimp only at h
        split at h
        · cases h with
          | get h' u hu h =>
            have := hit h
            cases a with
            | none => exact this.twice
            | some m => obtain ⟨n1, n2, e, h1⟩ := this; exact ⟨n1, n2, e, h1.twice⟩
        · exact go h

/-- **`find`, `findIndex`, `some` and `every`, and `findLast`, `findLastIndex` and `lastIndexOf` from the end**, with any function: they read `length` and the indices that they visit up to the one where they stop, or
  all of them. -/
theorem find_reads (holes last : Bool) (stop : XJ P → Bool) (f : XJ P → M P (XJ P)) {ks : List PKey} {a : Option Nat} (hp : Path E A (findR holes last stop f) ks a) (k : PKey) :
    k ∈ ks ↔ k = .length ∨ ∃ n, n < A.len ∧ (∀ m, a = some m → if last then m ≤ n else n ≤ m) ∧ k = .idx n := by
  cases hp with
  | len hp =>
    have h := find_keys holes stop f _ hp
    rw [List.mem_cons]
    refine or_congr Iff.rfl ?_
    cases a with
    | none =>
      rw [h k]
      refine exists_congr (fun n => ?_)
      have : n ∈ visits last A.len ↔ n < A.len := by unfold visits; split <;> simp
      rw [this]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ h => (by cases h), h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    | some m =>
      obtain ⟨n1, n2, e, h1⟩ := h
      rw [h1 k]
      refine exists_congr (fun n => ?_)
      have : n ∈ n1 ++ [m] ↔ n < A.len ∧ if last then m ≤ n else n ≤ m := by
        cases last with
        | false =>
          simp only [visits, Bool.false_eq_true, ite_false, List.range_eq_range'] at e ⊢
          obtain ⟨h2, h3, h4⟩ := range_split n1 e
          rw [h2]; omega
        | true =>
          simp only [visits, ite_true, List.range_eq_range'] at e ⊢
          have e' : List.range' 0 A.len = n2.reverse ++ m :: n1.reverse := by
            have := congrArg List.reverse e
            simpa using this
          obtain ⟨h2, h3, h4⟩ := range_split n2.reverse e'
          have h5 : n ∈ n1 ++ [m] ↔ n ∈ m :: n1.reverse := by simp [or_comm]
          have h6 := range_tail n2.reverse e' n
          rw [h5, h6]; omega
      rw [this]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun _ h => (by cases h; exact h2), h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2 m rfl⟩, h3⟩⟩

/-- **`at(i)`** reads `length` and the one index, if it is in range. -/
theorem at_reads (j : Int) {ks : List PKey} {a : XJ P} (hp : Path E A (atR j) ks a) (k : PKey) :
    k ∈ ks ↔ k = .length ∨ ∃ n : Nat, n < A.len ∧ (n : Int) = (if j < 0 then A.len + j else j) ∧ k = .idx n := by
  cases hp with
  | len hp =>
    rw [List.mem_cons]
    refine or_congr Iff.rfl ?_
    dsimp only at hp
    generalize (if j < 0 then (A.len : Int) + j else j) = x at hp ⊢
    split at hp
    · rename_i h
      cases hp
      exact ⟨fun h => (by cases h), fun ⟨n, h1, h2, _⟩ => by rw [← h2] at h; omega⟩
    · rename_i h
      cases hp with
      | get h' u hu hp =>
        cases hp
        rw [List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨_, by omega, by omega, rfl⟩
        · rintro ⟨n, h1, h2, rfl⟩; congr 1; omega

end keys

/-! ### The functions given to the methods -/

section fns
variable {i : Nat} {σ : Nat → SV P} {A : Arr (XJ P)}

theorem map_calls {f : XJ P → M P (XJ P)} : ∀ (ns : List Nat) {h0 : H P}, (∀ h1 n u v, n ∈ ns → Later h0 h1 → A.el n = some v → Img E.O h1 u v → Calm E eq i σ A h1 (f u)) → Calls E eq i σ A h0 (mapGo f ns)
  | [], _, _ => trivial
  | n :: ns, h0, hf => by
    have rest : ∀ {h1} {g : List (Option (XJ P)) → List (Option (XJ P))}, Later h0 h1 → Calls E eq i σ A h1 ((mapGo f ns).bind (fun r => .ret (g r))) := fun hl =>
      Calls.bind (map_calls ns (fun h1 m u v hm hl' => hf h1 m u v (List.mem_cons_of_mem _ hm) (hl.trans hl'))) (fun _ _ _ => trivial)
    unfold mapGo
    show Calls E eq i σ A h0 (if (A.el n).isSome then _ else _)
    cases hv : A.el n with
    | none => exact rest (.refl h0)
    | some v => exact fun h1 u hl hu => ⟨hf h1 n u v List.mem_cons_self hl hv (by rw [hv] at hu; exact hu), fun y => rest hl⟩

theorem filter_calls {truthy : XJ P → Bool} {f : XJ P → M P (XJ P)} : ∀ (ns : List Nat) {h0 : H P}, (∀ h1 n u v, n ∈ ns → Later h0 h1 → A.el n = some v → Img E.O h1 u v → Calm E eq i σ A h1 (f u)) →
    Calls E eq i σ A h0 (filterGo truthy f ns)
  | [], _, _ => trivial
  | n :: ns, h0, hf => by
    have rest : ∀ {h1}, Later h0 h1 → Calls E eq i σ A h1 (filterGo truthy f ns) := fun hl => filter_calls ns (fun h1 m u v hm hl' => hf h1 m u v (List.mem_cons_of_mem _ hm) (hl.trans hl'))
    unfold filterGo
    show Calls E eq i σ A h0 (if (A.el n).isSome then _ else _)
    cases hv : A.el n with
    | none => exact rest (.refl h0)
    | some v => exact fun h1 u hl hu => ⟨hf h1 n u v List.mem_cons_self hl hv (by rw [hv] at hu; exact hu), fun y => Calls.bind (rest hl) (fun _ _ _ => trivial)⟩

theorem find_calls {holes : Bool} {stop : XJ P → Bool} {f : XJ P → M P (XJ P)} : ∀ (ns : List Nat) {h0 : H P}, (∀ h1 n u, n ∈ ns → Later h0 h1 → Img E.O h1 u ((A.el n).getD .undef) → Calm E eq i σ A h1 (f u)) →
    Calls E eq i σ A h0 (findGo holes stop f ns)
  | [], _, _ => trivial
  | n :: ns, h0, hf => by
    have rest : ∀ {h1}, Later h0 h1 → Calls E eq i σ A h1 (findGo holes stop f ns) := fun hl => find_calls ns (fun h1 m u hm hl' => hf h1 m u (List.mem_cons_of_mem _ hm) (hl.trans hl'))
    have hit : ∀ h1 u, Later h0 h1 → Img E.O h1 u ((A.el n).getD .undef) → Calls E eq i σ A h1 (.call (f u) (fun y => if stop y then .ret (some n) else findGo holes stop f ns)) := fun h1 u hl hu =>
      ⟨hf h1 n u List.mem_cons_self hl hu, fun y => by
        show Calls E eq i σ A h1 (if stop y then _ else _)
        split
        · trivial
        · exact rest hl⟩
    unfold findGo
    split
    · exact hit
    · show Calls E eq i σ A h0 (if (A.el n).isSome then _ else _)
      split
      · exact hit
      · exact rest (.refl h0)

theorem slice_calls : ∀ (ns : List Nat) (h0 : H P), Calls E eq i σ A h0 (sliceGo ns)
  | [], _ => trivial
  | n :: ns, h0 => by
    unfold sliceGo
    show Calls E eq i σ A h0 (if (A.el n).isSome then _ else _)
    split
    · exact fun h1 u _ _ => Calls.bind (slice_calls ns h1) (fun _ _ _ => trivial)
    · exact Calls.bind (slice_calls ns h0) (fun _ _ _ => trivial)

theorem gather_calls : ∀ (ns : List Nat) (h0 : H P), Calls E eq i σ A h0 (gatherGo ns)
  | [], _ => trivial
  | n :: ns, h0 => fun h1 u _ _ => Calls.bind (gather_calls ns h1) (fun _ _ _ => trivial)

theorem scan_calls (holes : Bool) (p : XJ P → Bool) : ∀ (ns : List Nat) (h0 : H P), Calls E eq i σ A h0 (scanGo holes p ns)
  | [], _ => trivial
  | n :: ns, h0 => by
    have hit : ∀ h1 u, Calls E eq i σ A h1 (if p u then .ret (some n) else scanGo holes p ns) := by
      intro h1 u; split
      · exact trivial
      · exact scan_calls holes p ns h1
    unfold scanGo
    split
    · exact fun h1 u _ _ => hit h1 u
    · show Calls E eq i σ A h0 (if (A.el n).isSome then _ else _)
      split
      · exact fun h1 u _ _ => hit h1 u
      · exact scan_calls holes p ns h0

theorem iter_calls : ∀ (fuel n k : Nat) (h0 : H P), Calls E eq i σ A h0 (iterGo fuel n k)
  | 0, _, _, _ => trivial
  | fuel + 1, n, k, h0 => by
    unfold iterGo
    split
    · exact fun h1 u _ _ => Calls.bind (iter_calls fuel A.len (k + 1) h1) (fun _ _ _ => trivial)
    · trivial

theorem at_calls (j : Int) (h0 : H P) : Calls E eq i σ A h0 (atR j) := by
  show Calls E eq i σ A h0 (if (if j < 0 then (A.len : Int) + j else j) < 0 ∨ (A.len : Int) ≤ (if j < 0 then (A.len : Int) + j else j) then _ else _)
  generalize (if j < 0 then (A.len : Int) + j else j) = x
  split
  · trivial
  · exact fun _ _ _ _ => trivial

end fns

end SvelteReactivity.Pkg04State09
