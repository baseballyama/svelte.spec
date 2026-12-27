/-
  Annex D.1, package 10-template-tags-14: what a debug tag logs when it is instantiated (req debug.log, req debug.log.uncloneable).

  * `Logged`: the arguments are evaluated and copied in order: for each its value and the copy of it.
  * `build`, `build_names`, `build_keys`: the object that `console.log` receives.
  * `mount_logs`: one call of `console.log` when the fragment is instantiated, with such an object, whose values are snapshots.
  * `uncloneable_logged`, `clonable_logged`, `production_silent`: the warning `state_snapshot_uncloneable`, and the property that keeps the value.

  Clause references: sec-renderdebugtag, sec-state-snapshot, sec-snapshot, sec-snapshot-clone, sec-createeffect.
-/
import SvelteReactivity.Pkg10TemplateTags14Flush

namespace SvelteReactivity.Pkg10TemplateTags14

open SvelteReactivity SvelteReactivity.Pkg04State11
open SvelteReactivity.StateExt hiding CSt
open SvelteReactivity.Pkg04State06 (Ev Stays StaysAt EnvStays SrcInv SrcAt EnvSrc prm_src)
open SvelteReactivity.Pkg06Props08 (CV seen lenJ changes)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {C : Ctx P} {md : Mode} {eq : Nat → SV P → SV P → Bool}

/-! ### The object -/

/-- The properties after CreateDataProperty for each argument with the copy of its value (step 1.b of sec-renderdebugtag). -/
def build : List (PKey × XJ P) → List (Arg P) → List (XJ P × XJ P) → List (PKey × XJ P)
  | ps, a :: as, q :: l => build (put ps (.str a.name) q.2) as l
  | ps, _, _ => ps

theorem put_keys (ps : List (PKey × XJ P)) (k : PKey) (v : XJ P) :
    (put ps k v).map (·.1) = if k ∈ ps.map (·.1) then ps.map (·.1) else ps.map (·.1) ++ [k] := by
  have h : ps.any (fun q => decide (q.1 = k)) = decide (k ∈ ps.map (·.1)) := by
    rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, decide_eq_true_eq, List.mem_map]
  unfold put
  rw [h]
  by_cases hk : k ∈ ps.map (·.1)
  · simp only [hk, decide_true, ite_true, List.map_map]
    refine List.map_congr_left (fun q _ => ?_)
    simp only [Function.comp]
    split
    · rename_i e; exact e.symm
    · rfl
  · simp only [hk, decide_false, Bool.false_eq_true, ite_false, List.map_append, List.map_cons, List.map_nil]

theorem put_new {ps : List (PKey × XJ P)} {k : PKey} (h : k ∉ ps.map (·.1)) (v : XJ P) : put ps k v = ps ++ [(k, v)] := by
  have : ps.any (fun q => decide (q.1 = k)) = false := by
    rw [List.any_eq_false]; intro q hq e
    exact h (List.mem_map.2 ⟨q, hq, by simpa using e⟩)
  simp [put, this]

/-- **One property for each argument, in order, named after it** (req debug.log): the names of the arguments are different from each other. -/
theorem build_names : ∀ (as : List (Arg P)) (l : List (XJ P × XJ P)) (ps : List (PKey × XJ P)), l.length = as.length → (as.map (·.name)).Nodup →
    (∀ a ∈ as, PKey.str a.name ∉ ps.map (·.1)) → build ps as l = ps ++ (as.zip l).map (fun q => (PKey.str q.1.name, q.2.2))
  | [], l, ps, _, _, _ => by simp [build]
  | a :: as, [], ps, h, _, _ => by cases h
  | a :: as, q :: l, ps, h, hn, hp => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    rw [build, put_new (hp a (.head _)), build_names as l _ (Nat.succ.inj h) h2]
    · simp
    · intro b hb hm
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hp b (.tail _ hb) hm
      · have e : b.name = a.name := PKey.str.inj hm
        exact h1 (List.mem_map.2 ⟨b, hb, e⟩)

/-- An argument that is given twice has one property, at its first place: no key is there twice, and the keys are the names. -/
theorem build_keys : ∀ (as : List (Arg P)) (l : List (XJ P × XJ P)) (ps : List (PKey × XJ P)), l.length = as.length → (ps.map (·.1)).Nodup →
    ((build ps as l).map (·.1)).Nodup ∧ ∀ k, k ∈ (build ps as l).map (·.1) ↔ k ∈ ps.map (·.1) ∨ ∃ a ∈ as, k = .str a.name
  | [], l, ps, _, hn => ⟨by simpa [build] using hn, by simp [build]⟩
  | a :: as, [], ps, h, _ => by cases h
  | a :: as, q :: l, ps, h, hn => by
    have h1 : ((put ps (.str a.name) q.2).map (·.1)).Nodup := by
      rw [put_keys]
      split
      · exact hn
      · rename_i hk
        exact List.nodup_append.2 ⟨hn, by simp, fun x hx y hy e => hk (by rw [List.mem_singleton.1 hy] at e; exact e ▸ hx)⟩
    obtain ⟨h2, h3⟩ := build_keys as l _ (Nat.succ.inj h) h1
    refine ⟨h2, fun k => (h3 k).trans ?_⟩
    rw [put_keys]
    constructor
    · rintro (h4 | ⟨b, h4, h5⟩)
      · split at h4
        · exact .inl h4
        · rcases List.mem_append.1 h4 with h4 | h4
          · exact .inl h4
          · exact .inr ⟨a, .head _, List.mem_singleton.1 h4⟩
      · exact .inr ⟨b, .tail _ h4, h5⟩
    · rintro (h4 | ⟨b, h4, h5⟩)
      · left; split
        · exact h4
        · exact List.mem_append_left _ h4
      · rcases List.mem_cons.1 h4 with rfl | h4
        · left; split
          · rename_i hk; rw [h5]; exact hk
          · rw [h5]; exact List.mem_append_right _ (.head _)
        · exact .inr ⟨b, h4, h5⟩

/-! ### The evaluation of the arguments -/

/-- **The arguments are evaluated and copied in order** (step 1.b of sec-renderdebugtag): `l` has for each argument the value that its evaluation gave and the
  copy that `$state.snapshot` gave of this value; the operations on signals are `B`. -/
inductive Logged (C : Ctx P) (md : Mode) (eq : Nat → SV P → SV P → Bool) : Cf P → List (Arg P) → List (XJ P × XJ P) → Acts P → Cf P → Prop
  | nil (s : Cf P) : Logged C md eq s [] [] [] s
  | cons {s s1 s2 s' : Cf P} {a : Arg P} {as : List (Arg P)} {v w : XJ P} {l : List (XJ P × XJ P)} {B1 B2 B3 : Acts P} : Run eq a.read s v B1 s1 → Run eq (copyOf C md v) s1 w B2 s2 →
      Logged C md eq s2 as l B3 s' → Logged C md eq s (a :: as) ((v, w) :: l) (B1 ++ (B2 ++ B3)) s'

theorem Logged.length {s s' : Cf P} {as : List (Arg P)} {l : List (XJ P × XJ P)} {B : Acts P} (h : Logged C md eq s as l B s') : l.length = as.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

/-- What `collect` does when no exception is thrown. -/
theorem collect_run : ∀ {as : List (Arg P)} {ps ps' : List (PKey × XJ P)} {s s' : Cf P} {B : Acts P}, Run eq (collect C md as ps) s ps' B s' →
    ∃ l, Logged C md eq s as l B s' ∧ ps' = build ps as l
  | [], ps, ps', s, s', B, h => by
    obtain ⟨rfl, rfl, rfl⟩ := Run.ret h
    exact ⟨[], .nil _, rfl⟩
  | a :: as, ps, ps', s, s', B, h => by
    obtain ⟨v, B1, s1, B', r1, g1, rfl⟩ := Run.bind (m := a.read) h
    obtain ⟨w, B2, s2, B3, r2, g2, rfl⟩ := Run.bind (m := copyOf C md v) g1
    obtain ⟨l, h1, h2⟩ := collect_run g2
    exact ⟨(v, w) :: l, .cons r1 r2 h1, h2⟩

/-- The memory in which the copy is made: in legacy mode its reads are untracked. -/
def enter (md : Mode) (h : H P) : H P := match md with | .runes => h | .legacy => { h with untrack := true }

/-- The memory after the copy, which was made in the memory `h1`; `h` is the memory before it. -/
def leave (md : Mode) (h h1 : H P) : H P := match md with | .runes => h1 | .legacy => { h1 with untrack := h.untrack }

/-- **Each logged value is a snapshot of the value of the argument** (req debug.log, sec-state-snapshot): the run of the copy is that of `$state.snapshot`, which `Taken`
  describes for every value (`Pkg04State11Taken.lean`): copies of arrays and plain objects at any depth, new Maps, Sets and Dates, and so on. -/
theorem copy_taken {v w : XJ P} {s s' : Cf P} {B : Acts P} (h : Run eq (copyOf C md v) s w B s') :
    ∃ W c s1, Taken C eq C.E.dev v ⟨enter md s.h, s.σ⟩ w B s1 W c ∧ Run eq (snapshotCall C [] v) ⟨enter md s.h, s.σ⟩ w B s1 ∧ s'.σ = s1.σ ∧ s'.h = leave md s.h s1.h := by
  have hw : ∀ {s : Cf P} {s1 : Cf P}, Run eq (snapshotCall C [] v) s w B s1 → ∃ W c, Taken C eq C.E.dev v s w B s1 W c := fun {s s1} h => by
    have : Run eq (snapshot C C.E.dev v) s w B s1 := by simpa [snapshotCall] using h
    exact snapshot_taken C eq this
  cases md with
  | runes =>
    obtain ⟨W, c, T⟩ := hw (s := s) h
    exact ⟨W, c, s', T, h, rfl, rfl⟩
  | legacy =>
    have h0 : ((untrack (snapshotCall C [] v) s.h)).exec eq s.σ = (.ok w s'.h, B, s'.σ) := h
    unfold untrack at h0
    rw [Prg.exec_bind] at h0
    generalize hq : (snapshotCall C [] v { s.h with untrack := true }).exec eq s.σ = q at h0
    obtain ⟨res, B1, σ1⟩ := q
    cases res with
    | err e h1 => simp [Prg.exec] at h0
    | ok a h1 =>
      simp only [Prg.exec, List.append_nil, Prod.mk.injEq, Res.ok.injEq] at h0
      obtain ⟨⟨rfl, h2⟩, rfl, h3⟩ := h0
      obtain ⟨W, c, T⟩ := hw (s := ⟨{ s.h with untrack := true }, s.σ⟩) (s1 := ⟨h1, σ1⟩) hq
      exact ⟨W, c, ⟨h1, σ1⟩, T, hq, h3.symm, h2.symm⟩

/-- What a run of the effect of a debug tag leaves, when no exception is thrown. -/
theorem runTag_ok {i : Nat} {t : Tag P} {s : S P} (h : (runTag C md i t s).1 = none) (hi : i < s.tags.length) :
    ∃ en B σ', en.tag = i ∧ Run (eqOf C.E.O md) (collect C md t.args []) ⟨startRun .effect s.h, s.σ⟩ en.obj B ⟨en.mem, σ'⟩ ∧ (runTag C md i t s).2.log = s.log ++ [en] ∧
      (runTag C md i t s).2.h = endRun en.mem ∧ (runTag C md i t s).2.tags.length = s.tags.length ∧
      ∃ se, (runTag C md i t s).2.tags[i]? = some { t with rcd := ⟨Prg.Act.tracked B, se, false⟩ } := by
  unfold runTag at h ⊢
  dsimp only at h ⊢
  generalize hr : (collect C md t.args [] (startRun .effect s.h)).exec (eqOf C.E.O md) s.σ = r at h ⊢
  obtain ⟨res, B, σ'⟩ := r
  cases res with
  | err e h' => cases h
  | ok ps h' =>
    refine ⟨⟨i, ps, h'⟩, B, σ', rfl, hr, rfl, rfl, by simp [S.after, lset_length], S.cur (S.after C.E s (endRun h') σ' (changes (eqOf C.E.O md) s.σ (collect C md t.args [] (startRun .effect s.h)))), ?_⟩
    show (lset _ i _)[i]? = _
    rw [lset_at, ite_eq_left ⟨rfl, by simp [S.after, hi]⟩]
    rfl

/-- **When the fragment that contains a debug tag is instantiated, the client calls `console.log` once, with an object that has one property for each argument** (req debug.log).
  The state `s`, the values of the arguments and the program are arbitrary; `h`: no evaluation throws. The console gets one entry `en` more. Its object is made from `l`, which has
  for each argument, in order, its value `v` and the copy `w`: the property is named after the argument, its value is `w`, and `w` is what `$state.snapshot(v)` returns
  (`Taken`), taken at that moment. Without arguments the object is empty. -/
theorem mount_logs {args : List (Arg P)} {s : S P} (h : (mount C md args s).1 = none) :
    ∃ en l B σ', (mount C md args s).2.log = s.log ++ [en] ∧ Logged C md (eqOf C.E.O md) ⟨startRun .effect s.h, s.σ⟩ args l B ⟨en.mem, σ'⟩ ∧
      ((args.map (·.name)).Nodup → en.obj = (args.zip l).map (fun q => (PKey.str q.1.name, q.2.2))) ∧
      ((en.obj.map (·.1)).Nodup ∧ ∀ k, k ∈ en.obj.map (·.1) ↔ ∃ a ∈ args, k = .str a.name) ∧ (args = [] → en.obj = []) := by
  unfold mount at h ⊢
  dsimp only at h ⊢
  generalize hq : runTag C md s.tags.length ⟨args, true, ⟨[], s.cur, true⟩⟩ { s with tags := s.tags ++ [⟨args, true, ⟨[], s.cur, true⟩⟩] } = q at h ⊢
  obtain ⟨x, s'⟩ := q
  cases x with
  | some e => cases h
  | none =>
    obtain ⟨en, B, σ', _, h1, h2, _⟩ := runTag_ok (by rw [hq]) (by simp)
    rw [hq] at h2
    obtain ⟨l, h3, h4⟩ := collect_run h1
    refine ⟨en, l, B, σ', h2, h3, fun hn => ?_, ?_, fun e => ?_⟩
    · rw [h4]; simpa using build_names args l [] h3.length hn (by simp)
    · rw [h4]; simpa using build_keys args l [] h3.length (by simp)
    · rw [h4, e]; simp [build]

/-- The effect of a debug tag that was just instantiated is not due, so the next flush does not log again: `console.log` is called once (req debug.log). -/
theorem mount_once {args : List (Arg P)} {s : S P} (h : (mount C md args s).1 = none) (hd : DerOk s) (hR : Reads C.E args) (n : Nat) (hR' : ReadsAll C s) (hq : ∀ j, s.due C.E j = false)
    (hf : (flush C md (n + 1) (mount C md args s).2).1 = none) : (flush C md (n + 1) (mount C md args s).2).2.log = (mount C md args s).2.log := by
  let t : Tag P := ⟨args, true, ⟨[], s.cur, true⟩⟩
  let s0 : S P := { s with tags := s.tags ++ [t] }
  have ht : s0.tags[s.tags.length]? = some t := by simp [s0]
  have hm : (mount C md args s).2 = (runTag C md s.tags.length t s0).2 := by
    unfold mount at h ⊢
    dsimp only at h ⊢
    generalize hq : runTag C md s.tags.length ⟨args, true, ⟨[], s.cur, true⟩⟩ { s with tags := s.tags ++ [⟨args, true, ⟨[], s.cur, true⟩⟩] } = q at h ⊢
    obtain ⟨x, s'⟩ := q
    cases x with
    | some e => cases h
    | none => rfl
  have hd0 : DerOk s0 := hd
  have hR0 : ReadsAll C s0 := fun i t' hi hl => by
    rcases Nat.lt_or_ge i s.tags.length with hlt | hge
    · exact hR' i t' (by rw [← hi]; exact (List.getElem?_append_left hlt).symm) hl
    · have : t' = t := by
        have h1 : (s.tags ++ [t])[i]? = some t' := hi
        rw [List.getElem?_append_right hge] at h1
        exact List.mem_singleton.1 (List.mem_of_getElem? h1)
      rw [this]; exact hR
  obtain ⟨a, b, _⟩ := runTag_reads (C := C) (md := md) hd0 ht hR
  rw [hm] at hf ⊢
  obtain ⟨_, _, L, h1, h2⟩ := flush_reads (C := C) (md := md) n (a.derOk hd0) (a.readsAll hR0) hf
  have hnone : ∀ j, (runTag C md s.tags.length t s0).2.due C.E j = false := fun j => by
    rw [b]
    by_cases hj : j = s.tags.length
    · simp [hj]
    · rw [ite_eq_right hj]
      cases hx : s0.due C.E j with
      | false => rfl
      | true =>
        have hlt : j < s.tags.length := by have := due_lt hx; simp [s0] at this; omega
        have h3 : s0.due C.E j = s.due C.E j := by
          simp only [S.due, s0, List.getElem?_append_left hlt]
          rfl
        rw [h3, hq j] at hx; cases hx
  have hL : L = [] := by
    have := h2.tags
    rw [List.filter_eq_nil_iff.2 (fun j _ => by simp [hnone j])] at this
    exact List.map_eq_nil_iff.1 this
  rw [h1, hL, List.append_nil]

/-! ### Values that cannot be cloned -/

theorem mute_untrack {α : Type} {m : M P α} (hm : Ev MuteAt m) : Ev MuteAt (untrack m) := fun h =>
  Prg.All.bind (Q := fun r : Res P α => r.mem.warns = h.warns) (fun r hr => by cases r <;> exact hr) _ (hm { h with untrack := true })

/-- The warnings of the copies of the arguments: for each argument the warnings that its copy emits. -/
theorem Logged.warns (hM : Mute C.E) {s s' : Cf P} {as : List (Arg P)} {l : List (XJ P × XJ P)} {B : Acts P} (h : Logged C md eq s as l B s') (ha : ∀ a ∈ as, Ev MuteAt a.read) :
    ∃ Ls : List (List String), Ls.length = as.length ∧ s'.h.warns = s.h.warns ++ Ls.flatten ∧ ∀ (j : Nat) v w, l[j]? = some (v, w) →
      ∃ W c s1 s2 B', Taken C eq C.E.dev v s1 w B' s2 W c ∧ Ls[j]? = some (if C.E.dev = true ∧ W.st.unc ≠ [] then [uncloneable] else []) := by
  induction h with
  | nil s => exact ⟨[], rfl, by simp, fun j v w h => by simp at h⟩
  | @cons s s1 s2 s' a as v w l B1 B2 B3 r1 r2 _ ih =>
    obtain ⟨Ls, h1, h2, h3⟩ := ih (fun b hb => ha b (.tail _ hb))
    obtain ⟨W, c, s3, T, _, _, h4⟩ := copy_taken r2
    have e1 : s1.h.warns = s.h.warns := by
      have := Prg.All.exec (Q := fun r : Res P (XJ P) => r.mem.warns = s.h.warns) eq s.σ _ (ha a (.head _) s.h)
      unfold Run at r1; rw [r1] at this; exact this
    have e2 : s2.h.warns = s1.h.warns ++ (if C.E.dev = true ∧ W.st.unc ≠ [] then [uncloneable] else []) := by
      have h5 := warned hM T
      have h6 : s2.h.warns = s3.h.warns := by rw [h4]; cases md <;> rfl
      have h7 : (enter md s1.h).warns = s1.h.warns := by cases md <;> rfl
      rw [h6, h5]; show (enter md s1.h).warns ++ _ = _; rw [h7]
    refine ⟨(if C.E.dev = true ∧ W.st.unc ≠ [] then [uncloneable] else []) :: Ls, by simp [h1], by rw [h2, e2, e1, List.flatten_cons, List.append_assoc], fun j v' w' hj => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      exact ⟨W, c, _, s3, B2, T, rfl⟩
    | succ j => exact h3 j v' w' (by simpa using hj)

/-- **In development mode the snapshot of an argument that contains a value that cannot be cloned emits the warning `state_snapshot_uncloneable`, and the logged property keeps
  that value as it is** (req debug.log.uncloneable), in runes mode and in legacy mode. `Ls` has the warnings of the arguments, in order, that the instantiation of the fragment
  emits, and nothing else is emitted. For the argument number `j`, with the value `v` and the logged copy `w`: a value `x` that the snapshot met (`Under`: `v` itself or a value
  inside it), that reaches step 3 of sec-snapshot-clone (`Is .rest`, `NoJSON`, no EventTarget), and that StructuredClone cannot copy (`Un`: a function, a symbol, or an object with
  one in it) is at its place in the copy itself (`y = x`), and the argument has exactly one warning. -/
theorem uncloneable_logged (hK : EnvKind C.E) (hM : Mute C.E) (hT : C.E.T = C.K.toT) (hdev : C.E.dev = true) {args : List (Arg P)} (ha : ∀ a ∈ args, Ev MuteAt a.read) {s : S P}
    (h : (mount C md args s).1 = none) :
    ∃ (en : Entry P) (l : List (XJ P × XJ P)) (B : Acts P) (σ' : Nat → SV P) (Ls : List (List String)), (mount C md args s).2.log = s.log ++ [en] ∧ Logged C md (eqOf C.E.O md) ⟨startRun .effect s.h, s.σ⟩ args l B ⟨en.mem, σ'⟩ ∧ en.obj = build [] args l ∧
      Ls.length = args.length ∧ (mount C md args s).2.h.warns = s.h.warns ++ Ls.flatten ∧ ∀ (j : Nat) v w, l[j]? = some (v, w) →
        ∃ W c s1 s2 B', Taken C (eqOf C.E.O md) true v s1 w B' s2 W c ∧ Cp C (eqOf C.E.O md) W v w ∧
          ((Ls[j]? = some [uncloneable] ∧ ∃ x, Under C (eqOf C.E.O md) W v x ∧ Lost C (eqOf C.E.O md) W x) ∨ (Ls[j]? = some [] ∧ ∀ x, ¬ Fails C (eqOf C.E.O md) W x)) ∧
          ∀ x, Under C (eqOf C.E.O md) W v x → Is C (eqOf C.E.O md) W x .rest → NoJSON C x → instOf C W.s1.h C.S.evtP x = false → Un C x →
            Ls[j]? = some [uncloneable] ∧ ∀ y, Cp C (eqOf C.E.O md) W x y → y = x := by
  unfold mount at h ⊢
  dsimp only at h ⊢
  generalize hq : runTag C md s.tags.length ⟨args, true, ⟨[], s.cur, true⟩⟩ { s with tags := s.tags ++ [⟨args, true, ⟨[], s.cur, true⟩⟩] } = q at h ⊢
  obtain ⟨x, s'⟩ := q
  cases x with
  | some e => cases h
  | none =>
    obtain ⟨en, B, σ', _, h1, h2, hm, _⟩ := runTag_ok (by rw [hq]) (by simp)
    rw [hq] at h2 hm
    obtain ⟨l, h3, h4⟩ := collect_run h1
    obtain ⟨Ls, k1, k2, k3⟩ := h3.warns hM ha
    refine ⟨en, l, B, σ', Ls, h2, h3, h4, k1, by rw [hm]; exact k2, fun j v w hj => ?_⟩
    obtain ⟨W, c, s1, s2, B', T, h5⟩ := k3 j v w hj
    rw [hdev] at T h5
    simp only [true_and] at h5
    have hrec : ∀ x, Fails C (eqOf C.E.O md) W x → Ls[j]? = some [uncloneable] := fun x hx => by
      have hm := lost_recorded hK T hx
      rw [h5, ite_eq_left (fun e => by rw [e] at hm; cases hm)]
    refine ⟨W, c, s1, s2, B', T, ⟨c, T.img, T.res⟩, ?_, fun x hu hr hj' he hun => ⟨hrec x (un_fails_all hK hT (by rw [T.arg]; exact hu) hr hj' he hun), fun y hy => (uncloneable_kept hK hT T hr hj' he hun hy).1⟩⟩
    by_cases hu : W.st.unc = []
    · refine .inr ⟨by rw [h5, ite_eq_right (fun h => h hu)], fun x hx => ?_⟩
      have := lost_recorded hK T hx
      rw [hu] at this; cases this
    · refine .inl ⟨by rw [h5, ite_eq_left hu], ?_⟩
      obtain ⟨x, l', e⟩ := List.exists_cons_of_ne_nil hu
      exact ⟨x, T.unc x (by rw [e]; exact .head _)⟩

/-- **In production mode a debug tag emits no warning** (req debug.log.uncloneable, sec-snapshot step 3), whatever it logs and whether or not an evaluation throws. -/
theorem production_silent (hM : Mute C.E) (hdev : C.E.dev = false) (i : Nat) (t : Tag P) (s : S P) (ha : ∀ a ∈ t.args, Ev MuteAt a.read) : (runTag C md i t s).2.h.warns = s.h.warns := by
  have hc : ∀ (as : List (Arg P)) (ps : List (PKey × XJ P)), (∀ a ∈ as, Ev MuteAt a.read) → Ev MuteAt (collect C md as ps) := by
    intro as
    induction as with
    | nil => exact fun ps _ => (fun _ => rfl)
    | cons a as ih =>
      intro ps h
      refine MuteAt.bind (fun v => MuteAt.bind (fun w => ih _ (fun b hb => h b (.tail _ hb))) ?_) (h a (.head _))
      have hs : Ev MuteAt (snapshotCall C [] v) := by
        unfold snapshotCall
        rw [hdev, Bool.false_and]
        exact mute_snapshot hM v
      cases md with
      | runes => exact hs
      | legacy => exact mute_untrack hs
  have := Prg.All.exec (Q := fun r : Res P (List (PKey × XJ P)) => r.mem.warns = (startRun .effect s.h).warns) (eqOf C.E.O md) s.σ _ (hc t.args [] ha (startRun .effect s.h))
  unfold runTag
  dsimp only
  generalize (collect C md t.args [] (startRun .effect s.h)).exec (eqOf C.E.O md) s.σ = r at this ⊢
  obtain ⟨res, B, σ'⟩ := r
  cases res <;> exact this

end SvelteReactivity.Pkg10TemplateTags14
