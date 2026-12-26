/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: which steps abort a run for the reasons `moved` and
  `resumed`: only a flush that updates its item again (`flush_stops`), and no animation frame (`frame_quiet`).
-/
import SvelteRender.Pkg21StdlibMotion06Moments

namespace SvelteRender
namespace Pkg21StdlibMotion06

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion03 (Val World Js)

variable {C : Ctx}

/-- The run was aborted because its item was updated again. (sec-applyanimation, step 2; sec-transitionin) -/
def Again (y : Run) : Prop := y.aborted = some .moved ∨ y.aborted = some .resumed

/-- A step that aborts no run for these reasons. -/
def Quiet (S S' : St) : Prop := ∀ (r : Nat) (y : Run), S'.runs[r]? = some y → Again y → ∃ x, S.runs[r]? = some x ∧ x.aborted = y.aborted ∧ x.src = y.src

theorem Quiet.refl (S : St) : Quiet S S := fun _ y h _ => ⟨y, h, rfl, rfl⟩
theorem Quiet.of_eq {S S' : St} (h : S'.runs = S.runs) : Quiet S S' := fun _ y e _ => ⟨y, by rw [← h]; exact e, rfl, rfl⟩
theorem Again.of {x y : Run} (h : Again y) (e : x.aborted = y.aborted) : Again x := by unfold Again at h ⊢; rw [e]; exact h
theorem Quiet.trans {A B D : St} (h : Quiet A B) (g : Quiet B D) : Quiet A D := fun r z hz a => by
  obtain ⟨y, hy, e1, e2⟩ := g r z hz a
  obtain ⟨x, hx, e3, e4⟩ := h r y hy (a.of e1)
  exact ⟨x, hx, e3.trans e1, e4.trans e2⟩
theorem Quiet.fold {α : Type} {f : St → α → St} (hf : ∀ S a, Quiet S (f S a)) : ∀ (l : List α) (S : St), Quiet S (l.foldl f S)
  | [], S => .refl S
  | a :: l, S => (hf S a).trans (Quiet.fold hf l _)

theorem Quiet.onRun (S : St) (r : Nat) (f : Run → Run) (hf : ∀ x, Again (f x) → x.aborted = (f x).aborted ∧ x.src = (f x).src) : Quiet S (S.onRun r f) := fun r' y hy a => by
  rw [onRun_get] at hy
  split at hy
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨x, hx, hf x a⟩
  · exact ⟨y, hy, rfl, rfl⟩

theorem abort_quiet {w : Why} (h1 : w ≠ .moved) (h2 : w ≠ .resumed) (x : Run) (a : Again (x.abort w)) : x.aborted = (x.abort w).aborted ∧ x.src = (x.abort w).src := by
  unfold Run.abort at a ⊢
  cases hx : x.aborted with
  | some v => exact ⟨hx.symm, rfl⟩
  | none =>
    rw [hx] at a
    rcases a with a | a <;> injection a with a
    · exact absurd a h1
    · exact absurd a h2

theorem Quiet.abortOpt (S : St) {w : Why} (h1 : w ≠ .moved) (h2 : w ≠ .resumed) (o : Option Nat) : Quiet S (abortOpt S w o) := by
  cases o with
  | none => exact .refl S
  | some r => exact .onRun S r _ (abort_quiet h1 h2)

theorem Quiet.finish (S : St) (r : Nat) : Quiet S (finishRun S r) := by
  unfold finishRun
  split
  · exact .refl S
  · dsimp only
    have h1 : Quiet S (S.onRun r fun x => { x with phase := .fin }) := .onRun S r _ fun _ _ => ⟨rfl, rfl⟩
    have h2 := Quiet.onRun (S.onRun r fun x => { x with phase := .fin }) r _ (abort_quiet (w := .finished) (fun e => by cases e) (fun e => by cases e))
    split
    · exact h1
    · split
      · exact h1.trans h2
      · split
        · exact (h1.trans h2).trans (.of_eq rfl)
        · exact h1.trans (.of_eq rfl)

theorem Quiet.start (S : St) (r : Nat) : Quiet S (startRun C S r) := by
  unfold startRun
  split
  · exact .refl S
  · split
    · exact .refl S
    · dsimp only
      have h1 := fun o => Quiet.abortOpt S (w := .replaced r) (fun e => by cases e) (fun e => by cases e) o
      split
      · refine Quiet.trans ((h1 _).trans (.onRun _ r _ ?_)) (.finish _ r); exact fun _ _ => ⟨rfl, rfl⟩
      · exact (h1 _).trans (.onRun _ r _ fun _ _ => ⟨rfl, rfl⟩)

theorem Quiet.launch (S : St) (r : Nat) (cf : Cf) (cp : Option Nat) : Quiet S (launch C S r cf cp) := by
  unfold Pkg21StdlibMotion06.launch
  have h1 : Quiet S (deactivate S cp) := by
    cases cp with
    | none => exact .refl S
    | some c => exact .onRun S c _ fun _ _ => ⟨rfl, rfl⟩
  dsimp only
  split
  · exact h1.trans (.start _ r)
  · exact h1.trans (.of_eq rfl)

theorem Quiet.run (S : St) (node : Nat) (src : Src) (intro : Bool) (g : Got) (called : Bool) (cp : Option Nat) :
    Quiet S (runTransition C S node src intro g called cp) := by
  have h1 : Quiet S (appended S (newRun S node src intro g called cp)) := fun r y hy a => by
    have hy : (S.runs ++ [newRun S node src intro g called cp])[r]? = some y := hy
    by_cases hr : r < S.runs.length
    · rw [List.getElem?_append_left hr] at hy; exact ⟨y, hy, rfl, rfl⟩
    · rw [List.getElem?_append_right (by omega)] at hy
      have := List.mem_singleton.1 (List.mem_of_getElem? hy)
      subst this
      rcases a with a | a <;> cases a
  rw [runTransition_eq]
  split
  · exact h1.trans (.launch _ _ _ _)
  · exact h1

/-- A request aborts no run for these reasons, unless its directive has no intro and the item is selected again. -/
theorem Quiet.request (S : St) (q : Req) (h : ∀ d, (C.dirs q.blk)[q.j]? = some d → (q.intro && !d.isIn) = false) : Quiet S (request C S q) := by
  unfold Pkg21StdlibMotion06.request
  dsimp only
  split
  · next it d _ hd =>
    rw [h d hd, ite_eq_right Bool.false_ne_true]
    have h1 : Quiet S (if (q.intro && !d.isOut) = true then Pkg21StdlibMotion06.abortOpt S (.replaced S.runs.length) (it.mans q.j).introRun else S) := by
      split
      · exact .abortOpt _ (fun e => by cases e) (fun e => by cases e) _
      · exact .refl S
    generalize (if (q.intro && !d.isOut) = true then Pkg21StdlibMotion06.abortOpt S (.replaced S.runs.length) (it.mans q.j).introRun else S) = S1 at *
    have h2 : Quiet S1 (match (it.mans q.j).got with | some g => (S1, g) | none => callDir C S1 it.node d q.key).1 := by
      split
      · exact .refl S1
      · unfold callDir; split <;> exact .of_eq rfl
    exact ((h1.trans h2).trans (.of_eq rfl)).trans (.run _ _ _ _ _ _ _)
  · exact .refl S

theorem Quiet.sweep (S : St) : Quiet S (sweep C S) := fun r y hy a => by
  rw [sweep_get] at hy
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
  refine ⟨x, hx, ?_⟩
  revert a
  split
  · exact abort_quiet (fun e => by cases e) (fun e => by cases e) x
  · exact fun _ => ⟨rfl, rfl⟩

/-- An animation frame aborts no animation because its item has moved, and no outro because its item was selected
    again. (sec-transition-run) -/
theorem frame_quiet (S : St) (T : Rat) : Quiet S (frame C S T) := by
  refine Quiet.trans (B := { S with now := T }) (.of_eq rfl) (.fold (fun S r => Quiet.trans ?_ (.sweep _)) _ _)
  unfold stepDue
  split
  · exact .refl S
  · split
    · exact .refl S
    · split
      · exact .start S r
      · exact .finish S r
      · exact .refl S

/-- The begin of a delay and the call of a deferred configuration. (sec-runtransition) -/
theorem Quiet.task (S : St) (t : Task) (ht : ∀ b mv, t ≠ .apply b mv) : Quiet S (doTask C S t) ∧ (doTask C S t).stats = S.stats := by
  cases t with
  | apply b mv => exact absurd rfl (ht b mv)
  | deferred r =>
    unfold doTask
    dsimp only
    split
    · exact ⟨.refl S, rfl⟩
    · split
      · exact ⟨.refl S, rfl⟩
      · split
        · exact ⟨.refl S, rfl⟩
        · split
          · refine ⟨Quiet.trans (Quiet.trans (.of_eq (S' := { S with maps := _ }) rfl) (.onRun _ r _ ?_)) (.launch _ _ _ _), (launch_stats ..).trans ((onRun_stats _ _ _ ?_).trans rfl)⟩
            · exact fun _ _ => ⟨rfl, rfl⟩
            · exact fun _ => rfl
          · exact ⟨Quiet.trans (.of_eq (S' := { S with maps := _ }) rfl) (.onRun _ r _ (abort_quiet (fun e => by cases e) fun e => by cases e)), (onRun_stats _ _ _ (abort_stat _)).trans rfl⟩
  | begin r =>
    unfold doTask
    dsimp only
    split
    · exact ⟨.refl S, rfl⟩
    · split
      · exact ⟨.refl S, rfl⟩
      · split
        · exact ⟨.refl S, rfl⟩
        · refine ⟨.onRun S r _ ?_, onRun_stats _ _ _ ?_⟩
          · exact fun _ _ => ⟨rfl, rfl⟩
          · exact fun _ => rfl

/-! ### A flush -/

/-- `S'` is reached during a flush of `S` for the keys `want`: a run that is aborted because its item was updated again was
    so before the flush, or it is a run of an earlier flush, whose item stays in its block (`moved`) or was being
    removed and is selected again (`resumed`). (sec-applyanimation, sec-transitionin) -/
def Stops (S : St) (want : Nat → List Nat) (S' : St) : Prop := ∀ (r : Nat) (y : Run), S'.runs[r]? = some y → Again y →
  (∃ x, S.runs[r]? = some x ∧ x.aborted = y.aborted) ∨ (r < S.runs.length ∧
    ((y.aborted = some .moved ∧ ∃ b k f, y.src = .anim b k f ∧ k ∈ want b ∧ ((S.blocks b).find k).isSome = true) ∨
     (y.aborted = some .resumed ∧ ∃ b k j, y.src = .dir b k j ∧ k ∈ want b ∧ ((S.blocks b).findOut k).isSome = true)))

theorem Stops.quiet {S S1 S2 : St} {want : Nat → List Nat} (h : Stops S want S1) (g : Quiet S1 S2) : Stops S want S2 := fun r y hy a => by
  obtain ⟨x, hx, e1, e2⟩ := g r y hy a
  have := h r x hx (a.of e1)
  rwa [e1, e2] at this

/-- An AbortRun for one of these reasons. -/
theorem Stops.abort {S S1 : St} {want : Nat → List Nat} (h : Stops S want S1) (w : Why) (o : Option Nat)
    (ho : ∀ r x, o = some r → S1.runs[r]? = some x → r < S.runs.length ∧
      ((w = .moved ∧ ∃ b k f, x.src = .anim b k f ∧ k ∈ want b ∧ ((S.blocks b).find k).isSome = true) ∨
       (w = .resumed ∧ ∃ b k j, x.src = .dir b k j ∧ k ∈ want b ∧ ((S.blocks b).findOut k).isSome = true))) : Stops S want (abortOpt S1 w o) := by
  cases o with
  | none => exact h
  | some r0 =>
    intro r y hy a
    replace hy : (S1.onRun r0 (Run.abort w)).runs[r]? = some y := hy
    rw [onRun_get] at hy
    split at hy
    · next e =>
      subst e
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
      cases hx' : x.aborted with
      | some v =>
        have e : x.abort w = x := by unfold Run.abort; rw [hx']
        rw [e] at a ⊢; exact h r x hx a
      | none =>
        have e : x.abort w = { x with aborted := some w } := by unfold Run.abort; rw [hx']
        obtain ⟨h1, h2⟩ := ho r x rfl hx
        rw [e]
        exact .inr ⟨h1, h2.imp (fun h => ⟨congrArg some h.1, h.2⟩) fun h => ⟨congrArg some h.1, h.2⟩⟩
    · exact h r y hy a

/-- The requests of an update. -/
theorem requests_stops {S : St} {want : Nat → List Nat} {I0 : Nat → Nat → Item} : ∀ (rs D : List Req) (T : St), Mid C S.runs.length I0 D [] none T → Ent C T → rs.Pairwise Apart →
    (∀ q ∈ rs, ¬ Asked D q.blk q.key q.j) → (∀ q ∈ rs, ∃ d, ReqOk C I0 T q d) →
    (∀ q ∈ rs, ∀ d, (C.dirs q.blk)[q.j]? = some d → (q.intro && !d.isIn) = true → q.key ∈ want q.blk ∧ ((S.blocks q.blk).findOut q.key).isSome = true) →
    Stops S want T → Stops S want (rs.foldl (request C) T)
  | [], _, _, _, _, _, _, _, _, s => s
  | q :: rs, D, T, h, he, hp, ha, ho, hw, s => by
    obtain ⟨d, hd⟩ := ho q List.mem_cons_self
    obtain ⟨m, l, sk, n, g, e, _⟩ := h.request (ha q List.mem_cons_self) hd he
    rw [List.pairwise_cons] at hp
    refine requests_stops rs (q :: D) (request C T q) m e hp.2 (fun q' hq' ⟨x, hx, e1, e2, e3⟩ => ?_)
      (fun q' hq' => (ho q' (List.mem_cons_of_mem _ hq')).imp fun _ h => h.same sk) (fun q' hq' => hw q' (List.mem_cons_of_mem _ hq')) ?_
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hp.1 q' hq' ⟨e1, e2, e3⟩
      · exact ha q' (List.mem_cons_of_mem _ hq') ⟨x, hx, e1, e2, e3⟩
    · cases hi : q.intro && !d.isIn with
      | false => exact s.quiet (.request T q fun d' hd' => by obtain rfl := Option.some.inj (hd.1.symm.trans hd'); exact hi)
      | true =>
        obtain ⟨w1, w2⟩ := hw q List.mem_cons_self d hd.1 hi
        have hin : q.intro = true := by simp at hi; exact hi.1
        have hr := hd.2
        rw [hin, ite_eq_left rfl] at hr
        obtain ⟨n, hn⟩ := hr
        obtain ⟨it, hit, e⟩ := List.mem_map.1 hn
        have e : it.key = q.key := congrArg Prod.fst e
        have hf : (T.blocks q.blk).find q.key = some it := by rw [← e]; exact h.core.bi.find hit
        have eq : request C T q = abortOpt T .resumed (it.mans q.j).outroRun := by
          unfold request; dsimp only; rw [hin] at hi; rw [hin, ite_eq_left rfl, hf, hd.1]; dsimp only; rw [hi, ite_eq_left rfl]
        rw [eq]
        refine s.abort _ _ fun r x hr hx => ?_
        have hm := mem_items.2 (.inl hit)
        obtain ⟨y, hy, s1, _⟩ := (h.core.items q.blk it hm).outroRun q.j r hr
        obtain rfl := Option.some.inj (hx.symm.trans hy)
        refine ⟨Nat.lt_of_not_le fun hM => ha q List.mem_cons_self (e ▸ h.refs q.blk it hm q.j r (.inr hr) hM), .inr ⟨rfl, _, _, _, s1, ?_⟩⟩
        rw [e]; exact ⟨w1, w2⟩

theorem update_stops {S : St} (h : Rest C S) {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) : Stops S want (update C S want) := by
  obtain ⟨m0, e0⟩ := rest_mid h
  have key : ∀ m, Stops S want ((List.range m).foldl (updBlock C want) S) := by
    intro m
    induction m with
    | zero => exact fun r y hy _ => .inl ⟨y, hy, rfl⟩
    | succ m ih =>
      obtain ⟨I1, D1, u, hD⟩ := Upd.all hw m0 e0 h.tasks m
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.range m).foldl (updBlock C want) S = T at *
      have e := u.rest m (Nat.le_refl _)
      have ne : ∀ x ∈ D1, x.blk ≠ m := fun x hx => by have := ((hD x).1 hx).1; omega
      obtain ⟨m1, e1⟩ := u.mid.updDom u.ent m (want m) (hw m) ne
      refine requests_stops (updReqs C T m (want m)) D1 _ m1 e1 (updReqs_apart u.mid.core.bi m _ (hw _)) (fun x hx ⟨y, hy, e1, _⟩ => ne y hy (e1.trans (mem_updReqs.1 hx).1))
        (fun x hx => updReqs_ok u.mid.core.bi I1 m _ (hw _) hx) (fun q hq d hd hi => ?_) (ih.quiet (.of_eq rfl))
      obtain ⟨rfl, _, _, hc⟩ := mem_updReqs.1 hq
      rw [e] at hc
      rcases hc with ⟨_, h1, _, h3⟩ | ⟨h1, _⟩
      · exact ⟨h1, h3⟩
      · rw [h1] at hi; cases hi
  obtain ⟨I1, D1, u, hD⟩ := Upd.all hw m0 e0 h.tasks C.n
  obtain ⟨mem, ap, na, ok⟩ := u.new_ok hw hD
  unfold update
  refine Stops.quiet ?_ (.sweep _)
  refine requests_stops _ D1 _ u.mid u.ent ap na ok (fun q hq d hd hi => ?_) (key C.n)
  obtain ⟨_, _, _, _, _, d', hd', hin⟩ := mem_newReqs.1 ((mem q).1 hq).2
  obtain rfl := Option.some.inj (hd.symm.trans hd')
  rw [hin] at hi; simp at hi

/-! ### The microtasks of a flush -/

/-- The block and the items of a task that runs ApplyAnimation. (sec-animateeachupdate, step 7) -/
def Task.app? : Task → Option (Nat × List (Nat × Nat × (String → Dbl)))
  | .apply b mv => some (b, mv)
  | _ => none

/-- The items that the tasks of a list will animate: the block and the key. -/
def pairs (l : List Task) : List (Nat × Nat) := (l.filterMap Task.app?).flatMap fun p => p.2.map fun x => (p.1, x.1)

/-- Every run of an animation that this flush has made belongs to an item that is not in `l`. `M` is the number of runs
    before the flush. -/
def Fresh (M : Nat) (T : St) (l : List (Nat × Nat)) : Prop := ∀ (r : Nat) (y : Run), T.runs[r]? = some y → M ≤ r → ∀ b k f, y.src = .anim b k f → (b, k) ∉ l

theorem Fresh.of_eq {M : Nat} {T T' : St} {l : List (Nat × Nat)} (h : Fresh M T l) (e : T'.stats = T.stats) : Fresh M T' l := fun r y hy hM b k f hs => by
  rcases (Adds.of_eq (P := fun _ => False) e).old hy with ⟨x, hx, e⟩ | h'
  · exact h r x hx hM b k f ((congrArg (·.2.1) e).trans hs)
  · exact h'.elim

theorem apply_step {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {rem : List Task} {S T : St} {want : Nat → List Nat} (h : Mid C M I0 D rem none T) (hM : M = S.runs.length)
    {b : Nat} {par : Nat → Nat} {m : Nat × Nat × (String → Dbl)} (hm : (m.1, m.2.1) ∈ T.shownIds b) {rest : List (Nat × Nat)} (nd : ((b, m.1) :: rest).Nodup)
    (w : m.1 ∈ want b ∧ ((S.blocks b).find m.1).isSome = true) (s : Stops S want T) (f : Fresh M T ((b, m.1) :: rest)) :
    Stops S want (applyAnimation C b par T m) ∧ Fresh M (applyAnimation C b par T m) rest := by
  rw [List.nodup_cons] at nd
  refine ⟨?_, ?_⟩
  · obtain ⟨it, hit, e⟩ := List.mem_map.1 hm
    have hk : it.key = m.1 := congrArg Prod.fst e
    have hf : (T.blocks b).find m.1 = some it := by rw [← hk]; exact h.core.bi.find hit
    have s1 : Stops S want (abortOpt T .moved it.anim) := s.abort _ _ fun r x hr hx => by
      obtain ⟨y, hy, g, hs⟩ := (h.core.items b it (mem_items.2 (.inl hit))).anim r hr
      obtain rfl := Option.some.inj (hx.symm.trans hy)
      rw [hk] at hs
      exact ⟨hM ▸ Nat.lt_of_not_le fun hle => f r x hx hle _ _ _ hs List.mem_cons_self, .inl ⟨rfl, _, _, _, hs, w⟩⟩
    unfold applyAnimation
    rw [hf]
    dsimp only
    split
    · exact s1
    · split
      · exact s1
      · exact s1.quiet (Quiet.trans (.of_eq rfl) (.run _ _ _ _ _ _ _))
  · intro r y hy hr b' k' g hs m'
    have fr : ∀ x, T.runs[r]? = some x → x.src = y.src → False := fun x hx e => f r x hx hr b' k' g (e.trans hs) (List.mem_cons_of_mem _ m')
    rcases apply_stats (C := C) b par T m with e | ⟨c, e⟩
    · rcases (Adds.of_eq (P := fun _ => False) e).old hy with ⟨x, hx, e⟩ | h'
      · exact fr x hx (congrArg (·.2.1) e)
      · exact h'
    · have ad : Adds (fun s => s = .anim b m.1 m.2.2) T (applyAnimation C b par T m) := ⟨_, e, fun s hs => by rw [List.mem_singleton.1 hs]⟩
      rcases ad.old hy with ⟨x, hx, e⟩ | h'
      · exact fr x hx (congrArg (·.2.1) e)
      · rw [hs] at h'; injection h' with e1 e2
        subst e1; subst e2; exact nd.1 m'

theorem applies_stops {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {rem : List Task} {S : St} {want : Nat → List Nat} (hM : M = S.runs.length)
    {b : Nat} {par : Nat → Nat} (hb : (C.blocks b).anim = some par) (rest : List (Nat × Nat)) :
    ∀ (mv : List (Nat × Nat × (String → Dbl))) (T : St), Mid C M I0 D rem none T → (∀ x ∈ mv, (x.1, x.2.1) ∈ T.shownIds b) → (mv.map (fun x => (b, x.1)) ++ rest).Nodup →
    (∀ x ∈ mv, x.1 ∈ want b ∧ ((S.blocks b).find x.1).isSome = true) → Stops S want T → Fresh M T (mv.map (fun x => (b, x.1)) ++ rest) →
    Stops S want (mv.foldl (applyAnimation C b par) T) ∧ Fresh M (mv.foldl (applyAnimation C b par) T) rest
  | [], _, _, _, _, _, s, f => ⟨s, f⟩
  | m :: mv, T, h, hm, nd, w, s, f => by
    obtain ⟨h1, c1, _⟩ := applyAnimation_mid h hb m (hm m List.mem_cons_self)
    obtain ⟨s1, f1⟩ := apply_step h hM (par := par) (hm m List.mem_cons_self) nd (w m List.mem_cons_self) s f
    exact applies_stops hM hb rest mv _ h1 (fun x hx => by rw [c1.skel.shown]; exact hm x (List.mem_cons_of_mem _ hx)) (List.nodup_cons.1 nd).2 (fun x hx => w x (List.mem_cons_of_mem _ hx)) s1 f1

theorem tasks_stops {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {S : St} {want : Nat → List Nat} (hM : M = S.runs.length) :
    ∀ (l : List Task) (T : St), Mid C M I0 D l none T → ApplyOk T l → (pairs l).Nodup → (∀ p ∈ pairs l, p.2 ∈ want p.1 ∧ ((S.blocks p.1).find p.2).isSome = true) →
    Stops S want T → Fresh M T (pairs l) → Stops S want (l.foldl (doTask C) T)
  | [], _, _, _, _, _, s, _ => s
  | t :: l, T, h, ha, nd, w, s, f => by
    obtain ⟨m1, c1⟩ := doTask_mid h ha
    have next : ∀ (_ : (pairs l).Nodup) (_ : ∀ p ∈ pairs l, p.2 ∈ want p.1 ∧ ((S.blocks p.1).find p.2).isSome = true) (_ : Stops S want (doTask C T t))
        (_ : Fresh M (doTask C T t) (pairs l)), Stops S want ((t :: l).foldl (doTask C) T) := fun a b c d => tasks_stops hM l _ m1 (ha.tail.calm c1) a b c d
    by_cases ht : ∀ b mv, t ≠ .apply b mv
    · obtain ⟨q1, q2⟩ := Quiet.task (C := C) T t ht
      have e : pairs (t :: l) = pairs l := by
        cases t with
        | apply b mv => exact absurd rfl (ht b mv)
        | deferred r => rfl
        | begin r => rfl
      rw [e] at nd w f
      exact next nd w (s.quiet q1) (f.of_eq q2)
    · obtain ⟨b, mv, rfl⟩ : ∃ b mv, t = .apply b mv := by
        cases t with
        | apply b mv => exact ⟨b, mv, rfl⟩
        | deferred r => exact absurd (fun _ _ e => by cases e) ht
        | begin r => exact absurd (fun _ _ e => by cases e) ht
      have e : pairs (.apply b mv :: l) = mv.map (fun x => (b, x.1)) ++ pairs l := rfl
      rw [e] at nd w f
      have w1 := fun p hp => w p (List.mem_append_right _ hp)
      have w2 : ∀ x ∈ mv, x.1 ∈ want b ∧ ((S.blocks b).find x.1).isSome = true := fun x hx => w (b, x.1) (List.mem_append_left _ (List.mem_map.2 ⟨x, hx, rfl⟩))
      have nd1 := (List.nodup_append.1 nd).2.1
      cases hb : (C.blocks b).anim with
      | none =>
        have e : doTask C T (.apply b mv) = T := by unfold doTask; simp only [hb]
        exact next nd1 w1 (by rw [e]; exact s) (by rw [e]; exact fun r y hy hr b k g hs m => f r y hy hr b k g hs (List.mem_append_right _ m))
      | some par =>
        have e : doTask C T (.apply b mv) = mv.foldl (applyAnimation C b par) T := by unfold doTask; simp only [hb]
        have h' := h.skip fun r x e _ => by rcases e with e | e <;> cases e
        obtain ⟨s1, f1⟩ := applies_stops hM hb (pairs l) mv T h' (ha b mv List.mem_cons_self) nd w2 s f
        exact next nd1 w1 (by rw [e]; exact s1) (by rw [e]; exact f1)

/-! ### The tasks that an update queues for animations -/

/-- The tasks that run ApplyAnimation. -/
def St.apps (S : St) : List (Nat × List (Nat × Nat × (String → Dbl))) := S.tasks.filterMap Task.app?

theorem finish_tasks (S : St) (r : Nat) : (finishRun S r).tasks = S.tasks := by
  unfold finishRun
  split
  · rfl
  · dsimp only
    split
    · rfl
    · split
      · rfl
      · split <;> rfl

theorem launch_apps (S : St) (r : Nat) (cf : Cf) (cp : Option Nat) : (launch C S r cf cp).apps = S.apps := by
  unfold launch
  dsimp only
  have h1 : (deactivate S cp).tasks = S.tasks := by cases cp <;> rfl
  split
  · have : (startRun C (deactivate S cp) r).tasks = (deactivate S cp).tasks := by
      unfold startRun
      split
      · rfl
      · next x _ =>
        split
        · rfl
        · dsimp only
          split
          · rw [finish_tasks]; cases x.cp <;> rfl
          · cases x.cp <;> rfl
    unfold St.apps; rw [this, h1]
  · unfold St.apps; dsimp only; rw [h1, List.filterMap_append]; exact List.append_nil _

theorem run_apps (S : St) (node : Nat) (src : Src) (intro : Bool) (g : Got) (called : Bool) (cp : Option Nat) :
    (runTransition C S node src intro g called cp).apps = S.apps := by
  have h1 : (appended S (newRun S node src intro g called cp)).apps = S.apps := by
    unfold appended St.apps; dsimp only; split
    · rfl
    · rw [List.filterMap_append]; exact List.append_nil _
  rw [runTransition_eq]
  split
  · exact (launch_apps ..).trans h1
  · exact h1

theorem request_apps (S : St) (q : Req) : (request C S q).apps = S.apps := by
  have ab : ∀ (w : Why) (o : Option Nat), (abortOpt S w o).apps = S.apps := fun w o => by cases o <;> rfl
  unfold request
  dsimp only
  split
  · next it d _ _ =>
    split
    · exact ab _ _
    · have h1 : (if (q.intro && !d.isOut) = true then abortOpt S (.replaced S.runs.length) (it.mans q.j).introRun else S).apps = S.apps := by
        split
        · exact ab _ _
        · rfl
      generalize (if (q.intro && !d.isOut) = true then abortOpt S (.replaced S.runs.length) (it.mans q.j).introRun else S) = S1 at *
      have h2 : (match (it.mans q.j).got with | some g => (S1, g) | none => callDir C S1 it.node d q.key).1.apps = S1.apps := by
        split
        · rfl
        · unfold callDir; split <;> rfl
      exact ((run_apps ..).trans (h2.trans h1))
  · rfl

theorem requests_apps : ∀ (rs : List Req) (S : St), (rs.foldl (request C) S).apps = S.apps
  | [], _ => rfl
  | q :: rs, S => (requests_apps rs _).trans (request_apps S q)

/-- An update queues ApplyAnimation once for each block with `animate:`, with the items that stay and their rectangles in
    the state in which the update of the block begins. (sec-animateeachupdate, steps 2 and 7) -/
theorem update_apps (S : St) (want : Nat → List Nat) (ht : S.tasks = []) : (update C S want).apps =
    ((List.range C.n).filter fun b => (C.blocks b).anim.isSome).map fun b => (b, moving C ((List.range b).foldl (updBlock C want) S) b (want b)) := by
  have key : ∀ m, ((List.range m).foldl (updBlock C want) S).apps =
      ((List.range m).filter fun b => (C.blocks b).anim.isSome).map fun b => (b, moving C ((List.range b).foldl (updBlock C want) S) b (want b)) := by
    intro m
    induction m with
    | zero => unfold St.apps; rw [show ((List.range 0).foldl (updBlock C want) S).tasks = [] from ht]; rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append, List.map_append, ← ih]
      generalize hT : (List.range m).foldl (updBlock C want) S = T
      rw [show updBlock C want T m = (updReqs C T m (want m)).foldl (request C) (updDom C m (want m) T) from rfl, requests_apps]
      unfold St.apps
      show (match (C.blocks m).anim with | some _ => T.tasks ++ [Task.apply m (moving C T m (want m))] | none => T.tasks).filterMap Task.app? = _
      cases hc : (C.blocks m).anim with
      | none => simp [hc]
      | some p => simp [hc, Task.app?, hT, List.filterMap_append]
  exact (requests_apps _ _).trans (key C.n)

theorem moving_keys (S0 : St) (b : Nat) (ks : List Nat) : (moving C S0 b ks).map (·.1) = ks.filter fun k => ((S0.blocks b).find k).isSome := by
  unfold moving
  rw [List.map_map]
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases hf : (S0.blocks b).find k with
    | none => rw [List.filterMap_cons_none hf, ih, List.filter_cons_of_neg (by simp [hf])]
    | some i => rw [List.filterMap_cons_some hf, List.map_cons, ih, List.filter_cons_of_pos (by simp [hf])]; exact congrArg (· :: _) (find_some hf).2

/-- After a flush, a run that is aborted because its item was updated again was so before, or it is a run of an earlier
    flush, whose item this flush updates again. In particular, no run that a flush makes is aborted in it for these
    reasons. (sec-applyanimation, sec-transitionin) -/
theorem flush_stops {S : St} (h : Rest C S) {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) : Stops S want (flush C S want) := by
  obtain ⟨I, D, S1, N, N1, N2, f⟩ := flush_parts h hw
  have blk := fun b => updBlocks_other want h hw b
  have hp : pairs N.tasks = ((List.range C.n).filter fun b => (C.blocks b).anim.isSome).flatMap fun b =>
      ((want b).filter fun k => ((S.blocks b).find k).isSome).map fun k => (b, k) := by
    unfold pairs
    rw [f.updated]
    rw [show (update C S want).tasks.filterMap Task.app? = (update C S want).apps from rfl, update_apps S want h.tasks, List.flatMap_map]
    congr 1; funext b
    have := moving_keys (C := C) ((List.range b).foldl (updBlock C want) S) b (want b)
    rw [blk] at this
    rw [← this, List.map_map]; rfl
  have nd : (pairs N.tasks).Nodup := by
    rw [hp]
    unfold List.Nodup
    rw [List.pairwise_flatMap]
    refine ⟨fun b _ => List.Pairwise.map _ (fun a c h e => h (congrArg Prod.snd e)) ((hw b).sublist List.filter_sublist), ?_⟩
    refine (List.nodup_range.sublist List.filter_sublist).imp fun hne x hx y hy e => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
    exact hne (congrArg Prod.fst e)
  have w : ∀ p ∈ pairs N.tasks, p.2 ∈ want p.1 ∧ ((S.blocks p.1).find p.2).isSome = true := fun p m => by
    rw [hp] at m
    obtain ⟨b, _, m⟩ := List.mem_flatMap.1 m
    obtain ⟨k, m', e⟩ := List.mem_map.1 m
    subst e
    exact List.mem_filter.1 m'
  have s0 : Stops S want N := by rw [f.updated]; exact update_stops h hw
  have fr : Fresh S.runs.length { N with tasks := [] } (pairs N.tasks) := fun r y hy hr b k g hs => by
    have ad := update_dirs (C := C) S want
    rw [← f.updated] at ad
    rcases ad.old hy with ⟨x, hx, _⟩ | ⟨_, _, _, e⟩
    · have := run_lt hx; omega
    · rw [hs] at e; cases e
  have s1 : Stops S want N1 := by
    rw [f.first]
    exact tasks_stops rfl _ _ f.mid.shift f.applyOk nd w (s0.quiet (.of_eq rfl)) fr
  have s2 : Stops S want N2 := by
    rw [f.second]
    have : ∀ (l : List Task) (T : St), (∀ t ∈ l, ∃ r, t = Task.begin r) → Quiet T (l.foldl (doTask C) T) := by
      intro l
      induction l with
      | nil => exact fun T _ => .refl T
      | cons t l ih =>
        intro T hl
        refine (Quiet.task T t fun b mv e => ?_).1.trans (ih _ fun t ht => hl t (List.mem_cons_of_mem _ ht))
        obtain ⟨r, e'⟩ := hl t List.mem_cons_self
        rw [e'] at e; cases e
    refine (s1.quiet (.of_eq (S' := { N1 with tasks := [] }) rfl)).quiet (this _ _ ?_)
    obtain ⟨ex, h1, h2⟩ := f.calm1.tasks
    rw [h1]; exact h2
  rw [f.flush]
  exact (s2.quiet (.sweep _)).quiet (frame_quiet _ _)

/-- A run of a directive that a flush makes is one of its requests. -/
theorem flush_origin {S : St} (h : Rest C S) {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) {r : Nat} {x : Run} (hr : S.runs.length ≤ r)
    (hx : (flush C S want).runs[r]? = some x) {b k j : Nat} (hs : x.src = .dir b k j) : ∃ q d, Asks C S want q d ∧ RunOf C S (flush C S want) want q r x ∧
      ∀ (r' : Nat) (x' : Run), S.runs.length ≤ r' → (flush C S want).runs[r']? = some x' → x'.src = x.src → r' = r := by
  obtain ⟨I, D, S1, N, N1, N2, f⟩ := flush_parts h hw
  have ad := flush_flips (C := C) S want
  rw [← f.updated] at ad
  have back : ∀ {r : Nat} {x : Run}, (flush C S want).runs[r]? = some x → x.src = .dir b k j → ∃ y, N.runs[r]? = some y ∧ stat y = stat x := fun hx hs => by
    rcases ad.old hx with h | ⟨_, _, _, e⟩
    · exact h
    · rw [hs] at e; cases e
  obtain ⟨y, hy, e⟩ := back hx hs
  have es : y.src = .dir b k j := (congrArg (·.2.1) e).trans hs
  have ok := (f.mid.core.runs r y hy).src
  unfold SrcOk at ok
  rw [es] at ok
  obtain ⟨d, hd, hi, _⟩ := ok
  have hq := (f.asks ⟨b, k, j, y.intro⟩ d hd hi).1 (f.mid.log r y b k j hy hr es)
  obtain ⟨r2, y2, h2⟩ := f.made h hq
  obtain rfl := f.same h2 hr hy es
  obtain ⟨z, hz, _⟩ := h2.mono (f.le2.1.trans f.le2.2.1) f.le2.2.2.2.2.1
  obtain rfl := Option.some.inj (hx.symm.trans hz.2.1)
  refine ⟨_, d, hq, hz, fun r' x' hr' hx' hs' => ?_⟩
  obtain ⟨y', hy', e'⟩ := back hx' (hs'.trans hs)
  exact f.same h2 hr' hy' (((congrArg (·.2.1) e').trans hs').trans hs)

/-- A run that a flush makes plays on after it, unless it has finished, its element has been destroyed (after its
    outros), or its deferred configuration did not return a configuration. (sec-abortrun) -/
theorem flush_lives {S : St} (h : Rest C S) {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) {r : Nat} {x : Run} (hr : S.runs.length ≤ r)
    (hx : (flush C S want).runs[r]? = some x) : x.aborted = none ∨ x.aborted = some .finished ∨ x.aborted = some .destroyed ∨ x.aborted = some .threw := by
  obtain ⟨I, D, S1, N, N1, N2, f⟩ := flush_parts h hw
  have no : ¬ Again x := fun a => by
    rcases flush_stops h hw r x hx a with ⟨y, hy, _⟩ | ⟨hlt, _⟩
    · have := run_lt hy; omega
    · omega
  cases ha : x.aborted with
  | none => exact .inl rfl
  | some w =>
    cases w with
    | finished => exact .inr (.inl rfl)
    | destroyed => exact .inr (.inr (.inl rfl))
    | threw => exact .inr (.inr (.inr rfl))
    | moved => exact absurd (.inl ha) no
    | resumed => exact absurd (.inr ha) no
    | replaced r' =>
      have wy := (f.le2.2.2.2.1.core.runs r x hx).why
      unfold WhyOk at wy
      rw [ha] at wy
      obtain ⟨hlt, ⟨b, k, j, hs⟩, y, hy, e, _⟩ := wy
      obtain ⟨_, _, _, _, u⟩ := flush_origin h hw hr hx hs
      have := u r' y (by omega) hy e
      omega

end Pkg21StdlibMotion06
end SvelteRender
