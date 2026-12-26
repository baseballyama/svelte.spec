/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: the state in which a flush performs each request, what
  the run of a request records there, and the state in which ApplyAnimation measures an item.
-/
import SvelteRender.Pkg21StdlibMotion06Pairs

namespace SvelteRender
namespace Pkg21StdlibMotion06

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion03 (Val World Js transition)

variable {C : Ctx}

/-! ### The runs that the steps append -/

/-- The parts of a run that no step changes. (sec-transition-run-record) -/
def stat (x : Run) : Nat × Src × Bool × Got × Bool × Option Nat × Rat := (x.node, x.src, x.intro, x.got, x.called, x.cp, x.req)

/-- These parts of all runs. -/
def St.stats (S : St) : List (Nat × Src × Bool × Got × Bool × Option Nat × Rat) := S.runs.map stat

theorem onRun_stats (S : St) (r : Nat) (f : Run → Run) (hf : ∀ x, stat (f x) = stat x) : (S.onRun r f).stats = S.stats := by
  apply List.ext_getElem?
  intro r'
  simp only [St.stats, List.getElem?_map, onRun_get]
  split
  · cases S.runs[r']? <;> simp [hf]
  · rfl

theorem abort_stat (w : Why) (x : Run) : stat (x.abort w) = stat x := by unfold Run.abort; split <;> rfl

theorem abortOpt_stats (S : St) (w : Why) (o : Option Nat) : (abortOpt S w o).stats = S.stats := by
  cases o with
  | none => rfl
  | some r => exact onRun_stats S r _ (abort_stat w)

theorem finish_stats (S : St) (r : Nat) : (finishRun S r).stats = S.stats := by
  unfold finishRun
  split
  · rfl
  · dsimp only
    have h1 : (S.onRun r fun x => { x with phase := .fin }).stats = S.stats := onRun_stats S r _ fun _ => rfl
    split
    · exact h1
    · split
      · exact (onRun_stats _ r _ (abort_stat _)).trans h1
      · split
        · exact (onRun_stats _ r _ (abort_stat _)).trans h1
        · exact h1

theorem start_stats (S : St) (r : Nat) : (startRun C S r).stats = S.stats := by
  unfold startRun
  split
  · rfl
  · split
    · rfl
    · dsimp only
      split
      · refine (finish_stats _ r).trans ((onRun_stats _ r _ ?_).trans (abortOpt_stats ..)); exact fun _ => rfl
      · refine (onRun_stats _ r _ ?_).trans (abortOpt_stats ..); exact fun _ => rfl

theorem launch_stats (S : St) (r : Nat) (cf : Cf) (cp : Option Nat) : (launch C S r cf cp).stats = S.stats := by
  unfold launch
  have h1 : (deactivate S cp).stats = S.stats := by
    cases cp with
    | none => rfl
    | some c => exact onRun_stats S c _ fun _ => rfl
  dsimp only
  split
  · exact (start_stats _ r).trans h1
  · exact h1

theorem run_stats (S : St) (node : Nat) (src : Src) (intro : Bool) (g : Got) (called : Bool) (cp : Option Nat) :
    (runTransition C S node src intro g called cp).stats = S.stats ++ [(node, src, intro, g, called, cp, S.now)] := by
  have h1 : (appended S (newRun S node src intro g called cp)).stats = S.stats ++ [(node, src, intro, g, called, cp, S.now)] := by
    unfold St.stats appended; simp only [List.map_append, List.map_cons, List.map_nil]; rfl
  rw [runTransition_eq]
  split
  · exact (launch_stats ..).trans h1
  · exact h1

theorem sweep_stats (S : St) : (sweep C S).stats = S.stats := by
  apply List.ext_getElem?
  intro r
  simp only [St.stats, List.getElem?_map, sweep_get]
  cases S.runs[r]? with
  | none => rfl
  | some x => simp only [Option.map_some]; split <;> simp [abort_stat]

theorem stepDue_stats (S : St) (r : Nat) : (stepDue C S r).stats = S.stats := by
  unfold stepDue
  split
  · rfl
  · split
    · rfl
    · split
      · exact start_stats S r
      · exact finish_stats S r
      · rfl

theorem frame_stats (S : St) (T : Rat) : (frame C S T).stats = S.stats := by
  have key : ∀ (l : List Nat) (S1 : St), (l.foldl (fun S r => sweep C (stepDue C S r)) S1).stats = S1.stats := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons r l ih => exact fun S1 => (ih _).trans ((sweep_stats _).trans (stepDue_stats S1 r))
  exact key _ _

/-- A step that appends only runs whose owner satisfies `P`. (sec-transition-run-record) -/
def Adds (P : Src → Prop) (S S' : St) : Prop := ∃ e, S'.stats = S.stats ++ e ∧ ∀ s ∈ e, P s.2.1

theorem Adds.of_eq {P : Src → Prop} {S S' : St} (h : S'.stats = S.stats) : Adds P S S' := ⟨[], by rw [h, List.append_nil], fun _ h => by cases h⟩
theorem Adds.trans {P : Src → Prop} {A B D : St} (h : Adds P A B) (g : Adds P B D) : Adds P A D := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨e', g1, g2⟩ := g
  exact ⟨e ++ e', by rw [g1, h1, List.append_assoc], fun s hs => (List.mem_append.1 hs).elim (h2 s) (g2 s)⟩

theorem Adds.fold {P : Src → Prop} {α : Type} {f : St → α → St} (hf : ∀ S a, Adds P S (f S a)) : ∀ (l : List α) (S : St), Adds P S (l.foldl f S)
  | [], _ => .of_eq rfl
  | a :: l, S => (hf S a).trans (Adds.fold hf l _)

/-- A run after such a step is an old one or satisfies `P`. -/
theorem Adds.old {P : Src → Prop} {S S' : St} (h : Adds P S S') {r : Nat} {y : Run} (hy : S'.runs[r]? = some y) : (∃ x, S.runs[r]? = some x ∧ stat x = stat y) ∨ P y.src := by
  obtain ⟨e, h1, h2⟩ := h
  have g : S'.stats[r]? = some (stat y) := by rw [St.stats, List.getElem?_map, hy]; rfl
  rw [h1] at g
  by_cases hr : r < S.stats.length
  · rw [List.getElem?_append_left hr, St.stats, List.getElem?_map] at g
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 g
    exact .inl ⟨x, hx, e⟩
  · rw [List.getElem?_append_right (by omega)] at g
    exact .inr (h2 _ (List.mem_of_getElem? g))

/-- The owner is an animation. (sec-animate-directive-runtime) -/
def Src.isAnim (s : Src) : Prop := ∃ b k f, s = .anim b k f
/-- The owner is a transition directive. (sec-transition-manager) -/
def Src.isDir (s : Src) : Prop := ∃ b k j, s = .dir b k j

theorem apply_stats (b : Nat) (par : Nat → Nat) (S : St) (m : Nat × Nat × (String → Dbl)) : (applyAnimation C b par S m).stats = S.stats ∨
    ∃ g, (applyAnimation C b par S m).stats = S.stats ++ [(m.2.1, .anim b m.1 m.2.2, true, g, true, none, S.now)] := by
  unfold applyAnimation
  split
  · exact .inl rfl
  · next it _ =>
    dsimp only
    have h1 := abortOpt_stats S .moved it.anim
    have n1 : (abortOpt S .moved it.anim).now = S.now := by cases it.anim <;> rfl
    split
    · exact .inl h1
    · split
      · exact .inl h1
      · next c _ =>
        refine .inr ⟨.now (.lib c), (run_stats ..).trans ?_⟩
        rw [show ∀ (T : St) (f : Item → Item), (T.onItem b m.1 m.2.1 f).stats = T.stats from fun _ _ => rfl, h1]
        show S.stats ++ [(m.2.1, _, _, _, _, _, (abortOpt S .moved it.anim).now)] = _
        rw [n1]

theorem apply_flips (b : Nat) (par : Nat → Nat) (S : St) (m : Nat × Nat × (String → Dbl)) : Adds Src.isAnim S (applyAnimation C b par S m) := by
  rcases apply_stats (C := C) b par S m with h | ⟨g, h⟩
  · exact .of_eq h
  · exact ⟨_, h, fun s hs => by rw [List.mem_singleton.1 hs]; exact ⟨_, _, _, rfl⟩⟩

theorem doTask_flips (S : St) (t : Task) : Adds Src.isAnim S (doTask C S t) := by
  unfold doTask
  split
  · split
    · exact .of_eq rfl
    · split
      · exact .of_eq rfl
      · split
        · exact .of_eq rfl
        · dsimp only
          split
          · refine .of_eq ((launch_stats ..).trans ((onRun_stats _ _ _ ?_).trans rfl)); exact fun _ => rfl
          · exact .of_eq ((onRun_stats _ _ _ (abort_stat _)).trans rfl)
  · split
    · exact .of_eq rfl
    · split
      · exact .of_eq rfl
      · split
        · exact .of_eq rfl
        · dsimp only; refine .of_eq (onRun_stats _ _ _ ?_); exact fun _ => rfl
  · split
    · exact .fold (apply_flips _ _) _ S
    · exact .of_eq rfl

/-- After the update of the blocks, a flush appends only runs of animations. (sec-flush) -/
theorem flush_flips (S : St) (want : Nat → List Nat) : Adds Src.isAnim (update C S want) (flush C S want) := by
  unfold flush
  dsimp only
  refine Adds.trans (B := drain C (update C S want)) ?_ (.of_eq ((frame_stats ..).trans (sweep_stats _)))
  have d1 : ∀ S : St, Adds Src.isAnim S (drain1 C S) := fun S => (Adds.of_eq rfl).trans (.fold doTask_flips S.tasks { S with tasks := [] })
  exact (d1 _).trans (d1 _)

/-- The run at the index after those of a state, if its fixed parts are appended there. -/
theorem stat_get {A B : St} {s : Nat × Src × Bool × Got × Bool × Option Nat × Rat} (h : A.stats ++ [s] <+: B.stats) : ∃ y, B.runs[A.runs.length]? = some y ∧ stat y = s := by
  obtain ⟨e, h⟩ := h
  have g : B.stats[A.runs.length]? = some s := by
    have hl : A.stats.length = A.runs.length := List.length_map ..
    rw [← h, List.append_assoc, ← hl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  rw [St.stats, List.getElem?_map] at g
  exact Option.map_eq_some_iff.1 g

/-! ### The run of a request -/

/-- The item of a request in the state in which it is performed. (sec-transitionin, sec-transitionout) -/
def lookup (S : St) (q : Req) : Option Item := if q.intro then (S.blocks q.blk).find q.key else (S.blocks q.blk).findOut q.key

/-- The state in which the function of the directive is called: the running intro of an `in:` directive has been
    aborted. (sec-transitionin) -/
def ready (S : St) (q : Req) (d : Dir) (m : Man) : St := if q.intro && !d.isOut then abortOpt S (.replaced S.runs.length) m.introRun else S

/-- The configuration of a request: the one that the manager has kept, or the result of the call of the function.
    (sec-gettransitionconfiguration) -/
def obtained (C : Ctx) (S : St) (q : Req) (d : Dir) (it : Item) : Got :=
  match (it.mans q.j).got with
  | some g => g
  | none => (callDir C (ready S q d (it.mans q.j)) it.node d q.key).2

theorem callDir_stats (S : St) (node : Nat) (d : Dir) (k : Nat) : (callDir C S node d k).1.stats = S.stats ∧ (callDir C S node d k).1.now = S.now := by
  unfold callDir; split <;> exact ⟨rfl, rfl⟩

/-- A request appends one run: with the element of the item, the configuration that it obtains, and as counterpart
    the last run in the other direction that the manager has recorded. (sec-transitionin, sec-transitionout) -/
theorem request_stats {S : St} {q : Req} {d : Dir} {it : Item} (hi : lookup S q = some it) (hd : (C.dirs q.blk)[q.j]? = some d) (h : (q.intro && !d.isIn) = false) :
    (request C S q).stats = S.stats ++ [(it.node, .dir q.blk q.key q.j, q.intro, obtained C S q d it, (it.mans q.j).got.isNone,
      if q.intro then (it.mans q.j).outroRun else (it.mans q.j).introRun, S.now)] := by
  have hi : (if q.intro then (S.blocks q.blk).find q.key else (S.blocks q.blk).findOut q.key) = some it := hi
  unfold request
  dsimp only
  rw [hi, hd]
  dsimp only
  rw [h, ite_eq_right Bool.false_ne_true]
  have r1 : (ready S q d (it.mans q.j)).stats = S.stats ∧ (ready S q d (it.mans q.j)).now = S.now := by
    unfold ready; split
    · exact ⟨abortOpt_stats .., by cases (it.mans q.j).introRun <;> rfl⟩
    · exact ⟨rfl, rfl⟩
  have r2 : (if (q.intro && !d.isOut) = true then abortOpt S (.replaced S.runs.length) (it.mans q.j).introRun else S) = ready S q d (it.mans q.j) := rfl
  rw [r2]
  unfold obtained
  generalize ready S q d (it.mans q.j) = S1 at *
  rw [run_stats]
  cases (it.mans q.j).got with
  | some g => dsimp only; show S1.stats ++ [(_, _, _, _, _, _, S1.now)] = _; rw [r1.1, r1.2]
  | none =>
    dsimp only
    obtain ⟨c1, c2⟩ := callDir_stats (C := C) S1 it.node d q.key
    show (callDir C S1 it.node d q.key).1.stats ++ [(_, _, _, _, _, _, (callDir C S1 it.node d q.key).1.now)] = _
    rw [c1, c2, r1.1, r1.2]

/-- A request appends at most a run of its directive. -/
theorem request_dirs (S : St) (q : Req) : Adds Src.isDir S (request C S q) := by
  cases hi : lookup S q with
  | none =>
    have hi : (if q.intro then (S.blocks q.blk).find q.key else (S.blocks q.blk).findOut q.key) = none := hi
    have : request C S q = S := by unfold request; dsimp only; rw [hi]
    rw [this]; exact .of_eq rfl
  | some it =>
    cases hd : (C.dirs q.blk)[q.j]? with
    | none =>
      have : request C S q = S := by unfold request; dsimp only; split <;> simp_all
      rw [this]; exact .of_eq rfl
    | some d =>
      cases h : q.intro && !d.isIn with
      | false => exact ⟨_, request_stats hi hd h, fun s hs => by rw [List.mem_singleton.1 hs]; exact ⟨_, _, _, rfl⟩⟩
      | true =>
        have hi : (if q.intro then (S.blocks q.blk).find q.key else (S.blocks q.blk).findOut q.key) = some it := hi
        have : request C S q = abortOpt S .resumed (it.mans q.j).outroRun := by
          unfold request; dsimp only; rw [hi, hd]; dsimp only; rw [h, ite_eq_left rfl]
        rw [this]; exact .of_eq (abortOpt_stats ..)

theorem request_prefix (S : St) (q : Req) : S.stats <+: (request C S q).stats := by obtain ⟨e, h, _⟩ := request_dirs (C := C) S q; exact ⟨e, h.symm⟩

theorem prefix_fold {α : Type} {f : St → α → St} (hf : ∀ S a, S.stats <+: (f S a).stats) : ∀ (l : List α) (S : St), S.stats <+: (l.foldl f S).stats
  | [], _ => List.prefix_refl _
  | a :: l, S => (hf S a).trans (prefix_fold hf l _)

/-! ### The moment of a request -/

/-- `S0` is the state in which a flush of `S` performs the request `q`: while the block of the item is updated, right
    after its DOM and before the later blocks (TransitionIn of the items that are selected again, then
    TransitionOut), or, for a new item, when the DOM of all blocks has been updated. (sec-flush, sec-maybescheduleintro) -/
inductive During (C : Ctx) (S : St) (want : Nat → List Nat) (q : Req) : St → Prop where
  | update {l1 l2 : List Req} (hb : q.blk < C.n) (h : updReqs C S q.blk (want q.blk) = l1 ++ q :: l2) :
      During C S want q (l1.foldl (request C) (updDom C q.blk (want q.blk) ((List.range q.blk).foldl (updBlock C want) S)))
  | new {l1 l2 : List Req} (h : ((List.range C.n).flatMap fun b => newReqs C S b (want b)) = l1 ++ q :: l2) :
      During C S want q (l1.foldl (request C) ((List.range C.n).foldl (updBlock C want) S))

/-- The manager of the directive of a request before the flush; a new item has a new one. (sec-transition-manager) -/
def manBefore (C : Ctx) (S : St) (want : Nat → List Nat) (q : Req) : Man :=
  if q.intro then (itemFor C S q.blk (want q.blk) q.key).mans q.j
  else match (S.blocks q.blk).find q.key with
    | some i => i.mans q.j
    | none => Man.new

theorem kept_eq (S : St) (want : Nat → List Nat) (q : Req) : kept C S want q = (manBefore C S want q).got := by
  unfold kept manBefore
  split
  · rfl
  · cases (S.blocks q.blk).find q.key <;> rfl

theorem range_split {b n : Nat} (h : b < n) : ∃ l, List.range n = List.range b ++ b :: l := by
  refine ⟨(List.range (n - b - 1)).map (b + 1 + ·), ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = b + (1 + m) := ⟨n - b - 1, by omega⟩
  rw [List.range_add, List.range_add]
  simp [Nat.add_assoc]

theorem updDom_stats (S : St) (b : Nat) (ks : List Nat) : (updDom C b ks S).stats = S.stats := rfl

theorem updBlock_prefix (want : Nat → List Nat) (S : St) (b : Nat) : S.stats <+: (updBlock C want S b).stats :=
  prefix_fold request_prefix _ (updDom C b (want b) S)

/-- The update of a flush makes only runs of directives. -/
theorem update_dirs (S : St) (want : Nat → List Nat) : Adds Src.isDir S (update C S want) := by
  unfold update
  dsimp only
  refine Adds.trans (.trans (.fold (fun S b => ?_) _ S) (.fold request_dirs _ _)) (.of_eq (sweep_stats _))
  exact .fold request_dirs _ (updDom C b (want b) S)

theorem updBlocks_other (want : Nat → List Nat) {S : St} (h : Rest C S) (hw : ∀ b, (want b).Nodup) (b : Nat) :
    ((List.range b).foldl (updBlock C want) S).blocks b = S.blocks b := by
  obtain ⟨m0, e0⟩ := rest_mid h
  obtain ⟨_, _, u, _⟩ := Upd.all hw m0 e0 h.tasks b
  exact u.rest b (Nat.le_refl _)

theorem During.prefix {S S0 : St} (h : Rest C S) {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) {q : Req} (m : During C S want q S0) :
    S.stats <+: S0.stats ∧ (request C S0 q).stats <+: (Pkg21StdlibMotion06.update C S want).stats := by
  unfold Pkg21StdlibMotion06.update
  dsimp only
  rw [sweep_stats]
  cases m with
  | @update l1 l2 hb hr =>
    have e := updBlocks_other want h hw q.blk
    have hr' : updReqs C ((List.range q.blk).foldl (updBlock C want) S) q.blk (want q.blk) = l1 ++ q :: l2 := by
      rw [show updReqs C ((List.range q.blk).foldl (updBlock C want) S) q.blk (want q.blk) = updReqs C S q.blk (want q.blk) by unfold updReqs; rw [e]]; exact hr
    refine ⟨(prefix_fold (updBlock_prefix want) _ S).trans (prefix_fold request_prefix _ (updDom C q.blk (want q.blk) _)), ?_⟩
    refine List.IsPrefix.trans ?_ (prefix_fold request_prefix _ _)
    obtain ⟨l, hl⟩ := range_split hb
    rw [hl, List.foldl_append, List.foldl_cons]
    refine List.IsPrefix.trans ?_ (prefix_fold (updBlock_prefix want) l _)
    rw [show updBlock C want ((List.range q.blk).foldl (updBlock C want) S) q.blk = (updReqs C ((List.range q.blk).foldl (updBlock C want) S) q.blk (want q.blk)).foldl (request C)
      (updDom C q.blk (want q.blk) ((List.range q.blk).foldl (updBlock C want) S)) from rfl, hr', List.foldl_append, List.foldl_cons]
    exact prefix_fold request_prefix _ _
  | new hr =>
    refine ⟨(prefix_fold (updBlock_prefix want) _ S).trans (prefix_fold request_prefix _ _), ?_⟩
    rw [hr, List.foldl_append, List.foldl_cons]
    exact prefix_fold request_prefix _ _

/-- Requests before one in a list of requests for different directives, performed: the item of the next request is
    there, with the manager that it had. -/
theorem moment {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {S : St} (h : Mid C M I0 D [] none S) (he : Ent C S) {l1 l2 : List Req} {q : Req}
    (hp : (l1 ++ q :: l2).Pairwise Apart) (ha : ∀ x ∈ l1 ++ q :: l2, ¬ Asked D x.blk x.key x.j) (ho : ∀ x ∈ l1 ++ q :: l2, ∃ d, ReqOk C I0 S x d) :
    let S0 := l1.foldl (request C) S
    S0.now = S.now ∧ ∃ it, lookup S0 q = some it ∧ it.key = q.key ∧ it.node = (I0 q.blk q.key).node ∧ it.mans q.j = (I0 q.blk q.key).mans q.j ∧
      (if q.intro then it ∈ (S0.blocks q.blk).shown else it ∈ (S0.blocks q.blk).leaving) ∧ Core C S0 := by
  intro S0
  rw [List.pairwise_append] at hp
  obtain ⟨D', m, hD, _, sk, n, _⟩ := h.requests l1 D S he hp.1 (fun x hx => ha x (List.mem_append_left _ hx)) fun x hx => ho x (List.mem_append_left _ hx)
  have hq : q ∈ l1 ++ q :: l2 := List.mem_append_right _ List.mem_cons_self
  have na : ¬ Asked D' q.blk q.key q.j := fun ⟨x, hx, e1, e2, e3⟩ => by
    rcases (hD x).1 hx with hx | hx
    · exact hp.2.2 x hx q List.mem_cons_self ⟨e1, e2, e3⟩
    · exact ha q hq ⟨x, hx, e1, e2, e3⟩
  obtain ⟨d, hd, hr⟩ := ho q hq
  refine ⟨n, ?_⟩
  unfold lookup
  cases hi : q.intro with
  | true =>
    rw [hi, ite_eq_left rfl] at hr
    obtain ⟨n, hn⟩ := hr
    rw [← sk.shown] at hn
    obtain ⟨i, hi, e⟩ := List.mem_map.1 hn
    have e : i.key = q.key := congrArg Prod.fst e
    obtain ⟨b1, b2, _⟩ := m.base q.blk i (mem_items.2 (.inl hi))
    rw [e] at b1 b2
    exact ⟨i, by rw [ite_eq_left rfl, ← e]; exact m.core.bi.find hi, e, b1, b2 q.j na, hi, m.core⟩
  | false =>
    rw [hi, ite_eq_right Bool.false_ne_true] at hr
    obtain ⟨_, ⟨n, hn⟩, _⟩ := hr
    rw [← sk.out] at hn
    obtain ⟨i, hi, e⟩ := List.mem_map.1 hn
    have e : i.key = q.key := congrArg Prod.fst e
    obtain ⟨b1, b2, _⟩ := m.base q.blk i (mem_items.2 (.inr hi))
    rw [e] at b1 b2
    exact ⟨i, by rw [ite_eq_right Bool.false_ne_true, ← e]; exact m.core.bi.findOut hi, e, b1, b2 q.j na, hi, m.core⟩

/-- The manager of a requested directive after the update of the DOM of its block is the one before the flush. -/
theorem upd_man {S S' : St} (h : BI S') {want : Nat → List Nat} {q : Req} {d : Dir} (e : S'.blocks q.blk = S.blocks q.blk) (hks : (want q.blk).Nodup)
    (hd : (C.dirs q.blk)[q.j]? = some d) (I0 : Nat → Nat → Item) (h0 : BI S) (hq : q ∈ updReqs C S q.blk (want q.blk)) :
    (setItems C S' q.blk (want q.blk) I0 q.blk q.key).mans q.j = (manBefore C S want q) := by
  have bi1 := updDom_bi C h q.blk (want q.blk) hks
  have I1 : ∀ i ∈ ((updDom C q.blk (want q.blk) S').blocks q.blk).items, setItems C S' q.blk (want q.blk) I0 q.blk i.key = i := fun i hi => by
    unfold setItems; rw [ite_eq_left rfl]; exact itemAt_eq bi1 hi
  obtain ⟨_, d', hd', hc⟩ := mem_updReqs.1 hq
  obtain rfl := Option.some.inj (hd.symm.trans hd')
  unfold manBefore
  rcases hc with ⟨hi, h1, _, _⟩ | ⟨hi, h1, ho, i, hs, hk⟩
  · rw [hi, ite_eq_left rfl]
    have m : itemFor C S' q.blk (want q.blk) q.key ∈ ((updDom C q.blk (want q.blk) S').blocks q.blk).shown := by
      rw [updDom_self]; exact List.mem_map.2 ⟨q.key, h1, rfl⟩
    have e1 := I1 _ (mem_items.2 (.inl m))
    rw [itemFor_key] at e1
    rw [e1, itemFor_congr q.blk _ q.key e]
  · rw [hi, ite_eq_right Bool.false_ne_true]
    have m : i.leave (C.dirs q.blk) S'.groups ∈ ((updDom C q.blk (want q.blk) S').blocks q.blk).leaving := by
      rw [updDom_self, e]
      exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hs, by rw [hk]; simpa using h1⟩, rfl⟩)
    have e1 := I1 _ (mem_items.2 (.inr m))
    rw [show (i.leave (C.dirs q.blk) S'.groups).key = i.key from rfl, hk] at e1
    have hf := h0.find hs
    rw [hk] at hf
    rw [e1, hf]
    simp [Item.leave, hd, ho]

/-- Every request of a flush is performed in one state of the flush, and its item is then there, with the manager that
    it had before the flush. (sec-flush) -/
theorem asked_at {S : St} (h : Rest C S) {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) {q : Req} {d : Dir} (hq : Asks C S want q d) :
    ∃ S0 it, During C S want q S0 ∧ S0.now = S.now ∧ lookup S0 q = some it ∧ it.key = q.key ∧ it.mans q.j = manBefore C S want q ∧
      (if q.intro then it ∈ (S0.blocks q.blk).shown else it ∈ (S0.blocks q.blk).leaving) ∧ Core C S0 := by
  obtain ⟨m0, e0⟩ := rest_mid h
  obtain ⟨I, D, S1, N, N1, N2, f⟩ := flush_parts h hw
  obtain ⟨hb, hr⟩ := (f.asked q).1 ((f.asks q d hq.2.1 hq.2.2.1).2 hq)
  rcases hr with hr | hr
  · obtain ⟨I1, D1, u, hD⟩ := Upd.all hw m0 e0 h.tasks q.blk
    have e := u.rest q.blk (Nat.le_refl _)
    have er : updReqs C ((List.range q.blk).foldl (updBlock C want) S) q.blk (want q.blk) = updReqs C S q.blk (want q.blk) := by unfold updReqs; rw [e]
    have ne : ∀ x ∈ D1, x.blk ≠ q.blk := fun x hx => by have := ((hD x).1 hx).1; omega
    obtain ⟨m1, e1⟩ := u.mid.updDom u.ent q.blk (want q.blk) (hw q.blk) ne
    obtain ⟨l1, l2, hl⟩ := List.append_of_mem hr
    obtain ⟨n, it, a1, a2, a3, a4, a5⟩ := moment m1 e1 (l1 := l1) (l2 := l2) (q := q) (by rw [← hl, ← er]; exact updReqs_apart u.mid.core.bi q.blk _ (hw _))
      (fun x hx ⟨y, hy, e1, _⟩ => ne y hy (e1.trans (mem_updReqs.1 (hl ▸ hx)).1))
      (fun x hx => updReqs_ok u.mid.core.bi I1 q.blk _ (hw _) (by rw [er, hl]; exact hx))
    exact ⟨_, it, .update hb hl, n.trans u.now, a1, a2, a4.trans (upd_man u.mid.core.bi e (hw _) hq.2.1 I1 h.core.bi hr), a5⟩
  · obtain ⟨I1, D1, u, hD⟩ := Upd.all hw m0 e0 h.tasks C.n
    obtain ⟨mem, ap, na, ok⟩ := u.new_ok hw hD
    obtain ⟨l1, l2, hl⟩ := List.append_of_mem ((mem q).2 ⟨hb, hr⟩)
    obtain ⟨n, it, a1, a2, a3, a4, a5⟩ := moment u.mid u.ent (l1 := l1) (l2 := l2) (q := q) (by rw [← hl]; exact ap) (by rw [← hl]; exact na) (by rw [← hl]; exact ok)
    refine ⟨_, it, .new hl, n.trans u.now, a1, a2, a4.trans ?_, a5⟩
    obtain ⟨_, hi, hk, _⟩ := mem_newReqs.1 hr
    unfold manBefore
    rw [hi, ite_eq_left rfl, (u.mans q.blk hb q.key hk).1]

/-- The run that a flush makes for a request, and what it records: the element of the item, the configuration obtained in
    the state `S0` in which the request is performed, and as counterpart the run in the other direction that the manager had
    recorded. (sec-transitionin, sec-transitionout, sec-gettransitionconfiguration) -/
theorem run_made {S : St} (h : Rest C S) {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) {q : Req} {d : Dir} (hq : Asks C S want q d) :
    ∃ r x S0 it, RunOf C S (Pkg21StdlibMotion06.flush C S want) want q r x ∧ During C S want q S0 ∧ S0.now = S.now ∧ lookup S0 q = some it ∧
      it.key = q.key ∧ it.node = x.node ∧ x.node ∈ (S0.blocks q.blk).dom ∧ it.mans q.j = manBefore C S want q ∧ x.got = obtained C S0 q d it ∧
      (x.cp = if q.intro then (manBefore C S want q).outroRun else (manBefore C S want q).introRun) ∧
      (if q.intro then it ∈ (S0.blocks q.blk).shown else it ∈ (S0.blocks q.blk).leaving) ∧ Core C S0 := by
  obtain ⟨S0, it, a1, a2, a3, a4, a5, a6, a7⟩ := asked_at h hw hq
  obtain ⟨I, D, S1, N, N1, N2, f⟩ := flush_parts h hw
  obtain ⟨r, x, hr⟩ := f.made h hq
  have hin : (q.intro && !d.isIn) = false := by
    have := hq.2.2.1
    cases hi : q.intro with
    | true => rw [hi] at this; simpa using this
    | false => rfl
  have st := request_stats a3 hq.2.1 hin
  obtain ⟨p1, p2⟩ := a1.prefix h hw
  rw [← f.updated, st] at p2
  have hl : S.runs.length ≤ S0.runs.length := by have := p1.length_le; simpa [St.stats] using this
  obtain ⟨y, hy, e⟩ := stat_get p2
  unfold stat at e
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, _, e4, _, e6, _⟩ := e
  obtain rfl := f.same hr hl hy e2
  obtain rfl := Option.some.inj (hy.symm.trans hr.2.1)
  obtain ⟨z, hz, k⟩ := hr.mono (f.le2.1.trans f.le2.2.1) f.le2.2.2.2.2.1
  refine ⟨_, z, S0, it, hz, a1, a2, a3, a4, e1.symm.trans k.node.symm, ?_, a5, k.got.trans e4, (k.cp.trans e6).trans (by rw [a5]), a6, a7⟩
  rw [k.node, e1]
  refine a7.bi.dom q.blk it.id (mem_ids.2 ⟨it, ?_, rfl⟩)
  split at a6
  · exact mem_items.2 (.inl a6)
  · exact mem_items.2 (.inr a6)

end Pkg21StdlibMotion06
end SvelteRender
