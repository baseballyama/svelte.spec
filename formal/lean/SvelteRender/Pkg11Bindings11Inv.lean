/-
  Annex D.6 (SvelteRender), work package 11-bindings-11: what programs and calls leave as it is (`Fr`), and the invariant of a page
  (`Inv`): the order of the entries of the log, the listeners, and the tasks that wait. `reach`: every page that `run` gives satisfies it.
-/
import SvelteRender.Pkg11Bindings11
import SvelteRender.Pkg11Bindings11Heap

namespace SvelteRender.Pkg11Bindings11

open SvelteReactivity (Sig Dep fset)
open SvelteReactivity.Values
open SvelteReactivity.Pkg05DerivedEffects02

set_option linter.unusedSectionVars false

variable {P : Type} [DecidableEq P] {S : Sys P}

/-! ## The frame of programs -/

/-- An entry that a program may add when the listeners are `lis`: it is of the program, or a call of [[Set]] by the listener of a binding. -/
def Ev.Inner (lis : Nat → List (String × Lis)) : Ev P → Prop
  | .tracking _ | .print _ | .handler _ _ => True
  | .set e i _ => ∃ t, (t, Lis.bind i) ∈ lis e
  | _ => False

/-- `g'` is `g` after a program that added the entries `l`: everything but the program state, the run record and the log is the same, and outside of any
  reaction `$effect.tracking()` is false. -/
structure Fr (g g' : G P) (l : List (Ev P)) : Prop where
  heap : PL g.st g'.st
  active : g'.active = g.active
  lis : g'.lis = g.lis
  wait : g'.wait = g.wait
  done : g'.done = g.done
  dead : g'.dead = g.dead
  prev : g'.prev = g.prev
  effs : g'.effs = g.effs
  ran : g'.ran = g.ran
  deps : g'.deps = g.deps
  runs : g'.runs = g.runs
  warned : g'.warned = g.warned
  log : g'.log = g.log ++ l
  inner : ∀ x ∈ l, x.Inner g.lis
  untracked : g.active = .none → ∀ b, Ev.tracking b ∈ l → b = false

theorem Fr.refl (g : G P) : Fr g g [] :=
  ⟨PL.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp⟩

theorem Fr.trans {a b c : G P} {l m : List (Ev P)} (h : Fr a b l) (k : Fr b c m) : Fr a c (l ++ m) where
  heap := h.heap.trans k.heap
  active := k.active.trans h.active
  lis := k.lis.trans h.lis
  wait := k.wait.trans h.wait
  done := k.done.trans h.done
  dead := k.dead.trans h.dead
  prev := k.prev.trans h.prev
  effs := k.effs.trans h.effs
  ran := k.ran.trans h.ran
  deps := k.deps.trans h.deps
  runs := k.runs.trans h.runs
  warned := k.warned.trans h.warned
  log := by rw [k.log, h.log, List.append_assoc]
  inner := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.inner x hx
    · have := k.inner x hx; rwa [h.lis] at this
  untracked := by
    intro ha b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact h.untracked ha b hb
    · exact k.untracked (h.active.trans ha) b hb

/-- A change of the program state and of the run record only. -/
theorem Fr.state (g : G P) (st : St P) (r : Run P) (hp : PL g.st st) : Fr g { g with st := st, run := r } [] :=
  ⟨hp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp⟩

theorem Fr.note (g : G P) {x : Ev P} (hx : x.Inner g.lis) (ht : g.active = .none → ∀ b, x = .tracking b → b = false) : Fr g (g.note x) [x] :=
  ⟨PL.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simpa using hx, by
    intro ha b hb; exact ht ha b (List.mem_singleton.1 hb).symm⟩

/-- What a dispatch leaves: also the run record, and nothing that runs in it is tracked, whatever is running. (bind.runtime.set-untracked) -/
structure FrFire (g g' : G P) : Prop where
  run : g'.run = g.run
  fr : ∃ l, Fr g g' l ∧ ∀ b, Ev.tracking b ∈ l → b = false

theorem FrFire.refl (g : G P) : FrFire g g := ⟨rfl, [], Fr.refl g, by simp⟩

theorem FrFire.trans {a b c : G P} (h : FrFire a b) (k : FrFire b c) : FrFire a c := by
  obtain ⟨l, hl, tl⟩ := h.fr
  obtain ⟨m, hm, tm⟩ := k.fr
  refine ⟨k.run.trans h.run, l ++ m, hl.trans hm, fun x hx => ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact tl x hx
  · exact tm x hx

/-- What the calls of a page must satisfy. -/
structure CallOK (call : Call P → G P → G P × Cmp P) : Prop where
  fr : ∀ c g, ∃ l, Fr g (call c g).1 l
  fire : ∀ e t g, FrFire g (call (.fire e t) g).1

theorem prim_fr (a : Act P) (g : G P) : Fr g (prim S a g).1 [] := Fr.state g _ _ (step_pl _ (upd_pl _) _ _ _ _)

theorem doAct_fr {call : Call P → G P → G P × Cmp P} (hc : CallOK call) (a : Act P) (g : G P) : ∃ l, Fr g (doAct S call a g).1 l := by
  unfold doAct
  split
  · split
    · exact hc.fr _ _
    · exact ⟨_, prim_fr _ _⟩
  · split
    · exact hc.fr _ _
    · exact ⟨_, prim_fr _ _⟩
  · exact ⟨_, prim_fr _ _⟩

theorem exec_fr {call : Call P → G P → G P × Cmp P} (hc : CallOK call) : ∀ (c : Cmd P) (g : G P), ∃ l, Fr g (exec S call c g).1 l
  | .ret _, g => ⟨[], Fr.refl g⟩
  | .throw _, g => ⟨[], Fr.refl g⟩
  | .act a k, g => by
    obtain ⟨l, hl⟩ := doAct_fr (S := S) hc a g
    obtain ⟨m, hm⟩ := exec_fr hc (k (doAct S call a g).2) (doAct S call a g).1
    exact ⟨_, hl.trans hm⟩
  | .tracking k, g => by
    obtain ⟨m, hm⟩ := exec_fr hc (k (g.active != .none)) (g.note (.tracking (g.active != .none)))
    refine ⟨_, (Fr.note g (x := .tracking (g.active != .none)) trivial ?_).trans hm⟩
    intro ha b hb; injection hb with hb; rw [← hb, ha]; rfl
  | .fire e t k, g => by
    obtain ⟨l, hl⟩ := hc.fr (.fire e t) g
    obtain ⟨m, hm⟩ := exec_fr hc k (call (.fire e t) g).1
    exact ⟨_, hl.trans hm⟩
  | .log v k, g => by
    obtain ⟨m, hm⟩ := exec_fr hc k (g.note (.print v))
    exact ⟨_, (Fr.note g (x := .print v) trivial (by simp)).trans hm⟩

/-- Something that runs outside of any reaction is a dispatch for what runs around it. -/
theorem outside_fr {α : Type} {f : G P → G P × α} (g : G P)
    (h : ∃ l, Fr { g with active := .none, run := {} } (f { g with active := .none, run := {} }).1 l) : FrFire g (outside f g).1 := by
  obtain ⟨l, hl⟩ := h
  refine ⟨rfl, l, ⟨hl.heap, rfl, hl.lis, hl.wait, hl.done, hl.dead, hl.prev, hl.effs, hl.ran, hl.deps, hl.runs, hl.warned, hl.log, hl.inner, ?_⟩, ?_⟩
  · intro _; exact hl.untracked rfl
  · exact hl.untracked rfl

theorem bSet_fr {call : Call P → G P → G P × Cmp P} (hc : CallOK call) {e i : Nat} (b : Bind P) (v : JV P) (g : G P)
    (hi : ∃ t, (t, Lis.bind i) ∈ g.lis e) : ∃ l, Fr g (bSet S call e i b v g).1 (.set e i v :: l) := by
  obtain ⟨m, hm⟩ := exec_fr (S := S) hc (S.setC b v) (g.note (.set e i v))
  exact ⟨m, (Fr.note g (x := .set e i v) hi (by simp)).trans hm⟩

theorem callLis_fr {call : Call P → G P → G P × Cmp P} (hc : CallOK call) {e : Nat} {l : Lis} (g : G P) (hl : ∃ t, (t, l) ∈ g.lis e) :
    FrFire g (callLis S call e l g) := by
  unfold callLis
  split
  · split
    · rename_i i _ b _
      refine outside_fr g ?_
      obtain ⟨m, hm⟩ := bSet_fr (S := S) (i := i) hc b (b.kind.read S e { g with active := .none, run := {} }) { g with active := .none, run := {} } hl
      exact ⟨_, hm⟩
    · exact FrFire.refl g
  · split
    · rename_i i _ t h _
      refine outside_fr g ?_
      obtain ⟨m, hm⟩ := exec_fr (S := S) hc h (({ g with active := .none, run := {} } : G P).note (.handler e i))
      exact ⟨_, (Fr.note _ (x := .handler e i) trivial (by simp)).trans hm⟩
    · exact FrFire.refl g

theorem calls_fr {call : Call P → G P → G P × Cmp P} (hc : CallOK call) {e : Nat} : ∀ (ls : List Lis) (g : G P), (∀ l ∈ ls, ∃ t, (t, l) ∈ g.lis e) →
    FrFire g (ls.foldl (fun g l => callLis S call e l g) g)
  | [], g, _ => FrFire.refl g
  | l :: ls, g, h => by
    have h1 := callLis_fr (S := S) hc g (h l List.mem_cons_self)
    refine h1.trans (calls_fr hc ls _ fun x hx => ?_)
    obtain ⟨_, hf, _⟩ := h1.fr
    rw [hf.lis]; exact h x (List.mem_cons_of_mem _ hx)

theorem mem_listeners {g : G P} {e : Nat} {t : String} {l : Lis} : l ∈ g.listeners e t ↔ (t, l) ∈ g.lis e := by
  unfold G.listeners
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨t', l'⟩, hm, he⟩
    simp only at he
    split at he
    · rename_i ht; cases he; exact ht ▸ hm
    · cases he
  · intro h; exact ⟨(t, l), h, by simp⟩

theorem callN_ok : ∀ n, CallOK (callN S n)
  | 0 => by
    refine ⟨fun c g => ⟨[], ?_⟩, fun e t g => ⟨rfl, [], ?_, by simp⟩⟩
    · exact Fr.state g _ g.run (throwErr_pl _ _ _)
    · exact Fr.state g _ g.run (throwErr_pl _ _ _)
  | n + 1 => by
    have ih := callN_ok n
    have hf : ∀ e t (g : G P), FrFire g (callN S (n + 1) (.fire e t) g).1 := fun e t g =>
      calls_fr (S := S) ih (g.listeners e t) g (fun l hl => ⟨t, mem_listeners.1 hl⟩)
    refine ⟨fun c g => ?_, hf⟩
    cases c with
    | fire e t => obtain ⟨l, hl, _⟩ := (hf e t g).fr; exact ⟨l, hl⟩
    | get o key =>
      simp only [callN]
      split
      · exact exec_fr ih _ _
      · exact ⟨[], Fr.refl g⟩
    | set o key v =>
      simp only [callN]
      split
      · exact exec_fr ih _ _
      · exact ⟨[], Fr.refl g⟩

/-! ## The order of the tasks -/

/-- What must have run before a task: the attributes before a binding, the bindings before an event attribute. -/
def Sys.before (S : Sys P) : Task → List Task
  | .bind e _ => [.attrs e]
  | .on e _ => (((S.els[e]?).map (·.binds)).getD []).map (Task.bind e)
  | _ => []

/-- A task has run, according to the log. -/
def Met (log : List (Ev P)) : Task → Prop
  | .attrs e => .attrs e ∈ log
  | .bind e i => .setup e i ∈ log
  | _ => True

/-- In the list of tasks, what must have run before a task has run, or comes earlier (`d`: the earlier ones). -/
def Rdy (S : Sys P) (log : List (Ev P)) : List Task → List Task → Prop
  | _, [] => True
  | d, t :: ts => (∀ p ∈ S.before t, Met log p ∨ p ∈ d) ∧ Rdy S log (t :: d) ts

theorem Rdy.mono {log log' : List (Ev P)} (hl : ∀ p, Met log p → Met log' p) : ∀ {l d d' : List Task}, (∀ p ∈ d, p ∈ d' ∨ Met log' p) →
    Rdy S log d l → Rdy S log' d' l
  | [], _, _, _, _ => trivial
  | t :: ts, d, d', hd, h => by
    refine ⟨fun p hp => ?_, Rdy.mono hl ?_ h.2⟩
    · rcases h.1 p hp with h1 | h1
      · exact .inl (hl p h1)
      · rcases hd p h1 with h2 | h2
        · exact .inr h2
        · exact .inl h2
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact .inl List.mem_cons_self
      · rcases hd p hp with h2 | h2
        · exact .inl (List.mem_cons_of_mem _ h2)
        · exact .inr h2

theorem Rdy.append {log : List (Ev P)} : ∀ {a b d : List Task}, Rdy S log d (a ++ b) ↔ Rdy S log d a ∧ Rdy S log (a.reverse ++ d) b
  | [], b, d => by simp [Rdy]
  | t :: a, b, d => by
    simp only [List.cons_append, Rdy, Rdy.append (a := a), List.reverse_cons, List.append_assoc, List.nil_append, and_assoc]

/-- A task that has run is taken out of the list. -/
theorem Rdy.remove {log log' : List (Ev P)} {w ts : List Task} {t : Task} (h : Rdy S log [] (w ++ t :: ts)) (hl : ∀ p, Met log p → Met log' p)
    (ht : Met log' t) : Rdy S log' [] (w ++ ts) := by
  rw [Rdy.append] at h ⊢
  refine ⟨h.1.mono hl (by simp), h.2.2.mono hl ?_⟩
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact .inr ht
  · exact .inl hp

/-! ### The steps that a task needs -/

theorem needOf_fold (names : List Sig) : ∀ (l : List ((List Sig × Cmd P) × Nat)) (m : Nat),
    m ≤ l.foldl (fun m x => if x.1.1.any (fun s => names.contains s) then max m (x.2 + 1) else m) m ∧
    (∀ x ∈ l, (∃ s ∈ x.1.1, s ∈ names) → x.2 < l.foldl (fun m x => if x.1.1.any (fun s => names.contains s) then max m (x.2 + 1) else m) m)
  | [], m => ⟨Nat.le_refl _, by simp⟩
  | y :: l, m => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := needOf_fold names l (if y.1.1.any (fun s => names.contains s) then max m (y.2 + 1) else m)
    refine ⟨Nat.le_trans ?_ h1, fun x hx hs => ?_⟩
    · split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _
    · rcases List.mem_cons.1 hx with rfl | hx
      · refine Nat.lt_of_lt_of_le ?_ h1
        obtain ⟨s, hs1, hs2⟩ := hs
        rw [ite_eq_left (List.any_eq_true.2 ⟨s, hs1, by simpa using hs2⟩)]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
      · exact h2 x hx hs

/-- A step that declares or assigns a variable among `names` is needed. (sec-async-script-steps) -/
theorem lt_needOf {names : List Sig} {k : Nat} {x : List Sig × Cmd P} (hk : S.steps[k]? = some x) {s : Sig} (h1 : s ∈ x.1) (h2 : s ∈ names) :
    k < S.needOf names := by
  refine (needOf_fold names S.steps.zipIdx 0).2 (x, k) ?_ ⟨s, h1, h2⟩
  rw [List.mem_zipIdx_iff_getElem?]; exact hk

theorem needOf_mono {a b : List Sig} (h : ∀ s ∈ a, s ∈ b) : S.needOf a ≤ S.needOf b := by
  suffices ∀ (l : List ((List Sig × Cmd P) × Nat)) (m n : Nat), m ≤ n →
      l.foldl (fun m x => if x.1.1.any (fun s => a.contains s) then max m (x.2 + 1) else m) m ≤
      l.foldl (fun m x => if x.1.1.any (fun s => b.contains s) then max m (x.2 + 1) else m) n from this _ _ _ (Nat.le_refl _)
  intro l
  induction l with
  | nil => intro m n h; exact h
  | cons y l ih =>
    intro m n hmn
    simp only [List.foldl_cons]
    refine ih _ _ ?_
    by_cases h1 : y.1.1.any (fun s => a.contains s) = true
    · have h2 : y.1.1.any (fun s => b.contains s) = true := by
        obtain ⟨s, hs, hc⟩ := List.any_eq_true.1 h1
        exact List.any_eq_true.2 ⟨s, hs, by simpa using h s (by simpa using hc)⟩
      rw [ite_eq_left h1, ite_eq_left h2]; omega
    · rw [ite_eq_right h1]
      split
      · exact Nat.le_trans hmn (Nat.le_max_left _ _)
      · exact hmn

theorem bindAt_mem {e i : Nat} {el : Elem P} (he : S.els[e]? = some el) (hi : i ∈ el.binds) : ∃ b, S.bindAt e i = some b ∧ Item.bind b ∈ el.items := by
  unfold Elem.binds at hi
  obtain ⟨_, h⟩ := List.mem_filter.1 hi
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
  refine ⟨b, by simp [Sys.bindAt, he, hb], ?_⟩
  unfold Elem.bindAt at hb
  split at hb
  · rename_i b' hm; cases hb; exact List.mem_of_getElem? hm
  · cases hb

theorem mem_binds {e i : Nat} {b : Bind P} (h : S.bindAt e i = some b) : ∃ el, S.els[e]? = some el ∧ i ∈ el.binds ∧ el.bindAt i = some b := by
  unfold Sys.bindAt at h
  cases he : S.els[e]? with
  | none => simp [he] at h
  | some el =>
    simp only [he, Option.bind_some] at h
    refine ⟨el, rfl, List.mem_filter.2 ⟨?_, by simp [h]⟩, h⟩
    rw [List.mem_range]
    unfold Elem.bindAt at h
    split at h
    · rename_i hm; exact (List.getElem?_eq_some_iff.1 hm).1
    · cases h

/-- What must run before a task needs no more steps than the task. -/
theorem need_before {t p : Task} (h : p ∈ S.before t) : S.need p ≤ S.need t := by
  refine needOf_mono ?_
  cases t with
  | check | attrs => simp [Sys.before] at h
  | bind e i =>
    simp only [Sys.before, List.mem_singleton] at h; subst h
    intro s hs; exact List.mem_append_left _ hs
  | on e i =>
    simp only [Sys.before, List.mem_map] at h
    obtain ⟨j, hj, rfl⟩ := h
    cases he : S.els[e]? with
    | none => simp [he] at hj
    | some el =>
      simp only [he, Option.map_some, Option.getD_some] at hj
      obtain ⟨b, hb, hm⟩ := bindAt_mem he hj
      intro s hs
      simp only [Sys.taskNames, he, hb, Option.map_some, Option.getD_some, List.mem_append] at hs ⊢
      rcases hs with hs | hs
      · exact .inl hs
      · exact .inr (List.mem_flatMap.2 ⟨_, hm, hs⟩)

/-! ## The invariant -/

/-- The property of an element is `v`, and its type `t`, after a binding effect for which [[Get]] gave `got`: the property was set to it, or, for `bind:value`, it was
  not set because it is the value already, or because it gives this number (sec-bindvalue steps 5.c and 5.e). -/
def Shown (S : Sys P) (k : Kind) (got v t : JV P) : Prop :=
  match k with
  | .value => v = S.conv "value" got ∨ v = got ∨ (S.numLike t = true ∧ got = S.toNum v)
  | .this => True
  | k => v = S.conv k.property got

/-- What must be in the log before an entry:
  * before the setup of a binding, all the attributes of its element have been applied, and every step that it needs has completed;
  * [[Get]] and [[Set]] of a binding, and the end of its setup, come after the start of its setup;
  * at the end of the setup of a two-way binding, the element shows the value that [[Get]] gave last, and nothing was logged since;
  * a warning has not been emitted for the directive before, and CheckBindingReactivity is made for it. -/
def Ev.OK (S : Sys P) (pre : List (Ev P)) : Ev P → Prop
  | .setup e i => .attrs e ∈ pre ∧ ∀ k, k < S.need (.bind e i) → .step k ∈ pre
  | .get e i _ | .set e i _ => .setup e i ∈ pre
  | .bound e i v t => .setup e i ∈ pre ∧ ∀ b, S.bindAt e i = some b → b.kind.twoWay = true → ∃ a got, pre = a ++ [.get e i (.ok got)] ∧ Shown S b.kind got v t
  | .warn e i => .warn e i ∉ pre ∧ ∃ el b, S.els[e]? = some el ∧ el.bindAt i = some b ∧ S.checked el b = true
  | _ => True

/-- Every entry of the log has what it needs before it. -/
def Ord (S : Sys P) (log : List (Ev P)) : Prop := ∀ pre x post, log = pre ++ x :: post → x.OK S pre

theorem Ord.append {l m : List (Ev P)} (h : Ord S l) (k : ∀ pre x post, m = pre ++ x :: post → x.OK S (l ++ pre)) : Ord S (l ++ m) := by
  intro pre x post he
  rcases List.append_eq_append_iff.1 he with ⟨a, ha, hb⟩ | ⟨a, ha, hb⟩
  · rw [ha]; exact k a x post hb
  · cases a with
    | nil =>
      simp only [List.append_nil] at ha; subst ha
      simp only [List.nil_append] at hb
      have := k [] x post hb.symm
      simpa using this
    | cons y a =>
      simp only [List.cons_append, List.cons.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact h pre x a ha

/-- A task that belongs to the page. -/
def Sys.Valid (S : Sys P) : Task → Prop
  | .check e i => ∃ el b, S.els[e]? = some el ∧ el.bindAt i = some b ∧ S.checked el b = true
  | .attrs e => ∃ el, S.els[e]? = some el
  | .bind e i => ∃ b, S.bindAt e i = some b
  | .on e i => ∃ el t h, S.els[e]? = some el ∧ el.items[i]? = some (.on t h)

/-- A task has run. -/
def Ran (g : G P) : Task → Prop
  | .check e i => .check e i ∈ g.effs
  | .attrs e => .attrs e ∈ g.log
  | .bind e i => .setup e i ∈ g.log
  | .on e i => ∃ t, (t, .on i) ∈ g.lis e

/-- The directives among the listeners of an element. -/
def bindsOf (l : List (String × Lis)) : List Nat := l.filterMap (fun x => match x.2 with | .bind i => some i | .on _ => none)

/-- The invariant of a page while the tasks `ts` have still to be tried. -/
structure Inv (S : Sys P) (ts : List Task) (g : G P) : Prop where
  els : ∀ (e : Nat) (el : Elem P), S.els[e]? = some el → ∃ ps : List (String × JV P), g.st.heap[e]? = some (Obj.plain ps)
  all : g.dead = false → ∀ t ∈ S.plan, t ∈ g.wait ++ ts ∨ Ran g t
  ord : Ord S g.log
  steps : ∀ k, k < g.done → .step k ∈ g.log
  valid : ∀ t ∈ g.wait ++ ts, S.Valid t
  waits : ∀ t ∈ g.wait, g.done < S.need t
  ready : g.dead = false → Rdy S g.log [] (g.wait ++ ts)
  nodup : (g.wait ++ ts).Nodup
  fresh : ∀ e i, .bind e i ∈ g.wait ++ ts → .setup e i ∉ g.log
  lisB : ∀ e t i, (t, .bind i) ∈ g.lis e → .setup e i ∈ g.log
  lisOn : ∀ e t h, (t, .on h) ∈ g.lis e → ∀ p ∈ S.before (.on e h), Met g.log p
  lisOrd : ∀ e a t h b, g.lis e = a ++ (t, .on h) :: b → ∀ t' i, (t', Lis.bind i) ∉ b
  lisHas : ∀ e i b t, .setup e i ∈ g.log → S.bindAt e i = some b → b.kind.event = some t → (t, .bind i) ∈ g.lis e
  effB : ∀ e i, .bind e i ∈ g.effs → .setup e i ∈ g.log
  effC : ∀ e i, .check e i ∈ g.effs → S.Valid (.check e i)
  warned : ∀ e i, .warn e i ∈ g.log → (e, i) ∈ g.warned
  prev : ∀ e, g.prev e = [] ∨ .attrs e ∈ g.log
  lisKind : ∀ e t i, (t, .bind i) ∈ g.lis e → ∃ b, S.bindAt e i = some b ∧ b.kind.event = some t
  lisNodup : ∀ e, (bindsOf (g.lis e)).Nodup

/-- An entry that changes nothing in the invariant. -/
def Ev.Ben (g : G P) : Ev P → Prop
  | .setup _ _ | .warn _ _ | .step _ | .bound _ _ _ _ => False
  | .get e i _ | .set e i _ => .setup e i ∈ g.log
  | _ => True

theorem Inv.grow {ts : List Task} {g g' : G P} {l : List (Ev P)} (h : Inv S ts g) (hheap : PL g.st g'.st) (hlis : g'.lis = g.lis) (hwait : g'.wait = g.wait)
    (hdone : g'.done = g.done) (heffs : g'.effs = g.effs) (hwarned : g'.warned = g.warned) (hdead : g'.dead = false → g.dead = false)
    (hlog : g'.log = g.log ++ l) (hl : ∀ x ∈ l, x.Ben g) (hprev : ∀ e, g'.prev e = g.prev e ∨ .attrs e ∈ l := by intro _; exact .inl rfl) : Inv S ts g' := by
  have sub : ∀ x, x ∈ g.log → x ∈ g'.log := fun x hx => by rw [hlog]; exact List.mem_append_left _ hx
  have back : ∀ e i, Ev.setup e i ∈ g'.log → Ev.setup e i ∈ g.log := fun e i hx => by
    rw [hlog] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hx
    · exact (hl _ hx).elim
  have met : ∀ p, Met g.log p → Met g'.log p := by
    intro p hp; cases p <;> first | exact sub _ hp | trivial
  constructor
  · intro e el he; obtain ⟨ps, hp⟩ := h.els e el he; exact hheap e ps hp
  · intro hd t ht
    rw [hwait]
    refine (h.all (hdead hd) t ht).imp id fun hr => ?_
    cases t with
    | check => simp only [Ran, heffs]; exact hr
    | attrs => exact sub _ hr
    | bind => exact sub _ hr
    | on => simp only [Ran, hlis]; exact hr
  · rw [hlog]
    refine h.ord.append fun pre x post he => ?_
    have hx := hl x (by rw [he]; simp)
    cases x <;> first | trivial | exact hx.elim | exact List.mem_append_left _ hx
  · intro k hk; rw [hdone] at hk; exact sub _ (h.steps k hk)
  · rw [hwait]; exact h.valid
  · rw [hwait, hdone]; exact h.waits
  · intro hd; rw [hwait]; exact (h.ready (hdead hd)).mono met (by simp)
  · rw [hwait]; exact h.nodup
  · intro e i hm hs; rw [hwait] at hm; exact h.fresh e i hm (back e i hs)
  · intro e t i hm; rw [hlis] at hm; exact sub _ (h.lisB e t i hm)
  · intro e t k hm p hp; rw [hlis] at hm; exact met p (h.lisOn e t k hm p hp)
  · intro e; rw [hlis]; exact h.lisOrd e
  · intro e i b t hs; rw [hlis]; exact h.lisHas e i b t (back e i hs)
  · intro e i hm; rw [heffs] at hm; exact sub _ (h.effB e i hm)
  · intro e i hm; rw [heffs] at hm; exact h.effC e i hm
  · intro e i hm
    rw [hlog] at hm
    rcases List.mem_append.1 hm with hm | hm
    · rw [hwarned]; exact h.warned e i hm
    · exact (hl _ hm).elim
  · intro e
    rcases hprev e with hp | hp
    · rw [hp]; exact (h.prev e).imp id (sub _)
    · rw [hlog]; exact .inr (List.mem_append_right _ hp)
  · intro e; rw [hlis]; exact h.lisKind e
  · intro e; rw [hlis]; exact h.lisNodup e

/-- Programs preserve the invariant. -/
theorem Inv.fr {ts : List Task} {g g' : G P} {l : List (Ev P)} (h : Inv S ts g) (f : Fr g g' l) : Inv S ts g' := by
  refine h.grow f.heap f.lis f.wait f.done f.effs f.warned (fun hd => f.dead ▸ hd) f.log (fun x hx => ?_) (fun e => .inl (by rw [f.prev]))
  have := f.inner x hx
  cases x <;> first | trivial | exact this.elim | skip
  obtain ⟨t, ht⟩ := this
  exact h.lisB _ t _ ht

/-- The invariant does not speak of the program state, the active reaction and its record, or the records of the effects. -/
theorem Inv.same {ts : List Task} {g g' : G P} (h : Inv S ts g) (hheap : PL g.st g'.st) (hlis : g'.lis = g.lis) (hwait : g'.wait = g.wait) (hdone : g'.done = g.done)
    (heffs : g'.effs = g.effs) (hwarned : g'.warned = g.warned) (hdead : g'.dead = false → g.dead = false) (hlog : g'.log = g.log) (hprev : ∀ e, g'.prev e = g.prev e := by intro _; rfl) : Inv S ts g' :=
  h.grow (l := []) hheap hlis hwait hdone heffs hwarned hdead (by simpa using hlog) (by simp) (fun e => .inl (hprev e))

theorem Inv.note {ts : List Task} {g : G P} (h : Inv S ts g) {x : Ev P} (hx : x.Ben g) : Inv S ts (g.note x) :=
  h.grow (l := [x]) (PL.refl _) rfl rfl rfl rfl rfl id rfl (by simpa using hx)

/-- What a part of the setup or of an effect does to a page: the invariant holds, the log grows, and a failure is not undone. -/
structure Step (S : Sys P) (ts : List Task) (g g' : G P) : Prop where
  inv : Inv S ts g'
  log : ∀ x ∈ g.log, x ∈ g'.log
  lis : g'.lis = g.lis
  effs : g'.effs = g.effs
  wait : g'.wait = g.wait
  done : g'.done = g.done
  dead : g'.dead = false → g.dead = false

theorem Step.refl {ts : List Task} {g : G P} (h : Inv S ts g) : Step S ts g g := ⟨h, fun _ h => h, rfl, rfl, rfl, rfl, id⟩

theorem Step.trans {ts : List Task} {a b c : G P} (h : Step S ts a b) (k : Step S ts b c) : Step S ts a c :=
  ⟨k.inv, fun x hx => k.log x (h.log x hx), k.lis.trans h.lis, k.effs.trans h.effs, k.wait.trans h.wait, k.done.trans h.done, fun hd => h.dead (k.dead hd)⟩

theorem Step.fr {ts : List Task} {g g' : G P} {l : List (Ev P)} (h : Inv S ts g) (f : Fr g g' l) : Step S ts g g' :=
  ⟨h.fr f, fun x hx => by rw [f.log]; exact List.mem_append_left _ hx, f.lis, f.effs, f.wait, f.done, fun hd => f.dead ▸ hd⟩

theorem Step.same {ts : List Task} {g g' : G P} (h : Inv S ts g) (hheap : PL g.st g'.st) (hlis : g'.lis = g.lis) (hwait : g'.wait = g.wait) (hdone : g'.done = g.done)
    (heffs : g'.effs = g.effs) (hwarned : g'.warned = g.warned) (hdead : g'.dead = false → g.dead = false) (hlog : g'.log = g.log) (hprev : ∀ e, g'.prev e = g.prev e := by intro _; rfl) : Step S ts g g' :=
  ⟨h.same hheap hlis hwait hdone heffs hwarned hdead hlog hprev, fun x hx => by rw [hlog]; exact hx, hlis, heffs, hwait, hdone, hdead⟩

theorem Step.note {ts : List Task} {g : G P} (h : Inv S ts g) {x : Ev P} (hx : x.Ben g) : Step S ts g (g.note x) :=
  ⟨h.note hx, fun _ hy => List.mem_append_left _ hy, rfl, rfl, rfl, rfl, id⟩

section
variable {call : Call P → G P → G P × Cmp P} (hc : CallOK call) {ts : List Task}

include hc

theorem exec_step (c : Cmd P) {g : G P} (h : Inv S ts g) : Step S ts g (exec S call c g).1 := by
  obtain ⟨l, hl⟩ := exec_fr (S := S) hc c g; exact .fr h hl

theorem doAct_step (a : Act P) {g : G P} (h : Inv S ts g) : Step S ts g (doAct S call a g).1 := by
  obtain ⟨l, hl⟩ := doAct_fr (S := S) hc a g; exact .fr h hl

theorem bSet_step {e i : Nat} (b : Bind P) (v : JV P) {g : G P} (h : Inv S ts g) (hs : .setup e i ∈ g.log) : Step S ts g (bSet S call e i b v g).1 :=
  (Step.note h (x := .set e i v) hs).trans (exec_step hc _ (h.note (x := .set e i v) hs))

theorem bGet_step {e i : Nat} (b : Bind P) {g : G P} (h : Inv S ts g) (hs : .setup e i ∈ g.log) : Step S ts g (bGet S call e i b g).1 := by
  have h1 := exec_step (S := S) hc (S.getC b) h
  exact h1.trans (.note h1.inv (h1.log _ hs))

theorem elPut_step (e : Nat) (p : String) (v : JV P) {g : G P} (h : Inv S ts g) : Step S ts g (elPut S e p v g) := by
  unfold elPut
  split
  · exact .same h (.put _ _ rfl) rfl rfl rfl rfl rfl id rfl
  · exact .refl h

theorem readKeys_step (o : JV P) : ∀ (ks : List String) (next : List (String × JV P)) {g : G P}, Inv S ts g → Step S ts g (readKeys S call o ks next g).1
  | [], _, _, h => .refl h
  | k :: ks, next, g, h => by
    have h1 := doAct_step (S := S) hc (.prop o k) h
    unfold readKeys
    simp only
    split
    · exact h1.trans (readKeys_step o ks _ h1.inv)
    · exact h1

theorem merge_step : ∀ (is : List (Item P)) (next : List (String × JV P)) {g : G P}, Inv S ts g → Step S ts g (merge S call is next g).1
  | [], _, _, h => .refl h
  | .attr n _ v :: is, next, g, h => by
    have h1 := exec_step (S := S) hc v h
    unfold merge
    simp only
    split
    · exact h1.trans (merge_step is _ h1.inv)
    · exact h1
  | .spread _ v :: is, next, g, h => by
    have h1 := exec_step (S := S) hc v h
    unfold merge
    simp only
    split
    · rename_i o _
      have h2 := readKeys_step (S := S) hc o (ownKeys (exec S call v g).1 o) next h1.inv
      split
      · exact h1.trans (h2.trans (merge_step is _ h2.inv))
      · exact h1.trans h2
    · exact h1
  | .on _ _ :: is, next, g, h => by unfold merge; exact merge_step is next h
  | .bind _ :: is, next, g, h => by unfold merge; exact merge_step is next h

theorem applyKeys_step (e : Nat) (prev : List (String × JV P)) : ∀ (l : List (String × JV P)) {g : G P}, Inv S ts g → Step S ts g (l.foldl (applyKey S e prev) g)
  | [], _, h => .refl h
  | x :: l, g, h => by
    have h1 : Step S ts g (applyKey S e prev g x) := by
      unfold applyKey
      split
      · exact .refl h
      · have h1 := elPut_step (S := S) hc e x.1 x.2 h
        exact h1.trans (.note h1.inv trivial)
    exact h1.trans (applyKeys_step e prev l h1.inv)

/-- The attributes of an element: if no expression throws, the log says that they are applied. -/
theorem attrsBody_step (e : Nat) (el : Elem P) {g : G P} (h : Inv S ts g) :
    Step S ts g (attrsBody S call e el g).1 ∧ ∀ v, (attrsBody S call e el g).2 = .ok v → .attrs e ∈ (attrsBody S call e el g).1.log := by
  have h1 := merge_step (S := S) hc el.items [] h
  unfold attrsBody
  simp only
  split
  · exact ⟨h1, by simp⟩
  · rename_i next _
    have h2 := applyKeys_step (S := S) hc e ((merge S call el.items [] g).1.prev e) (withRemoved ((merge S call el.items [] g).1.prev e) next) h1.inv
    refine ⟨h1.trans (h2.trans ⟨h2.inv.grow (l := [.attrs e]) (PL.refl _) rfl rfl rfl rfl rfl id rfl (by simp [Ev.Ben]) fun e' => ?_,
      fun _ hx => List.mem_append_left _ hx, rfl, rfl, rfl, rfl, id⟩), fun _ _ => List.mem_append_right _ List.mem_cons_self⟩
    by_cases he : e' = e
    · subst he; exact .inr List.mem_cons_self
    · refine .inl ?_
      show fset _ e next e' = _
      simp [fset, he]

theorem write_step (k : Kind) (e : Nat) (v : JV P) {g : G P} (h : Inv S ts g) : Step S ts g (k.write S e v g) := by
  unfold Kind.write
  split
  · split
    · exact .refl h
    · split
      · exact .refl h
      · exact elPut_step hc _ _ _ h
  · exact .refl h
  · exact elPut_step hc _ _ _ h

theorem bindBody_step {e i : Nat} (b : Bind P) {g : G P} (h : Inv S ts g) (hs : .setup e i ∈ g.log) : Step S ts g (bindBody S call e i b g).1 := by
  have h1 := bGet_step (S := S) hc b h hs
  unfold bindBody
  simp only
  split
  · exact h1
  · exact h1.trans (write_step hc _ _ _ h1.inv)

theorem warn_step {e i : Nat} {g : G P} (h : Inv S ts g) (hv : S.Valid (.check e i)) (hw : (e, i) ∉ g.warned) :
    Step S ts g (({ g with warned := (e, i) :: g.warned } : G P).note (.warn e i)) := by
  have sub : ∀ x, x ∈ g.log → x ∈ g.log ++ [Ev.warn e i] := fun x hx => List.mem_append_left _ hx
  have back : ∀ e' i', Ev.setup e' i' ∈ g.log ++ [Ev.warn e i] → Ev.setup e' i' ∈ g.log := fun e' i' hx => by simpa using hx
  have met : ∀ p, Met g.log p → Met (g.log ++ [Ev.warn e i]) p := by
    intro p hp; cases p <;> first | exact sub _ hp | trivial
  refine ⟨⟨h.els, fun hd t ht => (h.all hd t ht).imp id fun hr => ?_, ?_, fun k hk => sub _ (h.steps k hk), h.valid, h.waits, fun hd => (h.ready hd).mono met (by simp), h.nodup,
    fun e' i' hm hs => h.fresh e' i' hm (back _ _ hs), fun e' t i' hm => sub _ (h.lisB e' t i' hm), fun e' t k hm p hp => met p (h.lisOn e' t k hm p hp),
    h.lisOrd, fun e' i' b t hs => h.lisHas e' i' b t (back _ _ hs), fun e' i' hm => sub _ (h.effB e' i' hm), h.effC, ?_, fun e' => (h.prev e').imp id (sub _), h.lisKind, h.lisNodup⟩, sub, rfl, rfl, rfl, rfl, id⟩
  · cases t <;> first | exact sub _ hr | exact hr
  · refine h.ord.append fun pre x post he => ?_
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, _⟩ := he
      refine ⟨fun hm => hw (h.warned e i (by simpa using hm)), hv⟩
    | cons _ pre => simp at he
  · intro e' i' hm
    rcases List.mem_append.1 hm with hm | hm
    · exact List.mem_cons_of_mem _ (h.warned e' i' hm)
    · simp only [List.mem_singleton, Ev.warn.injEq] at hm
      rw [hm.1, hm.2]; exact List.mem_cons_self

omit hc in
/-- The entry at the end of a setup. -/
theorem bound_step {e i : Nat} {v t : JV P} {g : G P} (h : Inv S ts g) (hx : (Ev.bound e i v t).OK S g.log) : Step S ts g (g.note (.bound e i v t)) := by
  have sub : ∀ x, x ∈ g.log → x ∈ g.log ++ [Ev.bound e i v t] := fun x hx => List.mem_append_left _ hx
  have met : ∀ p, Met g.log p → Met (g.log ++ [Ev.bound e i v t]) p := by
    intro p hp; cases p <;> first | exact sub _ hp | trivial
  refine ⟨⟨h.els, fun hd t ht => (h.all hd t ht).imp id fun hr => ?_, ?_, fun k hk => sub _ (h.steps k hk), h.valid, h.waits, fun hd => (h.ready hd).mono met (by simp), h.nodup,
    fun e' i' hm hs => h.fresh e' i' hm (by simpa [G.note] using hs), fun e' t i' hm => sub _ (h.lisB e' t i' hm), fun e' t k hm p hp => met p (h.lisOn e' t k hm p hp),
    h.lisOrd, fun e' i' b t hs => h.lisHas e' i' b t (by simpa [G.note] using hs), fun e' i' hm => sub _ (h.effB e' i' hm), h.effC, fun e' i' hm => h.warned e' i' (by simpa [G.note] using hm), fun e' => (h.prev e').imp id (sub _), h.lisKind, h.lisNodup⟩,
    sub, rfl, rfl, rfl, rfl, id⟩
  · cases t <;> first | exact sub _ hr | exact hr
  · refine h.ord.append fun pre x post he => ?_
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, _⟩ := he
      rw [List.append_nil]; exact hx
    | cons _ pre => simp at he

theorem checkBody_step {e i : Nat} (o k : Expr P) {g : G P} (h : Inv S ts g) (hv : S.Valid (.check e i)) : Step S ts g (checkBody S call e i o k g).1 := by
  unfold checkBody
  split
  · exact .refl h
  · rename_i hw
    have f1 := exec_fr (S := S) hc (o.get S.K S.ix) g
    have h1 := exec_step (S := S) hc (o.get S.K S.ix) h
    simp only
    split
    · exact h1
    · obtain ⟨l1, f1⟩ := f1
      have f2 := exec_fr (S := S) hc (k.get S.K S.ix) (exec S call (o.get S.K S.ix) g).1
      have h2 := exec_step (S := S) hc (k.get S.K S.ix) h1.inv
      split
      · exact h1.trans h2
      · rename_i obj _ _ key _
        obtain ⟨l2, f2⟩ := f2
        split
        · exact h1.trans h2
        · obtain ⟨l3, f3⟩ := doAct_fr (S := S) hc (.prop obj (S.K key)) { (exec S call (k.get S.K S.ix) (exec S call (o.get S.K S.ix) g).1).1 with run := {} }
          have h3 := doAct_step (S := S) hc (.prop obj (S.K key)) (h2.inv.same (hheap := PL.refl _) (g' := { (exec S call (k.get S.K S.ix) (exec S call (o.get S.K S.ix) g).1).1 with run := {} }) rfl rfl rfl rfl rfl id rfl)
          have h4 := (Step.same h2.inv (hheap := PL.refl _) (g' := { (exec S call (k.get S.K S.ix) (exec S call (o.get S.K S.ix) g).1).1 with run := {} }) rfl rfl rfl rfl rfl id rfl).trans h3
          have h5 := h1.trans (h2.trans (h4.trans (.same h3.inv (hheap := PL.refl _) (g' := { (doAct S call (.prop obj (S.K key)) { (exec S call (k.get S.K S.ix) (exec S call (o.get S.K S.ix) g).1).1 with run := {} }).1 with run := (exec S call (k.get S.K S.ix) (exec S call (o.get S.K S.ix) g).1).1.run }) rfl rfl rfl rfl rfl id rfl)))
          split
          · exact h5
          · split
            · refine h5.trans (warn_step hc h5.inv hv ?_)
              show (e, i) ∉ (doAct S call _ _).1.warned
              rw [f3.warned]
              show (e, i) ∉ (exec S call _ _).1.warned
              rw [f2.warned, f1.warned]; exact hw
            · exact h5

/-- An effect that belongs to the page: a binding effect whose setup has started, or a check that is made. -/
def EId.Fits (S : Sys P) (g : G P) : EId → Prop
  | .bind e i => .setup e i ∈ g.log
  | .check e i => S.Valid (.check e i)
  | _ => True

theorem body_step {id : EId} {g : G P} (h : Inv S ts g) (hi : id.Fits S g) : Step S ts g (body S call id g).1 := by
  cases id with
  | check e i =>
    simp only [body]
    split
    · exact checkBody_step hc _ _ h hi
    · exact .refl h
  | attrs e =>
    simp only [body]
    split
    · exact (attrsBody_step hc _ _ h).1
    · exact .refl h
  | bind e i =>
    simp only [body]
    split
    · exact bindBody_step hc _ h hi
    · exact .refl h
  | prog n =>
    simp only [body]
    split
    · exact exec_step hc _ h
    · exact .refl h

theorem runE_step {id : EId} {g : G P} (h : Inv S ts g) (hi : id.Fits S g) : Step S ts g (runE S call id g).1 := by
  have h0 : Step S ts g { g with active := S.mode id, run := {} } := .same h (PL.refl _) rfl rfl rfl rfl rfl (fun h => h) rfl
  have h1 := body_step (S := S) hc (id := id) h0.inv hi
  exact h0.trans (h1.trans (.same h1.inv (PL.refl _) rfl rfl rfl rfl rfl (fun h => h) rfl))

theorem effs_step {id : EId} {g : G P} (h : Inv S ts g) (hi : id.Fits S g) : Inv S ts { g with effs := g.effs ++ [id] } := by
  refine ⟨h.els, fun hd t ht => (h.all hd t ht).imp _root_.id fun hr => ?_, h.ord, h.steps, h.valid, h.waits, h.ready, h.nodup, h.fresh, h.lisB, h.lisOn, h.lisOrd, h.lisHas,
    ?_, ?_, h.warned, h.prev, h.lisKind, h.lisNodup⟩
  · cases t <;> first | exact List.mem_append_left _ hr | exact hr
  · intro e i hm
    rcases List.mem_append.1 hm with hm | hm
    · exact h.effB e i hm
    · simp only [List.mem_singleton] at hm; subst hm; exact hi
  · intro e i hm
    rcases List.mem_append.1 hm with hm | hm
    · exact h.effC e i hm
    · simp only [List.mem_singleton] at hm; subst hm; exact hi

/-- As `Step`, but the listeners and the effects may grow. -/
structure Step' (S : Sys P) (ts : List Task) (g g' : G P) : Prop where
  inv : Inv S ts g'
  log : ∀ x ∈ g.log, x ∈ g'.log
  wait : g'.wait = g.wait
  done : g'.done = g.done
  dead : g'.dead = false → g.dead = false

omit hc in
theorem Step.weak {g g' : G P} (h : Step S ts g g') : Step' S ts g g' := ⟨h.inv, h.log, h.wait, h.done, h.dead⟩

omit hc in
theorem Step'.trans {a b c : G P} (h : Step' S ts a b) (k : Step' S ts b c) : Step' S ts a c :=
  ⟨k.inv, fun x hx => k.log x (h.log x hx), k.wait.trans h.wait, k.done.trans h.done, fun hd => h.dead (k.dead hd)⟩

omit hc in
theorem Step.die {g g' : G P} (h : Step S ts g g') : Step S ts g { g' with dead := true } :=
  h.trans (.same h.inv (PL.refl _) rfl rfl rfl rfl rfl (by simp) rfl)

theorem newEffect_step {id : EId} {g : G P} (h : Inv S ts g) (hi : id.Fits S g) : Step' S ts g (newEffect S call id g) ∧ (newEffect S call id g).lis = g.lis ∧ id ∈ (newEffect S call id g).effs := by
  have h0 := effs_step hc h hi
  have h1 := runE_step (S := S) hc (id := id) h0 hi
  unfold newEffect
  simp only
  split
  · exact ⟨⟨h1.inv, h1.log, h1.wait, h1.done, h1.dead⟩, h1.lis, by rw [h1.effs]; exact List.mem_append_right _ List.mem_cons_self⟩
  · exact ⟨⟨h1.die.inv, h1.die.log, h1.die.wait, h1.die.done, h1.die.dead⟩, h1.lis, by rw [h1.die.effs]; exact List.mem_append_right _ List.mem_cons_self⟩

omit hc in
theorem orDie_step {g : G P} {q : G P × Cmp P} (h : Step S ts g q.1) : Step S ts g (orDie q) := by
  unfold orDie; split
  · exact h
  · exact h.die

theorem initial_step {e i : Nat} (b : Bind P) {g : G P} (h : Inv S ts g) (hs : .setup e i ∈ g.log) : Step S ts g (initial S call e i b g) := by
  have hq : Step S ts g (outside (bGet S call e i b) g).1 := by
    have h0 : Step S ts g { g with active := .none, run := {} } := .same h (PL.refl _) rfl rfl rfl rfl rfl id rfl
    have h1 := bGet_step (S := S) hc b h0.inv hs
    exact h0.trans (h1.trans (.same h1.inv (PL.refl _) rfl rfl rfl rfl rfl id rfl))
  unfold initial
  split
  · exact .refl h
  · exact orDie_step (bSet_step hc _ _ h hs)
  · exact orDie_step (bSet_step hc _ _ h hs)
  all_goals
    simp only
    split
    · exact hq.die
    · split
      · exact hq.trans (orDie_step (bSet_step hc _ _ hq.inv (hq.log _ hs)))
      · exact hq

end

end SvelteRender.Pkg11Bindings11
