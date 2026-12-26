/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-09: the changes that the machine of
  Pkg20StdlibReactivity09.lean makes (`Step`), and the invariant that they keep (`Inv`): the state of the
  stores is what the log says (`look`), and every event of the log was allowed when it happened (`Allowed`).
-/
import SvelteStdlib.Pkg20StdlibReactivity09

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity09

open Pkg03Scoping05 (Val Exn Res safeEq strictEq)
open Pkg20StdlibReactivity08.Objects (toBool)
open Store (upd)

/-! ## What a log says about a store -/

/-- [[Value]], [[Subscribers]] and [[Stop]] of a store (sec-store-records); `stopping`: a call of the stop function has not returned;
    `unstarted`: a call of the start function has not returned, or the stop function added a subscriber. -/
structure View where
  val : Val
  subs : List Nat
  stop : Option Val
  stopping : Bool
  unstarted : Bool

/-- What an event changes. -/
def View.next (s : Nat) (x : View) : Ev → View
  | .made s' v _ _ _ => if s' = s then { x with val := v } else x
  | .wrote s' v => if s' = s then { x with val := v } else x
  | .join s' sid _ _ => if s' = s then { x with subs := x.subs ++ [sid] } else x
  | .leave s' sid => if s' = s then { x with subs := x.subs.filter (· ≠ sid) } else x
  | .started s' _ f => if s' = s then { x with stop := some f, unstarted := false } else x
  | .stopped s' again => if s' = s then { x with stop := none, stopping := false, unstarted := again } else x
  | .call (.start s') _ _ => if s' = s then { x with unstarted := true } else x
  | .call (.stop s') _ _ => if s' = s then { x with stopping := true } else x
  | _ => x

/-- The store `s` after the events `l`. -/
def look (l : List Ev) (s : Nat) : View := l.foldl (View.next s) ⟨.undef, [], none, false, false⟩

theorem look_snoc (l : List Ev) (e : Ev) (s : Nat) : look (l ++ [e]) s = (look l s).next s e := by simp [look]

theorem look_snoc2 (l : List Ev) (e e' : Ev) (s : Nat) : look (l ++ [e, e']) s = ((look l s).next s e).next s e' := by simp [look]

/-- The conditions under which an event happens, where `a` is the log before it. They are parts of the requirements:
    `safeEq` of step 1 of StoreSet; the arguments of every call; when start and stop are called; that the set `t` calls the
    invalidate callbacks of subscribers that the store has then, in the order in which they subscribed; that a notification has the
    current value; that a delivery is that of a notification. -/
def Allowed (a : List Ev) : Ev → Prop
  | .made s _ _ _ _ => ∀ v x y z, Ev.made s v x y z ∉ a
  | .wrote s v => safeEq (look a s).val v = false
  | .join _ sid _ _ => ∀ s' sid' r i, Ev.join s' sid' r i ∈ a → sid' < sid
  | .leave s sid => sid ∈ (look a s).subs ∧ ∃ f x, Ev.call (.first sid) f x ∈ a
  | .started s sid _ => ∃ a1 r i a2, a = a1 ++ .join s sid r i :: a2 ∧ (look a1 s).subs = []
  | .enq t sid v => ∃ s r i, .join s sid r i ∈ a ∧ .call (.inv t sid) i [] ∈ a ∧ v = (look a s).val ∧ ∀ sid' x, Ev.enq t sid' x ∈ a → sid' < sid
  | .call (.start s) f args => ∃ a' sid r i v set update, a = a' ++ [.join s sid r i] ∧ (look a' s).subs = [] ∧ .made s v f set update ∈ a ∧ args = [set, update]
  | .call (.stop s) f args => args = [] ∧ (look a s).subs = [] ∧ (look a s).stop = some f
  | .call (.first sid) f args => ∃ s i, .join s sid f i ∈ a ∧ args = [(look a s).val] ∧ ∀ f' x, Ev.call (.first sid) f' x ∉ a
  | .call (.inv t sid) f args => args = [] ∧ ∃ s r v, .join s sid r f ∈ a ∧ sid ∈ (look a s).subs ∧ a[t]? = some (.wrote s v) ∧ (look (a.take t) s).stop ≠ none ∧
      ∀ sid' f' x, Ev.call (.inv t sid') f' x ∈ a → sid' < sid
  | .call (.deliver t sid) f args => ∃ s i v, .join s sid f i ∈ a ∧ .enq t sid v ∈ a ∧ args = [v]
  | .call (.upd s) _ args => args = [(look a s).val]
  | _ => True

/-- Every event was allowed when it happened. -/
def Legal (l : List Ev) : Prop := ∀ a e c, l = a ++ e :: c → Allowed a e

theorem snoc_split {α : Type} {l a c : List α} {x e : α} (h : l ++ [x] = a ++ e :: c) : (c = [] ∧ e = x ∧ a = l) ∨ ∃ c', c = c' ++ [x] ∧ l = a ++ e :: c' := by
  rcases List.eq_nil_or_concat c with rfl | ⟨c', y, rfl⟩
  · left
    have := List.append_inj' h rfl
    simp at this; exact ⟨rfl, this.2.symm, this.1.symm⟩
  · right
    have h : l ++ [x] = (a ++ e :: c') ++ [y] := by simpa using h
    have := List.append_inj' h rfl
    simp at this; exact ⟨c', by simp [this.2], this.1⟩

theorem Legal.snoc {l : List Ev} {x : Ev} (h : Legal l) (hx : Allowed l x) : Legal (l ++ [x]) := by
  intro a e c hs
  rcases snoc_split hs with ⟨_, rfl, rfl⟩ | ⟨c', _, h'⟩
  · exact hx
  · exact h _ _ _ h'

/-- lib.store.writable.start: a subscriber that joins a store without subscribers is followed by the call of the start function. -/
def StartFollows (l : List Ev) : Prop :=
  ∀ a s sid r i c, l = a ++ .join s sid r i :: c → (look a s).subs = [] → ∃ f args c', c = .call (.start s) f args :: c'

theorem StartFollows.snoc {l : List Ev} {x : Ev} (h : StartFollows l) (hx : ∀ s sid r i, x = .join s sid r i → (look l s).subs ≠ []) : StartFollows (l ++ [x]) := by
  intro a s sid r i c hs h0
  rcases snoc_split hs with ⟨_, rfl, rfl⟩ | ⟨c', rfl, h'⟩
  · exact absurd h0 (hx _ _ _ _ rfl)
  · obtain ⟨f, args, c2, rfl⟩ := h _ _ _ _ _ _ h' h0
    exact ⟨f, args, c2 ++ [x], rfl⟩

theorem StartFollows.snoc2 {l : List Ev} {s sid : Nat} {r i f : Val} {args : List Val} (h : StartFollows l) :
    StartFollows (l ++ [.join s sid r i, .call (.start s) f args]) := by
  intro a s' sid' r' i' c hs h0
  have hs : (l ++ [.join s sid r i]) ++ [.call (.start s) f args] = a ++ .join s' sid' r' i' :: c := by simpa using hs
  rcases snoc_split hs with ⟨_, e, _⟩ | ⟨c', rfl, h'⟩
  · cases e
  · rcases snoc_split h' with ⟨rfl, e, _⟩ | ⟨c2, rfl, h2⟩
    · cases e; exact ⟨_, _, _, rfl⟩
    · obtain ⟨f', args', c3, rfl⟩ := h _ _ _ _ _ _ h2 h0
      exact ⟨f', args', _, rfl⟩

/-! ## The invariant -/

/-- The store or the subscriber record of a function exists; an unsubscriber is created after the first call of the run callback. -/
def FnOK (w : World) : Fn → Prop
  | .set s | .update s | .subscribe s => s < w.nstore
  | .unsub s sid => sid < w.nsub ∧ (w.sub sid).store = s ∧ ∃ f x, .call (.first sid) f x ∈ w.log
  | _ => True

structure Inv (w : World) : Prop where
  view : ∀ s, (look w.log s).val = (w.store s).value ∧ (look w.log s).subs = (w.store s).subs ∧ (look w.log s).stop = (w.store s).stop
  unborn : ∀ s, w.nstore ≤ s → (w.store s).subs = [] ∧ (w.store s).stop = none
  made : ∀ s, s < w.nstore → (∃ v, .made s v (w.store s).start (w.store s).setFn (w.store s).updFn ∈ w.log) ∧
    w.fnOf (w.store s).setFn = some (.set s) ∧ w.fnOf (w.store s).updFn = some (.update s)
  madeLt : ∀ s v a b c, .made s v a b c ∈ w.log → s < w.nstore
  heapLt : ∀ o x, w.heap o = some x → o < w.next
  fns : ∀ f g, w.fnOf f = some g → FnOK w g
  joined : ∀ sid, sid < w.nsub → .join (w.sub sid).store sid (w.sub sid).run (w.sub sid).inv ∈ w.log
  joinLt : ∀ s sid r i, .join s sid r i ∈ w.log → sid < w.nsub ∧ w.sub sid = ⟨s, r, i⟩
  mem : ∀ s sid, sid ∈ (w.store s).subs → sid < w.nsub ∧ (w.sub sid).store = s
  sorted : ∀ s, (w.store s).subs.Pairwise (· < ·)
  firstLt : ∀ sid f x, .call (.first sid) f x ∈ w.log → sid < w.nsub
  present : ∀ sid, sid < w.nsub → (∀ f x, Ev.call (.first sid) f x ∉ w.log) → sid ∈ (w.store (w.sub sid).store).subs
  queued : ∀ t sid v, (t, sid, v) ∈ w.queue → .enq t sid v ∈ w.log
  idle : ∀ s, (w.store s).stop ≠ none → (w.store s).subs = [] → (look w.log s).stopping = true
  open_ : ∀ s, (w.store s).stop = none → (w.store s).subs ≠ [] → (look w.log s).unstarted = true
  legal : Legal w.log
  follows : StartFollows w.log

/-- When a call for the reason `y` is made (start: see `Step.join1`). `b` bounds the numbers of the sets that call invalidate callbacks, and `n`
    those of the records that are new. -/
def Can (b n : Nat) (w : World) : Why → Val → List Val → Prop
  | .user, _, _ => True
  | .start _, _, _ => False
  | .stop s, f, args => args = [] ∧ (w.store s).subs = [] ∧ (w.store s).stop = some f
  | .first sid, f, args => n ≤ sid ∧ sid < w.nsub ∧ f = (w.sub sid).run ∧ args = [(w.store (w.sub sid).store).value] ∧ ∀ f' x, Ev.call (.first sid) f' x ∉ w.log
  | .inv t sid, f, args => b ≤ t ∧ args = [] ∧ f = (w.sub sid).inv ∧ sid ∈ (w.store (w.sub sid).store).subs ∧ sid < w.nsub ∧
      (∃ v, w.log[t]? = some (.wrote (w.sub sid).store v)) ∧ (look (w.log.take t) (w.sub sid).store).stop ≠ none ∧
      ∀ sid' f' x, Ev.call (.inv t sid') f' x ∈ w.log → sid' < sid
  | .deliver t sid, f, args => ∃ v, args = [v] ∧ (t, sid, v) ∈ w.queue ∧ f = (w.sub sid).run
  | .upd s, _, args => args = [(w.store s).value]

/-- One change of the state. -/
inductive Step (b n : Nat) (w : World) : World → Prop
  | alloc (x : Obj) (h : ∀ g, x.fn = some g → FnOK w g) : Step b n w (w.alloc x)
  | make (v start : Val) : Step b n w (w.make v start)
  | write (s : Nat) (v : Val) (hs : s < w.nstore) (h : safeEq (w.store s).value v = false) : Step b n w (w.write s v)
  | join1 (s : Nat) (r i : Val) (hs : s < w.nstore) (h : (w.store s).subs = []) :
      Step b n w ((w.join s r i).note (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn]))
  | join (s : Nat) (r i : Val) (hs : s < w.nstore) (h : (w.store s).subs ≠ []) : Step b n w (w.join s r i)
  | leave (s sid : Nat) (h : sid ∈ (w.store s).subs) (hf : ∃ f x, Ev.call (.first sid) f x ∈ w.log)
      (h2 : (w.store s).subs.filter (· ≠ sid) ≠ [] ∨ (w.store s).stop = none) : Step b n w (w.leave s sid)
  | leaveLast (s sid : Nat) (f : Val) (h : sid ∈ (w.store s).subs) (hf : ∃ f x, Ev.call (.first sid) f x ∈ w.log)
      (h1 : (w.store s).subs.filter (· ≠ sid) = []) (h2 : (w.store s).stop = some f) : Step b n w ((w.leave s sid).note (.call (.stop s) f []))
  | begin (s sid : Nat) (f : Val) (hs : s < w.nstore) (h : (w.store s).subs ≠ []) (hn : n ≤ sid) (ha : ∃ a1 r i a2, w.log = a1 ++ .join s sid r i :: a2 ∧ (look a1 s).subs = []) :
      Step b n w (w.begin s sid f)
  | halt (s : Nat) : Step b n w (w.halt s)
  | push (t sid : Nat) (hb : b ≤ t) (hs : sid < w.nsub) (h : Ev.call (.inv t sid) (w.sub sid).inv [] ∈ w.log) (hn : ∀ sid' x, Ev.enq t sid' x ∈ w.log → sid' < sid) :
      Step b n w (w.push t sid (w.store (w.sub sid).store).value)
  | clear : Step b n w { w with queue := [] }
  | call (y : Why) (f : Val) (args : List Val) (h : Can b n w y f args) : Step b n w (w.note (.call y f args))
  | threw (y : Why) : Step b n w (w.note (.threw y))

/-- Any number of changes. -/
inductive Steps (b n : Nat) (w : World) : World → Prop
  | refl : Steps b n w w
  | tail {w1 w2 : World} (h : Steps b n w w1) (s : Step b n w1 w2) : Steps b n w w2

variable {b n : Nat} {w w' : World}

/-- What stays as it is. -/
structure Grow (w w' : World) : Prop where
  log : ∃ l, w'.log = w.log ++ l
  nstore : w.nstore ≤ w'.nstore
  nsub : w.nsub ≤ w'.nsub
  sub : ∀ sid, sid < w.nsub → w'.sub sid = w.sub sid
  next : w.next ≤ w'.next
  heap : ∀ o, o < w.next → w'.heap o = w.heap o
  start : ∀ s, s < w.nstore → (w'.store s).start = (w.store s).start ∧ (w'.store s).setFn = (w.store s).setFn ∧ (w'.store s).updFn = (w.store s).updFn

theorem Grow.rfl' (w : World) : Grow w w := ⟨⟨[], by simp⟩, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem Grow.trans {a b c : World} (h : Grow a b) (g : Grow b c) : Grow a c := by
  obtain ⟨l, hl⟩ := h.log
  obtain ⟨l', hl'⟩ := g.log
  refine ⟨⟨l ++ l', by rw [hl', hl, List.append_assoc]⟩, Nat.le_trans h.nstore g.nstore, Nat.le_trans h.nsub g.nsub, fun s hs => ?_, Nat.le_trans h.next g.next, fun o ho => ?_, fun s hs => ?_⟩
  · rw [g.sub s (Nat.lt_of_lt_of_le hs h.nsub), h.sub s hs]
  · rw [g.heap o (Nat.lt_of_lt_of_le ho h.next), h.heap o ho]
  · have := g.start s (Nat.lt_of_lt_of_le hs h.nstore); have := h.start s hs; simp_all

theorem Step.grow (h : Step b n w w') : Grow w w' := by
  cases h
  case make v start =>
    refine ⟨⟨_, rfl⟩, Nat.le_succ _, Nat.le_refl _, fun _ _ => rfl, ?_, fun o ho => ?_, fun s hs => ?_⟩
    · simp [World.make, World.alloc]; omega
    · simp only [World.make, World.alloc, upd]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp only [World.make, upd]; rw [ite_eq_right (by omega)]; exact ⟨rfl, rfl, rfl⟩
  case alloc x _ =>
    refine ⟨⟨[], by simp [World.alloc]⟩, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, Nat.le_succ _, fun o ho => ?_, fun s hs => ⟨rfl, rfl, rfl⟩⟩
    simp only [World.alloc, upd]; rw [ite_eq_right (by omega)]
  case join1 s r i _ _ =>
    refine ⟨⟨_, by simp only [World.note, World.join, List.append_assoc]; rfl⟩, Nat.le_refl _, Nat.le_succ _, fun sid hs => ?_, Nat.le_refl _, fun _ _ => rfl, fun s' hs => ?_⟩
    · simp only [World.note, World.join, upd]; rw [ite_eq_right (by omega)]
    · simp only [World.note, World.join, upd]; split <;> simp_all
  case join s r i _ _ =>
    refine ⟨⟨_, rfl⟩, Nat.le_refl _, Nat.le_succ _, fun sid hs => ?_, Nat.le_refl _, fun _ _ => rfl, fun s' hs => ?_⟩
    · simp only [World.join, upd]; rw [ite_eq_right (by omega)]
    · simp only [World.join, upd]; split <;> simp_all
  case leave s sid h _ _ =>
    simp only [World.leave, h, ite_true]
    refine ⟨⟨_, rfl⟩, Nat.le_refl _, Nat.le_refl _, fun sid hs => rfl, Nat.le_refl _, fun _ _ => rfl, fun s' hs => ?_⟩
    simp only [upd]; split <;> simp_all
  case leaveLast s sid f h _ _ _ =>
    simp only [World.leave, h, ite_true, World.note]
    refine ⟨⟨_, by simp only [List.append_assoc]; rfl⟩, Nat.le_refl _, Nat.le_refl _, fun sid hs => rfl, Nat.le_refl _, fun _ _ => rfl, fun s' hs => ?_⟩
    simp only [upd]; split <;> simp_all
  case clear => exact ⟨⟨[], by simp⟩, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  all_goals
    refine ⟨⟨_, rfl⟩, Nat.le_refl _, Nat.le_refl _, fun sid hs => rfl, Nat.le_refl _, fun _ _ => rfl, fun s' hs => ?_⟩
    first
      | exact ⟨rfl, rfl, rfl⟩
      | (simp only [World.write, World.begin, World.halt, upd]; split <;> simp_all)

theorem Steps.grow (h : Steps b n w w') : Grow w w' := by
  induction h with
  | refl => exact .rfl' _
  | tail _ s ih => exact ih.trans s.grow

theorem Steps.trans {w1 w2 : World} (h : Steps b n w w1) (g : Steps b n w1 w2) : Steps b n w w2 := by
  induction g with
  | refl => exact h
  | tail _ s ih => exact ih.tail s

theorem Steps.one (h : Step b n w w') : Steps b n w w' := .tail .refl h

theorem Can.mono {b' n' : Nat} {y : Why} {f : Val} {args : List Val} (hb : b' ≤ b) (hn : n' ≤ n) (h : Can b n w y f args) : Can b' n' w y f args := by
  cases y <;> simp only [Can] at h ⊢ <;> first | exact h | exact ⟨Nat.le_trans ‹_› h.1, h.2⟩

theorem Step.mono {b' n' : Nat} (hb : b' ≤ b) (hn : n' ≤ n) (h : Step b n w w') : Step b' n' w w' := by
  cases h
  case push t sid h1 h2 h3 h4 => exact .push t sid (Nat.le_trans hb h1) h2 h3 h4
  case begin s sid f h1 h2 h3 h4 => exact .begin s sid f h1 h2 (Nat.le_trans hn h3) h4
  case call y f args h => exact .call y f args (h.mono hb hn)
  all_goals constructor <;> assumption

theorem Steps.mono {b' n' : Nat} (hb : b' ≤ b) (hn : n' ≤ n) (h : Steps b n w w') : Steps b' n' w w' := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (s.mono hb hn)

/-- An event that belongs to a set with the number `b` or a later one, and to a record with the number `n` or a later one. -/
def New (b n : Nat) : Ev → Prop
  | .enq t _ _ => b ≤ t
  | .call (.inv t _) _ _ => b ≤ t
  | .call (.first sid) _ _ => n ≤ sid
  | .started _ sid _ => n ≤ sid
  | _ => True

theorem Step.seg (h : Step b n w w') : ∃ l, w'.log = w.log ++ l ∧ ∀ e ∈ l, New b n e := by
  cases h
  case leave s sid h _ _ => simp only [World.leave, h, ite_true]; exact ⟨_, rfl, by simp [New]⟩
  case leaveLast s sid f h _ _ _ => simp only [World.leave, h, ite_true, World.note, List.append_assoc]; exact ⟨_, rfl, by simp [New]⟩
  case call y f args h => refine ⟨_, rfl, ?_⟩; cases y <;> first | simp [New]; done | simpa [New] using h.1
  case push t sid h1 h2 h3 h4 => exact ⟨_, rfl, by simpa [New] using h1⟩
  case begin s sid f _ _ h _ => exact ⟨_, rfl, by simpa [New] using h⟩
  case join1 => simp only [World.join, World.note, List.append_assoc]; exact ⟨_, rfl, by simp [New]⟩
  case alloc => exact ⟨[], by simp [World.alloc], by simp⟩
  case clear => exact ⟨[], by simp, by simp⟩
  all_goals exact ⟨_, rfl, by simp [New]⟩

/-- The events of a run. -/
theorem Steps.seg (h : Steps b n w w') : ∃ l, w'.log = w.log ++ l ∧ ∀ e ∈ l, New b n e := by
  induction h with
  | refl => exact ⟨[], by simp, by simp⟩
  | tail _ s ih =>
    obtain ⟨l, h1, h2⟩ := ih
    obtain ⟨l', h3, h4⟩ := s.seg
    exact ⟨l ++ l', by rw [h3, h1, List.append_assoc], fun e he => (List.mem_append.1 he).elim (h2 e) (h4 e)⟩

theorem Steps.new (h : Steps b n w w') : ∀ e ∈ w'.log, e ∈ w.log ∨ New b n e := by
  obtain ⟨l, h1, h2⟩ := h.seg
  intro e he; rw [h1] at he; exact (List.mem_append.1 he).imp_right (h2 e)

/-! ## The invariant is kept -/

theorem fnOf_alloc (I : Inv w) (x : Obj) (f : Val) : (w.alloc x).fnOf f = if f = .obj w.next then x.fn else w.fnOf f := by
  cases f <;> simp [World.fnOf, World.alloc, upd]
  split <;> simp

theorem Grow.fnOf (I : Inv w) (g : Grow w w') {f : Val} {x : Fn} (h : w.fnOf f = some x) : w'.fnOf f = some x := by
  cases f <;> simp only [World.fnOf] at h ⊢ <;> try cases h
  rename_i o
  cases e : w.heap o with
  | none => rw [e] at h; cases h
  | some y => rw [g.heap o (I.heapLt o y e)]; rw [e] at h ⊢; exact h

theorem Grow.fnOK (g : Grow w w') {f : Fn} (h : FnOK w f) : FnOK w' f := by
  obtain ⟨l, hl⟩ := g.log
  cases f <;> simp only [FnOK] at h ⊢ <;> try exact Nat.lt_of_lt_of_le h g.nstore
  obtain ⟨h1, h2, f, x, h3⟩ := h
  exact ⟨Nat.lt_of_lt_of_le h1 g.nsub, by rw [g.sub _ h1]; exact h2, f, x, by rw [hl]; exact List.mem_append_left _ h3⟩

theorem Grow.mem (g : Grow w w') {e : Ev} (h : e ∈ w.log) : e ∈ w'.log := by
  obtain ⟨l, hl⟩ := g.log; rw [hl]; exact List.mem_append_left _ h

end Pkg20StdlibReactivity09
end SvelteStdlib
