/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-10: what the log of a program can be (`Legal`), the invariant that links the
  state and the log (`Inv`), and the changes that the algorithms make (`Change`).
-/
import SvelteStdlib.Pkg20StdlibReactivity10

namespace SvelteStdlib
namespace Pkg20StdlibReactivity10

open Store (upd)

/-! ## What the log says -/

/-- The value that the run callback of the dependency `i` of the period `p` received last. -/
def lastRecv (l : List Ev) (p i : Nat) : Option Value :=
  l.foldl (fun a e => match e with | .recv q j v => if q = p ∧ j = i then some v else a | _ => a) none

/-- The index `i` is pending in the period `p`: the dependency was invalidated and has not delivered a value since. -/
def pendingAt (l : List Ev) (p i : Nat) : Bool :=
  l.foldl (fun a e => match e with | .recv q j _ => if q = p ∧ j = i then false else a | .pend q j => if q = p ∧ j = i then true else a | _ => a) false

/-- The subscriber records of the store `s`. -/
def subsAt (l : List Ev) (s : Nat) : List Nat :=
  l.foldl (fun a e => match e with | .join t sid _ => if t = s then a ++ [sid] else a | .leave t sid => if t = s then a.filter (· ≠ sid) else a | _ => a) []

/-- The value of the store `s`: the last one written, or the value that it was created with. -/
def valueAt (l : List Ev) (s : Nat) : Value :=
  l.foldl (fun a e => match e with | .made t _ v => if t = s then v else a | .wrote t v _ => if t = s then v else a | _ => a) .undef

theorem lastRecv_snoc (l : List Ev) (e : Ev) (p i : Nat) :
    lastRecv (l ++ [e]) p i = match e with | .recv q j v => if q = p ∧ j = i then some v else lastRecv l p i | _ => lastRecv l p i := by
  simp only [lastRecv, List.foldl_append, List.foldl]

theorem pendingAt_snoc (l : List Ev) (e : Ev) (p i : Nat) :
    pendingAt (l ++ [e]) p i = match e with
      | .recv q j _ => if q = p ∧ j = i then false else pendingAt l p i
      | .pend q j => if q = p ∧ j = i then true else pendingAt l p i
      | _ => pendingAt l p i := by
  simp only [pendingAt, List.foldl_append, List.foldl]

theorem subsAt_snoc (l : List Ev) (e : Ev) (s : Nat) :
    subsAt (l ++ [e]) s = match e with
      | .join t sid _ => if t = s then subsAt l s ++ [sid] else subsAt l s
      | .leave t sid => if t = s then (subsAt l s).filter (· ≠ sid) else subsAt l s
      | _ => subsAt l s := by
  simp only [subsAt, List.foldl_append, List.foldl]

theorem valueAt_snoc (l : List Ev) (e : Ev) (s : Nat) :
    valueAt (l ++ [e]) s = match e with
      | .made t _ v => if t = s then v else valueAt l s
      | .wrote t v _ => if t = s then v else valueAt l s
      | _ => valueAt l s := by
  simp only [valueAt, List.foldl_append, List.foldl]

/-- Where a value written to the store `s` comes from: a call of `set`; the result of the argument of `update`; the result of the callback, if the store is derived with an
    automatic callback. -/
def Origin (l : List Ev) (s : Nat) (v : Value) : Prop :=
  (∃ y args, l.getLast? = some (.call y (.fn (.set s)) args) ∧ v = arg args 0) ∨
  l.getLast? = some (.ret (.upd s) v) ∨
  ∃ p vs n deps single fn u, l.getLast? = some (.ret (.fn p vs) v) ∧ .opened s p n ∈ l ∧ .made s (.derived deps single fn true) u ∈ l

/-- sync of the period `p` found nothing pending, and at most the cleanup function was called since. -/
def Checked (l : List Ev) (p : Nat) (auto : Bool) : Prop :=
  ∃ a c, l = a ++ .sync p :: c ∧ (c = [] ∨ auto = false ∧ ∃ g m x, c = .call (.cleanup p) g [] :: m ++ [.ret (.cleanup p) x])

/-- What precedes an event in the log of a program. -/
def Allowed (l : List Ev) : Ev → Prop
  | .call (.fn p vs) f args => ∃ s deps single auto v, .opened s p deps.length ∈ l ∧ .made s (.derived deps single f auto) v ∈ l ∧
      vs = (List.range deps.length).map (lastRecv l p) ∧ args = [if single then (lastRecv l p 0).getD .undef else .values p, .fn (.set s), .fn (.update s)] ∧ Checked l p auto
  | .call (.upd s) _ _ => ∃ y args, l.getLast? = some (.call y (.fn (.update s)) args)
  | .ret (.upd s) _ => ∃ f args, .call (.upd s) f args ∈ l
  | .sync p => .ready p ∈ l ∧ .over p ∉ l ∧ ∀ s n, .opened s p n ∈ l → ∀ i, i < n → pendingAt l p i = false
  | .ready p => (∃ s n, .opened s p n ∈ l) ∧ ∀ s n, .opened s p n ∈ l → ∀ i, i < n → ∃ s' sid, .join s' sid (.dep p i) ∈ l ∧ lastRecv l p i ≠ none
  | .join s _ (.dep p i) => .ready p ∉ l ∧ ∃ d deps single fn auto v, .opened d p deps.length ∈ l ∧ .made d (.derived deps single fn auto) v ∈ l ∧ deps[i]? = some (.store s)
  | .opened s _ _ => ∃ a sid t, l = a ++ [.join s sid t] ∧ subsAt a s = []
  | .leave s sid => ∀ p i, .join s sid (.dep p i) ∈ l → .closing p ∈ l
  | .closing p => ∀ s n, .opened s p n ∈ l → subsAt l s = []
  | .over p => .closing p ∈ l ∧ ∀ s sid i, .join s sid (.dep p i) ∈ l → sid ∉ subsAt l s
  | .wrote s v _ => Origin l s v
  | .made s k _ => (∀ ds f a, k = .derived ds true f a → ds.length = 1) ∧ ∀ k' v, .made s k' v ∉ l
  | .recv p i v => ∃ s sid, .join s sid (.dep p i) ∈ l ∧ ((∃ k, .made s k v ∈ l) ∨ ∃ b, .wrote s v b ∈ l)
  | _ => True

/-- Every event of the log is allowed after the events before it. -/
def Legal (l : List Ev) : Prop := ∀ a e c, l = a ++ e :: c → Allowed a e

theorem Legal.snoc {l : List Ev} {e : Ev} (h : Legal l) (he : Allowed l e) : Legal (l ++ [e]) := by
  intro a e' c hl
  rcases List.eq_nil_or_concat c with rfl | ⟨c', x, rfl⟩
  · have := List.append_inj' hl rfl; obtain ⟨h1, h2⟩ := this; cases h2; subst h1; exact he
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hl
    have := List.append_inj' hl rfl
    exact h a e' c' this.1

/-- A store was subscribed while its stop function was running or after it threw, or [[Stop]] changed while the stop function was running. Then [[Stop]] can be null although the store
    has subscribers and dependencies. -/
def Messy (l : List Ev) : Prop := ∃ s, .again s ∈ l ∨ .halted s true ∈ l

/-- After the run callback of the dependency `i` of `p` had been called, its store `s` was written while it was not started, so that nobody was notified. -/
def Missed (l : List Ev) (s p i : Nat) : Prop := ∃ a v c x, l = a ++ .wrote s v false :: c ∧ .recv p i x ∈ a

/-- The value of the last notification of the record `sid` in `q`, or `x`. -/
def lastFor (sid : Nat) (q : List (Nat × Value)) (x : Value) : Value := q.foldl (fun a e => if e.1 = sid then e.2 else a) x

/-! ## The invariant -/

/-- The state agrees with the log. -/
structure View (w : World) : Prop where
  subs : ∀ s, (w.store s).subs = subsAt w.log s
  value : ∀ s, (w.store s).value = valueAt w.log s
  vals : ∀ p i, (w.per p).vals i = lastRecv w.log p i
  pend : ∀ p i, (w.per p).pending i = pendingAt w.log p i
  started : ∀ p, (w.per p).started = true ↔ .ready p ∈ w.log ∧ .over p ∉ w.log
  made : ∀ s k v, .made s k v ∈ w.log → s < w.nstore ∧ (w.store s).kind = k
  made' : ∀ s, s < w.nstore → ∃ v, .made s (w.store s).kind v ∈ w.log
  opened : ∀ s p n, .opened s p n ∈ w.log → p < w.nper ∧ (w.per p).store = s ∧ n = (w.deps p).length
  opened' : ∀ p, p < w.nper → .opened (w.per p).store p (w.deps p).length ∈ w.log ∧ (w.per p).store < w.nstore ∧
    ∃ deps single fn auto, (w.store (w.per p).store).kind = .derived deps single fn auto
  join : ∀ s sid t, .join s sid t ∈ w.log → sid < w.nsub ∧ (w.sub sid).store = s ∧ (w.sub sid).tgt = t
  join' : ∀ sid, sid < w.nsub → .join (w.sub sid).store sid (w.sub sid).tgt ∈ w.log

/-- The subscriber records and the periods. -/
structure Shape (w : World) : Prop where
  subLt : ∀ s sid, sid ∈ (w.store s).subs → sid < w.nsub ∧ (w.sub sid).store = s
  subOld : ∀ s, w.nstore ≤ s → (w.store s).subs = []
  subStore : ∀ sid, sid < w.nsub → (w.sub sid).store < w.nstore
  out : ∀ sid p i, (w.sub sid).out = true → (w.sub sid).tgt ≠ .dep p i
  dep : ∀ sid, sid < w.nsub → ∀ p i, (w.sub sid).tgt = .dep p i → p < w.nper ∧ (w.deps p)[i]? = some (.store (w.sub sid).store)
  uniq : ∀ sid sid', sid < w.nsub → sid' < w.nsub → ∀ p i, (w.sub sid).tgt = .dep p i → (w.sub sid').tgt = .dep p i → sid = sid'
  unsubs : ∀ p j sid, (w.per p).unsubs[j]? = some sid → sid < w.nsub ∧ (w.sub sid).tgt = .dep p j ∧ (w.per p).vals j ≠ none
  ready : ∀ p, .ready p ∈ w.log → p < w.nper ∧ (w.per p).unsubs.length = (w.deps p).length ∧
    ∀ sid, sid < w.nsub → ∀ i, (w.sub sid).tgt = .dep p i → (w.per p).unsubs[i]? = some sid
  over : ∀ p, .over p ∈ w.log → .closing p ∈ w.log
  closing : ∀ p, .closing p ∈ w.log → .ready p ∈ w.log
  began : ∀ s p, .began s p ∈ w.log → .ready p ∈ w.log ∧ (w.per p).store = s
  stop : ∀ s p, (w.store s).stop = some (.period p) → .began s p ∈ w.log
  held : ∀ sid, sid < w.nsub → ∀ p i, (w.sub sid).tgt = .dep p i → .closing p ∉ w.log → sid ∈ (w.store (w.sub sid).store).subs
  blank : ∀ p, w.nper ≤ p → (∀ i, (w.per p).vals i = none) ∧ (∀ i, (w.per p).pending i = false) ∧ (w.per p).unsubs = [] ∧ (w.per p).cleanup = none ∧ (w.per p).started = false
  auto : ∀ p deps single fn, (w.store (w.per p).store).kind = .derived deps single fn true → (w.per p).cleanup = none

/-- The store notification queue, and the values that the dependencies delivered. -/
structure Queue (w : World) : Prop where
  idx : w.idx ≤ w.queue.length
  queue : ∀ e, e ∈ w.queue → e.1 < w.nsub ∧ ∃ b, .wrote (w.sub e.1).store e.2 b ∈ w.log
  pend : ∀ p i, (w.per p).pending i = true → ∃ e, e ∈ w.queue.drop w.idx ∧ e.1 < w.nsub ∧ (w.sub e.1).tgt = .dep p i
  unheard : ¬ Messy w.log → ∀ sid, sid < w.nsub → ∀ p i, (w.sub sid).tgt = .dep p i → (w.per p).vals i = none →
    (∀ e, e ∈ w.queue → e.1 ≠ sid) ∧ (sid ∈ (w.store (w.sub sid).store).subs → (w.store (w.sub sid).store).stop = none)
  current : ¬ Messy w.log → ∀ sid, sid < w.nsub → ∀ p i x, (w.sub sid).tgt = .dep p i → sid ∈ (w.store (w.sub sid).store).subs → (w.per p).vals i = some x →
    ¬ Missed w.log (w.sub sid).store p i → lastFor sid (w.queue.drop w.idx) x = (w.store (w.sub sid).store).value
  tidy : ¬ Messy w.log → ∀ p s, .began s p ∈ w.log → .over p ∉ w.log → (w.store s).stop = some (.period p)

/-- The invariant. -/
structure Inv (w : World) : Prop where
  legal : Legal w.log
  view : View w
  shape : Shape w
  queue : Queue w

/-! ## The changes -/

/-- The condition for a dependency record that joins the store `s`: the start of its period runs, in a call that may change the periods from `b` on. -/
def TgtOk (b : Nat) (w : World) (s : Nat) (t : Target) : Prop :=
  ∀ p i, t = .dep p i → b ≤ p ∧ p < w.nper ∧ .ready p ∉ w.log ∧ (w.deps p)[i]? = some (.store s) ∧ ∀ sid, sid < w.nsub → (w.sub sid).tgt ≠ .dep p i

/-- The events that change nothing but the log, and need no condition except those of `update`. -/
def Plain (l : List Ev) : Ev → Prop
  | .call (.fn _ _) _ _ => False
  | .call (.upd s) _ _ => ∃ y args, l.getLast? = some (.call y (.fn (.update s)) args)
  | .call _ _ _ => True
  | .ret (.upd s) _ => ∃ f args, .call (.upd s) f args ∈ l
  | .ret _ _ => True
  | .threw _ => True
  | _ => False

/-- The changes of the state by the algorithms. `b` and `m`: a call that runs inside the start of a period `p < b` does not change its list of unsubscribers, and one that runs inside the `subscribe` of a
    record `sid < m` does not end that `subscribe`. -/
inductive Change (b m : Nat) : World → World → Prop where
  | note (w e) (h : Plain w.log e) : Change b m w (w.note e)
  | callFn (w p f deps single auto) (hp : p < w.nper) (hk : (w.store (w.per p).store).kind = .derived deps single f auto) (hc : Checked w.log p auto) :
      Change b m w (w.note (.call (.fn p (w.elems p)) f [if single then ((w.per p).vals 0).getD .undef else .values p, .fn (.set (w.per p).store), .fn (.update (w.per p).store)]))
  | sync (w p) (hs : (w.per p).started = true) (hn : w.isPending p = false) : Change b m w (w.note (.sync p))
  | closing (w p) (hs : (w.store (w.per p).store).stop = some (.period p)) (he : (w.store (w.per p).store).subs = []) : Change b m w (w.note (.closing p))
  | make (w k v) (hk : ∀ ds f a, k = .derived ds true f a → ds.length = 1) : Change b m w (w.make k v)
  | publish (w s v) (hs : s < w.nstore) (ho : Origin w.log s v) : Change b m w (w.publish s v)
  | take (w sid v) (hq : w.queue[w.idx]? = some (sid, v)) : Change b m w (w.pop.reach sid v)
  | clear (w) (hq : w.queue[w.idx]? = none) : Change b m w w.clear
  | join (w s t) (hs : s < w.nstore) (he : (w.store s).subs = []) (ht : TgtOk b w s t) : Change b m w (w.join s t)
  | enter (w s t) (hs : s < w.nstore) (he : (w.store s).subs ≠ []) (ht : TgtOk b w s t) : Change b m w ((w.join s t).reach w.nsub (w.store s).value)
  | begin (w s f sid l) (hm : m ≤ sid) (hl : (w.store s).subs = sid :: l)
      (hu : ¬ Messy w.log → ∀ p i, (w.sub sid).tgt = .dep p i → (w.per p).vals i = none)
      (ho : ¬ Messy w.log → ∀ sid', sid' ∈ l → ∀ p i, (w.sub sid').tgt = .dep p i → (w.per p).vals i ≠ none)
      (hs : (w.store s).stop = none ∨ Messy w.log) (hf : ∀ p, f = .period p → .ready p ∈ w.log ∧ (w.per p).store = s) :
      Change b m w ((w.begin s f).reach sid (w.store s).value)
  | give (w sid) (hm : m ≤ sid) (hs : sid < w.nsub) (ht : ∀ p i, (w.sub sid).tgt ≠ .dep p i) : Change b m w (w.give sid)
  | leave (w sid) (hs : sid < w.nsub) (h : (w.sub sid).out = true ∨ ∃ p i, (w.sub sid).tgt = .dep p i ∧ .closing p ∈ w.log) : Change b m w (w.leave sid)
  | openPer (w s) (hs : s < w.nstore) (hk : ∃ deps single fn auto, (w.store s).kind = .derived deps single fn auto) (hj : Allowed w.log (.opened s 0 0)) : Change b m w (w.openPer s)
  | keep (w p sid) (hb : b ≤ p) (hp : p < w.nper) (hr : .ready p ∉ w.log) (hs : sid < w.nsub) (ht : (w.sub sid).tgt = .dep p (w.per p).unsubs.length)
      (hv : (w.per p).vals (w.per p).unsubs.length ≠ none) : Change b m w (w.keep p sid)
  | ready (w p) (hb : b ≤ p) (hp : p < w.nper) (hr : .ready p ∉ w.log) (hl : (w.per p).unsubs.length = (w.deps p).length)
      (ha : ∀ sid, sid < w.nsub → ∀ i, (w.sub sid).tgt = .dep p i → (w.per p).unsubs[i]? = some sid) : Change b m w (w.ready p)
  | over (w p) (hc : .closing p ∈ w.log) (hl : ∀ sid, sid ∈ (w.per p).unsubs → sid ∉ (w.store (w.sub sid).store).subs) : Change b m w (w.over p)
  | halt (w s f) (hf : ∀ p, f = .period p → .over p ∈ w.log) : Change b m w (w.halt s f)
  | setCleanup (w p c) (hp : p < w.nper) (hk : ∃ deps single fn, (w.store (w.per p).store).kind = .derived deps single fn false) : Change b m w (w.setCleanup p c)

end Pkg20StdlibReactivity10
end SvelteStdlib
