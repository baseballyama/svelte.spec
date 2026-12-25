/-
  Annex D.9 (SvelteAsync), work package 08-async-04: the development warning `await_waterfall`
  (async.warn.waterfall, sec-async-derived-warnings) over the machine of `Pkg08Async04Machine.lean`:
  an async derived obtains a new value when its evaluation finishes, it is read when a template
  expression that reads it is evaluated, or by other code, and a timer task warns for every async
  derived whose new value has not been read.
-/
import SvelteAsync.Pkg08Async04Thm

namespace SvelteAsync.Full.Pkg08Async04

open SvelteReactivity (Sig Graph trueVal)
open SvelteAsync (Rid)

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- The signals that a synchronous expression reads when they have the values `o`
  (sec-async-derived). -/
def keys (o : Key → V) : KProg V → List Key
  | .pure _ => []
  | .read k f => k :: keys o (f (o k))

/-- Whether evaluation `e` of async signal `j` is the current one of a batch in which `j` does not already
  have the value `v` (async.warn.waterfall, async.derived.equal, sec-settlerun step 4). -/
def isNew (S : St V) (j e : Nat) (v : V) : List (Bat V) → Bool
  | [] => false
  | b :: older =>
    if b.cur j = some e then
      match asyOut S.evs S.shown older b j with
      | some (.ok v') => decide (v' ≠ v)
      | _ => true
    else isNew S j e v older

/-- The input gives async signal `j` a new value (async.warn.waterfall): it finishes the current
  evaluation of `j` in an open batch, with a value that `j` does not have in the view of that batch. -/
def obtains (c : Cmp V) (S : St V) (op : Op V) (j : Nat) : Bool :=
  match op with
  | .resume e th inp =>
    match S.evs[e]? with
    | some (i, x) =>
      decide (i = j) && x.out.isNone &&
        match (resume (worldAt S c i e S.bs) th inp x).out with
        | some (.ok v) => isNew S i e v S.bs
        | _ => false
    | none => false
  | _ => false

/-- The template expressions that are evaluated when the content changes from that of `S` to that of `S'`
  (sec-commitbatch, step 7): all of them when the content is created, and otherwise those that have
  read a signal whose value has changed. -/
def evaluated (c : Cmp V) (S S' : St V) : List (KProg V) :=
  match dom c S', dom c S with
  | some (.ok _), some (.ok _) => c.tags.filter (fun p => (keys (real c S) p).any (fun k => decide (real c S k ≠ real c S' k)))
  | some (.ok _), _ => c.tags
  | _, _ => []

/-- The template reads async signal `j` when the content changes from that of `S` to that of `S'`
  (async.warn.waterfall). -/
def tagRead (c : Cmp V) (S S' : St V) (j : Nat) : Bool :=
  (evaluated c S S').any (fun p => decide (Key.asy j ∈ keys (real c S') p))

/-- The label is a read of async signal `j` (async.warn.waterfall). -/
def Lab.readsAsy (j : Nat) : Lab V → Bool
  | .rd k _ _ => decide (k = .asy j)
  | _ => false

/-- How often the code of evaluations has read async signal `j` (async.warn.waterfall). -/
def evReads (evs : List (Nat × E V)) (j : Nat) : Nat := (evs.map (fun p => p.2.tr.countP (·.2.readsAsy j))).sum

/-- The template, or the code of an async derived or async expression, reads async signal `j` in the input
  that leads from `S` to `S'` (async.warn.waterfall). -/
def readIn (c : Cmp V) (S S' : St V) (j : Nat) : Bool := tagRead c S S' j || decide (evReads S'.evs j ≠ evReads S.evs j)

/-- An input of a component with async deriveds and timers (async.warn.waterfall): an input of the
  machine, a read of async derived `j` by other code, and a timer task that runs after the timers set
  before it (`setTimeout` with no delay). -/
inductive WOp (V : Type) where
  | op (o : Op V)
  | peek (j : Nat)
  | timer

/-- The state with the async deriveds whose new value has not been read (`fresh`), and the warnings
  `await_waterfall`, the latest first (async.warn.waterfall). -/
structure WSt (V : Type) where
  st : St V
  fresh : List Nat := []
  warned : List Nat := []

/-- One input (async.warn.waterfall). `der j` tells that `j` is an async derived declared in an instance
  script. -/
def wstep (c : Cmp V) (der : Nat → Bool) (W : WSt V) : WOp V → WSt V
  | .op o =>
    let S' := step c W.st o
    let got := (List.range c.n).filter (fun j => der j && obtains c W.st o j && !decide (j ∈ W.fresh))
    { W with st := S', fresh := (got ++ W.fresh).filter (fun j => !readIn c W.st S' j) }
  | .peek j => { W with fresh := W.fresh.filter (fun i => decide (i ≠ j)) }
  | .timer => { W with fresh := [], warned := if c.dev then W.fresh ++ W.warned else W.warned }

/-- The state after a list of inputs, the latest first (async.warn.waterfall). -/
def wrun (c : Cmp V) (der : Nat → Bool) : List (WOp V) → WSt V
  | [] => { st := mounted c }
  | w :: l => wstep c der (wrun c der l) w

/-- The input gives async derived `j` a new value (async.warn.waterfall). -/
def Gets (c : Cmp V) (der : Nat → Bool) (l : List (WOp V)) (w : WOp V) (j : Nat) : Prop :=
  ∃ o, w = .op o ∧ der j = true ∧ obtains c (wrun c der l).st o j = true

/-- The input reads async derived `j` (async.warn.waterfall): the template, the code of an evaluation, or
  other code. -/
def ReadBy (c : Cmp V) (der : Nat → Bool) (l : List (WOp V)) (w : WOp V) (j : Nat) : Prop :=
  w = .peek j ∨ ∃ o, w = .op o ∧ readIn c (wrun c der l).st (step c (wrun c der l).st o) j = true

omit [DecidableEq V] [Inhabited V] in
theorem reach_later {c : Cmp V} [DecidableEq V] [Inhabited V] (der : Nat → Bool) : ∀ l, Reach c (wrun c der l).st
  | [] => .mount
  | .op o :: l => .step o (reach_later der l)
  | .peek _ :: l => reach_later (c := c) der l
  | .timer :: l => reach_later (c := c) der l

theorem obtains_lt {c : Cmp V} {S : St V} (h : Reach c S) {o : Op V} {j : Nat} (ho : obtains c S o j = true) : j < c.n := by
  simp only [obtains] at ho
  split at ho
  · split at ho
    · next hx =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
      rw [← ho.1.1]
      exact ((reach_inv h).evs _ _ _ hx).2
    · simp at ho
  · simp at ho

theorem fresh_cons (c : Cmp V) (der : Nat → Bool) (w : WOp V) (l : List (WOp V)) (j : Nat) :
    j ∈ (wrun c der (w :: l)).fresh ↔
      (Gets c der l w j ∨ (j ∈ (wrun c der l).fresh ∧ w ≠ .timer)) ∧ ¬ ReadBy c der l w j := by
  cases w with
  | timer => simp [wrun, wstep, Gets, ReadBy]
  | peek i =>
    simp only [wrun, wstep, Gets, ReadBy, List.mem_filter, decide_eq_true_eq]
    simp only [WOp.peek.injEq, reduceCtorEq, false_and, exists_false, false_or, or_false, ne_eq, not_false_eq_true, and_true]
    exact and_congr_right fun _ => ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
  | op o =>
    simp only [wrun, wstep, Gets, ReadBy, List.mem_filter, List.mem_append, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, WOp.op.injEq, reduceCtorEq, ne_eq, not_false_eq_true, and_true,
      exists_eq_left', false_or, Bool.not_eq_true]
    refine and_congr_left fun _ => ?_
    constructor
    · rintro (⟨_, ⟨h1, h2⟩, _⟩ | h)
      · exact .inl ⟨h1, h2⟩
      · exact .inr h
    · rintro (⟨h1, h2⟩ | h)
      · by_cases hf : j ∈ (wrun c der l).fresh
        · exact .inr hf
        · exact .inl ⟨obtains_lt (reach_later der l) h2, ⟨h1, h2⟩, hf⟩
      · exact .inr h

/-- **The value of an async derived waits to be read** (async.warn.waterfall): `j` is in `fresh` exactly when
  an input gave it a new value, and neither that input nor a later one has read it, and no timer
  task has run since. -/
theorem fresh_iff (c : Cmp V) (der : Nat → Bool) (j : Nat) : ∀ l : List (WOp V),
    j ∈ (wrun c der l).fresh ↔ ∃ l2 w l1, l = l2 ++ w :: l1 ∧ Gets c der l1 w j ∧ ¬ ReadBy c der l1 w j ∧
      ∀ l3 w' l4, l2 = l3 ++ w' :: l4 → ¬ ReadBy c der (l4 ++ w :: l1) w' j ∧ w' ≠ .timer
  | [] => by simp [wrun]
  | w0 :: l => by
    rw [fresh_cons, fresh_iff c der j l]
    constructor
    · rintro ⟨h | ⟨⟨l2, w, l1, rfl, h1, h2, h3⟩, h4⟩, h5⟩
      · exact ⟨[], w0, l, rfl, h, h5, fun l3 w' l4 h => by simp at h⟩
      · refine ⟨w0 :: l2, w, l1, rfl, h1, h2, fun l3 w' l4 h => ?_⟩
        cases l3 with
        | nil => simp only [List.nil_append, List.cons.injEq] at h; rw [← h.1, ← h.2]; exact ⟨h5, h4⟩
        | cons x l3 => simp only [List.cons_append, List.cons.injEq] at h; exact h3 l3 w' l4 h.2
    · rintro ⟨l2, w, l1, h, h1, h2, h3⟩
      cases l2 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨.inl h1, h2⟩
      | cons x l2 =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h4, h5⟩ := h3 [] w0 l2 rfl
        exact ⟨.inr ⟨⟨l2, w, l1, rfl, h1, h2, fun l3 w' l4 h => h3 (w0 :: l3) w' l4 (by rw [h]; rfl)⟩, h5⟩, h4⟩

theorem fresh_nodup (c : Cmp V) (der : Nat → Bool) : ∀ l : List (WOp V), (wrun c der l).fresh.Nodup
  | [] => List.nodup_nil
  | .op o :: l => by
    simp only [wrun, wstep]
    refine (List.nodup_append.2 ⟨List.nodup_range.sublist List.filter_sublist, fresh_nodup c der l, ?_⟩).sublist List.filter_sublist
    rintro a ha b hb rfl
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ha
    exact ha.2.2 hb
  | .peek _ :: l => (fresh_nodup c der l).sublist List.filter_sublist
  | .timer :: _ => List.nodup_nil

/-- **`await_waterfall`** (async.warn.waterfall): for every component, every list of inputs `l` and every
  async derived `j`, a timer task that runs then emits exactly one warning for `j` if development mode
  is on, an input in `l` gave `j` a new value, no input since (nor this one) read `j`, and no timer
  task ran since; otherwise it emits none. It emits no other warning. -/
theorem waterfall (c : Cmp V) (der : Nat → Bool) (l : List (WOp V)) :
    ∃ new, (wrun c der (.timer :: l)).warned = new ++ (wrun c der l).warned ∧ new.Nodup ∧
      ∀ j, j ∈ new ↔ c.dev = true ∧ ∃ l2 w l1, l = l2 ++ w :: l1 ∧ Gets c der l1 w j ∧ ¬ ReadBy c der l1 w j ∧
        ∀ l3 w' l4, l2 = l3 ++ w' :: l4 → ¬ ReadBy c der (l4 ++ w :: l1) w' j ∧ w' ≠ .timer := by
  cases hd : c.dev with
  | false => exact ⟨[], by simp [wrun, wstep, hd], List.nodup_nil, by simp⟩
  | true => exact ⟨(wrun c der l).fresh, by simp [wrun, wstep, hd], fresh_nodup c der l, fun j => by simp [fresh_iff]⟩

/-- Only a timer task warns (async.warn.waterfall). -/
theorem waterfall_only_timer (c : Cmp V) (der : Nat → Bool) (l : List (WOp V)) (w : WOp V) (h : w ≠ .timer) :
    (wrun c der (w :: l)).warned = (wrun c der l).warned := by
  cases w with
  | timer => exact absurd rfl h
  | _ => rfl

/-! ## When the template reads -/

omit [DecidableEq V] [Inhabited V] in
/-- An expression reads the same signals while none of those that it has read changes
  (sec-async-dependency-tracking). -/
theorem keys_congr {o o' : Key → V} : ∀ {p : KProg V}, (∀ k ∈ keys o p, o k = o' k) → keys o' p = keys o p
  | .pure _, _ => rfl
  | .read k f, h => by
    simp only [keys] at h ⊢
    have h1 := h k List.mem_cons_self
    rw [← h1, keys_congr (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))]

/-- **A new value that the template shows is read at once** (async.warn.waterfall): when an input shows
  content with a new value of `j`, or shows content for the first time, and a template expression reads
  `j`, this input reads `j`, so that no timer task warns for this value. -/
theorem read_when_shown (c : Cmp V) (der : Nat → Bool) (l : List (WOp V)) (o : Op V) {j : Nat} {p : KProg V} (hp : p ∈ c.tags)
    {vs : List V} (hd : dom c (step c (wrun c der l).st o) = some (.ok vs))
    (hk : Key.asy j ∈ keys (real c (step c (wrun c der l).st o)) p)
    (hn : (∀ vs, dom c (wrun c der l).st ≠ some (.ok vs)) ∨
      real c (wrun c der l).st (.asy j) ≠ real c (step c (wrun c der l).st o) (.asy j)) :
    ReadBy c der l (.op o) j ∧ j ∉ (wrun c der (.op o :: l)).fresh := by
  have key : ReadBy c der l (.op o) j := by
    refine .inr ⟨o, rfl, ?_⟩
    simp only [readIn, Bool.or_eq_true]
    refine .inl ?_
    simp only [tagRead, List.any_eq_true, decide_eq_true_eq]
    refine ⟨p, ?_, hk⟩
    simp only [evaluated, hd]
    split
    · next hs =>
      rw [List.mem_filter]
      refine ⟨hp, ?_⟩
      rcases hn with hn | hn
      · exact absurd hs (hn _)
      · rw [List.any_eq_true]
        refine Classical.byContradiction fun hx => ?_
        have hall : ∀ k ∈ keys (real c (wrun c der l).st) p,
            real c (wrun c der l).st k = real c (step c (wrun c der l).st o) k := by
          intro k hk'
          refine Classical.byContradiction fun hne => hx ⟨k, hk', by simpa using hne⟩
        rw [keys_congr hall] at hk
        exact hn (hall _ hk)
    · exact hp
    · next h _ => exact absurd rfl (h vs)
  exact ⟨key, fun h => ((fresh_cons c der (.op o) l j).1 h).2 key⟩

/-- **While its batch waits, a new value is not read by the template** (async.warn.waterfall): an input
  that changes no committed value reads nothing for the content that is shown, so that an async
  derived which has resolved while other work of its batch is pending waits to be read. -/
theorem not_read_while_pending (c : Cmp V) (S : St V) (o : Op V) (j : Nat)
    (h : ∀ k, real c (step c S o) k = real c S k) (hd : (∃ vs, dom c S = some (.ok vs)) ∨ dom c (step c S o) = none) :
    tagRead c S (step c S o) j = false := by
  simp only [tagRead, evaluated]
  rcases hd with ⟨vs, hd⟩ | hd
  · rw [hd]
    split
    · simp [h]
    · next hx _ _ => simp_all
    · simp
  · rw [hd]; simp

end SvelteAsync.Full.Pkg08Async04
