/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-05: the invariant of the subscription tables
  (sec-store-subscriptions-client). `Inv` relates the tables and the subscriptions to the log of a
  run; every step of the model keeps it (`Reach.inv`).
-/
import SvelteStdlib.Pkg03Scoping05Steps

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg03Scoping05

/-! ## What the log says -/

/-- The value that the event passes to the function that the `h`-th call of `subscribe` received. -/
def Ev.passes (h : Nat) : Ev → Option Val
  | .run h' _ _ v => if h' = h then some v else none
  | .stale h' v => if h' = h then some v else none
  | .got h' v => if h' = h then some v else none
  | _ => none

/-- The most recent value that the store passed to the function that the `h`-th call of `subscribe`
    received, or `none` if it has not called it (calls that threw are not counted). -/
def lastRun (h : Nat) (log : List Ev) : Option Val := log.findSome? (Ev.passes h)

/-- The store that the event leaves in the record of `n` in the table of instance `i`. -/
def Ev.holds (i n : Nat) : Ev → Option Val
  | .get i' n' v => if i' = i ∧ n' = n then some v else none
  | .drop i' n' => if i' = i ∧ n' = n then some .null else none
  | _ => none

/-- The store at the last evaluation of the store subscription `n` of instance `i`; `null` if there was
    none, or if an assignment of the store name has ended the subscription since. -/
def prevStore (i n : Nat) (log : List Ev) : Val := (log.findSome? (Ev.holds i n)).getD .null

/-- The number of the call of `subscribe` that the event makes for the store subscription `n` of `i`. -/
def Ev.subs (i n : Nat) : Ev → Option Nat
  | .sub h i' n' _ => if i' = i ∧ n' = n then some h else none
  | _ => none

/-- The newest call of `subscribe` for the store subscription `n` of instance `i`. -/
def lastSub (i n : Nat) (log : List Ev) : Option Nat := log.findSome? (Ev.subs i n)

def Ev.unsubs (h : Nat) : Ev → Bool
  | .unsub h' _ => h' = h
  | _ => false

/-- How often the function or method that ends the `h`-th subscription has been called. -/
def unsubCount (h : Nat) (log : List Ev) : Nat := log.countP (Ev.unsubs h)

/-- `Q e rest` holds for every event `e` of the log with the events `rest` before it. -/
def Every (Q : Ev → List Ev → Prop) (log : List Ev) : Prop := ∀ l e rest, log = l ++ e :: rest → Q e rest

theorem every_cons {Q : Ev → List Ev → Prop} {e : Ev} {log : List Ev} (h : Q e log) (k : Every Q log) :
    Every Q (e :: log) := by
  intro l e' rest hl
  cases l with
  | nil => simp at hl; obtain ⟨rfl, rfl⟩ := hl; exact h
  | cons a l => simp at hl; exact k l e' rest hl.2

/-- A call of `subscribe` belongs to an evaluation of the store subscription with this store, and the
    store at the evaluation before it was another one (store.sub.subscribe-once, store.sub.lazy). -/
def SubQ : Ev → List Ev → Prop
  | .sub h i n s, rest => ∃ rest', rest = .get i n (.obj s) :: rest' ∧ prevStore i n rest' ≠ .obj s
  | _, _ => True

/-- A subscription of a table is ended only when the store subscription is evaluated with another store,
    when another store is assigned to its store name, or while its instance is destroyed
    (store.sub.lifetime). -/
def UnsubQ : Ev → List Ev → Prop
  | .unsub h _, rest => ∀ i n s, .sub h i n s ∈ rest →
      (∃ v rest', v ≠ .obj s ∧ (rest = .change i n v :: rest' ∨ rest = .assign i n v :: rest')) ∨ .destroy i ∈ rest
  | _, _ => True

/-- The same value, or 0 and -0, which SafeEquals does not distinguish (sec-safeequals). -/
def Val.same (a b : Val) : Prop := a = b ∨ (a.zero = true ∧ b.zero = true)

theorem same_of_safeEq {a b : Val} (h : safeEq a b = true) : a.same b := by
  unfold safeEq at h
  split at h
  · left; simp at h; exact h.symm
  · simp at h
  · simp only [strictEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact .inl h.1
    · exact .inr h

theorem same_trans {a b c : Val} (h : a.same b) (k : b.same c) : a.same c := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact k
  · rcases k with rfl | ⟨k1, k2⟩
    · exact .inr ⟨h1, h2⟩
    · exact .inr ⟨h1, k2⟩

theorem same_symm {a b : Val} (h : a.same b) : b.same a := h.elim (fun h => .inl h.symm) fun h => .inr ⟨h.2, h.1⟩

/-- The call of `subscribe` that the event is about. -/
def Ev.handle : Ev → Option Nat
  | .run h _ _ _ => some h
  | .stale h _ => some h
  | .refused h _ => some h
  | .got h _ => some h
  | .unsub h _ => some h
  | .sub h _ _ _ => some h
  | _ => none

/-! ## The invariant -/

/-- `c` counts the calls of the function or method that ends the subscription `q`: one if its unsubscriber
    has been called, and at most one. -/
def Cnt (h : Nat) (q : Sub) (c : Nat) : Prop := q.closed ≤ 1 ∧ c = if (q.res.bind (target h)).isSome then q.closed else 0

/-- The invariant. `x` is a subscription that is just being opened or ended. -/
structure InvX (x : Option Nat) (st : St) : Prop where
  /-- The current subscription of a record belongs to it, is one to its store, and the source has the
      last value that the store passed to it. -/
  cur : ∀ i n h, (st.tbl i n).cur = some h → h < st.nsub ∧ (st.sub h).i = i ∧ (st.sub h).n = n ∧ (st.sub h).tmp = false ∧
    (st.tbl i n).store = .obj (st.sub h).s ∧ (st.cell (.rcd i n)).val.same ((lastRun h st.log).getD .undef)
  nocur : ∀ i n, (st.tbl i n).cur = none → (st.cell (.rcd i n)).val = .undef ∧ ∀ s, (st.tbl i n).store = .obj s → False
  /-- The unsubscriber of a record is that of its current subscription, which is open. -/
  uns : ∀ i n h, (st.tbl i n).unsub = some h → (st.tbl i n).cur = some h ∧ (st.sub h).closed = 0 ∧ (st.sub h).first = false ∧
    (st.sub h).res ≠ none ∧ n ∈ st.keys i ∧ st.gone i = false
  /-- Every open subscription is that of a record. -/
  opn : ∀ h, h < st.nsub → some h ≠ x → (st.sub h).tmp = false → (st.sub h).res ≠ none → (st.sub h).closed = 0 →
    (st.tbl (st.sub h).i (st.sub h).n).unsub = some h
  cnt : ∀ h, Cnt h (st.sub h) (unsubCount h st.log)
  /-- The log speaks only about calls of `subscribe` that have been made. -/
  frs' : ∀ e h, e ∈ st.log → e.handle = some h → h < st.nsub
  prv : ∀ i n, (st.tbl i n).store = prevStore i n st.log
  mem1 : ∀ h i n s, .sub h i n s ∈ st.log → h < st.nsub ∧ (st.sub h).i = i ∧ (st.sub h).n = n ∧ (st.sub h).s = s ∧
    (st.sub h).tmp = false
  mem2 : ∀ h, h < st.nsub → (st.sub h).tmp = false → .sub h (st.sub h).i (st.sub h).n (st.sub h).s ∈ st.log
  sok : Every SubQ st.log
  uok : Every UnsubQ st.log
  /-- The current subscription of a record is the newest one of the store subscription. -/
  lst : ∀ i n h, (st.tbl i n).cur = some h → lastSub i n st.log = some h

abbrev Inv := InvX none

theorem InvX.frs {x : Option Nat} {st : St} (I : InvX x st) (h : Nat) (hn : st.nsub ≤ h) :
    lastRun h st.log = none ∧ unsubCount h st.log = 0 := by
  constructor
  · simp only [lastRun, List.findSome?_eq_none_iff]
    intro e he
    have := I.frs' e h he
    cases e <;> simp only [Ev.handle, Ev.passes] at this ⊢ <;> split <;> simp_all <;> omega
  · simp only [unsubCount, List.countP_eq_zero]
    intro e he
    have := I.frs' e h he
    cases e <;> simp only [Ev.handle, Ev.unsubs] at this ⊢ <;> simp_all <;> omega

theorem InvX.weaken {st : St} (I : Inv st) (x : Option Nat) : InvX x st :=
  { I with opn := fun h h1 _ => I.opn h h1 (by simp) }

theorem inv_init (sig cur : Nat → Val) : Inv (init sig cur) := by
  constructor <;> simp [init, Cnt, lastRun, lastSub, prevStore, unsubCount, Every]

/-- Changes of the state that the invariant does not speak about. -/
theorem InvX.same {x : Option Nat} {a b : St} (I : InvX x a) (h1 : b.tbl = a.tbl) (h2 : ∀ i n, n ∈ a.keys i → n ∈ b.keys i)
    (h3 : b.gone = a.gone) (h4 : b.sub = a.sub) (h5 : b.nsub = a.nsub) (h6 : b.log = a.log)
    (h7 : ∀ i n, (b.cell (.rcd i n)).val = (a.cell (.rcd i n)).val) : InvX x b := by
  constructor
  · intro i n h; rw [h1, h4, h5, h6, h7]; exact I.cur i n h
  · intro i n; rw [h1, h7]; exact I.nocur i n
  · intro i n h; rw [h1, h4, h3]; intro hh
    have k := I.uns i n h hh
    exact ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, h2 _ _ k.2.2.2.2.1, k.2.2.2.2.2⟩
  · rw [h1, h4, h5]; exact I.opn
  · rw [h4, h6]; exact I.cnt
  · rw [h5, h6]; exact I.frs'
  · rw [h1, h6]; exact I.prv
  · rw [h4, h5, h6]; exact I.mem1
  · rw [h4, h5, h6]; exact I.mem2
  · rw [h6]; exact I.sok
  · rw [h6]; exact I.uok
  · rw [h1, h6]; exact I.lst

/-- Events that say nothing about records and subscriptions. -/
def Ev.quiet : Ev → Bool
  | .run _ _ _ _ => false
  | .stale _ _ => false
  | .got _ _ => false
  | .get _ _ _ => false
  | .drop _ _ => false
  | .sub _ _ _ _ => false
  | .unsub _ _ => false
  | _ => true

theorem InvX.note {x : Option Nat} {st : St} (I : InvX x st) {e : Ev} (he : e.quiet = true)
    (hh : ∀ h, e.handle = some h → h < st.nsub := by intro h hh; cases hh) : InvX x (note e st) := by
  have p : ∀ h, lastRun h (e :: st.log) = lastRun h st.log := by
    intro h; cases e <;> simp_all [Ev.quiet, lastRun, Ev.passes, List.findSome?_cons]
  have q : ∀ i n, prevStore i n (e :: st.log) = prevStore i n st.log := by
    intro i n; cases e <;> simp_all [Ev.quiet, prevStore, Ev.holds, List.findSome?_cons]
  have r : ∀ h, unsubCount h (e :: st.log) = unsubCount h st.log := by
    intro h; cases e <;> simp_all [Ev.quiet, unsubCount, Ev.unsubs, List.countP_cons]
  have s : ∀ h i n s, .sub h i n s ∈ e :: st.log ↔ .sub h i n s ∈ st.log := by
    intro h i n s; cases e <;> simp_all [Ev.quiet]
  constructor
  · intro i n h hh; have k := I.cur i n h hh; exact ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, by simp only [Pkg03Scoping05.note, p]; exact k.2.2.2.2.2⟩
  · exact I.nocur
  · exact I.uns
  · exact I.opn
  · intro h; simp only [Pkg03Scoping05.note, r]; exact I.cnt h
  · intro e' h he' hh'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact hh h hh'
    · exact I.frs' e' h he' hh'
  · intro i n; simp only [Pkg03Scoping05.note, q]; exact I.prv i n
  · intro h i n s' hh; exact I.mem1 h i n s' ((s ..).1 hh)
  · intro h h1 h2; exact (s ..).2 (I.mem2 h h1 h2)
  · exact every_cons (by cases e <;> simp_all [Ev.quiet, SubQ]) I.sok
  · exact every_cons (by cases e <;> simp_all [Ev.quiet, UnsubQ]) I.uok
  · intro i n h hh; have k := I.lst i n h hh
    cases e <;> simp_all [Ev.quiet, Pkg03Scoping05.note, lastSub, Ev.subs, List.findSome?_cons]

/-- A call of a function that `subscribe` received: the event, and the new value of the source of the
    record of which the subscription is the current one. -/
theorem InvX.passed {x : Option Nat} {st : St} (I : InvX x st) {st' : St} {e : Ev} {h : Nat} {v : Val}
    (he : ∀ k, e.passes k = if h = k then some v else none) (hq : (∃ i n, e = .run h i n v) ∨ e = .stale h v ∨ e = .got h v)
    (hl : st'.log = e :: st.log) (hn : h < st.nsub) (h1 : st'.tbl = st.tbl) (h2 : st'.keys = st.keys) (h3 : st'.gone = st.gone)
    (h4 : ∀ k, ∃ g, st'.sub k = { st.sub k with got := g }) (h5 : st'.nsub = st.nsub)
    (hc : ∀ i n, (st.tbl i n).cur ≠ some h → (st'.cell (.rcd i n)).val = (st.cell (.rcd i n)).val)
    (hv : ∀ i n, (st.tbl i n).cur = some h → (st'.cell (.rcd i n)).val.same v) : InvX x st' := by
  have p : ∀ k, lastRun k (e :: st.log) = if h = k then some v else lastRun k st.log := by
    intro k; simp only [lastRun, List.findSome?_cons, he k]; split <;> simp_all
  have q : ∀ i n, prevStore i n (e :: st.log) = prevStore i n st.log := by
    intro i n; rcases hq with ⟨_, _, rfl⟩ | rfl | rfl <;> simp [prevStore, Ev.holds, List.findSome?_cons]
  have r : ∀ k, unsubCount k (e :: st.log) = unsubCount k st.log := by
    intro k; rcases hq with ⟨_, _, rfl⟩ | rfl | rfl <;> simp [unsubCount, Ev.unsubs, List.countP_cons]
  have s : ∀ k i n s, .sub k i n s ∈ e :: st.log ↔ .sub k i n s ∈ st.log := by
    intro k i n s; rcases hq with ⟨_, _, rfl⟩ | rfl | rfl <;> simp
  constructor
  · intro i n k hk
    rw [h1] at hk ⊢
    have c := I.cur i n k hk
    obtain ⟨g, hg⟩ := h4 k
    rw [hg, h5, hl, p]
    refine ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, ?_⟩
    split
    · subst k; exact hv i n hk
    · rename_i hne
      rw [hc i n (by rw [hk]; simpa using fun e => hne e.symm)]; exact c.2.2.2.2.2
  · intro i n hk
    rw [h1] at hk ⊢
    rw [hc i n (by rw [hk]; simp)]; exact I.nocur i n hk
  · intro i n k hk
    rw [h1] at hk ⊢
    obtain ⟨g, hg⟩ := h4 k
    rw [hg, h2, h3]; exact I.uns i n k hk
  · intro k; obtain ⟨g, hg⟩ := h4 k; rw [hg, h1, h5]; exact I.opn k
  · intro k; obtain ⟨g, hg⟩ := h4 k; rw [hg, hl, r]; exact I.cnt k
  · intro e' k he' hk; rw [hl] at he'; rw [h5]
    rcases List.mem_cons.1 he' with rfl | he'
    · rcases hq with ⟨_, _, rfl⟩ | rfl | rfl <;> (injection hk with hk; subst hk; exact hn)
    · exact I.frs' e' k he' hk
  · intro i n; rw [h1, hl, q]; exact I.prv i n
  · intro k i n s' hh
    rw [hl, s] at hh
    obtain ⟨g, hg⟩ := h4 k
    rw [hg, h5]; exact I.mem1 k i n s' hh
  · intro k; obtain ⟨g, hg⟩ := h4 k; rw [hg, h5, hl, s]; exact I.mem2 k
  · rw [hl]; exact every_cons (by rcases hq with ⟨_, _, rfl⟩ | rfl | rfl <;> simp [SubQ]) I.sok
  · rw [hl]; exact every_cons (by rcases hq with ⟨_, _, rfl⟩ | rfl | rfl <;> simp [UnsubQ]) I.uok
  · intro i n k hk; rw [h1] at hk; have := I.lst i n k hk; rw [hl]
    rcases hq with ⟨_, _, rfl⟩ | rfl | rfl <;> simpa [lastSub, Ev.subs, List.findSome?_cons] using this

theorem setSrc_rcd_val (md : Mode) (st : St) (x : Src) (v : Val) (y : Src) (h : y ≠ x) :
    ((setSrc md st x v).2.cell y).val = (st.cell y).val := by
  unfold setSrc; split
  · rfl
  · split
    · split <;> rfl
    · simp [writeSrc, upd, h]

theorem InvX.setSig {x : Option Nat} {st : St} (I : InvX x st) (md : Mode) (i : Nat) (v : Val) :
    InvX x (setSrc md st (.sig i) v).2 := by
  have f := setSrc_frame md st (.sig i) v
  refine I.same f.tbl (by rw [f.keys]; exact fun _ _ h => h) f.gone ?_ f.nsub ?_ fun i n => setSrc_rcd_val _ _ _ _ _ (by simp)
  · unfold setSrc; split
    · rfl
    · split
      · split <;> rfl
      · rfl
  · unfold setSrc; split
    · rfl
    · split
      · split <;> rfl
      · rfl

theorem setSrc_sub (md : Mode) (st : St) (x : Src) (v : Val) :
    (setSrc md st x v).2.sub = st.sub ∧ (setSrc md st x v).2.log = st.log := by
  unfold setSrc; split
  · exact ⟨rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- After a write of a source of a store subscription that did not throw, the source has the value (or 0
    for -0). -/
theorem setSrc_val {md : Mode} {st st' : St} {i n : Nat} {v w : Val} (h : setSrc md st (.rcd i n) v = (.ok w, st')) :
    (st'.cell (.rcd i n)).val.same v := by
  unfold setSrc at h
  split at h
  · simp at h
  · split at h
    · rename_i he
      have he' : (st.cell (.rcd i n)).val.same v := same_of_safeEq he
      simp at h; obtain ⟨_, rfl⟩ := h
      split <;> exact he'
    · simp at h; obtain ⟨_, rfl⟩ := h
      left; simp [writeSrc, upd]

theorem InvX.passRun {x : Option Nat} {st : St} (I : InvX x st) (cfg : Cfg) (hf : cfg.fixed = true) (md : Mode) (s h : Nat)
    (v : Val) : InvX x (passRun cfg md s h v st).2 := by
  unfold Pkg03Scoping05.passRun
  dsimp only
  split
  · rename_i hh
    split
    · rename_i ht
      refine I.passed (h := h) (v := v) (e := .got h v) (fun k => rfl) (by simp) rfl hh.1 rfl rfl rfl
        (got_frame st h v).sub rfl (fun _ _ _ => rfl) fun i n hc => ?_
      have := (I.cur i n h hc).2.2.2.1
      rw [this] at ht; simp at ht
    · split
      · rename_i hc
        refine I.passed (h := h) (v := v) (e := .stale h v) (fun k => rfl) (by simp) rfl hh.1 rfl rfl rfl
          (fun k => ⟨_, rfl⟩) rfl (fun _ _ _ => rfl) fun i n hi => ?_
        have k := I.cur i n h hi
        rw [k.2.1, k.2.2.1, hi] at hc; exact absurd rfl hc.2
      · rename_i hc
        have hc : (st.tbl (st.sub h).i (st.sub h).n).cur = some h := by simpa [hf] using hc
        have other : ∀ i n, (st.tbl i n).cur ≠ some h → Src.rcd i n ≠ .rcd (st.sub h).i (st.sub h).n := by
          intro i n h1 h2; injection h2 with h2 h3; subst h2 h3; exact h1 hc
        split
        · refine I.passed (h := h) (v := v) (e := .run h (st.sub h).i (st.sub h).n v) (fun k => rfl) (.inl ⟨_, _, rfl⟩) rfl hh.1 rfl rfl rfl
            (fun k => ⟨_, rfl⟩) rfl (fun i n hi => ?_) fun i n hi => ?_
          · simp [Pkg03Scoping05.note, silent, upd, other i n hi]
          · have k := I.cur i n h hi
            left; simp [Pkg03Scoping05.note, silent, upd, k.2.1, k.2.2.1]
        · have fr := setSrc_frame md st (.rcd (st.sub h).i (st.sub h).n) v
          have sb := setSrc_sub md st (.rcd (st.sub h).i (st.sub h).n) v
          have vl := setSrc_rcd_val md st (.rcd (st.sub h).i (st.sub h).n) v
          split <;> rename_i heq <;> rw [heq] at fr sb vl
          · have : (setSrc md st (.rcd (st.sub h).i (st.sub h).n) v).2 = st := by
              unfold setSrc at heq ⊢; split at heq
              · rename_i hd; simp [hd]
              · split at heq <;> simp at heq
            rw [heq] at this; simp only at this; subst this
            exact I.note rfl (by intro k hk; injection hk with hk; subst hk; exact hh.1)
          · refine I.passed (h := h) (v := v) (e := .run h (st.sub h).i (st.sub h).n v) (fun k => rfl) (.inl ⟨_, _, rfl⟩) (congrArg (_ :: ·) sb.2) hh.1
              fr.tbl fr.keys fr.gone fr.sub fr.nsub (fun i n hi => vl _ (other i n hi)) fun i n hi => ?_
            have k := I.cur i n h hi
            have := setSrc_val heq
            rw [k.2.1, k.2.2.1] at this; exact this
  · exact I

theorem InvX.sexec {x : Option Nat} {st : St} (I : InvX x st) {cfg : Cfg} (hf : cfg.fixed = true) (md : Mode) (b : By) (s : Nat)
    (c : SCode) : InvX x (sexec cfg md b s c st).2.2 :=
  sexec_ind (P := InvX x) (fun _ i v h => h.setSig _ _ _)
    (fun _ _ h => h.same rfl (fun _ _ h => h) rfl rfl rfl rfl fun _ _ => rfl)
    (fun _ g v h => h.passRun cfg hf md s g v) c st I

/-! ## Ending a subscription -/

theorem callUnsub_inv {st : St} {cfg : Cfg} (hf : cfg.fixed = true) (md : Mode) (h : Nat) (I : InvX (some h) st)
    (hn : h < st.nsub) (hr : (st.sub h).res ≠ none) (hc : (st.sub h).closed = 0) (hu : ∀ i n, (st.tbl i n).unsub ≠ some h)
    (own : ∀ t, UnsubQ (.unsub h t) st.log) : Inv (callUnsub cfg md h st).2.2 := by
  have sb : ∀ k, (setSub st h { st.sub h with closed := (st.sub h).closed + 1 }).sub k =
      if k = h then { st.sub h with closed := 1 } else st.sub k := by
    intro k; simp only [setSub, upd, hc]
  unfold callUnsub
  dsimp only
  split
  · rename_i ht
    constructor
    · intro i n k hk; have c := I.cur i n k hk
      rw [sb]; split
      · subst k; exact c
      · exact c
    · exact I.nocur
    · intro i n k hk; rw [sb, ite_eq_right (fun e => hu i n (by rw [← e]; exact hk))]; exact I.uns i n k hk
    · intro k h1 _; rw [sb]; split
      · intro _ _ h2; simp at h2
      · rename_i hne; exact I.opn k h1 (by simpa using hne)
    · intro k; rw [sb]; split
      · subst k; have c := I.cnt h; simp only [Cnt, ht] at c ⊢; simpa [setSub] using c.2
      · exact I.cnt k
    · exact I.frs'
    · exact I.prv
    · intro k i n s hs; rw [sb]; split
      · subst k; exact I.mem1 h i n s hs
      · exact I.mem1 k i n s hs
    · intro k h1; rw [sb]; split
      · subst k; exact I.mem2 h h1
      · exact I.mem2 k h1
    · exact I.sok
    · exact I.uok
    · exact I.lst
  · rename_i t ht
    refine InvX.sexec ?_ hf _ _ _ _
    have p : ∀ k, lastRun k (.unsub h t :: st.log) = lastRun k st.log := by
      intro k; simp [lastRun, Ev.passes, List.findSome?_cons]
    have q : ∀ i n, prevStore i n (.unsub h t :: st.log) = prevStore i n st.log := by
      intro i n; simp [prevStore, Ev.holds, List.findSome?_cons]
    have r : ∀ k, unsubCount k (.unsub h t :: st.log) = unsubCount k st.log + if h = k then 1 else 0 := by
      intro k; simp [unsubCount, Ev.unsubs, List.countP_cons]
    constructor
    · intro i n k hk; have c := I.cur i n k hk
      show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (st.cell (.rcd i n)).val.same ((lastRun k (.unsub h t :: st.log)).getD .undef)
      simp only [Pkg03Scoping05.note, p]; rw [sb]; split
      · subst k; exact c
      · exact c
    · exact I.nocur
    · intro i n k hk; simp only [Pkg03Scoping05.note]; rw [sb, ite_eq_right (fun e => hu i n (by rw [← e]; exact hk))]; exact I.uns i n k hk
    · intro k h1 _; simp only [Pkg03Scoping05.note]; rw [sb]; split
      · intro _ _ h2; simp at h2
      · rename_i hne; exact I.opn k h1 (by simpa using hne)
    · intro k
      show Cnt k ((setSub st h _).sub k) (unsubCount k (.unsub h t :: st.log))
      rw [sb, r]; split
      · subst k; have c := I.cnt h; simp only [Cnt, ht, hc] at c ⊢; simpa using c.2
      · rename_i hne; rw [ite_eq_right (fun e => hne e.symm)]; exact I.cnt k
    · intro e' k he' hk
      rcases List.mem_cons.1 he' with rfl | he'
      · injection hk with hk; subst hk; exact hn
      · exact I.frs' e' k he' hk
    · intro i n
      show (st.tbl i n).store = prevStore i n (.unsub h t :: st.log)
      rw [q]; exact I.prv i n
    · intro k i n s hs
      have hs : .sub k i n s ∈ st.log := by simpa [Pkg03Scoping05.note, Pkg03Scoping05.setSub] using hs
      simp only [Pkg03Scoping05.note]; rw [sb]; split
      · subst k; exact I.mem1 h i n s hs
      · exact I.mem1 k i n s hs
    · intro k h1; simp only [Pkg03Scoping05.note]; rw [sb]
      have mm := I.mem2 k h1
      split
      · subst k; exact fun h2 => List.mem_cons_of_mem _ (mm h2)
      · exact fun h2 => List.mem_cons_of_mem _ (mm h2)
    · exact every_cons (by simp [SubQ]) I.sok
    · exact every_cons (own t) I.uok
    · intro i n k hk; have := I.lst i n k hk
      simpa [Pkg03Scoping05.note, setSub, lastSub, Ev.subs, List.findSome?_cons] using this

/-- Why a subscription of the record of `n` in the table of instance `i` may be ended now. -/
def Cause (i n : Nat) (st : St) : Prop :=
  (∃ v rest, v ≠ (st.tbl i n).store ∧ (st.log = .change i n v :: rest ∨ st.log = .assign i n v :: rest)) ∨ .destroy i ∈ st.log

theorem release_inv {st : St} {cfg : Cfg} (hf : cfg.fixed = true) (md : Mode) (i n : Nat) (I : Inv st) (hc : Cause i n st) :
    Inv (release cfg md i n st).2.2 := by
  unfold release
  dsimp only
  split
  · exact I
  · rename_i h hh
    have u := I.uns i n h hh
    have c := I.cur i n h u.1
    have tb : ∀ i' n', ((setRec st i n { st.tbl i n with unsub := none }).tbl i' n') =
        if i' = i ∧ n' = n then { st.tbl i n with unsub := none } else st.tbl i' n' := fun _ _ => rfl
    have no : ∀ i' n', (st.tbl i' n').unsub = some h → i' = i ∧ n' = n := by
      intro i' n' h'
      have c' := I.cur i' n' h (I.uns i' n' h h').1
      exact ⟨c'.2.1.symm.trans c.2.1, c'.2.2.1.symm.trans c.2.2.1⟩
    refine callUnsub_inv hf md h ?_ c.1 u.2.2.2.1 u.2.1 ?_ ?_
    · constructor
      · intro i' n' k; rw [tb]; split
        · rename_i e; obtain ⟨rfl, rfl⟩ := e; exact I.cur _ _ k
        · exact I.cur i' n' k
      · intro i' n'; rw [tb]; split
        · rename_i e; obtain ⟨rfl, rfl⟩ := e; exact I.nocur _ _
        · exact I.nocur i' n'
      · intro i' n' k; rw [tb]; split
        · intro h'; simp at h'
        · exact I.uns i' n' k
      · intro k h1 h2 h3 h4 h5
        rw [tb]; split
        · rename_i e
          have o := I.opn k h1 (by simp) h3 h4 h5
          have e' : (st.sub k).i = i ∧ (st.sub k).n = n := e
          rw [e'.1, e'.2, hh] at o; exact absurd o.symm h2
        · exact I.opn k h1 (by simp) h3 h4 h5
      · exact I.cnt
      · exact I.frs'
      · intro i' n'; rw [tb]; split
        · rename_i e; obtain ⟨rfl, rfl⟩ := e; exact I.prv _ _
        · exact I.prv i' n'
      · exact I.mem1
      · exact I.mem2
      · exact I.sok
      · exact I.uok
      · intro i' n' k; rw [tb]; split
        · rename_i e; obtain ⟨rfl, rfl⟩ := e; exact I.lst _ _ k
        · exact I.lst i' n' k
    · intro i' n'; rw [tb]; split
      · simp
      · rename_i hne; exact fun h' => hne (no i' n' h')
    · intro t i' n' s hs
      have m := I.mem1 h i' n' s hs
      have e1 : i' = i := m.2.1.symm.trans c.2.1
      have e2 : n' = n := m.2.2.1.symm.trans c.2.2.1
      subst e1 e2
      rcases hc with ⟨v, rest, hv, hl⟩ | hd
      · left; exact ⟨v, rest, by rw [← m.2.2.2.1, ← c.2.2.2.2.1]; exact hv, hl⟩
      · exact .inr hd

/-- What `release` does to the tables. -/
theorem release_tbl (cfg : Cfg) (md : Mode) (i n : Nat) (st : St) :
    (release cfg md i n st).2.2.tbl = (setRec st i n { st.tbl i n with unsub := none }).tbl ∧
    (release cfg md i n st).2.2.keys = st.keys ∧ (release cfg md i n st).2.2.gone = st.gone ∧
    (release cfg md i n st).2.2.nsub = st.nsub := by
  unfold release
  dsimp only
  split
  · rename_i h
    refine ⟨?_, rfl, rfl, rfl⟩
    funext i' n'; simp only [setRec]; split
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; rw [← h]
    · rfl
  · unfold callUnsub
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · have f := sexec_frame cfg md
      refine ⟨(f _ _ _ _).tbl, (f _ _ _ _).keys, (f _ _ _ _).gone, (f _ _ _ _).nsub⟩

/-! ## Opening a subscription -/

theorem touch_inv {st : St} (I : Inv st) (i n : Nat) : Inv (touch i n st) := by
  unfold touch; split
  · exact I
  · refine I.same rfl (fun i' n' h => ?_) rfl rfl rfl rfl fun _ _ => rfl
    simp only [upd]; split
    · subst i'; exact List.mem_cons_of_mem _ h
    · exact h

theorem mem_touch (st : St) (i n : Nat) : n ∈ (touch i n st).keys i := by
  unfold touch; split
  · assumption
  · simp [upd]

theorem touch_eq (st : St) (i n : Nat) : (touch i n st).tbl = st.tbl ∧ (touch i n st).gone = st.gone ∧ (touch i n st).sub = st.sub ∧
    (touch i n st).nsub = st.nsub ∧ (touch i n st).log = st.log ∧ (touch i n st).cell = st.cell ∧ (touch i n st).mem = st.mem ∧
    (touch i n st).view = st.view := by
  unfold touch; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem get_inv {st : St} (I : Inv st) (i n : Nat) : Inv (note (.get i n (st.tbl i n).store) st) := by
  have p : ∀ k, lastRun k (.get i n (st.tbl i n).store :: st.log) = lastRun k st.log := by
    intro k; simp [lastRun, Ev.passes, List.findSome?_cons]
  have r : ∀ k, unsubCount k (.get i n (st.tbl i n).store :: st.log) = unsubCount k st.log := by
    intro k; simp [unsubCount, Ev.unsubs, List.countP_cons]
  constructor
  · intro i' n' k hk; simp only [Pkg03Scoping05.note, p]; exact I.cur i' n' k hk
  · exact I.nocur
  · exact I.uns
  · exact I.opn
  · intro k; simp only [Pkg03Scoping05.note, r]; exact I.cnt k
  · intro e' k he' hk
    rcases List.mem_cons.1 he' with rfl | he'
    · cases hk
    · exact I.frs' e' k he' hk
  · intro i' n'; simp only [Pkg03Scoping05.note, prevStore, Ev.holds, List.findSome?_cons]
    by_cases e : i = i' ∧ n = n'
    · obtain ⟨rfl, rfl⟩ := e; simp
    · simp only [ite_eq_right e]; exact I.prv i' n'
  · intro k i' n' s hs; exact I.mem1 k i' n' s (by simpa [Pkg03Scoping05.note] using hs)
  · intro k h1 h2; exact List.mem_cons_of_mem _ (I.mem2 k h1 h2)
  · exact every_cons (by simp [SubQ]) I.sok
  · exact every_cons (by simp [UnsubQ]) I.uok
  · intro i' n' k hk; have := I.lst i' n' k hk
    simpa [Pkg03Scoping05.note, lastSub, Ev.subs, List.findSome?_cons] using this

/-- The record of `n` in the table of `i` gets the value `v`, which is no object, and its source the value
    `undefined` (steps 3.b and 3.c of StoreGet, and the end of a subscription by an assignment). -/
theorem empty_inv {st st' : St} (I : Inv st) {i n : Nat} {v : Val} {e : Ev} (hv : v.object = none) (hu : (st.tbl i n).unsub = none)
    (he : e = .get i n v ∨ (e = .drop i n ∧ v = .null)) (hl : st'.log = e :: st.log)
    (h1 : st'.tbl = (setRec st i n ⟨v, none, none⟩).tbl) (h2 : st'.keys = st.keys) (h3 : st'.gone = st.gone) (h4 : st'.sub = st.sub)
    (h5 : st'.nsub = st.nsub) (h6 : st'.cell = (silent st (.rcd i n) .undef).cell) : Inv st' := by
  have p : ∀ k, lastRun k (e :: st.log) = lastRun k st.log := by
    intro k; rcases he with rfl | ⟨rfl, _⟩ <;> simp [lastRun, Ev.passes, List.findSome?_cons]
  have r : ∀ k, unsubCount k (e :: st.log) = unsubCount k st.log := by
    intro k; rcases he with rfl | ⟨rfl, _⟩ <;> simp [unsubCount, Ev.unsubs, List.countP_cons]
  have s : ∀ k i n s, .sub k i n s ∈ e :: st.log ↔ .sub k i n s ∈ st.log := by
    intro k i n s; rcases he with rfl | ⟨rfl, _⟩ <;> simp
  have tb : ∀ i' n', st'.tbl i' n' = if i' = i ∧ n' = n then ⟨v, none, none⟩ else st.tbl i' n' := fun _ _ => by rw [h1]; rfl
  have ce : ∀ i' n', (st'.cell (.rcd i' n')).val = if i' = i ∧ n' = n then .undef else (st.cell (.rcd i' n')).val := by
    intro i' n'; rw [h6]; simp only [silent, upd, Src.rcd.injEq]; split <;> rfl
  constructor
  · intro i' n' k; rw [tb]; split
    · intro h; simp at h
    · rename_i hne; intro hk; rw [ce, ite_eq_right hne, h4, h5, hl, p]; exact I.cur i' n' k hk
  · intro i' n'; rw [tb]; split
    · rename_i e; intro _; rw [ce, ite_eq_left e]; refine ⟨rfl, fun s hs => ?_⟩
      simp only at hs; rw [hs] at hv; simp [Val.object] at hv
    · rename_i hne; intro hk; rw [ce, ite_eq_right hne]; exact I.nocur i' n' hk
  · intro i' n' k; rw [tb]; split
    · intro h; simp at h
    · rw [h2, h3, h4]; exact I.uns i' n' k
  · intro k h1 h2 h3 h4' h5'; rw [h5] at h1; rw [h4] at h3 h4' h5' ⊢
    have o := I.opn k h1 h2 h3 h4' h5'
    rw [tb]; split
    · rename_i e; rw [e.1, e.2, hu] at o; simp at o
    · exact o
  · intro k; rw [h4, hl, r]; exact I.cnt k
  · intro e' k he' hk; rw [hl] at he'; rw [h5]
    rcases List.mem_cons.1 he' with rfl | he'
    · rcases he with rfl | ⟨rfl, _⟩ <;> cases hk
    · exact I.frs' e' k he' hk
  · intro i' n'
    rw [tb, hl]
    by_cases e' : i' = i ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := e'
      rcases he with rfl | ⟨rfl, rfl⟩ <;> simp [prevStore, Ev.holds, List.findSome?_cons]
    · rw [ite_eq_right e', I.prv i' n']
      have e'' : ¬(i = i' ∧ n = n') := fun h => e' ⟨h.1.symm, h.2.symm⟩
      rcases he with rfl | ⟨rfl, _⟩ <;> simp only [prevStore, Ev.holds, List.findSome?_cons, ite_eq_right e'']
  · intro k i' n' s' hs; rw [hl, s] at hs; rw [h4, h5]; exact I.mem1 k i' n' s' hs
  · intro k; rw [h4, h5, hl, s]; exact I.mem2 k
  · rw [hl]; exact every_cons (by rcases he with rfl | ⟨rfl, _⟩ <;> simp [SubQ]) I.sok
  · rw [hl]; exact every_cons (by rcases he with rfl | ⟨rfl, _⟩ <;> simp [UnsubQ]) I.uok
  · intro i' n' k; rw [tb]; split
    · intro h; simp at h
    · intro hk; have := I.lst i' n' k hk; rw [hl]
      rcases he with rfl | ⟨rfl, _⟩ <;> simpa [lastSub, Ev.subs, List.findSome?_cons] using this

theorem InvX.of_note {x : Option Nat} {st : St} {e : Ev} (I : InvX x st) (he : e.quiet = true)
    (hh : ∀ h, e.handle = some h → h < st.nsub) : InvX x (Pkg03Scoping05.note e st) :=
  I.note he hh

theorem clearRec_inv {st : St} (I : Inv st) {i n : Nat} {v : Val} (hv : v.object = none) (hu : (st.tbl i n).unsub = none) :
    Inv (clearRec i n v st) :=
  (empty_inv (st' := note (.get i n v) (setRec (silent st (.rcd i n) .undef) i n ⟨v, none, none⟩)) I hv hu (.inl rfl)
    rfl rfl rfl rfl rfl rfl rfl).note rfl

theorem dropRec_inv {st : St} (I : Inv st) {i n : Nat} (hu : (st.tbl i n).unsub = none) : Inv (dropRec i n st) :=
  empty_inv I (v := .null) rfl hu (.inr ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl rfl rfl

theorem newSub_inv {st : St} (I : Inv st) (i n s : Nat) : Inv (newSub st i n s true) := by
  have ne : ∀ k, k < st.nsub → (newSub st i n s true).sub k = st.sub k := by
    intro k hk; simp only [newSub, upd]; rw [ite_eq_right (by omega)]
  have eq : (newSub st i n s true).sub st.nsub = ⟨i, n, s, true, true, .undef, none, 0⟩ := by simp [newSub, upd]
  have lt : ∀ k, k < (newSub st i n s true).nsub → k < st.nsub ∨ k = st.nsub := by
    intro k hk; simp only [newSub] at hk; omega
  constructor
  · intro i' n' k hk; have c := I.cur i' n' k hk; rw [ne k c.1]; exact ⟨Nat.lt_succ_of_lt c.1, c.2⟩
  · exact I.nocur
  · intro i' n' k hk; have u := I.uns i' n' k hk; rw [ne k (I.cur i' n' k u.1).1]; exact u
  · intro k h1 h2
    rcases lt k h1 with h | rfl
    · rw [ne k h]; exact I.opn k h h2
    · rw [eq]; intro h; simp at h
  · intro k
    by_cases hk : k = st.nsub
    · subst hk; rw [eq]; have := (I.frs st.nsub (Nat.le_refl _)).2; simpa [Cnt, newSub] using this
    · have : (newSub st i n s true).sub k = st.sub k := by simp [newSub, upd, hk]
      rw [this]; exact I.cnt k
  · intro e' k he' hk; exact Nat.lt_succ_of_lt (I.frs' e' k he' hk)
  · exact I.prv
  · intro k i' n' s' hs; have m := I.mem1 k i' n' s' hs; rw [ne k m.1]; exact ⟨Nat.lt_succ_of_lt m.1, m.2⟩
  · intro k h1
    rcases lt k h1 with h | rfl
    · rw [ne k h]; exact I.mem2 k h
    · rw [eq]; intro h; simp at h
  · exact I.sok
  · exact I.uok
  · exact I.lst

theorem openRec_inv {st : St} (I : Inv st) {cfg : Cfg} (hf : cfg.fixed = true) {i n s : Nat} (hu : (st.tbl i n).unsub = none)
    (hs : (st.tbl i n).store ≠ .obj s) : Inv (openRec cfg i n s st) := by
  have tb : ∀ i' n', (openRec cfg i n s st).tbl i' n' = if i' = i ∧ n' = n then ⟨.obj s, none, some st.nsub⟩ else st.tbl i' n' := by
    intro i' n'; simp only [openRec, hf, ite_true]; rfl
  have lg : (openRec cfg i n s st).log = .sub st.nsub i n s :: .get i n (.obj s) :: st.log := by simp only [openRec, hf, ite_true]; rfl
  have ns : (openRec cfg i n s st).nsub = st.nsub + 1 := by simp only [openRec, hf, ite_true]; rfl
  have ks : (openRec cfg i n s st).keys = st.keys := by simp only [openRec, hf, ite_true]; rfl
  have go : (openRec cfg i n s st).gone = st.gone := by simp only [openRec, hf, ite_true]; rfl
  have ce : ∀ i' n', ((openRec cfg i n s st).cell (.rcd i' n')).val = if i' = i ∧ n' = n then .undef else (st.cell (.rcd i' n')).val := by
    intro i' n'; simp only [openRec, hf, ite_true, Pkg03Scoping05.note, setRec, newSub, silent, upd, Src.rcd.injEq]; split <;> rfl
  have ne : ∀ k, k ≠ st.nsub → (openRec cfg i n s st).sub k = st.sub k := by
    intro k hk; simp [openRec, hf, Pkg03Scoping05.note, setRec, newSub, silent, upd, hk]
  have eq : (openRec cfg i n s st).sub st.nsub = ⟨i, n, s, false, true, .undef, none, 0⟩ := by
    simp [openRec, hf, Pkg03Scoping05.note, setRec, newSub, silent, upd]
  have p : ∀ k, lastRun k (openRec cfg i n s st).log = lastRun k st.log := by
    intro k; rw [lg]; simp [lastRun, Ev.passes, List.findSome?_cons]
  have r : ∀ k, unsubCount k (openRec cfg i n s st).log = unsubCount k st.log := by
    intro k; rw [lg]; simp [unsubCount, Ev.unsubs, List.countP_cons]
  constructor
  · intro i' n' k; rw [tb]; split
    · rename_i e; obtain ⟨rfl, rfl⟩ := e
      intro hk; simp at hk; subst hk
      rw [eq, ns, ce, ite_eq_left ⟨rfl, rfl⟩, p, (I.frs _ (Nat.le_refl _)).1]
      exact ⟨Nat.lt_succ_self _, rfl, rfl, rfl, rfl, .inl rfl⟩
    · rename_i hne; intro hk; have c := I.cur i' n' k hk
      rw [ne k (by omega), ns, ce, ite_eq_right hne, p]; exact ⟨Nat.lt_succ_of_lt c.1, c.2⟩
  · intro i' n'; rw [tb]; split
    · intro h; simp at h
    · rename_i hne; rw [ce, ite_eq_right hne]; exact I.nocur i' n'
  · intro i' n' k; rw [tb]; split
    · intro h; simp at h
    · intro hk; have u := I.uns i' n' k hk; have c := I.cur i' n' k u.1
      rw [ne k (by omega), ks, go]; exact u
  · intro k h1 h2; rw [ns] at h1
    by_cases hk : k = st.nsub
    · subst hk; rw [eq]; intro _ h; simp at h
    · rw [ne k hk]; intro h3 h4 h5
      have o := I.opn k (by omega) h2 h3 h4 h5
      rw [tb]; split
      · rename_i e; rw [e.1, e.2, hu] at o; simp at o
      · exact o
  · intro k; rw [r]
    by_cases hk : k = st.nsub
    · subst hk; rw [eq]; have := (I.frs st.nsub (Nat.le_refl _)).2; simpa [Cnt] using this
    · rw [ne k hk]; exact I.cnt k
  · intro e' k he' hk; rw [lg] at he'; rw [ns]
    rcases List.mem_cons.1 he' with rfl | he'
    · injection hk with hk; subst hk; exact Nat.lt_succ_self _
    · rcases List.mem_cons.1 he' with rfl | he'
      · cases hk
      · exact Nat.lt_succ_of_lt (I.frs' e' k he' hk)
  · intro i' n'; rw [tb, lg]
    by_cases e : i' = i ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := e; simp [prevStore, Ev.holds, List.findSome?_cons]
    · have e'' : ¬(i = i' ∧ n = n') := fun h => e ⟨h.1.symm, h.2.symm⟩
      rw [ite_eq_right e, I.prv i' n']; simp only [prevStore, Ev.holds, List.findSome?_cons, ite_eq_right e'']
  · intro k i' n' s' hh; rw [lg] at hh
    simp only [List.mem_cons, Ev.sub.injEq, reduceCtorEq, false_or] at hh
    rcases hh with ⟨rfl, rfl, rfl, rfl⟩ | hh
    · rw [eq, ns]; exact ⟨Nat.lt_succ_self _, rfl, rfl, rfl, rfl⟩
    · have m := I.mem1 k i' n' s' hh; rw [ne k (by omega), ns]; exact ⟨Nat.lt_succ_of_lt m.1, m.2⟩
  · intro k h1; rw [ns] at h1; rw [lg]
    by_cases hk : k = st.nsub
    · subst hk; rw [eq]; simp
    · rw [ne k hk]; intro h2; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (I.mem2 k (by omega) h2))
  · rw [lg]
    exact every_cons ⟨_, rfl, by rw [← I.prv]; exact hs⟩ (every_cons (by simp [SubQ]) I.sok)
  · rw [lg]; exact every_cons (by simp [UnsubQ]) (every_cons (by simp [UnsubQ]) I.uok)
  · intro i' n' k; rw [tb, lg]
    by_cases e : i' = i ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := e; simp [lastSub, Ev.subs, List.findSome?_cons]
    · have e'' : ¬(i = i' ∧ n = n') := fun h => e ⟨h.1.symm, h.2.symm⟩
      rw [ite_eq_right e]; intro hk; have := I.lst i' n' k hk
      simpa only [lastSub, Ev.subs, List.findSome?_cons, ite_eq_right e''] using this

/-- The result of `subscribe` is kept with the subscription (step 3.d.iii and 3.d.iv of StoreGet). -/
theorem setRes_inv {st : St} (I : Inv st) {h : Nat} {o : RObj} (hn : h < st.nsub) (hc : (st.sub h).closed = 0) (hr : (st.sub h).res = none) :
    InvX (some h) (setSub st h { st.sub h with res := some o, first := false }) := by
  have sb : ∀ k, (setSub st h { st.sub h with res := some o, first := false }).sub k =
      if k = h then { st.sub h with res := some o, first := false } else st.sub k := fun k => rfl
  constructor
  · intro i n k hk; have c := I.cur i n k hk; rw [sb]; split
    · subst k; exact c
    · exact c
  · exact I.nocur
  · intro i n k hk; have u := I.uns i n k hk; rw [sb]; split
    · subst k; exact ⟨u.1, u.2.1, rfl, by simp, u.2.2.2.2⟩
    · exact u
  · intro k h1 h2; rw [sb, ite_eq_right (by simpa using h2)]; exact I.opn k h1 (by simp)
  · intro k; rw [sb]; split
    · subst k; have c := I.cnt h; simp only [Cnt, hr, hc] at c ⊢; simpa [setSub] using c.2
    · exact I.cnt k
  · exact I.frs'
  · exact I.prv
  · intro k i n s hs; have m := I.mem1 k i n s hs; rw [sb]; split
    · subst k; exact m
    · exact m
  · intro k h1; have m := I.mem2 k h1; rw [sb]; split
    · subst k; exact m
    · exact m
  · exact I.sok
  · exact I.uok
  · exact I.lst

/-- What Subscribe leaves of the subscription and of the tables. -/
theorem subscribeTo_post {cfg : Cfg} {md : Mode} {h : Nat} {st st' : St} {e : Option Exn} {ds : List Dep}
    (hs : subscribeTo cfg md h st = (e, ds, st')) :
    st'.tbl = st.tbl ∧ st'.keys = st.keys ∧ st'.gone = st.gone ∧ st'.nsub = st.nsub ∧ (st'.sub h).closed = (st.sub h).closed ∧
    (st'.sub h).i = (st.sub h).i ∧ (st'.sub h).n = (st.sub h).n ∧ (st'.sub h).s = (st.sub h).s ∧ (st'.sub h).tmp = (st.sub h).tmp ∧
    (e = none → (st'.sub h).res ≠ none ∧ (st'.sub h).first = false) := by
  unfold subscribeTo at hs
  dsimp only at hs
  split at hs
  · have f := sexec_frame cfg md.untrack (.subscribe h) (st.sub h).s ((cfg.sto (st.sub h).s).subscribe h) st
    obtain ⟨g, hg⟩ := f.sub h
    split at hs <;> simp only [Prod.mk.injEq] at hs <;> obtain ⟨rfl, _, rfl⟩ := hs
    · rw [hg]; exact ⟨f.tbl, f.keys, f.gone, f.nsub, rfl, rfl, rfl, rfl, rfl, by simp⟩
    · rw [hg]; exact ⟨f.tbl, f.keys, f.gone, f.nsub, rfl, rfl, rfl, rfl, rfl, by simp⟩
    · refine ⟨f.tbl, f.keys, f.gone, f.nsub, ?_⟩
      simp only [setSub, upd, ite_true, hg]; simp
  · simp only [Prod.mk.injEq] at hs; obtain ⟨rfl, _, rfl⟩ := hs
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩

theorem subscribeTo_inv {cfg : Cfg} (hf : cfg.fixed = true) {md : Mode} {h : Nat} {st : St} (I : Inv st) (hn : h < st.nsub)
    (hc : (st.sub h).closed = 0) (hr : (st.sub h).res = none) :
    (∀ e ds st', subscribeTo cfg md h st = (some e, ds, st') → Inv st') ∧
    (∀ ds st', subscribeTo cfg md h st = (none, ds, st') → InvX (some h) st') := by
  have I' := I.sexec hf md.untrack (.subscribe h) (st.sub h).s ((cfg.sto (st.sub h).s).subscribe h)
  have f := sexec_frame cfg md.untrack (.subscribe h) (st.sub h).s ((cfg.sto (st.sub h).s).subscribe h) st
  obtain ⟨g, hg⟩ := f.sub h
  unfold subscribeTo
  dsimp only
  split
  · split
    · refine ⟨fun e ds st' hs => ?_, fun ds st' hs => ?_⟩ <;> simp only [Prod.mk.injEq] at hs
      · rw [← hs.2.2]; exact I'
      · simp at hs
    · refine ⟨fun e ds st' hs => ?_, fun ds st' hs => ?_⟩ <;> simp only [Prod.mk.injEq] at hs
      · rw [← hs.2.2]; exact I'
      · simp at hs
    · refine ⟨fun e ds st' hs => ?_, fun ds st' hs => ?_⟩ <;> simp only [Prod.mk.injEq] at hs
      · simp at hs
      · rw [← hs.2.2]
        exact setRes_inv I' (by rw [f.nsub]; exact hn) (by rw [hg]; exact hc) (by rw [hg]; exact hr)
  · refine ⟨fun e ds st' hs => ?_, fun ds st' hs => ?_⟩ <;> simp only [Prod.mk.injEq] at hs
    · rw [← hs.2.2]; exact I
    · simp at hs

theorem peek_inv {cfg : Cfg} (hf : cfg.fixed = true) (md : Mode) (i n s : Nat) {st : St} (I : Inv st) :
    Inv (peek cfg md i n s st).2.2 := by
  have I1 : Inv (note (.peek st.nsub s) (newSub st i n s true)) := (newSub_inv I i n s).note rfl
  have eq : (note (.peek st.nsub s) (newSub st i n s true)).sub st.nsub = ⟨i, n, s, true, true, .undef, none, 0⟩ := by
    simp [note, newSub, upd]
  have k := subscribeTo_inv hf (md := md) I1 (h := st.nsub) (Nat.lt_succ_self _) (by rw [eq]) (by rw [eq])
  unfold peek
  dsimp only
  split
  · rename_i e1; exact k.1 _ _ _ e1
  · rename_i ds st1 e1
    have I2 := k.2 _ _ e1
    have p := subscribeTo_post e1
    rw [eq] at p
    have tm : (st1.sub st.nsub).tmp = true := p.2.2.2.2.2.2.2.2.1
    have I3 : Inv (callUnsub cfg md st.nsub st1).2.2 := by
      refine callUnsub_inv hf md _ I2 (by rw [p.2.2.2.1]; exact Nat.lt_succ_self _) (p.2.2.2.2.2.2.2.2.2 rfl).1 p.2.2.2.2.1 ?_ ?_
      · intro i' n' hu
        have c := (I2.cur i' n' _ (I2.uns i' n' _ hu).1).2.2.2.1
        rw [tm] at c; simp at c
      · intro t i' n' s' hs
        have c := (I2.mem1 _ _ _ _ hs).2.2.2.2
        rw [tm] at c; simp at c
    split <;> rename_i e2 <;> rw [e2] at I3 <;> exact I3

theorem setUnsub_inv {st : St} {h i n : Nat} (I : InvX (some h) st) (hc : (st.tbl i n).cur = some h) (hu : (st.tbl i n).unsub = none)
    (h1 : (st.sub h).closed = 0) (h2 : (st.sub h).first = false) (h3 : (st.sub h).res ≠ none) (h4 : n ∈ st.keys i) (h5 : st.gone i = false) :
    Inv (setRec st i n { st.tbl i n with unsub := some h }) := by
  have tb : ∀ i' n', (setRec st i n { st.tbl i n with unsub := some h }).tbl i' n' =
      if i' = i ∧ n' = n then { st.tbl i n with unsub := some h } else st.tbl i' n' := fun _ _ => rfl
  constructor
  · intro i' n' k; rw [tb]; split
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; exact I.cur _ _ k
    · exact I.cur i' n' k
  · intro i' n'; rw [tb]; split
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; exact I.nocur _ _
    · exact I.nocur i' n'
  · intro i' n' k; rw [tb]; split
    · rename_i e; obtain ⟨rfl, rfl⟩ := e
      intro hk; simp at hk; subst hk; exact ⟨hc, h1, h2, h3, h4, h5⟩
    · exact I.uns i' n' k
  · intro k k1 _ k3 k4 k5
    have c := I.cur i n h hc
    by_cases hk : k = h
    · subst hk
      show ((setRec st i n _).tbl (st.sub k).i (st.sub k).n).unsub = _
      rw [c.2.1, c.2.2.1, tb, ite_eq_left ⟨rfl, rfl⟩]
    · have o := I.opn k k1 (by simpa using hk) k3 k4 k5
      rw [tb]; split
      · rename_i e
        have e' : (st.sub k).i = i ∧ (st.sub k).n = n := e
        rw [e'.1, e'.2, hu] at o; simp at o
      · exact o
  · exact I.cnt
  · exact I.frs'
  · intro i' n'; rw [tb]; split
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; exact I.prv _ _
    · exact I.prv i' n'
  · exact I.mem1
  · exact I.mem2
  · exact I.sok
  · exact I.uok
  · intro i' n' k; rw [tb]; split
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; exact I.lst _ _ k
    · exact I.lst i' n' k

theorem openRec_rec {cfg : Cfg} (i n s : Nat) (st : St) :
    (openRec cfg i n s st).tbl i n = ⟨.obj s, none, some st.nsub⟩ ∧ (openRec cfg i n s st).nsub = st.nsub + 1 ∧
    (openRec cfg i n s st).keys = st.keys ∧ (openRec cfg i n s st).gone = st.gone ∧
    (openRec cfg i n s st).sub st.nsub = ⟨i, n, s, false, true, .undef, none, 0⟩ := by
  unfold openRec
  dsimp only
  split <;> simp [note, setRec, newSub, silent, upd]

theorem reopen_inv {cfg : Cfg} (hf : cfg.fixed = true) (md : Mode) (i n : Nat) (v : Val) (ds : List Dep) {st : St} (I : Inv st)
    (hu : (st.tbl i n).unsub = none) (hs : (st.tbl i n).store ≠ v) (hk : n ∈ st.keys i) (hg : st.gone i = false) :
    Inv (reopen cfg md i n v ds st).2.2 := by
  unfold reopen
  split
  · rename_i ho
    split <;> exact clearRec_inv I ho hu
  · rename_i s ho
    have hv : v = .obj s := by cases v <;> simp_all [Val.object]
    subst hv
    have I1 := openRec_inv I hf hu hs
    have o := openRec_rec (cfg := cfg) i n s st
    have k := subscribeTo_inv hf (md := md) I1 (h := st.nsub) (by rw [o.2.1]; exact Nat.lt_succ_self _)
      (by rw [o.2.2.2.2]) (by rw [o.2.2.2.2])
    dsimp only
    split
    · rename_i e1; exact k.1 _ _ _ e1
    · rename_i ds' st1 e1
      have I2 := k.2 _ _ e1
      have p := subscribeTo_post e1
      rw [o.2.2.2.2] at p
      have pr := p.2.2.2.2.2.2.2.2.2 rfl
      exact setUnsub_inv I2 (by rw [p.1, o.1]) (by rw [p.1, o.1]) p.2.2.2.2.1 pr.2 pr.1
        (by rw [p.2.1, o.2.2.1]; exact hk) (by rw [p.2.2.1, o.2.2.2.1]; exact hg)

theorem release_unsub (cfg : Cfg) (md : Mode) (i n : Nat) (st : St) :
    ((release cfg md i n st).2.2.tbl i n) = { st.tbl i n with unsub := none } := by
  rw [(release_tbl cfg md i n st).1]; simp [setRec]

theorem storeGet_inv {cfg : Cfg} (hf : cfg.fixed = true) (md : Mode) (i n : Nat) (v : Val) {st : St} (I : Inv st) :
    Inv (storeGet cfg md i n v st).2.2 := by
  unfold storeGet
  dsimp only
  split
  · exact I
  · have I1 := touch_inv I i n
    have hk := mem_touch st i n
    revert I1 hk
    generalize touch i n st = st1
    intro I1 hk
    split
    · split
      · exact I1
      · split
        · exact peek_inv hf _ _ _ _ I1
        · exact I1
    · rename_i hg
      split
      · rename_i hv; rw [← hv]; exact get_inv I1 i n
      · rename_i hv
        have I2 : Inv (note (.change i n v) st1) := I1.note rfl
        have I3 := release_inv hf md i n I2 (.inl ⟨v, _, fun h => hv h.symm, .inl rfl⟩)
        have u := release_unsub cfg md i n (note (.change i n v) st1)
        have t := release_tbl cfg md i n (note (.change i n v) st1)
        split <;> rename_i e1 <;> rw [e1] at I3 u t
        · exact I3
        · refine reopen_inv hf md i n v _ I3 (by rw [u]) ?_ ?_ ?_
          · rw [u]; exact hv
          · rw [t.2.1]; exact hk
          · rw [t.2.2.1]; simpa [note] using hg

theorem assignName_inv {cfg : Cfg} (hf : cfg.fixed = true) (md : Mode) (i n k : Nat) (v : Val) {st : St} (I : Inv st) :
    Inv (assignName cfg md i n k v st).2.2 := by
  have I0 := I.setSig md k v
  unfold assignName
  split <;> rename_i e0 <;> rw [e0] at I0
  · exact I0
  · rename_i st1
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have I2 : Inv (note (.assign i n v) st1) := I0.note rfl
      have I3 := release_inv hf md i n I2 (.inl ⟨v, _, fun h => hc.2 h.symm, .inr rfl⟩)
      have u := release_unsub cfg md i n (note (.assign i n v) st1)
      split <;> rename_i e1 <;> rw [e1] at I3 u
      · exact I3
      · exact dropRec_inv I3 (by rw [u])
    · exact I0

theorem callSet_inv {cfg : Cfg} (hf : cfg.fixed = true) (md : Mode) (s : Nat) (v : Val) {st : St} (I : Inv st) :
    Inv (callSet cfg md s v st).2.2 := by
  unfold callSet
  split
  · exact InvX.sexec (I.note rfl) hf _ _ _ _
  · exact I

/-! ## Destruction of an instance -/

theorem releaseAll_inv {cfg : Cfg} (hf : cfg.fixed = true) (i : Nat) (ns : List Nat) :
    ∀ st, Inv st → .destroy i ∈ st.log → Inv (releaseAll cfg i ns st) := by
  induction ns with
  | nil => intro st I _; exact I
  | cons n ns ih =>
    intro st I hd
    have I1 := release_inv hf .teardown i n I (.inr hd)
    have hd1 := (grow_release cfg .teardown i n st).mem hd
    unfold releaseAll
    dsimp only
    split
    · exact ih _ I1 hd1
    · exact ih _ (I1.note rfl) (List.mem_cons_of_mem _ hd1)

theorem releaseAll_tbl {cfg : Cfg} (i : Nat) (ns : List Nat) :
    ∀ st, (∀ j n, ((releaseAll cfg i ns st).tbl j n).unsub = if j = i ∧ n ∈ ns then none else (st.tbl j n).unsub) ∧
      (releaseAll cfg i ns st).keys = st.keys ∧ (releaseAll cfg i ns st).gone = st.gone := by
  induction ns with
  | nil => intro st; exact ⟨by simp [releaseAll], rfl, rfl⟩
  | cons n ns ih =>
    intro st
    have t := release_tbl cfg .teardown i n st
    unfold releaseAll
    dsimp only
    have key : ∀ st1 : St, st1.tbl = (release cfg .teardown i n st).2.2.tbl → st1.keys = st.keys → st1.gone = st.gone →
        (∀ j m, ((releaseAll cfg i ns st1).tbl j m).unsub = if j = i ∧ m ∈ n :: ns then none else (st.tbl j m).unsub) ∧
        (releaseAll cfg i ns st1).keys = st.keys ∧ (releaseAll cfg i ns st1).gone = st.gone := by
      intro st1 h1 h2 h3
      have k := ih st1
      refine ⟨fun j m => ?_, k.2.1.trans h2, k.2.2.trans h3⟩
      rw [k.1 j m, h1, t.1]
      simp only [setRec, List.mem_cons]
      by_cases e1 : j = i <;> by_cases e2 : m = n <;> by_cases e3 : m ∈ ns <;> simp [e1, e2, e3]
    split
    · exact key _ rfl t.2.1 t.2.2.1
    · exact key _ rfl t.2.1 t.2.2.1

theorem close_inv {cfg : Cfg} (hf : cfg.fixed = true) (i : Nat) {st : St} (I : Inv st) : Inv (close cfg i st) := by
  unfold close
  split
  · exact I
  · rename_i hg
    refine InvX.note ?_ rfl
    have I1 := releaseAll_inv hf i (st.keys i).reverse (note (.destroy i) st) (I.note rfl) (by simp [note])
    have t := releaseAll_tbl (cfg := cfg) i (st.keys i).reverse (note (.destroy i) st)
    revert I1 t
    generalize releaseAll cfg i (st.keys i).reverse (note (.destroy i) st) = st1
    intro I1 t
    refine ⟨I1.cur, I1.nocur, fun j n h hh => ?_, I1.opn, I1.cnt, I1.frs', I1.prv, I1.mem1, I1.mem2, I1.sok, I1.uok, I1.lst⟩
    have u := I1.uns j n h hh
    have ne : j ≠ i := by
      intro e; subst e
      have : n ∈ st.keys j := by have := u.2.2.2.2.1; rw [t.2.1] at this; exact this
      have hh' : (st1.tbl j n).unsub = some h := hh
      rw [t.1, ite_eq_left ⟨rfl, by simpa using this⟩] at hh'; simp at hh'
    exact ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, by simp only [upd, ite_eq_right ne]; exact u.2.2.2.2.2⟩

/-! ## The invariant holds at every point of every run -/

theorem Steps.inv {cfg : Cfg} {C : List Code} (hf : cfg.fixed = true) {a b : St} (h : Steps cfg C a b) (I : Inv a) : Inv b := by
  induction h with
  | refl => exact I
  | note st e he _ ih => exact ih.note (by cases e <;> simp_all [Ev.plain, Ev.quiet]) (by cases e <;> simp_all [Ev.plain, Ev.handle])
  | sig st md i v _ ih => exact ih.setSig _ _ _
  | storeGet st md i n v ho _ ih => exact storeGet_inv hf _ _ _ _ ih
  | callSet st md s v _ ih => exact callSet_inv hf _ _ _ ih
  | assign st md i n k v _ ih => exact assignName_inv hf _ _ _ _ _ ih
  | commit st0 st d r ds _ _ _ _ ih =>
    unfold Pkg03Scoping05.commit
    dsimp only
    split <;> exact ih.same rfl (fun _ _ h => h) rfl rfl rfl rfl fun _ _ => rfl
  | mount st e he _ ih =>
    exact InvX.note (st := setEff st e _) (ih.same rfl (fun _ _ h => h) rfl rfl rfl rfl fun _ _ => rfl) rfl
  | stop st e he _ ih =>
    exact InvX.note (st := setEff st e _) (ih.same rfl (fun _ _ h => h) rfl rfl rfl rfl fun _ _ => rfl) rfl
  | disarm st e _ ih => exact ih.same rfl (fun _ _ h => h) rfl rfl rfl rfl fun _ _ => rfl
  | ran st st' e ds _ _ hg ih ih' => exact ih'.same rfl (fun _ _ h => h) rfl rfl rfl rfl fun _ _ => rfl
  | begin st p v f _ ih => exact ih.same rfl (fun _ _ h => h) rfl rfl rfl rfl fun _ _ => rfl
  | close st i _ ih => exact close_inv hf i ih

theorem Reach.inv {cfg : Cfg} {st : St} (h : Reach cfg st) (hf : cfg.fixed = true) : Inv st := by
  obtain ⟨C, sig, cur, h⟩ := h; exact h.inv hf (inv_init sig cur)

end Pkg03Scoping05
end SvelteStdlib
