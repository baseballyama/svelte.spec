/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-08: the updates of the store of `toStore` (lib.store.tostore.update).

  `FullStore.lean` models `toStore(get)` for a get that returns the value of one source, with a number of subscribers and a flag for the root effect. Here get is any function that reads
  signals, sources and deriveds, in any order and depending on the values that it reads. A write of a source has an effect only if the value is not IsStrictlyEqual to the old one. A derived is
  evaluated again only if a signal that its last evaluation read has changed, and has changed itself only if its value is not IsStrictlyEqual to the old one. The render effect of step 3.d.i runs
  again only if a signal that its last run read has changed. The root effect of step 3.d exists because start created it, and until the function that start returned destroyed it; it is a child of the
  effect that was active when `toStore` was called, which can re-run or be destroyed. The statements speak about the log, which has an entry for every call of get, with the signals that it read,
  for every change of a signal, and for every call of a run callback. The command `to-store` runs `run`.
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-pkg-bridges).
-/
import SvelteStdlib.Pkg03Scoping05

namespace SvelteStdlib
namespace Pkg20StdlibReactivity08
namespace To

open Pkg03Scoping05 (Val strictEq safeEq)

/-- A signal (sec-reactivity-signals): a source or a derived. -/
inductive Sig where
  | src (s : Nat)
  | der (d : Nat)
deriving DecidableEq, Repr

/-- The function get, or that of a derived: it returns a value, or reads a signal and goes on with the value. -/
inductive Get where
  | ret (v : Val)
  | read (x : Sig) (k : Val → Get)

/-- The value that the function returns when the signals have the values `look`. -/
def Get.value (look : Sig → Val) : Get → Val
  | .ret v => v
  | .read x k => (k (look x)).value look

/-- The signals that it reads then: the dependencies that a reaction records. -/
def Get.reads (look : Sig → Val) : Get → List Sig
  | .ret _ => []
  | .read x k => x :: (k (look x)).reads look

/-- The function get and the deriveds: the function of the derived `d < nd` reads sources and the deriveds before it. (A read of another derived gives `undefined`.) -/
structure Prg where
  nd : Nat
  der : Nat → Get
  get : Get

/-- What happens: a call of get that read the signals `rs`; a change of the signal `x`; a call of the run callback of the subscriber `i`. -/
inductive Ev where
  | get (rs : List Sig)
  | changed (x : Sig)
  | run (i : Nat) (v : Val)
deriving DecidableEq, Repr

/-- The root effect of step 3.d and its render effect: the dependencies of the render effect, whether one of them has changed since it ran, and whether [[Parent]] of the root effect is the effect
    that was active when `toStore` was called. -/
structure Root where
  deps : List Sig
  dirty : Bool
  attached : Bool
deriving DecidableEq, Repr

/-- [[Value]] and the signals of [[Deps]] of a derived; `deps` is `none` before the first evaluation. -/
structure Cache where
  val : Val
  deps : Option (List Sig)

/-- The values of the sources; the deriveds; the sources that changed since the deriveds were last checked; [[Value]] and [[Subscribers]] of the store record; the root effect, if start created it and
    it is not destroyed; whether the effect that was active when `toStore` was called is destroyed. -/
structure St where
  sig : Nat → Val
  cache : Nat → Cache
  pending : List Nat
  value : Val
  subs : List Nat
  root : Option Root
  dead : Bool
  log : List Ev

def St.note (σ : St) (e : Ev) : St := { σ with log := σ.log ++ [e] }

/-- The value that a read of a signal gives when the deriveds before `n` are up to date. -/
def look (sig : Nat → Val) (cache : Nat → Cache) (n : Nat) : Sig → Val
  | .src s => sig s
  | .der d => if d < n then (cache d).val else .undef

/-- The value that get reads. -/
def St.look (P : Prg) (σ : St) : Sig → Val := To.look σ.sig σ.cache P.nd

/-- Whether a signal has changed: a source of `pending`, a derived of `ds`. -/
def hit (pending ds : List Nat) : Sig → Bool
  | .src s => pending.contains s
  | .der d => ds.contains d

/-- Whether a derived has to be evaluated: it was not yet, or a signal that its last evaluation read has changed. -/
def stale (pending ds : List Nat) : Option (List Sig) → Bool
  | none => true
  | some l => l.any (hit pending ds)

/-- The deriveds before `n` are brought up to date (IsDirty and UpdateDerived, sec-isdirty): a derived whose last evaluation read a signal that has changed is evaluated again, and SetDerivedValue keeps the value if
    the new one is IsStrictlyEqual to it. The second result has the deriveds that changed. -/
def settle (P : Prg) (sig : Nat → Val) (pending : List Nat) : Nat → (Nat → Cache) → (Nat → Cache) × List Nat
  | 0, c => (c, [])
  | n + 1, c =>
    let r := settle P sig pending n c
    if stale pending r.2 (r.1 n).deps then
      let v := (P.der n).value (look sig r.1 n)
      let rs := some ((P.der n).reads (look sig r.1 n))
      if strictEq (r.1 n).val v then (fun d => if d = n then ⟨(r.1 n).val, rs⟩ else r.1 d, r.2)
      else (fun d => if d = n then ⟨v, rs⟩ else r.1 d, r.2 ++ [n])
    else r

/-- All deriveds are brought up to date, and the render effect is dirty if it read one that changed. (An implementation evaluates only those that get reads, directly or through others.) -/
def refresh (P : Prg) (σ : St) : St :=
  let r := settle P σ.sig σ.pending P.nd σ.cache
  { σ with cache := r.1, pending := [], log := σ.log ++ r.2.map fun d => .changed (.der d), root := σ.root.map fun x => { x with dirty := x.dirty || r.2.any fun d => x.deps.contains (.der d) } }

/-- Steps 2 and 4 of sec-store-tostore. -/
def init (P : Prg) (sig : Nat → Val) : St :=
  let σ := refresh P ⟨sig, fun _ => ⟨.undef, none⟩, [], .undef, [], none, false, []⟩
  { σ.note (.get (P.get.reads (σ.look P))) with value := P.get.value (σ.look P) }

/-- StoreSet (sec-storeset): nothing if SafeNotEqual is false; the subscribers are notified in order. -/
def St.set (σ : St) (v : Val) : St :=
  if safeEq σ.value v then σ else { σ with value := v, log := σ.log ++ σ.subs.map (.run · v) }

/-- A run of the render effect (step 3.d.i): it calls get, which records the dependencies, and writes the store if `ran`. -/
def render (P : Prg) (ran attached : Bool) (σ : St) : St :=
  let τ := { σ.note (.get (P.get.reads (σ.look P))) with root := some ⟨P.get.reads (σ.look P), false, attached⟩ }
  if ran then τ.set (P.get.value (σ.look P)) else τ

/-- start (step 3): get is called for `ran` (3.a), then the root effect is created with its render effect, which runs at once (3.d). The store has no subscriber that its set could notify. -/
def start (P : Prg) (σ : St) : St :=
  let σ := refresh P σ
  render P (!strictEq σ.value (P.get.value (σ.look P))) true (σ.note (.get (P.get.reads (σ.look P))))

/-- StoreSubscribe for the subscriber `i` (sec-storesubscribe): the first one starts the store; then its run callback receives the value. -/
def subscribe (P : Prg) (i : Nat) (σ : St) : St :=
  let σ := if σ.subs = [] then start P σ else σ
  { σ with subs := σ.subs ++ [i], log := σ.log ++ [.run i σ.value] }

/-- The unsubscribe function of the subscriber `i`: the last one stops the store, which destroys the root effect (step 3.h). -/
def unsubscribe (i : Nat) (σ : St) : St :=
  let subs := σ.subs.filter (· ≠ i)
  { σ with subs := subs, root := if subs = [] then none else σ.root }

/-- A write of the source `s`: nothing if the value is IsStrictlyEqual to the old one; else the reactions that depend on it become dirty. -/
def write (s : Nat) (v : Val) (σ : St) : St :=
  if strictEq (σ.sig s) v then σ
  else { σ.note (.changed (.src s)) with
    sig := fun t => if t = s then v else σ.sig t, pending := s :: σ.pending, root := σ.root.map fun r => { r with dirty := r.dirty || r.deps.contains (.src s) } }

/-- The flush of the effects (sec-flush): the traversal reaches the render effect if its root effect is independent or the parent is not destroyed. It brings the deriveds up to date, and runs the render effect if a
    signal that its last run read has changed. `ran` is true (step 3.g). -/
def flush (P : Prg) (σ : St) : St := match σ.root with
  | some r =>
    if !r.attached || !σ.dead then
      let τ := refresh P σ
      if (τ.root.map (·.dirty)).getD false then render P true r.attached τ else τ
    else σ
  | none => σ

/-- The operations; `parent d` is a re-run (`d = false`) or the destruction of the effect that was active when `toStore` was called. Both give an attached root effect the [[Parent]] null (sec-destroyeffectchildren step 2.b). -/
inductive Op where
  | sub (i : Nat)
  | unsub (i : Nat)
  | write (s : Nat) (v : Val)
  | flush
  | parent (destroy : Bool)
deriving Repr

def step (P : Prg) (σ : St) : Op → St
  | .sub i => subscribe P i σ
  | .unsub i => unsubscribe i σ
  | .write s v => write s v σ
  | .flush => flush P σ
  | .parent d => { σ with dead := σ.dead || d, root := σ.root.map fun r => { r with attached := false } }

def run (P : Prg) (σ : St) (os : List Op) : St := os.foldl (step P) σ

/-! ### Trace predicates -/

/-- One entry of the log, for `outdated`: the signals that the last call of get read, and whether one of them changed since. -/
def scan (p : List Sig × Bool) : Ev → List Sig × Bool
  | .get rs => (rs, false)
  | .changed s => (p.1, p.2 || p.1.contains s)
  | .run _ _ => p

/-- A signal that the last call of get read has changed since that call. -/
def outdated (log : List Ev) : Bool := (log.foldl scan ([], false)).2

/-- `outdated` in words: the log is `a`, a call of get that read `rs`, and `b` without a call of get, and `b` has a change of a signal of `rs`. -/
theorem outdated_iff (log : List Ev) : outdated log = true ↔ ∃ a rs b s, log = a ++ .get rs :: b ∧ (∀ r, Ev.get r ∉ b) ∧ s ∈ rs ∧ .changed s ∈ b := by
  have key : ∀ (b : List Ev) (rs : List Sig) (f : Bool), (∀ r, Ev.get r ∉ b) → b.foldl scan (rs, f) = (rs, f || b.any fun e => match e with | .changed s => rs.contains s | _ => false) := by
    intro b
    induction b with
    | nil => intro rs f _; simp
    | cons e b ih =>
      intro rs f h
      have h' : ∀ r, Ev.get r ∉ b := fun r hr => h r (by simp [hr])
      cases e with
      | get r => exact absurd (by simp) (h r)
      | changed s => simp only [List.foldl_cons, scan]; rw [ih _ _ h']; simp [Bool.or_assoc]
      | run i v => simp only [List.foldl_cons, scan]; rw [ih _ _ h']; simp
  have split : ∀ log : List Ev, (∀ r, Ev.get r ∉ log) ∨ ∃ a rs b, log = a ++ .get rs :: b ∧ ∀ r, Ev.get r ∉ b := by
    intro log
    induction log with
    | nil => exact .inl (by simp)
    | cons e l ih =>
      rcases ih with h | ⟨a, rs, b, rfl, h⟩
      · cases e with
        | get r => exact .inr ⟨[], r, l, rfl, h⟩
        | changed s => exact .inl (by simpa using h)
        | run i v => exact .inl (by simpa using h)
      · exact .inr ⟨e :: a, rs, b, rfl, h⟩
  unfold outdated
  constructor
  · intro h
    rcases split log with hn | ⟨a, rs, b, rfl, hb⟩
    · rw [key _ _ _ hn] at h
      simp only [Bool.false_or, List.any_eq_true] at h
      obtain ⟨e, _, he⟩ := h
      cases e <;> simp at he
    · rw [List.foldl_append, List.foldl_cons] at h
      simp only [scan] at h
      rw [key _ _ _ hb] at h
      simp only [Bool.false_or, List.any_eq_true] at h
      obtain ⟨e, he, h⟩ := h
      cases e with
      | changed s => exact ⟨a, rs, b, s, rfl, hb, by simpa using h, he⟩
      | get r => simp at h
      | run i v => simp at h
  · rintro ⟨a, rs, b, s, rfl, hb, hs, hw⟩
    rw [List.foldl_append, List.foldl_cons]
    simp only [scan]
    rw [key _ _ _ hb]
    simp only [Bool.false_or, List.any_eq_true]
    exact ⟨_, hw, by simpa using hs⟩

/-- The value that the run callback of `i` received last. -/
def last (i : Nat) (log : List Ev) : Option Val := log.foldl (fun p e => match e with | .run j v => if j = i then some v else p | _ => p) none

/-! ### The deriveds -/

/-- The value `a` that a derived has kept for the value `b` of its function: `b`, or a value that is IsStrictlyEqual to it. -/
def Kept (a b : Val) : Prop := a = b ∨ strictEq a b = true

theorem Get.congr {l1 l2 : Sig → Val} : ∀ g : Get, (∀ x ∈ g.reads l1, l1 x = l2 x) → g.value l1 = g.value l2 ∧ g.reads l1 = g.reads l2
  | .ret _, _ => ⟨rfl, rfl⟩
  | .read x k, h => by
    have hx : l1 x = l2 x := h x (by simp [Get.reads])
    obtain ⟨a, b⟩ := Get.congr (k (l1 x)) fun y hy => h y (by simp [Get.reads, hy])
    simp only [Get.value, Get.reads]
    rw [a, b, hx]; exact ⟨rfl, rfl⟩

/-- The deriveds were up to date for some values `old` of the sources, which are the present ones except for those of `pending`. -/
def Valid (P : Prg) (sig : Nat → Val) (cache : Nat → Cache) (pending : List Nat) : Prop := ∃ old : Nat → Val, (∀ s, s ∉ pending → old s = sig s) ∧
  ∀ d l, (cache d).deps = some l → d < P.nd ∧ l = (P.der d).reads (look old cache d) ∧ Kept (cache d).val ((P.der d).value (look old cache d))

/-- What `settle` does with the deriveds before `n`: each has the value of its function for the present values; those of the list, and no others, have a new value that is not IsStrictlyEqual to the old one. -/
theorem settle_spec {P : Prg} {sig : Nat → Val} {pending : List Nat} {c : Nat → Cache} (h : Valid P sig c pending) : ∀ n,
    (∀ d, n ≤ d → (settle P sig pending n c).1 d = c d) ∧
    (∀ d, d < n → ((settle P sig pending n c).1 d).deps = some ((P.der d).reads (look sig (settle P sig pending n c).1 d)) ∧
      Kept ((settle P sig pending n c).1 d).val ((P.der d).value (look sig (settle P sig pending n c).1 d))) ∧
    (∀ d, d ∈ (settle P sig pending n c).2 → d < n ∧ strictEq (c d).val ((settle P sig pending n c).1 d).val = false) ∧
    ∀ d, d ∉ (settle P sig pending n c).2 → ((settle P sig pending n c).1 d).val = (c d).val
  | 0 => ⟨fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => by simp [settle] at h, fun _ _ => rfl⟩
  | n + 1 => by
    obtain ⟨i1, i2, i3, i4⟩ := settle_spec h n
    unfold settle
    generalize settle P sig pending n c = r at i1 i2 i3 i4
    dsimp only
    -- an update of the derived `n` keeps what the deriveds before it read
    have keep : ∀ (x : Cache) (d : Nat), d ≤ n → look sig (fun e => if e = n then x else r.1 e) d = look sig r.1 d := by
      intro x d hd
      funext y
      cases y with
      | src s => rfl
      | der e =>
        simp only [look]
        split
        · next he => rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le he hd))]
        · rfl
    have hn : n ∉ r.2 := fun hm => Nat.lt_irrefl _ (i3 n hm).1
    split
    · split
      · next he =>
        refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_⟩
        · have e : d ≠ n := by omega
          simp only [e, ite_false]; exact i1 d (by omega)
        · rw [keep _ d (by omega)]
          by_cases e : d = n
          · subst e; simp only [ite_true]; exact ⟨trivial, .inr he⟩
          · simp only [e, ite_false]; exact i2 d (by omega)
        · obtain ⟨a, b⟩ := i3 d hd
          simp only [Nat.ne_of_lt a, ite_false]; exact ⟨by omega, b⟩
        · by_cases e : d = n
          · subst e; simp only [ite_true]; exact i4 d hd
          · simp only [e, ite_false]; exact i4 d hd
      · next he =>
        refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_⟩
        · have e : d ≠ n := by omega
          simp only [e, ite_false]; exact i1 d (by omega)
        · rw [keep _ d (by omega)]
          by_cases e : d = n
          · subst e; simp only [ite_true]; exact ⟨trivial, .inl rfl⟩
          · simp only [e, ite_false]; exact i2 d (by omega)
        · rcases List.mem_append.mp hd with hd | hd
          · obtain ⟨a, b⟩ := i3 d hd
            simp only [Nat.ne_of_lt a, ite_false]; exact ⟨by omega, b⟩
          · have e : d = n := by simpa using hd
            subst e
            simp only [ite_true]
            exact ⟨by omega, by rw [← i4 d hn]; simpa using he⟩
        · have hd : d ∉ r.2 ∧ d ≠ n := by simpa using hd
          simp only [hd.2, ite_false]; exact i4 d hd.1
    · next hc =>
      refine ⟨fun d hd => i1 d (by omega), fun d hd => ?_, fun d hd => ⟨by have := (i3 d hd).1; omega, (i3 d hd).2⟩, i4⟩
      by_cases e : d = n
      · subst e
        have e0 := i1 d (Nat.le_refl _)
        cases hl : (r.1 d).deps with
        | none => rw [hl] at hc; exact absurd rfl hc
        | some l =>
          rw [hl] at hc
          obtain ⟨old, o1, o2⟩ := h
          obtain ⟨_, k2, k3⟩ := o2 d l (by rw [← e0]; exact hl)
          have agree : ∀ x ∈ (P.der d).reads (look old c d), look old c d x = look sig r.1 d x := by
            intro x hx
            rw [← k2] at hx
            have hx' : hit pending r.2 x = false := by
              cases hh : hit pending r.2 x with
              | false => rfl
              | true => exact absurd (List.any_eq_true.mpr ⟨x, hx, hh⟩) hc
            cases x with
            | src s => exact o1 s (by simpa [hit] using hx')
            | der e =>
              simp only [look]
              split
              · exact (i4 e (by simpa [hit] using hx')).symm
              · rfl
          obtain ⟨g1, g2⟩ := Get.congr _ agree
          rw [e0]
          exact ⟨by rw [k2, g2], by rw [← g1]; exact k3⟩
      · exact i2 d (by omega)

theorem settle_valid {P : Prg} {σ : St} (h : Valid P σ.sig σ.cache σ.pending) : Valid P (refresh P σ).sig (refresh P σ).cache (refresh P σ).pending := by
  obtain ⟨i1, i2, _, _⟩ := settle_spec h P.nd
  refine ⟨σ.sig, fun _ _ => rfl, fun d l hl => ?_⟩
  change ((settle P σ.sig σ.pending P.nd σ.cache).1 d).deps = some l at hl
  by_cases hd : d < P.nd
  · obtain ⟨a, b⟩ := i2 d hd
    rw [a] at hl
    exact ⟨hd, (Option.some.inj hl).symm, b⟩
  · rw [i1 d (Nat.le_of_not_lt hd)] at hl
    obtain ⟨_, _, h⟩ := h
    exact absurd (h d l hl).1 hd

theorem write_valid {P : Prg} {σ : St} (s : Nat) (v : Val) (h : Valid P σ.sig σ.cache σ.pending) : Valid P (write s v σ).sig (write s v σ).cache (write s v σ).pending := by
  unfold write
  split
  · exact h
  · obtain ⟨old, h1, h2⟩ := h
    refine ⟨old, fun t ht => ?_, h2⟩
    have ht : t ≠ s ∧ t ∉ σ.pending := by simpa using ht
    dsimp only
    rw [ite_eq_right ht.1]; exact h1 t ht.2

/-! ### The invariant -/

structure Inv (P : Prg) (σ : St) : Prop where
  root : σ.root = none ↔ σ.subs = []
  deps : ∀ r, σ.root = some r → σ.log.foldl scan ([], false) = (r.deps, r.dirty) ∧ (r.attached = true → σ.dead = false)
  last : ∀ i ∈ σ.subs, To.last i σ.log = some σ.value
  valid : Valid P σ.sig σ.cache σ.pending

/-- Every start of the store happens while the effect that was active when `toStore` was called is not destroyed; without such an effect there is no `parent` operation, and this holds. -/
def StartsAlive (P : Prg) (σ : St) : List Op → Prop
  | [] => True
  | o :: os => (∀ i, o = .sub i → σ.subs = [] → σ.dead = false) ∧ StartsAlive P (step P σ o) os

theorem scan_changes (l : List Nat) : ∀ p : List Sig × Bool, (l.map fun d => Ev.changed (.der d)).foldl scan p = (p.1, p.2 || l.any fun d => p.1.contains (.der d)) := by
  induction l with
  | nil => intro p; simp
  | cons d l ih => intro p; rw [List.map_cons, List.foldl_cons, ih]; simp [scan, Bool.or_assoc]

theorem refresh_inv {P : Prg} {σ : St} (last_append : ∀ (i : Nat) (a b : List Ev), (∀ v, Ev.run i v ∉ b) → To.last i (a ++ b) = To.last i a) (h : Inv P σ) : Inv P (refresh P σ) := by
  refine ⟨by simp [refresh, h.root], ?_, ?_, settle_valid h.valid⟩
  · intro r hr
    simp only [refresh, Option.map_eq_some_iff] at hr
    obtain ⟨r0, h0, rfl⟩ := hr
    obtain ⟨d1, d2⟩ := h.deps r0 h0
    refine ⟨?_, d2⟩
    simp only [refresh, List.foldl_append, d1, scan_changes]
  · intro i hi
    simp only [refresh]
    rw [last_append _ _ _ (by simp)]
    exact h.last i hi

theorem scan_runs (l : List Nat) (v : Val) (p : List Sig × Bool) : (l.map (Ev.run · v)).foldl scan p = p := by
  induction l with
  | nil => rfl
  | cons i l ih => exact ih

theorem last_append (i : Nat) (a b : List Ev) (h : ∀ v, Ev.run i v ∉ b) : last i (a ++ b) = last i a := by
  unfold last
  rw [List.foldl_append]
  generalize a.foldl _ none = p
  induction b with
  | nil => rfl
  | cons e b ih =>
    rw [List.foldl_cons]
    have : ∀ v, Ev.run i v ∉ b := fun v hv => h v (by simp [hv])
    cases e with
    | run j v =>
      have : j ≠ i := fun e => h v (by simp [e])
      simp only [this, ite_false]
      exact ih ‹_›
    | get r => exact ih this
    | changed s => exact ih this

theorem last_runs (i : Nat) (a : List Ev) (l : List Nat) (v : Val) (h : i ∈ l) : last i (a ++ l.map (Ev.run · v)) = some v := by
  induction l generalizing a with
  | nil => cases h
  | cons j l ih =>
    rw [show a ++ (j :: l).map (Ev.run · v) = (a ++ [.run j v]) ++ l.map (Ev.run · v) by simp]
    by_cases hi : i ∈ l
    · exact ih _ hi
    · rw [last_append _ _ _ (by simp only [List.mem_map]; rintro w ⟨k, hk, e⟩; cases e; exact hi hk)]
      have : i = j := by simpa [hi] using h
      subst this
      simp [last, List.foldl_append]

/-- What a run of the render effect appends to the log. -/
theorem render_log (P : Prg) (a : Bool) (σ : St) : (render P true a σ).log = σ.log ++ .get (P.get.reads (σ.look P)) :: (if safeEq σ.value (P.get.value (σ.look P)) then [] else σ.subs.map (.run · (P.get.value (σ.look P)))) := by
  cases he : safeEq σ.value (P.get.value (σ.look P)) <;> simp [render, St.set, St.note, he]

theorem render_rest (P : Prg) (ran a : Bool) (σ : St) : (render P ran a σ).root = some ⟨P.get.reads (σ.look P), false, a⟩ ∧ (render P ran a σ).subs = σ.subs ∧ (render P ran a σ).dead = σ.dead ∧ (render P ran a σ).sig = σ.sig ∧
    (render P ran a σ).cache = σ.cache ∧ (render P ran a σ).pending = σ.pending := by
  cases ran <;> cases he : safeEq σ.value (P.get.value (σ.look P)) <;> simp [render, St.set, St.note, he]

theorem render_scan (P : Prg) (ran a : Bool) (σ : St) : (render P ran a σ).log.foldl scan ([], false) = (P.get.reads (σ.look P), false) := by
  cases ran <;> cases he : safeEq σ.value (P.get.value (σ.look P)) <;> simp [render, St.set, St.note, he, List.foldl_append, scan_runs, scan]

theorem render_last (P : Prg) (a : Bool) (σ : St) (h : ∀ i ∈ σ.subs, last i σ.log = some σ.value) : ∀ i ∈ σ.subs, last i (render P true a σ).log = some (render P true a σ).value := by
  intro i hi
  cases he : safeEq σ.value (P.get.value (σ.look P))
  · simp only [render, ite_true, St.set, St.note, he, Bool.false_eq_true, ite_false]; exact last_runs _ _ _ _ hi
  · simp only [render, ite_true, St.set, St.note, he]; rw [last_append _ _ _ (by simp)]; exact h i hi

theorem render_valid {P : Prg} (ran a : Bool) {σ : St} (h : Valid P σ.sig σ.cache σ.pending) : Valid P (render P ran a σ).sig (render P ran a σ).cache (render P ran a σ).pending := by
  obtain ⟨_, _, _, r1, r2, r3⟩ := render_rest P ran a σ
  rw [r1, r2, r3]; exact h

theorem step_inv (P : Prg) (σ : St) (o : Op) (h : Inv P σ) (hs : ∀ i, o = .sub i → σ.subs = [] → σ.dead = false) : Inv P (step P σ o) := by
  cases o with
  | sub i =>
    simp only [step, subscribe]
    split
    · next he =>
      unfold start
      dsimp only
      have hv := settle_valid h.valid
      have hsub : (refresh P σ).subs = [] := he
      have hdead : (refresh P σ).dead = false := hs i rfl he
      generalize refresh P σ = τ at hv hsub hdead
      have r := render_rest P (!strictEq τ.value (P.get.value (τ.look P))) true (τ.note (.get (P.get.reads (τ.look P))))
      refine ⟨?_, ?_, ?_, render_valid _ _ hv⟩
      · dsimp only; rw [r.1]; simp
      · intro x hx
        dsimp only at hx ⊢
        rw [r.1] at hx; cases hx
        rw [List.foldl_append, render_scan]
        exact ⟨rfl, fun _ => r.2.2.1.trans hdead⟩
      · intro j hj
        dsimp only at hj ⊢
        rw [r.2.1] at hj
        have : j = i := by simpa [St.note, hsub] using hj
        subst this
        exact last_runs j _ [j] _ (by simp)
    · next he =>
      refine ⟨?_, ?_, ?_, h.valid⟩
      · simp only [h.root, he, false_iff]; simp
      · intro r hr
        dsimp only at hr ⊢
        rw [List.foldl_append]
        exact h.deps r hr
      · intro j hj
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; exact last_runs j _ [j] _ (by simp)
        · rw [last_append _ _ _ (by simp [hji])]
          exact h.last j (by simpa [hji] using hj)
  | unsub i =>
    simp only [step, unsubscribe]
    refine ⟨?_, ?_, ?_, h.valid⟩
    · dsimp only
      split
      · next e => exact ⟨fun _ => e, fun _ => rfl⟩
      · next e =>
        simp only [e, iff_false]
        intro hn
        rw [h.root.mp hn] at e; exact e rfl
    · intro r hr
      dsimp only at hr
      split at hr
      · cases hr
      · exact h.deps r hr
    · intro j hj
      exact h.last j (List.mem_filter.mp hj).1
  | write s v =>
    have hv := write_valid s v h.valid
    simp only [step]
    refine ⟨?_, ?_, ?_, hv⟩ <;> unfold write <;> split
    · exact h.root
    · simp [St.note, h.root]
    · exact h.deps
    · intro r hr
      simp only [Option.map_eq_some_iff] at hr
      obtain ⟨r0, h0, rfl⟩ := hr
      obtain ⟨d1, d2⟩ := h.deps r0 h0
      refine ⟨?_, d2⟩
      simp only [St.note, List.foldl_append, d1]; rfl
    · exact h.last
    · intro j hj
      simp only [St.note]
      rw [last_append _ _ _ (by simp)]
      exact h.last j hj
  | flush =>
    simp only [step, flush]
    split
    · next r hr =>
      split
      · have hi := refresh_inv last_append h
        have hr' : ∃ b, (refresh P σ).root = some ⟨r.deps, b, r.attached⟩ := ⟨_, by simp only [refresh, hr]; rfl⟩
        obtain ⟨b, hr'⟩ := hr'
        generalize refresh P σ = τ at hi hr'
        split
        · have q := render_rest P true r.attached τ
          refine ⟨?_, ?_, ?_, render_valid _ _ hi.valid⟩
          · rw [q.1, q.2.1, ← hi.root, hr']; exact ⟨fun e => (by cases e), fun e => (by cases e)⟩
          · intro x hx
            rw [q.1] at hx; cases hx
            rw [render_scan, q.2.2.1]
            exact ⟨rfl, (hi.deps _ hr').2⟩
          · rw [q.2.1]; exact render_last P _ τ hi.last
        · exact hi
      · exact h
    · exact h
  | parent d =>
    simp only [step]
    refine ⟨by simp [h.root], ?_, h.last, h.valid⟩
    intro r hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨r0, h0, rfl⟩ := hr
    exact ⟨(h.deps r0 h0).1, by simp⟩

theorem run_inv (P : Prg) (σ : St) (os : List Op) (h : Inv P σ) (hs : StartsAlive P σ os) : Inv P (run P σ os) := by
  induction os generalizing σ with
  | nil => exact h
  | cons o os ih => exact ih _ (step_inv P σ o h hs.1) hs.2

theorem init_valid (P : Prg) (sig : Nat → Val) : Valid P (init P sig).sig (init P sig).cache (init P sig).pending :=
  settle_valid (P := P) (σ := ⟨sig, fun _ => ⟨.undef, none⟩, [], .undef, [], none, false, []⟩) ⟨sig, fun _ _ => rfl, fun _ _ h => by cases h⟩

theorem init_inv (P : Prg) (sig : Nat → Val) : Inv P (init P sig) := ⟨by simp [init, refresh, St.note], by simp [init, refresh, St.note], by simp [init, refresh, St.note], init_valid P sig⟩

/-- The deriveds are valid after every operation, also after a start for which `StartsAlive` does not hold. -/
theorem run_valid (P : Prg) (os : List Op) : ∀ σ : St, Valid P σ.sig σ.cache σ.pending → Valid P (run P σ os).sig (run P σ os).cache (run P σ os).pending := by
  induction os with
  | nil => exact fun _ h => h
  | cons o os ih =>
    intro σ h
    refine ih _ ?_
    cases o with
    | sub i =>
      simp only [step, subscribe]
      split
      · exact render_valid _ _ (σ := (refresh P σ).note _) (settle_valid h)
      · exact h
    | unsub i => exact h
    | write s v => exact write_valid s v h
    | flush =>
      simp only [step, flush]
      split
      · split
        · split
          · exact render_valid _ _ (settle_valid h)
          · exact settle_valid h
        · exact h
      · exact h
    | parent d => exact h

/-! ### The requirement -/

/-- lib.store.tostore.update, the deriveds: what the flush does before it decides whether get runs again (`refresh`), in every state that operations lead to. Then each derived has the value of its function for the present
    values of the signals, or one that is IsStrictlyEqual to it; and the changes that are logged are those of the deriveds `ds` whose value is not IsStrictlyEqual to the one before. No subscriber and no get is called. -/
theorem refresh_spec (P : Prg) (sig : Nat → Val) (os : List Op) :
    let σ := run P (init P sig) os
    let τ := refresh P σ
    (∀ d, d < P.nd → Kept (τ.cache d).val ((P.der d).value (look σ.sig τ.cache d))) ∧ τ.sig = σ.sig ∧ τ.subs = σ.subs ∧ τ.value = σ.value ∧
    ∃ ds : List Nat, τ.log = σ.log ++ ds.map (fun d => .changed (.der d)) ∧ (∀ d ∈ ds, d < P.nd ∧ strictEq (σ.cache d).val (τ.cache d).val = false) ∧ ∀ d, d ∉ ds → (τ.cache d).val = (σ.cache d).val := by
  obtain ⟨_, h2, h3, h4⟩ := settle_spec (run_valid P os _ (init_valid P sig)) P.nd
  exact ⟨fun d hd => (h2 d hd).2, rfl, rfl, rfl, _, rfl, h3, h4⟩

/-- lib.store.tostore.update, a flush: in every state that operations lead to from a call of `toStore(get)`, if the store has subscribers and was started while the effect that was active at that call was not
    destroyed, a flush brings the deriveds up to date (`refresh_spec`), and calls get exactly once if a signal, source or derived, that the last call of get read has changed since (`outdated`), and then, if
    SafeNotEqual(value of the store, new value) is true, every subscriber once with the new value, which becomes the value of the store. If no such signal has changed, or if the values are safe-equal, nothing is called. -/
theorem update (P : Prg) (sig : Nat → Val) (os : List Op) (hs : StartsAlive P (init P sig) os) (hn : (run P (init P sig) os).subs ≠ []) :
    let σ := run P (init P sig) os
    let τ := refresh P σ
    let new := P.get.value (τ.look P)
    (flush P σ).log = τ.log ++ (if outdated τ.log then .get (P.get.reads (τ.look P)) :: (if safeEq σ.value new then [] else σ.subs.map (.run · new)) else []) ∧
    (flush P σ).value = (if outdated τ.log && !safeEq σ.value new then new else σ.value) ∧ outdated (flush P σ).log = false := by
  have h := run_inv P _ os (init_inv P sig) hs
  generalize run P (init P sig) os = σ at *
  dsimp only
  cases hr : σ.root with
  | none => exact absurd (h.root.mp hr) hn
  | some r =>
    have hre : (!r.attached || !σ.dead) = true := by
      cases ha : r.attached
      · rfl
      · simp [(h.deps r hr).2 ha]
    have hi := refresh_inv last_append h
    have hr' : ∃ b, (refresh P σ).root = some ⟨r.deps, b, r.attached⟩ := ⟨_, by simp only [refresh, hr]; rfl⟩
    obtain ⟨b, hr'⟩ := hr'
    have ev : σ.value = (refresh P σ).value := rfl
    have es : σ.subs = (refresh P σ).subs := rfl
    unfold flush
    simp only [hr, hre, ite_true]
    rw [ev, es]
    generalize refresh P σ = τ at hi hr'
    have ho : outdated τ.log = b := by unfold outdated; rw [(hi.deps _ hr').1]
    simp only [hr', ho, Option.map_some, Option.getD_some]
    cases b with
    | false => simp [ho]
    | true =>
      refine ⟨by simp only [ite_true]; exact render_log P _ τ, ?_, ?_⟩
      · cases he : safeEq τ.value (P.get.value (τ.look P)) <;> simp [render, St.set, St.note, he]
      · simp only [ite_true]; unfold outdated; rw [render_scan]

/-- lib.store.tostore.update, the value of the store: it is what every subscriber received last, so `update` compares the new value with that. -/
theorem value_delivered (P : Prg) (sig : Nat → Val) (os : List Op) (hs : StartsAlive P (init P sig) os) : ∀ i ∈ (run P (init P sig) os).subs, last i (run P (init P sig) os).log = some (run P (init P sig) os).value :=
  (run_inv P _ os (init_inv P sig) hs).last

/-- lib.store.tostore.update, the writes: a write calls nothing by itself, and is a change exactly if the values are not IsStrictlyEqual. Afterwards the source has the value. -/
theorem write_log (P : Prg) (σ : St) (s : Nat) (v : Val) : (step P σ (.write s v)).log = σ.log ++ (if strictEq (σ.sig s) v then [] else [.changed (.src s)]) ∧
    (step P σ (.write s v)).sig = (if strictEq (σ.sig s) v then σ.sig else fun t => if t = s then v else σ.sig t) ∧ (step P σ (.write s v)).subs = σ.subs := by
  simp only [step, write]
  split <;> simp [St.note]

/-- lib.store.tostore.update, after the last subscriber unsubscribed: from every state without subscribers that operations lead to, whatever is written, flushed, unsubscribed, re-run or destroyed, neither get nor a
    subscriber is called until a new subscriber comes. (Here the hypothesis on starts is not needed.) -/
theorem stopped (P : Prg) (sig : Nat → Val) (os qs : List Op) (hn : (run P (init P sig) os).subs = []) (hq : ∀ i, Op.sub i ∉ qs) :
    ∃ ws : List Nat, (run P (init P sig) (os ++ qs)).log = (run P (init P sig) os).log ++ ws.map fun s => .changed (.src s) := by
  have hroot : ∀ (os : List Op) (σ : St), (σ.subs = [] → σ.root = none) → (run P σ os).subs = [] → (run P σ os).root = none := by
    intro os
    induction os with
    | nil => intro σ h; exact h
    | cons o os ih =>
      intro σ h
      refine ih _ ?_
      cases o with
      | sub i => intro e; simp [step, subscribe] at e
      | unsub i => intro e; simp only [step, unsubscribe] at e ⊢; rw [ite_eq_left e]
      | write s v => simp only [step, write]; split <;> intro e <;> simp_all [St.note]
      | flush =>
        intro e
        have hsub : (step P σ .flush).subs = σ.subs := by
          simp only [step, flush]
          split
          · split
            · split
              · exact (render_rest _ _ _ _).2.1
              · rfl
            · rfl
          · rfl
        have h1 := h (hsub.symm.trans e)
        simp only [step, flush, h1]
      | parent d => intro e; simp only [step] at e ⊢; simp [h e]
  have h0 := hroot os _ (by simp [init, refresh, St.note]) hn
  have run_append : run P (init P sig) (os ++ qs) = run P (run P (init P sig) os) qs := by simp [run, List.foldl_append]
  rw [run_append]
  generalize run P (init P sig) os = σ at *
  clear run_append hroot
  induction qs generalizing σ with
  | nil => exact ⟨[], by simp [run]⟩
  | cons o qs ih =>
    have hq' : ∀ i, Op.sub i ∉ qs := fun i hi => hq i (by simp [hi])
    have key : ∃ w : List Nat, (step P σ o).log = σ.log ++ (w.map fun s => .changed (.src s)) ∧ (step P σ o).subs = [] ∧ (step P σ o).root = none := by
      cases o with
      | sub i => exact absurd (by simp) (hq i)
      | unsub i => exact ⟨[], by simp [step, unsubscribe], by simp [step, unsubscribe, hn], by simp [step, unsubscribe, hn]⟩
      | write s v =>
        obtain ⟨a, _, c⟩ := write_log P σ s v
        refine ⟨if strictEq (σ.sig s) v then [] else [s], by rw [a]; split <;> rfl, c.trans hn, ?_⟩
        simp only [step, write]; split <;> simp [h0]
      | flush => exact ⟨[], by simp [step, flush, h0], by simp [step, flush, h0, hn], by simp [step, flush, h0]⟩
      | parent d => exact ⟨[], by simp [step], hn, by simp [step, h0]⟩
    obtain ⟨w, k1, k2, k3⟩ := key
    obtain ⟨w', h'⟩ := ih hq' _ k2 k3
    exact ⟨w ++ w', by rw [show run P σ (o :: qs) = run P (step P σ o) qs from rfl, h', k1]; simp⟩

end To
end Pkg20StdlibReactivity08
end SvelteStdlib
