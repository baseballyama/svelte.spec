/-
  Annex D.1, package 07-reactivity-13: why a flush reaches every marked effect that is not paused.

  * `Open σ x`: no effect from `x` up to and including the nearest root effect is paused or destroyed. Nothing is said about
    what is above that root effect: its creator can be paused, destroyed or gone.
  * `Due A st x`: a traversal in progress, or one that ResolveRoots will start, will come to `x`: through a root effect that
    waits, through an effect whose children are being visited, or through marked branch effects.
  * `Cov A H st`: every open effect with a mark is `Due` or in a list from which it is scheduled, collected or run.
  * `Up T a b`: from `a` to `b` marks and list entries were only added, and a new mark is in a list.

  Clause references: sec-scheduleeffect, sec-markreactions, sec-resolveroots, sec-traverseeffecttree, sec-processbatch,
  sec-reactivity-batches, sec-createeffect.
-/
import SvelteReactivity.Pkg07Reactivity13Fate

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity13

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX DReach CleanDeps)

variable {V X R : Type}

/-! ### The shape of the tree -/

/-- What the shape of the effect tree says of an effect. -/
structure Shp where
  k : EK
  parent : Option Nat
  kids : List Nat
  inert : Bool
  own : Bool
  dead : Bool

def Ef.shp (r : Ef V X) : Shp := ⟨r.k, r.parent, r.kids, r.inert, r.own, r.dead⟩

def TS.shp (st : TS V X R) : Nat → Option Shp := fun x => (st.effs x).map Ef.shp

theorem shp_some {st : TS V X R} {x : Nat} {r : Ef V X} (h : st.effs x = some r) : st.shp x = some r.shp := by
  unfold TS.shp; rw [h]; rfl

theorem shp_inv {st : TS V X R} {x : Nat} {s : Shp} (h : st.shp x = some s) : ∃ r, st.effs x = some r ∧ r.shp = s := by
  unfold TS.shp at h
  cases hr : st.effs x with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; cases h; exact ⟨r, rfl, rfl⟩

/-- `x` is not destroyed and not paused, and neither is any effect between `x` and its nearest root effect; that root effect
  is not destroyed. -/
inductive Open (σ : Nat → Option Shp) : Nat → Prop
  | root {x : Nat} {s : Shp} : σ x = some s → s.dead = false → s.k = .root → Open σ x
  | sub {x p : Nat} {s : Shp} : σ x = some s → s.dead = false → s.k ≠ .root → s.inert = false → s.parent = some p → Open σ p → Open σ x

/-- `x` is a child of `p`, and not a root effect. -/
def Kid (σ : Nat → Option Shp) (p x : Nat) : Prop :=
  (∃ s, σ x = some s ∧ s.k ≠ .root ∧ s.parent = some p) ∧ ∃ q, σ p = some q ∧ x ∈ q.kids

/-- `x` is `c` or below it, without a root effect in between. -/
inductive Below (σ : Nat → Option Shp) (c : Nat) : Nat → Prop
  | refl : Below σ c c
  | sub {x p : Nat} {s : Shp} : σ x = some s → s.k ≠ .root → s.parent = some p → Below σ c p → Below σ c x

def Br (σ : Nat → Option Shp) (x : Nat) : Prop := ∃ s, σ x = some s ∧ s.k.br = true

theorem Open.live {σ : Nat → Option Shp} {x : Nat} (h : Open σ x) : ∃ s, σ x = some s ∧ s.dead = false := by
  cases h with
  | root h1 h2 _ => exact ⟨_, h1, h2⟩
  | sub h1 h2 _ _ _ _ => exact ⟨_, h1, h2⟩

theorem Open.up {σ : Nat → Option Shp} {x p : Nat} {s : Shp} (h : Open σ x) (h1 : σ x = some s) (h2 : s.k ≠ .root) (h3 : s.parent = some p) :
    Open σ p := by
  cases h with
  | root a1 _ a3 => rw [h1] at a1; cases a1; exact absurd a3 h2
  | sub a1 _ _ _ a5 a6 => rw [h1] at a1; cases a1; rw [h3] at a5; cases a5; exact a6

theorem Open.kid {σ : Nat → Option Shp} {x p : Nat} (h : Open σ x) (hk : Kid σ p x) : Open σ p := by
  obtain ⟨⟨s, h1, h2, h3⟩, _⟩ := hk
  exact h.up h1 h2 h3

/-! ### Coverage -/

/-- [[Status]] of `x` is not `clean`. -/
def NC (st : TS V X R) (x : Nat) : Prop := ∃ r, st.effs x = some r ∧ r.st ≠ .clean

def InU (st : TS V X R) (x : Nat) : Prop := ∃ s, (x, s) ∈ st.unproc

def InQ (st : TS V X R) (x : Nat) : Prop := x ∈ st.sched ∨ InU st x

/-- `x` is scheduled, collected as a user effect, or in TraversalUpdates. -/
def Que (st : TS V X R) (x : Nat) : Prop := InQ st x ∨ ∃ f ∈ st.frames, x ∈ f.effs ∨ x ∈ f.ups

/-- `x` is in the subtree of an effect whose first run is in progress and during which a flush started: step 6.b of
  sec-createeffect schedules it when the run ends. -/
def Ex (st : TS V X R) (x : Nat) : Prop := ∃ q ∈ st.fresh, q.2 < st.nfl ∧ Below st.shp q.1 x

/-- The reasons for which a traversal comes to `x` itself: `A x` (an assumption); `Ex`; `x` waits as a root effect; the children
  of its parent are being visited and `x` was not visited yet; `x` is a marked branch effect that ResolveRoots will look at. -/
def Base (A : Nat → Prop) (st : TS V X R) (x : Nat) : Prop :=
  A x ∨ Ex st x ∨ (∃ f ∈ st.frames, x ∈ f.roots ∨ x ∈ f.nested) ∨ (∃ f ∈ st.frames, ∃ q ∈ f.todo, Kid st.shp q.1 x ∧ x ∉ q.2) ∨
    ((∃ s, st.shp x = some s ∧ s.k = .branch) ∧ NC st x ∧ InQ st x)

inductive Due (A : Nat → Prop) (st : TS V X R) : Nat → Prop
  | base {x : Nat} : Base A st x → Due A st x
  | down {p x : Nat} : Kid st.shp p x → Due A st p → (Br st.shp p → NC st p) → Due A st x

def Cov (A H : Nat → Prop) (st : TS V X R) : Prop :=
  ∀ x, ¬ H x → Open st.shp x → NC st x → Due A st x ∨ (¬ Br st.shp x ∧ Que st x)

/-- Induction along the chain of an open effect of `b` for a `Due` of `a`. -/
theorem Due.lift {A : Nat → Prop} {a b : TS V X R} {Q : Nat → Prop} (hb : ∀ x, Open b.shp x → Base A a x → Q x)
    (hd : ∀ p x, Open b.shp x → Kid a.shp p x → Due A a p → (Br a.shp p → NC a p) → (Open b.shp p → Q p) → Q x) {x : Nat}
    (h : Due A a x) : Open b.shp x → Q x := by
  induction h with
  | base h => exact fun o => hb _ o h
  | down h1 h2 h3 ih => exact fun o => hd _ _ o h1 h2 h3 ih

/-- `Due` is kept if the shape is, the marks of the branch effects are, and every `Base` reason is replaced. -/
theorem Due.mono {A A' : Nat → Prop} {a b : TS V X R} (hs : b.shp = a.shp) (hn : ∀ p, Br a.shp p → NC a p → NC b p)
    (hb : ∀ x, Open a.shp x → Base A a x → Due A' b x) {x : Nat} (h : Due A a x) (o : Open a.shp x) : Due A' b x :=
  h.lift (b := b) (Q := Due A' b) (fun _ o h => hb _ (hs ▸ o) h)
    (fun p _ o hk _ h1 h2 => .down (hs ▸ hk) (h2 (o.kid (hs ▸ hk))) (fun hbr => hn p (hs ▸ hbr) (h1 (hs ▸ hbr)))) (hs ▸ o)

/-! ### The invariants -/

/-- The tree of effects. `E`: effects that DestroyEffectChildren has taken out of [[Children]] and will destroy. -/
structure Tree (E : Nat → Prop) (st : TS V X R) : Prop where
  lt : ∀ x, (∃ s, st.shp x = some s) ↔ x < st.next
  par : ∀ {x s p}, st.shp x = some s → s.parent = some p → p < x
  top : ∀ {x s}, st.shp x = some s → s.k ≠ .root → ∃ p, s.parent = some p
  kid : ∀ {p q x}, st.shp p = some q → x ∈ q.kids → ∃ s, st.shp x = some s ∧ (s.k ≠ .root → s.parent = some p)
  att : ∀ {x s p}, st.shp x = some s → s.dead = false → s.k ≠ .root → s.parent = some p →
    Kid st.shp p x ∨ (∃ q ∈ st.fresh, q.1 = x) ∨ E x
  own : ∀ {x s}, st.shp x = some s → s.own = true → s.inert = true
  frs : ∀ q ∈ st.fresh, q.2 ≤ st.nfl ∧ (∃ s, st.shp q.1 = some s ∧ s.k ≠ .root ∧ s.k ≠ .user) ∧ ∀ p s, st.shp p = some s → q.1 ∉ s.kids
  act : ∀ a, st.act = some a → a < st.next
  sact : ∀ f ∈ st.stk, f.e < st.next ∧ ∀ a, f.sact = some a → a < st.next

/-- `x` exists and is not a root effect; `x` is a root effect. -/
def NonR (σ : Nat → Option Shp) (x : Nat) : Prop := ∃ s, σ x = some s ∧ s.k ≠ .root
def Rt (σ : Nat → Option Shp) (x : Nat) : Prop := ∃ s, σ x = some s ∧ s.k = .root

/-- CurrentBatch, ViewBatch and the lists of a batch (sec-reactivity-batches). -/
structure Bat (st : TS V X R) : Prop where
  u1 : st.cur = none → st.sched = [] ∧ st.unproc = []
  u2 : st.view = st.cur → st.unproc = []
  u3 : ∀ f ∈ st.frames, st.cur = some f.b → st.view = st.cur
  u4 : ∀ f ∈ st.frames, f.b < st.bn
  u6 : ∀ v, st.cur = some v → v < st.bn
  u7 : ∀ x s, (x, s) ∈ st.unproc → s ≠ .clean ∧ NonR st.shp x
  u8 : ∀ f ∈ st.frames, (∀ x ∈ f.ups, NonR st.shp x) ∧ ∀ x, x ∈ f.roots ∨ x ∈ f.nested → Rt st.shp x

/-- A choice of dependencies for every effect (an instance is given with `letI`): those of its dependencies that are up to
  date in the state from which the invariant is followed. The invariant holds for every choice for which it holds at the
  start. With `off` nothing is said about the versions: this is for the states that an exception passes through. -/
class Keep (V X : Type) where
  K : Nat → List (Dep (Except X V))
  off : Prop

/-- No choice of dependencies: for the histories without exceptions. -/
@[instance_reducible] def Keep.nil : Keep V X := ⟨fun _ => [], False⟩

/-- What effect `x` with the record `r` has seen: all its dependencies are up to date; or an exception left it behind
  (`left`), nothing scheduled it since, and the chosen ones are up to date. -/
def Seen [Keep V X] (d : DS V X R) (x : Nat) (r : Ef V X) : Prop :=
  CleanDeps d r.deps ∨ (r.left.isSome = true ∧ CleanDeps d (Keep.K (V := V) (X := X) x) ∧ ∀ dp ∈ Keep.K (V := V) (X := X) x, dp ∈ r.deps) ∨ Keep.off V X

/-- No lost update (sec-reactivity-invariants): an effect that is not running, not destroyed, and neither a branch nor a root effect,
  has a mark, or has run and its dependencies are up to date (`Seen`). -/
def ValA [Keep V X] (st : TS V X R) : Prop :=
  ∀ x r, st.effs x = some r → r.dead = false → r.k.br = false → x ∉ stkE st →
    (r.ran = true ∨ r.status = .dirty) ∧ (r.st = .clean → InU st x ∨ Seen st.d x r)

/-- How the statuses change while marks are only added. -/
def Rz (r r' : Ef V X) : Prop := (r.status = .dirty → r'.status = .dirty) ∧ (r'.st = .clean → r'.left = r.left)

theorem Rz.refl (r : Ef V X) : Rz r r := ⟨id, fun _ => rfl⟩

/-- What has been seen stays seen if marks were only added. -/
theorem Seen.of [Keep V X] {d d' : DS V X R} {x : Nat} {r r' : Ef V X} (hd : r'.deps = r.deps) (hl : r'.left = r.left)
    (h : ∀ l : List (Dep (Except X V)), (∀ dp ∈ l, dp ∈ r.deps) → CleanDeps d l → CleanDeps d' l) (s : Seen d x r) : Seen d' x r' := by
  rcases s with s | ⟨s1, s2, s3⟩ | s
  · exact .inl (by rw [hd]; exact h _ (fun _ h => h) s)
  · exact .inr (.inl ⟨by rw [hl]; exact s1, h _ s3 s2, by rw [hd]; exact s3⟩)
  · exact .inr (.inr s)

/-- An effect whose first run is in progress has no edges and no mark. -/
def Fq (st : TS V X R) (c : Nat) : Prop := ∀ r, st.effs c = some r → r.k.br = false → r.status = .clean ∧ r.deps = [] ∧ ¬ InU st c

/-! ### Operations that only add marks -/

/-- Same shape, effects, runs and first runs. -/
structure Sh (a b : TS V X R) : Prop where
  shp : b.shp = a.shp
  next : b.next = a.next
  fresh : b.fresh = a.fresh
  nfl : b.nfl = a.nfl
  act : b.act = a.act
  stk : b.stk.map (fun f => (f.e, f.sact)) = a.stk.map (fun f => (f.e, f.sact))

theorem Sh.refl (a : TS V X R) : Sh a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Sh.trans {a b c : TS V X R} (h : Sh a b) (k : Sh b c) : Sh a c :=
  ⟨k.shp.trans h.shp, k.next.trans h.next, k.fresh.trans h.fresh, k.nfl.trans h.nfl, k.act.trans h.act, k.stk.trans h.stk⟩

theorem Sh.stkE {a b : TS V X R} (h : Sh a b) : stkE b = stkE a := by
  have := congrArg (List.map Prod.fst) h.stk
  simpa [Pkg07Reactivity13.stkE, List.map_map, Function.comp_def] using this

theorem Sh.sact {a b : TS V X R} (h : Sh a b) {P : Nat → Option Nat → Prop} (k : ∀ f ∈ a.stk, P f.e f.sact) : ∀ f ∈ b.stk, P f.e f.sact := by
  intro f hf
  have h1 : (f.e, f.sact) ∈ b.stk.map (fun f => (f.e, f.sact)) := List.mem_map.mpr ⟨f, hf, rfl⟩
  rw [h.stk, List.mem_map] at h1
  obtain ⟨f', h2, h3⟩ := h1
  have e1 : f'.e = f.e := congrArg Prod.fst h3
  have e2 : f'.sact = f.sact := congrArg Prod.snd h3
  exact e1 ▸ e2 ▸ k f' h2

theorem Sh.tree {E : Nat → Prop} {a b : TS V X R} (h : Sh a b) (t : Tree E a) : Tree E b := by
  constructor
  · rw [h.shp, h.next]; exact t.lt
  · rw [h.shp]; exact t.par
  · rw [h.shp]; exact t.top
  · rw [h.shp]; exact t.kid
  · rw [h.shp, h.fresh]; exact t.att
  · rw [h.shp]; exact t.own
  · rw [h.shp, h.fresh, h.nfl]; exact t.frs
  · rw [h.act, h.next]; exact t.act
  · rw [h.next]; exact h.sact (P := fun e o => e < a.next ∧ ∀ a', o = some a' → a' < a.next) t.sact

theorem Sh.ex {a b : TS V X R} (h : Sh a b) {x : Nat} : Ex b x ↔ Ex a x := by unfold Ex; rw [h.shp, h.fresh, h.nfl]

/-- The ProcessBatch operations: at most the lists of user effects and updates of the innermost one grew, the latter only while
  effects are collected. -/
def Fx (a b : TS V X R) : Prop :=
  match a.frames with
  | [] => b.frames = []
  | f :: fs => ∃ f', b.frames = f' :: fs ∧ f'.b = f.b ∧ f'.todo = f.todo ∧ f'.roots = f.roots ∧ f'.nested = f.nested ∧
      (∀ x ∈ f.effs, x ∈ f'.effs) ∧ (∀ x ∈ f.ups, x ∈ f'.ups) ∧ (a.coll = false → f'.ups = f.ups)

theorem Fx.refl (a : TS V X R) : Fx a a := by
  unfold Fx; split
  · assumption
  · exact ⟨_, by assumption, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, fun _ => rfl⟩

theorem Fx.same {a b : TS V X R} (h : b.frames = a.frames) : Fx a b := by
  have := Fx.refl a
  unfold Fx at *; rw [h]; exact this

theorem Fx.trans {a b c : TS V X R} (h : Fx a b) (hc : a.coll = false → b.coll = false) (k : Fx b c) : Fx a c := by
  unfold Fx at *
  cases hf : a.frames with
  | nil => rw [hf] at h; rw [h] at k; exact k
  | cons f fs =>
    rw [hf] at h
    obtain ⟨f', h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    rw [h1] at k
    obtain ⟨q, k1, k2, k3, k4, k5, k6, k7, k8⟩ := k
    exact ⟨q, k1, k2.trans h2, k3.trans h3, k4.trans h4, k5.trans h5, fun x hx => k6 x (h6 x hx), fun x hx => k7 x (h7 x hx),
      fun hx => (k8 (hc hx)).trans (h8 hx)⟩

/-- Every frame of `a` has one of `b` with the same traversal and at least the same lists. -/
theorem Fx.mem {a b : TS V X R} (h : Fx a b) {f : Pf} (hf : f ∈ a.frames) :
    ∃ f' ∈ b.frames, f'.todo = f.todo ∧ f'.roots = f.roots ∧ f'.nested = f.nested ∧ (∀ x ∈ f.effs, x ∈ f'.effs) ∧ (∀ x ∈ f.ups, x ∈ f'.ups) := by
  unfold Fx at h
  cases ha : a.frames with
  | nil => rw [ha] at hf; cases hf
  | cons q fs =>
    rw [ha] at h hf
    obtain ⟨f', h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    rcases List.mem_cons.mp hf with hf | hf
    · subst hf; exact ⟨f', by simp [h1], h3, h4, h5, h6, h7⟩
    · exact ⟨f, by simp [h1, hf], rfl, rfl, rfl, fun _ h => h, fun _ h => h⟩

theorem Fx.bs {a b : TS V X R} (h : Fx a b) {f : Pf} (hf : f ∈ b.frames) : ∃ f' ∈ a.frames, f'.b = f.b := by
  unfold Fx at h
  cases ha : a.frames with
  | nil => rw [ha] at h; rw [h] at hf; cases hf
  | cons q fs =>
    rw [ha] at h
    obtain ⟨f', h1, h2, _⟩ := h
    rw [h1] at hf
    rcases List.mem_cons.mp hf with hf | hf
    · subst hf; exact ⟨q, by simp, h2.symm⟩
    · exact ⟨f, by simp [hf], rfl⟩

/-- Marks and list entries were only added; a new mark is in a list; `T`: effects without edges that may have been marked. -/
structure Up (T : Nat → Prop) (a b : TS V X R) : Prop where
  sh : Sh a b
  fx : Fx a b
  coll : b.coll = a.coll
  rec' : ∀ x r, a.effs x = some r → ∃ r', b.effs x = some r' ∧ r'.deps = r.deps ∧ r'.ran = r.ran ∧ Rz r r'
  nc : ∀ x, NC a x → NC b x
  sq : ∀ x ∈ a.sched, x ∈ b.sched
  uq : ∀ x, InU a x → InU b x
  new : ∀ x, NC b x → NC a x ∨ (¬ (∃ s, a.shp x = some s ∧ s.k = .root) ∧ InQ b x) ∨ (¬ Br a.shp x ∧ Que b x)
  bat : Bat a → Bat b
  fq : ∀ c, ¬ T c → Fq a c → Fq b c

theorem Up.que {T : Nat → Prop} {a b : TS V X R} (h : Up T a b) {x : Nat} (k : Que a x) : Que b x := by
  rcases k with (k | k) | ⟨f, hf, k⟩
  · exact .inl (.inl (h.sq x k))
  · exact .inl (.inr (h.uq x k))
  · obtain ⟨f', h1, _, _, _, h5, h6⟩ := h.fx.mem hf
    exact .inr ⟨f', h1, k.imp (h5 x) (h6 x)⟩

theorem Up.refl (T : Nat → Prop) (a : TS V X R) : Up T a a :=
  ⟨.refl a, .refl a, rfl, fun _ r h => ⟨r, h, rfl, rfl, .refl r⟩, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => .inl h, id, fun _ _ h => h⟩

theorem Up.trans {T : Nat → Prop} {a b c : TS V X R} (h : Up T a b) (k : Up T b c) : Up T a c := by
  refine ⟨h.sh.trans k.sh, h.fx.trans (fun hc => h.coll.trans hc) k.fx, k.coll.trans h.coll, fun x r hr => ?_, fun x hx => k.nc x (h.nc x hx),
    fun x hx => k.sq x (h.sq x hx), fun x hx => k.uq x (h.uq x hx), fun x hx => ?_, k.bat ∘ h.bat, fun c hc hq => k.fq c hc (h.fq c hc hq)⟩
  · obtain ⟨r1, a1, a2, a3, a4⟩ := h.rec' x r hr
    obtain ⟨r2, b1, b2, b3, b4⟩ := k.rec' x r1 a1
    refine ⟨r2, b1, b2.trans a2, b3.trans a3, b4.1 ∘ a4.1, fun hc => ?_⟩
    have hc1 : r1.st = .clean := by
      cases hst : r1.st with
      | clean => rfl
      | _ =>
        obtain ⟨q, k1, k2⟩ := k.nc x ⟨r1, a1, by rw [hst]; simp⟩
        rw [b1] at k1; cases k1; exact absurd hc k2
    exact (b4.2 hc).trans (a4.2 hc1)
  · rcases k.new x hx with hx | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h.new x hx with hx | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl hx
      · exact .inr (.inl ⟨h1, h2.imp (k.sq x) (k.uq x)⟩)
      · exact .inr (.inr ⟨h1, k.que h2⟩)
    · exact .inr (.inl ⟨by rw [← h.sh.shp]; exact h1, h2⟩)
    · exact .inr (.inr ⟨by rw [← h.sh.shp]; exact h1, h2⟩)

theorem Up.weak {T T' : Nat → Prop} {a b : TS V X R} (h : Up T a b) (ht : ∀ c, T c → T' c) : Up T' a b :=
  { h with fq := fun c hc => h.fq c (fun k => hc (ht c k)) }

theorem Up.base {T A : Nat → Prop} {a b : TS V X R} (h : Up T a b) {x : Nat} (k : Base A a x) : Base A b x := by
  rcases k with k | k | ⟨f, hf, k⟩ | ⟨f, hf, q, hq, k1, k2⟩ | ⟨k1, k2, k3⟩
  · exact .inl k
  · exact .inr (.inl (h.sh.ex.mpr k))
  · obtain ⟨f', h1, _, h3, h4, _⟩ := h.fx.mem hf
    exact .inr (.inr (.inl ⟨f', h1, by rw [h3, h4]; exact k⟩))
  · obtain ⟨f', h1, h2, _⟩ := h.fx.mem hf
    exact .inr (.inr (.inr (.inl ⟨f', h1, q, by rw [h2]; exact hq, by rw [h.sh.shp]; exact k1, k2⟩)))
  · exact .inr (.inr (.inr (.inr ⟨by rw [h.sh.shp]; exact k1, h.nc x k2, k3.imp (h.sq x) (h.uq x)⟩)))

/-- A new mark is covered. -/
theorem Up.new' {T A : Nat → Prop} {a b : TS V X R} (h : Up T a b) {x : Nat} (hx : NC b x) :
    NC a x ∨ Due A b x ∨ (¬ Br b.shp x ∧ Que b x) := by
  rcases h.new x hx with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl h1
  · refine .inr ?_
    rw [← h.sh.shp] at h1
    by_cases hb : Br b.shp x
    · obtain ⟨s, h3, h4⟩ := hb
      refine .inl (.base (.inr (.inr (.inr (.inr ⟨⟨s, h3, ?_⟩, hx, h2⟩)))))
      have h5 : s.k ≠ .root := fun hk => h1 ⟨s, h3, hk⟩
      revert h4 h5; cases s.k <;> simp [EK.br]
    · exact .inr ⟨hb, .inl h2⟩
  · exact .inr (.inr ⟨by rw [h.sh.shp]; exact h1, h2⟩)

theorem Up.cov {T A H : Nat → Prop} {a b : TS V X R} (h : Up T a b) (c : Cov A H a) : Cov A H b := by
  intro x hH o hx
  rcases h.new' (A := A) hx with h1 | h1
  · rw [h.sh.shp] at o
    rcases c x hH o h1 with h2 | ⟨h2, h3⟩
    · exact .inl (h2.mono h.sh.shp (fun p _ => h.nc p) (fun _ _ hb => .base (h.base hb)) o)
    · exact .inr ⟨by rw [h.sh.shp]; exact h2, h.que h3⟩
  · exact h1

/-- The records of `b` come from those of `a`. -/
theorem Up.back {T : Nat → Prop} {a b : TS V X R} (h : Up T a b) {x : Nat} {r' : Ef V X} (hr : b.effs x = some r') :
    ∃ r, a.effs x = some r ∧ r'.deps = r.deps ∧ r'.ran = r.ran ∧ Rz r r' ∧ r'.shp = r.shp := by
  have h1 := shp_some hr
  rw [h.sh.shp] at h1
  obtain ⟨r, h2, h3⟩ := shp_inv h1
  obtain ⟨q, k1, k2⟩ := h.rec' x r h2
  rw [hr] at k1; cases k1
  exact ⟨r, h2, k2.1, k2.2.1, k2.2.2, h3.symm⟩

/-- An effect without a mark had none before. -/
theorem Up.cl {T : Nat → Prop} {a b : TS V X R} (h : Up T a b) {x : Nat} {r r' : Ef V X} (h1 : a.effs x = some r) (h2 : b.effs x = some r')
    (hc : r'.st = .clean) : r.st = .clean :=
  Classical.byContradiction (fun hn => by obtain ⟨q, k1, k2⟩ := h.nc x ⟨r, h1, hn⟩; rw [h2] at k1; cases k1; exact k2 hc)

/-- [[Status]] of `x` is not `clean`, by a batch or as an exception left it. -/
def NS (st : TS V X R) (x : Nat) : Prop := ∃ r, st.effs x = some r ∧ r.status ≠ .clean

theorem NC.ns {st : TS V X R} {x : Nat} (h : NC st x) : NS st x := by
  obtain ⟨r, h1, h2⟩ := h; exact ⟨r, h1, by rw [status_nc h2]; exact h2⟩

theorem Up.ns {T : Nat → Prop} {a b : TS V X R} (h : Up T a b) {x : Nat} (k : NS a x) : NS b x := by
  obtain ⟨r, h1, h2⟩ := k
  obtain ⟨r', h3, _, _, h4⟩ := h.rec' x r h1
  obtain ⟨q, k1, _, _, _, k5⟩ := h.back h3
  rw [h1] at k1; cases k1
  refine ⟨r', h3, fun hc => ?_⟩
  have hc' := st_clean hc
  have h5 := h.cl h1 h3 hc'
  apply h2; unfold Ef.status at hc ⊢; rw [h5, ← h4.2 hc', ← show r'.k = r.k from congrArg Shp.k k5]
  rw [hc'] at hc; exact hc

theorem Up.val [Inhabited V] [DecidableEq V] [Keep V X] {T : Nat → Prop} {a b : TS V X R} (h : Up T a b) (hd : XM.Frame a.d b.d) (v : ValA a) : ValA b := by
  intro x r' hr' hdd hb hs
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := h.back hr'
  have e1 : r'.dead = r.dead := congrArg Shp.dead h5
  have e2 : r'.k = r.k := congrArg Shp.k h5
  obtain ⟨v1, v2⟩ := v x r h1 (e1 ▸ hdd) (e2 ▸ hb) (by rw [← h.sh.stkE]; exact hs)
  refine ⟨v1.imp (fun k => h3.trans k) h4.1, fun hc => ?_⟩
  rcases v2 (h.cl h1 hr' hc) with k | k
  · exact .inl (h.uq x k)
  · exact .inr (k.of h2 (h4.2 hc) (fun _ _ k => k.frame hd))

/-! ### Which operations are `Up` -/

theorem nc_congr {a b : TS V X R} (h : b.effs = a.effs) {x : Nat} : NC b x ↔ NC a x := by unfold NC; rw [h]

theorem shp_congr {a b : TS V X R} (h : b.effs = a.effs) : b.shp = a.shp := by unfold TS.shp; rw [h]

/-- An operation that changes nothing that `Up` speaks about. -/
theorem up_q {a b : TS V X R} (h1 : b.effs = a.effs) (h2 : b.next = a.next) (h3 : b.fresh = a.fresh) (h4 : b.nfl = a.nfl) (h5 : b.act = a.act)
    (h6 : b.stk.map (fun f => (f.e, f.sact)) = a.stk.map (fun f => (f.e, f.sact))) (h7 : b.frames = a.frames) (h8 : b.coll = a.coll)
    (h9 : b.sched = a.sched) (h10 : b.unproc = a.unproc) (h11 : b.cur = a.cur) (h12 : b.view = a.view) (h13 : b.bn = a.bn) (T : Nat → Prop) : Up T a b := by
  refine ⟨⟨shp_congr h1, h2, h3, h4, h5, h6⟩, .same h7, h8, fun x r h => ⟨r, by rw [h1]; exact h, rfl, rfl, .refl r⟩, fun x => (nc_congr h1).mpr,
    fun x => by rw [h9]; exact id, fun x => by unfold InU; rw [h10]; exact id, fun x hx => .inl ((nc_congr h1).mp hx), fun b => ?_, fun c _ => ?_⟩
  · obtain ⟨u1, u2, u3, u4, u6, u7, u8⟩ := b
    constructor
    · rw [h11, h9, h10]; exact u1
    · rw [h12, h11, h10]; exact u2
    · rw [h7, h11, h12]; exact u3
    · rw [h7, h13]; exact u4
    · rw [h11, h13]; exact u6
    · rw [h10, shp_congr h1]; exact u7
    · rw [h7, shp_congr h1]; exact u8
  · unfold Fq InU; rw [h1, h10]; exact id

theorem ensure_cur (st : TS V X R) : ∃ c, (ensure st).cur = some c := by
  unfold ensure; split
  · rename_i h; exact Option.isSome_iff_exists.mp h
  · exact ⟨_, rfl⟩

theorem ensure_up (st : TS V X R) (T : Nat → Prop) : Up T st (ensure st) := by
  unfold ensure; split
  · exact .refl _ _
  · rename_i hc
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, .same rfl, rfl, fun x r h => ⟨r, h, rfl, rfl, .refl r⟩, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => .inl h, fun b => ?_, fun _ _ h => h⟩
    have hn : st.cur = none := by cases h : st.cur <;> simp_all
    obtain ⟨u1, u2, u3, u4, u6, u7, u8⟩ := b
    refine ⟨fun h => (by cases h), fun _ => (u1 hn).2, fun f hf h => ?_, fun f hf => Nat.lt_succ_of_lt (u4 f hf),
      fun v h => ?_, u7, u8⟩
    · have := u4 f hf; rw [← Option.some.inj h] at this; exact absurd this (Nat.lt_irrefl _)
    · rw [← Option.some.inj h]; exact Nat.lt_succ_self _

theorem upE_shp {e : Nat} {f : Ef V X → Ef V X} (hf : ∀ r, (f r).shp = r.shp) (st : TS V X R) : (upE e f st).shp = st.shp := by
  unfold upE; split
  · rename_i r hr
    funext x; unfold TS.shp; simp only [oset]
    split
    · rename_i h; subst h; rw [hr]; simp [hf]
    · rfl
  · rfl

/-- `upE` with a function that keeps the shape is `Sh`. -/
theorem upE_sh {e : Nat} {f : Ef V X → Ef V X} (hf : ∀ r, (f r).shp = r.shp) (st : TS V X R) : Sh st (upE e f st) := by
  refine ⟨upE_shp hf st, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold upE <;> split <;> rfl

theorem upE_rest (e : Nat) (f : Ef V X → Ef V X) (st : TS V X R) :
    (upE e f st).sched = st.sched ∧ (upE e f st).unproc = st.unproc ∧ (upE e f st).frames = st.frames ∧ (upE e f st).coll = st.coll ∧
      (upE e f st).cur = st.cur ∧ (upE e f st).view = st.view ∧ (upE e f st).bn = st.bn ∧ (upE e f st).d = st.d := by
  unfold upE; split <;> simp

theorem upE_eff (e : Nat) (f : Ef V X → Ef V X) (st : TS V X R) (x : Nat) : (upE e f st).effs x = if x = e then (st.effs e).map f else st.effs x := by
  unfold upE; split
  · rename_i r hr; simp only [oset, hr]; rfl
  · rename_i hr; split
    · rename_i h; subst h; rw [hr]; rfl
    · rfl

theorem raiseTo_nc {s : St} (hs : s ≠ .clean) (r : Ef V X) : (r.raiseTo s).st ≠ .clean := by
  unfold Ef.raiseTo; dsimp only; split
  · simp
  · exact hs

theorem nc_raise {e : Nat} {s : St} (hs : s ≠ .clean) (st : TS V X R) (x : Nat) :
    NC (upE e (Ef.raiseTo s) st) x ↔ NC st x ∨ (x = e ∧ ∃ r, st.effs e = some r) := by
  unfold NC; rw [upE_eff]; split
  · rename_i h; subst h
    cases h : st.effs x with
    | none => simp
    | some r => simp [raiseTo_nc hs r]
  · rename_i h; simp [h]

theorem raise_rec {e : Nat} {s : St} (hs : s ≠ .clean) (st : TS V X R) (x : Nat) (r : Ef V X) (h : st.effs x = some r) :
    ∃ r', (upE e (Ef.raiseTo s) st).effs x = some r' ∧ r'.deps = r.deps ∧ r'.ran = r.ran ∧ Rz r r' := by
  rw [upE_eff]; split
  · rename_i hx; subst hx; rw [h]; exact ⟨r.raiseTo s, rfl, rfl, rfl, fun hd => (status_nc (raiseTo_nc hs r)).trans (by simp [Ef.raiseTo, hd]), fun hc => absurd hc (raiseTo_nc hs r)⟩
  · exact ⟨r, h, rfl, rfl, .refl r⟩

theorem addPair_mem {e : Nat} {p : St} : ∀ {l : List (Nat × St)} {x : Nat}, (∃ s, (x, s) ∈ addPair l e p) ↔ (∃ s, (x, s) ∈ l) ∨ x = e
  | [], x => by simp [addPair]
  | (a, s) :: l, x => by
    unfold addPair; split
    · rename_i h; subst h
      simp only [List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ⟨t, ⟨h1, _⟩ | h1⟩
        · exact .inr h1
        · exact .inl ⟨t, .inr h1⟩
      · rintro (⟨t, ⟨h1, _⟩ | h1⟩ | h1)
        · exact ⟨_, .inl ⟨h1, rfl⟩⟩
        · exact ⟨t, .inr h1⟩
        · exact ⟨_, .inl ⟨h1, rfl⟩⟩
    · have ih := addPair_mem (e := e) (p := p) (l := l) (x := x)
      simp only [List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ⟨t, h1 | h1⟩
        · exact .inl ⟨t, .inl h1⟩
        · rcases ih.mp ⟨t, h1⟩ with ⟨t', h2⟩ | h2
          · exact .inl ⟨t', .inr h2⟩
          · exact .inr h2
      · rintro (⟨t, h1 | h1⟩ | h1)
        · exact ⟨t, .inl h1⟩
        · obtain ⟨t', h2⟩ := ih.mpr (.inl ⟨t, h1⟩); exact ⟨t', .inr h2⟩
        · obtain ⟨t', h2⟩ := ih.mpr (.inr h1); exact ⟨t', .inr h2⟩

theorem addPair_nc {e : Nat} {p : St} {P : Nat → Prop} (hp : p ≠ .clean) (he : P e) :
    ∀ {l : List (Nat × St)}, (∀ x s, (x, s) ∈ l → s ≠ .clean ∧ P x) → ∀ x s, (x, s) ∈ addPair l e p → s ≠ .clean ∧ P x
  | [], _, x, s, h => by simp only [addPair, List.mem_singleton, Prod.mk.injEq] at h; rw [h.1, h.2]; exact ⟨hp, he⟩
  | (a, t) :: l, hl, x, s, h => by
    unfold addPair at h; split at h
    · rcases List.mem_cons.mp h with h | h
      · rename_i ha; cases h; refine ⟨?_, (hl a t (List.mem_cons_self ..)).2⟩; split
        · simp
        · exact hp
      · exact hl x s (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with h | h
      · exact hl x s (by rw [h]; exact List.mem_cons_self ..)
      · exact addPair_nc hp he (fun x s h => hl x s (List.mem_cons_of_mem _ h)) x s h

/-- ScheduleEffect (sec-scheduleeffect) adds a mark; the effect is in a list of the batch afterwards. -/
theorem scheduleE_up {T : Nat → Prop} (e : Nat) (s : St) (st : TS V X R) (hs : s ≠ .clean)
    (hr : NonR st.shp e) (hq : Fq st e → (∀ r, st.effs e = some r → r.k.br = true) ∨ T e) :
    Up T st (scheduleE e s st) ∧ InQ (scheduleE e s st) e := by
  have h1 := ensure_up st T
  obtain ⟨c, hc⟩ := ensure_cur st
  have hr' : NonR (ensure st).shp e := by rw [h1.sh.shp]; exact hr
  have hq' : Fq (ensure st) e → (∀ r, (ensure st).effs e = some r → r.k.br = true) ∨ T e := by
    have : (ensure st).effs = st.effs ∧ (ensure st).unproc = st.unproc := by unfold ensure; split <;> exact ⟨rfl, rfl⟩
    unfold Fq InU at *; rw [this.1, this.2]; exact hq
  suffices h : Up T (ensure st) (scheduleE e s st) ∧ InQ (scheduleE e s st) e from ⟨h1.trans h.1, h.2⟩
  unfold scheduleE
  generalize ensure st = a at hc hr' hq' ⊢
  dsimp only
  split
  · rename_i hv
    have hv : a.view ≠ a.cur := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.2
    generalize hp : (if a.running e then s else St.maybe) = p
    have hpn : p ≠ .clean := by rw [← hp]; split <;> simp [hs]
    refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, .same rfl, rfl, fun x r h => ⟨r, h, rfl, rfl, .refl r⟩, fun _ h => h, fun _ h => h, fun x h => addPair_mem.mpr (.inl h), fun _ h => .inl h, fun b => ?_, fun x hx h => ?_⟩, .inr (addPair_mem.mpr (.inr rfl))⟩
    · obtain ⟨u1, u2, u3, u4, u6, u7, u8⟩ := b
      exact ⟨fun h => (by rw [show a.cur = none from h] at hc; cases hc), fun h => absurd h hv, u3, u4, u6, addPair_nc hpn hr' u7, u8⟩
    · by_cases hxe : x = e
      · subst hxe
        rcases hq' h with hb | hb
        · exact fun r hr hbr => by rw [hb r hr] at hbr; cases hbr
        · exact absurd hb hx
      · exact fun r hr hbr => ⟨(h r hr hbr).1, (h r hr hbr).2.1, fun hu => (addPair_mem.mp hu).elim (h r hr hbr).2.2 hxe⟩
  · generalize hp : (if decide (a.proc ≠ a.cur) && a.ar.isNone then St.maybe else s) = p
    have hpn : p ≠ .clean := by rw [← hp]; split <;> simp [hs]
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, _⟩ := upE_rest e (Ef.raiseTo p) a
    have hsh := upE_sh (e := e) (f := Ef.raiseTo p) (fun _ => rfl) a
    refine ⟨⟨⟨hsh.shp, hsh.next, hsh.fresh, hsh.nfl, hsh.act, hsh.stk⟩, .same r3, r4, raise_rec hpn a, fun x h => (nc_raise hpn a x).mpr (.inl h),
      fun x h => ?_, fun x h => ?_, fun x h => ?_, fun b => ?_, fun x hx h => ?_⟩, .inl ?_⟩
    · exact List.mem_append_left _ h
    · unfold InU; show ∃ s, (x, s) ∈ (upE _ _ a).unproc; rw [r2]; exact h
    · rcases (nc_raise hpn a x).mp h with h | ⟨h, _⟩
      · exact .inl h
      · subst h
        obtain ⟨s0, m1, m2⟩ := hr'
        exact .inr (.inl ⟨fun ⟨s1, n1, n2⟩ => (by rw [m1] at n1; cases n1; exact m2 n2), .inl (List.mem_append_right _ (by simp))⟩)
    · obtain ⟨u1, u2, u3, u4, u6, u7, u8⟩ := b
      constructor
      · intro h; rw [show (upE e (Ef.raiseTo p) a).cur = none from h] at r5; rw [hc] at r5; cases r5
      · show (upE _ _ a).view = (upE _ _ a).cur → (upE _ _ a).unproc = []; rw [r6, r5, r2]; exact u2
      · show ∀ f ∈ (upE _ _ a).frames, (upE _ _ a).cur = some f.b → (upE _ _ a).view = (upE _ _ a).cur; rw [r3, r5, r6]; exact u3
      · show ∀ f ∈ (upE _ _ a).frames, f.b < (upE _ _ a).bn; rw [r3, r7]; exact u4
      · show ∀ v, (upE _ _ a).cur = some v → v < (upE _ _ a).bn; rw [r5, r7]; exact u6
      · show ∀ x s, (x, s) ∈ (upE _ _ a).unproc → s ≠ .clean ∧ NonR (upE _ _ a).shp x; rw [r2, hsh.shp]; exact u7
      · show ∀ f ∈ (upE _ _ a).frames, (∀ x ∈ f.ups, NonR (upE _ _ a).shp x) ∧ ∀ x, x ∈ f.roots ∨ x ∈ f.nested → Rt (upE _ _ a).shp x; rw [r3, hsh.shp]; exact u8
    · by_cases hxe : x = e
      · subst hxe
        rcases hq' h with hb | hb
        · intro r hr hbr
          obtain ⟨q, k1, k2⟩ := shp_inv (hsh.shp ▸ shp_some (st := upE x (Ef.raiseTo p) a) hr)
          have : r.k = q.k := (congrArg Shp.k k2).symm
          rw [this, hb q k1] at hbr; cases hbr
        · exact absurd hb hx
      · intro r hr hbr
        have hr : (upE e (Ef.raiseTo p) a).effs x = some r := hr
        rw [upE_eff, ite_eq_right hxe] at hr
        obtain ⟨k1, k2, k3⟩ := h r hr hbr
        exact ⟨k1, k2, by unfold InU at *; show ¬ ∃ s, (x, s) ∈ (upE _ _ a).unproc; rw [r2]; exact k3⟩
    · exact List.mem_append_right _ (by simp)

/-! ### Branch and root effects have no dependencies -/

/-- While a branch or root effect runs, ActiveReaction is null, so the run records nothing. -/
def ArOk (σ : Nat → Option Shp) : Option Nat → List (Fr V X) → Prop
  | _, [] => True
  | ar, f :: fs => (Br σ f.e → ar = none ∧ f.acc = []) ∧ ArOk σ f.sar fs

structure Dp (st : TS V X R) : Prop where
  bd : ∀ x r, st.effs x = some r → r.k.br = true → r.deps = []
  ar : ArOk st.shp st.ar st.stk

/-- ActiveReaction and what the runs in progress recorded are the same. -/
def Ks (a b : TS V X R) : Prop := b.ar = a.ar ∧ b.stk.map (fun f => (f.e, f.acc, f.sar)) = a.stk.map (fun f => (f.e, f.acc, f.sar))

theorem Ks.refl (a : TS V X R) : Ks a a := ⟨rfl, rfl⟩
theorem Ks.trans {a b c : TS V X R} (h : Ks a b) (k : Ks b c) : Ks a c := ⟨k.1.trans h.1, k.2.trans h.2⟩

theorem arOk_congr {σ : Nat → Option Shp} : ∀ {l l' : List (Fr V X)} {a : Option Nat},
    l'.map (fun f => (f.e, f.acc, f.sar)) = l.map (fun f => (f.e, f.acc, f.sar)) → ArOk σ a l → ArOk σ a l'
  | [], [], _, _, h => h
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | f :: fs, f' :: fs', a, h, k => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    exact ⟨by rw [h1, h2]; exact k.1, by rw [h3]; exact arOk_congr h4 k.2⟩

theorem arOk_none {σ : Nat → Option Shp} : ∀ {l : List (Fr V X)} {a : Option Nat}, ArOk σ a l → ArOk σ none l
  | [], _, h => h
  | _ :: _, _, h => ⟨fun hb => ⟨rfl, (h.1 hb).2⟩, h.2⟩

theorem Up.bd {T : Nat → Prop} {a b : TS V X R} (h : Up T a b) (d : ∀ x r, a.effs x = some r → r.k.br = true → r.deps = []) :
    ∀ x r, b.effs x = some r → r.k.br = true → r.deps = [] := by
  intro x r' hr hb
  obtain ⟨r, h1, h2, _, _, h5⟩ := h.back hr
  rw [h2]; exact d x r h1 (by rw [← show r'.k = r.k from congrArg Shp.k h5]; exact hb)

theorem Up.lt {T : Nat → Prop} {a b : TS V X R} (h : Up T a b) (d : ∀ x r, a.effs x = some r → x < a.next) :
    ∀ x r, b.effs x = some r → x < b.next := by
  intro x r' hr
  obtain ⟨r, h1, _⟩ := h.back hr
  rw [h.sh.next]; exact d x r h1

theorem Up.dp {T : Nat → Prop} {a b : TS V X R} (h : Up T a b) (k : Ks a b) (d : Dp a) : Dp b :=
  ⟨h.bd d.bd, by rw [h.sh.shp, k.1]; exact arOk_congr k.2 d.ar⟩

theorem scheduleE_ks (e : Nat) (s : St) (st : TS V X R) : Ks st (scheduleE e s st) := by
  have h1 : Ks st (ensure st) := by unfold ensure; split <;> exact .refl _
  refine h1.trans ?_
  unfold scheduleE; generalize ensure st = a; dsimp only; split
  · exact .refl _
  · unfold upE; split <;> exact .refl _

theorem markOne_ks (e : Nat) (s : St) (st : TS V X R) : Ks st (markOne e s st) := by
  unfold markOne; split
  · exact .refl _
  · split
    · exact .refl _
    · split
      · unfold upE; split <;> exact .refl _
      · exact scheduleE_ks ..

theorem foldl_ks {α : Type} (f : TS V X R → α → TS V X R) (h : ∀ st x, Ks st (f st x)) : ∀ (l : List α) (st : TS V X R), Ks st (l.foldl f st)
  | [], st => .refl st
  | x :: l, st => (h st x).trans (foldl_ks f h l _)

theorem addW_ks (x : Sig) (st : TS V X R) : Ks st (addW x st) := by
  unfold addW; split
  · split
    · rename_i hs _ _; exact ⟨rfl, by simp [hs]⟩
    · exact .refl _
  · exact .refl _

/-! ### Writes -/

/-- What MarkReactions leaves behind for an effect with an edge: it is running, or it has a mark. -/
def Mkd (st : TS V X R) (x : Nat) : Prop := x ∈ stkE st ∨ NC st x ∨ InU st x

theorem Up.mkd {T : Nat → Prop} {a b : TS V X R} (h : Up T a b) {x : Nat} (k : Mkd a x) : Mkd b x := by
  unfold Mkd; rw [h.sh.stkE]; exact k.imp id (Or.imp (h.nc x) (h.uq x))

/-- `e` has an edge. -/
def Edg (st : TS V X R) (e : Nat) : Prop := ∃ r, st.effs e = some r ∧ r.deps ≠ [] ∧ r.k.br = false

theorem Up.edg {T : Nat → Prop} {a b : TS V X R} (h : Up T a b) {x : Nat} (k : Edg a x) : Edg b x := by
  obtain ⟨r, h1, h2, h3⟩ := k
  obtain ⟨r', k1, k2, _⟩ := h.rec' x r h1
  obtain ⟨q, m1, _, _, _, m5⟩ := h.back k1
  rw [h1] at m1; cases m1
  exact ⟨r', k1, by rw [k2]; exact h2, by rw [show r'.k = r.k from congrArg Shp.k m5]; exact h3⟩

theorem inQ_mkd {st : TS V X R} {x : Nat} (h : InQ st x) (h' : x ∈ st.sched → NC st x) : Mkd st x :=
  h.elim (fun h => .inr (.inl (h' h))) (fun h => .inr (.inr h))

/-- After ScheduleEffect the effect has a mark. -/
theorem scheduleE_nu {e : Nat} {s : St} {st : TS V X R} (hs : s ≠ .clean) (he : ∃ r, st.effs e = some r) :
    NC (scheduleE e s st) e ∨ InU (scheduleE e s st) e := by
  have he : ∃ r, (ensure st).effs e = some r := by unfold ensure; split <;> exact he
  unfold scheduleE; generalize ensure st = a at he ⊢; dsimp only; split
  · exact .inr (addPair_mem.mpr (.inr rfl))
  · refine .inl ((nc_raise ?_ a e).mpr (.inr ⟨rfl, he⟩))
    split <;> simp [hs]

theorem scheduleE_mkd {e : Nat} {s : St} {st : TS V X R} (hs : s ≠ .clean) (he : ∃ r, st.effs e = some r) : Mkd (scheduleE e s st) e :=
  .inr (scheduleE_nu hs he)

theorem markOne_up {T : Nat → Prop} {e : Nat} {s : St} {st : TS V X R} (hs : s ≠ .clean) (he : Edg st e) :
    Up T st (markOne e s st) ∧ Mkd (markOne e s st) e := by
  obtain ⟨r, h1, h2, h3⟩ := he
  have hnr : ¬ ∃ q, st.shp e = some q ∧ q.k = .root := by
    rintro ⟨q, k1, k2⟩
    rw [shp_some h1] at k1; cases k1
    have : r.k = .root := k2
    rw [this] at h3; cases h3
  have hnb : ¬ Br st.shp e := by
    rintro ⟨q, k1, k2⟩
    rw [shp_some h1] at k1; cases k1
    have : r.k.br = true := k2
    rw [this] at h3; cases h3
  unfold markOne; split
  · rename_i h; simp only [Bool.and_eq_true] at h
    exact ⟨.refl _ _, .inl (running_iff.mp h.1)⟩
  · split
    · rename_i h; rw [h1] at h
      exact ⟨.refl _ _, .inr (.inl ⟨r, h1, by have : r.st = .dirty := by simpa using h
                                              rw [this]; simp⟩)⟩
    · split
      · rename_i f fs hc hf
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, _⟩ := upE_rest e (Ef.raiseTo s) st
        have hsh := upE_sh (e := e) (f := Ef.raiseTo s) (fun _ => rfl) st
        have hnc : NC (upE e (Ef.raiseTo s) st) e := (nc_raise hs st e).mpr (.inr ⟨rfl, r, h1⟩)
        refine ⟨⟨⟨hsh.shp, hsh.next, hsh.fresh, hsh.nfl, hsh.act, hsh.stk⟩, ?_, r4, raise_rec hs st, fun x h => (nc_raise hs st x).mpr (.inl h),
          fun x h => (show x ∈ (upE _ _ st).sched by rw [r1]; exact h), fun x h => (show ∃ s, (x, s) ∈ (upE _ _ st).unproc by rw [r2]; exact h),
          fun x h => ?_, fun b => ?_, fun x _ h => ?_⟩, .inr (.inl hnc)⟩
        · unfold Fx; rw [hf]
          exact ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => List.mem_append_left _ h, fun h => by rw [hc] at h; cases h⟩
        · rcases (nc_raise hs st x).mp h with h | ⟨h, _⟩
          · exact .inl h
          · subst h; exact .inr (.inr ⟨hnb, .inr ⟨_, List.mem_cons_self .., .inr (List.mem_append_right _ (by simp))⟩⟩)
        · obtain ⟨u1, u2, u3, u4, u6, u7, u8⟩ := b
          rw [hf] at u3 u4
          constructor
          · show (upE _ _ st).cur = none → (upE _ _ st).sched = [] ∧ (upE _ _ st).unproc = []; rw [r5, r1, r2]; exact u1
          · show (upE _ _ st).view = (upE _ _ st).cur → (upE _ _ st).unproc = []; rw [r6, r5, r2]; exact u2
          · intro q hq; show (upE _ _ st).cur = some q.b → (upE _ _ st).view = (upE _ _ st).cur; rw [r5, r6]
            rcases List.mem_cons.mp hq with hq | hq
            · subst hq; exact u3 f (by simp)
            · exact u3 q (by simp [hq])
          · intro q hq; show q.b < (upE _ _ st).bn; rw [r7]
            rcases List.mem_cons.mp hq with hq | hq
            · subst hq; exact u4 f (by simp)
            · exact u4 q (by simp [hq])
          · show ∀ v, (upE _ _ st).cur = some v → v < (upE _ _ st).bn; rw [r5, r7]; exact u6
          · show ∀ x s, (x, s) ∈ (upE _ _ st).unproc → s ≠ .clean ∧ NonR (upE _ _ st).shp x; rw [r2, hsh.shp]; exact u7
          · intro q hq; show (∀ x ∈ q.ups, NonR (upE _ _ st).shp x) ∧ ∀ x, x ∈ q.roots ∨ x ∈ q.nested → Rt (upE _ _ st).shp x; rw [hsh.shp]
            rw [hf] at u8
            rcases List.mem_cons.mp hq with hq | hq
            · subst hq
              refine ⟨fun x hx => ?_, (u8 f (by simp)).2⟩
              rcases List.mem_append.mp hx with hx | hx
              · exact (u8 f (by simp)).1 x hx
              · rw [List.mem_singleton.mp hx]; exact ⟨_, shp_some h1, fun hk => hnr ⟨_, shp_some h1, hk⟩⟩
            · exact u8 q (by simp [hq])
        · intro r' hr hbr
          have hr : (upE e (Ef.raiseTo s) st).effs x = some r' := hr
          by_cases hxe : x = e
          · subst hxe; exact absurd (h r h1 h3).2.1 h2
          · rw [upE_eff, ite_eq_right hxe] at hr
            obtain ⟨k1, k2, k3⟩ := h r' hr hbr
            exact ⟨k1, k2, by unfold InU at *; show ¬ ∃ s, (x, s) ∈ (upE _ _ st).unproc; rw [r2]; exact k3⟩
      · obtain ⟨u, _⟩ := scheduleE_up (T := T) e s st hs ⟨_, shp_some h1, fun hk => hnr ⟨_, shp_some h1, hk⟩⟩ (fun h => absurd (h r h1 h3).2.1 h2)
        exact ⟨u, scheduleE_mkd hs ⟨r, h1⟩⟩

theorem foldl_up {α : Type} {T : Nat → Prop} (f : TS V X R → α → TS V X R) (P : TS V X R → α → Prop)
    (h1 : ∀ st x, P st x → Up T st (f st x)) (h2 : ∀ a b x, Up T a b → P a x → P b x) :
    ∀ (l : List α) (st : TS V X R), (∀ x ∈ l, P st x) → Up T st (l.foldl f st)
  | [], st, _ => .refl T st
  | y :: l, st, h => by
    have s := h1 st y (h y (by simp))
    exact s.trans (foldl_up f P h1 h2 l _ (fun x hx => h2 _ _ x s (h x (by simp [hx]))))

theorem mem_affected {st : TS V X R} {x : Sig} {p : Nat × St} (h : p ∈ affected st x) :
    p.2 ≠ .clean ∧ ∃ r, st.effs p.1 = some r ∧ r.deps ≠ [] := by
  refine ⟨?_, mem_affected' h⟩
  unfold affected at h; rw [List.mem_filterMap] at h
  obtain ⟨e, _, h⟩ := h
  split at h
  · split at h
    · cases h; dsimp only; split <;> simp
    · cases h
  · cases h

/-- MarkReactions (sec-markreactions) adds marks, and marks every effect with an edge to the signal. -/
theorem markAll_up {T : Nat → Prop} (x : Sig) (st : TS V X R) (hd : ∀ y r, st.effs y = some r → r.k.br = true → r.deps = []) :
    Up T st (markAll x st) ∧ ∀ p ∈ affected st x, Mkd (markAll x st) p.1 := by
  have key : ∀ (l : List (Nat × St)) (a : TS V X R), (∀ p ∈ l, p.2 ≠ .clean ∧ Edg a p.1) →
      Up T a (l.foldl (fun st p => markOne p.1 p.2 st) a) ∧ ∀ p ∈ l, Mkd (l.foldl (fun st p => markOne p.1 p.2 st) a) p.1 := by
    intro l; induction l with
    | nil => exact fun a _ => ⟨.refl _ _, fun p hp => by cases hp⟩
    | cons q l ih =>
      intro a h
      obtain ⟨k1, k2⟩ := markOne_up (T := T) (h q (by simp)).1 (h q (by simp)).2
      obtain ⟨m1, m2⟩ := ih (markOne q.1 q.2 a) (fun p hp => ⟨(h p (by simp [hp])).1, k1.edg (h p (by simp [hp])).2⟩)
      refine ⟨k1.trans m1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with hp | hp
      · subst hp; exact m1.mkd k2
      · exact m2 p hp
  refine key _ st (fun p hp => ?_)
  obtain ⟨h1, r, h2, h3⟩ := mem_affected hp
  refine ⟨h1, r, h2, h3, ?_⟩
  cases hb : r.k.br with
  | false => rfl
  | true => exact absurd (hd _ r h2 hb) h3

theorem addW_up (x : Sig) (st : TS V X R) (T : Nat → Prop) : Up T st (addW x st) := by
  unfold addW; split
  · split
    · rename_i hs _ _
      apply up_q <;> first | rfl | simp [hs]
    · exact .refl _ _
  · exact .refl _ _

theorem d_up (d : DS V X R) (st : TS V X R) (T : Nat → Prop) : Up T st { st with d := d } :=
  by apply up_q <;> rfl

/-- The parts of a state that a write needs and keeps. -/
structure Vl (g : XGraph V X R) [Inhabited V] [DecidableEq V] [Keep V X] (st : TS V X R) : Prop where
  dr : DReach g st.d
  val : ValA st
  dp : Dp st
  lt : ∀ x r, st.effs x = some r → x < st.next

/-- An operation that adds marks, reads or writes: it is `Up`, and it keeps `Vl`. -/
structure UpV (g : XGraph V X R) [Inhabited V] [DecidableEq V] [Keep V X] (T : Nat → Prop) (a b : TS V X R) : Prop where
  up : Up T a b
  vl : Vl g b

section
variable [Inhabited V] [DecidableEq V] [Keep V X] {g : G V X R}

theorem d_eq (st : TS V X R) : (ensure st).d = st.d ∧ (ensure st).effs = st.effs := by unfold ensure; split <;> exact ⟨rfl, rfl⟩

theorem scheduleE_d (e : Nat) (s : St) (st : TS V X R) : (scheduleE e s st).d = st.d := by
  have := (d_eq st).1
  unfold scheduleE; generalize ensure st = a at this ⊢; dsimp only; split
  · exact this
  · show (upE _ _ a).d = _; rw [(upE_rest _ _ a).2.2.2.2.2.2.2]; exact this

theorem markOne_d (e : Nat) (s : St) (st : TS V X R) : (markOne e s st).d = st.d := by
  unfold markOne; split
  · rfl
  · split
    · rfl
    · split
      · exact (upE_rest _ _ st).2.2.2.2.2.2.2
      · exact scheduleE_d ..

theorem foldl_d {α : Type} (f : TS V X R → α → TS V X R) (h : ∀ st x, (f st x).d = st.d) : ∀ (l : List α) (st : TS V X R), (l.foldl f st).d = st.d
  | [], _ => rfl
  | x :: l, st => (foldl_d f h l _).trans (h st x)

theorem addW_d (x : Sig) (st : TS V X R) : (addW x st).d = st.d := by
  unfold addW; split
  · split <;> rfl
  · rfl

/-- A change of the signal `x`, with MarkReactions: every effect whose dependencies are not up to date any more has a
  mark (sec-internalset, sec-assignderived). -/
theorem change_up {T : Nat → Prop} (x : Sig) (d1 d2 : DS V X R) {st : TS V X R} (h : Vl g.x { st with d := d1 }) (hr : DReach g.x d2) (hdeps : d2.deps = d1.deps)
    (hsv : ∀ i, Sig.src i ≠ x → d2.sver i = d1.sver i)
    (hder : ∀ m, Sig.der m ≠ x → d2.dval m = d1.dval m ∧ d2.dver m = d1.dver m ∧ d2.force m = d1.force m) :
    UpV g.x T st (addW x (markAll x { ensure st with d := d2 })) ∧ Ks st (addW x (markAll x { ensure st with d := d2 })) := by
  have u1 : Up T st { ensure st with d := d2 } := (ensure_up st T).trans (d_up d2 _ T)
  have k1 : Ks st { ensure st with d := d2 } := by unfold ensure; split <;> exact ⟨rfl, rfl⟩
  have e1 : ({ ensure st with d := d2 } : TS V X R).effs = st.effs := (d_eq st).2
  have hbd : ∀ y r, ({ ensure st with d := d2 } : TS V X R).effs y = some r → r.k.br = true → r.deps = [] := by rw [e1]; exact h.dp.bd
  have hn : ({ ensure st with d := d2 } : TS V X R).next = st.next := u1.sh.next
  generalize hS : ({ ensure st with d := d2 } : TS V X R) = S at u1 k1 e1 hbd hn ⊢
  have hSd : S.d = d2 := by rw [← hS]
  obtain ⟨u2, m2⟩ := markAll_up (T := T) x S hbd
  have u3 := addW_up x (markAll x S) T
  have k2 : Ks S (markAll x S) := foldl_ks _ (fun st p => markOne_ks _ _ st) _ S
  have hu := (u1.trans u2).trans u3
  have hk := (k1.trans k2).trans (addW_ks x _)
  have hd : (addW x (markAll x S)).d = d2 := by
    rw [addW_d]; unfold markAll; rw [foldl_d _ (fun st p => markOne_d _ _ st)]; exact hSd
  refine ⟨⟨hu, by rw [hd]; exact hr, fun y r' hr' hdd hb hs => ?_, hu.dp hk ⟨h.dp.bd, h.dp.ar⟩, hu.lt h.lt⟩, hk⟩
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := hu.back hr'
  have e3 : r'.dead = r.dead := congrArg Shp.dead h5
  have e4 : r'.k = r.k := congrArg Shp.k h5
  have hs' : y ∉ stkE st := by rw [← hu.sh.stkE]; exact hs
  obtain ⟨v1, v2⟩ := h.val y r h1 (e3 ▸ hdd) (e4 ▸ hb) hs'
  refine ⟨v1.imp (fun k => h3.trans k) h4.1, fun hc => ?_⟩
  by_cases hU : InU (addW x (markAll x S)) y
  · exact .inl hU
  · refine .inr ?_
    have hnc : ¬ NC (addW x (markAll x S)) y := by
      rintro ⟨q, k1, k2⟩; rw [hr'] at k1; cases k1; exact k2 hc
    have hcl : r.st = .clean := hu.cl h1 hr' hc
    rcases v2 hcl with v | v
    · exact absurd (hu.uq y v) hU
    · rw [hd]
      refine v.of h2 (h4.2 hc) (fun l hl v => v.keep x hdeps hsv hder (fun dp hdp => ?_))
      have hdp := hl dp hdp
      cases hq : XM.reachB d1 x dp.sig with
      | false => rfl
      | true =>
        exfalso
        have hy : y < S.next := hn ▸ h.lt y r h1
        have hm : (y, if r.deps.any (fun dp => decide (dp.sig = x)) then St.dirty else St.maybe) ∈ affected S x := by
          unfold affected
          refine List.mem_filterMap.mpr ⟨y, List.mem_range.mpr hy, ?_⟩
          rw [e1, h1]; dsimp only
          have : (!r.dead && r.deps.any (fun dp => XM.reachB S.d x dp.sig)) = true := by
            rw [← e3, hdd, hSd]
            simp only [Bool.not_false, Bool.true_and, List.any_eq_true]
            exact ⟨dp, hdp, by rw [XM.reachB_congr (st := d1) hdeps]; exact hq⟩
          rw [this]; rfl
        rcases u3.mkd (m2 _ hm) with k | k | k
        · exact hs k
        · exact hnc k
        · exact hU k

/-- An `Up` operation that keeps the sources and deriveds, or reads (`XM.Frame`). -/
theorem UpV.of {T : Nat → Prop} {a b : TS V X R} (h : Vl g.x a) (u : Up T a b) (hr : DReach g.x b.d) (hF : XM.Frame a.d b.d) (k : Dp b) : UpV g.x T a b :=
  ⟨u, hr, u.val hF h.val, k, u.lt h.lt⟩

theorem UpV.refl {T : Nat → Prop} {a : TS V X R} (h : Vl g.x a) : UpV g.x T a a := ⟨.refl _ _, h⟩

theorem UpV.trans {T : Nat → Prop} {a b c : TS V X R} (h : UpV g.x T a b) (k : UpV g.x T b c) : UpV g.x T a c := ⟨h.up.trans k.up, k.vl⟩

/-- An `Up` operation with the same sources and deriveds and the same runs. -/
theorem UpV.of' {T : Nat → Prop} {a b : TS V X R} (h : Vl g.x a) (u : Up T a b) (hd : b.d = a.d) (k : Ks a b) : UpV g.x T a b :=
  .of h u (by rw [hd]; exact h.dr) (by rw [hd]; exact XM.Frame.refl _) (u.dp k h.dp)

variable (g)

theorem wr_up {T : Nat → Prop} (i : Nat) (v : V) {st : TS V X R} (h : Vl g.x st) : UpV g.x T st (wr g i v st) ∧ Ks st (wr g i v st) := by
  unfold wr; split
  · exact ⟨.refl h, .refl _⟩
  · obtain ⟨h1, h2, h3⟩ := XM.setS_fields g.mg i v st.d
    exact change_up (.src i) st.d _ h (.set i v h.dr) h1 h2 (fun m _ => h3 m)

theorem wrFold_up {T : Nat → Prop} : ∀ (ws : List (Nat × V)) {st : TS V X R}, Vl g.x st →
    UpV g.x T st (ws.foldl (fun st p => wr g p.1 p.2 st) st) ∧ Ks st (ws.foldl (fun st p => wr g p.1 p.2 st) st)
  | [], _, h => ⟨.refl h, .refl _⟩
  | p :: ws, _, h => by
    obtain ⟨h1, k1⟩ := wr_up (T := T) g p.1 p.2 h
    obtain ⟨h2, k2⟩ := wrFold_up ws h1.vl
    exact ⟨h1.trans h2, k1.trans k2⟩

theorem ar_up (a : Option Nat) (st : TS V X R) (T : Nat → Prop) : Up T st { st with ar := a } := by apply up_q <;> rfl

theorem wrL_up {T : Nat → Prop} (ws : List (Nat × V)) {st : TS V X R} (h : Vl g.x st) : UpV g.x T st (wrL g ws st) ∧ Ks st (wrL g ws st) := by
  have h1 : Vl g.x { st with ar := none } := ⟨h.dr, h.val, ⟨h.dp.bd, arOk_none h.dp.ar⟩, h.lt⟩
  obtain ⟨h2, k2⟩ := wrFold_up (T := T) g ws h1
  have u := ((ar_up none st T).trans h2.up).trans (ar_up st.ar _ T)
  have k : Ks st (wrL g ws st) := ⟨rfl, k2.2⟩
  exact ⟨⟨u, h2.vl.dr, h2.vl.val, u.dp k h.dp, h2.vl.lt⟩, k⟩

variable (hg : g.x.Acyclic)
include hg

theorem get_frame' {d : DS V X R} (hd : DReach g.x d) (s : Sig) : XM.Frame d (XM.get g.x s d).1 := XM.get_frame g.mg hg hd s

theorem asg_up {T : Nat → Prop} (j : Nat) (v : V) {st : TS V X R} (h : Vl g.x st) : UpV g.x T st (asg g j v st) ∧ Ks st (asg g j v st) := by
  have hR1 : DReach g.x (XM.upd g.x j st.d) := DReach.get (.der j) h.dr
  have hF1 : XM.Frame st.d (XM.upd g.x j st.d) := get_frame' g hg h.dr (.der j)
  have hR2 : DReach g.x (XM.assignStep g.x (XM.upd g.x j st.d) j v) := DReach.assign j v h.dr
  have hI1 := (XM.dreach_inv g.x hg hR1).1
  have h1 : UpV g.x T st { st with d := XM.upd g.x j st.d } := .of h (d_up _ _ _) hR1 hF1 ((d_up _ _ T).dp ⟨rfl, rfl⟩ h.dp)
  unfold asg; dsimp only
  rcases XM.assignStep_cases g.mg hg (XM.upd g.x j st.d) j v with e | e
  · have e : XM.assignStep g.x (XM.upd g.x j st.d) j v = XM.upd g.x j st.d := e
    rw [e, ite_eq_left rfl]; exact ⟨h1, rfl, rfl⟩
  · have e : XM.assignStep g.x (XM.upd g.x j st.d) j v = XM.ovr (XM.upd g.x j st.d) j v := e
    rw [e] at hR2 ⊢
    split
    · rename_i heq
      exfalso; simp [XM.ovr] at heq; have := hI1.dverLe j; omega
    · obtain ⟨u, k⟩ := change_up (T := T) (.der j) (XM.upd g.x j st.d) _ (st := { st with d := XM.upd g.x j st.d }) h1.vl hR2 rfl (fun _ _ => rfl) (fun m hm => by
        have : m ≠ j := fun h => hm (by rw [h])
        simp [XM.ovr, fset, this])
      exact ⟨h1.trans u, k⟩

/-- Get (sec-get) in a run: the read is recorded, unless ActiveReaction is null. -/
theorem rd_up {T : Nat → Prop} (b : Bool) (s : Sig) {st : TS V X R} (h : Vl g.x st) (hb : b = true → st.ar.isSome = true) : UpV g.x T st (rd g b s st).1 := by
  have hR := DReach.get (g := g.x) s h.dr
  have hF := get_frame' g hg h.dr s
  have h1 : UpV g.x T st { st with d := (XM.get g.x s st.d).1 } := .of h (d_up _ _ _) hR hF ((d_up _ _ T).dp ⟨rfl, rfl⟩ h.dp)
  unfold rd; dsimp only; split
  · rename_i hbt
    refine h1.trans ?_
    have h2 := h1.vl
    generalize (XM.get g.x s st.d).1.curVer s = ver
    generalize (XM.get g.x s st.d).2 = x
    have har : ({ st with d := (XM.get g.x s st.d).1 } : TS V X R).ar.isSome = true := hb hbt
    generalize ({ st with d := (XM.get g.x s st.d).1 } : TS V X R) = a at h2 har ⊢
    unfold record; split
    · exact .refl h2
    · rename_i f fs hs
      refine .of h2 (by apply up_q <;> first | rfl | simp [hs]) h2.dr (XM.Frame.refl _) ⟨h2.dp.bd, ?_⟩
      have := h2.dp.ar; rw [hs] at this
      refine ⟨fun hbr => ?_, this.2⟩
      rw [(this.1 hbr).1] at har; cases har
  · exact h1

omit hg in
/-- A change of records that keeps shape, [[Status]], edges and [[HasRun]]. -/
theorem up_eff {T : Nat → Prop} {a : TS V X R} (E : Nat → Option (Ef V X)) (h : ∀ x, (E x).map (fun r => (r.shp, r.st, r.left, r.deps, r.ran)) = (a.effs x).map (fun r => (r.shp, r.st, r.left, r.deps, r.ran))) :
    Up T a { a with effs := E } := by
  have hf : ∀ x r, a.effs x = some r → ∃ r', E x = some r' ∧ r'.shp = r.shp ∧ r'.st = r.st ∧ r'.left = r.left ∧ r'.deps = r.deps ∧ r'.ran = r.ran := by
    intro x r hr
    have := h x; rw [hr] at this
    cases hE : E x with
    | none => rw [hE] at this; cases this
    | some r' => rw [hE] at this; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this; exact ⟨r', rfl, this⟩
  have hb : ∀ x r', E x = some r' → ∃ r, a.effs x = some r ∧ r'.shp = r.shp ∧ r'.st = r.st ∧ r'.left = r.left ∧ r'.deps = r.deps ∧ r'.ran = r.ran := by
    intro x r' hr
    have := h x; rw [hr] at this
    cases hE : a.effs x with
    | none => rw [hE] at this; cases this
    | some r => rw [hE] at this; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this; exact ⟨r, rfl, this⟩
  have hsh : ({ a with effs := E } : TS V X R).shp = a.shp := by
    funext x; have := congrArg (Option.map Prod.fst) (h x); simpa [TS.shp, Option.map_map, Function.comp_def] using this
  refine ⟨⟨hsh, rfl, rfl, rfl, rfl, rfl⟩, .same rfl, rfl, fun x r hr => ?_, fun x hx => ?_, fun _ h => h, fun _ h => h, fun x hx => ?_, fun b => ⟨b.1, b.2, b.3, b.4, b.5, by rw [hsh]; exact b.6, by rw [hsh]; exact b.7⟩, fun x _ hq r' hr hbr => ?_⟩
  · obtain ⟨r', h1, h2, h3, h6, h4, h5⟩ := hf x r hr; exact ⟨r', h1, h4, h5, fun hd => by unfold Ef.status at *; rw [h3, h6, show r'.k = r.k from congrArg Shp.k h2]; exact hd, fun _ => h6⟩
  · obtain ⟨r, hr, h1⟩ := hx; obtain ⟨r', h2, _, h3, _⟩ := hf x r hr; exact ⟨r', h2, by rw [h3]; exact h1⟩
  · obtain ⟨r', hr, h1⟩ := hx; obtain ⟨r, h2, _, h3, _⟩ := hb x r' hr; exact .inl ⟨r, h2, by rw [← h3]; exact h1⟩
  · obtain ⟨r, h1, h2, h3, h6, h4, _⟩ := hb x r' hr
    obtain ⟨k1, k2, k3⟩ := hq r h1 (by rw [← show r'.k = r.k from congrArg Shp.k h2]; exact hbr)
    exact ⟨by unfold Ef.status at *; rw [h3, h6, show r'.k = r.k from congrArg Shp.k h2]; exact k1, h4.trans k2, k3⟩

omit hg in
theorem tear_up {T : Nat → Prop} (e : Nat) {st : TS V X R} (h : Vl g.x st) : UpV g.x T st (tear g e st) ∧ Ks st (tear g e st) := by
  unfold tear; split
  · rename_i r hr
    split
    · have u : Up T st (emit (.teardown e) { st with effs := oset st.effs e { r with td := none } }) :=
        (up_eff (oset st.effs e { r with td := none }) (fun x => by
          simp only [oset]; split
          · rename_i hx; subst hx; rw [hr]; rfl
          · rfl)).trans (by apply up_q <;> rfl)
      have h1 : UpV g.x T st _ := .of' h u rfl ⟨rfl, rfl⟩
      rename_i ws _
      obtain ⟨h2, k2⟩ := wrL_up (T := T) g ws h1.vl
      exact ⟨h1.trans h2, k2⟩
    · exact ⟨.refl h, .refl _⟩
  · exact ⟨.refl h, .refl _⟩

end

end SvelteReactivity.Pkg07Reactivity13
