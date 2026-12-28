/-
  Annex D.7 (SvelteSSR), work package 00-front-22: the signals of a whole component, with versions
  (conformance.runtime.client, conformance.profile.hydration).

  The machine of package 00-front-11 computes a derived from the sources each time, and compares arrays by their items.
  Here a signal is a source (`.get s`), the item variable of an `{#each}` without keys (`.memo s (.nth e k)`, a source
  that the block writes) or a derived (`.memo s e`), and every signal has a value and a version of its own:

  * `Sto` are the values, the versions, and the dependencies of the last evaluation of each derived;
  * `ev` evaluates an expression as the document does: a derived is brought up to date when it is read (`bring`:
    sec-updatederived, sec-isdirty, sec-executederived), and only then, so a derived that nobody read between two
    writes has no version for the value in between;
  * an array has an identity (`V.id`): the version with which a signal first held it.

  `ev_ok` and `bring_ok`: after an evaluation the result is what the expression reads in the new state (`pv`), and
  every derived that it read is up to date (`Fresh`). `Step`: what an operation that writes the signals `ws` cannot
  change: whatever is up to date and does not depend on `ws` (`Reach`) stays as it is.
-/
import SvelteSSR.Pkg00Front19Writes

namespace SvelteSSR.Pkg00Front22

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11

set_option autoImplicit false

/-! ## Values with identities -/

/-- A value. An array that a signal holds has an identity; one that an expression has just made has none, and is no
    other array (IsStrictlyEqual, ECMA-262). -/
structure V where
  v : Val
  id : Option Nat := none
deriving DecidableEq, Repr, Inhabited

/-- The value is an array. -/
def _root_.SvelteSSR.Pkg00Front11.Val.isArr : Val → Bool
  | .list _ => true
  | _ => false

/-- `===`: arrays are equal only to themselves. -/
def V.same (a b : V) : Bool := decide (a.v = b.v) && (!a.v.isArr || (a.id.isSome && decide (a.id = b.id)))

/-- The value as a signal holds it from the version `n` on. -/
def V.named (n : Nat) (x : V) : V := if x.v.isArr && x.id.isNone then ⟨x.v, some n⟩ else x

/-- The largest number of a list. -/
def newest (ns : List Nat) : Nat := ns.foldr Nat.max 0

/-- `Un.app` on values with identities: two arrays have different keys. An array that the expression has just made is another
    one after each run; its key has the newest version `m` of what the run read, because the expression runs again only when
    a signal that it read has a new version, which is larger than all versions before. -/
def unV : Un → Nat → V → V
  | .key, m, x => ⟨.list [match x.v with
      | .list xs => (Val.list ((match x.id with | some n => 2 * n + 1 | none => 2 * m) :: xs)).code
      | v => v.code], none⟩
  | f, _, x => ⟨f.app x.v, none⟩

/-! ## The store -/

/-- Dependencies (sec-reactivity-reactions, [[Deps]]): signals with the versions that were read. -/
abbrev Deps := List (CE × Nat)

/-- The name of a block: its place, and WriteVersion when it was created. -/
abbrev BName := Path × Nat

/-- A reaction in a [[Reactions]] list (sec-reactivity-sources): a block effect, another effect (the place of its node, WriteVersion
    when the branch or instance around it was created, and its number in the node), or a derived. -/
inductive Rn where
  | blk (n : BName)
  | eff (L : Path) (born j : Nat)
  | der (c : CE)
deriving DecidableEq, Repr

/-- The signals: their values and versions, the dependencies of the last evaluation of each derived (none if it has
    not run), WriteVersion (sec-newversion), and the [[Reactions]] of all signals in one list, each pair a signal and a reaction, in
    the order in which they were appended (`Sto.rs`). -/
structure Sto where
  val : CE → V
  ver : CE → Nat
  dd : CE → Option Deps
  now : Nat
  ed : List (CE × Rn)

/-- No signal has a value. -/
def Sto.empty : Sto := ⟨fun _ => ⟨.undef, none⟩, fun _ => 0, fun _ => none, 0, []⟩

/-- The signal is a source: a `$state` variable, or the item variable of an `{#each}` without keys. -/
def isSrc : CE → Bool
  | .get _ => true
  | .memo _ (.nth _ _) => true
  | _ => false

/-- A new value and a new version of a signal (sec-internalset step 5). -/
def Sto.put (S : Sto) (c : CE) (x : V) : Sto :=
  { S with val := fun y => if y = c then x.named (S.now + 1) else S.val y,
           ver := fun y => if y = c then S.now + 1 else S.ver y, now := S.now + 1 }

/-- InternalSet (sec-internalset): the same value is no change. The last component are the signals that got a
    new version. -/
def Sto.set (S : Sto) (c : CE) (x : V) : Sto × List CE :=
  if (S.val c).same x then (S, []) else (S.put c x, [c])

/-- SetDerivedValue (sec-setderivedvalue) with CommitDependencies: a derived that gives the same value keeps its
    version. -/
def commit (c : CE) (r : Sto × V × Deps) : Sto :=
  let S := r.1
  let S' := if (S.dd c).isSome && (S.val c).same r.2.1 then S else S.put c r.2.1
  { S' with dd := fun y => if y = c then some r.2.2 else S.dd y }

/-! ## The lists of reactions -/

/-- [[Reactions]] of a signal (sec-reactivity-sources). -/
def Sto.rs (S : Sto) (c : CE) : List Rn := S.ed.filterMap fun e => if e.1 = c then some e.2 else none

/-- For each derived in an expression the pairs that Reconnect appends (sec-reconnect): the derived to the list of each signal that
    its last evaluation read, and after each derived among these signals the pairs of that one. -/
def conT (S : Sto) : CE → List (CE × List (CE × Rn))
  | .lit _ | .get _ => []
  | .memo s e => if isSrc (.memo s e) then [] else
    let T := conT S e
    (.memo s e, ((S.dd (.memo s e)).getD []).flatMap fun d => (d.1, .der (.memo s e)) :: (List.lookup d.1 T).getD []) :: T
  | .prop e | .nth e _ | .un _ e => conT S e
  | .add a b | .cat a b | .eq a b => conT S a ++ conT S b
  | .cond c a b => conT S c ++ conT S a ++ conT S b

/-- How many deriveds are around the innermost part of an expression. -/
def _root_.SvelteSSR.Pkg00Front11.CE.depth : CE → Nat
  | .lit _ | .get _ => 0
  | .memo _ e => e.depth + 1
  | .prop e | .nth e _ | .un _ e => e.depth
  | .add a b | .cat a b | .eq a b => max a.depth b.depth
  | .cond c a b => max c.depth (max a.depth b.depth)

/-- The depth of the deepest derived in the lists of reactions. -/
def Sto.top (S : Sto) : Nat := newest (S.ed.map fun e => match e.2 with | .der d => d.depth | _ => 0)

/-- The block effects that MarkReactions of a signal appends to EagerBlocks, in order (sec-markreactions): it goes through the
    [[Reactions]] in order, and for a derived through those of the derived. The first argument bounds the deriveds on the way. -/
def Sto.walk (S : Sto) : Nat → CE → List BName
  | 0, _ => []
  | n + 1, c => (S.rs c).flatMap fun
    | .blk b => [b]
    | .eff _ _ _ => []
    | .der d => S.walk n d

/-- `Sto.walk` for the writes `ws` of a user effect, one after the other. -/
def Sto.eager (S : Sto) (ws : List CE) : List BName := ws.flatMap (S.walk (S.top + 1))

/-! ## Evaluation -/

/-- The operation that brings each derived of an expression up to date. -/
abbrev Tbl := List (CE × (Sto → Sto))

/-- The operation for a signal. -/
def Tbl.op (T : Tbl) (c : CE) : Sto → Sto := (List.lookup c T).getD id

/-- The evaluation of an expression: the state, the value and the dependencies (sec-get, sec-adddependency). -/
def ev (T : Tbl) : CE → Sto → Sto × V × Deps
  | .lit v, S => (S, ⟨v, none⟩, [])
  | .get s, S => (S, S.val (.get s), [(.get s, S.ver (.get s))])
  | .memo s e, S => let S' := T.op (.memo s e) S; (S', S'.val (.memo s e), [(.memo s e, S'.ver (.memo s e))])
  | .prop e, S => ev T e S
  | .nth e i, S => let r := ev T e S; (r.1, ⟨r.2.1.v.nth i, none⟩, r.2.2)
  | .un f e, S => let r := ev T e S; (r.1, unV f (newest (r.2.2.map (·.2))) r.2.1, r.2.2)
  | .add a b, S => let r := ev T a S; let q := ev T b r.1; (q.1, ⟨r.2.1.v.add q.2.1.v, none⟩, r.2.2 ++ q.2.2)
  | .cat a b, S => let r := ev T a S; let q := ev T b r.1; (q.1, ⟨.str (r.2.1.v.text ++ q.2.1.v.text), none⟩, r.2.2 ++ q.2.2)
  | .eq a b, S => let r := ev T a S; let q := ev T b r.1; (q.1, ⟨.bool (r.2.1.same q.2.1), none⟩, r.2.2 ++ q.2.2)
  | .cond c a b, S =>
    let r := ev T c S
    let q := if r.2.1.v.truthy then ev T a r.1 else ev T b r.1
    (q.1, q.2.1, r.2.2 ++ q.2.2)

/-- Step 4 of IsDirty (sec-isdirty): the dependencies in order, each derived brought up to date, until one has another
    version (`true`). -/
def chk (T : Tbl) : Deps → Sto → Sto × Bool
  | [], S => (S, false)
  | d :: ds, S =>
    let S' := T.op d.1 S
    if S'.ver d.1 = d.2 then chk T ds S' else (S', true)

/-- UpdateDerived (sec-updatederived) for the derived `c` with the expression `e`. -/
def bring (T : Tbl) (c e : CE) (S : Sto) : Sto :=
  let r := match S.dd c with
    | none => (S, true)
    | some ds => chk T ds S
  if r.2 then commit c (ev T e r.1) else r.1

/-- The operations for the deriveds in an expression, also those inside other deriveds. -/
def subs : CE → Tbl
  | .lit _ | .get _ => []
  | .memo s e => if isSrc (.memo s e) then [] else (.memo s e, bring (subs e) (.memo s e) e) :: subs e
  | .prop e | .nth e _ | .un _ e => subs e
  | .add a b | .cat a b | .eq a b => subs a ++ subs b
  | .cond c a b => subs c ++ subs a ++ subs b

/-- The value and the dependencies of an expression, evaluated by an effect or a handler. -/
def run (e : CE) (S : Sto) : Sto × V × Deps := ev (subs e) e S

/-! ## What a write reaches -/

/-- For each derived in an expression whether MarkReactions of a change of `ws` reaches it (sec-markreactions). -/
def hitT (S : Sto) (ws : List CE) : CE → List (CE × Bool)
  | .lit _ | .get _ => []
  | .memo s e => if isSrc (.memo s e) then [] else
    let T := hitT S ws e
    (.memo s e, ((S.dd (.memo s e)).getD []).any fun d => ws.contains d.1 || (List.lookup d.1 T).getD false) :: T
  | .prop e | .nth e _ | .un _ e => hitT S ws e
  | .add a b | .cat a b | .eq a b => hitT S ws a ++ hitT S ws b
  | .cond c a b => hitT S ws c ++ hitT S ws a ++ hitT S ws b

/-! ## The reading of a state -/

mutual
/-- What an expression reads in a state in which the deriveds that it reads are up to date. -/
def pv (S : Sto) : CE → V
  | .lit v => ⟨v, none⟩
  | .get s => S.val (.get s)
  | .memo s e => S.val (.memo s e)
  | .prop e => pv S e
  | .nth e i => ⟨(pv S e).v.nth i, none⟩
  | .un f e => unV f (newest ((sigs S e).map S.ver)) (pv S e)
  | .add a b => ⟨(pv S a).v.add (pv S b).v, none⟩
  | .cat a b => ⟨.str ((pv S a).v.text ++ (pv S b).v.text), none⟩
  | .eq a b => ⟨.bool ((pv S a).same (pv S b)), none⟩
  | .cond c a b => if (pv S c).v.truthy then pv S a else pv S b

/-- The signals that it reads. -/
def sigs (S : Sto) : CE → List CE
  | .lit _ => []
  | .get s => [.get s]
  | .memo s e => [.memo s e]
  | .prop e | .nth e _ | .un _ e => sigs S e
  | .add a b | .cat a b | .eq a b => sigs S a ++ sigs S b
  | .cond c a b => sigs S c ++ if (pv S c).v.truthy then sigs S a else sigs S b
end

/-- The deriveds in an expression, also those inside other deriveds. -/
def memos : CE → List CE
  | .lit _ | .get _ => []
  | .memo s e => if isSrc (.memo s e) then [] else .memo s e :: memos e
  | .prop e | .nth e _ | .un _ e => memos e
  | .add a b | .cat a b | .eq a b => memos a ++ memos b
  | .cond c a b => memos c ++ memos a ++ memos b

/-- The expression of a derived. -/
def body : CE → CE
  | .memo _ e => e
  | e => e

theorem pv_congr {S S' : Sto} : ∀ {e : CE}, (∀ c ∈ sigs S e, S'.ver c = S.ver c ∧ S'.val c = S.val c) → pv S' e = pv S e ∧ sigs S' e = sigs S e
  | .lit _, _ => ⟨rfl, rfl⟩
  | .get _, h => ⟨(h _ (by simp [sigs])).2, rfl⟩
  | .memo _ _, h => ⟨(h _ (by simp [sigs])).2, rfl⟩
  | .prop e, h => pv_congr (e := e) h
  | .nth e _, h => by have := pv_congr (e := e) h; simp [pv, sigs, this.1, this.2]
  | .un _ e, h => by
    have := pv_congr (e := e) h
    have hm : (sigs S e).map S'.ver = (sigs S e).map S.ver := List.map_congr_left fun c hc => (h c (by simpa [sigs] using hc)).1
    simp [pv, sigs, this.1, this.2, hm]
  | .add a b, h | .cat a b, h | .eq a b, h => by
    simp only [sigs, List.mem_append] at h
    have h1 := pv_congr (e := a) fun c hc => h c (.inl hc)
    have h2 := pv_congr (e := b) fun c hc => h c (.inr hc)
    simp [pv, sigs, h1, h2]
  | .cond c a b, h => by
    simp only [sigs, List.mem_append] at h
    have h1 := pv_congr (e := c) fun c hc => h c (.inl hc)
    simp only [pv, sigs, h1.1, h1.2]
    split
    · rename_i ht
      have h2 := pv_congr (e := a) fun c hc => h c (.inr (by simpa [ht] using hc))
      simp [h2]
    · rename_i ht
      have h2 := pv_congr (e := b) fun c hc => h c (.inr (by simpa [ht] using hc))
      simp [h2]

theorem memos_size : ∀ {e c : CE}, c ∈ memos e → sizeOf c ≤ sizeOf e ∧ isSrc c = false
  | .lit _, _, h | .get _, _, h => by simp [memos] at h
  | .memo s e, c, h => by
    simp only [memos] at h
    split at h
    · cases h
    · rename_i hs
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨Nat.le_refl _, by simpa using hs⟩
      · have := memos_size h; exact ⟨by simp; omega, this.2⟩
  | .prop e, c, h | .nth e _, c, h | .un _ e, c, h => by
    have := memos_size (e := e) h; exact ⟨by simp; omega, this.2⟩
  | .add a b, c, h | .cat a b, c, h | .eq a b, c, h => by
    simp only [memos, List.mem_append] at h
    rcases h with h | h
    · have := memos_size h; exact ⟨by simp; omega, this.2⟩
    · have := memos_size h; exact ⟨by simp; omega, this.2⟩
  | .cond c' a b, c, h => by
    simp only [memos, List.mem_append] at h
    rcases h with (h | h) | h
    · have := memos_size h; exact ⟨by simp; omega, this.2⟩
    · have := memos_size h; exact ⟨by simp; omega, this.2⟩
    · have := memos_size h; exact ⟨by simp; omega, this.2⟩

/-- A signal that an expression reads is a source or one of its deriveds. -/
def Known (e : CE) (c : CE) : Prop := isSrc c = true ∨ c ∈ memos e

/-! ## Up to date -/

/-- The signal is up to date (sec-isdirty): a source, or a derived that has run and whose dependencies are up to
    date and have the versions that it read. -/
inductive Fresh (S : Sto) : CE → Prop
  | src {c : CE} : isSrc c = true → Fresh S c
  | der {c : CE} {ds : Deps} : isSrc c = false → S.dd c = some ds → (∀ d ∈ ds, S.ver d.1 = d.2) → (∀ d ∈ ds, Fresh S d.1) →
      Fresh S c

/-- A change of `w` invalidates `c` (sec-markreactions): they are the same, or `c` is a derived whose last evaluation
    read a signal that it invalidates. -/
inductive Reach (S : Sto) (w : CE) : CE → Prop
  | self : Reach S w w
  | der {c : CE} {ds : Deps} {d : CE × Nat} : isSrc c = false → S.dd c = some ds → d ∈ ds → Reach S w d.1 → Reach S w c

/-- A change of one of `ws` invalidates `c`. -/
def Hit (S : Sto) (ws : List CE) (c : CE) : Prop := ∃ w ∈ ws, Reach S w c

/-- What is true of the last evaluation of the expression `e` with the dependencies `ds`: it read `ds`; and if none of
    them has a new version, a new evaluation would read the same signals and give a value with `P`. -/
structure Hist (S : Sto) (ds : Deps) (e : CE) (P : V → Prop) : Prop where
  le : ∀ d ∈ ds, d.2 ≤ S.ver d.1
  known : ∀ d ∈ ds, Known e d.1
  now : (∀ d ∈ ds, S.ver d.1 = d.2) → (∀ c ∈ sigs S e, ∃ n, (c, n) ∈ ds) ∧ P (pv S e)

/-- The state is one that the operations make: no version is from the future, and each derived has the value of its last
    evaluation. -/
structure Wf (S : Sto) : Prop where
  le : ∀ c, S.ver c ≤ S.now
  der : ∀ c ds, S.dd c = some ds → isSrc c = false ∧ Hist S ds (body c) fun x => (S.val c).v = x.v ∧
    (x.v.isArr = true → x.id = none ∨ (S.val c).id = x.id)

/-- Later states: versions grow, and a version stands for one value. -/
structure Grow (S S' : Sto) : Prop where
  ver : ∀ c, S.ver c ≤ S'.ver c
  val : ∀ c, S'.ver c = S.ver c → S'.val c = S.val c
  now : S.now ≤ S'.now

theorem Grow.refl (S : Sto) : Grow S S := ⟨fun _ => Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _⟩

theorem Grow.trans {S S1 S2 : Sto} (h : Grow S S1) (k : Grow S1 S2) : Grow S S2 :=
  ⟨fun c => Nat.le_trans (h.ver c) (k.ver c), fun c e => by
    have a := h.ver c
    have b := k.ver c
    rw [k.val c (by omega), h.val c (by omega)], Nat.le_trans h.now k.now⟩

theorem Hist.grow {S S' : Sto} {ds : Deps} {e : CE} {P : V → Prop} (h : Hist S ds e P) (g : Grow S S') : Hist S' ds e P := by
  refine ⟨fun d hd => Nat.le_trans (h.le d hd) (g.ver _), h.known, fun hv => ?_⟩
  have hv' : ∀ d ∈ ds, S.ver d.1 = d.2 := fun d hd => by
    have := h.le d hd; have := g.ver d.1; have := hv d hd; omega
  obtain ⟨h1, h2⟩ := h.now hv'
  have := pv_congr (S := S) (S' := S') (e := e) fun c hc => by
    obtain ⟨n, hn⟩ := h1 c hc
    exact have e := (hv _ hn).trans (hv' _ hn).symm; ⟨e, g.val c e⟩
  rw [this.1, this.2]
  exact ⟨h1, h2⟩

/-- An operation that writes the signals `ws` and evaluates deriveds: what is up to date and not reached by `ws` stays
    as it is. -/
structure Step (ws : List CE) (S S' : Sto) : Prop where
  grow : Grow S S'
  keep : ∀ c, Fresh S c → ¬ Hit S ws c → S'.ver c = S.ver c ∧ (isSrc c = false → S'.dd c = S.dd c) ∧ Fresh S' c
  wf : Wf S → Wf S'

theorem Step.refl (S : Sto) : Step [] S S := ⟨.refl S, fun _ h _ => ⟨rfl, fun _ => rfl, h⟩, id⟩

theorem Step.more {ws ws' : List CE} {S S' : Sto} (h : Step ws S S') (hs : ∀ w ∈ ws, w ∈ ws') : Step ws' S S' :=
  ⟨h.grow, fun c hf hn => h.keep c hf fun ⟨w, hw, hr⟩ => hn ⟨w, hs w hw, hr⟩, h.wf⟩

theorem Fresh.deps {S : Sto} {c : CE} {ds : Deps} (h : Fresh S c) (hs : isSrc c = false) (hd : S.dd c = some ds) :
    ∀ d ∈ ds, S.ver d.1 = d.2 ∧ Fresh S d.1 := by
  cases h with
  | src h => rw [hs] at h; cases h
  | der _ h1 h2 h3 => rw [hd] at h1; cases h1; exact fun d hd => ⟨h2 d hd, h3 d hd⟩

/-- What reaches an untouched signal after the operation reached it before. -/
theorem Step.reach {ws : List CE} {S S' : Sto} (h : Step ws S S') {w : CE} : ∀ {c : CE}, Reach S' w c → Fresh S c →
    ¬ Hit S ws c → Reach S w c := by
  intro c hr
  induction hr with
  | self => exact fun _ _ => .self
  | der hs hd hm _ ih =>
    intro hf hn
    rw [(h.keep _ hf hn).2.1 hs] at hd
    exact .der hs hd hm (ih (hf.deps hs hd _ hm).2 fun ⟨w', hw', hr'⟩ => hn ⟨w', hw', .der hs hd hm hr'⟩)

theorem Step.trans {w1 w2 : List CE} {S S1 S2 : Sto} (h : Step w1 S S1) (k : Step w2 S1 S2) : Step (w1 ++ w2) S S2 := by
  refine ⟨h.grow.trans k.grow, fun c hf hn => ?_, fun hw => k.wf (h.wf hw)⟩
  have hn1 : ¬ Hit S w1 c := fun ⟨w, hw, hr⟩ => hn ⟨w, List.mem_append_left _ hw, hr⟩
  obtain ⟨a1, a2, a3⟩ := h.keep c hf hn1
  have hn2 : ¬ Hit S1 w2 c := fun ⟨w, hw, hr⟩ => hn ⟨w, List.mem_append_right _ hw, h.reach hr hf hn1⟩
  obtain ⟨b1, b2, b3⟩ := k.keep c a3 hn2
  exact ⟨b1.trans a1, fun hs => (b2 hs).trans (a2 hs), b3⟩

theorem Step.then {S S1 S2 : Sto} (h : Step [] S S1) (k : Step [] S1 S2) : Step [] S S2 := h.trans k

theorem no_hit (S : Sto) (c : CE) : ¬ Hit S [] c := fun ⟨_, h, _⟩ => by cases h

/-- An evaluation keeps what is up to date. -/
theorem Step.same {S S' : Sto} (h : Step [] S S') {c : CE} (hf : Fresh S c) :
    S'.ver c = S.ver c ∧ S'.val c = S.val c ∧ Fresh S' c := by
  obtain ⟨h1, _, h3⟩ := h.keep c hf (no_hit S c)
  exact ⟨h1, h.grow.val c h1, h3⟩

/-! ## Writes -/

theorem named_v (n : Nat) (x : V) : (x.named n).v = x.v := by unfold V.named; split <;> rfl

theorem named_id (n : Nat) (x : V) : x.v.isArr = true → x.id = none ∨ (x.named n).id = x.id := by
  intro h
  cases hi : x.id with
  | none => exact .inl rfl
  | some i => right; simp [V.named, h, hi]

theorem put_grow {S : Sto} (hw : ∀ c, S.ver c ≤ S.now) (c : CE) (x : V) : Grow S (S.put c x) := by
  refine ⟨fun y => ?_, fun y h => ?_, Nat.le_succ _⟩
  · have := hw y; simp only [Sto.put]; split <;> omega
  · have := hw y
    simp only [Sto.put] at h ⊢
    split at h
    · omega
    · rename_i hy; simp [hy]

/-- A write of a source changes only what depends on it. -/
theorem put_step {S : Sto} {c : CE} (hc : isSrc c = true) (x : V) (hw : Wf S) : Step [c] S (S.put c x) := by
  have hg := put_grow hw.le c x
  refine ⟨hg, fun y hf => ?_, fun _ => ⟨fun y => ?_, fun y ds hd => ?_⟩⟩
  · induction hf with
    | @src y hs =>
      intro hn
      have hy : y ≠ c := fun e => hn ⟨c, List.mem_singleton_self _, e ▸ .self⟩
      exact ⟨by simp [Sto.put, hy], fun _ => rfl, .src hs⟩
    | @der y ds hs hd h1 h2 ih =>
      intro hn
      have hy : y ≠ c := by rintro rfl; rw [hs] at hc; cases hc
      have hn' : ∀ d ∈ ds, ¬ Hit S [c] d.1 := fun d hm ⟨w, hw, hr⟩ => hn ⟨w, hw, .der hs hd hm hr⟩
      refine ⟨by simp [Sto.put, hy], fun _ => rfl, .der hs hd (fun d hm => ?_) fun d hm => (ih d hm (hn' d hm)).2.2⟩
      exact (ih d hm (hn' d hm)).1.trans (h1 d hm)
  · have := hw.le y; simp only [Sto.put]; split <;> omega
  · have hd' : S.dd y = some ds := hd
    obtain ⟨h1, h2⟩ := hw.der y ds hd'
    have hy : y ≠ c := by rintro rfl; rw [h1] at hc; cases hc
    refine ⟨h1, ?_⟩
    have : (S.put c x).val y = S.val y := by simp [Sto.put, hy]
    rw [this]
    exact h2.grow hg

theorem set_step {S : Sto} {c : CE} (hc : isSrc c = true) (x : V) (hw : Wf S) : Step (S.set c x).2 S (S.set c x).1 := by
  unfold Sto.set
  split
  · exact .refl S
  · exact put_step hc x hw

/-! ## Evaluation keeps the state consistent -/

/-- What the operation of a table does: it brings `c` up to date, and evaluates no derived that is larger. -/
def OpOk (c : CE) (f : Sto → Sto) : Prop :=
  ∀ S, Wf S → Step [] S (f S) ∧ Fresh (f S) c ∧ ∀ y, sizeOf c < sizeOf y → (f S).dd y = S.dd y

/-- Every operation of the table brings its signal up to date, and the table has the deriveds of `e`. -/
structure TblOk (T : Tbl) (e : CE) : Prop where
  ok : ∀ p ∈ T, OpOk p.1 p.2
  has : ∀ c ∈ memos e, ∃ f, List.lookup c T = some f
  src : ∀ c, isSrc c = true → List.lookup c T = none

theorem lookup_mem {β : Type} {T : List (CE × β)} {c : CE} {f : β} (h : List.lookup c T = some f) : (c, f) ∈ T := by
  induction T with
  | nil => cases h
  | cons p T ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at h
    split at h
    · rename_i hc
      have : c = a := by simpa using hc
      cases h; subst this; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem TblOk.op {T : Tbl} {e : CE} (h : TblOk T e) {c : CE} (hc : Known e c) {S : Sto} (hw : Wf S) :
    Step [] S (T.op c S) ∧ Fresh (T.op c S) c ∧ ∀ y, sizeOf e < sizeOf y → (T.op c S).dd y = S.dd y := by
  unfold Tbl.op
  cases hl : List.lookup c T with
  | some f =>
    obtain ⟨h1, h2, h3⟩ := h.ok _ (lookup_mem hl) S hw
    rcases hc with hc | hc
    · refine ⟨h1, h2, fun y hy => ?_⟩
      exact absurd (h.src c hc) (by rw [hl]; simp)
    · exact ⟨h1, h2, fun y hy => h3 y (Nat.lt_of_le_of_lt (memos_size hc).1 hy)⟩
  | none =>
    rcases hc with hc | hc
    · exact ⟨.refl S, .src hc, fun _ _ => rfl⟩
    · obtain ⟨f, hf⟩ := h.has c hc; rw [hl] at hf; cases hf

theorem TblOk.sub {T : Tbl} {e e' : CE} (h : TblOk T e) (hs : ∀ c ∈ memos e', c ∈ memos e) : TblOk T e' :=
  ⟨h.ok, fun c hc => h.has c (hs c hc), h.src⟩

/-- The dependencies are up to date. -/
def Held (S : Sto) (ds : Deps) : Prop := ∀ d ∈ ds, S.ver d.1 = d.2 ∧ Fresh S d.1

theorem Held.step {S S' : Sto} {ds : Deps} (h : Held S ds) (k : Step [] S S') : Held S' ds := fun d hd => by
  obtain ⟨h1, h2⟩ := h d hd
  obtain ⟨g1, -, g3⟩ := k.same h2
  exact ⟨g1.trans h1, g3⟩

theorem Held.append {S : Sto} {ds ds' : Deps} (h : Held S ds) (h' : Held S ds') : Held S (ds ++ ds') := fun d hd => by
  rcases List.mem_append.mp hd with hd | hd
  · exact h d hd
  · exact h' d hd

/-- What an evaluation gives. -/
structure EvOk (e : CE) (S : Sto) (r : Sto × V × Deps) : Prop where
  step : Step [] S r.1
  held : Held r.1 r.2.2
  known : ∀ d ∈ r.2.2, Known e d.1
  sigs : ∀ c ∈ sigs r.1 e, ∃ n, (c, n) ∈ r.2.2
  val : pv r.1 e = r.2.1
  small : ∀ y, sizeOf e < sizeOf y → r.1.dd y = S.dd y
  all : Pkg00Front22.sigs r.1 e = r.2.2.map (·.1)

theorem EvOk.move {e : CE} {S S1 : Sto} {r : Sto × V × Deps} (h : EvOk e S r) (k : Step [] r.1 S1) :
    pv S1 e = r.2.1 ∧ Pkg00Front22.sigs S1 e = Pkg00Front22.sigs r.1 e := by
  have := pv_congr (S := r.1) (S' := S1) (e := e) fun c hc => by
    obtain ⟨n, hn⟩ := h.sigs c hc
    exact have e := k.same (h.held _ hn).2; ⟨e.1, e.2.1⟩
  exact ⟨this.1.trans h.val, this.2⟩

theorem Known.sub {e e' c : CE} (h : Known e' c) (hs : ∀ c ∈ memos e', c ∈ memos e) : Known e c := h.imp id (hs c)

/-- **An evaluation gives the value of the expression** (sec-get, sec-updatereaction): the value is what the
    expression reads in the new state, in which every derived that it read is up to date. -/
theorem ev_ok : ∀ {e : CE} {T : Tbl} {S : Sto}, TblOk T e → Wf S → EvOk e S (ev T e S)
  | .lit _, _, S, _, _ => ⟨.refl S, by simp [ev, Held], by simp [ev], by simp [sigs], rfl, fun _ _ => rfl, rfl⟩
  | .get s, _, S, _, _ => ⟨.refl S, by simp [ev, Held]; exact .src rfl, by simp [ev]; exact .inl rfl, by simp [sigs, ev], rfl, fun _ _ => rfl, rfl⟩
  | .memo s e, T, S, ht, hw => by
    have hk : Known (.memo s e) (.memo s e) := by
      by_cases h : isSrc (.memo s e) = true
      · exact .inl h
      · right; simp [memos, h]
    obtain ⟨h1, h2, h3⟩ := ht.op hk hw
    exact ⟨h1, by simp [ev, Held]; exact h2, by simp [ev]; exact hk, by simp [sigs, ev], rfl, h3, rfl⟩
  | .prop e, T, S, ht, hw => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ev_ok (e := e) (ht.sub fun _ h => h) hw
    exact ⟨h1, h2, h3, h4, h5, fun y hy => h6 y (by simp at hy; omega), h7⟩
  | .nth e i, T, S, ht, hw => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ev_ok (e := e) (ht.sub fun _ h => h) hw
    exact ⟨h1, h2, h3, h4, by simp [pv, ev, h5], fun y hy => h6 y (by simp at hy; omega), h7⟩
  | .un _ e, T, S, ht, hw => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ev_ok (e := e) (ht.sub fun _ h => h) hw
    have hm : (sigs (ev T e S).1 e).map (ev T e S).1.ver = (ev T e S).2.2.map (·.2) := by
      rw [h7, List.map_map]; exact List.map_congr_left fun d hd => (h2 d hd).1
    exact ⟨h1, h2, h3, h4, by simp only [pv, ev, h5, hm], fun y hy => h6 y (by simp at hy; omega), h7⟩
  | .add a b, T, S, ht, hw | .cat a b, T, S, ht, hw | .eq a b, T, S, ht, hw => by
    have h := ev_ok (e := a) (ht.sub (by simp [memos]; exact fun _ => .inl)) hw
    have k := ev_ok (e := b) (S := (ev T a S).1) (ht.sub (by simp [memos]; exact fun _ => .inr)) (h.step.wf hw)
    have m := h.move k.step
    refine ⟨h.step.then k.step, (h.held.step k.step).append k.held, fun d hd => ?_, fun c hc => ?_, by simp [pv, ev, m.1, k.val],
      fun y hy => (k.small y (by simp at hy; omega)).trans (h.small y (by simp at hy; omega)), by simp [sigs, ev, m.2, h.all, k.all]⟩
    · rcases List.mem_append.mp hd with hd | hd
      · exact (h.known d hd).sub (by simp [memos]; exact fun _ => .inl)
      · exact (k.known d hd).sub (by simp [memos]; exact fun _ => .inr)
    · simp only [sigs, List.mem_append] at hc
      rcases hc with hc | hc
      · have hc : c ∈ sigs (ev T a S).1 a := m.2 ▸ hc
        obtain ⟨n, hn⟩ := h.sigs c hc; exact ⟨n, List.mem_append_left _ hn⟩
      · obtain ⟨n, hn⟩ := k.sigs c hc; exact ⟨n, List.mem_append_right _ hn⟩
  | .cond c a b, T, S, ht, hw => by
    have h := ev_ok (e := c) (ht.sub (by simp [memos]; exact fun _ hc => .inl hc)) hw
    have key : ∀ x, sizeOf x < sizeOf (CE.cond c a b) → (∀ c' ∈ memos x, c' ∈ memos (.cond c a b)) → (if (ev T c S).2.1.v.truthy then a else b) = x →
        EvOk (.cond c a b) S (ev T (.cond c a b) S) := by
      intro x hz hx he
      have k := ev_ok (e := x) (S := (ev T c S).1) (ht.sub hx) (h.step.wf hw)
      have m := h.move k.step
      have hq : ev T (.cond c a b) S = ((ev T x (ev T c S).1).1, (ev T x (ev T c S).1).2.1, (ev T c S).2.2 ++ (ev T x (ev T c S).1).2.2) := by
        subst he; simp only [ev]; split <;> rfl
      have hp : ∀ S', pv S' c = (ev T c S).2.1 → pv S' (.cond c a b) = pv S' x ∧ sigs S' (.cond c a b) = sigs S' c ++ sigs S' x := by
        intro S' hS; subst he; simp only [pv, sigs, hS]; split <;> simp
      obtain ⟨p1, p2⟩ := hp _ m.1
      rw [hq]
      refine ⟨h.step.then k.step, (h.held.step k.step).append k.held, fun d hd => ?_, fun c' hc => ?_, p1.trans k.val,
        fun y hy => (k.small y (by omega)).trans (h.small y (by simp at hy; omega)), by rw [p2, m.2, h.all, k.all, List.map_append]⟩
      · rcases List.mem_append.mp hd with hd | hd
        · exact (h.known d hd).sub (by simp [memos]; exact fun _ hc => .inl hc)
        · exact (k.known d hd).sub hx
      · dsimp only at hc
        rw [p2, m.2] at hc
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨n, hn⟩ := h.sigs c' hc; exact ⟨n, List.mem_append_left _ hn⟩
        · obtain ⟨n, hn⟩ := k.sigs c' hc; exact ⟨n, List.mem_append_right _ hn⟩
    refine key _ (by split <;> simp <;> omega) ?_ rfl
    split
    · simp [memos]; exact fun _ h => .inr (.inl h)
    · simp [memos]; exact fun _ h => .inr (.inr h)

/-- What the check of dependencies gives. -/
theorem chk_ok {T : Tbl} {e : CE} (ht : TblOk T e) : ∀ {ds : Deps} {S : Sto}, (∀ d ∈ ds, Known e d.1) → Wf S →
    Step [] S (chk T ds S).1 ∧ ((chk T ds S).2 = false → Held (chk T ds S).1 ds) ∧
      ((chk T ds S).2 = true → ¬ Held S ds) ∧ ∀ y, sizeOf e < sizeOf y → (chk T ds S).1.dd y = S.dd y
  | [], S, _, _ => ⟨.refl S, fun _ _ h => (by cases h), by simp [chk], fun _ _ => rfl⟩
  | d :: ds, S, hk, hw => by
    obtain ⟨h1, h2, h3⟩ := ht.op (hk d List.mem_cons_self) hw
    simp only [chk]
    split
    · rename_i hv
      obtain ⟨g1, g2, g3, g4⟩ := chk_ok ht (ds := ds) (fun d h => hk d (List.mem_cons_of_mem _ h)) (h1.wf hw)
      refine ⟨h1.then g1, fun hf => ?_, fun hc hh => g3 hc (Held.step (fun d hd => hh d (List.mem_cons_of_mem _ hd)) h1),
        fun y hy => (g4 y hy).trans (h3 y hy)⟩
      have a : Held (T.op d.1 S) [d] := fun x hx => by cases List.mem_singleton.mp hx; exact ⟨hv, h2⟩
      exact (a.step g1).append (g2 hf)
    · rename_i hv
      refine ⟨h1, by simp, fun _ hh => hv ?_, h3⟩
      obtain ⟨a, b⟩ := hh d List.mem_cons_self
      exact (h1.same b).1.trans a

theorem same_eq {a b : V} (h : a.same b = true) : a.v = b.v ∧ (b.v.isArr = true → a.id = b.id) := by
  simp only [V.same, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1, fun hb => by rcases h.2 with h2 | h2; · rw [h.1, hb] at h2; cases h2
                           · exact h2.2⟩

/-- The signals of the last evaluation of a derived are smaller. -/
theorem dep_small {S : Sto} (hw : Wf S) {c : CE} {ds : Deps} (hd : S.dd c = some ds) (_hb : sizeOf (body c) ≤ sizeOf c) :
    ∀ d ∈ ds, isSrc d.1 = true ∨ sizeOf d.1 ≤ sizeOf (body c) := fun d hm =>
  (((hw.der c ds hd).2).known d hm).imp id fun h => (memos_size h).1

theorem body_size (c : CE) : sizeOf (body c) ≤ sizeOf c := by cases c <;> simp [body]

/-- What is up to date and smaller than `c` stays so when only `c` changes. -/
theorem fresh_upd {S S' : Sto} (hw : Wf S) {c : CE} (hc : isSrc c = false) (hv : ∀ y, y ≠ c → S'.ver y = S.ver y)
    (hdd : ∀ y, y ≠ c → S'.dd y = S.dd y) {y : CE} (h : Fresh S y) : isSrc y = true ∨ sizeOf y < sizeOf c → Fresh S' y := by
  induction h with
  | src h => exact fun _ => .src h
  | @der y ds hs hd h1 h2 ih =>
    intro hy
    have hlt : sizeOf y < sizeOf c := hy.resolve_left (by rw [hs]; simp)
    have hne : y ≠ c := by rintro rfl; omega
    have hsm : ∀ d ∈ ds, isSrc d.1 = true ∨ sizeOf d.1 < sizeOf c := fun d hm =>
      (dep_small hw hd (body_size y) d hm).imp id fun h => by have := body_size y; omega
    refine .der hs ((hdd y hne).trans hd) (fun d hm => ?_) fun d hm => ih d hm (hsm d hm)
    have hdn : d.1 ≠ c := by rintro e; rcases hsm d hm with h | h; · rw [e, hc] at h; cases h
                             · rw [e] at h; omega
    rw [hv _ hdn]; exact h1 d hm

/-- **A derived is brought up to date** (sec-updatederived): it has the value of its expression, nothing that was up to date
    changes, and it gets a new version only if its value is another one. -/
theorem bring_ok {s : Src} {e : CE} {T : Tbl} (hs : isSrc (.memo s e) = false) (ht : TblOk T e) : OpOk (.memo s e) (bring T (.memo s e) e) := by
  intro S hw
  have hsz : ∀ d, Known e d → isSrc d = true ∨ sizeOf d < sizeOf (CE.memo s e) := fun d hd =>
    hd.imp id fun h => by have := (memos_size h).1; simp; omega
  -- the check
  have h1 : ∃ r : Sto × Bool, bring T (.memo s e) e S = (if r.2 then commit (.memo s e) (ev T e r.1) else r.1) ∧ Step [] S r.1 ∧
      (r.2 = false → Fresh r.1 (.memo s e)) ∧ (r.2 = true → ¬ Fresh S (.memo s e)) ∧
      ∀ y, sizeOf e < sizeOf y → r.1.dd y = S.dd y := by
    cases hd : S.dd (.memo s e) with
    | none =>
      refine ⟨(S, true), by simp only [bring, hd],   .refl S, by simp, fun _ hf => ?_, fun _ _ => rfl⟩
      cases hf with
      | src h => rw [hs] at h; cases h
      | der _ h _ _ => rw [hd] at h; cases h
    | some ds =>
      have hk := (hw.der _ ds hd).2.known
      obtain ⟨g1, g2, g3, g4⟩ := chk_ok (S := S) ht (ds := ds) hk hw
      exact ⟨chk T ds S, by simp only [bring, hd], g1, fun hf => .der hs ((g4 _ (by simp; omega)).trans hd) (fun d hm => (g2 hf d hm).1)
        fun d hm => (g2 hf d hm).2, fun hf hh => g3 hf fun d hm => hh.deps hs hd d hm, g4⟩
  obtain ⟨r, e1, k1, k2, k3, k4⟩ := h1
  rw [e1]
  cases hr : r.2 with
  | false => simp only [Bool.false_eq_true, ite_false]; exact ⟨k1, k2 hr, fun y hy => k4 y (by simp at hy; omega)⟩
  | true =>
    simp only [ite_true]
    have hn := k3 hr
    have h := ev_ok (e := e) (S := r.1) ht (k1.wf hw)
    generalize ev T e r.1 = q at h
    have hw2 := h.step.wf (k1.wf hw)
    -- the versions after the commit
    have g : Grow q.1 (commit (.memo s e) q) ∧ (∀ y, y ≠ .memo s e → (commit (.memo s e) q).ver y = q.1.ver y ∧ (commit (.memo s e) q).val y = q.1.val y) ∧
        (commit (.memo s e) q).ver (.memo s e) ≤ (commit (.memo s e) q).now ∧
        (((commit (.memo s e) q).ver (.memo s e) = q.1.ver (.memo s e) ∧ (commit (.memo s e) q).val (.memo s e) = q.1.val (.memo s e) ∧ (q.1.val (.memo s e)).same q.2.1 = true) ∨
          (q.1.ver (.memo s e) < (commit (.memo s e) q).ver (.memo s e) ∧ (commit (.memo s e) q).val (.memo s e) = q.2.1.named (q.1.now + 1))) := by
      unfold commit
      dsimp only
      split
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        exact ⟨⟨fun _ => Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _⟩, fun _ _ => ⟨rfl, rfl⟩, hw2.le _, .inl ⟨rfl, rfl, hc.2⟩⟩
      · have := put_grow hw2.le (.memo s e) q.2.1
        refine ⟨⟨this.ver, this.val, this.now⟩, fun y hy => by simp [Sto.put, hy], by simp [Sto.put], .inr ⟨?_, by simp [Sto.put]⟩⟩
        have := hw2.le (.memo s e); simp [Sto.put]; omega
    obtain ⟨g1, g2, g3, g4⟩ := g
    have hdd : ∀ y, y ≠ .memo s e → (commit (.memo s e) q).dd y = q.1.dd y := fun y hy => by simp [commit, hy]
    have hdc : (commit (.memo s e) q).dd (.memo s e) = some q.2.2 := by simp [commit]
    have hne : ∀ d ∈ q.2.2, d.1 ≠ .memo s e := fun d hd he => by
      rcases hsz _ (h.known d hd) with h | h
      · rw [he, hs] at h; cases h
      · rw [he] at h; omega
    refine ⟨⟨(k1.then h.step).grow.trans g1, fun y hf hh => ?_, fun _ => ⟨fun y => ?_, fun y ds hd => ?_⟩⟩, ?_, fun y hy => ?_⟩
    · have hall : ∀ y, Fresh S y → (commit (.memo s e) q).ver y = S.ver y ∧ (isSrc y = false → (commit (.memo s e) q).dd y = S.dd y) := by
        intro y hf
        have hy : y ≠ .memo s e := by rintro rfl; exact hn hf
        obtain ⟨a, b, _⟩ := (k1.then h.step).keep y hf (no_hit _ _)
        exact ⟨(g2 y hy).1.trans a, fun hs => (hdd y hy).trans (b hs)⟩
      refine ⟨(hall y hf).1, (hall y hf).2, ?_⟩
      clear hh
      induction hf with
      | src h => exact .src h
      | @der y ds hs hd h1 h2 ih =>
        have := (hall y (.der hs hd h1 h2)).2 hs
        exact .der hs (this.trans hd) (fun d hm => (hall _ (h2 d hm)).1.trans (h1 d hm)) ih
    · by_cases hy : y = .memo s e
      · rw [hy]; exact g3
      · rw [(g2 y hy).1]; exact Nat.le_trans (hw2.le y) g1.now
    · by_cases hy : y = .memo s e
      · subst hy
        rw [hdc] at hd; cases hd
        refine ⟨hs, ?_⟩
        have hh : Hist q.1 q.2.2 e (· = q.2.1) :=
          ⟨fun d hd => Nat.le_of_eq (h.held d hd).1.symm, h.known, fun _ => ⟨h.sigs, h.val⟩⟩
        have hh := hh.grow g1
        refine ⟨hh.le, hh.known, fun hv => ⟨(hh.now hv).1, ?_⟩⟩
        rw [show body (.memo s e) = e from rfl, (hh.now hv).2]
        rcases g4 with ⟨_, a, b⟩ | ⟨_, a⟩
        · rw [a]; exact ⟨(same_eq b).1, fun hb => .inr ((same_eq b).2 hb)⟩
        · rw [a]; exact ⟨named_v _ _, named_id _ _⟩
      · rw [hdd y hy] at hd
        obtain ⟨a, b⟩ := hw2.der y ds hd
        rw [(g2 y hy).2]
        exact ⟨a, b.grow g1⟩
    · refine .der hs hdc (fun d hd => (g2 _ (hne d hd)).1.trans (h.held d hd).1) fun d hd => ?_
      exact fresh_upd hw2 hs (fun y hy => (g2 y hy).1) hdd (h.held d hd).2 (hsz _ (h.known d hd))
    · have hne : y ≠ .memo s e := by rintro rfl; omega
      have : sizeOf e < sizeOf y := by simp at hy; omega
      rw [hdd y hne, h.small y this, k4 y this]

theorem lookup_append {β : Type} {T T' : List (CE × β)} {c : CE} : List.lookup c (T ++ T') = (List.lookup c T).or (List.lookup c T') := by
  induction T with
  | nil => rfl
  | cons p T ih => obtain ⟨a, b⟩ := p; simp only [List.cons_append, List.lookup]; split <;> simp [ih]

theorem TblOk.join {T T' : Tbl} {a b e : CE} (h : TblOk T a) (k : TblOk T' b) (he : ∀ c ∈ memos e, c ∈ memos a ∨ c ∈ memos b) :
    TblOk (T ++ T') e := by
  refine ⟨fun p hp => (List.mem_append.mp hp).elim (h.ok p) (k.ok p), fun c hc => ?_, fun c hc => by
    rw [lookup_append, h.src c hc, k.src c hc]; rfl⟩
  rw [lookup_append]
  cases hl : List.lookup c T with
  | some f => exact ⟨f, rfl⟩
  | none =>
    rcases he c hc with hc | hc
    · obtain ⟨f, hf⟩ := h.has c hc; rw [hl] at hf; cases hf
    · obtain ⟨f, hf⟩ := k.has c hc; exact ⟨f, by simp [hf]⟩

/-- **The deriveds of an expression are brought up to date.** -/
theorem subs_ok : ∀ e : CE, TblOk (subs e) e
  | .lit _ | .get _ => ⟨by simp [subs], by simp [memos], by simp [subs]⟩
  | .memo s e => by
    have ih := subs_ok e
    by_cases hs : isSrc (.memo s e) = true
    · exact ⟨by simp [subs, hs], by simp [memos, hs], by simp [subs, hs]⟩
    · have hs' : isSrc (.memo s e) = false := by simpa using hs
      refine ⟨fun p hp => ?_, fun c hc => ?_, fun c hc => ?_⟩
      · simp only [subs, hs', Bool.false_eq_true, ite_false, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact bring_ok hs' ih
        · exact ih.ok p hp
      · simp only [memos, subs, hs', Bool.false_eq_true, ite_false, List.mem_cons, List.lookup] at hc ⊢
        split
        · exact ⟨_, rfl⟩
        · rename_i hne
          rcases hc with rfl | hc
          · simp at hne
          · exact ih.has c hc
      · simp only [subs, hs', Bool.false_eq_true, ite_false, List.lookup]
        split
        · rename_i he
          have : c = .memo s e := by simpa using he
          rw [this, hs'] at hc; cases hc
        · exact ih.src c hc
  | .prop e | .nth e _ | .un _ e => by obtain ⟨a, b, c⟩ := subs_ok e; exact ⟨a, b, c⟩
  | .add a b | .cat a b | .eq a b => (subs_ok a).join (subs_ok b) (by simp [memos])
  | .cond c a b => by
    have h := (subs_ok c).join (e := .add c a) (subs_ok a) (by simp [memos])
    exact h.join (subs_ok b) (by simp [memos, or_assoc])

theorem run_ok {e : CE} {S : Sto} (hw : Wf S) : EvOk e S (run e S) := ev_ok (subs_ok e) hw

/-- **A derived has the value of its expression** (sec-updatederived): when it is up to date, its value is what its
    expression reads, except that an array gets an identity. -/
theorem derived_current {S : Sto} (hw : Wf S) {s : Src} {e : CE} (hs : isSrc (.memo s e) = false) (hf : Fresh S (.memo s e)) :
    (S.val (.memo s e)).v = (pv S e).v ∧ ∀ c ∈ sigs S e, Fresh S c := by
  cases hf with
  | src h => rw [hs] at h; cases h
  | der _ hd h1 h2 =>
    obtain ⟨a, b, _⟩ := (hw.der _ _ hd).2.now h1
    exact ⟨b, fun c hc => by obtain ⟨n, hn⟩ := a c hc; exact h2 _ hn⟩

/-! ## The test of MarkReactions -/

/-- Whether a change of `ws` invalidates a reaction with the expression `e` and these dependencies, and whether it read
    one of `ws` itself (sec-markreactions: `dirty`, otherwise `maybe-dirty`). -/
def hits (S : Sto) (ws : List CE) (e : CE) (ds : Deps) : Bool :=
  ds.any fun d => ws.contains d.1 || (List.lookup d.1 (hitT S ws e)).getD false

theorem hitT_ok {S : Sto} (hw : Wf S) (ws : List CE) : ∀ (e : CE), (∀ c b, List.lookup c (hitT S ws e) = some b → Hit S ws c → c ∈ ws ∨ b = true) ∧
    ∀ c ∈ memos e, ∃ b, List.lookup c (hitT S ws e) = some b
  | .lit _ | .get _ => ⟨by simp [hitT], by simp [memos]⟩
  | .memo s e => by
    obtain ⟨h1, h2⟩ := hitT_ok hw ws e
    by_cases hs : isSrc (.memo s e) = true
    · exact ⟨by simp [hitT, hs], by simp [memos, hs]⟩
    · have hs' : isSrc (.memo s e) = false := by simpa using hs
      simp only [hitT, memos, hs', Bool.false_eq_true, ite_false, List.lookup]
      refine ⟨fun c b hl hh => ?_, fun c hc => ?_⟩
      · split at hl
        · rename_i he
          have : c = .memo s e := by simpa using he
          subst this
          cases hl
          obtain ⟨w, hw', hr⟩ := hh
          cases hr with
          | self => exact .inl hw'
          | @der _ ds d _ hd hm hr =>
            right
            simp only [hd, Option.getD_some, List.any_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
            refine ⟨d, hm, ?_⟩
            rcases (hw.der _ ds hd).2.known d hm with hk | hk
            · cases hr with
              | self => exact .inl hw'
              | der h _ _ _ => rw [hk] at h; cases h
            · obtain ⟨b, hb⟩ := h2 d.1 hk
              rcases h1 d.1 b hb ⟨w, hw', hr⟩ with h | h
              · exact .inl h
              · subst h; right; simp [hb]
        · exact h1 c b hl hh
      · split
        · exact ⟨_, rfl⟩
        · rename_i hne
          rcases List.mem_cons.mp hc with rfl | hc
          · simp at hne
          · exact h2 c hc
  | .prop e | .nth e _ | .un _ e => hitT_ok hw ws e
  | .add a b | .cat a b | .eq a b => join (hitT_ok hw ws a) (hitT_ok hw ws b)
  | .cond c a b => by
    have := join (join (hitT_ok hw ws c) (hitT_ok hw ws a)) (hitT_ok hw ws b)
    simpa [hitT, memos] using this
where
  join {S : Sto} {ws : List CE} {A B : List (CE × Bool)} {ma mb : List CE}
      (h : (∀ c b, List.lookup c A = some b → Hit S ws c → c ∈ ws ∨ b = true) ∧ ∀ c ∈ ma, ∃ b, List.lookup c A = some b)
      (k : (∀ c b, List.lookup c B = some b → Hit S ws c → c ∈ ws ∨ b = true) ∧ ∀ c ∈ mb, ∃ b, List.lookup c B = some b) :
      (∀ c b, List.lookup c (A ++ B) = some b → Hit S ws c → c ∈ ws ∨ b = true) ∧ ∀ c ∈ ma ++ mb, ∃ b, List.lookup c (A ++ B) = some b := by
    simp only [lookup_append]
    refine ⟨fun c b hl hh => ?_, fun c hc => ?_⟩
    · cases ha : List.lookup c A with
      | some b' => rw [ha] at hl; cases hl; exact h.1 c _ ha hh
      | none => rw [ha] at hl; exact k.1 c b hl hh
    · cases ha : List.lookup c A with
      | some b' => exact ⟨b', rfl⟩
      | none =>
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨b, hb⟩ := h.2 c hc; rw [ha] at hb; cases hb
        · obtain ⟨b, hb⟩ := k.2 c hc; exact ⟨b, by simp [hb]⟩

/-- **No invalidated reaction is missed** (reactivity.inv.no-lost-updates): if the test finds nothing, every dependency that
    was up to date still is after the writes. -/
theorem hits_ok {S S' : Sto} (hw : Wf S) {ws : List CE} {e : CE} {ds : Deps} (hk : ∀ d ∈ ds, Known e d.1) (h : hits S ws e ds = false)
    (k : Step ws S S') (hh : Held S ds) : Held S' ds := fun d hd => by
  obtain ⟨a, b⟩ := hh d hd
  have hn : ¬ Hit S ws d.1 := by
    intro hh
    have := List.any_eq_false.mp h d hd
    simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, not_or, Bool.not_eq_true] at this
    rcases hk d hd with hs | hm
    · obtain ⟨w, hw', hr⟩ := hh
      cases hr with
      | self => exact this.1 hw'
      | der h _ _ _ => rw [hs] at h; cases h
    · obtain ⟨b, hb⟩ := (hitT_ok hw ws e).2 _ hm
      rcases (hitT_ok hw ws e).1 _ b hb hh with h | h
      · exact this.1 h
      · subst h; simp [hb] at this
  obtain ⟨g1, -, g3⟩ := k.keep _ b hn
  exact ⟨g1.trans a, g3⟩

theorem wf_empty : Wf .empty := ⟨fun _ => Nat.le_refl _, fun _ _ h => by cases h⟩

end SvelteSSR.Pkg00Front22
