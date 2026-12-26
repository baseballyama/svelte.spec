/-
  Annex D.1, package 04-state-06: the declarations of a module behave as those of a component
  (state.module.declarations).

  The top level of a Svelte module is evaluated outside every reaction, and an instance script is evaluated in the
  effect of its component (sec-reactivity-agent-state), so the sources that the script creates are owned by that
  effect, and the proxies are created by its run. This file proves that no program can tell the difference:

  * `Sim T h h'`: two memories that differ only in the running reaction and in who created a proxy; `T` tells that both
    are in a run of the same kind that owns the same sources.
  * `RAt`: two runs with the same result or exception, the same writes, the same values of all sources, similar
    memories and, when `T`, the same tracked reads. The operations of the runtime satisfy it (`pget_sim`,
    `setVal_sim`, ...), and so does every program (`evalT_sim`, `evalDs_sim`).
  * `module_as_component` (req state.module.declarations): the evaluation of the same statements (state variables, functions,
    classes with state fields, constants, expressions) as the top level of a module and as an instance script.
  * `later_runs`, `later_handlers`: whatever reaction or event handler uses the declarations afterwards does the same in
    both cases, with the same dependencies.

  Clause references: sec-state-modules-runtime, sec-reactivity-agent-state, sec-reactivity-owned-sources,
  sec-createsource, sec-createpropertysource, sec-checkmutation, sec-get.
-/
import SvelteReactivity.Pkg04State06Reads

namespace SvelteReactivity.Pkg04State06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {J : JS P} {loaded : Bool}

/-! ### Similar memories -/

/-- A proxy record without its creator. -/
def eraseBorn (r : PR P) : PR P := { r with born := 0 }

/-- No reaction runs, or an effect. -/
def Idle (h : H P) : Prop := h.rx = none ∨ h.rx = some .effect

/-- The memories differ only in the running reaction, in what it owns and in who created a proxy. With `T` both are in a
  run of the same kind that owns the same sources; without it both are outside every reaction or in an effect. -/
structure Sim (T : Bool) (h h' : H P) : Prop where
  prx : h'.prx.map eraseBorn = h.prx.map eraseBorn
  objs : h'.objs = h.objs
  nsrc : h'.nsrc = h.nsrc
  untrack : h'.untrack = h.untrack
  log : h'.log = h.log
  inits : h'.inits = h.inits
  own : OwnInv h
  own' : OwnInv h'
  loose : T = false → Idle h ∧ Idle h'
  tight : T = true → h.rx.isSome = true ∧ h'.rx = h.rx ∧ h'.owned = h.owned

theorem Sim.at {T : Bool} {h h' : H P} (hs : Sim T h h') (i : Nat) : (prxAt h i = none ∧ prxAt h' i = none) ∨
    ∃ r b, prxAt h i = some r ∧ prxAt h' i = some { r with born := b } := by
  have h1 := congrArg (fun l : List (PR P) => l[i]?) hs.prx
  simp only [List.getElem?_map] at h1
  unfold prxAt
  cases h2 : h.prx[i]? with
  | none => rw [h2] at h1; cases h3 : h'.prx[i]? <;> rw [h3] at h1 <;> simp_all
  | some r =>
    rw [h2] at h1
    cases h3 : h'.prx[i]? with
    | none => rw [h3] at h1; simp at h1
    | some r' =>
      rw [h3] at h1
      simp only [Option.map_some, Option.some.injEq, eraseBorn] at h1
      refine .inr ⟨r, r'.born, rfl, ?_⟩
      cases r; cases r'; simp_all

theorem Sim.len {T : Bool} {h h' : H P} (hs : Sim T h h') : h'.prx.length = h.prx.length := by
  have := congrArg List.length hs.prx; simpa using this

theorem Sim.cur {T : Bool} {h h' : H P} (hs : Sim T h h') (s : Nat) (v : SV P) : M.resolve h' s v = M.resolve h s v := by
  unfold M.resolve; rw [hs.inits]

/-- In runs of the same kind, a proxy is created by the one run if and only if it is by the other. -/
theorem Sim.ownAs {h h' : H P} (hs : Sim true h h') {i : Nat} {r : PR P} {b : Nat} (hr : prxAt h i = some r)
    (hr' : prxAt h' i = some { r with born := b }) : ownAs h' b = ownAs h r.born := by
  obtain ⟨h1, h2, h3⟩ := hs.tight rfl
  obtain ⟨a1, a2⟩ := hs.own.own h1
  obtain ⟨b1, b2⟩ := hs.own'.own (by rw [h2]; exact h1)
  have h4 := a2 i r hr
  have h5 := b2 i _ hr'
  simp only [h3] at h5
  have h6 : (b = h'.run) ↔ (r.born = h.run) := h5.symm.trans h4
  simp only [StateExt.ownAs, inReaction, h2, h1, Bool.true_and]
  by_cases hb : r.born = h.run
  · have := h6.mpr hb
    simp [hb, this, a1, b1]
  · have h7 : ¬ b = h'.run := fun h => hb (h6.mp h)
    simp [hb, h7]

/-! ### Similar runs -/

/-- The writes of a run, in order. -/
def setsOnly : List (Prg.Act (SV P)) → List (Nat × SV P)
  | [] => []
  | .set s v :: l => (s, v) :: setsOnly l
  | _ :: l => setsOnly l

theorem setsOnly_append (a b : List (Prg.Act (SV P))) : setsOnly (a ++ b) = setsOnly a ++ setsOnly b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [setsOnly, ih]

/-- The results are the same value or exception, with similar memories. -/
def SameRes {α : Type} (T : Bool) : Res P α → Res P α → Prop
  | .ok a h, .ok a' h' => a = a' ∧ Sim T h h'
  | .err e h, .err e' h' => e = e' ∧ Sim T h h'
  | _, _ => False

/-- The two runs have the same result, the same writes, the same values of the sources at the end and, with `T`, the same
  tracked reads, for all values of the sources. -/
def RAt {α : Type} (T : Bool) (p p' : Prg (SV P) (Res P α)) : Prop := ∀ eq σ,
  SameRes T (p.exec eq σ).1 (p'.exec eq σ).1 ∧ (p'.exec eq σ).2.2 = (p.exec eq σ).2.2 ∧
    setsOnly (p'.exec eq σ).2.1 = setsOnly (p.exec eq σ).2.1 ∧
    (T = true → Prg.Act.tracked (p'.exec eq σ).2.1 = Prg.Act.tracked (p.exec eq σ).2.1)

/-- An operation that does the same from similar memories. -/
def Same {α : Type} (m : M P α) : Prop := ∀ T h h', Sim T h h' → RAt T (m h) (m h')

namespace RAt
variable {α β : Type} {T : Bool} {h h' : H P}

theorem ret {a : α} (hs : Sim T h h') : RAt T (.ret (.ok a h)) (.ret (.ok a h')) := fun _ _ => ⟨⟨rfl, hs⟩, rfl, rfl, fun _ => rfl⟩

theorem err {e : Err} (hs : Sim T h h') : RAt T (.ret (.err e h) : Prg (SV P) (Res P α)) (.ret (.err e h')) :=
  fun _ _ => ⟨⟨rfl, hs⟩, rfl, rfl, fun _ => rfl⟩

theorem bind' {m m' : M P α} {f f' : α → M P β} (hm : RAt T (m h) (m' h'))
    (hf : ∀ a h1 h1', Sim T h1 h1' → RAt T (f a h1) (f' a h1')) : RAt T (M.bind m f h) (M.bind m' f' h') := by
  intro eq σ
  obtain ⟨a1, a2, a3, a4⟩ := hm eq σ
  unfold M.bind
  rw [Prg.exec_bind, Prg.exec_bind]
  revert a1 a2 a3 a4
  generalize (m h).exec eq σ = q
  generalize (m' h').exec eq σ = q'
  obtain ⟨res, acts, σ1⟩ := q
  obtain ⟨res', acts', σ1'⟩ := q'
  intro a1 a2 a3 a4
  dsimp only at a1 a2 a3 a4
  subst a2
  cases res with
  | ok a h1 =>
    cases res' with
    | err => exact a1.elim
    | ok a' h1' =>
      obtain ⟨rfl, hs⟩ := a1
      obtain ⟨b1, b2, b3, b4⟩ := hf a h1 h1' hs eq σ1'
      refine ⟨b1, b2, ?_, fun ht => ?_⟩
      · dsimp only; rw [setsOnly_append, setsOnly_append, a3, b3]
      · dsimp only; rw [tracked_append, tracked_append, a4 ht, b4 ht]
  | err e h1 =>
    cases res' with
    | ok => exact a1.elim
    | err e' h1' =>
      obtain ⟨rfl, hs⟩ := a1
      refine ⟨⟨rfl, hs⟩, rfl, ?_, fun ht => ?_⟩
      · simp only [Prg.exec, List.append_nil]; exact a3
      · simp only [Prg.exec, List.append_nil]; exact a4 ht

theorem bind {m : M P α} {f f' : α → M P β} (hm : RAt T (m h) (m h'))
    (hf : ∀ a h1 h1', Sim T h1 h1' → RAt T (f a h1) (f' a h1')) : RAt T (M.bind m f h) (M.bind m f' h') := bind' hm hf

end RAt

theorem Same.pure {α : Type} (a : α) : Same (M.pure a : M P α) := fun _ _ _ hs => .ret hs
theorem Same.throw {α : Type} (e : Err) : Same (M.throw e : M P α) := fun _ _ _ hs => .err hs
theorem Same.bind {α β : Type} {m : M P α} {f : α → M P β} (hm : Same m) (hf : ∀ a, Same (f a)) : Same (M.bind m f) :=
  fun T h h' hs => .bind (hm T h h' hs) (fun a h1 h1' hs' => hf a T h1 h1' hs')

/-- The memory is read, and what follows may use of it only what similar memories share. -/
theorem Same.getH {α : Type} {f : H P → M P α} (hf : ∀ T h h', Sim T h h' → RAt T (f h h) (f h' h')) : Same (M.bind M.getH f) := hf

/-! ### The steps of the runtime -/

/-- Closes an equation that `simp` may already have reduced. -/
macro "tv" : term => `(by first | rfl | trivial)


theorem map_lset {α β : Type} (f : α → β) : ∀ (l : List α) (i : Nat) (a : α), (lset l i a).map f = lset (l.map f) i (f a)
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, a => by simp [lset, map_lset f l i a]

section steps
variable {T : Bool} {h h' : H P} (hs : Sim T h h')
include hs

/-- Operations that only look at what similar memories share. -/
theorem getS_sim (s : Nat) : RAt T (M.getS s h) (M.getS s h') := by
  intro eq σ
  have e : ∀ v, M.resolve h' s v = M.resolve h s v := hs.cur s
  have ht : T = true → (h'.untrack = true ∨ s ∈ h'.owned ↔ h.untrack = true ∨ s ∈ h.owned) := fun ht => by
    rw [hs.untrack, (hs.tight ht).2.2]
  unfold M.getS
  by_cases c : h.untrack = true ∨ s ∈ h.owned <;> by_cases c' : h'.untrack = true ∨ s ∈ h'.owned <;>
    simp only [c, c', ite_true, ite_false, Prg.exec, e] <;>
    refine ⟨⟨tv, hs⟩, tv, tv, fun h1 => ?_⟩
  · exact tv
  · exact absurd ((ht h1).mpr c) c'
  · exact absurd ((ht h1).mp c') c
  · exact tv

theorem peekS_sim (s : Nat) : RAt T (M.peekS s h) (M.peekS s h') := by
  intro eq σ
  simp only [M.peekS, Prg.exec, hs.cur s]
  exact ⟨⟨tv, hs⟩, tv, tv, fun _ => tv⟩

theorem setS_sim (s : Nat) (v : SV P) : RAt T (M.setS s v h) (M.setS s v h') := by
  intro eq σ
  simp only [M.setS, Prg.exec, hs.cur s, hs.nsrc]
  split <;> exact ⟨⟨tv, hs⟩, tv, tv, fun _ => tv⟩

theorem setSrc_sim (s : Nat) (v : SV P) : RAt T (setSrc E.O s v h) (setSrc E.O s v h') := by
  intro eq σ
  simp only [setSrc, Prg.exec, hs.cur s, hs.nsrc]
  split <;> exact ⟨⟨tv, hs⟩, tv, tv, fun _ => tv⟩

theorem check_sim (s : Nat) : RAt T (checkMutation s h) (checkMutation s h') := by
  cases T with
  | false =>
    obtain ⟨h1, h2⟩ := hs.loose rfl
    rw [checkMutation_ok h s h1, checkMutation_ok h' s h2]
    exact .ret hs
  | true =>
    obtain ⟨h1, h2, h3⟩ := hs.tight rfl
    unfold checkMutation
    rw [h2, hs.untrack, h3]
    split
    · exact .ret hs
    · split
      · exact .ret hs
      · split
        · exact .err hs
        · exact .ret hs

theorem newSrc_sim (v : SV P) (own own' : Bool) (ho : T = true → own' = own) : RAt T (M.newSrc v own h) (M.newSrc v own' h') := by
  intro eq σ
  have a := OwnAt.newSrc v own h hs.own
  have b := OwnAt.newSrc v own' h' hs.own'
  simp only [M.newSrc, Prg.All, Res.mem] at a b
  refine ⟨⟨hs.nsrc.symm, ⟨hs.prx, hs.objs, by simp [hs.nsrc], hs.untrack, hs.log, by simp [hs.nsrc, hs.inits], a.1, b.1, hs.loose, fun ht => ?_⟩⟩,
    tv, tv, fun _ => tv⟩
  obtain ⟨h1, h2, h3⟩ := hs.tight ht
  exact ⟨h1, h2, by rw [ho ht]; simp only [h3, hs.nsrc]⟩

theorem addSource_sim (i : Nat) (k : PKey) (s : Nat) : RAt T (addSource i k s h) (addSource i k s h') := by
  have a := OwnAt.addSource i k s h hs.own
  have b := OwnAt.addSource i k s h' hs.own'
  rw [addSource_eq] at a b ⊢
  rw [addSource_eq]
  simp only [Prg.All, Res.mem] at a b
  refine .ret ⟨?_, ?_, ?_, ?_, ?_, ?_, a.1, b.1, ?_, ?_⟩
  · rcases hs.at i with ⟨h1, h2⟩ | ⟨r, c, h1, h2⟩
    · simp only [addSrcH, h1, h2]; exact hs.prx
    · simp only [addSrcH, h1, h2, map_lset, hs.prx, eraseBorn]
  all_goals (rcases hs.at i with ⟨h1, h2⟩ | ⟨r, c, h1, h2⟩ <;> simp only [addSrcH, h1, h2])
  · exact hs.objs
  · exact hs.objs
  · exact hs.nsrc
  · exact hs.nsrc
  · exact hs.untrack
  · exact hs.untrack
  · exact hs.log
  · exact hs.log
  · exact hs.inits
  · exact hs.inits
  · exact hs.loose
  · exact hs.loose
  · exact hs.tight
  · exact hs.tight

theorem createProp_sim (i : Nat) (k : PKey) (v : SV P) : RAt T (createProp i k v h) (createProp i k v h') := by
  unfold createProp
  refine .bind' (newSrc_sim hs v _ _ (fun ht => ?_)) (fun s h1 h1' hs1 => .bind (addSource_sim hs1 i k s) (fun _ _ _ hs2 => .ret hs2))
  subst ht
  rcases hs.at i with ⟨h1, h2⟩ | ⟨r, c, h1, h2⟩
  · rw [h1, h2]
  · simp only [h1, h2]; exact hs.ownAs h1 h2

theorem mkProxyO_sim (own own' : Bool) (ho : T = true → own' = own) (h1 : own = true → h.rx.isSome = true) (h1' : own' = true → h'.rx.isSome = true)
    (t : XJ P) (arr : Bool) : RAt T (mkProxyO E own t arr h) (mkProxyO E own' t arr h') := by
  have a := OwnAt.mkProxyO (E := E) own t arr h h1 hs.own
  have b := OwnAt.mkProxyO (E := E) own' t arr h' h1' hs.own'
  intro eq σ
  cases arr with
  | false =>
    simp only [mkProxyO, Pure.pure, Bind.bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All, Prg.exec, Res.mem,
      Bool.false_eq_true, ↓reduceIte] at a b ⊢
    refine ⟨⟨by rw [hs.len], ⟨by simp [eraseBorn, hs.prx, hs.nsrc], hs.objs, by simp [hs.nsrc], hs.untrack, hs.log, by simp [hs.nsrc, hs.inits],
      a.1, b.1, hs.loose, fun ht => ?_⟩⟩, tv, tv, fun _ => tv⟩
    obtain ⟨h2, h3, h4⟩ := hs.tight ht
    exact ⟨h2, h3, by rw [ho ht]; simp only [h4, hs.nsrc]⟩
  | true =>
    simp only [mkProxyO, Pure.pure, Bind.bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All, Prg.exec, Res.mem,
      ↓reduceIte] at a b ⊢
    refine ⟨⟨by rw [hs.len], ⟨by simp [eraseBorn, hs.prx, hs.nsrc], hs.objs, by simp [hs.nsrc], hs.untrack, hs.log, by simp [hs.nsrc, hs.inits, hs.objs],
      a.1, b.1, hs.loose, fun ht => ?_⟩⟩, tv, tv, fun _ => tv⟩
    obtain ⟨h2, h3, h4⟩ := hs.tight ht
    exact ⟨h2, h3, by rw [ho ht]; simp only [h4, hs.nsrc]⟩

theorem proxifyO_sim (own own' : Bool) (ho : T = true → own' = own) (h1 : own = true → h.rx.isSome = true) (h1' : own' = true → h'.rx.isSome = true)
    (v : XJ P) : RAt T (proxifyO E own v h) (proxifyO E own' v h') := by
  unfold proxifyO
  rw [hs.objs]
  split
  · exact .ret hs
  · split
    · exact mkProxyO_sim hs _ _ ho h1 h1' _ _
    · exact mkProxyO_sim hs _ _ ho h1 h1' _ _
    · exact .ret hs

theorem inReaction_sim (ht : T = true) : inReaction h' = inReaction h := by
  unfold inReaction; rw [(hs.tight ht).2.1]

theorem proxify_sim (v : XJ P) : RAt T (proxify E v h) (proxify E v h') :=
  proxifyO_sim hs _ _ (fun ht => inReaction_sim hs ht) (fun h => h) (fun h => h) v

/-- An operation that changes the ordinary objects only. -/
theorem objs_sim (os : List (HObj P)) {α : Type} (a : α) : RAt T (.ret (.ok a { h with objs := os })) (.ret (.ok a { h' with objs := os })) :=
  .ret ⟨hs.prx, rfl, hs.nsrc, hs.untrack, hs.log, hs.inits, ⟨hs.own.owned, hs.own.ver, hs.own.own⟩, ⟨hs.own'.owned, hs.own'.ver, hs.own'.own⟩, hs.loose, hs.tight⟩

theorem objSet_sim (i : Nat) (k : PKey) (v : XJ P) : RAt T (objSet E i k v h) (objSet E i k v h') := by
  unfold objSet
  rw [hs.objs]
  split
  · exact objs_sim hs _ _
  · exact .ret hs

theorem objDel_sim (i : Nat) (k : PKey) : RAt T (objDel i k h) (objDel i k h') := by
  unfold objDel
  rw [hs.objs]
  split
  · exact objs_sim hs _ _
  · exact .ret hs

theorem alloc_sim (o : HObj P) : RAt T (allocObj o h) (allocObj o h') := by
  unfold allocObj
  rw [hs.objs]
  exact objs_sim hs _ _

theorem print_sim (s : String) : RAt T (printM s h) (printM s h') := by
  unfold printM
  rw [hs.log]
  exact .ret ⟨hs.prx, hs.objs, hs.nsrc, hs.untrack, rfl, hs.inits, ⟨hs.own.owned, hs.own.ver, hs.own.own⟩, ⟨hs.own'.owned, hs.own'.ver, hs.own'.own⟩, hs.loose, hs.tight⟩

end steps

/-- The user functions do the same from similar memories. A hypothesis about the program. -/
structure EnvSame (E : Env P) : Prop where
  fns : ∀ f t args, Same (E.fns f t args)
  toPrim : ∀ v, Same (E.toPrim v)

/-! ### The operations of a program -/

section ops
variable (hE : EnvSame E)

theorem bumpVersion_sim (r : PR P) : Same (bumpVersion r : M P Unit) := by
  unfold bumpVersion
  simp only [M.bind_eq]
  exact .bind (fun _ _ _ hs => peekS_sim hs _) (fun v => fun _ _ _ hs => setS_sim hs _ _)

theorem extendLen_sim (r : PR P) (k : PKey) : Same (extendLen E r k) := by
  unfold extendLen
  simp only [M.bind_eq, M.pure_eq]
  split
  · split
    · refine .bind (fun _ _ _ hs => peekS_sim hs _) (fun v => ?_)
      split
      · exact fun _ _ _ hs => setS_sim hs _ _
      · exact .pure _
    · exact .pure _
  · exact .pure _

/-- Step 10 of StateProxySet. -/
theorem grow_sim (i : Nat) (k : PKey) : Same (M.bind M.getH (fun h => match prxAt h i with
    | some r' => M.bind (extendLen E r' k) (fun _ => bumpVersion r')
    | none => M.pure ())) := by
  refine .getH (fun T h h' hs => ?_)
  rcases hs.at i with ⟨h1, h2⟩ | ⟨r, c, h1, h2⟩
  · rw [h1, h2]; exact .ret hs
  · rw [h1, h2]
    exact (Same.bind (extendLen_sim r k) (fun _ => bumpVersion_sim r)) T h h' hs

theorem truncOne_sim (i n : Nat) : Same (truncOne E i n) := by
  intro T h h' hs
  unfold truncOne
  rcases hs.at i with ⟨h1, h2⟩ | ⟨r, c, h1, h2⟩
  · rw [h1, h2]; exact .ret hs
  · rw [h1, h2]
    dsimp only
    rw [hs.objs]
    split
    · exact .bind (peekS_sim hs _) (fun v _ _ hs => .bind (setS_sim hs _ _) (fun _ _ _ hs => .ret hs))
    · split
      · exact .bind (createProp_sim hs _ _ _) (fun _ _ _ hs => .ret hs)
      · exact .ret hs

theorem truncate_sim (i : Nat) : ∀ ns : List Nat, Same (truncate E i ns)
  | [] => .pure _
  | n :: ns => by
    unfold truncate
    simp only [M.bind_eq, M.pure_eq]
    exact .bind (truncOne_sim i n) (fun _ => .bind (truncate_sim i ns) (fun _ => .pure _))

include hE

theorem tGet_sim (t : XJ P) (k : PKey) (recv : XJ P) : Same (tGet E t k recv) := by
  intro T h h' hs
  have call : ∀ d : Option (Desc P), Same (match d with
      | some (.data v _ _ _) => M.pure v
      | some (.acc (some g) _ _ _) => E.fns g recv []
      | _ => M.pure .undef) := by
    intro d
    rcases d with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩
    · exact .pure _
    · exact .pure _
    · exact .pure _
    · exact hE.fns _ _ _
  unfold tGet
  dsimp only
  rw [hs.objs]
  split
  · exact call _ T h h' hs
  · exact call _ T h h' hs

theorem initial_sim {T : Bool} {h h' : H P} (hs : Sim T h h') {i : Nat} {r : PR P} {c : Nat} (h1 : prxAt h i = some r)
    (h2 : prxAt h' i = some { r with born := c }) (k : PKey) (has : Bool) (hd : has = true → tracked E h.objs r.target k = true) :
    RAt T (initial E r.born r.target k has h) (initial E c r.target k has h') := by
  unfold initial
  simp only [M.bind_eq, M.pure_eq]
  cases has with
  | false => exact .ret hs
  | true =>
    have ht := hd rfl
    have hg : ∀ h0 : H P, h0.objs = h.objs → ∃ v, ∀ h0 : H P, h0.objs = h.objs → tGet E r.target k r.target h0 = .ret (.ok v h0) := by
      intro _ _
      unfold tracked at ht
      split at ht
      · rename_i v e c hd
        exact ⟨v, fun h0 he => by simp only [tGet, he, hd]; rfl⟩
      · cases ht
    obtain ⟨v, hv⟩ := hg h rfl
    simp only [ite_true, M.bind, hv h rfl, hv h' hs.objs, Prg.bind]
    exact .bind' (m := fun h => proxifyO E (ownAs h r.born) v h) (m' := fun h => proxifyO E (ownAs h c) v h)
      (f := fun x => M.pure (SV.js x)) (f' := fun x => M.pure (SV.js x))
      (proxifyO_sim hs _ _ (fun hT => by subst hT; exact hs.ownAs h1 h2)
        (fun ho => by simp only [ownAs, inReaction, Bool.and_eq_true] at ho; exact ho.1.1)
        (fun ho => by simp only [ownAs, inReaction, Bool.and_eq_true] at ho; exact ho.1.1) v) (fun _ _ _ hs => .ret hs)

theorem pget_sim (i : Nat) (k : PKey) : Same (pget E i k) := by
  intro T h h' hs
  have rd : ∀ s : Nat, Same (M.bind (M.getS s) (fun v => M.pure (decode v)) : M P (XJ P)) := fun s =>
    .bind (fun _ _ _ hs => getS_sim hs _) (fun _ => .pure _)
  unfold pget
  rcases hs.at i with ⟨h1, h2⟩ | ⟨r, c, h1, h2⟩
  · rw [h1, h2]; exact .ret hs
  · rw [h1, h2]
    dsimp only
    rw [hs.objs]
    split
    · exact rd _ T h h' hs
    · split
      · rename_i hc
        refine .bind' (initial_sim hE hs h1 h2 k _ (fun hh => ?_)) (fun init _ _ hs => .bind (createProp_sim hs _ _ _) (fun s _ _ hs => rd s T _ _ hs))
        rw [hh] at hc; simpa using hc
      · exact tGet_sim hE _ _ _ T h h' hs

theorem vGet_sim (v : XJ P) (k : PKey) : Same (vGet E v k) := by
  unfold vGet
  split
  · exact pget_sim hE _ _
  · split
    · exact tGet_sim hE _ _ _
    · exact tGet_sim hE _ _ _
    · exact .pure _

theorem toLen_sim (v : XJ P) : Same (toLen E v) := by
  unfold toLen
  simp only [M.bind_eq, M.pure_eq]
  split
  · split
    · exact .pure _
    · exact .throw _
  · exact .throw _
  · refine .bind (hE.toPrim _) (fun p1 => .bind (hE.toPrim _) (fun p2 => ?_))
    split
    · exact .pure _
    · exact .throw _

theorem callSetter_sim (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (os : List (HObj P)) : Same (callSetter E i r k v os) := by
  unfold callSetter
  split
  · exact .bind (hE.fns _ _ _) (fun _ => .pure _)
  · exact .pure _

theorem psetTail_sim (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (has0 : Bool) : Same (psetTail E i r k v has0) := by
  have last : ∀ has : Bool, Same (if (!has) = true then M.bind M.getH (fun h => match prxAt h i with
        | some r' => M.bind (extendLen E r' k) (fun _ => bumpVersion r')
        | none => M.pure ()) else M.pure () : M P Unit) := by
    intro has
    split
    · exact grow_sim i k
    · exact .pure _
  have cont : ∀ has : Bool, Same (M.bind M.getH (fun h => match tGop E h.objs r.target k with
        | some (.acc _ (some f) _ _) => M.bind (E.fns f (.prx i) [v]) (fun _ => if (!has) = true then M.bind M.getH (fun h => match prxAt h i with
          | some r' => M.bind (extendLen E r' k) (fun _ => bumpVersion r')
          | none => M.pure ()) else M.pure ())
        | _ => if (!has) = true then M.bind M.getH (fun h => match prxAt h i with
          | some r' => M.bind (extendLen E r' k) (fun _ => bumpVersion r')
          | none => M.pure ()) else M.pure ()) : M P Unit) := by
    intro has
    refine .getH (fun T h h' hs => ?_)
    rw [hs.objs]
    refine (?_ : Same _) T h h' hs
    split
    · exact .bind (hE.fns _ _ _) (fun _ => last has)
    · exact last has
  unfold psetTail
  simp only [M.bind_eq, M.pure_eq]
  split
  · refine .getH (fun T h h' hs => ?_)
    rw [hs.objs]
    split
    · exact .bind (createProp_sim hs _ _ _) (fun s _ _ hs => .bind (proxify_sim hs _) (fun pv _ _ hs => .bind (setS_sim hs _ _)
        (fun _ _ _ hs => cont has0 T _ _ hs)))
    · exact cont has0 T h h' hs
  · exact .bind (fun _ _ _ hs => peekS_sim hs _) (fun old => .bind (fun _ _ _ hs => proxify_sim hs _) (fun pv =>
      .bind (fun _ _ _ hs => setS_sim hs _ _) (fun _ => cont _)))

theorem pset_sim (i : Nat) (k : PKey) (v : XJ P) : Same (pset E i k v) := by
  intro T h h' hs
  unfold pset
  rcases hs.at i with ⟨h1, h2⟩ | ⟨r, c, h1, h2⟩
  · rw [h1, h2]; exact .ret hs
  · rw [h1, h2]
    simp only [M.bind_eq, M.pure_eq]
    refine .bind (check_sim hs _) (fun _ h3 h3' hs => ?_)
    refine Same.getH (fun T h h' hs => ?_) T h3 h3' hs
    rw [hs.objs]
    have tail : ∀ v b, Same (psetTail E i r k v b) := fun v b => psetTail_sim hE i r k v b
    split
    · have cont : ∀ n (l : SV P) (b : Bool), Same (M.bind (truncate E i (List.range' n (lenOfSV E l - n))) (fun removed =>
          if removed = true then M.bind (bumpVersion r) (fun _ => psetTail E i r k (.prim (E.O.ofNat n)) b)
          else psetTail E i r k (.prim (E.O.ofNat n)) b)) := by
        intro n l b
        refine .bind (truncate_sim i _) (fun rem => ?_)
        split
        · exact .bind (bumpVersion_sim r) (fun _ => tail _ _)
        · exact tail _ _
      refine .bind (toLen_sim hE v _ _ _ hs) (fun n _ _ hs => ?_)
      refine (?_ : Same _) T _ _ hs
      split
      · exact .bind (fun _ _ _ hs => peekS_sim hs _) (fun l => cont n l _)
      · exact cont n _ _
    · exact tail _ _ T h h' hs

theorem psetX_sim (i : Nat) (k : PKey) (v : XJ P) : Same (psetX E i k v) := by
  intro T h h' hs
  unfold psetX
  rcases hs.at i with ⟨h1, h2⟩ | ⟨r, c, h1, h2⟩
  · rw [h1, h2]; exact .ret hs
  · rw [h1, h2]
    dsimp only
    split
    · exact pset_sim hE i k v T h h' hs
    · split
      · exact pset_sim hE i k v T h h' hs
      · refine .bind (check_sim hs _) (fun _ h3 h3' hs => ?_)
        unfold psetHit
        refine .bind (peekS_sim hs _) (fun old _ _ hs => .bind (proxify_sim hs _) (fun pv _ _ hs => .bind (setSrc_sim hs _ _) (fun _ h4 h4' hs => ?_)))
        refine Same.getH (fun T h h' hs => ?_) T h4 h4' hs
        rw [hs.objs]
        refine .bind (callSetter_sim hE i r k v _ T h h' hs) (fun _ h5 h5' hs => ?_)
        split
        · exact grow_sim i k T h5 h5' hs
        · exact .ret hs

theorem setVal_sim (o : XJ P) (k : PKey) (v : XJ P) : Same (setVal E o k v) := by
  unfold setVal
  split
  · rename_i i _
    unfold proxySetX
    refine .bind (psetX_sim hE _ _ _) (fun _ => .getH (fun T h h' hs => ?_))
    rcases hs.at i with ⟨h1, h2⟩ | ⟨r, c, h1, h2⟩
    · rw [h1, h2]; exact .ret hs
    · rw [h1, h2]
      dsimp only
      rw [hs.objs]
      split
      · exact .ret hs
      · exact .err hs
  · split
    · exact fun _ _ _ hs => objSet_sim hs _ _ _
    · exact .pure _

omit hE in
theorem pdelete_sim (i : Nat) (k : PKey) : Same (pdelete E i k) := by
  intro T h h' hs
  unfold pdelete
  rcases hs.at i with ⟨h1, h2⟩ | ⟨r, c, h1, h2⟩
  · rw [h1, h2]; exact .ret hs
  · rw [h1, h2]
    simp only [M.bind_eq, M.pure_eq]
    have cont : Same (M.bind M.getH (fun h => if E.inv.del (tExt E r.target) (tGop E h.objs r.target k) = true then M.pure () else M.throw .typeError) : M P Unit) := by
      refine .getH (fun T h h' hs => ?_)
      rw [hs.objs]
      split
      · exact .ret hs
      · exact .err hs
    refine .bind (check_sim hs _) (fun _ h3 h3' hs => ?_)
    refine (?_ : Same _) T h3 h3' hs
    split
    · refine Same.getH (fun T h h' hs => ?_)
      rw [hs.objs]
      split
      · exact .bind (createProp_sim hs _ _ _) (fun _ _ _ hs => .bind (bumpVersion_sim r T _ _ hs) (fun _ _ _ hs => cont T _ _ hs))
      · exact cont T h h' hs
    · exact .bind (fun _ _ _ hs => setS_sim hs _ _) (fun _ => .bind (bumpVersion_sim r) (fun _ => cont))

omit hE in
theorem delVal_sim (o : XJ P) (k : PKey) : Same (delVal E o k) := by
  unfold delVal
  split
  · exact pdelete_sim _ _
  · split
    · exact fun _ _ _ hs => objDel_sim hs _ _
    · exact .pure _

theorem pushVal_sim (o v : XJ P) : Same (pushVal E o v) := by
  unfold pushVal
  exact .bind (vGet_sim hE _ _) (fun l => .bind (setVal_sim hE _ _ _) (fun _ => .bind (setVal_sim hE _ _ _) (fun _ => .pure _)))

omit hE in
theorem getVar_sim (s : Nat) : Same (getVar s : M P (XJ P)) := by
  unfold getVar
  simp only [M.bind_eq, M.pure_eq]
  exact .bind (fun _ _ _ hs => getS_sim hs _) (fun _ => .pure _)

omit hE in
theorem conv_sim (raw : Bool) (v : XJ P) : Same (conv E raw v) := by
  unfold conv
  split
  · exact .pure _
  · exact fun _ _ _ hs => proxify_sim hs _

omit hE in
theorem setVarX_sim (s : Nat) (raw : Bool) (v : XJ P) : Same (setVarX E s raw v) := by
  unfold setVarX
  exact .bind (fun _ _ _ hs => check_sim hs _) (fun _ => .bind (conv_sim raw v) (fun pv => .bind (fun _ _ _ hs => setSrc_sim hs _ _) (fun _ => .pure _)))

omit hE in
theorem stateVar_sim (raw : Bool) (v : XJ P) : Same (stateVar E raw v) := by
  have e : stateVar E raw v = M.bind (conv E raw v) (fun pv => M.bind M.getH (fun h => M.newSrc (.js pv) (inReaction h))) := by
    cases raw <;> rfl
  rw [e]
  exact .bind (conv_sim raw v) (fun pv => .getH (fun T h h' hs => newSrc_sim hs _ _ _ (fun ht => inReaction_sim hs ht)))

end ops

/-! ### Nested runs, `untrack` and `try` -/

theorem untrack_sim {α : Type} {m : M P α} (hm : Same m) : Same (StateExt.untrack m) := by
  intro T h h' hs
  have un : ∀ {T : Bool} {h h' : H P} (u : Bool), Sim T h h' → Sim T { h with untrack := u } { h' with untrack := u } := fun u hs =>
    ⟨hs.prx, hs.objs, hs.nsrc, rfl, hs.log, hs.inits, ⟨hs.own.owned, hs.own.ver, hs.own.own⟩, ⟨hs.own'.owned, hs.own'.ver, hs.own'.own⟩, hs.loose, hs.tight⟩
  intro eq σ
  obtain ⟨a1, a2, a3, a4⟩ := hm T _ _ (un true hs) eq σ
  unfold StateExt.untrack
  rw [Prg.exec_bind, Prg.exec_bind, hs.untrack]
  revert a1 a2 a3 a4
  generalize (m { h with untrack := true }).exec eq σ = q
  generalize (m { h' with untrack := true }).exec eq σ = q'
  obtain ⟨res, acts, σ1⟩ := q
  obtain ⟨res', acts', σ1'⟩ := q'
  intro a1 a2 a3 a4
  cases res <;> cases res' <;> simp only [SameRes] at a1
  all_goals
    simp only [Prg.exec, List.append_nil]
    exact ⟨⟨a1.1, un _ a1.2⟩, a2, a3, a4⟩

theorem attempt_sim {m : M P (LV P)} (hm : Same m) : Same (attemptM J m) := by
  intro T h h' hs eq σ
  obtain ⟨a1, a2, a3, a4⟩ := hm T _ _ hs eq σ
  unfold attemptM
  rw [Prg.exec_bind, Prg.exec_bind]
  revert a1 a2 a3 a4
  generalize (m h).exec eq σ = q
  generalize (m h').exec eq σ = q'
  obtain ⟨res, acts, σ1⟩ := q
  obtain ⟨res', acts', σ1'⟩ := q'
  intro a1 a2 a3 a4
  cases res <;> cases res' <;> simp only [SameRes] at a1
  · simp only [Prg.exec, List.append_nil]
    exact ⟨a1, a2, a3, a4⟩
  · simp only [Prg.exec, List.append_nil]
    exact ⟨⟨by rw [a1.1], a1.2⟩, a2, a3, a4⟩

/-- Runs of the same kind that start from similar memories start in similar memories, and own the same: nothing. -/
theorem Sim.begin {T : Bool} {h h' : H P} (hs : Sim T h h') (k : RK) : Sim true (beginRun k h) (beginRun k h') :=
  ⟨hs.prx, hs.objs, hs.nsrc, rfl, hs.log, hs.inits, ownInv_begin hs.own.ver k, ownInv_begin hs.own'.ver k, (fun h => by cases h), fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem inRun_sim {α : Type} (k : RK) {m : M P α} (hm : Same m) (ho : Ev OwnAt m) : Same (inRun k m) := by
  intro T h h' hs eq σ
  obtain ⟨a1, a2, a3, a4⟩ := hm true _ _ (hs.begin k) eq σ
  have b := Prg.All.exec eq σ _ (own_inRun k ho h hs.own)
  have b' := Prg.All.exec eq σ _ (own_inRun k ho h' hs.own')
  unfold inRun at b b' ⊢
  rw [Prg.exec_bind] at b b' ⊢
  rw [Prg.exec_bind]
  revert a1 a2 a3 a4 b b'
  generalize (m (beginRun k h)).exec eq σ = q
  generalize (m (beginRun k h')).exec eq σ = q'
  obtain ⟨res, acts, σ1⟩ := q
  obtain ⟨res', acts', σ1'⟩ := q'
  intro a1 a2 a3 a4 b b'
  have back : ∀ {h1 h1' : H P}, Sim true h1 h1' → OwnInv (backTo h h1) → OwnInv (backTo h' h1') → Sim T (backTo h h1) (backTo h' h1') :=
    fun hs1 o o' => ⟨hs1.prx, hs1.objs, hs1.nsrc, hs.untrack, hs1.log, hs1.inits, o, o', hs.loose, hs.tight⟩
  cases res <;> cases res' <;> simp only [SameRes] at a1
  all_goals
    simp only [Prg.exec, List.append_nil, Res.mem] at b b' ⊢
    exact ⟨⟨a1.1, back a1.2 b.1 b'.1⟩, a2, a3, fun _ => a4 rfl⟩

/-! ### Programs -/

/-- The operations that do the same from similar memories, and leave every proxy to its owner. -/
def SameOwn {α : Type} (m : M P α) : Prop := Same m ∧ Ev OwnAt m

theorem lg_sim (hE : EnvSame E) (hO : EnvOwn E) : Lg E J loaded (fun _ => True) (fun m => SameOwn m) :=
  have L := lg_own (J := J) (loaded := loaded) hO
  { pure := fun a => ⟨.pure a, L.pure a⟩
    typeError := ⟨.throw _, L.typeError⟩
    rangeError := ⟨.throw _, L.rangeError⟩
    bind := bind_known (Q := fun m => SameOwn m) ⟨.throw _, L.typeError⟩ (fun hm hf => ⟨.bind hm.1 (fun a => (hf a).1), (prm_own hO).bind (fun a => (hf a).2) hm.2⟩)
    getVar := fun s => ⟨getVar_sim s, L.getVar s⟩
    vGet := fun v k => ⟨vGet_sim hE v k, L.vGet v k⟩
    setVarX := fun s raw v => ⟨setVarX_sim s raw v, L.setVarX s raw v⟩
    setVal := fun o k v => ⟨setVal_sim hE o k v, L.setVal o k v⟩
    delVal := fun o k => ⟨delVal_sim o k, L.delVal o k⟩
    pushVal := fun o v => ⟨pushVal_sim hE o v, L.pushVal o v⟩
    objSet := fun i k v => ⟨fun _ _ _ hs => objSet_sim hs i k v, L.objSet i k v⟩
    stateVar := fun raw v => ⟨stateVar_sim raw v, L.stateVar raw v⟩
    alloc := fun arr => ⟨fun _ _ _ hs => alloc_sim hs _, L.alloc arr⟩
    print := fun s => ⟨fun _ _ _ hs => print_sim hs s, L.print s⟩
    untrack := fun hm => ⟨untrack_sim hm.1, L.untrack hm.2⟩
    attempt := fun hm => ⟨attempt_sim hm.1, L.attempt hm.2⟩
    inRun := fun c _ hm => ⟨inRun_sim _ hm.1 hm.2, L.inRun c trivial hm.2⟩ }

/-- Every program does the same from similar memories. -/
theorem evalT_sim (hE : EnvSame E) (hO : EnvOwn E) (n : Nat) (t : Tm P) (ρ : Rho P) : Same (evalT E J loaded n t ρ) :=
  ((lg_sim hE hO).evalT n t ρ (Tm.Der.all t) (RhoDer.all ρ)).1.1

theorem evalDs_sim (hE : EnvSame E) (hO : EnvOwn E) (n : Nat) (ds : List (Dl P)) (ρ : Rho P) : Same (evalDs E J loaded n ds ρ) :=
  ((lg_sim hE hO).evalDs n ds ρ (fun d _ => Dl.Der.all d) (RhoDer.all ρ)).1.1

/-! ### Modules and components -/

/-- The top level of a module (outside every reaction) and an instance script (in a new run of the effect of its component)
  start in similar memories. -/
theorem sim_start {h : H P} (hv : Versions h) : Sim false (endRun h) (beginRun .effect h) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨fun _ hs => absurd hs List.not_mem_nil, hv, fun hr => by cases hr⟩, ownInv_begin hv _,
    fun _ => ⟨.inl rfl, .inr rfl⟩, fun h => by cases h⟩

/-- **The declarations of a Svelte module behave as in a component** (req state.module.declarations). `ds` are any statements:
  state variables, functions that declare state variables, classes with state fields, constants, expressions that
  read and write them. Evaluated at the top level of a module, and as the instance script of a component, from the
  same memory, they leave the same bindings (or end with the same exception), perform the same writes, give all
  sources the same values, and leave similar memories: the same sources, proxies, objects and log. -/
theorem module_as_component (hE : EnvSame E) (hO : EnvOwn E) (n : Nat) (ds : List (Dl P)) (ρ : Rho P) {h : H P} (hv : Versions h) :
    RAt false (evalDs E J loaded n ds ρ (endRun h)) (evalDs E J loaded n ds ρ (beginRun .effect h)) :=
  evalDs_sim hE hO n ds ρ _ _ _ (sim_start hv)

/-- **Whatever uses the declarations later does the same** (req state.module.declarations): a run of a reaction of any kind, of
  a component of any mode, from the memories that the two evaluations left (`Sim`, at any later time), ends with the
  same result and the same writes, and reads the same sources with Get: the reaction has the same dependencies
  (`react_run_deps`). -/
theorem later_runs (hE : EnvSame E) (hO : EnvOwn E) {T : Bool} {h h' : H P} (hs : Sim T h h') (c : Option Mode) (k : RK) (n : Nat) (t : Tm P)
    (ρ : Rho P) : RAt true (bodyOf (kindIn (runesFlag loaded c) k) (evalT E J loaded n t ρ) h) (bodyOf (kindIn (runesFlag loaded c) k) (evalT E J loaded n t ρ) h') :=
  .bind (evalT_sim hE hO n t ρ _ _ _ (hs.begin _)) (fun _ _ _ hs => .ret hs)

/-- The same for event handlers. -/
theorem later_handlers (hE : EnvSame E) (hO : EnvOwn E) {T : Bool} {h h' : H P} (hs : Sim T h h') (n : Nat) (t : Tm P) (ρ : Rho P) :
    RAt false (handler E J loaded n t ρ (endRun h)) (handler E J loaded n t ρ (endRun h')) := by
  have h1 : Sim false (endRun h) (endRun h') :=
    ⟨hs.prx, hs.objs, hs.nsrc, rfl, hs.log, hs.inits, ⟨fun _ hs => absurd hs List.not_mem_nil, hs.own.ver, fun hr => by cases hr⟩,
      ⟨fun _ hs => absurd hs List.not_mem_nil, hs.own'.ver, fun hr => by cases hr⟩, fun _ => ⟨.inl rfl, .inl rfl⟩, fun h => by cases h⟩
  exact .bind (evalT_sim hE hO n t ρ _ _ _ h1) (fun _ _ _ hs => .ret hs)

end SvelteReactivity.Pkg04State06
