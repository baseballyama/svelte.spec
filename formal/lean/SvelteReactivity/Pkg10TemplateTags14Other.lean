/-
  Annex D.1, package 10-template-tags-14: a debug tag does not depend on state that is not an argument (req debug.rerun).

  * `Off y`: the signal `y` is not the source of a property and not the [[Version]] of a state proxy: a state variable or a derived.
  * `AvoidAt y`: no path of an operation reads `y` with a Get, if `y` is such a signal; it still is afterwards.
  * `avoid_collect`: the copies of the arguments, of any value and at any depth, read only sources of properties and versions of proxies, so no
    such signal but those that the arguments name is read.

  Clause references: sec-stateproxyget, sec-stateproxyhas, sec-stateproxyownkeys, sec-createpropertysource, sec-snapshot-clone.
-/
import SvelteReactivity.Pkg10TemplateTags14Flush

namespace SvelteReactivity.Pkg10TemplateTags14

open SvelteReactivity SvelteReactivity.Pkg04State11
open SvelteReactivity.StateExt hiding CSt
open SvelteReactivity.Pkg04State06 (Ev)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P]

/-- No path of the program reads `y` with a Get. -/
def NoGet {S α : Type} (y : Nat) : Prg S α → Prop
  | .ret _ => True
  | .get s k => s ≠ y ∧ ∀ v, NoGet y (k v)
  | .peek _ k => ∀ v, NoGet y (k v)
  | .set _ _ k => NoGet y k

theorem NoGet.tracked {S α : Type} {y : Nat} (eq : Nat → S → S → Bool) : ∀ (p : Prg S α) (σ : Nat → S), NoGet y p → y ∉ Prg.Act.tracked (p.exec eq σ).2.1
  | .ret _, _, _ => by simp [Prg.exec, Prg.Act.tracked]
  | .get s k, σ, h => by
    simp only [Prg.exec, Prg.Act.tracked, List.mem_cons, not_or]
    exact ⟨fun e => h.1 e.symm, NoGet.tracked eq (k (σ s)) σ (h.2 _)⟩
  | .peek s k, σ, h => NoGet.tracked eq (k (σ s)) σ (h _)
  | .set s v k, σ, h => NoGet.tracked eq k _ h

/-- The signal `y` exists, and is not the source of a property and not the [[Version]] of a state proxy. -/
def Off (y : Nat) (h : H P) : Prop := y < h.nsrc ∧ ∀ i r, prxAt h i = some r → r.version ≠ y ∧ ∀ ks ∈ r.sources, ks.2 ≠ y

theorem Off.same {y : Nat} {h h' : H P} (o : Off y h) (h1 : h'.nsrc = h.nsrc) (h2 : h'.prx = h.prx) : Off y h' :=
  ⟨by rw [h1]; exact o.1, fun i r hr => o.2 i r (by unfold prxAt at hr ⊢; rw [← h2]; exact hr)⟩

/-- The operation does not read `y` with a Get, `y` stays such a signal, and the result satisfies `Q`. -/
def AvoidQ (y : Nat) {α : Type} (Q : α → Prop) (h : H P) (p : Prg (SV P) (Res P α)) : Prop :=
  Off y h → NoGet y p ∧ p.All (fun r => match r with | .ok a h' => Off y h' ∧ Q a | .err _ h' => Off y h')

/-- The operation does not read `y` with a Get, and `y` stays such a signal. -/
def AvoidAt (y : Nat) {α : Type} (h : H P) (p : Prg (SV P) (Res P α)) : Prop := AvoidQ y (fun _ => True) h p

theorem NoGet.bind {S α β : Type} {y : Nat} {Q : α → Prop} {f : α → Prg S β} (hf : ∀ a, Q a → NoGet y (f a)) : ∀ (p : Prg S α), NoGet y p → p.All Q → NoGet y (p.bind f)
  | .ret a, _, h => hf a h
  | .get _ k, h, h2 => ⟨h.1, fun v => NoGet.bind hf (k v) (h.2 v) (h2 v)⟩
  | .peek _ k, h, h2 => fun v => NoGet.bind hf (k v) (h v) (h2 v)
  | .set _ _ k, h, h2 => NoGet.bind hf k h h2

section steps
variable {y : Nat} {α β : Type}

theorem AvoidQ.bind {Q : α → Prop} {R : β → Prop} {m : M P α} {f : α → M P β} {h : H P} (hf : ∀ a h', Q a → AvoidQ y R h' (f a h')) (hm : AvoidQ y Q h (m h)) :
    AvoidQ y R h (M.bind m f h) := by
  intro o
  obtain ⟨h1, h2⟩ := hm o
  refine ⟨NoGet.bind (fun r hr => ?_) _ h1 h2, Prg.All.bind (fun r hr => ?_) _ h2⟩
  · cases r with
    | ok a h' => exact (hf a h' hr.2 hr.1).1
    | err e h' => exact trivial
  · cases r with
    | ok a h' => exact (hf a h' hr.2 hr.1).2
    | err e h' => exact hr

theorem AvoidAt.bind {m : M P α} {f : α → M P β} (hf : ∀ a, Ev (AvoidAt y) (f a)) (hm : Ev (AvoidAt y) m) : Ev (AvoidAt y) (M.bind m f) :=
  fun h => AvoidQ.bind (fun a h' _ => hf a h') (hm h)

theorem AvoidAt.pure (a : α) : Ev (AvoidAt y) (M.pure a : M P α) := fun _ o => ⟨trivial, o, trivial⟩
theorem AvoidAt.throw (e : Err) : Ev (AvoidAt y) (M.throw e : M P α) := fun _ o => ⟨trivial, o⟩
theorem AvoidAt.getH : Ev (AvoidAt y) (M.getH : M P (H P)) := fun _ o => ⟨trivial, o, trivial⟩
theorem AvoidAt.peekS (s : Nat) : Ev (AvoidAt y) (M.peekS s : M P (SV P)) := fun _ o => ⟨fun _ => trivial, fun _ => ⟨o, trivial⟩⟩

theorem AvoidAt.getS {s : Nat} (hs : s ≠ y) : Ev (AvoidAt y) (M.getS s : M P (SV P)) := fun h o => by
  unfold M.getS
  split
  · exact ⟨fun _ => trivial, fun _ => ⟨o, trivial⟩⟩
  · exact ⟨⟨hs, fun _ => trivial⟩, fun _ => ⟨o, trivial⟩⟩

theorem AvoidAt.attempt {m : M P α} (hm : Ev (AvoidAt y) m) : Ev (AvoidAt y) (attempt m) := fun h o => by
  obtain ⟨h1, h2⟩ := hm h o
  exact ⟨NoGet.bind (Q := fun _ => True) (fun r _ => by cases r <;> exact trivial) _ h1 (Prg.All.imp (fun _ _ => trivial) _ h2),
    Prg.All.bind (fun r hr => by cases r with | ok a h' => exact ⟨hr.1, trivial⟩ | err e h' => exact ⟨hr, trivial⟩) _ h2⟩

theorem AvoidAt.untrack {m : M P α} (hm : Ev (AvoidAt y) m) : Ev (AvoidAt y) (untrack m) := fun h o => by
  obtain ⟨h1, h2⟩ := hm { h with untrack := true } (o.same rfl rfl)
  exact ⟨NoGet.bind (Q := fun _ => True) (fun r _ => by cases r <;> exact trivial) _ h1 (Prg.All.imp (fun _ _ => trivial) _ h2),
    Prg.All.bind (fun r hr => by cases r with | ok a h' => exact ⟨hr.1.same rfl rfl, trivial⟩ | err e h' => exact Off.same hr rfl rfl) _ h2⟩

/-- The source that CreatePropertySource creates is not `y`. -/
theorem AvoidQ.createProp (i : Nat) (k : PKey) (v : SV P) (h : H P) : AvoidQ y (fun s => s ≠ y) h (createProp i k v h) := by
  intro o
  have hne : h.nsrc ≠ y := fun e => Nat.lt_irrefl _ (e ▸ o.1)
  unfold StateExt.createProp StateExt.addSource M.newSrc
  simp only [M.bind, Prg.bind, M.pure]
  cases hr : prxAt h i with
  | none =>
    have : prxAt { h with nsrc := h.nsrc + 1, owned := h.owned, inits := h.inits ++ [(h.nsrc, v)] } i = none := hr
    simp only [this, Prg.bind, NoGet, Prg.All, true_and, Bool.false_eq_true, ite_false]
    exact ⟨⟨Nat.lt_succ_of_lt o.1, o.2⟩, hne⟩
  | some r =>
    simp only [show ∀ ow : List Nat, prxAt { h with nsrc := h.nsrc + 1, owned := ow, inits := h.inits ++ [(h.nsrc, v)] } i = some r from fun _ => hr, Prg.bind, NoGet, Prg.All, true_and]
    refine ⟨⟨Nat.lt_succ_of_lt o.1, fun j r' hj => ?_⟩, hne⟩
    by_cases hji : j = i
    · subst hji
      have e : prxAt (P := P) { h with nsrc := h.nsrc + 1, owned := (if ownAs h r.born = true then h.owned ++ [h.nsrc] else h.owned), inits := h.inits ++ [(h.nsrc, v)], prx := lset h.prx j { r with sources := r.sources ++ [(k, h.nsrc)] } } j =
        some { r with sources := r.sources ++ [(k, h.nsrc)] } := lset_self h.prx j _ r hr
      have e2 : r' = { r with sources := r.sources ++ [(k, h.nsrc)] } := by
        have := e.symm.trans hj; cases this; rfl
      subst e2
      obtain ⟨a, b⟩ := o.2 j r hr
      refine ⟨a, fun ks hk => ?_⟩
      rcases List.mem_append.1 hk with hk | hk
      · exact b ks hk
      · rw [List.mem_singleton.1 hk]; exact hne
    · refine o.2 j r' ?_
      have : (lset h.prx i { r with sources := r.sources ++ [(k, h.nsrc)] })[j]? = some r' := hj
      rw [lset_getElem?_ne _ _ _ _ hji] at this
      exact this

theorem AvoidAt.proxifyO (E : Env P) (own : Bool) (v : XJ P) : Ev (AvoidAt y) (proxifyO E own v) := fun h o => by
  have hne : h.nsrc ≠ y := fun e => Nat.lt_irrefl _ (e ▸ o.1)
  have key : ∀ (h' : H P) (r : PR P), h.nsrc < h'.nsrc → h'.prx = h.prx ++ [r] → (r.version ≠ y ∧ ∀ ks ∈ r.sources, ks.2 ≠ y) → Off y h' := by
    intro h' r h1 h2 h3
    refine ⟨Nat.lt_trans o.1 h1, fun j r' hj => ?_⟩
    unfold prxAt at hj
    rw [h2] at hj
    rcases Nat.lt_or_ge j h.prx.length with hl | hl
    · rw [List.getElem?_append_left hl] at hj; exact o.2 j r' hj
    · rw [List.getElem?_append_right hl] at hj
      have : r' = r := by
        have h4 := List.mem_of_getElem? hj
        exact List.mem_singleton.1 h4
      rw [this]; exact h3
  have hm : ∀ arr, AvoidAt y h (mkProxyO E own v arr h) := by
    intro arr _
    have hn1 : h.nsrc + 1 ≠ y := fun e => by have := o.1; omega
    cases arr <;>
      simp only [StateExt.mkProxyO, Pure.pure, Bind.bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, NoGet, Prg.All, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
    · exact key _ _ (Nat.lt_succ_self _) rfl ⟨by first | exact hne | exact hn1, by simp⟩
    · exact key _ _ (by simp only; omega) rfl ⟨by first | exact hne | exact hn1, by first | simpa using hne | simpa using hn1⟩
  unfold StateExt.proxifyO
  split
  · exact ⟨trivial, o, trivial⟩
  · split
    · exact hm _ o
    · exact hm _ o
    · exact ⟨trivial, o, trivial⟩
end steps

/-- The functions of the program (getters, `toJSON`, own iterators) do not read `y`: a `y` that a getter of an argument reads is part of its value. -/
def AvoidEnv (E : Env P) (y : Nat) : Prop := ∀ f t args, Ev (AvoidAt y) (E.fns f t args)

section ops
variable {E : Env P} {y : Nat} (hE : AvoidEnv E y)
include hE

theorem avoid_tGet (t : XJ P) (k : PKey) (recv : XJ P) : Ev (AvoidAt y) (tGet E t k recv) := by
  intro h
  have hc : ∀ d : Option (Desc P), Ev (AvoidAt y) (match d with
      | some (.data v _ _ _) => M.pure v
      | some (.acc (some g) _ _ _) => E.fns g recv []
      | _ => M.pure .undef) := by
    intro d
    rcases d with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩ <;> first | exact AvoidAt.pure _ | exact hE _ _ _
  simp only [StateExt.tGet]
  split <;> exact hc _ h

theorem avoid_initial (born : Nat) (t : XJ P) (k : PKey) (has : Bool) : Ev (AvoidAt y) (initial E born t k has) := by
  unfold StateExt.initial
  split
  · exact AvoidAt.bind (fun x => AvoidAt.bind (fun _ => AvoidAt.pure _) (fun h => AvoidAt.proxifyO E _ x h)) (avoid_tGet hE _ _ _)
  · exact AvoidAt.pure _

theorem src_ne {h : H P} (o : Off y h) {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} {s : Nat} (hs : srcOf r.sources k = some s) : s ≠ y :=
  (o.2 i r hr).2 _ (Rows46Gap.srcOf_mem _ _ _ hs)

theorem avoid_pget (i : Nat) (k : PKey) : Ev (AvoidAt y) (pget E i k) := by
  intro h o
  unfold StateExt.pget
  split
  · exact AvoidAt.pure _ h o
  · rename_i r hr
    dsimp only
    split
    · rename_i s hs
      exact AvoidAt.bind (fun _ => AvoidAt.pure _) (AvoidAt.getS (src_ne hE o hr hs)) h o
    · split
      · exact AvoidQ.bind (fun v h' _ => AvoidQ.bind (fun s h'' hs => AvoidAt.bind (fun _ => AvoidAt.pure _) (AvoidAt.getS hs) h'') (AvoidQ.createProp i k v h')) (avoid_initial hE _ _ _ _ h) o
      · exact avoid_tGet hE _ _ _ h o

theorem avoid_get (v : XJ P) (k : PKey) : Ev (AvoidAt y) (vGet E v k) := by
  unfold StateExt.vGet
  split
  · exact avoid_pget hE _ _
  · split
    · exact avoid_tGet hE _ _ _
    · exact avoid_tGet hE _ _ _
    · exact AvoidAt.pure _

theorem avoid_phas (i : Nat) (k : PKey) : Ev (AvoidAt y) (phas E i k) := by
  intro h o
  unfold phas
  split
  · exact AvoidAt.pure _ h o
  · rename_i r hr
    refine (?_ : AvoidAt y h (M.bind _ _ h)) o
    refine AvoidQ.bind (Q := fun _ => True) (fun has h1 _ => ?_) ?_
    · split
      · refine (?_ : AvoidAt y h1 (M.bind _ _ h1))
        refine AvoidQ.bind (Q := fun s => s ≠ y) (fun s h2 hs => AvoidAt.bind (fun _ => AvoidAt.pure _) (AvoidAt.getS hs) h2) ?_
        cases hs : srcOf r.sources k with
        | some s =>
          exact fun o1 => ⟨trivial, o1, src_ne hE o hr hs⟩
        | none => exact AvoidQ.bind (fun v h' _ => AvoidQ.createProp i k v h') (avoid_initial hE _ _ _ _ h1)
      · exact AvoidAt.pure _ h1
    · cases hs : srcOf r.sources k with
      | some s => exact AvoidAt.bind (fun _ => AvoidAt.pure _) (AvoidAt.peekS _) h
      | none => exact AvoidAt.pure _ h

theorem avoid_has (v : XJ P) (k : PKey) : Ev (AvoidAt y) (vHas E v k) := by
  intro h
  unfold vHas
  split
  · exact avoid_phas hE _ _ h
  · exact AvoidAt.pure _ h

theorem avoid_present (r : PR P) (h : H P) : ∀ ks : List PKey, Ev (AvoidAt y) (presentKeys r h ks)
  | [] => AvoidAt.pure _
  | k :: ks => by
    have hr : ∀ b : Bool, Ev (AvoidAt y) (M.bind (presentKeys r h ks) (fun rest => M.pure (if b then k :: rest else rest))) := fun b =>
      AvoidAt.bind (fun _ => AvoidAt.pure _) (avoid_present r h ks)
    simp only [presentKeys, M.bind_eq]
    cases srcOf r.sources k with
    | none => exact AvoidAt.bind hr (AvoidAt.pure _)
    | some s => exact AvoidAt.bind (fun _ => AvoidAt.bind hr (AvoidAt.pure _)) (AvoidAt.peekS _)

theorem avoid_added (h : H P) (t : XJ P) : ∀ l : List (PKey × Nat), Ev (AvoidAt y) (addedKeys E h t l)
  | [] => AvoidAt.pure _
  | (k, s) :: l => by
    simp only [addedKeys, M.bind_eq, M.pure_eq]
    exact AvoidAt.bind (fun _ => AvoidAt.bind (fun _ => AvoidAt.pure _) (avoid_added h t l)) (AvoidAt.peekS _)

theorem avoid_ownKeys (v : XJ P) : Ev (AvoidAt y) (vOwnKeys E v) := by
  intro h o
  unfold StateExt.vOwnKeys
  split
  · unfold StateExt.pownKeys
    split
    · exact AvoidAt.pure _ h o
    · rename_i r hr
      simp only [M.bind_eq, M.pure_eq]
      refine AvoidAt.bind (fun _ => AvoidAt.bind (fun _ => AvoidAt.bind (fun _ => ?_) (avoid_added hE _ _ _)) (avoid_present hE _ _ _)) (AvoidAt.getS (o.2 _ r hr).1) h o
      split
      · exact AvoidAt.pure _
      · exact AvoidAt.throw _
  · exact AvoidAt.pure _ h o

theorem avoid_gop (v : XJ P) (k : PKey) : Ev (AvoidAt y) (vGop E v k) := by
  intro h
  unfold StateExt.vGop
  split
  · simp only [StateExt.pgop, M.bind_eq, M.pure_eq]
    refine AvoidQ.bind (Q := fun _ => True) (fun _ h1 _ => AvoidQ.bind (Q := fun h' => Off y h') (fun h' h2 o => ?_) (fun o => ⟨trivial, o, o⟩)) (avoid_phas hE _ _ h)
    cases hr : prxAt h' _ with
    | none => exact AvoidAt.pure _ h2
    | some r =>
      have hc : ∀ res : Option (Desc P), Ev (AvoidAt y) (if E.inv.gop (tExt E r.target) (tGop E h'.objs r.target k) res = true then M.pure res else M.throw Err.typeError : M P (Option (Desc P))) := by
        intro res
        split
        · exact AvoidAt.pure _
        · exact AvoidAt.throw _
      cases hs : srcOf r.sources k with
      | none => simp only [hs]; exact AvoidAt.bind hc (AvoidAt.pure _) h2
      | some s =>
        simp only [hs]
        refine AvoidAt.bind (fun v => ?_) (AvoidAt.getS (src_ne hE o hr hs)) h2
        split
        · exact AvoidAt.bind hc (AvoidAt.pure _)
        · split <;> exact AvoidAt.bind hc (AvoidAt.pure _)
  · exact AvoidAt.pure _ h

theorem avoid_keysGo (v : XJ P) : ∀ ks : List PKey, Ev (AvoidAt y) (vKeys.go E v ks)
  | [] => AvoidAt.pure _
  | k :: ks => by
    simp only [vKeys.go, M.bind_eq]
    split
    · refine AvoidAt.bind (fun d => AvoidAt.bind (fun _ => ?_) (avoid_keysGo v ks)) (avoid_gop hE _ _)
      split <;> exact AvoidAt.pure _
    · exact avoid_keysGo v ks

theorem avoid_keys (v : XJ P) : Ev (AvoidAt y) (vKeys E v) := AvoidAt.bind (avoid_keysGo hE v) (avoid_ownKeys hE v)
end ops

section clone
variable {C : Ctx P} {y : Nat} (hE : AvoidEnv C.E y) (hS : ∀ a n, C.S.slot a = .sdate n → n ≠ y)
include hE hS

theorem looks_avoid : Looks C (AvoidAt y) where
  pure := AvoidAt.pure
  throw := AvoidAt.throw
  bind := AvoidAt.bind
  attempt := AvoidAt.attempt
  getH := AvoidAt.getH
  get := avoid_get hE
  has := avoid_has hE
  keys := avoid_keys hE
  date := fun v h => by
    unfold Pkg04State11.dateValue
    split
    · split
      · exact AvoidAt.pure _ h
      · exact AvoidAt.bind (fun _ => AvoidAt.pure _) (AvoidAt.peekS _) h
      · exact AvoidAt.pure _ h
    · exact AvoidAt.pure _ h
  time := fun v => by
    unfold Pkg04State11.getTime
    split
    · exact AvoidAt.bind (fun _ => AvoidAt.pure _) (hE _ _ _)
    · split
      · split
        · rename_i s hs
          exact AvoidAt.bind (fun _ => AvoidAt.pure _) (AvoidAt.getS (hS _ _ hs))
        · exact AvoidAt.pure _
      · exact AvoidAt.pure _
  fns := hE

/-- The copy of a value does not read `y`, whatever the value is. -/
theorem avoid_copy (md : Mode) (v : XJ P) : Ev (AvoidAt y) (copyOf C md v) := by
  have hs : Ev (AvoidAt y) (snapshotCall C [] v) := AvoidAt.bind (fun q h o => ⟨trivial, o.same rfl rfl, trivial⟩) (looks_clone (looks_avoid hE hS) _ _ _ _)
  cases md with
  | runes => exact hs
  | legacy => exact AvoidAt.untrack hs

/-- **The effect of a debug tag reads no signal but those that the arguments name and those of the state proxies that it copies** (req debug.rerun). `y` is a state variable
  or a derived (`Off`) that no argument reads (`ha`), no function of the program that the copies call reads (`hE`), and that holds no `SvelteDate` (`hS`). -/
theorem avoid_collect (md : Mode) : ∀ (args : List (Arg P)) (ps : List (PKey × XJ P)), (∀ a ∈ args, Ev (AvoidAt y) a.read) → Ev (AvoidAt y) (collect C md args ps)
  | [], ps, _ => AvoidAt.pure _
  | a :: as, ps, ha => AvoidAt.bind (fun _ => AvoidAt.bind (fun _ => avoid_collect md as _ (fun b hb => ha b (.tail _ hb))) (avoid_copy hE hS md _)) (ha a (.head _))
end clone

/-- An argument that names another variable does not read `y`. -/
theorem avoid_var {x y : Nat} (h : x ≠ y) : Ev (AvoidAt y) (getVar x : M P (XJ P)) := AvoidAt.bind (fun _ => AvoidAt.pure _) (AvoidAt.getS h)

end SvelteReactivity.Pkg10TemplateTags14
