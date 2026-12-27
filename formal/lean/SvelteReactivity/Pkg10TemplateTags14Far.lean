/-
  Annex D.1, package 10-template-tags-14: a debug tag does not depend on state that its arguments cannot reach (req debug.rerun), also when this state is in a state proxy.

  * `Near`: a set of values that is closed under what a snapshot can read, in a memory (`Inv`) and outside it (`Zone`), and that does not reach the signal `y`: `y` is no
    source and no [[Version]] of a state proxy in the set.
  * `Walk`: the path of an operation for given values of the signals performs no Set and does not read `y` with a Get.
  * `far_collect`: if the values of the arguments are in the set, the copies of the arguments, at any depth, do not read `y`.

  Clause references: sec-stateproxyget, sec-stateproxyhas, sec-stateproxyownkeys, sec-stateproxygetownproperty, sec-createstateproxy, sec-snapshot-clone.
-/
import SvelteReactivity.Pkg10TemplateTags14Flush

namespace SvelteReactivity.Pkg10TemplateTags14

open SvelteReactivity SvelteReactivity.Pkg04State11
open SvelteReactivity.StateExt hiding CSt
open SvelteReactivity.Pkg04State05 (cur)
open SvelteReactivity.Pkg06Props08 (CV seen lenJ)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P]

/-- For the values `σ` of the signals the program performs no Set, does not read `y` with a Get, and its result satisfies `Q`. -/
def Walk {S α : Type} (σ : Nat → S) (y : Nat) (Q : α → Prop) : Prg S α → Prop
  | .ret a => Q a
  | .get s k => s ≠ y ∧ Walk σ y Q (k (σ s))
  | .peek s k => Walk σ y Q (k (σ s))
  | .set _ _ _ => False

theorem Walk.bind {S α β : Type} {σ : Nat → S} {y : Nat} {R : α → Prop} {Q : β → Prop} {f : α → Prg S β} (hf : ∀ a, R a → Walk σ y Q (f a)) : ∀ (p : Prg S α), Walk σ y R p → Walk σ y Q (p.bind f)
  | .ret a, h => hf a h
  | .get s k, h => ⟨h.1, Walk.bind hf (k (σ s)) h.2⟩
  | .peek s k, h => Walk.bind hf (k (σ s)) h
  | .set _ _ _, h => h.elim

theorem Walk.exec {S α : Type} {σ : Nat → S} {y : Nat} {Q : α → Prop} (eq : Nat → S → S → Bool) : ∀ (p : Prg S α), Walk σ y Q p →
    y ∉ Prg.Act.tracked (p.exec eq σ).2.1 ∧ (p.exec eq σ).2.2 = σ ∧ Q (p.exec eq σ).1
  | .ret a, h => ⟨by simp [Prg.exec, Prg.Act.tracked], rfl, h⟩
  | .get s k, h => by
    obtain ⟨a, b, c⟩ := Walk.exec eq (k (σ s)) h.2
    refine ⟨?_, b, c⟩
    simp only [Prg.exec, Prg.Act.tracked, List.mem_cons, not_or]
    exact ⟨fun e => h.1 e.symm, a⟩
  | .peek s k, h => Walk.exec eq (k (σ s)) h
  | .set _ _ _, h => h.elim

/-- In the memory `h`, with the values `σ` of the signals, the set `N` of values is closed under what a snapshot reads, and does not reach `y`: a state proxy in it has a target in it, and the current
  value of each of its sources; neither its [[Version]] nor a source of it is `y`; the properties of an ordinary object in it, and the items of a Map or Set in it, are in it; the current values of the
  signals `V`, the state variables of the arguments, are in it, and `y` is none of them. -/
structure Inv (C : Ctx P) (N : XJ P → Prop) (V : Nat → Prop) (P0 : Nat) (σ : Nat → SV P) (y : Nat) (h : H P) : Prop where
  off : y < h.nsrc
  unset : ∀ s, h.nsrc ≤ s → σ s = .unset
  inits : ∀ q ∈ h.inits, q.1 < h.nsrc
  len : P0 ≤ h.prx.length
  prx : ∀ i r, prxAt h i = some r → N (.prx i) → N r.target ∧ r.version ≠ y ∧ ∀ ks ∈ r.sources, ks.2 ≠ y ∧ ks.2 < h.nsrc ∧ N (decode (cur h σ ks.2))
  ord : ∀ i arr ps n, N (.ho i) → h.objs[i]? = some (.ord arr ps n) → ∀ p ∈ ps, N p.2
  items : ∀ map i l, N (.ho i) → slotItems C map h (.ho i) = some l → ∀ x ∈ l, N x
  var : ∀ x, V x → x ≠ y ∧ x < h.nsrc ∧ N (decode (cur h σ x))
  old : ∀ i, N (.ho i) → i < h.objs.length
  held : ∀ i d, N (.ho i) → h.objs[i]? = some (.mapOf (.ho d)) ∨ h.objs[i]? = some (.setOf (.ho d)) → d < h.objs.length

/-- The operation performs no Set and does not read `y`, the set stays closed, and the result satisfies `Q`. -/
def NearAt (C : Ctx P) (N : XJ P → Prop) (V : Nat → Prop) (P0 : Nat) (σ : Nat → SV P) (y : Nat) {α : Type} (Q : H P → α → Prop) (m : M P α) : Prop :=
  ∀ h, Inv C N V P0 σ y h → Walk σ y (fun r : Res P α => match r with | .ok a h' => Inv C N V P0 σ y h' ∧ Q h' a | .err _ h' => Inv C N V P0 σ y h') (m h)

/-- The set of values is closed outside the memory: it has the primitives and the prototypes of ordinary objects, the values that a property of an object in it holds, the state proxy behind a user Proxy, and the
  items of a Map or Set; and the functions of the program (getters, `toJSON`, own iterators) return values of it for such values, perform no Set and do not read `y`. `P0` is the number of state proxies
  when the run starts: the state proxies that the run itself creates are for targets in the set. -/
structure Zone (C : Ctx P) (N : XJ P → Prop) (V : Nat → Prop) (P0 : Nat) (σ : Nat → SV P) (y : Nat) : Prop where
  undef : N .undef
  prim : ∀ p, N (.prim p)
  made : ∀ i, P0 ≤ i → N (.prx i)
  objP : N (.ext C.E.T.objProto)
  arrP : N (.ext C.E.T.arrProto)
  gop : ∀ a k v w e c, N (.ext a) → C.E.T.gop a k = some (.data v w e c) → N v
  inh : ∀ a k v w e c, N (.ext a) → C.E.T.inh a k = some (.data v w e c) → N v
  wrap : ∀ a i, N (.ext a) → proxyOf C.E (.ext a) = some i → N (.prx i)
  items : ∀ map h a l, N (.ext a) → slotItems C map h (.ext a) = some l → ∀ x ∈ l, N x
  time : ∀ a s, N (.ext a) → C.S.slot a = .sdate s → s ≠ y
  fns : ∀ f t args, N t → (∀ x ∈ args, N x) → NearAt C N V P0 σ y (fun _ r => N r) (C.E.fns f t args)
  iter : ∀ a f, N (.ext a) → C.S.iter a = some f → NearAt C N V P0 σ y (fun h r => ∀ x ∈ itemsOf h r, N x) (C.E.fns f (.ext a) [])

section far
variable {C : Ctx P} {N : XJ P → Prop} {V : Nat → Prop} {P0 : Nat} {σ : Nat → SV P} {y : Nat}

theorem Inv.congr {h h' : H P} (I : Inv C N V P0 σ y h) (h1 : h'.nsrc = h.nsrc) (h2 : h'.inits = h.inits) (h3 : h'.prx = h.prx) (h4 : h'.objs = h.objs) : Inv C N V P0 σ y h' := by
  obtain ⟨a, b, c, d, e, f, g, g1, g2, g3⟩ := I
  refine ⟨by rw [h1]; exact a, by rw [h1]; exact b, by rw [h1, h2]; exact c, by rw [h3]; exact d, fun i r hr => ?_, by rw [h4]; exact f, fun map i l => ?_, fun x hx => ?_, by rw [h4]; exact g2, by rw [h4]; exact g3⟩
  · have : prxAt h i = some r := by unfold prxAt at hr ⊢; rw [← h3]; exact hr
    have := e i r this
    unfold cur M.resolve at this ⊢
    rw [h1, h2]; exact this
  · have : slotItems C map h' (.ho i) = slotItems C map h (.ho i) := by simp only [slotItems, h4]
    rw [this]; exact g map i l
  · have := g1 x hx
    unfold cur M.resolve at this ⊢
    rw [h1, h2]; exact this

/-- New sources, and proxies that are new or have new sources. -/
theorem Inv.grow {h h' : H P} (I : Inv C N V P0 σ y h) (h1 : h.nsrc ≤ h'.nsrc) (h2 : h'.objs = h.objs) (ex : List (Nat × SV P)) (h3 : h'.inits = h.inits ++ ex) (h4 : ∀ q ∈ ex, h.nsrc ≤ q.1 ∧ q.1 < h'.nsrc)
    (h5 : h.prx.length ≤ h'.prx.length)
    (h6 : ∀ i r', prxAt h' i = some r' → N (.prx i) → (∃ r, prxAt h i = some r ∧ r'.target = r.target ∧ r'.version = r.version ∧
        ∀ ks ∈ r'.sources, ks ∈ r.sources ∨ (ks.2 ≠ y ∧ ks.2 < h'.nsrc ∧ N (decode (cur h' σ ks.2)))) ∨
      (N r'.target ∧ r'.version ≠ y ∧ ∀ ks ∈ r'.sources, ks.2 ≠ y ∧ ks.2 < h'.nsrc ∧ N (decode (cur h' σ ks.2)))) : Inv C N V P0 σ y h' := by
  have hc : ∀ s, s < h.nsrc → cur h' σ s = cur h σ s := fun s hs => by
    unfold cur M.resolve; rw [h3, Pkg04State05.initOf_append s h.nsrc hs _ _ (fun q hq => (h4 q hq).1)]
  refine ⟨Nat.lt_of_lt_of_le I.off h1, fun s hs => I.unset s (Nat.le_trans h1 hs), fun q hq => ?_, Nat.le_trans I.len h5, fun i r' hr hn => ?_, by rw [h2]; exact I.ord, fun map i l => ?_, fun x hx => ?_, by rw [h2]; exact I.old, by rw [h2]; exact I.held⟩
  · rw [h3] at hq
    rcases List.mem_append.1 hq with hq | hq
    · exact Nat.lt_of_lt_of_le (I.inits q hq) h1
    · exact (h4 q hq).2
  · rcases h6 i r' hr hn with ⟨r, e1, e2, e3, e4⟩ | g
    · obtain ⟨f1, f2, f3⟩ := I.prx i r e1 hn
      refine ⟨e2 ▸ f1, e3 ▸ f2, fun ks hk => (e4 ks hk).elim (fun hk => ?_) id⟩
      obtain ⟨g1, g2, g3⟩ := f3 ks hk
      exact ⟨g1, Nat.lt_of_lt_of_le g2 h1, by rw [hc _ g2]; exact g3⟩
    · exact g
  · have : slotItems C map h' (.ho i) = slotItems C map h (.ho i) := by simp only [slotItems, h2]
    rw [this]; exact I.items map i l
  · obtain ⟨a, b, c⟩ := I.var x hx
    exact ⟨a, Nat.lt_of_lt_of_le b h1, by rw [hc x b]; exact c⟩

abbrev NAt (C : Ctx P) (N : XJ P → Prop) (V : Nat → Prop) (P0 : Nat) (σ : Nat → SV P) (y : Nat) {α : Type} (Q : H P → α → Prop) (h : H P) (p : Prg (SV P) (Res P α)) : Prop :=
  Inv C N V P0 σ y h → Walk σ y (fun r : Res P α => match r with | .ok a h' => Inv C N V P0 σ y h' ∧ Q h' a | .err _ h' => Inv C N V P0 σ y h') p

section steps
variable {α β : Type}

theorem NAt.bind {Q : H P → α → Prop} {R : H P → β → Prop} {m : M P α} {f : α → M P β} {h : H P} (hf : ∀ a h', Q h' a → NAt C N V P0 σ y R h' (f a h')) (hm : NAt C N V P0 σ y Q h (m h)) :
    NAt C N V P0 σ y R h (M.bind m f h) := fun I =>
  Walk.bind (fun r hr => by cases r with | ok a h' => exact hf a h' hr.2 hr.1 | err e h' => exact hr) _ (hm I)

theorem NearAt.bind {Q : H P → α → Prop} {R : H P → β → Prop} {m : M P α} {f : α → M P β} (hf : ∀ a, (∃ h', Q h' a) → NearAt C N V P0 σ y R (f a)) (hm : NearAt C N V P0 σ y Q m) :
    NearAt C N V P0 σ y R (M.bind m f) := fun h => NAt.bind (fun a h' q => hf a ⟨h', q⟩ h') (hm h)

theorem NearAt.pure {Q : H P → α → Prop} {a : α} (h : ∀ h', Q h' a) : NearAt C N V P0 σ y Q (M.pure a : M P α) := fun h' I => ⟨I, h h'⟩
theorem NearAt.throw {Q : H P → α → Prop} (e : Err) : NearAt C N V P0 σ y Q (M.throw e : M P α) := fun _ I => I
theorem Walk.imp {S α : Type} {σ : Nat → S} {y : Nat} {Q R : α → Prop} (h : ∀ a, Q a → R a) : ∀ (p : Prg S α), Walk σ y Q p → Walk σ y R p
  | .ret a, w => h a w
  | .get s k, w => ⟨w.1, Walk.imp h (k (σ s)) w.2⟩
  | .peek s k, w => Walk.imp h (k (σ s)) w
  | .set _ _ _, w => w.elim

theorem NearAt.imp {Q R : H P → α → Prop} (hq : ∀ h a, Q h a → R h a) {m : M P α} (hm : NearAt C N V P0 σ y Q m) : NearAt C N V P0 σ y R m := fun h I =>
  Walk.imp (fun r hr => by cases r with | ok a h' => exact ⟨hr.1, hq _ _ hr.2⟩ | err e h' => exact hr) _ (hm h I)
theorem NearAt.any {m : M P α} {Q : H P → α → Prop} (hm : NearAt C N V P0 σ y Q m) : NearAt C N V P0 σ y (fun _ _ => True) m := hm.imp (fun _ _ _ => trivial)

theorem NearAt.peekS (s : Nat) : NearAt C N V P0 σ y (fun _ _ => True) (M.peekS s : M P (SV P)) := fun _ I => ⟨I, trivial⟩

/-- The read of a signal gives its current value. -/
theorem NAt.getS {s : Nat} (hs : s ≠ y) (h : H P) : NAt C N V P0 σ y (fun _ v => v = cur h σ s) h (M.getS s h) := fun I => by
  unfold M.getS
  split
  · exact ⟨I, rfl⟩
  · exact ⟨hs, I, rfl⟩

theorem NearAt.getS {s : Nat} (hs : s ≠ y) : NearAt C N V P0 σ y (fun _ _ => True) (M.getS s : M P (SV P)) := fun h I =>
  Walk.imp (fun r hr => by cases r with | ok a h' => exact ⟨hr.1, trivial⟩ | err e h' => exact hr) _ (NAt.getS hs h I)

theorem NearAt.attempt {Q : H P → α → Prop} {m : M P α} (hm : NearAt C N V P0 σ y Q m) : NearAt C N V P0 σ y (fun _ r => ∀ a, r = some a → ∃ h, Q h a) (attempt m) := fun h I =>
  Walk.bind (fun r hr => by
    cases r with
    | ok a h' => exact ⟨hr.1, fun b e => by cases e; exact ⟨h', hr.2⟩⟩
    | err e h' => exact ⟨hr, fun b e => by cases e⟩) _ (hm h I)

theorem NearAt.untrack {Q : α → Prop} {m : M P α} (hm : NearAt C N V P0 σ y (fun _ => Q) m) : NearAt C N V P0 σ y (fun _ => Q) (untrack m) := fun h I =>
  Walk.bind (fun r hr => by
    cases r with
    | ok a h' => exact ⟨hr.1.congr rfl rfl rfl rfl, hr.2⟩
    | err e h' => exact Inv.congr hr rfl rfl rfl rfl) _ (hm { h with untrack := true } (I.congr rfl rfl rfl rfl))
end steps

/-- The current value of a source that no Set has written is its initial value. -/
theorem cur_last {h' : H P} {L : List (Nat × SV P)} {s : Nat} {v : SV P} (h1 : h'.inits = L ++ [(s, v)]) (h2 : ∀ q ∈ L, q.1 ≠ s) (h3 : σ s = .unset) : cur h' σ s = v := by
  unfold cur M.resolve
  rw [h3, h1]
  exact initOf_append_fresh L s v h2

theorem Inv.ne {h : H P} (I : Inv C N V P0 σ y h) : h.nsrc ≠ y := fun e => Nat.lt_irrefl _ (e ▸ I.off)

/-- CreatePropertySource with a value of the set. -/
theorem near_createProp (i : Nat) (k : PKey) (v : SV P) (hv : N (decode v)) (h : H P) : NAt C N V P0 σ y (fun h' s => s ≠ y ∧ N (decode (cur h' σ s))) h (createProp i k v h) := by
  intro I
  have hu : σ h.nsrc = .unset := I.unset _ (Nat.le_refl _)
  have hi : ∀ q ∈ h.inits, q.1 ≠ h.nsrc := fun q hq => Nat.ne_of_lt (I.inits q hq)
  have hex : ∀ q ∈ [(h.nsrc, v)], h.nsrc ≤ q.1 ∧ q.1 < h.nsrc + 1 := fun q hq => by rw [List.mem_singleton.1 hq]; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  unfold StateExt.createProp StateExt.addSource M.newSrc
  simp only [M.bind, Prg.bind, M.pure]
  cases hr : prxAt h i with
  | none =>
    simp only [show ∀ ow : List Nat, prxAt { h with nsrc := h.nsrc + 1, owned := ow, inits := h.inits ++ [(h.nsrc, v)] } i = none from fun _ => hr, Prg.bind, Walk]
    refine ⟨I.grow (Nat.le_succ _) rfl [(h.nsrc, v)] rfl hex (Nat.le_refl _) (fun j r' hj _ => .inl ⟨r', hj, rfl, rfl, fun _ h => .inl h⟩), I.ne, ?_⟩
    rw [cur_last rfl hi hu]; exact hv
  | some r =>
    simp only [show ∀ ow : List Nat, prxAt { h with nsrc := h.nsrc + 1, owned := ow, inits := h.inits ++ [(h.nsrc, v)] } i = some r from fun _ => hr, Prg.bind, Walk]
    refine ⟨I.grow (Nat.le_succ _) rfl [(h.nsrc, v)] rfl hex (by simp [lset_length]) (fun j r' hj _ => ?_), I.ne, ?_⟩
    · by_cases hji : j = i
      · subst hji
        have e2 : r' = { r with sources := r.sources ++ [(k, h.nsrc)] } := by
          have := (lset_self h.prx j { r with sources := r.sources ++ [(k, h.nsrc)] } r hr).symm.trans hj
          cases this; rfl
        subst e2
        refine .inl ⟨r, hr, rfl, rfl, fun ks hk => ?_⟩
        rcases List.mem_append.1 hk with hk | hk
        · exact .inl hk
        · rw [List.mem_singleton.1 hk]
          exact .inr ⟨I.ne, Nat.lt_succ_self _, by rw [cur_last rfl hi hu]; exact hv⟩
      · refine .inl ⟨r', ?_, rfl, rfl, fun _ h => .inl h⟩
        have : (lset h.prx i { r with sources := r.sources ++ [(k, h.nsrc)] })[j]? = some r' := hj
        rw [lset_getElem?_ne _ _ _ _ hji] at this
        exact this
    · rw [cur_last rfl hi hu]; exact hv

section zone
variable (Z : Zone C N V P0 σ y)
include Z

theorem near_proxifyO (own : Bool) (v : XJ P) (hv : N v) : NearAt C N V P0 σ y (fun _ r => N r) (proxifyO C.E own v) := by
  intro h I
  have hu : σ h.nsrc = .unset := I.unset _ (Nat.le_refl _)
  have hu1 : σ (h.nsrc + 1) = .unset := I.unset _ (Nat.le_succ _)
  have hi : ∀ q ∈ h.inits, q.1 ≠ h.nsrc := fun q hq => Nat.ne_of_lt (I.inits q hq)
  have hn1 : h.nsrc + 1 ≠ y := fun e => by have := I.off; omega
  have key : ∀ (h' : H P) (r : PR P) (ex : List (Nat × SV P)), h.nsrc ≤ h'.nsrc → h'.objs = h.objs → h'.inits = h.inits ++ ex → (∀ q ∈ ex, h.nsrc ≤ q.1 ∧ q.1 < h'.nsrc) → h'.prx = h.prx ++ [r] →
      (N r.target ∧ r.version ≠ y ∧ ∀ ks ∈ r.sources, ks.2 ≠ y ∧ ks.2 < h'.nsrc ∧ N (decode (cur h' σ ks.2))) → Inv C N V P0 σ y h' ∧ N (.prx h.prx.length) := by
    intro h' r ex h1 h2 h3 h4 h5 h6
    refine ⟨I.grow h1 h2 ex h3 h4 (by rw [h5]; simp) (fun j r' hj _ => ?_), Z.made _ I.len⟩
    unfold prxAt at hj
    rw [h5] at hj
    rcases Nat.lt_or_ge j h.prx.length with hl | hl
    · rw [List.getElem?_append_left hl] at hj; exact .inl ⟨r', hj, rfl, rfl, fun _ h => .inl h⟩
    · rw [List.getElem?_append_right hl] at hj
      rw [List.mem_singleton.1 (List.mem_of_getElem? hj)]; exact .inr h6
  have hm : ∀ arr, NAt C N V P0 σ y (fun _ r => N r) h (mkProxyO C.E own v arr h) := by
    intro arr _
    cases arr <;>
      simp only [StateExt.mkProxyO, Pure.pure, Bind.bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Walk, Bool.false_eq_true, ↓reduceIte]
    · exact key _ _ [(h.nsrc, .ver 0)] (Nat.le_succ _) rfl rfl (fun q hq => by rw [List.mem_singleton.1 hq]; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩) rfl ⟨hv, I.ne, fun _ h => by cases h⟩
    · refine key _ _ [(h.nsrc, .ver 0), (h.nsrc + 1, _)] (by simp only; omega) rfl (List.append_assoc _ _ _) (fun q hq => ?_) rfl ⟨hv, I.ne, fun ks hk => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact ⟨by simp only; omega, by simp only; omega⟩
      · rw [List.mem_singleton.1 hk]
        refine ⟨hn1, by simp only; omega, ?_⟩
        rw [cur_last (L := h.inits ++ [(h.nsrc, .ver 0)]) rfl (fun q hq => ?_) hu1]
        · exact Z.prim _
        · rcases List.mem_append.1 hq with hq | hq
          · have := I.inits q hq; omega
          · rw [List.mem_singleton.1 hq]; simp only; omega
  unfold StateExt.proxifyO
  split
  · exact ⟨I, hv⟩
  · split
    · exact hm _ I
    · exact hm _ I
    · exact ⟨I, hv⟩

/-- The value of a data property of an object of the set, or of its prototype chain. -/
theorem near_gop {h : H P} (I : Inv C N V P0 σ y h) {t : XJ P} (ht : N t) {k : PKey} {v : XJ P} {w e c : Bool} (hd : tGop C.E h.objs t k = some (.data v w e c)) : N v := by
  unfold tGop at hd
  split at hd
  · exact Z.gop _ _ _ _ _ _ ht hd
  · split at hd
    · rename_i arr ps n ho
      split at hd
      · simp only [Option.some.injEq, Desc.data.injEq] at hd
        rw [← hd.1]; exact Z.prim _
      · obtain ⟨x, h1, h2⟩ := Option.map_eq_some_iff.1 hd
        simp only [Desc.data.injEq] at h2
        rw [← h2.1]
        exact I.ord _ _ _ _ ht ho _ (propOf_key h1)
    · cases hd
  · cases hd

theorem near_inh {h : H P} {t : XJ P} (ht : N t) {k : PKey} {v : XJ P} {w e c : Bool} (hd : tInh C.E h.objs t k = some (.data v w e c)) : N v := by
  have hp : ∀ i, N (.ext (hoProto C.E h.objs i)) := fun i => by
    unfold hoProto; split
    · exact Z.arrP
    · exact Z.objP
  unfold tInh at hd
  split at hd
  · exact Z.inh _ _ _ _ _ _ ht hd
  · split at hd
    · cases hd
    · split at hd
      · rename_i d hg
        cases hd; exact Z.gop _ _ _ _ _ _ (hp _) hg
      · exact Z.inh _ _ _ _ _ _ (hp _) hd
  · cases hd

theorem near_tGet {t recv : XJ P} (ht : N t) (hr : N recv) (k : PKey) : NearAt C N V P0 σ y (fun _ r => N r) (tGet C.E t k recv) := by
  intro h I
  have hc : ∀ d : Option (Desc P), (∀ v w e c, d = some (.data v w e c) → N v) → NearAt C N V P0 σ y (fun _ r => N r) (match d with
      | some (.data v _ _ _) => M.pure v
      | some (.acc (some g) _ _ _) => C.E.fns g recv []
      | _ => M.pure .undef) := by
    intro d hd
    rcases d with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩
    · exact .pure (fun _ => Z.undef)
    · exact .pure (fun _ => hd _ _ _ _ rfl)
    · exact .pure (fun _ => Z.undef)
    · exact Z.fns _ _ _ hr (fun _ h => by cases h)
  simp only [StateExt.tGet]
  split
  · rename_i d hg
    exact hc _ (fun v w e c e1 => near_gop Z I ht (hg.trans e1)) h I
  · exact hc _ (fun v w e c e1 => near_inh Z ht e1) h I

theorem near_initial (born : Nat) {t : XJ P} (ht : N t) (k : PKey) (has : Bool) : NearAt C N V P0 σ y (fun _ v => N (decode v)) (initial C.E born t k has) := by
  unfold StateExt.initial
  split
  · exact NearAt.bind (fun x hx => NearAt.bind (fun z hz => .pure (fun _ => hz.elim (fun _ h => h))) (fun h => near_proxifyO Z _ x (hx.elim (fun _ h => h)) h)) (near_tGet Z ht ht _)
  · exact .pure (fun _ => Z.undef)

theorem near_pget {i : Nat} (hi : N (.prx i)) (k : PKey) : NearAt C N V P0 σ y (fun _ r => N r) (pget C.E i k) := by
  intro h I
  unfold StateExt.pget
  split
  · exact ⟨I, Z.undef⟩
  · rename_i r hr
    obtain ⟨a, b, c⟩ := I.prx i r hr hi
    dsimp only
    split
    · rename_i s hs
      obtain ⟨c1, _, c2⟩ := c _ (Rows46Gap.srcOf_mem _ _ _ hs)
      exact NAt.bind (fun v h' hv => NearAt.pure (fun _ => by rw [hv]; exact c2) h') (.getS c1 h) I
    · split
      · refine NAt.bind (fun v h' hv => NAt.bind (fun s h'' hs => ?_) (near_createProp i k v hv h')) (near_initial Z _ a _ _ h) I
        exact NAt.bind (fun v h' hv => NearAt.pure (fun _ => by rw [hv]; exact hs.2) h') (.getS hs.1 h'')
      · exact near_tGet Z a hi _ h I

theorem near_get {v : XJ P} (hv : N v) (k : PKey) : NearAt C N V P0 σ y (fun _ r => N r) (vGet C.E v k) := by
  unfold StateExt.vGet
  split
  · rename_i i hp
    refine near_pget Z ?_ _
    cases v with
    | prx j => cases hp; exact hv
    | ext a => exact Z.wrap a i hv hp
    | _ => cases hp
  · split
    · exact near_tGet Z hv hv _
    · exact near_tGet Z hv hv _
    · exact .pure (fun _ => Z.undef)

/-- The state proxy that a value of the set is, or that its [[HasProperty]] reaches, is in the set. -/
theorem Zone.via {v : XJ P} (hv : N v) {i : Nat} (hp : proxyOf C.E v = some i) : N (.prx i) := by
  cases v with
  | prx j => cases hp; exact hv
  | ext a => exact Z.wrap a i hv hp
  | _ => cases hp

/-- The operation does not depend on `y`. -/
abbrev Blind (C : Ctx P) (N : XJ P → Prop) (V : Nat → Prop) (P0 : Nat) (σ : Nat → SV P) (y : Nat) {α : Type} (m : M P α) : Prop := NearAt C N V P0 σ y (fun _ _ => True) m

theorem near_phas {i : Nat} (hi : N (.prx i)) (k : PKey) : Blind C N V P0 σ y (phas C.E i k) := by
  intro h I
  unfold phas
  split
  · exact ⟨I, trivial⟩
  · rename_i r hr
    obtain ⟨a, b, c⟩ := I.prx i r hr hi
    refine (?_ : NAt C N V P0 σ y (fun _ _ => True) h (M.bind _ _ h)) I
    refine NAt.bind (Q := fun _ _ => True) (fun has h1 _ => ?_) ?_
    · split
      · refine (?_ : NAt C N V P0 σ y (fun _ _ => True) h1 (M.bind _ _ h1))
        refine NAt.bind (Q := fun _ s => s ≠ y) (fun s h2 hs => NAt.bind (fun _ h' _ => NearAt.pure (fun _ => trivial) h') (.getS hs h2)) ?_
        cases hs : srcOf r.sources k with
        | some s => exact fun I1 => ⟨I1, (c _ (Rows46Gap.srcOf_mem _ _ _ hs)).1⟩
        | none => exact NAt.bind (fun v h' hv I1 => Walk.imp (fun q hq => by cases q with | ok a h' => exact ⟨hq.1, hq.2.1⟩ | err e h' => exact hq) _ (near_createProp i k v hv h' I1)) (near_initial Z _ a _ _ h1)
      · exact NearAt.pure (fun _ => trivial) h1
    · cases hs : srcOf r.sources k with
      | some s => exact NAt.bind (fun _ h' _ => NearAt.pure (fun _ => trivial) h') (NearAt.peekS _ h)
      | none => exact NearAt.pure (fun _ => trivial) h

theorem near_has {v : XJ P} (hv : N v) (k : PKey) : Blind C N V P0 σ y (vHas C.E v k) := by
  intro h
  unfold vHas
  split
  · rename_i i hp; exact near_phas Z (Z.via hv hp) _ h
  · exact NearAt.pure (fun _ => trivial) h

omit Z in
theorem near_present (r : PR P) (h : H P) : ∀ ks : List PKey, Blind C N V P0 σ y (presentKeys r h ks)
  | [] => .pure (fun _ => trivial)
  | k :: ks => by
    have hr : ∀ b : Bool, Blind C N V P0 σ y (M.bind (presentKeys r h ks) (fun rest => M.pure (if b then k :: rest else rest))) := fun b =>
      .bind (fun _ _ => .pure (fun _ => trivial)) (near_present r h ks)
    simp only [presentKeys, M.bind_eq]
    cases srcOf r.sources k with
    | none => exact NearAt.bind (Q := fun _ _ => True) (fun b _ => hr b) (.pure (fun _ => trivial))
    | some s => exact .bind (fun _ _ => NearAt.bind (Q := fun _ _ => True) (fun b _ => hr b) (.pure (fun _ => trivial))) (.peekS _)

omit Z in
theorem near_added (h : H P) (t : XJ P) : ∀ l : List (PKey × Nat), Blind C N V P0 σ y (addedKeys C.E h t l)
  | [] => .pure (fun _ => trivial)
  | (k, s) :: l => by
    simp only [addedKeys, M.bind_eq, M.pure_eq]
    exact .bind (fun _ _ => .bind (fun _ _ => .pure (fun _ => trivial)) (near_added h t l)) (.peekS _)

theorem near_ownKeys {v : XJ P} (hv : N v) : Blind C N V P0 σ y (vOwnKeys C.E v) := by
  intro h I
  unfold StateExt.vOwnKeys
  split
  · rename_i i hp
    unfold StateExt.pownKeys
    split
    · exact ⟨I, trivial⟩
    · rename_i r hr
      simp only [M.bind_eq, M.pure_eq]
      refine NAt.bind (fun _ h' _ => ?_) (.getS (I.prx _ r hr (Z.via hv hp)).2.1 h) I
      refine NearAt.bind (fun _ _ => .bind (fun _ _ => ?_) (near_added _ _ _)) (near_present _ _ _) h'
      split
      · exact .pure (fun _ => trivial)
      · exact .throw _
  · exact ⟨I, trivial⟩

theorem near_vgop {v : XJ P} (hv : N v) (k : PKey) : Blind C N V P0 σ y (vGop C.E v k) := by
  intro h
  unfold StateExt.vGop
  split
  · rename_i i hp
    have hi := Z.via hv hp
    simp only [StateExt.pgop, M.bind_eq, M.pure_eq]
    refine NAt.bind (fun _ h1 _ => NAt.bind (Q := fun _ h' => Inv C N V P0 σ y h') (fun h' h2 I' => ?_) (fun I => ⟨I, I⟩)) (near_phas Z hi _ h)
    cases hr : prxAt h' i with
    | none => exact NearAt.pure (fun _ => trivial) h2
    | some r =>
      have hc : ∀ res : Option (Desc P), Blind C N V P0 σ y (if C.E.inv.gop (tExt C.E r.target) (tGop C.E h'.objs r.target k) res = true then M.pure res else M.throw Err.typeError : M P (Option (Desc P))) := by
        intro res
        split
        · exact .pure (fun _ => trivial)
        · exact .throw _
      cases hs : srcOf r.sources k with
      | none => simp only [hs]; exact NearAt.bind (Q := fun _ _ => True) (fun b _ => hc b) (.pure (fun _ => trivial)) h2
      | some s =>
        simp only [hs]
        refine NAt.bind (fun v h3 _ => (?_ : Blind C N V P0 σ y _) h3) (.getS ((I'.prx i r hr hi).2.2 _ (Rows46Gap.srcOf_mem _ _ _ hs)).1 h2)
        split
        · exact NearAt.bind (Q := fun _ _ => True) (fun b _ => hc b) (.pure (fun _ => trivial))
        · split <;> exact NearAt.bind (Q := fun _ _ => True) (fun b _ => hc b) (.pure (fun _ => trivial))
  · exact NearAt.pure (fun _ => trivial) h

theorem near_keysGo {v : XJ P} (hv : N v) : ∀ ks : List PKey, Blind C N V P0 σ y (vKeys.go C.E v ks)
  | [] => .pure (fun _ => trivial)
  | k :: ks => by
    simp only [vKeys.go, M.bind_eq]
    split
    · refine .bind (fun d _ => .bind (fun _ _ => ?_) (near_keysGo hv ks)) (near_vgop Z hv _)
      split <;> exact .pure (fun _ => trivial)
    · exact near_keysGo hv ks

theorem near_keys {v : XJ P} (hv : N v) : Blind C N V P0 σ y (vKeys C.E v) := .bind (fun _ _ => near_keysGo Z hv _) (near_ownKeys Z hv)

/-! ### The steps of Clone and of structured cloning -/

theorem near_iterate (map : Bool) {v : XJ P} (hv : N v) : NearAt C N V P0 σ y (fun _ l => ∀ x ∈ l, N x) (iterate C map v) := by
  intro h I
  unfold Pkg04State11.iterate
  split
  · rename_i f hf
    cases v with
    | ext a =>
      refine NAt.bind (Q := fun h' r => ∀ x ∈ itemsOf h' r, N x) (fun r h' hr => fun I' => ⟨I', hr⟩) (Z.iter a f hv hf h) I
    | _ => cases hf
  · split
    · rename_i l hl
      cases v with
      | ext a => exact ⟨I, Z.items map h a l hv hl⟩
      | ho i => exact ⟨I, I.items map i l hv hl⟩
      | _ => cases map <;> simp [slotItems, mapData, setData] at hl
    · exact I

theorem near_noDate {v : XJ P} (hv : N v) : Blind C N V P0 σ y (noDate C v) := by
  unfold Pkg04State11.noDate
  split
  · exact .bind (fun _ _ => .pure (fun _ => trivial)) (Z.fns _ _ _ hv (fun _ h => by cases h))
  · exact .throw _

theorem near_dateValue (v : XJ P) : Blind C N V P0 σ y (dateValue C v) := by
  intro h I
  unfold Pkg04State11.dateValue
  split
  · split
    · exact ⟨I, trivial⟩
    · exact NearAt.bind (fun _ _ => .pure (fun _ => trivial)) (.peekS _) h I
    · exact ⟨I, trivial⟩
  · exact ⟨I, trivial⟩

theorem near_getTime {v : XJ P} (hv : N v) : Blind C N V P0 σ y (getTime C v) := by
  unfold Pkg04State11.getTime
  split
  · exact .bind (fun _ _ => .pure (fun _ => trivial)) (Z.fns _ _ _ hv (fun _ h => by cases h))
  · split
    · split
      · rename_i a _ _ s hs
        exact .bind (fun _ _ => .pure (fun _ => trivial)) (NearAt.getS (Z.time a s hv hs))
      · exact .pure (fun _ => trivial)
    · exact .pure (fun _ => trivial)

theorem near_callFn (f : XJ P) {this : XJ P} (hv : N this) : NearAt C N V P0 σ y (fun _ r => N r) (callFn C f this) := by
  unfold Pkg04State11.callFn
  split
  · split
    · exact Z.fns _ _ _ hv (fun _ h => by cases h)
    · exact .throw _
  · exact .throw _

theorem near_json {v : XJ P} (hv : N v) : NearAt C N V P0 σ y (fun _ r => ∀ x, r = some x → N x) (jsonOf C v) := by
  unfold Pkg04State11.jsonOf
  split
  · refine .bind (fun f _ => ?_) (near_get Z hv _)
    split
    · exact .bind (fun g _ => .bind (fun r hr => .pure (fun _ x e => by cases e; exact hr.elim (fun _ h => h))) (near_callFn Z g hv)) (near_get Z hv _)
    · exact .pure (fun _ x e => by cases e)
  · exact .pure (fun _ x e => by cases e)

theorem near_lenOf (arr : Bool) {v : XJ P} (hv : N v) : Blind C N V P0 σ y (lenOf C arr v) := by
  unfold Pkg04State11.lenOf
  split
  · exact .bind (fun _ _ => .pure (fun _ => trivial)) (near_get Z hv _)
  · exact .pure (fun _ => trivial)

omit Z in
theorem near_serList {rc : XJ P → SSt P → M P (Option (CV P × SSt P))} (hr : ∀ x st, N x → Blind C N V P0 σ y (rc x st)) : ∀ (l : List (XJ P)) (st : SSt P), (∀ x ∈ l, N x) → Blind C N V P0 σ y (serList rc l st)
  | [], st, _ => .pure (fun _ => trivial)
  | x :: xs, st, hl => by
    refine .bind (fun r _ => ?_) (hr _ _ (hl x (.head _)))
    split
    · exact .pure (fun _ => trivial)
    · refine .bind (fun r _ => ?_) (near_serList hr _ _ (fun z hz => hl z (.tail _ hz)))
      split <;> exact .pure (fun _ => trivial)

theorem near_serKeys {rc : XJ P → SSt P → M P (Option (CV P × SSt P))} (hr : ∀ x st, N x → Blind C N V P0 σ y (rc x st)) {v : XJ P} (hv : N v) : ∀ (l : List PKey) (st : SSt P), Blind C N V P0 σ y (serKeys C rc v l st)
  | [], st => .pure (fun _ => trivial)
  | x :: xs, st => by
    refine .bind (fun r hx => ?_) (NearAt.attempt (near_get Z hv _))
    split
    · exact .pure (fun _ => trivial)
    · rename_i z
      have hz : N z := hx.elim (fun _ h => (h z rfl).elim (fun _ h => h))
      refine .bind (fun r _ => ?_) (hr _ _ hz)
      split
      · exact .pure (fun _ => trivial)
      · refine .bind (fun r _ => ?_) (near_serKeys hr hv _ _)
        split <;> exact .pure (fun _ => trivial)

/-- The entries of a Map and the elements of a Set of the set are in the set. -/
theorem near_shape {h : H P} (I : Inv C N V P0 σ y h) {v : XJ P} (hv : N v) : (∀ l, shape C h v = .map l → ∀ x ∈ flat l, N x) ∧ (∀ l, shape C h v = .set l → ∀ x ∈ l, N x) := by
  cases v with
  | ext a =>
    have h1 : ∀ map l, slotItems C map h (.ext a) = some l → ∀ x ∈ l, N x := fun map l => Z.items map h a l hv
    constructor <;> intro l hl <;> simp only [shape] at hl <;> split at hl
    · cases hl
    · rename_i hp
      have hp : (C.K a).pxy = none := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hp; exact hp.1
      split at hl <;> cases hl
      rename_i hs
      exact h1 true _ (by simp only [slotItems, hp, hs])
    · cases hl
    · rename_i hp
      have hp : (C.K a).pxy = none := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hp; exact hp.1
      split at hl <;> cases hl
      rename_i hs
      exact h1 false _ (by simp only [slotItems, hp, hs])
  | ho i =>
    constructor <;> intro l hl <;> simp only [shape] at hl <;> split at hl <;> (try split at hl) <;> cases hl
    · rename_i hs; exact I.items true i _ hv (by simp [slotItems, hs])
    · rename_i hs; exact I.items false i _ hv (by simp [slotItems, hs])
  | _ => constructor <;> intro l hl <;> cases hl

theorem near_serial (base : Nat) : ∀ (n : Nat) (v : XJ P) (st : SSt P), N v → Blind C N V P0 σ y (serial C base n v st)
  | 0, _, _, _ => .throw _
  | n + 1, v, st, hv => by
    intro h I
    unfold Pkg04State11.serial
    split
    · exact ⟨I, trivial⟩
    · split <;> exact ⟨I, trivial⟩
    · split
      · exact ⟨I, trivial⟩
      · dsimp only
        obtain ⟨s1, s2⟩ := near_shape Z I hv
        split
        · exact ⟨I, trivial⟩
        · exact NearAt.bind (fun _ _ => .pure (fun _ => trivial)) (near_dateValue Z _) h I
        · exact ⟨I, trivial⟩
        · rename_i l hl
          refine NearAt.bind (fun r _ => ?_) (near_serList (near_serial base n) _ _ (s1 l hl)) h I
          split <;> exact .pure (fun _ => trivial)
        · rename_i l hl
          refine NearAt.bind (fun r _ => ?_) (near_serList (near_serial base n) _ _ (s2 l hl)) h I
          split <;> exact .pure (fun _ => trivial)
        · refine NearAt.bind (fun _ _ => .bind (fun _ _ => .bind (fun r _ => ?_) (near_serKeys Z (near_serial base n) hv _ _)) (near_keys Z hv)) (near_lenOf Z _ hv) h I
          split <;> exact .pure (fun _ => trivial)

theorem near_structured (b n : Nat) {v : XJ P} (hv : N v) : Blind C N V P0 σ y (structured C b n v) := .bind (fun _ _ => .pure (fun _ => trivial)) (near_serial Z _ _ _ _ hv)

theorem near_cloneIdx {rc : XJ P → CSt P → M P (CV P × CSt P)} (hr : ∀ x st, N x → Blind C N V P0 σ y (rc x st)) {v : XJ P} (hv : N v) : ∀ (ns : List Nat) (st : CSt P), Blind C N V P0 σ y (cloneIdx C rc v ns st)
  | [], _ => .pure (fun _ => trivial)
  | n :: ns, st => by
    refine .bind (fun b _ => ?_) (near_has Z hv _)
    split
    · exact .bind (fun _ hx => .bind (fun _ _ => .bind (fun _ _ => .pure (fun _ => trivial)) (near_cloneIdx hr hv ns _)) (hr _ _ (hx.elim (fun _ h => h)))) (near_get Z hv _)
    · exact near_cloneIdx hr hv ns _

theorem near_cloneKeys {rc : XJ P → CSt P → M P (CV P × CSt P)} (hr : ∀ x st, N x → Blind C N V P0 σ y (rc x st)) {v : XJ P} (hv : N v) : ∀ (ks : List PKey) (st : CSt P), Blind C N V P0 σ y (cloneKeys C rc v ks st)
  | [], _ => .pure (fun _ => trivial)
  | k :: ks, st => .bind (fun _ hx => .bind (fun _ _ => .bind (fun _ _ => .pure (fun _ => trivial)) (near_cloneKeys hr hv ks _)) (hr _ _ (hx.elim (fun _ h => h)))) (near_get Z hv _)

/-- **Clone of a value of the set does not read `y`**, and keeps the set closed. -/
theorem near_clone : ∀ (n : Nat) (v : XJ P) (o : Option (XJ P)) (st : CSt P), N v → Blind C N V P0 σ y (clone C n v o st)
  | 0, _, _, _, _ => .throw _
  | n + 1, v, o, st, hv => by
    intro h I
    have ih := near_clone n
    unfold Pkg04State11.clone
    split
    · exact ⟨I, trivial⟩
    · dsimp only
      split
      · exact NearAt.bind (Q := fun _ _ => True) (fun _ _ => .pure (fun _ => trivial)) (.bind (fun _ _ => .pure (fun _ => trivial)) (near_iterate Z _ hv)) h I
      · exact NearAt.bind (Q := fun _ _ => True) (fun _ _ => .pure (fun _ => trivial)) (.bind (fun _ _ => .pure (fun _ => trivial)) (near_iterate Z _ hv)) h I
      · exact NearAt.bind (fun _ _ => .bind (fun _ _ => .pure (fun _ => trivial)) (near_cloneIdx Z (fun x st hx => ih x none st hx) hv _ _)) (near_get Z hv _) h I
      · exact NearAt.bind (fun _ _ => .bind (fun _ _ => .pure (fun _ => trivial)) (near_cloneKeys Z (fun x st hx => ih x none st hx) hv _ _)) (near_keys Z hv) h I
      · exact NearAt.bind (Q := fun _ _ => True) (fun _ _ => .pure (fun _ => trivial)) (.bind (fun _ _ => near_dateValue Z _) (near_getTime Z hv)) h I
      · refine NearAt.bind (fun _ _ => .bind (fun r _ => ?_) (near_structured Z _ _ hv)) (near_noDate Z hv) h I
        split
        · exact .pure (fun _ => trivial)
        · exact .throw _
      · exact I
      · refine NearAt.bind (fun r hr => ?_) (near_json Z hv) h I
        split
        · rename_i x
          exact ih _ _ _ (hr.elim (fun _ h => h x rfl))
        · intro h I
          dsimp only
          split
          · exact ⟨I, trivial⟩
          · refine NearAt.bind (fun r _ => ?_) (near_structured Z _ _ hv) h I
            split <;> exact .pure (fun _ => trivial)

/-- The new objects of the snapshot are not in the set: nothing that the program can reach refers to them, except the console. -/
theorem near_snapshot (w : Bool) {v : XJ P} (hv : N v) : Blind C N V P0 σ y (snapshot C w v) := by
  refine NearAt.bind (fun q _ h I => ?_) (near_clone Z _ _ _ _ hv)
  have ho : ∀ i, i < h.objs.length → (Pkg04State11.commit C q.2.ns h.objs)[i]? = h.objs[i]? := fun i hi => by unfold Pkg04State11.commit; exact List.getElem?_append_left hi
  have hu : ∀ d, d < h.objs.length → unpack (Pkg04State11.commit C q.2.ns h.objs) d = unpack h.objs d := fun d hd => by unfold unpack; rw [ho d hd]
  refine ⟨⟨I.off, I.unset, I.inits, I.len, I.prx, fun i arr ps n hn => ?_, fun map i l hn => ?_, I.var, fun i hn => ?_, fun i d hn => ?_⟩, trivial⟩
  · show (Pkg04State11.commit C q.2.ns h.objs)[i]? = _ → _
    rw [ho i (I.old i hn)]; exact I.ord i arr ps n hn
  · have e : slotItems C map { h with objs := Pkg04State11.commit C q.2.ns h.objs, warns := h.warns ++ (if w = true ∧ q.2.unc ≠ [] then [uncloneable] else []) } (.ho i) = slotItems C map h (.ho i) := by
      simp only [slotItems, mapData, setData, ho i (I.old i hn)]
      cases map with
      | true =>
        simp only [ite_true]
        split
        · rename_i d hd; rw [hu d (I.held i d hn (.inl hd))]
        · rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        split
        · rename_i d hd; rw [hu d (I.held i d hn (.inr hd))]
        · rfl
    rw [e]; exact I.items map i l hn
  · exact Nat.lt_of_lt_of_le (I.old i hn) (by show _ ≤ (Pkg04State11.commit C q.2.ns h.objs).length; unfold Pkg04State11.commit; simp)
  · show (Pkg04State11.commit C q.2.ns h.objs)[i]? = _ ∨ (Pkg04State11.commit C q.2.ns h.objs)[i]? = _ → _
    rw [ho i (I.old i hn)]
    intro hd
    exact Nat.lt_of_lt_of_le (I.held i d hn hd) (by show _ ≤ (Pkg04State11.commit C q.2.ns h.objs).length; unfold Pkg04State11.commit; simp)

theorem near_copy (md : Mode) {v : XJ P} (hv : N v) : Blind C N V P0 σ y (copyOf C md v) := by
  cases md with
  | runes => exact near_snapshot Z _ hv
  | legacy => exact NearAt.untrack (Q := fun _ => True) (near_snapshot Z _ hv)

omit Z in
/-- An argument that is a state variable, a derived or a prop. -/
theorem near_var {x : Nat} (hx : V x) : NearAt C N V P0 σ y (fun _ r => N r) (getVar x : M P (XJ P)) := fun h I => by
  obtain ⟨a, _, b⟩ := I.var x hx
  exact NAt.bind (fun v h' hv => NearAt.pure (fun _ => by rw [hv]; exact b) h') (NAt.getS a h) I

/-- **The effect of a debug tag performs no Set and does not read `y`** if the values of the arguments are in a set of values that does not reach `y`. -/
theorem near_collect (md : Mode) : ∀ (args : List (Arg P)) (ps : List (PKey × XJ P)), (∀ a ∈ args, NearAt C N V P0 σ y (fun _ r => N r) a.read) → Blind C N V P0 σ y (collect C md args ps)
  | [], _, _ => .pure (fun _ => trivial)
  | a :: as, ps, ha => .bind (fun _ hv => .bind (fun _ _ => near_collect md as _ (fun b hb => ha b (.tail _ hb))) (near_copy Z md (hv.elim (fun _ h => h)))) (ha a (.head _))

end zone
end far

end SvelteReactivity.Pkg10TemplateTags14
