/-
  Annex D.7 (SvelteSSR), package 00-front-30: the values of the machine of packages 00-front-22 to 00-front-28 (`V`, `pv`) are an instance of `Vals`
  (conformance.runtime.client, conformance.profile.hydration).

  * Signals have numbers in `Vals`. The number of a signal is its place in the list of the signals of the component (`num`), after the memory cell.
  * An array has an identity, as in `V`. The memory cell holds the number of the next identity. A derived gives an array that its function has just made
    a new identity (`nameP`); `Sto.put` does the same with the version.
  * `oldVals`: the instance. `pv_says`: an evaluation in the instance gives `pv` and reads `sigs`, in order, for every expression without the key of
    a `{#key}` block. `key_block`: for such a block the machine compares the numbers `unV .key`; they differ exactly if the value is not
    [[unchanged]] in the instance. `old_congr`: `pv_congr`, the lemma that the invariant of the machine uses, is a case of `Says.congr`.

  Clause references: sec-get, sec-reactivity-equality, sec-executederived, sec-each-block, key.change.
-/
import SvelteSSR.Pkg00Front22Store
import SvelteSSR.Pkg00Front19Run
import SvelteReactivity.Pkg00Front30Store

namespace SvelteSSR.Pkg00Front30

open SvelteReactivity.StateExt (Prg)
open SvelteReactivity.Pkg00Front30 (Vals Worlds Calm Says Still Reads)
open SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front22

set_option autoImplicit false

/-! ## The program of an expression -/

/-- The number of a signal in the list `ns` of all signals; 0 is the memory cell. -/
def num (ns : List CE) (c : CE) : Nat := ns.idxOf c + 1

/-- An expression as a program: it reads a signal when the evaluation needs it (sec-get). -/
def oP (ns : List CE) : CE → Prg V V
  | .lit v => .ret ⟨v, none⟩
  | .get s => .get (num ns (.get s)) .ret
  | .memo s e => .get (num ns (.memo s e)) .ret
  | .prop e => oP ns e
  | .nth e i => (oP ns e).bind fun x => .ret ⟨x.v.nth i, none⟩
  | .un f e => (oP ns e).bind fun x => .ret ⟨f.app x.v, none⟩
  | .add a b => (oP ns a).bind fun x => (oP ns b).bind fun y => .ret ⟨x.v.add y.v, none⟩
  | .cat a b => (oP ns a).bind fun x => (oP ns b).bind fun y => .ret ⟨.str (x.v.text ++ y.v.text), none⟩
  | .eq a b => (oP ns a).bind fun x => (oP ns b).bind fun y => .ret ⟨.bool (x.same y), none⟩
  | .cond c a b => (oP ns c).bind fun x => if x.v.truthy then oP ns a else oP ns b

/-- The next identity. -/
def next (c : V) : Nat := match c.v with
  | .num n => n
  | _ => 0

/-- An array that has just been made gets an identity. -/
def nameP (x : V) : Prg V V :=
  if x.v.isArr && x.id.isNone then .peek 0 fun c => .set 0 ⟨.num (next c + 1), none⟩ (.ret (x.named (next c))) else .ret x

/-- The signals that an expression can read. -/
def leaves : CE → List CE
  | .lit _ => []
  | .get s => [.get s]
  | .memo s e => [.memo s e]
  | .prop e | .nth e _ | .un _ e => leaves e
  | .add a b | .cat a b | .eq a b => leaves a ++ leaves b
  | .cond c a b => leaves c ++ leaves a ++ leaves b

/-- The signals of a component: what a derived can read is one of them. -/
def Closed (ns : List CE) : Prop := ∀ c ∈ ns, isSrc c = false → ∀ d ∈ leaves (body c), d ∈ ns

/-- The worlds: the next identity only grows. An array cannot change in this language. -/
def oldWorlds (ns : List CE) : Worlds V where
  good := fun _ => True
  grow := fun a b => next a ≤ next b
  later := fun a b => next a ≤ next b
  known := fun _ s => s ≠ 0 ∧ s ≤ ns.length
  der := fun _ s => match ns[s - 1]? with
    | some c => if s ≠ 0 ∧ isSrc c = false then some ((oP ns (body c)).bind nameP) else none
    | none => none
  grow_refl := fun _ => Nat.le_refl _
  grow_trans := fun h k => Nat.le_trans h k
  later_refl := fun _ => Nat.le_refl _
  later_trans := fun h k => Nat.le_trans h k
  later_grow := id
  known_ne := fun h => h.1
  known_grow := fun _ h => h
  der_grow := fun _ _ => rfl

theorem num_known {ns : List CE} {c : CE} (h : c ∈ ns) (w : V) : (oldWorlds ns).known w (num ns c) :=
  ⟨Nat.succ_ne_zero _, List.idxOf_lt_length_of_mem h⟩

/-- A program followed by one that only evaluates. -/
theorem calm_bind {C α β : Type} {W : Worlds C} {c0 : C} {f : α → Prg C β} (hf : ∀ a c, W.later c0 c → W.good c → Calm W c0 c (f a)) : ∀ {p : Prg C α} {c : C},
    Calm W c0 c p → Calm W c0 c (p.bind f)
  | .ret a, c, h => hf a c h.1 h.2
  | .get _ _, _, h => ⟨h.1, h.2.1, fun v c' k => calm_bind hf (h.2.2 v c' k)⟩
  | .peek _ _, _, h => ⟨fun e => calm_bind hf (h.1 e), fun e => ⟨(h.2 e).1, fun v c' k => calm_bind hf ((h.2 e).2 v c' k)⟩⟩
  | .set _ _ _, _, h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, calm_bind hf h.2.2.2.2⟩

/-- A program that ends with a value. -/
theorem calm_ret {C α β : Type} {W : Worlds C} {c0 : C} {g : α → β} (a : α) (c : C) (h : W.later c0 c) (k : W.good c) : Calm W c0 c (.ret (g a)) := ⟨h, k⟩

theorem oP_calm {ns : List CE} {c0 : V} : ∀ {e : CE} {c : V}, (∀ d ∈ leaves e, d ∈ ns) → (oldWorlds ns).later c0 c → Calm (oldWorlds ns) c0 c (oP ns e)
  | .lit _, _, _, h => ⟨h, trivial⟩
  | .get s, _, hl, h => ⟨Nat.succ_ne_zero _, num_known (hl _ (by simp [leaves])) _, fun _ _ k => ⟨Nat.le_trans h k.1, trivial⟩⟩
  | .memo s e, _, hl, h => ⟨Nat.succ_ne_zero _, num_known (hl _ (by simp [leaves])) _, fun _ _ k => ⟨Nat.le_trans h k.1, trivial⟩⟩
  | .prop e, _, hl, h => oP_calm (e := e) hl h
  | .nth e _, _, hl, h => calm_bind calm_ret (oP_calm (e := e) hl h)
  | .un _ e, _, hl, h => calm_bind calm_ret (oP_calm (e := e) hl h)
  | .add a b, _, hl, h | .cat a b, _, hl, h | .eq a b, _, hl, h =>
    calm_bind (fun _ _ k _ => calm_bind (fun _ _ k h => calm_ret (g := id) _ _ k h) (oP_calm (e := b) (fun d hd => hl d (by simp [leaves, hd])) k))
      (oP_calm (e := a) (fun d hd => hl d (by simp [leaves, hd])) h)
  | .cond c a b, _, hl, h => by
    refine calm_bind (fun x _ k _ => ?_) (oP_calm (e := c) (fun d hd => hl d (by simp [leaves, hd])) h)
    split
    · exact oP_calm (e := a) (fun d hd => hl d (by simp [leaves, hd])) k
    · exact oP_calm (e := b) (fun d hd => hl d (by simp [leaves, hd])) k

theorem nameP_calm {ns : List CE} {c0 : V} (x : V) (c : V) (h : (oldWorlds ns).later c0 c) : Calm (oldWorlds ns) c0 c (nameP x) := by
  unfold nameP
  split
  · exact ⟨fun _ => ⟨rfl, Nat.le_succ _, trivial, Nat.le_trans h (Nat.le_succ _), Nat.le_trans h (Nat.le_succ _), trivial⟩, fun e => absurd rfl e⟩
  · exact ⟨h, trivial⟩

theorem same_v {a b : V} (h : a.same b = true) : a.v = b.v := by
  simp only [V.same, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

/-- **The values of the present machine are values of the structure** (sec-reactivity-equality). `=== ` is `V.same`; the items of an each block are
    numbers; an attribute without a value is `undefined`; the language has no exception in an expression. -/
def oldVals (ns : List CE) (hn : Closed ns) : Vals V where
  toWorlds := oldWorlds ns
  V := V
  X := Empty
  Code := { e : CE // ∀ d ∈ leaves e, d ∈ ns }
  hold := id
  same := fun _ => V.same
  truthy := fun x => x.v.truthy
  unchanged := V.same
  keyed := V.same
  eval := fun e => (oP ns e.1).bind fun x => .ret (.ok x)
  text := fun x => .ret (.ok x.v.text)
  attr := fun x => .ret (.ok (if x.v = .undef then none else some x.v.text))
  items := fun x => .ret (.ok (x.v.items.map fun n => ⟨.num n, none⟩))
  der_calm := fun {c s p} _ hp => by
    simp only [oldWorlds] at hp
    split at hp
    · next d hd =>
      split at hp
      · next h => cases hp; exact calm_bind (fun x c' h _ => nameP_calm x c' h) (oP_calm (hn d (List.mem_of_getElem? hd) h.2) (Nat.le_refl _))
      · cases hp
    · cases hp
  eval_calm := fun e _ => calm_bind calm_ret (oP_calm e.2 (Nat.le_refl _))
  text_calm := fun _ _ => ⟨Nat.le_refl _, trivial⟩
  attr_calm := fun _ _ => ⟨Nat.le_refl _, trivial⟩
  items_calm := fun _ _ => ⟨Nat.le_refl _, trivial⟩
  near_truthy := fun _ a b h => by rw [same_v (a := a) (b := b) h]
  near_text := fun _ a b h => by rw [same_v (a := a) (b := b) h]
  near_attr := fun _ a b h => by rw [same_v (a := a) (b := b) h]
  near_items := fun _ a b h => by rw [same_v (a := a) (b := b) h]
  near_key := fun _ _ _ h => ⟨h, h⟩

/-! ## `pv` and `sigs` -/

/-- The signals hold what the store of the machine has for them. -/
def Shows (ns : List CE) (val : Nat → V) (S : Pkg00Front22.Sto) : Prop := ∀ c ∈ ns, val (num ns c) = S.val c

/-- The values of a store by the numbers of its signals. -/
def valOf (ns : List CE) (S : Pkg00Front22.Sto) (s : Nat) : V := match ns[s - 1]? with
  | some c => S.val c
  | none => ⟨.undef, none⟩

theorem shows_valOf (ns : List CE) (S : Pkg00Front22.Sto) : Shows ns (valOf ns S) S := fun c hc => by
  have h := List.idxOf_lt_length_of_mem hc
  simp [valOf, num, List.getElem?_eq_getElem h]

/-- No key of a `{#key}` block in the expression. The template makes such a key only around the whole expression of a block (`key_block`). -/
def NoKey : CE → Prop
  | .lit _ | .get _ | .memo _ _ => True
  | .prop e | .nth e _ => NoKey e
  | .un f e => f ≠ .key ∧ NoKey e
  | .add a b | .cat a b | .eq a b => NoKey a ∧ NoKey b
  | .cond c a b => NoKey c ∧ NoKey a ∧ NoKey b

theorem unV_app {f : Un} (h : f ≠ .key) (m : Nat) (x : V) : unV f m x = ⟨f.app x.v, none⟩ := by
  cases f <;> first | rfl | exact absurd rfl h

/-- What an evaluation of `e` reads: the signals `sigs`, as dependencies. -/
def readsOf (ns : List CE) (S : Pkg00Front22.Sto) (e : CE) : Reads := (sigs S e).map fun c => (true, num ns c)

/-- **`pv` and `sigs` are the evaluation in the instance** (sec-get): it gives the value `pv` and reads the signals `sigs`, in the same order. -/
theorem pv_says {ns : List CE} {val : Nat → V} {S : Pkg00Front22.Sto} (hv : Shows ns val S) (w : V) : ∀ {e : CE}, NoKey e → (∀ d ∈ leaves e, d ∈ ns) →
    Says Still val (oP ns e) w (readsOf ns S e) (pv S e) w
  | .lit _, _, _ => .ret _ _
  | .get s, _, hl => by
    have h := Says.get (gr := Still) (val := val) (k := Prg.ret) (c := w) (Nat.succ_ne_zero (ns.idxOf (.get s))) rfl (.ret _ _)
    rw [show val (ns.idxOf (.get s) + 1) = S.val (.get s) from hv _ (hl _ (by simp [leaves]))] at h
    simpa only [readsOf, sigs, pv, oP, num, List.map_cons, List.map_nil] using h
  | .memo s e, _, hl => by
    have h := Says.get (gr := Still) (val := val) (k := Prg.ret) (c := w) (Nat.succ_ne_zero (ns.idxOf (.memo s e))) rfl (.ret _ _)
    rw [show val (ns.idxOf (.memo s e) + 1) = S.val (.memo s e) from hv _ (hl _ (by simp [leaves]))] at h
    simpa only [readsOf, sigs, pv, oP, num, List.map_cons, List.map_nil] using h
  | .prop e, hk, hl => by simpa only [readsOf, sigs, pv, oP] using pv_says hv w (e := e) hk hl
  | .nth e i, hk, hl => by
    simpa only [readsOf, sigs, pv, oP, List.append_nil] using (pv_says hv w (e := e) hk hl).seq (f := fun x : V => (.ret (⟨x.v.nth i, none⟩ : V) : Prg V V)) (.ret _ _)
  | .un f e, hk, hl => by
    simpa only [readsOf, sigs, pv, oP, List.append_nil, unV_app hk.1] using (pv_says hv w (e := e) hk.2 hl).seq (f := fun x : V => (.ret (⟨f.app x.v, none⟩ : V) : Prg V V)) (.ret _ _)
  | .add a b, hk, hl => by
    simpa only [readsOf, sigs, pv, oP, List.append_nil, List.map_append] using
      (pv_says hv w (e := a) hk.1 fun d hd => hl d (by simp [leaves, hd])).seq (f := fun x : V => (oP ns b).bind fun y : V => (.ret (⟨x.v.add y.v, none⟩ : V) : Prg V V))
        ((pv_says hv w (e := b) hk.2 fun d hd => hl d (by simp [leaves, hd])).seq (.ret _ _))
  | .cat a b, hk, hl => by
    simpa only [readsOf, sigs, pv, oP, List.append_nil, List.map_append] using
      (pv_says hv w (e := a) hk.1 fun d hd => hl d (by simp [leaves, hd])).seq (f := fun x : V => (oP ns b).bind fun y : V => (.ret (⟨.str (x.v.text ++ y.v.text), none⟩ : V) : Prg V V))
        ((pv_says hv w (e := b) hk.2 fun d hd => hl d (by simp [leaves, hd])).seq (.ret _ _))
  | .eq a b, hk, hl => by
    simpa only [readsOf, sigs, pv, oP, List.append_nil, List.map_append] using
      (pv_says hv w (e := a) hk.1 fun d hd => hl d (by simp [leaves, hd])).seq (f := fun x : V => (oP ns b).bind fun y : V => (.ret (⟨.bool (x.same y), none⟩ : V) : Prg V V))
        ((pv_says hv w (e := b) hk.2 fun d hd => hl d (by simp [leaves, hd])).seq (.ret _ _))
  | .cond c a b, hk, hl => by
    have h1 := pv_says hv w (e := c) hk.1 fun d hd => hl d (by simp [leaves, hd])
    have h2 := pv_says hv w (e := a) hk.2.1 fun d hd => hl d (by simp [leaves, hd])
    have h3 := pv_says hv w (e := b) hk.2.2 fun d hd => hl d (by simp [leaves, hd])
    by_cases ht : (pv S c).v.truthy = true
    · simpa only [readsOf, sigs, pv, oP, ht, ite_true, List.map_append] using h1.seq (f := fun x : V => if x.v.truthy then oP ns a else oP ns b) (by simpa only [readsOf, ht, ite_true] using h2)
    · simpa only [readsOf, sigs, pv, oP, ht, ite_false, Bool.false_eq_true, List.map_append] using
        h1.seq (f := fun x : V => if x.v.truthy then oP ns a else oP ns b) (by simpa only [readsOf, ht, ite_false, Bool.false_eq_true] using h3)

/-- **A derived** (sec-executederived, sec-setderivedvalue): its evaluation gives `pv` of its body, and an array that it has just made gets the
    next identity, as `Sto.put` gives it the next version. -/
theorem derived_says {ns : List CE} {val : Nat → V} {S : Pkg00Front22.Sto} (hv : Shows ns val S) (n : Nat) {e : CE} (hk : NoKey e) (hl : ∀ d ∈ leaves e, d ∈ ns) :
    ∃ w, Says Still val ((oP ns e).bind nameP) ⟨.num n, none⟩ (readsOf ns S e) ((pv S e).named n) w := by
  have h := pv_says hv ⟨.num n, none⟩ hk hl
  by_cases ha : ((pv S e).v.isArr && (pv S e).id.isNone) = true
  · have k : Says Still val (nameP (pv S e)) ⟨.num n, none⟩ [] ((pv S e).named n) ⟨.num (n + 1), none⟩ := by
      unfold nameP
      rw [ite_eq_left ha]
      exact .world (.put (.ret _ _))
    exact ⟨_, by simpa only [List.append_nil] using h.seq k⟩
  · have k : Says Still val (nameP (pv S e)) ⟨.num n, none⟩ [] ((pv S e).named n) ⟨.num n, none⟩ := by
      unfold nameP V.named
      rw [ite_eq_right ha, ite_eq_right ha]
      exact .ret _ _
    exact ⟨_, by simpa only [List.append_nil] using h.seq k⟩

/-- **A `{#key}` block** (key.change): the machine compares the numbers `unV .key m x`, where `m` is the newest version that the evaluation read, and an
    evaluation runs again only with a newer one. The numbers differ exactly if the value is another one in the instance. -/
theorem key_block {m m' : Nat} (hm : m ≠ m') (x y : V) : ((unV .key m x).v = (unV .key m' y).v) ↔ x.same y = true := by
  obtain ⟨x, i⟩ := x
  obtain ⟨y, j⟩ := y
  cases x <;> cases y <;> simp only [unV, Val.list.injEq, List.cons.injEq, and_true, Pkg00Front19.code_inj, V.same, Val.isArr, Bool.not_true, Bool.not_false, Bool.true_or,
    Bool.false_or, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq, iff_self, false_and]
  case list.list xs ys =>
    rcases i with _ | i <;> rcases j with _ | j
    · simp only [Option.isSome_none, Bool.false_eq_true, false_and, and_false, iff_false]
      exact fun h => hm (by have := h.1; omega)
    · simp only [Option.isSome_none, Bool.false_eq_true, false_and, and_false, iff_false]
      exact fun h => by have := h.1; omega
    · simp only [reduceCtorEq, and_false, iff_false]
      exact fun h => by have := h.1; omega
    · simp only [Option.isSome_some, true_and, Option.some.injEq]
      exact ⟨fun h => ⟨h.2, by have := h.1; omega⟩, fun h => ⟨by rw [h.2], h.1⟩⟩

/-- **`pv_congr` is a case of `Says.congr`** (reactivity.inv.no-lost-updates): the lemma that the invariant of the machine uses, from the general one. It needs no
    versions, since identities do not depend on them. -/
theorem old_congr {ns : List CE} {S S' : Pkg00Front22.Sto} {e : CE} (hk : NoKey e) (hl : ∀ d ∈ leaves e, d ∈ ns) (h : ∀ c ∈ sigs S e, S'.val c = S.val c)
    (hs : ∀ c ∈ sigs S e, c ∈ ns) : pv S' e = pv S e ∧ readsOf ns S' e = readsOf ns S e := by
  have h1 := pv_says (shows_valOf ns S) ⟨.undef, none⟩ hk hl
  have h2 := pv_says (shows_valOf ns S') ⟨.undef, none⟩ hk hl
  have h3 := h1.congr (val' := valOf ns S') fun r hr => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    rw [shows_valOf ns S' c (hs c hc), shows_valOf ns S c (hs c hc), h c hc]
  obtain ⟨a, b, -⟩ := h2.det h3
  exact ⟨b, a⟩

end SvelteSSR.Pkg00Front30
