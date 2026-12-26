/-
  Annex D.1, package 04-state-07: the hypotheses of the theorems hold of the programs that the executable runs.

  * `heap_ok`, `env_ok`, `plain`, `clean`, `ok_start0`, `eq0_eq`: for every list of objects of the input, the objects, the user functions and
    the memory before the program satisfy the hypotheses of the theorems.
  * `avoids_other`: operations on other properties and other proxies do not touch a property (`Avoids`).
  * examples: every kind of value of req state.proxy.non-proxyable, an exports object, user Proxies, an object that inherits from
    %Array.prototype%, and runs of the theorems on concrete objects.

  Clause references: sec-createstateproxy, sec-isstateproxy, sec-stateproxyget.
-/
import SvelteReactivity.Pkg04State07Command
import SvelteReactivity.Pkg04State07Tracked
import SvelteReactivity.Pkg04State07Unread
import SvelteReactivity.Pkg04State06Examples

namespace SvelteReactivity.Pkg04State07.Examples

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg04State07 SvelteReactivity.Pkg04State07.Cmd
open SvelteReactivity.Pkg04State05.Cmd (PV O inv)

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable (l : List (Host PV))

theorem heapOf_lt {a : Nat} (h : a < l.length) : heapOf l a = normal l.length a l[a] := by
  unfold heapOf; rw [List.getElem?_eq_getElem h]

theorem heapOf_ge {a : Nat} (h : l.length ≤ a) : heapOf l a = outer (a - l.length) := by
  unfold heapOf; rw [List.getElem?_eq_none h]

/-- An object made of a state proxy is a user Proxy around it, or an object without own properties whose prototype it is. -/
theorem outer_cases (n : Nat) : outer n = { pxy := some (.prx (n / 2), none) } ∨ outer n = { proto := some (.prx (n / 2)) } := by
  unfold outer; split; exact .inl rfl; exact .inr rfl

theorem outer_mark {a i : Nat} (h : heapOf l a = { proto := some (.prx i) }) : (heapOf l).mark a = .at i := by
  unfold Heap.mark; rw [h]

theorem normal_pxy {n a : Nat} {o : Host PV} {t : XJ PV} {u : Option Bool} (h : (normal n a o).pxy = some (t, u)) : ∃ b, t = .ext b ∧ b < a := by
  unfold normal at h
  dsimp only at h
  split at h
  · rename_i b _ _
    split at h
    · cases h; exact ⟨b, rfl, ‹_›⟩
    · cases h
  · cases h

theorem normal_proto {n a : Nat} {o : Host PV} {t : XJ PV} (h : (normal n a o).proto = some t) : ∃ b, t = .ext b ∧ b < a := by
  unfold normal at h
  dsimp only at h
  split at h
  · split at h
    · cases h; exact ⟨_, rfl, ‹_›⟩
    · cases h
  · cases h

theorem strip_lt : ∀ (n a : Nat), a ≤ n → a < l.length → ∃ b, (heapOf l).strip a = .ext b ∧ b < l.length := by
  intro n
  induction n with
  | zero =>
    intro a ha hl
    refine ⟨a, Heap.strip_self ?_, hl⟩
    rw [heapOf_lt l hl]
    cases h : (normal l.length a l[a]).pxy with
    | none => rfl
    | some t => obtain ⟨b, _, h2⟩ := normal_pxy (t := t.1) (u := t.2) h; omega
  | succ n ih =>
    intro a ha hl
    cases h : (heapOf l a).pxy with
    | none => exact ⟨a, Heap.strip_self h, hl⟩
    | some t =>
      have h' := h
      rw [heapOf_lt l hl] at h'
      obtain ⟨b, h1, h2⟩ := normal_pxy (t := t.1) (u := t.2) h'
      obtain ⟨t1, t2⟩ := t
      cases h1
      rw [Heap.strip_ext h2 h]
      exact ih b (by omega) (by omega)

/-- The objects of every input satisfy `Heap.Ok`. -/
theorem heap_ok : (heapOf l).Ok where
  layered := {
    proto := fun a b h => by
      by_cases hl : a < l.length
      · rw [heapOf_lt l hl] at h
        obtain ⟨c, h1, h2⟩ := normal_proto h
        cases h1; exact h2
      · rw [heapOf_ge l (Nat.le_of_not_lt hl)] at h
        rcases outer_cases (a - l.length) with e | e <;> rw [e] at h <;> cases h
    pxy := fun a b t h => by
      by_cases hl : a < l.length
      · rw [heapOf_lt l hl] at h
        obtain ⟨c, h1, h2⟩ := normal_pxy h
        cases h1; exact h2
      · rw [heapOf_ge l (Nat.le_of_not_lt hl)] at h
        rcases outer_cases (a - l.length) with e | e <;> rw [e] at h <;> cases h }
  traps := fun a h => by
    by_cases hl : a < l.length
    · obtain ⟨b, h1, _⟩ := strip_lt l a a (Nat.le_refl _) hl; exact ⟨b, h1⟩
    · have hg := heapOf_ge l (Nat.le_of_not_lt hl)
      rcases outer_cases (a - l.length) with e | e
      · rw [Heap.mark_prx (i := (a - l.length) / 2) (by rw [hg, e])] at h; cases h
      · rw [outer_mark l (hg.trans e)] at h; cases h

/-- The user functions of the executable read and write nothing. -/
theorem env_ok : EnvOk (envOf l) where
  foot := ⟨fun A f t args h => .ret (.refl h), fun A v h => .ret (.refl h)⟩
  stays := ⟨fun f t args h => .refl h, fun v h => .refl h⟩
  src := ⟨fun f t args h => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun v h => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  good := ⟨fun f t args => Good.pure _, fun v => Good.throw _⟩
  fresh := ⟨fun f t args => FreshOp.pure _, fun v => FreshOp.throw _⟩

theorem ok_start0 : Pkg04State07.Ok (envOf l) h0 σ0 where
  wf := ⟨Nat.one_pos, fun j r h => by simp [prxAt, h0] at h, fun s h => absurd h List.not_mem_nil, List.nodup_nil⟩
  fresh := ⟨fun s h => by have : s ≠ cell := by unfold cell; have : 1 ≤ s := h; omega
                          simp [σ0, this], fun q h => absurd h List.not_mem_nil, fun s h => absurd h List.not_mem_nil, Nat.one_pos⟩

theorem eq0_eq (s : Nat) (v w : SV PV) : eq0 s v w = svEq (envOf l).O v w := rfl

theorem find_mem {α : Type} : ∀ (m : List (PKey × α)) (k : PKey) (d : α), Pkg04State06.find m k = some d → (k, d) ∈ m
  | [], _, _, h => by cases h
  | (a, e) :: m, k, d, h => by
    unfold Pkg04State06.find at h
    split at h
    · rename_i hh; cases h; subst hh; exact .head _
    · exact .tail _ (find_mem m k d h)

theorem no_proxy_lt {b : Nat} (h : b < l.length) : proxyOf (envOf l) (.ext b) = none := by
  have : ∀ i, (heapOf l).kind b ≠ .wrapper i := by
    intro i hh
    have hm : ∀ i, (heapOf l).mark b ≠ .at i := by
      have : ∀ (n b : Nat), b ≤ n → b < l.length → ∀ i, (heapOf l).mark b ≠ .at i := by
        intro n
        induction n with
        | zero =>
          intro b hb hl i hh
          unfold Heap.mark at hh
          rw [heapOf_lt l hl] at hh
          cases h1 : (normal l.length b l[b]).pxy with
          | some t => obtain ⟨c, _, h2⟩ := normal_pxy (t := t.1) (u := t.2) h1; omega
          | none =>
            rw [h1] at hh
            cases h3 : (normal l.length b l[b]).proto with
            | some t => obtain ⟨c, _, h2⟩ := normal_proto h3; omega
            | none => rw [h3] at hh; cases hh
        | succ n ih =>
          intro b hb hl i hh
          unfold Heap.mark at hh
          rw [heapOf_lt l hl] at hh
          cases h1 : (normal l.length b l[b]).pxy with
          | some t =>
            obtain ⟨c, h4, h2⟩ := normal_pxy (t := t.1) (u := t.2) h1
            obtain ⟨t1, t2⟩ := t
            cases h4
            rw [h1] at hh
            cases t2 with
            | some u => cases u <;> cases hh
            | none => simp only [h2, dite_true] at hh; exact ih c (by omega) (by omega) i hh
          | none =>
            rw [h1] at hh
            cases h3 : (normal l.length b l[b]).proto with
            | some t =>
              obtain ⟨c, h4, h2⟩ := normal_proto h3
              cases h4
              rw [h3] at hh
              simp only [h2, dite_true] at hh
              exact ih c (by omega) (by omega) i hh
            | none => rw [h3] at hh; cases hh
      exact this b b (Nat.le_refl _) h
    unfold Heap.kind at hh
    split at hh
    · rename_i j hj; exact hm j hj
    · cases hh
    · split at hh
      · cases hh
      · split at hh
        · cases hh
        · split at hh
          · split at hh <;> cases hh
          · cases hh
  unfold proxyOf
  show (match (heapOf l).kind b with | .wrapper i => some i | _ => none) = none
  split
  · rename_i i hi; exact absurd hi (this i)
  · rfl

theorem gop_plain {a : Nat} {k : PKey} {v : XJ PV} {w e c : Bool} (h : (heapOf l).gop a k = some (.data v w e c)) : proxyOf (envOf l) v = none := by
  unfold Heap.gop at h
  by_cases hl : a < l.length
  · obtain ⟨b, h1, h2⟩ := strip_lt l a a (Nat.le_refl _) hl
    rw [h1] at h
    simp only [heapOf_lt l h2] at h
    have := find_mem _ _ _ h
    simp only [normal, List.mem_filter] at this
    obtain ⟨_, h3⟩ := this
    cases v with
    | ext b => exact no_proxy_lt l (by simpa using h3)
    | prx i => cases h3
    | _ => rfl
  · have hg := heapOf_ge l (Nat.le_of_not_lt hl)
    rcases outer_cases (a - l.length) with e | e
    · have : (heapOf l).strip a = .prx ((a - l.length) / 2) := by
        unfold Heap.strip; rw [hg, e]
      rw [this] at h; cases h
    · rw [Heap.strip_self (by rw [hg, e])] at h
      simp only [hg, e] at h; cases h

theorem chain_plain : ∀ (n a : Nat), a ≤ n → ∀ {k : PKey} {v : XJ PV} {w e c : Bool}, (heapOf l).chain a k = some (.data v w e c) → proxyOf (envOf l) v = none := by
  intro n
  induction n with
  | zero =>
    intro a ha k v w e c h
    unfold Heap.chain at h
    split at h
    · rename_i d hd; cases h; exact gop_plain l hd
    · split at h
      · split at h
        · split at h
          · omega
          · cases h
        · cases h
      · cases h
  | succ n ih =>
    intro a ha k v w e c h
    unfold Heap.chain at h
    split at h
    · rename_i d hd; cases h; exact gop_plain l hd
    · split at h
      · split at h
        · split at h
          · exact ih _ (by omega) h
          · cases h
        · cases h
      · cases h

/-- No object of the input holds a state proxy. -/
theorem clean : Clean (envOf l) ([] : List (HObj PV)) := by
  intro t k v w e c h
  cases t with
  | ext a => exact gop_plain l h
  | ho a => cases h
  | _ => cases h

theorem plain : Plain (envOf l) where
  fns := fun f t args h a h' e => by cases e; rfl
  inh := fun os t k v w e c h => by
    have key : ∀ a, (heapOf l).toT.inh a k = some (.data v w e c) → proxyOf (envOf l) v = none := fun a h => by
      simp only [Heap.toT] at h
      split at h
      · cases h
      · exact chain_plain l a a (Nat.le_refl _) h
    cases t with
    | ext a => exact key a h
    | ho a =>
      simp only [tInh] at h
      split at h
      · cases h
      · split at h
        · rename_i d hd
          cases h
          exact gop_plain l hd
        · exact key _ h
    | _ => cases h

/-! ### `Avoids` -/

/-- An operation that reads, assigns or deletes a property of another proxy, or another property of the same proxy that is no index and not `length`, does
  not touch the property. -/
theorem avoids_other {P : Type} [DecidableEq P] {E : Env P} {h : H P} {i j : Nat} {k k' : PKey} (hn : j ≠ i ∨ (k' ≠ k ∧ (∀ n, k' ≠ .idx n) ∧ k' ≠ .length)) (v : XJ P) :
    Avoids E [.get (.prx j) k', .set (.prx j) k' v, .del (.prx j) k', .declare false v, .enter .effect, .leave] h i k := by
  intro s _ a ha
  have h1 : ¬ (j = i ∧ k' = k) := fun hh => hn.elim (fun h => h hh.1) (fun h => h.1 hh.2)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨_, _, rfl⟩
  · refine .inr ⟨fun j' hj k'' ht => ?_, fun i hi => by cases hi⟩
    cases hj
    cases ht with
    | self => exact h1
    | grow hh => exact fun h2 => hn.elim (fun h => h h2.1) (fun h => h.2.1 _ hh)
    | cut n hh => exact fun h2 => hn.elim (fun h => h h2.1) (fun h => h.2.2 hh)
  · exact .inr ⟨fun j' hj => by cases hj; exact h1, fun i hi => by cases hi⟩
  · exact .inr trivial
  · exact .inr trivial
  · exact .inr trivial

/-! ### Concrete objects -/

/-- %Object.prototype%, %Array.prototype%, the prototype of a class, an instance of the class, `Object.create(null)`, a function whose prototype is
  %Object.prototype%, an exports object, `Object.create(Array.prototype)`, `{ v: 1 }`, `[1]`, and `{ a: s, b: s, list: l }`. -/
def objs : List (Host PV) :=
  [{}, { proto := some (.ext 0), arr := true }, { proto := some (.ext 0) }, { proto := some (.ext 2) }, {}, { proto := some (.ext 0), call := true },
    { proto := some (.ext 0), comp := true }, { proto := some (.ext 1) }, { proto := some (.ext 0), props := [(.str "v", .data (.prim (.num 1)) true true true)] },
    { proto := some (.ext 1), arr := true, props := [(.length, .data (.prim (.num 1)) true false false), (.idx 0, .data (.prim (.num 1)) true true true)] },
    { proto := some (.ext 0), props := [(.str "a", .data (.ext 8) true true true), (.str "b", .data (.ext 8) true true true), (.str "list", .data (.ext 9) true true true)] }]

/-- Every form of `Listed` has an object. -/
example : Listed (heapOf objs) (.ext 5) ∧ Listed (heapOf objs) (.ext 4) ∧ Listed (heapOf objs) (.ext 3) ∧ (heapOf objs 6).comp = true :=
  ⟨.func (by unfold Heap.call; rw [Heap.strip_self rfl]; rfl), .nullProto rfl rfl, .proto (t := .ext 2) rfl rfl (by simp) (by simp), rfl⟩

theorem plain_mark {a : Nat} (h : (heapOf objs a).pxy = none) (h0 : (heapOf objs a).proto = some (.ext 0) ∨ (heapOf objs a).proto = some (.ext 1)) (ha : 1 < a) :
    (heapOf objs).mark a = .no := by
  have m0 : (heapOf objs).mark 0 = .no := by unfold Heap.mark; rfl
  have m1 : (heapOf objs).mark 1 = .no := by
    unfold Heap.mark
    show (if _h : 0 < 1 then (heapOf objs).mark 0 else .no) = .no
    simp [m0]
  unfold Heap.mark
  rw [h]
  rcases h0 with h0 | h0 <;> rw [h0]
  · simp [m0]
  · simp [m1]

theorem proxyable_of {a : Nat} (h : (heapOf objs a).pxy = none) (h0 : (heapOf objs a).proto = some (.ext 0) ∨ (heapOf objs a).proto = some (.ext 1)) (ha : 1 < a)
    (h1 : (heapOf objs a).comp = false) (h2 : (heapOf objs a).call = false) (m : H PV) : Proxyable (heapOf objs) m (.ext a) where
  obj := rfl
  mark := (mark_beq a).2 (plain_mark h h0 ha)
  exports := h1
  call := by simp only [callable, Heap.call, Heap.strip_self h]; exact h2
  proto := by
    rw [(getProto_ext (heap_ok objs) (plain_mark h h0 ha) m).1]
    simp only [Heap.proto, Heap.strip_self h]
    rcases h0 with h0 | h0 <;> rw [h0] <;> rfl

theorem isArray_self {a : Nat} (h : (heapOf objs a).pxy = none) (m : H PV) : (heapOf objs).isArray m (.ext a) = (heapOf objs a).arr := by
  simp only [Heap.isArray, Heap.base, Heap.strip_self h, Heap.arrO]

/-- `Object.create(Array.prototype)` is proxied, and is no array; `[1]` is one. -/
example (m : H PV) : Proxyable (heapOf objs) m (.ext 7) ∧ (heapOf objs).isArray m (.ext 7) = false ∧ (heapOf objs).isArray m (.ext 9) = true :=
  ⟨proxyable_of rfl (.inr rfl) (by decide) rfl rfl m, isArray_self rfl m, isArray_self rfl m⟩

/-- The memory after `let p = $state(o)` for the last object, in which a reaction runs. -/
def hp : H PV := ⟨[⟨.ext 10, [], 1, false, 0⟩], [], 2, some .effect, 1, false, [], [], [], [(1, .ver 0)]⟩

theorem gop10 (k : PKey) : (heapOf objs).gop 10 k = Pkg04State06.find (heapOf objs 10).props k := by
  unfold Heap.gop; rw [Heap.strip_self rfl]

theorem ok_hp : Pkg04State07.Ok (envOf objs) hp σ0 where
  wf := ⟨by decide, fun j r h => by
      cases j with
      | zero =>
        cases h
        show some ((heapOf objs).kind 10) = some .plain
        unfold Heap.kind
        rw [plain_mark rfl (.inl rfl) (by decide)]
        unfold Heap.call Heap.proto Heap.isArr
        rw [Heap.strip_self rfl]; rfl
      | succ j => simp [prxAt, hp] at h, fun s h => by simp [hp, allSrcs] at h; subst h; decide, by decide⟩
  fresh := ⟨fun s h => by have : s ≠ cell := by unfold cell; have : 2 ≤ s := h; omega
                          simp [σ0, this], fun q h => by simp [hp] at h; subst h; decide, fun s h => absurd h List.not_mem_nil, by decide⟩

/-- The hypotheses of `get_deep`, `shared_initial` and `nested_read` hold together: two properties of the target refer to one object, and the running effect
  did not create the proxy. -/
example : ∃ a b h1 h2 B1 B2, a ≠ b ∧ (vGet (envOf objs) (.prx 0) (.str "a") hp).exec eq0 σ0 = (.ok (.prx a) h1, B1, σ0) ∧
    (vGet (envOf objs) (.prx 0) (.str "b") h1).exec eq0 σ0 = (.ok (.prx b) h2, B2, σ0) := by
  obtain ⟨a, b, h1, h2, B1, B2, _, _, c1, c2, c3, _⟩ := shared_initial (eq := eq0) (env_ok objs) rfl (heap_ok objs) (o := .prx 0) rfl ok_hp (r := ⟨.ext 10, [], 1, false, 0⟩) rfl
    (k1 := .str "a") (k2 := .str "b") (by decide) rfl rfl (x := .ext 8) (e1 := true) (e2 := true) (c1 := true) (c2 := true) (gop10 _) (gop10 _)
    (proxyable_of rfl (.inl rfl) (by decide) rfl rfl hp)
  exact ⟨a, b, h1, h2, B1, B2, c1, c2, c3⟩

example : ∃ n h1 B r1, (vGet (envOf objs) (.prx 0) (.str "list") hp).exec eq0 σ0 = (.ok (.prx n) h1, B, σ0) ∧ prxAt h1 n = some r1 ∧ r1.born = 0 ∧
    ∃ s, srcOf r1.sources .length = some s ∧ s ∉ h1.owned := by
  obtain ⟨n, h1, B, r1, c1, _, c2, _, c3, c4, c5, _, c6, _⟩ := nested_read (eq := eq0) (env_ok objs) rfl (heap_ok objs) (o := .prx 0) rfl ok_hp
    (h := hp) ⟨fun _ h => absurd h List.not_mem_nil, fun i r h ks hk => (ok_hp.wf.srcs _ ((allSrcs_mem h).2 ks hk)).2, fun _ _ _ _ _ _ _ => List.not_mem_nil⟩ rfl rfl (by decide)
    (r := ⟨.ext 10, [], 1, false, 0⟩) rfl (by decide) (k := .str "list") rfl (x := .ext 9) (e := true) (c := true) (gop10 _) (proxyable_of rfl (.inr rfl) (by decide) rfl rfl hp)
  obtain ⟨s, hs⟩ := c5 (by rw [c3]; exact isArray_self rfl hp)
  exact ⟨n, h1, B, r1, c1, c2, c4, s, hs, c6 _ _ (Rows46Gap.srcOf_mem _ _ _ hs)⟩

/-- `p.self = p` in the effect: the hypotheses of `cycle_self` hold. -/
example (n : Nat) : ∃ B, (walk (envOf objs) (List.replicate n (.str "self")) (.prx 0) (after (envOf objs) eq0 [.set (.prx 0) (.str "self") (.prx 0)] hp σ0).1).exec eq0
    (after (envOf objs) eq0 [.set (.prx 0) (.str "self") (.prx 0)] hp σ0).2 =
      (.ok (.prx 0) (after (envOf objs) eq0 [.set (.prx 0) (.str "self") (.prx 0)] hp σ0).1, B, (after (envOf objs) eq0 [.set (.prx 0) (.str "self") (.prx 0)] hp σ0).2) :=
  cycle_self (env_ok objs) (fun _ _ _ => rfl) ok_hp (.inr rfl) (by decide) ⟨⟨.ext 10, [], 1, false, 0⟩, rfl, .inr (.inl (by
    have h1 : (heapOf objs).gop 10 (.str "self") = none := gop10 _
    have h0 : (heapOf objs).chain 0 (.str "self") = none := by
      unfold Heap.chain Heap.gop; rw [Heap.strip_self rfl]; rfl
    have h2 : (heapOf objs).chain 10 (.str "self") = none := by
      unfold Heap.chain
      rw [h1, Heap.strip_self rfl]
      show (if _h : 0 < 10 then (heapOf objs).chain 0 _ else none) = none
      simp [h0]
    show (((heapOf objs).gop 10 (.str "self")).isSome || inhIgnored (envOf objs) [] (.ext 10) (.str "self")) = false
    unfold inhIgnored
    show (((heapOf objs).gop 10 (.str "self")).isSome || (if !((heapOf objs).chain 10 (.str "self")).isSome || ((heapOf objs).gop 10 (.str "self")).isSome then false else _)) = false
    rw [h1, h2]; rfl))⟩ n

/-- `let p = $state(o), q = $state(o)` before the program: the hypotheses of `distinct_states` hold. -/
example : ∃ a b s s' h1 h2, a ≠ b ∧ s ≠ s' ∧ stateVar (envOf objs) false (.ext 10) h0 = .ret (.ok s h1) ∧ stateVar (envOf objs) false (.ext 10) h1 = .ret (.ok s' h2) ∧
    val h2 σ0 s = .prx a ∧ val h2 σ0 s' = .prx b := by
  obtain ⟨a, b, s, s', h1, h2, c1, c2, c3, c4, c5, c6, _⟩ := distinct_states (eq := eq0) (env_ok objs) (plain objs) rfl (heap_ok objs) (ok_start0 objs) (clean objs)
    (proxyable_of (a := 10) rfl (.inl rfl) (by decide) rfl rfl h0)
  exact ⟨a, b, s, s', h1, h2, c1, c2, c3, c4, c5, c6⟩

/-- After `let p = $state(o), q = $state(o)`, any statements through `p` leave the first read of `q.list.length` at the length of the target: the hypotheses of
  `distinct_unread` hold, for a path through an array. -/
example : ∃ a b h2, a ≠ b ∧ ∀ as : List (PAct PV), (∀ x ∈ as, proxyOf (envOf objs) x.value = none) →
    let c := (runP (envOf objs) (.prx a) as h2).exec eq0 σ0
    ∃ h' B, (walk (envOf objs) [.str "list", .length] (.prx b) c.1.mem).exec eq0 c.2.2 = (.ok (.prim (.num 1)) h', B, c.2.2) := by
  obtain ⟨a, b, s, s', h1, h2, c1, _, _, _, _, _, c2⟩ := distinct_unread (eq := eq0) (env_ok objs) (plain objs) rfl (heap_ok objs) (ok_start0 objs) (clean objs)
    (proxyable_of (a := 10) rfl (.inl rfl) (by decide) rfl rfl h0)
  refine ⟨a, b, h2, c1, fun as hv => ?_⟩
  have h9 : (heapOf objs).gop 9 .length = some (.data (.prim (.num 1)) true false false) := by
    unfold Heap.gop; rw [Heap.strip_self rfl]; rfl
  have hl : (.prim ((envOf objs).O.ofNat (tLen (envOf objs) h2.objs (.ext 9))) : XJ PV) = .prim (.num 1) := by
    have : tGop (envOf objs) h2.objs (.ext 9) .length = some (.data (.prim (.num 1)) true false false) := h9
    unfold tLen; rw [this]; rfl
  have hp : RawPath (envOf objs) (heapOf objs) h2 (.ext 10) [.str "list", .length] (.prim (.num 1)) := by
    rw [← hl]
    exact .len (y := .ext 9) (e := true) (c := true) (gop10 _) (proxyable_of rfl (.inr rfl) (by decide) rfl rfl h2) (isArray_self rfl h2)
  obtain ⟨w, h', B, e, hc⟩ := c2 a b (.inl ⟨rfl, rfl⟩) _ _ _ (.inl (by decide)) hp as hv
  rcases hc with ⟨_, rfl⟩ | ⟨hc, _⟩
  · exact ⟨h', B, e⟩
  · exact absurd hc.obj (by simp [isObj])

/-- The user Proxy that a program makes of a state proxy is returned as it is, and so is the object that inherits from one. -/
example (i : Nat) : Kept (envOf objs) (.ext ((jsOf objs).wrapper i)) ∧ proxyOf (envOf objs) (.ext ((jsOf objs).wrapper i)) = some i ∧
    Kept (envOf objs) (.ext ((jsOf objs).create i)) := by
  have e1 : heapOf objs (objs.length + 2 * i) = { pxy := some (.prx i, none) } := by
    rw [heapOf_ge objs (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; unfold outer
    rw [ite_eq_left (by omega), show 2 * i / 2 = i by omega]
  have e2 : heapOf objs (objs.length + (2 * i + 1)) = { proto := some (.prx i) } := by
    rw [heapOf_ge objs (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; unfold outer
    rw [ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]
  obtain ⟨h1, h2⟩ := wrapper_kept (E := envOf objs) (a := objs.length + 2 * i) (i := i) rfl (heap_ok objs) (by rw [e1])
  exact ⟨h1, h2, non_proxyable rfl (heap_ok objs) (.proto (a := objs.length + (2 * i + 1)) (t := .prx i) (by rw [e2]) (by rw [e2]) (by simp) (by simp))⟩

end SvelteReactivity.Pkg04State07.Examples
