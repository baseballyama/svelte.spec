/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-10: the requirements lib.store.derived.single, .array, .auto, .manual, .lazy, .stopped, .restart, .falsy, and the parts of
  .glitch-free and .reentrant-write that hold for all programs. `Reach w` is true for the state after every program (`main_reach`).
-/
import SvelteStdlib.Pkg20StdlibReactivity10Proofs

namespace SvelteStdlib
namespace Pkg20StdlibReactivity10

open Store (upd)

variable {H : User} {k : Nat} {w w' : World} {r : Res} {a c : List Ev} {p : Nat} {vs : List (Option Value)} {f : Value} {args : List Value}

/-- A period belongs to one store. -/
theorem opened_uniq (h : Reach w) {s s' n n' : Nat} (h1 : .opened s p n ∈ w.log) (h2 : .opened s' p n' ∈ w.log) : s = s' ∧ n = n' := by
  have V := h.inv.view
  obtain ⟨_, a1, a2⟩ := V.opened _ _ _ h1
  obtain ⟨_, b1, b2⟩ := V.opened _ _ _ h2
  exact ⟨a1.symm.trans b1, a2.trans b2.symm⟩

/-- A store is created once. -/
theorem made_uniq (h : Reach w) {s : Nat} {κ κ' : Kind} {u u' : Value} (h1 : .made s κ u ∈ w.log) (h2 : .made s κ' u' ∈ w.log) : κ = κ' :=
  (h.inv.view.made _ _ _ h1).2.symm.trans (h.inv.view.made _ _ _ h2).2

/-! ## The arguments of the callback -/

/-- **lib.store.derived.single**: in every program, the callback of a store that `derived` created from one store that is no array is called with the value `x` of that store (not with an array) as its first argument.
    `x` is the value that the store has at the time of the call, unless a notification of it is queued, or one of the exceptions of `fn_values`; it always is a value that the store had. -/
theorem single (h : Reach w) (hl : w.log = a ++ .call (.fn p vs) f args :: c) {s n : Nat} {ds : List Value} {fn u : Value} {au : Bool} (hs : .opened s p n ∈ w.log)
    (hm : .made s (.derived ds true fn au) u ∈ w.log) :
    ∃ d x sid w1, ds = [.store d] ∧ args = [x, .fn (.set s), .fn (.update s)] ∧ Reach w1 ∧ w1.log = a ∧ .join d sid (.dep p 0) ∈ a ∧ ((∃ k, .made d k x ∈ a) ∨ ∃ b, .wrote d x b ∈ a) ∧
      (¬ Messy a → ¬ Missed a d p 0 → .closing p ∉ a → (∀ e, e ∈ w1.queue.drop w1.idx → e.1 ≠ sid) → x = valueAt a d) := by
  obtain ⟨w1, s', ds', sg, au', u', h1, h2, h3, h4, h5, h6, h7, h8⟩ := fn_values h hl
  have sub : ∀ e, e ∈ a → e ∈ w.log := fun e he => by rw [hl]; exact List.mem_append_left _ he
  obtain ⟨rfl, _⟩ := opened_uniq h hs (sub _ h4)
  cases made_uniq h hm (sub _ h3)
  have hd := made_single (h2 ▸ h1.inv.legal) h3
  obtain ⟨d, sid, x, q1, q2, q3, q4, q5⟩ := h8 0 (by omega)
  refine ⟨d, x, sid, w1, ?_, ?_, h1, h2, q2, q4, q5⟩
  · match ds, hd, q1 with
    | [y], _, q1 => cases q1; rfl
  · rw [h7, q3]; rfl

/-- **lib.store.derived.array**: in every program, the callback of a store that `derived` created from an array of stores is called with the array `values` as its first argument, and that array has at the time of the call
    one element for each element of `stores`, in order: a value `x` of that store. `x` is the value that the store has at the time of the call, with the exceptions of `fn_values`. For an empty array it is an empty array. -/
theorem array (h : Reach w) (hl : w.log = a ++ .call (.fn p vs) f args :: c) {s n : Nat} {ds : List Value} {fn u : Value} {au : Bool} (hs : .opened s p n ∈ w.log)
    (hm : .made s (.derived ds false fn au) u ∈ w.log) :
    args = [.values p, .fn (.set s), .fn (.update s)] ∧ vs.length = ds.length ∧ ∃ w1, Reach w1 ∧ w1.log = a ∧
      ∀ i, i < ds.length → ∃ d sid x, ds[i]? = some (.store d) ∧ .join d sid (.dep p i) ∈ a ∧ vs[i]? = some (some x) ∧ ((∃ k, .made d k x ∈ a) ∨ ∃ b, .wrote d x b ∈ a) ∧
        (¬ Messy a → ¬ Missed a d p i → .closing p ∉ a → (∀ e, e ∈ w1.queue.drop w1.idx → e.1 ≠ sid) → x = valueAt a d) := by
  obtain ⟨w1, s', ds', sg, au', u', h1, h2, h3, h4, h5, h6, h7, h8⟩ := fn_values h hl
  have sub : ∀ e, e ∈ a → e ∈ w.log := fun e he => by rw [hl]; exact List.mem_append_left _ he
  obtain ⟨rfl, _⟩ := opened_uniq h hs (sub _ h4)
  cases made_uniq h hm (sub _ h3)
  exact ⟨by rw [h7]; rfl, h6, w1, h1, h2, h8⟩

/-! ## `derived` -/

/-- **lib.store.derived.falsy**: `derived` throws an `Error`, and creates no store, if and only if `stores` is a falsy value that is no array, or an array with a falsy element (one that is `undefined` is
    undefined behavior). The callback is not looked at before. -/
theorem falsy (len : Nat → Nat) (w : World) (stores : Stores) (fn init : Value) :
    ((w.derive len stores fn init).1 = .err .error ↔ match stores with | .one v => v.toBool = false | .array l => ∃ v, v ∈ l ∧ v.toBool = false) ∧
    ((w.derive len stores fn init).1 = .err .error → (w.derive len stores fn init).2 = w) := by
  have h : (stores.deps.any fun d => !d.toBool) = true ↔ match stores with | .one v => v.toBool = false | .array l => ∃ v, v ∈ l ∧ v.toBool = false := by
    cases stores <;> simp [Stores.deps]
  rw [← h]
  unfold World.derive
  split
  · next e => simp [e]
  · next e => simp only [e]; split <;> simp

/-- The result of `derived` for truthy stores and a function of user code, or `set` or `update` of a store: a store with initialValue as its value that is automatic if and only if the `length` of the callback is less than 2. -/
theorem derive_kind (len : Nat → Nat) (w : World) (stores : Stores) (g : Fn) (init : Value) (h : ∀ v, v ∈ stores.deps → v.toBool = true) :
    w.derive len stores (.fn g) init = (.ok (.store w.nstore), w.make (.derived stores.deps stores.single (.fn g) (match g with | .user n => len n < 2 | _ => true)) init) := by
  have : (stores.deps.any fun d => !d.toBool) = false := by simp; exact h
  unfold World.derive
  rw [this]; cases g <;> rfl

/-- The `length` of a callback counts the parameters before the first one with a default value, or the rest parameter: neither that one nor those after it count (lib.store.derived.auto). -/
theorem length_eq (n : Nat) (q : Param) (ps : List Param) (h : q ≠ .plain) : length (List.replicate n .plain ++ q :: ps) = n ∧ length (List.replicate n .plain) = n := by
  induction n with
  | zero => cases q <;> first | exact absurd rfl h | exact ⟨rfl, rfl⟩
  | succ n ih => rw [List.replicate_succ]; exact ⟨congrArg (· + 1) ih.1, congrArg (· + 1) ih.2⟩

/-- An empty array is accepted (lib.store.derived.array). -/
theorem array_empty (len : Nat → Nat) (w : World) (g : Fn) (init : Value) : ∃ au, w.derive len (.array []) (.fn g) init = (.ok (.store w.nstore), w.make (.derived [] false (.fn g) au) init) :=
  ⟨_, derive_kind len w (.array []) g init (by simp [Stores.deps])⟩

/-! ## The result of the callback -/

/-- **sync** (step 5 of DerivedStart) of a period in which nothing is pending: unless the cleanup function throws, the callback is called, with the values that the dependencies delivered; if it is automatic, its result `x` is then passed to StoreSet;
    otherwise a function is kept as the cleanup function, another result is ignored, and no store changes. -/
theorem sync_run (h : run H k (.sync p) w = some (r, w')) {ds : List Value} {sg au : Bool} (hk : (w.store (w.per p).store).kind = .derived ds sg f au) (hn : w.isPending p = false) :
    ∃ k', (∃ g e, (w.per p).cleanup = some g ∧ r = .err e ∧ run H k' (.call (.cleanup p) g []) (w.note (.sync p)) = some (.err e, w')) ∨
      ∃ w1 y w2, ((w.per p).cleanup = none ∧ w1 = w.note (.sync p) ∨ ∃ g v, (w.per p).cleanup = some g ∧ run H k' (.call (.cleanup p) g []) (w.note (.sync p)) = some (.ok v, w1)) ∧
        run H k' (.call (.fn p (w1.elems p)) f [if sg then ((w1.per p).vals 0).getD .undef else .values p, .fn (.set (w.per p).store), .fn (.update (w.per p).store)]) w1 = some (y, w2) ∧
        (∀ e, y = .err e → r = .err e ∧ w' = w2) ∧
        ∀ x, y = .ok x → if au then run H k' (.set (w.per p).store x) w2 = some (r, w')
          else r = .ok .undef ∧ w' = w2.setCleanup p (if w2.callable x then some x else none) ∧ w'.store = w2.store ∧ w'.log = w2.log := by
  cases k with
  | zero => cases h
  | succ k =>
    refine ⟨k, ?_⟩
    simp only [run, step, hn, hk, Bool.false_eq_true, ite_false] at h
    rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
    · split at e1
      · cases e1
      · next g hg => exact .inl ⟨g, e, hg, rfl, e1⟩
    · refine .inr ⟨w1, ?_⟩
      have hc : (w.per p).cleanup = none ∧ w1 = w.note (.sync p) ∨ ∃ g v, (w.per p).cleanup = some g ∧ run H k (.call (.cleanup p) g []) (w.note (.sync p)) = some (.ok v, w1) := by
        split at e1
        · next hg => cases e1; exact .inl ⟨hg, rfl⟩
        · next g hg => exact .inr ⟨g, v, hg, e1⟩
      rcases andThen_some e2 with ⟨e, e3, rfl⟩ | ⟨x, w2, e3, e4⟩
      · exact ⟨_, _, hc, e3, fun _ h => by cases h; exact ⟨rfl, rfl⟩, fun _ h => (nomatch h)⟩
      · refine ⟨_, _, hc, e3, fun _ h => (nomatch h), fun _ h => ?_⟩
        cases h
        cases au with
        | true => exact e4
        | false => cases e4; exact ⟨rfl, rfl, rfl, rfl⟩

/-- **StoreSet**: a value that is equal to the value of the store changes nothing; another one becomes the value of the store, before anything else happens. -/
theorem set_run (h : run H k (.set p f) w = some (r, w')) : ((w.store p).value.safeEq f = true ∧ r = .ok .undef ∧ w' = w) ∨
    (w.store p).value.safeEq f = false ∧ ((w.publish p f).store p).value = f ∧ (∃ es, (w.publish p f).log = w.log ++ .wrote p f (w.store p).stop.isSome :: es) ∧
      ((r = .ok .undef ∧ w' = w.publish p f ∧ ((w.store p).stop.isSome = false ∨ w.queue ≠ [])) ∨ ∃ k', k = k' + 1 ∧ (w.store p).stop.isSome = true ∧ w.queue = [] ∧ run H k' .drain (w.publish p f) = some (r, w')) := by
  cases k with
  | zero => cases h
  | succ k =>
    simp only [run, step] at h
    split at h
    · next e => cases h; exact .inl ⟨e, rfl, rfl⟩
    · next e =>
      obtain ⟨l, P⟩ := published w p f
      refine .inr ⟨by simpa using e, by rw [P.store]; simp [upd], ⟨_, P.log.choose_spec.1⟩, ?_⟩
      split at h
      · next e =>
        obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 e
        exact .inr ⟨k, rfl, e1, List.isEmpty_iff.1 e2, h⟩
      · next e =>
        cases h
        refine .inl ⟨rfl, rfl, ?_⟩
        cases hb : (w.store p).stop.isSome with
        | false => exact .inl rfl
        | true => exact .inr fun h => e (by rw [hb, h]; rfl)

/-- **lib.store.derived.auto**: after an automatic callback returned the value `x`, `x` becomes the value of the store, as `set` does it: if `x` is not equal to the value of the store, the next event of the program is that `x` is written to it; otherwise nothing changes.
    That the callback is automatic if its `length` is less than 2 is `derive_kind` with `length_eq`; that it receives `set` and `update` is in `single` and `array`. -/
theorem auto (I : Inv w) (hp : p < w.nper) (hs : (w.per p).started = true) (h : run H k (.sync p) w = some (r, w')) {ds : List Value} {sg : Bool}
    (hk : (w.store (w.per p).store).kind = .derived ds sg f true) (hn : w.isPending p = false) :
    ∃ k' y w2, run H k' (.call (.fn p (w.elems p)) f [if sg then ((w.per p).vals 0).getD .undef else .values p, .fn (.set (w.per p).store), .fn (.update (w.per p).store)]) (w.note (.sync p)) = some (y, w2) ∧
      (∀ e, y = .err e → r = .err e ∧ w' = w2) ∧
      ∀ x, y = .ok x → ((w2.store (w.per p).store).value.safeEq x = true ∧ r = .ok .undef ∧ w' = w2) ∨
        (w2.store (w.per p).store).value.safeEq x = false ∧ ∃ live es, w'.log = w2.log ++ .wrote (w.per p).store x live :: es := by
  have hc : (w.per p).cleanup = none := I.shape.auto p ds sg f hk
  obtain ⟨k', ⟨g, _, e, _⟩ | ⟨w1, y, w2, ⟨_, rfl⟩ | ⟨g, _, e, _⟩, h2, h3, h4⟩⟩ := sync_run h hk hn
  · rw [hc] at e; cases e
  · refine ⟨k', y, w2, h2, h3, fun x hx => ?_⟩
    have c := Steps.one (b := 0) (m := 0) (.sync w p hs hn)
    have I1 := c.inv I
    obtain ⟨g2, P⟩ := run_steps k' (.call _ _ _) (b := w.nper) (m := 0) I1 (Nat.le_refl _) (Nat.zero_le _) (fun m => .callFn (w.note (.sync p)) p f ds sg true hp hk ⟨w.log, [], rfl, .inl rfl⟩) h2
    have I2 := g2.inv I1
    have F := g2.frame I1
    have h4 := h4 x hx
    simp only [ite_true] at h4
    obtain ⟨o1, o2, _⟩ := I.view.opened' p hp
    rcases set_run h4 with h | ⟨e1, _, ⟨es, e2⟩, h⟩
    · exact .inl h
    · refine .inr ⟨e1, (w2.store (w.per p).store).stop.isSome, ?_⟩
      rcases h with ⟨_, rfl, _⟩ | ⟨k2, _, _, _, h⟩
      · exact ⟨_, e2⟩
      · obtain ⟨l, hl⟩ := P x hx
        obtain ⟨u, m1⟩ := I.view.made' _ o2
        rw [hk] at m1
        have ho : Origin w2.log (w.per p).store x := .inr (.inr ⟨p, _, (w.deps p).length, ds, sg, f, u, by rw [hl]; exact List.getLast?_concat, F.mem (by simpa [World.note] using o1), F.mem (by simpa [World.note] using m1)⟩)
        have I3 := (Change.publish (b := 0) (m := 0) w2 _ x (Nat.lt_of_lt_of_le o2 F.nstore) ho).inv I2
        obtain ⟨es', e3⟩ := ((run_steps k2 .drain (b := 0) (m := 0) I3 (Nat.zero_le _) (Nat.zero_le _) trivial h).1.frame I3).log
        exact ⟨_, by rw [e3, e2]; simp only [List.append_assoc, List.cons_append]; rfl⟩
  · rw [hc] at e; cases e

/-- The value of a store is the last one that was written after any earlier point of the program; if none was, it is the value at that point. -/
theorem valueAt_append (a c : List Ev) (s : Nat) (h : ∀ v b, .wrote s v b ∉ c) (h' : ∀ k v, .made s k v ∉ c) : valueAt (a ++ c) s = valueAt a s := by
  induction c generalizing a with
  | nil => simp
  | cons e c ih =>
    have := ih (a ++ [e]) (fun v b h' => h v b (List.mem_cons_of_mem _ h')) fun k v h => h' k v (List.mem_cons_of_mem _ h)
    rw [List.append_assoc, List.singleton_append] at this
    rw [this, valueAt_snoc]
    cases e with
    | made t k v => have := h' k v; dsimp only; split
                    · next e => subst e; exact absurd List.mem_cons_self this
                    · rfl
    | wrote t v b => have := h v b; dsimp only; split
                     · next e => subst e; exact absurd List.mem_cons_self this
                     · rfl
    | _ => rfl

/-- The value of a store that was never written is the one that it was created with. -/
theorem value_made {l : List Ev} {s : Nat} {κ : Kind} {u : Value} (hm : .made s κ u ∈ l) (h1 : ∀ κ' v, .made s κ' v ∈ l → v = u) (h : ∀ v b, .wrote s v b ∉ l) : valueAt l s = u := by
  rcases value_origin (l := l) ⟨κ, u, hm⟩ with ⟨κ', h2⟩ | ⟨b, h2⟩
  · exact h1 _ _ h2
  · exact absurd h2 (h _ _)

/-- A value is written to a derived store with a manual callback only by a call of its `set` or `update`: never because the callback returned it (lib.store.derived.manual). -/
theorem manual_wrote (h : Reach w) {s : Nat} {ds : List Value} {sg : Bool} {fn u v : Value} {b : Bool} (hm : .made s (.derived ds sg fn false) u ∈ w.log) (hw : w.log = a ++ .wrote s v b :: c) :
    (∃ y args, a.getLast? = some (.call y (.fn (.set s)) args) ∧ v = arg args 0) ∨ a.getLast? = some (.ret (.upd s) v) ∧ ∃ y args, .call y (.fn (.update s)) args ∈ a := by
  have L := h.inv.legal
  have sub : ∀ e, e ∈ a → e ∈ w.log := fun e he => by rw [hw]; exact List.mem_append_left _ he
  rcases L a _ c hw with h1 | h1 | ⟨p, vs, n, ds', sg', fn', u', h1, h2, h3⟩
  · exact .inl h1
  · refine .inr ⟨h1, ?_⟩
    obtain ⟨a', e1⟩ := List.getLast?_eq_some_iff.1 h1
    obtain ⟨g, as, h2⟩ := L a' (.ret (.upd s) v) (.wrote s v b :: c) (by rw [hw, e1]; simp)
    obtain ⟨a2, c2, e2⟩ := List.append_of_mem h2
    obtain ⟨y, args, h3⟩ := L a2 (.call (.upd s) g as) (c2 ++ .ret (.upd s) v :: .wrote s v b :: c) (by rw [hw, e1, e2]; simp)
    exact ⟨y, args, by rw [e1, e2]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getLast? h3))⟩
  · cases made_uniq h hm (sub _ h3)

/-- **lib.store.derived.manual**: in every program, the value of a derived store with a manual callback is the initial value until its `set` or `update` is called, whatever its callback returned. (That the callback is manual if its `length` is 2 or more is `derive_kind`; that it receives `set` and
    `update` of the store is in `single` and `array`; that its result writes no store, and is kept only if it is a function, is in `sync_run`; that a write comes from a call of `set` or `update` is `manual_wrote`.) -/
theorem manual (h : Reach w) {s : Nat} {ds : List Value} {sg : Bool} {fn u : Value} (hm : .made s (.derived ds sg fn false) u ∈ w.log)
    (h1 : ∀ y args, .call y (.fn (.set s)) args ∉ w.log) (h2 : ∀ y args, .call y (.fn (.update s)) args ∉ w.log) : (w.store s).value = u := by
  have no : ∀ v b, .wrote s v b ∉ w.log := by
    intro v b hw
    obtain ⟨a, c, e⟩ := List.append_of_mem hw
    have sub : ∀ e, e ∈ a → e ∈ w.log := fun e' he => by rw [e]; exact List.mem_append_left _ he
    rcases manual_wrote h hm e with ⟨y, args, h3, _⟩ | ⟨_, y, args, h3⟩
    · exact h1 y args (sub _ (List.mem_of_getLast? h3))
    · exact h2 y args (sub _ h3)
  rw [h.inv.view.value]
  exact value_made hm (fun κ v hv => made_once h.inv.legal hv hm) no

/-! ## Subscriptions -/

/-- **lib.store.derived.lazy**, first part: a dependency of a derived store `d` is subscribed only in a period of `d` that has not finished its start, and that period was opened directly after a subscriber came to `d` when it had none. -/
theorem lazy_subscribe (h : Reach w) {s sid i : Nat} (hl : w.log = a ++ .join s sid (.dep p i) :: c) :
    .ready p ∉ a ∧ ∃ d n a0 sid' t c0, a = a0 ++ .join d sid' t :: .opened d p n :: c0 ∧ subsAt a0 d = [] := by
  have L := h.inv.legal
  obtain ⟨h1, d, ds, _, _, _, _, h2, _⟩ := L a _ c hl
  obtain ⟨a1, c1, e⟩ := List.append_of_mem h2
  obtain ⟨a0, sid', t, e1, h3⟩ := L a1 (.opened d p ds.length) (c1 ++ .join s sid (.dep p i) :: c) (by rw [hl, e]; simp)
  exact ⟨h1, d, ds.length, a0, sid', t, c1, by rw [e, e1]; simp, h3⟩

/-- **lib.store.derived.lazy**, second part: when the callback is called, all dependencies have been subscribed for its period, and each has delivered a value. -/
theorem lazy_call (h : Reach w) (hl : w.log = a ++ .call (.fn p vs) f args :: c) {s n : Nat} (hs : .opened s p n ∈ w.log) :
    ∀ i, i < n → ∃ d sid x, .join d sid (.dep p i) ∈ a ∧ .recv p i x ∈ a := by
  obtain ⟨w1, s', ds', sg, au', u', h1, h2, h3, h4, h5, h6, h7, h8⟩ := fn_values h hl
  obtain ⟨_, rfl⟩ := opened_uniq h hs (by rw [hl]; exact List.mem_append_left _ h4)
  intro i hi
  have hr := h2 ▸ synced h1 (h2 ▸ h5.sync_mem)
  obtain ⟨a1, c1, e⟩ := List.append_of_mem hr
  have L := h2 ▸ h1.inv.legal
  have ho : .opened s' p ds'.length ∈ a1 := opened_before h1 (h2 ▸ e) (h2 ▸ h4)
  obtain ⟨d, sid, j1, j2⟩ := (L a1 _ c1 e).2 _ _ ho i hi
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 j2
  have sub : ∀ x, x ∈ a1 → x ∈ a := fun x h => by rw [e]; exact List.mem_append_left _ h
  exact ⟨d, sid, x, sub _ j1, sub _ (mem_of_lastRecv hx)⟩

/-- **lib.store.derived.lazy**, third part: when the last subscriber of a started derived store unsubscribes (and no function throws), its period is over, and no dependency of that period has a subscriber record of it any more. -/
theorem lazy_unsubscribe (h : Reach w) {sid : Nat} (hs : sid < w.nsub) (ho : (w.sub sid).out = true) (he : ((w.leave sid).store (w.sub sid).store).subs = [])
    (hp : (w.store (w.sub sid).store).stop = some (.period p)) {v : Value} (hr : run H k (.unsub sid) w = some (.ok v, w')) :
    .over p ∈ w'.log ∧ (w'.store (w.sub sid).store).stop = none ∧ ∀ x, x < w'.nsub → ∀ i, (w'.sub x).tgt = .dep p i → x ∉ (w'.store (w'.sub x).store).subs := by
  have I := h.inv
  have g := (run_steps k (.unsub sid) I (Nat.zero_le _) (Nat.zero_le _) ⟨hs, .inl ho⟩ hr).1
  have E := g.extra I h.extra
  suffices .over p ∈ w'.log ∧ (w'.store (w.sub sid).store).stop = none from ⟨this.1, this.2, fun x hx i ht => E.gone p this.1 x hx i ht⟩
  cases k with
  | zero => cases hr
  | succ k =>
    simp only [run, step] at hr
    have hp' : ((w.leave sid).store (w.sub sid).store).stop = some (.period p) := by
      rw [← hp]; unfold World.leave; dsimp only; split
      · simp [upd]
      · rfl
    rw [ite_eq_left he, hp'] at hr
    dsimp only at hr
    rcases andThen_some hr with ⟨e, _, e2⟩ | ⟨v1, w1, e1, e2⟩
    · cases e2
    · cases e2
      have I1 := (Change.leave (b := 0) (m := 0) w sid hs (.inl ho)).inv I
      have hb := (I1.shape.began _ _ (I1.shape.stop _ _ hp')).2
      have : .over p ∈ w1.log := (run_steps k (.stop p) (b := 0) (m := 0) I1 (Nat.zero_le _) (Nat.zero_le _) ⟨by rw [hb]; exact hp', by rw [hb]; exact he⟩ e1).2 _ rfl
      exact ⟨by simpa [World.halt] using this, by simp [World.halt, upd]⟩

/-- **lib.store.derived.lazy**: while a derived store is not started, no dependency has a subscriber record of a period of it that had started. (`Messy`: the store was subscribed again by a function that stops it.) -/
theorem lazy_idle (h : Reach w) (hm : ¬ Messy w.log) {s : Nat} (hs : (w.store s).stop = none) (hb : .began s p ∈ w.log) :
    .over p ∈ w.log ∧ ∀ x, x < w.nsub → ∀ i, (w.sub x).tgt = .dep p i → x ∉ (w.store (w.sub x).store).subs := by
  have ho : .over p ∈ w.log := Classical.byContradiction fun h' => by have := h.inv.queue.tidy hm p s hb h'; rw [hs] at this; cases this
  exact ⟨ho, h.extra.gone p ho⟩

/-! ## Stopped stores -/

/-- **lib.store.derived.stopped**: after a period of a derived store is over (that is what the unsubscriber of its last subscriber does, `lazy_unsubscribe`), a notification of a dependency that was already queued calls nothing: it is only
    noted in the variables of the old period, and the loop goes on with the next notification. -/
theorem stopped (h : Reach w) (ho : .over p ∈ w.log) {sid i : Nat} {v : Value} (hq : w.queue[w.idx]? = some (sid, v)) (ht : (w.sub sid).tgt = .dep p i) (hr : run H (k + 2) .drain w = some (r, w')) :
    run H (k + 1) .drain (w.pop.recv p i v) = some (r, w') ∧ (w.pop.recv p i v).log = w.log ++ [.recv p i v] ∧ (w.pop.recv p i v).store = w.store ∧ (w.pop.recv p i v).queue = w.queue := by
  have hs : (w.per p).started = false := Bool.eq_false_iff.2 fun h' => ((h.inv.view.started p).1 h').2 ho
  have e : w.pop.reach sid v = w.pop.recv p i v := by unfold World.reach; rw [show (w.pop.sub sid).tgt = _ from ht]
  have hs' : ((w.pop.recv p i v).per p).started = false := by simpa [World.recv, World.pop, upd] using hs
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [run] at hr
  simp only [step, hq, e] at hr
  have hf : run H (k + 1) (.fire (.deliver sid) sid v) (w.pop.recv p i v) = ok .undef (w.pop.recv p i v) := by
    simp only [run, step, show ((w.pop.recv p i v).sub sid).tgt = _ from ht, hs', Bool.false_eq_true, ite_false]
  rw [hf] at hr
  exact hr

/-- After a period is over, its callback is never called, except when it became over in the cleanup function that this performance of sync called just before; an automatic callback has none. -/
theorem stopped_call (h : Reach w) (hl : w.log = a ++ .call (.fn p vs) f args :: c) (ho : .over p ∈ a) :
    ∃ a0 g m x, a = a0 ++ .sync p :: .call (.cleanup p) g [] :: m ++ [.ret (.cleanup p) x] ∧ .over p ∉ a0 ∧ .over p ∈ m ∧ ∃ s n ds sg u, .opened s p n ∈ a ∧ .made s (.derived ds sg f false) u ∈ a := by
  obtain ⟨w1, s', ds', sg, au', u', h1, h2, h3, h4, h5, h6, h7, h8⟩ := fn_values h hl
  have L := h2 ▸ h1.inv.legal
  obtain ⟨a0, c0, e, h9⟩ := h5
  have hn : .over p ∉ a0 := (L a0 _ c0 e).2.1
  rcases h9 with rfl | ⟨rfl, g, m, x, rfl⟩
  · rw [e] at ho; simp at ho; exact absurd ho hn
  · refine ⟨a0, g, m, x, by rw [e]; simp, hn, ?_, s', _, ds', sg, u', h4, h3⟩
    rw [e] at ho; simpa [hn] using ho

/-! ## Pending dependencies -/

/-- **lib.store.derived.glitch-free**, first part: whatever the program does, sync decides to call the callback only when no dependency is pending; between that and the call, only the cleanup function of a manual callback is called. So nothing is pending when an automatic
    callback is called; nor when a manual one is called, unless its own cleanup function has just written a dependency. -/
theorem glitch_free (h : Reach w) (hl : w.log = a ++ .call (.fn p vs) f args :: c) {s n : Nat} (hs : .opened s p n ∈ w.log) :
    ∃ a0 c0, a = a0 ++ .sync p :: c0 ∧ (∀ i, i < n → pendingAt a0 p i = false) ∧
      ((c0 = [] ∧ ∀ i, i < n → pendingAt a p i = false) ∨ ∃ g m x ds sg u, c0 = .call (.cleanup p) g [] :: m ++ [.ret (.cleanup p) x] ∧ .made s (.derived ds sg f false) u ∈ a ∧
        ((∀ i, .pend p i ∉ m) → ∀ i, i < n → pendingAt a p i = false)) := by
  obtain ⟨w1, s', ds', sg, au', u', h1, h2, h3, h4, h5, h6, h7, h8⟩ := fn_values h hl
  obtain ⟨rfl, rfl⟩ := opened_uniq h hs (by rw [hl]; exact List.mem_append_left _ h4)
  have L := h2 ▸ h1.inv.legal
  obtain ⟨a0, c0, e, h9⟩ := h5
  have ho : .opened s p ds'.length ∈ a0 := by
    obtain ⟨a1, c1, e1⟩ := List.append_of_mem (L a0 _ c0 e).1
    have := opened_before h1 (a := a1) (c := c1 ++ .sync p :: c0) (by rw [h2, e, e1]; simp) (h2 ▸ h4)
    rw [e1]; exact List.mem_append_left _ this
  have hn := (L a0 _ c0 e).2.2 _ _ ho
  refine ⟨a0, c0, e, hn, ?_⟩
  have keep : ∀ (l : List Ev) i, (∀ i, .pend p i ∉ l) → pendingAt a0 p i = false → pendingAt (a0 ++ l) p i = false := by
    intro l i hl h
    refine snoc_ind (P := fun l => (∀ i, .pend p i ∉ l) → pendingAt (a0 ++ l) p i = false) (by simpa using h) (fun l e ih hl => ?_) l hl
    have ih := ih fun i h => hl i (List.mem_append_left _ h)
    rw [← List.append_assoc, pendingAt_snoc]
    have := hl i
    grind
  rcases h9 with rfl | ⟨rfl, g, m, x, rfl⟩
  · exact .inl ⟨rfl, fun i hi => by rw [e]; exact keep _ i (by simp) (hn i hi)⟩
  · exact .inr ⟨g, m, x, ds', sg, u', rfl, h3, fun hm i hi => by rw [e]; exact keep _ i (by simpa using hm) (hn i hi)⟩

/-! ## A queued value is delivered even if the dependency has a later one -/

/-- What a call that is made while the queue is not empty does with the queue and with the values that the dependencies of the period `p` delivered: it only adds notifications, and delivers nothing. -/
structure Waits (p : Nat) (w w' : World) : Prop where
  queue : ∃ l, w'.queue = w.queue ++ l
  idx : w'.idx = w.idx
  nper : w.nper ≤ w'.nper
  vals : (w'.per p).vals = (w.per p).vals
  nsub : w.nsub ≤ w'.nsub
  tgt : ∀ x, x < w.nsub → (w'.sub x).tgt = (w.sub x).tgt

theorem Waits.refl (p : Nat) (w : World) : Waits p w w := ⟨⟨[], by simp⟩, rfl, Nat.le_refl _, rfl, Nat.le_refl _, fun _ _ => rfl⟩

theorem Waits.trans {w1 w2 : World} (h : Waits p w w1) (g : Waits p w1 w2) : Waits p w w2 := by
  obtain ⟨l, h1⟩ := h.queue; obtain ⟨l', h2⟩ := g.queue
  exact ⟨⟨l ++ l', by rw [h2, h1, List.append_assoc]⟩, g.idx.trans h.idx, Nat.le_trans h.nper g.nper, g.vals.trans h.vals, Nat.le_trans h.nsub g.nsub, fun x hx => (g.tgt x (Nat.lt_of_lt_of_le hx h.nsub)).trans (h.tgt x hx)⟩

theorem waits_reach (w : World) (sid : Nat) (v : Value) (h : ∀ i, (w.sub sid).tgt ≠ .dep p i) : Waits p w (w.reach sid v) := by
  unfold World.reach
  split
  · next q i e =>
    refine ⟨⟨[], by simp [World.recv]⟩, rfl, Nat.le_refl _, ?_, Nat.le_refl _, fun _ _ => rfl⟩
    have : p ≠ q := by rintro rfl; exact h i e
    simp [World.recv, upd, this]
  · exact .refl _ _

/-- The tasks that do not belong to the start of the period `p`, and are not the delivery loop. -/
def Apart (p : Nat) : Task → Prop
  | .drain => False
  | .sub _ (.dep q _) => q ≠ p
  | .loop q _ => q ≠ p
  | _ => True

/-- While the queue is not empty, a run delivers nothing. (Only the first call of the run callback of a new record calls it at once.) -/
theorem run_waits : ∀ (k : Nat) (task : Task) {w w' : World} {r : Res}, w.queue ≠ [] → p < w.nper → Apart p task → run H k task w = some (r, w') → Waits p w w' := by
  intro k
  induction k with
  | zero => intro task w w' r _ _ _ h; cases h
  | succ k ih =>
  intro task w w' r hq hp ht h
  have go : ∀ {t : Task} {w1 w2 : World} {r : Res}, Waits p w w1 → Apart p t → run H k t w1 = some (r, w2) → Waits p w w2 := by
    intro t w1 w2 r h1 h2 h3
    obtain ⟨l, h4⟩ := h1.queue
    exact h1.trans (ih t (by rw [h4]; simp [hq]) (Nat.lt_of_lt_of_le hp h1.nper) h2 h3)
  have A : ∀ {x : Out} {g : Value → World → Out}, (∀ r w1, x = some (r, w1) → Waits p w w1) → (∀ v w1 r w2, Waits p w w1 → g v w1 = some (r, w2) → Waits p w w2) → x.andThen g = some (r, w') → Waits p w w' := by
    intro x g h1 h2 h
    rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
    · exact h1 _ _ e1
    · exact h2 _ _ _ _ (h1 _ _ e1) e2
  have O : ∀ {x : Value} {w1 w2 : World} {r : Res}, Waits p w w1 → ok x w1 = some (r, w2) → Waits p w w2 := fun h e => by cases e; exact h
  have R : Waits p w w := .refl _ _
  -- changes of a state that concern neither the queue nor the values of `p`
  have T : ∀ {w1 w2 : World}, Waits p w w1 → w2.queue = w1.queue → w2.idx = w1.idx → w1.nper ≤ w2.nper → (w2.per p).vals = (w1.per p).vals → w1.nsub ≤ w2.nsub → (∀ x, x < w1.nsub → (w2.sub x).tgt = (w1.sub x).tgt) → Waits p w w2 :=
    fun h h1 h2 h3 h4 h5 h6 => h.trans ⟨⟨[], by rw [h1]; simp⟩, h2, h3, h4, h5, h6⟩
  have N : ∀ {w1 : World} (e : Ev), Waits p w w1 → Waits p w (w1.note e) := fun e h => T h rfl rfl (Nat.le_refl _) rfl (Nat.le_refl _) fun _ _ => rfl
  have St : ∀ {w1 : World} (s : Nat) (f : Stop), Waits p w w1 → Waits p w (w1.halt s f) := fun s f h => T h rfl rfl (Nat.le_refl _) rfl (Nat.le_refl _) fun _ _ => rfl
  simp only [run] at h
  cases task with
  | call y f args =>
    simp only [step] at h
    have : ∀ r1 w1, (if (w.note (.call y f args)).callable f = true then (match f with | .fn g => run H k (.body g args) (w.note (.call y f args)) | _ => none) else some (.err .typeError, w.note (.call y f args))) = some (r1, w1) → Waits p w w1 := by
      intro r1 w1 h
      split at h
      · split at h
        · exact go (N _ R) (by trivial) h
        · cases h
      · cases h; exact N _ R
    rcases finish_some h with ⟨v, w1, rfl, h1, rfl⟩ | ⟨e, w1, rfl, h1, rfl⟩ <;> exact N _ (this _ _ h1)
  | body g args =>
    cases g <;> simp only [step] at h
    case update => exact A (fun _ _ h => go R (by trivial) h) (fun _ _ _ _ c h => go c (by trivial) h) h
    all_goals exact go R (by trivial) h
  | code c =>
    cases c <;> simp only [step] at h
    case ret => exact O R h
    case throw => cases h; exact R
    case call =>
      split at h
      · cases h
      · next e => exact go (go R (by trivial) e) (by trivial) h
    case writable => exact go (w1 := w.make _ _) (T R rfl rfl (Nat.le_refl _) rfl (Nat.le_refl _) fun _ _ => rfl) (by trivial) h
    case derived =>
      refine go ?_ (by trivial) h
      unfold World.derive; split
      · exact R
      · dsimp only; split <;> first | exact R | exact T R rfl rfl (Nat.le_refl _) rfl (Nat.le_refl _) fun _ _ => rfl
    case subscribe s run c =>
      split at h
      · cases h
      · next e =>
        refine go ?_ (by trivial) h
        cases s with
        | store s => dsimp only at e; split at e; exact go R (by trivial) e; cases e; exact R
        | _ => cases e; exact R
    case read => exact go R (by trivial) h
  | set s v =>
    simp only [step] at h
    obtain ⟨l, P⟩ := published w s v
    split at h
    · exact O R h
    · split at h
      · next e => exact absurd (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 e).2) hq
      · exact O ⟨⟨_, P.queue⟩, P.idx, Nat.le_of_eq P.nper.symm, (P.per p).2.2.1, Nat.le_of_eq P.nsub.symm, fun _ _ => by rw [P.sub]⟩ h
  | drain => exact ht.elim
  | fire y sid v =>
    simp only [step] at h
    split at h
    · exact go R (by trivial) h
    · split at h
      · exact go R (by trivial) h
      · exact O R h
  | sub s t =>
    simp only [step] at h
    have j : Waits p w (w.join s t) := T R rfl rfl (Nat.le_refl _) rfl (Nat.le_succ _) fun x hx => by simp [World.join, upd, Nat.ne_of_lt hx]
    have hu : ((w.join s t).sub w.nsub).tgt = t := by simp [World.join, upd]
    have fin : ∀ {w0 : World} {x : Value}, Waits p w w0 → (w0.sub w.nsub).tgt = t → Out.andThen (run H k (.fire (.first w.nsub) w.nsub x) (w0.reach w.nsub x)) (fun _ w' => match (generalizing := false) t with | .user _ => ok (.fn (.unsub w.nsub)) (w'.give w.nsub) | .dep _ _ => ok .undef w') = some (r, w') → Waits p w w' := by
      intro w0 x h0 hu h
      refine A (fun _ _ h => go (h0.trans (waits_reach w0 _ _ fun i => ?_)) (by trivial) h) (fun _ w1 _ _ c h => ?_) h
      · rw [hu]; intro e; rw [e] at ht; exact ht rfl
      · cases t
        · refine O (w1 := w1.give w.nsub) (T c rfl rfl (Nat.le_refl _) rfl (Nat.le_refl _) fun x _ => ?_) h
          simp only [World.give, upd]; split <;> simp_all
        · exact O c h
    split at h
    · rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
      · exact go j (by trivial) e1
      · have c := ih (.start s) (w := w.join s t) hq hp (by trivial) e1
        exact fin (w0 := w1.begin s _) (T (j.trans c) rfl rfl (Nat.le_refl _) rfl (Nat.le_refl _) fun _ _ => rfl) ((c.tgt _ (Nat.lt_succ_self _)).trans hu) e2
    · exact fin j hu h
  | start s =>
    simp only [step] at h
    have hne : p ≠ w.nper := Nat.ne_of_lt hp
    split at h
    · split at h
      · exact O R h
      · exact go R (by trivial) h
    · refine A (fun _ _ h => go (w1 := w.openPer s) (T R rfl rfl (Nat.le_succ _) (by simp [World.openPer, upd, hne]) (Nat.le_refl _) fun _ _ => rfl) (by exact Ne.symm hne) h) (fun _ w1 _ _ c h => ?_) h
      exact go (w1 := w1.ready w.nper) (T c rfl rfl (Nat.le_refl _) (by simp [World.ready, upd, hne]) (Nat.le_refl _) fun _ _ => rfl) (by trivial) h
  | loop q i =>
    simp only [step] at h
    split at h
    · exact O R h
    · split at h
      · refine A (fun _ _ h => go R (by exact ht) h) (fun _ w1 _ _ c h => ?_) h
        exact go (w1 := w1.keep q w.nsub) (T c rfl rfl (Nat.le_refl _) (by simp [World.keep, upd, Ne.symm ht]) (Nat.le_refl _) fun _ _ => rfl) (by exact ht) h
      · cases h; exact R
    · cases h; exact R
  | sync q =>
    simp only [step] at h
    split at h
    · exact O R h
    · split at h
      · exact O R h
      · refine A (fun _ _ h => ?_) (fun _ _ _ _ c h => ?_) h
        · split at h
          · exact O (N _ R) h
          · exact go (N _ R) (by trivial) h
        · rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
          · exact go c (by trivial) e1
          · have c1 := go c (by trivial) e1
            split at e2
            · exact go c1 (by trivial) e2
            · refine O (w1 := w1.setCleanup q _) (T c1 rfl rfl (Nat.le_refl _) ?_ (Nat.le_refl _) fun _ _ => rfl) e2
              simp only [World.setCleanup, upd]; split <;> simp_all
  | unsub sid =>
    simp only [step] at h
    have c : Waits p w (w.leave sid) := by
      unfold World.leave; dsimp only; split
      · exact T R rfl rfl (Nat.le_refl _) rfl (Nat.le_refl _) fun _ _ => rfl
      · exact R
    split at h
    · split at h
      · exact O c h
      · exact O (St _ _ c) h
      · exact A (fun _ _ h => go c (by trivial) h) (fun _ _ _ _ c h => O (St _ _ c) h) h
      · exact A (fun _ _ h => go c (by trivial) h) (fun _ _ _ _ c h => O (St _ _ c) h) h
    · exact O c h
  | stop q =>
    simp only [step] at h
    have V : ∀ {w1 : World}, Waits p w w1 → Waits p w (w1.over q) := fun h => T h rfl rfl (Nat.le_refl _) (by simp only [World.over, upd]; split <;> simp_all) (Nat.le_refl _) fun _ _ => rfl
    refine A (fun _ _ h => go (N _ R) (by trivial) h) (fun _ _ _ _ c h => ?_) h
    rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
    · split at e1
      · cases e1
      · exact go c (by trivial) e1
    · split at e1
      · cases e1; exact O (V c) e2
      · exact O (V (go c (by trivial) e1)) e2
  | drop l =>
    simp only [step] at h
    split at h
    · exact O R h
    · exact A (fun _ _ h => go R (by trivial) h) (fun _ _ _ _ c h => go c (by trivial) h) h

/-- **lib.store.derived.reentrant-write** and **lib.store.derived.unequal-paths**, for all programs: when the next notification of the loop is the value `v` of the dependency `i` of a started derived store, and no other dependency is pending, the callback is called (unless the cleanup function that is called before throws). The array of the values then has
    `v` for that dependency, whatever its value is now and whatever later notifications of it are queued; and for every other dependency `j` the value that it delivered last, whatever was written to the stores that it depends on: its old value, if it has not been recomputed.
    When a later notification of either is delivered, the theorem applies again. (`r` is any completion: nothing is assumed about what happens after the call.) -/
theorem reentrant_write (h : Reach w) {sid i : Nat} {v : Value} (hq : w.queue[w.idx]? = some (sid, v)) (ht : (w.sub sid).tgt = .dep p i) (hs : (w.per p).started = true)
    (hn : ∀ j, j < (w.deps p).length → j ≠ i → (w.per p).pending j = false) {ds : List Value} {sg au : Bool} (hk : (w.store (w.per p).store).kind = .derived ds sg f au) (hr : run H k .drain w = some (r, w')) :
    (∃ g e l, (w.per p).cleanup = some g ∧ r = .err e ∧ w'.log = w.log ++ .recv p i v :: .sync p :: .call (.cleanup p) g [] :: l) ∨
    ∃ c vs args l, w'.log = w.log ++ .recv p i v :: .sync p :: c ++ .call (.fn p vs) f args :: l ∧ (c = [] ∨ ∃ g m x, (w.per p).cleanup = some g ∧ c = .call (.cleanup p) g [] :: m ++ [.ret (.cleanup p) x]) ∧
      vs.length = ds.length ∧ vs[i]? = some (some v) ∧ ∀ j, j < ds.length → j ≠ i → vs[j]? = some ((w.per p).vals j) := by
  have I := h.inv
  have ⟨L, V, S, Q⟩ := I
  have hsid := (Q.queue _ (List.mem_of_getElem? hq)).1
  obtain ⟨hp, hi⟩ := S.dep sid hsid p i ht
  have hd : w.deps p = ds := by simp only [World.deps, hk]
  have hi : i < ds.length := by rw [hd] at hi; exact (List.getElem?_eq_some_iff.1 hi).1
  rw [hd] at hn
  have e : w.pop.reach sid v = w.pop.recv p i v := by unfold World.reach; rw [show (w.pop.sub sid).tgt = _ from ht]
  have I1 : Inv (w.pop.recv p i v) := e ▸ (Change.take (b := 0) (m := 0) w sid v hq).inv I
  have hs1 : ((w.pop.recv p i v).per p).started = true := by simpa [World.recv, World.pop, upd] using hs
  have hk1 : ((w.pop.recv p i v).store ((w.pop.recv p i v).per p).store).kind = .derived ds sg f au := by simpa [World.recv, World.pop, upd] using hk
  have hcl : ((w.pop.recv p i v).per p).cleanup = (w.per p).cleanup := by simp [World.recv, World.pop, upd]
  have hd1 : (w.pop.recv p i v).deps p = ds := by simp only [World.deps, hk1]
  have hv : ∀ j, ((w.pop.recv p i v).per p).vals j = if j = i then some v else (w.per p).vals j := by intro j; simp [World.recv, World.pop, upd]
  have hq1 : (w.pop.recv p i v).queue ≠ [] := by show w.queue ≠ []; intro h; rw [h] at hq; simp at hq
  have hn1 : (w.pop.recv p i v).isPending p = false := by
    simp only [World.isPending, hd1, List.any_eq_false, List.mem_range, Bool.not_eq_true]
    intro j hj
    by_cases e : j = i
    · simp [World.recv, upd, e]
    · simpa [World.recv, World.pop, upd, e] using hn j hj e
  cases k with
  | zero => cases hr
  | succ k =>
  rw [run] at hr
  simp only [step, hq, e] at hr
  generalize hu : w.pop.recv p i v = u at *
  have hlog : (u.note (.sync p)).log = w.log ++ [.recv p i v] ++ [.sync p] := by subst hu; rfl
  -- the state `w1` after the first notification
  have main : ∀ {r1 w1}, run H k (.fire (.deliver sid) sid v) u = some (r1, w1) →
      (∃ g e l, (w.per p).cleanup = some g ∧ r1 = .err e ∧ w1.log = w.log ++ .recv p i v :: .sync p :: .call (.cleanup p) g [] :: l) ∨
      ∃ c vs args l, w1.log = w.log ++ .recv p i v :: .sync p :: c ++ .call (.fn p vs) f args :: l ∧ (c = [] ∨ ∃ g m x, (w.per p).cleanup = some g ∧ c = .call (.cleanup p) g [] :: m ++ [.ret (.cleanup p) x]) ∧
        vs.length = ds.length ∧ vs[i]? = some (some v) ∧ ∀ j, j < ds.length → j ≠ i → vs[j]? = some ((w.per p).vals j) := by
    intro r1 w1 h1
    cases k with
    | zero => cases h1
    | succ k =>
      have hu1 : (u.sub sid).tgt = .dep p i := by subst hu; exact ht
      simp only [run, step, hu1, hs1, ite_true] at h1
      obtain ⟨k', ⟨g, e, h2, h3, h4⟩ | ⟨u1, y, u2, h2, h3, h4, h5⟩⟩ := sync_run h1 hk1 hn1
      · obtain ⟨l, h6⟩ := call_log h4
        exact .inl ⟨g, e, l, by rw [← hcl]; exact h2, h3, by rw [h6, hlog]; simp⟩
      · obtain ⟨l1, h6⟩ := call_log h3
        obtain ⟨l2, h7⟩ : Later u2 w1 := by
          cases y with
          | err e => rw [(h4 e rfl).2]; exact .refl _
          | ok x =>
            have := h5 x rfl
            split at this
            · exact run_later _ _ this
            · exact ⟨[], by rw [this.2.2.2]; simp⟩
        have hp1 : p < u.nper := by subst hu; exact hp
        obtain ⟨c, hc1, hc2, hc3, hc4⟩ : ∃ c, u1.log = w.log ++ .recv p i v :: .sync p :: c ∧ (c = [] ∨ ∃ g m x, (w.per p).cleanup = some g ∧ c = .call (.cleanup p) g [] :: m ++ [.ret (.cleanup p) x]) ∧ (u1.per p).vals = (u.per p).vals ∧ u1.deps p = ds := by
          rcases h2 with ⟨_, rfl⟩ | ⟨g, x, h2, h8⟩
          · exact ⟨[], by rw [hlog]; simp, .inl rfl, rfl, hd1⟩
          · have I2 := (Change.sync (b := 0) (m := 0) u p hs1 hn1).inv I1
            obtain ⟨g1, P⟩ := run_steps k' (.call (.cleanup p) g []) (b := 0) (m := 0) I2 (Nat.zero_le _) (Nat.zero_le _) (fun _ => .note _ _ trivial) h8
            obtain ⟨m, h9⟩ := P x rfl
            exact ⟨_, by rw [h9, hlog]; simp, .inr ⟨g, m, x, by rw [← hcl]; exact h2, rfl⟩, (run_waits k' _ (w := u.note (.sync p)) hq1 hp1 (by trivial) h8).vals, (deps_frame (g1.frame I2) I2.view hp1).trans hd1⟩
        have hx : ∀ j, j < ds.length → (u1.elems p)[j]? = some (if j = i then some v else (w.per p).vals j) := by
          intro j hj; simp only [World.elems, hc4, List.getElem?_map, List.getElem?_range hj, Option.map_some, hc3, hv]
        exact .inr ⟨c, u1.elems p, _, l1 ++ l2, by rw [h7, h6, hc1]; simp only [List.append_assoc, List.cons_append]; rfl, hc2, by simp [World.elems, hc4], by rw [hx i hi]; simp, fun j hj h => by rw [hx j hj]; simp [h]⟩
  rcases andThen_some hr with ⟨e, e1, rfl⟩ | ⟨v1, w1, e1, e2⟩
  · exact main e1
  · obtain ⟨l', h1⟩ := run_later _ _ e2
    rcases main e1 with ⟨_, _, _, _, h2, _⟩ | ⟨c, vs, args, l, h2, h3⟩
    · cases h2
    · exact .inr ⟨c, vs, args, l ++ l', by rw [h1, h2]; simp, h3⟩

/-- A write while notifications are queued (lib.store.derived.reentrant-write): StoreSet with a new value on a started store puts one notification with this value for each subscriber behind those that are queued. It removes and changes none of them, delivers nothing, and marks the subscribers that are dependencies of derived stores;
    the store has the new value at once. (That nothing else that runs before the next delivery removes a queued notification is `run_waits`; what a delivery does is `reentrant_write`.) -/
theorem reentrant_queue {s : Nat} {v : Value} (hq : w.queue ≠ []) (hl : (w.store s).stop.isSome = true) (hv : (w.store s).value.safeEq v = false) (hr : run H k (.set s v) w = some (r, w')) :
    r = .ok .undef ∧ (w'.store s).value = v ∧ w'.queue = w.queue ++ (w.store s).subs.map (·, v) ∧ w'.idx = w.idx ∧ (∀ q, (w'.per q).vals = (w.per q).vals) ∧ ∀ q j, (w'.per q).pending j = true ↔ (w.per q).pending j = true ∨ ∃ sid, sid ∈ (w.store s).subs ∧ (w.sub sid).tgt = .dep q j := by
  rcases set_run hr with ⟨h, _⟩ | ⟨_, h1, _, ⟨rfl, rfl, _⟩ | ⟨_, _, _, h, _⟩⟩
  · rw [hv] at h; cases h
  · obtain ⟨l, P⟩ := published w s v
    have e := P.live
    rw [ite_eq_left hl] at e; subst e
    exact ⟨rfl, h1, P.queue, P.idx, fun q => (P.per q).2.2.1, P.pend⟩
  · exact absurd h hq

/-! ## The first value of a subscriber -/

/-- **lib.store.derived.restart**: when a subscriber `g` comes to a store without subscribers, and the start of the store (for a derived store: the subscriptions to its dependencies, and the first call of its callback) completes normally in the state `w1`, then the next thing that happens is that `g` is called with the value that the
    store has then: the last one that was written to it, or the one that it was created with. So for every earlier point `a0` of the program (for example when the store stopped), it is the value that the store had there, if nothing was written to it since. -/
theorem restart (h : Reach w) {s : Nat} {g : Value} (hs : s < w.nstore) (he : (w.store s).subs = []) (hr : run H (k + 3) (.sub s (.user g)) w = some (r, w')) :
    (∃ e, r = .err e ∧ run H (k + 2) (.start s) (w.join s (.user g)) = some (r, w')) ∨
    ∃ v w1 es l, run H (k + 2) (.start s) (w.join s (.user g)) = some (.ok v, w1) ∧ (∀ x b, .wrote s x b ∉ es) ∧ (∀ κ x, .made s κ x ∉ es) ∧
      w'.log = w1.log ++ es ++ .call (.first w.nsub) g [valueAt w1.log s] :: l ∧
      ∀ a0 c0, w1.log = a0 ++ c0 → (∀ x b, .wrote s x b ∉ c0) → (∀ κ x, .made s κ x ∉ c0) → w'.log = w1.log ++ es ++ .call (.first w.nsub) g [valueAt a0 s] :: l := by
  rw [run] at hr
  simp only [step, he, ite_true] at hr
  rcases andThen_some hr with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
  · exact .inl ⟨e, rfl, e1⟩
  · refine .inr ⟨v, w1, (match (generalizing := false) stopOf (w.store s).kind v w.nper with | .period p => [.began s p] | _ => []), ?_⟩
    have I := h.inv
    have ht : TgtOk 0 w s (.user g) := fun _ _ h => by cases h
    have I0 := (Change.join (m := 0) w s (.user g) hs he ht).inv I
    have hj : Pre 0 (w.join s (.user g)) (.start s) := by
      obtain ⟨es, h1, h2, _⟩ := join_log w s (.user g)
      refine ⟨hs, w.log ++ es, w.nsub, _, h1, ?_⟩
      have h0 : subsAt w.log s = [] := by rw [← I.view.subs]; exact he
      rcases h2 with rfl | ⟨rfl, _⟩
      · simpa using h0
      · rw [subsAt_snoc]; exact h0
    have g1 := (run_steps _ (.start s) (b := 0) (m := 0) I0 (Nat.zero_le _) (Nat.zero_le _) hj e1).1
    have I1 := g1.inv I0
    have hu : (w1.sub w.nsub).tgt = .user g := by
      rw [((g1.frame I0).sub w.nsub (Nat.lt_succ_self _)).2]; simp [World.join, upd]
    have hv : (w1.store s).value = valueAt w1.log s := I1.view.value s
    generalize hf : stopOf (w.store s).kind v w.nper = q at *
    have e3 : ∀ x, (w1.begin s q).reach w.nsub x = w1.begin s q := by intro x; unfold World.reach; rw [show ((w1.begin s q).sub w.nsub).tgt = _ from hu]
    have e4 : ((w1.begin s q).store s).value = valueAt w1.log s := by rw [← hv]; simp [World.begin, upd]
    have e5 : (w1.begin s q).log = w1.log ++ (match (generalizing := false) q with | .period p => [.began s p] | _ => []) := rfl
    rw [e3, e4] at e2
    have main : ∃ l, w'.log = (w1.begin s q).log ++ .call (.first w.nsub) g [valueAt w1.log s] :: l := by
      have hc : ∀ {r1 w2}, run H (k + 2) (.fire (.first w.nsub) w.nsub (valueAt w1.log s)) (w1.begin s q) = some (r1, w2) → ∃ l, w2.log = (w1.begin s q).log ++ .call (.first w.nsub) g [valueAt w1.log s] :: l := by
        intro r1 w2 h1
        rw [run] at h1
        simp only [step, show ((w1.begin s q).sub w.nsub).tgt = _ from hu] at h1
        exact call_log h1
      rcases andThen_some e2 with ⟨e, e6, rfl⟩ | ⟨v2, w2, e6, e7⟩
      · exact hc e6
      · cases e7
        obtain ⟨l, h1⟩ := hc e6
        exact ⟨l ++ [.gave w.nsub], by simp [World.give, h1]⟩
    obtain ⟨l, h1⟩ := main
    rw [e5] at h1
    refine ⟨l, e1, ?_, ?_, h1, fun a0 c0 e6 n1 n2 => ?_⟩
    · intro x b; cases q <;> simp
    · intro x b; cases q <;> simp
    · rw [← valueAt_append a0 c0 s n1 n2, ← e6]; exact h1

end Pkg20StdlibReactivity10
end SvelteStdlib
