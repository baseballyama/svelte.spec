/-
  Annex D.7 (SvelteSSR), package 91-annex-b-legacy-15: the invariants of the server of
  `Pkg91AnnexBLegacy15.lean`, for every sequence of happenings.

  * `Later`: a result object keeps its component, its options and the result of its synchronous render;
  * `SyncInv`: this result is that of a synchronous RenderComponent;
  * `Inv` (async mode): the events of `then` on each object have one shape (`Shape`): calls of `then` before
    the asynchronous render is complete, its completion, the calls of the functions given to them, in order,
    and then each call of `then` with the call of its function; a render that is not complete waits for a
    promise that has not settled, and a complete one has the outcome of RenderComponent.
-/
import SvelteSSR.Pkg91AnnexBLegacy15Quiet

namespace SvelteSSR.Pkg91AnnexBLegacy15

open Pkg18SsrHydration02 (Val Param World)

variable (H : Host)

/-! ## Objects -/

/-- `ob'` is the object `ob`, possibly later. -/
structure Obj.Le (ob ob' : Obj) : Prop where
  kind : ob'.kind = ob.kind
  app : ob'.app = ob.app
  opts : ob'.opts = ob.opts
  sync : ∀ r, ob.sync = some r → ob'.sync = some r

theorem Obj.Le.refl (ob : Obj) : ob.Le ob := ⟨rfl, rfl, rfl, fun _ h => h⟩

theorem Obj.Le.trans {a b c : Obj} (h : a.Le b) (h' : b.Le c) : a.Le c :=
  ⟨h'.kind.trans h.kind, h'.app.trans h.app, h'.opts.trans h.opts, fun r x => h'.sync r (h.sync r x)⟩

/-- Every object of `S` is one of `S'`, with the same number. -/
def Later (S S' : Srv) : Prop := ∀ (i : Nat) (ob : Obj), S.objs[i]? = some ob → ∃ ob', S'.objs[i]? = some ob' ∧ ob.Le ob'

theorem Later.refl (S : Srv) : Later S S := fun _ ob h => ⟨ob, h, .refl ob⟩

theorem Later.trans {a b c : Srv} (h : Later a b) (h' : Later b c) : Later a c := fun i ob hi => by
  obtain ⟨ob1, h1, h2⟩ := h i ob hi
  obtain ⟨ob2, h3, h4⟩ := h' i ob1 h1
  exact ⟨ob2, h3, h2.trans h4⟩

/-- The objects after one of them was replaced by a later version. -/
theorem get_set {l : List Obj} {i j : Nat} {ob ob' : Obj} (h : (l.set i ob')[j]? = some ob) :
    (j = i ∧ ob = ob' ∧ i < l.length) ∨ (j ≠ i ∧ l[j]? = some ob) := by
  rw [List.getElem?_set] at h
  split at h
  · rename_i e
    split at h
    · cases h; exact .inl ⟨e.symm, rfl, ‹_›⟩
    · cases h
  · rename_i e; exact .inr ⟨fun x => e x.symm, h⟩

theorem set_get {l : List Obj} {i : Nat} {ob : Obj} (ob' : Obj) (h : l[i]? = some ob) : (l.set i ob')[i]? = some ob' := by
  rw [List.getElem?_set_self ((List.getElem?_eq_some_iff.mp h).1)]

theorem Later.set {S S' : Srv} {i : Nat} {ob ob' : Obj} (hi : S.objs[i]? = some ob)
    (hs : S'.objs = S.objs.set i ob') (h : ob.Le ob') : Later S S' := fun j x hj => by
  by_cases e : j = i
  · subst e
    rw [hi] at hj; cases hj
    exact ⟨ob', by rw [hs]; exact set_get ob' hi, h⟩
  · exact ⟨x, by rw [hs, List.getElem?_set_ne (fun x => e x.symm)]; exact hj, .refl x⟩

theorem getSync_objs (i : Nat) (ob : Obj) (S : Srv) :
    (getSync H i ob S).2 = S ∨ ∃ w, ob.sync = none ∧ (getSync H i ob S).2 =
      { S with world := w, objs := S.objs.set i { ob with sync := (getSync H i ob S).1.toOption } } := by
  unfold getSync
  split
  · exact .inl rfl
  · exact .inr ⟨_, ‹_›, rfl⟩

theorem getSync_later {i : Nat} {ob : Obj} {S : Srv} (hi : S.objs[i]? = some ob) : Later S (getSync H i ob S).2 := by
  rcases getSync_objs H i ob S with h | ⟨w, hn, h⟩
  · rw [h]; exact .refl S
  · rw [h]; exact .set hi rfl ⟨rfl, rfl, rfl, fun r e => by rw [hn] at e; cases e⟩

theorem later_add (S : Srv) (es : List Ev) : Later S (S.add es) := fun _ ob h => ⟨ob, h, .refl ob⟩

theorem readKey_later {i : Nat} {ob : Obj} {S : Srv} (hi : S.objs[i]? = some ob) (key : Key) :
    Later S (readKey H i ob key S).2 := by
  cases key
  · exact getSync_later H hi
  · exact getSync_later H hi
  · exact .refl S

theorem advance_later (i : Nat) (S : Srv) : Later S (advance H i S) := by
  unfold advance
  split
  · rename_i ob hi
    split
    · split
      · exact .refl S
      · exact .set hi rfl ⟨rfl, rfl, rfl, fun _ h => h⟩
    · exact .refl S
  · exact .refl S

theorem advanceAll_later : ∀ (n : Nat) (S : Srv), Later S (advanceAll H n S)
  | 0, S => .refl S
  | n + 1, S => (advanceAll_later n S).trans (advance_later H n _)

theorem thenCall_later {i : Nat} {ob : Obj} {S : Srv} (hi : S.objs[i]? = some ob) (b : Bool) :
    Later S (thenCall H b i ob S) := by
  unfold thenCall
  split
  · exact Later.trans (b := (getSync H i ob { S with calls := S.calls + 1, log := S.log ++ [.thenned i S.calls] }).2)
      (getSync_later H (S := { S with calls := S.calls + 1, log := S.log ++ [.thenned i S.calls] }) hi) (later_add _ _)
  · split
    · exact later_add { S with calls := S.calls + 1, log := S.log ++ [.thenned i S.calls] } _
    · exact .set hi rfl ⟨rfl, rfl, rfl, fun _ h => h⟩
    · refine Later.trans ?_ (advance_later H i _)
      exact .set hi rfl ⟨rfl, rfl, rfl, fun _ h => h⟩

theorem create_later (k : Kind) (a : App) (o : ROpts) (S : Srv) : Later S (create k a o S) := by
  unfold create
  split
  · exact later_add _ _
  · intro i ob h
    exact ⟨ob, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h, .refl ob⟩

/-- **An object keeps its component, its options and its result.** -/
theorem step_later (S : Srv) (op : Op) : Later S (step H S op) := by
  cases op with
  | render k a ps os =>
    simp only [step]
    split
    · exact later_add _ _
    · exact create_later k a _ S
  | read i key =>
    simp only [step]
    split
    · exact (readKey_later H ‹_› key).trans (later_add _ _)
    · exact .refl S
  | «then» i =>
    simp only [step]
    split
    · exact thenCall_later H ‹_› _
    · exact .refl S
  | await i =>
    simp only [step]
    split
    · exact thenCall_later H ‹_› _
    · exact .refl S
  | settle p r =>
    simp only [step]
    split
    · exact .refl S
    · exact advanceAll_later H _ { S with σ := fun q => if q = p then some r else S.σ q }

theorem run_later : ∀ (ops : List Op) (S : Srv), Later S (run H S ops)
  | [], S => .refl S
  | op :: ops, S => (step_later H S op).trans (run_later ops (step H S op))

theorem run_append (S : Srv) (a b : List Op) : run H S (a ++ b) = run H (run H S a) b := by simp [run]

/-! ## The result of the synchronous render -/

/-- The result that an object keeps is that of a synchronous render of its component with its options. -/
def SyncInv (S : Srv) : Prop := ∀ (i : Nat) (ob : Obj) (r : RenderOut), S.objs[i]? = some ob → ob.sync = some r →
  ∃ w, (perform H ob.opts .sync ob.app (fun _ => none) w).1 = .ok r

theorem SyncInv.set {S S' : Srv} (h : SyncInv H S) {i : Nat} {ob ob' : Obj} (hi : S.objs[i]? = some ob)
    (hs : S'.objs = S.objs.set i ob') (ha : ob'.app = ob.app) (ho : ob'.opts = ob.opts)
    (hn : ∀ r, ob'.sync = some r → ob.sync = some r ∨ ∃ w, (perform H ob.opts .sync ob.app (fun _ => none) w).1 = .ok r) :
    SyncInv H S' := fun j x r hj hr => by
  rw [hs] at hj
  rcases get_set hj with ⟨-, rfl, -⟩ | ⟨-, hj⟩
  · rw [ha, ho]
    rcases hn r hr with h1 | h1
    · exact h i ob r hi h1
    · exact h1
  · exact h j x r hj hr

theorem getSync_syncInv {S : Srv} (h : SyncInv H S) {i : Nat} {ob : Obj} (hi : S.objs[i]? = some ob) :
    SyncInv H (getSync H i ob S).2 := by
  unfold getSync
  split
  · exact h
  · refine h.set H hi (ob' := { ob with sync := _ }) rfl rfl rfl fun r hr => .inr ⟨S.world, ?_⟩
    cases hp : (perform H ob.opts .sync ob.app (fun _ => none) S.world).1 with
    | error e => simp only [hp] at hr; cases hr
    | ok x => simp only [hp] at hr; cases hr; rfl

theorem advance_syncInv {S : Srv} (h : SyncInv H S) (i : Nat) : SyncInv H (advance H i S) := by
  unfold advance
  split
  · rename_i ob hi
    split
    · split
      · exact h
      · exact h.set H hi (ob' := { ob with prom := _ }) rfl rfl rfl fun r hr => .inl hr
    · exact h
  · exact h

theorem advanceAll_syncInv {S : Srv} (h : SyncInv H S) : ∀ n, SyncInv H (advanceAll H n S)
  | 0 => h
  | n + 1 => advance_syncInv H (advanceAll_syncInv h n) n

theorem thenCall_syncInv {S : Srv} (h : SyncInv H S) {i : Nat} {ob : Obj} (hi : S.objs[i]? = some ob) (b : Bool) :
    SyncInv H (thenCall H b i ob S) := by
  unfold thenCall
  split
  · exact getSync_syncInv H (S := { S with calls := S.calls + 1, log := S.log ++ [.thenned i S.calls] }) h hi
  · split
    · exact h
    · exact h.set H hi (ob' := { ob with prom := _ }) rfl rfl rfl fun r hr => .inl hr
    · exact advance_syncInv H (h.set H hi (ob' := { ob with prom := .waiting [S.calls] }) rfl rfl rfl fun r hr => .inl hr) i

theorem step_syncInv {S : Srv} (h : SyncInv H S) (op : Op) : SyncInv H (step H S op) := by
  cases op with
  | render k a ps os =>
    simp only [step]
    split
    · exact h
    · unfold create
      split
      · exact h
      · intro i ob r hi hr
        simp only [List.getElem?_append] at hi
        split at hi
        · exact h i ob r hi hr
        · rcases hn : i - S.objs.length with _ | n <;> rw [hn] at hi
          · simp at hi; subst hi; cases hr
          · simp at hi
  | read i key =>
    simp only [step]
    split
    · cases key
      · exact getSync_syncInv H h ‹_›
      · exact getSync_syncInv H h ‹_›
      · exact h
    · exact h
  | «then» i =>
    simp only [step]
    split
    · exact thenCall_syncInv H h ‹_› _
    · exact h
  | await i =>
    simp only [step]
    split
    · exact thenCall_syncInv H h ‹_› _
    · exact h
  | settle p r =>
    simp only [step]
    split
    · exact h
    · exact advanceAll_syncInv H (S := { S with σ := fun q => if q = p then some r else S.σ q }) h _

theorem run_syncInv (w : World) (ops : List Op) : SyncInv H (run H (.init w) ops) := by
  have : ∀ (ops : List Op) (S : Srv), SyncInv H S → SyncInv H (run H S ops) := by
    intro ops
    induction ops with
    | nil => exact fun _ h => h
    | cons op ops ih => exact fun S h => ih _ (step_syncInv H h op)
  exact this ops _ fun i ob r h => by simp [Srv.init] at h

/-! ## The events of `then` -/

/-- Whether the event is one of `then` on the object `i`. -/
def Ev.on (i : Nat) : Ev → Bool
  | .thenned j _ | .rendered j _ | .called j _ _ | .thenThrew j _ _ => j == i
  | _ => false

/-- The number of a call of `then`, for the event that records it. -/
def Ev.number : Ev → Option Nat
  | .thenned _ k => some k
  | _ => none

/-- The events of `then` on an object in async mode. -/
def Shape (i : Nat) (ob : Obj) (es : List Ev) : Prop :=
  match ob.prom with
  | .idle => es = []
  | .waiting ks => es = ks.map (.thenned i)
  | .done r => ∃ ks ks' : List Nat, es = ks.map (.thenned i) ++ .rendered i r ::
      (ks.map (fun k => .called i k (r.map (ob.kind.payload true))) ++
        ks'.flatMap fun k => [.thenned i k, .called i k (r.map (ob.kind.payload true))])

/-- More promises have settled, and those that had settled keep their outcome. -/
def Store.Le (σ σ' : Store) : Prop := ∀ p r, σ p = some r → σ' p = some r

theorem Store.Le.refl (σ : Store) : σ.Le σ := fun _ _ h => h

/-- The asynchronous render of the object is complete with `r`: it did not wait for a promise, and `r` is the outcome of
    RenderComponent for the promises that had settled. -/
def Completed (σ : Store) (ob : Obj) (r : Except Exc RenderOut) : Prop :=
  ∃ (σ' : Store) (w : World), σ'.Le σ ∧ waitsFor H ob.opts ob.app σ' w = none ∧ (perform H ob.opts .async ob.app σ' w).1 = r

/-- The invariant in async mode, without what a waiting render waits for. -/
structure Inv0 (S : Srv) : Prop where
  shape : ∀ (i : Nat) (ob : Obj), S.objs[i]? = some ob → Shape i ob (S.log.filter (Ev.on i))
  out : ∀ i, S.objs.length ≤ i → S.log.filter (Ev.on i) = []
  nodup : (S.log.filterMap Ev.number).Nodup
  fresh : ∀ k ∈ S.log.filterMap Ev.number, k < S.calls
  done : ∀ (i : Nat) (ob : Obj) (r : Except Exc RenderOut), S.objs[i]? = some ob → ob.prom = .done r → Completed H S.σ ob r

/-- The render of the object `i`, if it has started and is not complete, waits for a promise. -/
def Waits (S : Srv) (i : Nat) : Prop := ∀ (ob : Obj) (ks : List Nat), S.objs[i]? = some ob → ob.prom = .waiting ks →
  ∃ w p, waitsFor H ob.opts ob.app S.σ w = some p

/-- The invariant of the server in async mode. -/
structure Inv (S : Srv) : Prop extends Inv0 H S where
  waits : ∀ i, Waits H S i

/-- The object `i` is replaced and events about it are added. -/
theorem Inv0.update {S S' : Srv} (h : Inv0 H S) {i : Nat} {ob ob' : Obj} {es : List Ev} (hi : S.objs[i]? = some ob)
    (hobj : S'.objs = S.objs.set i ob') (hlog : S'.log = S.log ++ es) (hσ : S.σ.Le S'.σ)
    (hes : ∀ j, j ≠ i → es.filter (Ev.on j) = [])
    (hn : es.filterMap Ev.number = [] ∧ S'.calls = S.calls ∨
      es.filterMap Ev.number = [S.calls] ∧ S'.calls = S.calls + 1)
    (hs : Shape i ob' (S.log.filter (Ev.on i) ++ es.filter (Ev.on i)))
    (hd : ∀ r, ob'.prom = .done r → Completed H S'.σ ob' r) : Inv0 H S' := by
  have hlt : i < S.objs.length := (List.getElem?_eq_some_iff.mp hi).1
  refine ⟨fun j x hj => ?_, fun j hj => ?_, ?_, ?_, fun j x r hj hr => ?_⟩
  · rw [hobj] at hj
    rw [hlog, List.filter_append]
    rcases get_set hj with ⟨rfl, rfl, -⟩ | ⟨e, hj⟩
    · exact hs
    · rw [hes j e, List.append_nil]; exact h.shape j x hj
  · rw [hobj, List.length_set] at hj
    rw [hlog, List.filter_append, h.out j hj, hes j (by omega)]; rfl
  · rw [hlog, List.filterMap_append]
    rcases hn with ⟨hn, -⟩ | ⟨hn, -⟩ <;> rw [hn]
    · rw [List.append_nil]; exact h.nodup
    · refine List.nodup_append.mpr ⟨h.nodup, by simp, fun a ha b hb => ?_⟩
      have := h.fresh a ha
      simp only [List.mem_singleton] at hb
      omega
  · intro k hk
    rw [hlog, List.filterMap_append, List.mem_append] at hk
    rcases hn with ⟨hn, hc⟩ | ⟨hn, hc⟩ <;> rw [hn] at hk <;> rw [hc]
    · rcases hk with hk | hk
      · exact h.fresh k hk
      · simp at hk
    · rcases hk with hk | hk
      · have := h.fresh k hk; omega
      · simp only [List.mem_singleton] at hk; omega
  · rw [hobj] at hj
    rcases get_set hj with ⟨rfl, rfl, -⟩ | ⟨-, hj⟩
    · exact hd r hr
    · obtain ⟨σ', w, h1, h2, h3⟩ := h.done j x r hj hr
      exact ⟨σ', w, fun p r hp => hσ p r (h1 p r hp), h2, h3⟩

theorem filter_on_map {α : Type} (i j : Nat) (f : α → Ev) (hf : ∀ a, (f a).on j = (i == j)) (l : List α) :
    (l.map f).filter (Ev.on j) = if i = j then l.map f else [] := by
  by_cases h : i = j
  · rw [ite_eq_left_iff.mpr (fun e => absurd h e), List.filter_eq_self]
    intro a ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    simp [hf, h]
  · simp only [h, ite_false, List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    simp [hf, h]

theorem number_map_called (i : Nat) (f : Nat → Except Exc Got) (ks : List Nat) :
    (ks.map fun k => Ev.called i k (f k)).filterMap Ev.number = [] := by
  induction ks <;> simp_all [Ev.number]

/-- `advance` keeps the invariant, and afterwards the render of the object `i` waits or is complete. -/
theorem advance_inv {S : Srv} (h : Inv0 H S) (i : Nat) : Inv0 H (advance H i S) ∧ (advance H i S).σ = S.σ ∧
    (advance H i S).objs.length = S.objs.length ∧ Waits H (advance H i S) i ∧
    ∀ j, j ≠ i → (advance H i S).objs[j]? = S.objs[j]? := by
  unfold advance
  split
  · rename_i ob hi
    split
    · rename_i ks hp
      split
      · rename_i p hw
        refine ⟨h, rfl, rfl, fun x ks' hx _ => ?_, fun _ _ => rfl⟩
        rw [hi] at hx; cases hx
        exact ⟨S.world, p, hw⟩
      · rename_i hw
        refine ⟨h.update H hi (ob' := { ob with prom := .done _ }) rfl rfl (Store.Le.refl _) (fun j hj => ?_) (.inl ⟨?_, rfl⟩) ?_
          (fun r hr => ?_), rfl, by simp, fun x ks' hx hx' => ?_, fun j hj => ?_⟩
        · rw [List.filter_cons, filter_on_map i j _ (fun _ => rfl)]
          simp [Ev.on, Ne.symm hj]
        · rw [List.filterMap_cons]
          simp only [Ev.number]
          exact number_map_called i _ ks
        · have hs := h.shape i ob hi
          simp only [Shape, hp] at hs
          rw [hs, List.filter_cons, filter_on_map i i _ (fun _ => rfl)]
          exact ⟨ks, [], by simp [Ev.on]⟩
        · cases hr
          exact ⟨S.σ, S.world, Store.Le.refl _, hw, rfl⟩
        · rw [set_get _ hi] at hx
          cases hx
          cases hx'
        · exact List.getElem?_set_ne (Ne.symm hj)
    · rename_i hp
      refine ⟨h, rfl, rfl, fun x ks' hx hx' => ?_, fun _ _ => rfl⟩
      rw [hi] at hx; cases hx
      exact absurd hx' (hp ks')
  · rename_i hi
    exact ⟨h, rfl, rfl, (fun x ks' hx _ => by rw [hi] at hx; cases hx), fun _ _ => rfl⟩

theorem advanceAll_inv {S : Srv} (h : Inv0 H S) : ∀ n, Inv0 H (advanceAll H n S) ∧ (advanceAll H n S).σ = S.σ ∧
    (advanceAll H n S).objs.length = S.objs.length ∧ ∀ i, i < n → Waits H (advanceAll H n S) i
  | 0 => ⟨h, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := advanceAll_inv h n
    obtain ⟨a1, a2, a3, a4, a5⟩ := advance_inv H h1 n
    refine ⟨a1, a2.trans h2, a3.trans h3, fun i hi => ?_⟩
    by_cases e : i = n
    · subst e; exact a4
    · intro ob ks ho hk
      have ho : (advance H n (advanceAll H n S)).objs[i]? = some ob := ho
      rw [a5 i e] at ho
      obtain ⟨w, p, hw⟩ := h4 i (by omega) ob ks ho hk
      exact ⟨w, p, by rw [show (advanceAll H (n + 1) S).σ = (advanceAll H n S).σ from a2]; exact hw⟩

/-- The invariant after a change of the synchronous result of an object. -/
theorem Inv.sync {S S' : Srv} (h : Inv H S) {i : Nat} {ob : Obj} (hi : S.objs[i]? = some ob) (r : Option RenderOut)
    (e : Ev) (he : ∀ j, e.on j = false) (hn : e.number = none)
    (hs : S'.objs = S.objs.set i { ob with sync := r }) (hlog : S'.log = S.log ++ [e]) (hσ : S'.σ = S.σ) (hc : S'.calls = S.calls) :
    Inv H S' := by
  have hf : ∀ j, [e].filter (Ev.on j) = [] := fun j => by simp [he j]
  refine ⟨h.toInv0.update H hi hs hlog (hσ ▸ Store.Le.refl _) (fun j _ => hf j) (.inl ⟨by simp [hn], hc⟩) ?_ fun x hx => ?_, fun j x ks hj hk => ?_⟩
  · rw [hf i, List.append_nil]; exact h.shape i ob hi
  · obtain ⟨σ', w, h1, h2, h3⟩ := h.done i ob x hi hx
    exact ⟨σ', w, by rw [hσ]; exact h1, h2, h3⟩
  · rw [hs] at hj
    rw [hσ]
    rcases get_set hj with ⟨rfl, rfl, -⟩ | ⟨-, hj⟩
    · exact h.waits j ob ks hi hk
    · exact h.waits j x ks hj hk

theorem Inv.log {S : Srv} (h : Inv H S) (e : Ev) (he : ∀ j, e.on j = false) (hn : e.number = none) :
    Inv H (S.add [e]) := by
  have hf : ∀ j, (S.log ++ [e]).filter (Ev.on j) = S.log.filter (Ev.on j) := fun j => by simp [he j]
  have hm : (S.log ++ [e]).filterMap Ev.number = S.log.filterMap Ev.number := by simp [hn]
  exact ⟨⟨fun i ob hi => by show Shape i ob ((S.log ++ [e]).filter _); rw [hf]; exact h.shape i ob hi,
    fun i hi => (hf i).trans (h.out i hi), by show ((S.log ++ [e]).filterMap _).Nodup; rw [hm]; exact h.nodup,
    fun k hk => h.fresh k (by rw [← hm]; exact hk), h.done⟩, h.waits⟩

theorem thenCall_inv (hm : H.asyncMode = true) {S : Srv} (h : Inv H S) {i : Nat} {ob : Obj} (hi : S.objs[i]? = some ob) (b : Bool) :
    Inv H (thenCall H b i ob S) := by
  have hs := h.shape i ob hi
  unfold thenCall
  simp only [hm, Bool.true_eq_false, ite_false]
  split
  · -- complete
    rename_i r hp
    simp only [Shape, hp] at hs
    obtain ⟨ks, ks', hs⟩ := hs
    refine ⟨h.toInv0.update H (ob' := ob) (es := [.thenned i S.calls, .called i S.calls (r.map (ob.kind.payload true))]) hi ?_ ?_
      (Store.Le.refl _) (fun j hj => ?_) (.inr ⟨rfl, rfl⟩) ?_ (fun x hx => h.done i ob x hi hx), h.waits⟩
    · obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hi
      exact (List.set_getElem_self hl).symm
    · simp [Srv.add]
    · simp [Ev.on, Ne.symm hj]
    · simp only [Shape, hp]
      refine ⟨ks, ks' ++ [S.calls], ?_⟩
      rw [hs]
      simp [Ev.on]
  · -- waiting
    rename_i ks hp
    simp only [Shape, hp] at hs
    refine ⟨h.toInv0.update H (ob' := { ob with prom := .waiting (ks ++ [S.calls]) }) (es := [.thenned i S.calls]) hi rfl rfl (Store.Le.refl _)
      (fun j hj => ?_) (.inr ⟨rfl, rfl⟩) ?_ nofun, fun j x ks' hj hk => ?_⟩
    · simp [Ev.on, Ne.symm hj]
    · simp only [Shape]
      rw [hs]
      simp [Ev.on]
    · rcases get_set hj with ⟨rfl, rfl, -⟩ | ⟨-, hj⟩
      · exact h.waits j ob ks hi hp
      · exact h.waits j x ks' hj hk
  · -- the first call
    rename_i hp
    simp only [Shape, hp] at hs
    have h0 : Inv0 H { S with
        calls := S.calls + 1
        log := S.log ++ [.thenned i S.calls]
        objs := S.objs.set i { ob with prom := .waiting [S.calls] } } := by
      refine h.toInv0.update H (ob' := { ob with prom := .waiting [S.calls] }) (es := [.thenned i S.calls]) hi rfl rfl (Store.Le.refl _)
        (fun j hj => ?_) (.inr ⟨rfl, rfl⟩) ?_ nofun
      · simp [Ev.on, Ne.symm hj]
      · simp only [Shape]
        rw [hs]
        simp [Ev.on]
    obtain ⟨a1, a2, -, a4, a5⟩ := advance_inv H h0 i
    refine ⟨a1, fun j => ?_⟩
    by_cases e : j = i
    · subst e; exact a4
    · intro x ks hj hk
      rw [a5 j e] at hj
      rw [a2]
      exact h.waits j x ks (by rw [← hj]; exact (List.getElem?_set_ne (Ne.symm e)).symm) hk

theorem readKey_inv {S : Srv} (h : Inv H S) {i : Nat} {ob : Obj} (hi : S.objs[i]? = some ob) (key : Key) :
    Inv H ((readKey H i ob key S).2.add [.read i key (readKey H i ob key S).1]) := by
  have hg : ∀ x : Except Exc PVal, Inv H ((getSync H i ob S).2.add [.read i key x]) := fun x => by
    rcases getSync_objs H i ob S with e | ⟨w, -, e⟩
    · rw [e]; exact h.log H _ (fun _ => rfl) rfl
    · rw [e]; exact h.sync H hi _ (.read i key x) (fun _ => rfl) rfl rfl rfl rfl rfl
  cases key
  · exact hg _
  · exact hg _
  · exact h.log H _ (fun _ => rfl) rfl

theorem step_inv (hm : H.asyncMode = true) {S : Srv} (h : Inv H S) (op : Op) : Inv H (step H S op) := by
  cases op with
  | render k a ps os =>
    simp only [step]
    split
    · exact h.log H _ (fun _ => rfl) rfl
    · unfold create
      split
      · exact h.log H _ (fun _ => rfl) rfl
      · have hl := h.log H (.created S.objs.length) (fun _ => rfl) rfl
        have hg : ∀ {i : Nat} {ob x : Obj}, (S.objs ++ [x])[i]? = some ob → S.objs[i]? = some ob ∨ (i = S.objs.length ∧ ob = x) := by
          intro i ob x hi
          rw [List.getElem?_append] at hi
          split at hi
          · exact .inl hi
          · rcases hn : i - S.objs.length with _ | n <;> rw [hn] at hi
            · simp at hi; exact .inr ⟨by omega, hi.symm⟩
            · simp at hi
        refine ⟨⟨fun i ob hi => ?_, fun i hi => hl.out i ?_, hl.nodup, hl.fresh, fun i ob r hi hr => ?_⟩, fun i ob ks hi hk => ?_⟩
        · rcases hg hi with hi | ⟨rfl, rfl⟩
          · exact hl.shape i ob hi
          · exact hl.out _ (Nat.le_refl _)
        · simp only [List.length_append, List.length_singleton] at hi
          show S.objs.length ≤ i
          omega
        · rcases hg hi with hi | ⟨rfl, rfl⟩
          · exact h.done i ob r hi hr
          · cases hr
        · rcases hg hi with hi | ⟨rfl, rfl⟩
          · exact h.waits i ob ks hi hk
          · cases hk
  | read i key =>
    simp only [step]
    split
    · exact readKey_inv H h ‹_› key
    · exact h
  | «then» i =>
    simp only [step]
    split
    · exact thenCall_inv H hm h ‹_› _
    · exact h
  | await i =>
    simp only [step]
    split
    · exact thenCall_inv H hm h ‹_› _
    · exact h
  | settle p r =>
    simp only [step]
    split
    · exact h
    · rename_i hp
      have hle : S.σ.Le fun q => if q = p then some r else S.σ q := fun q x hq => by
        by_cases e : q = p
        · subst e; rw [hq] at hp; exact absurd rfl hp
        · simp only [e, ite_false]; exact hq
      have h0 : Inv0 H { S with σ := fun q => if q = p then some r else S.σ q } :=
        ⟨h.shape, h.out, h.nodup, h.fresh, fun i ob x hi hx => by
          obtain ⟨σ', w, h1, h2, h3⟩ := h.done i ob x hi hx
          exact ⟨σ', w, fun q y hq => hle q y (h1 q y hq), h2, h3⟩⟩
      obtain ⟨a1, -, a3, a4⟩ := advanceAll_inv H h0 S.objs.length
      refine ⟨a1, fun i ob ks hi hk => a4 i ?_ ob ks hi hk⟩
      have := (List.getElem?_eq_some_iff.mp hi).1
      rw [a3] at this
      exact this

/-- **The invariant holds in every state**, for all programs, components and orders of settlement. -/
theorem run_inv (hm : H.asyncMode = true) (w : World) (ops : List Op) : Inv H (run H (.init w) ops) := by
  have : ∀ (ops : List Op) (S : Srv), Inv H S → Inv H (run H S ops) := by
    intro ops
    induction ops with
    | nil => exact fun _ h => h
    | cons op ops ih => exact fun S h => ih _ (step_inv H hm h op)
  refine this ops _ ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [Srv.init, Waits]

end SvelteSSR.Pkg91AnnexBLegacy15
