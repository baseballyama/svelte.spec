/-
  Annex D.6 (SvelteRender), package 15-components-06: `createContext` (sec-createcontext) at every point
  of every program.

  * context.create: `create_result`, `create_fresh`, `create_distinct`, `created_persists`,
    `key_secret`.
  * context.create.set: `create_set`. context.create.get, context.create.missing: `create_get`,
    `create_missing`. context.create.has: `create_has`.
-/
import SvelteRender.Pkg15Components06Context

namespace SvelteRender.Pkg15Components06

open SvelteRender.Comp (CMap cset cget ckeys applySets)

/-! ## What the values of a state are -/

/-- Every key of the entries satisfies `P` and every value `Q`. -/
def EntriesOk (P Q : Val → Prop) (es : List (Val × Val)) : Prop := ∀ e ∈ es, P e.1 ∧ Q e.2

/-- Every key in the component contexts satisfies `P` and every value `Q`: the `context` options, the
    maps, and the entries that were set (sec-component-context-record). -/
structure Ctx.All (P Q : Val → Prop) (x : Ctx) : Prop where
  given : ∀ (i : Nat) (r : Rec), x.recs[i]? = some r → ∀ es, r.given = some es → EntriesOk P Q es
  map : ∀ (i : Nat) (r : Rec), x.recs[i]? = some r → ∀ m, r.map = some m → EntriesOk P Q m
  sets : ∀ e ∈ x.sets, P e.2.1 ∧ Q e.2.2

section all
variable {P Q : Val → Prop}

theorem entries_cset (hP : ∀ v, P v → P (canon v)) {m : CMap Val Val} (h : EntriesOk P Q m) {k v : Val}
    (hk : P k) (hv : Q v) : EntriesOk P Q (cset (canon k) v m) := by
  induction m with
  | nil => intro e he; simp only [cset, List.mem_singleton] at he; subst he; exact ⟨hP k hk, hv⟩
  | cons e' m ih =>
    have ih := ih fun e he => h e (by simp [he])
    intro e he
    obtain ⟨k', v'⟩ := e'
    simp only [cset] at he
    split at he
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hP k hk, hv⟩
      · exact h e (by simp [he])
    · rcases List.mem_cons.mp he with rfl | he
      · exact h _ (by simp)
      · exact ih e he

theorem entries_mapSets (hP : ∀ v, P v → P (canon v)) {es : List (Val × Val)} (h : EntriesOk P Q es) :
    ∀ {m : CMap Val Val}, EntriesOk P Q m → EntriesOk P Q (mapSets es m) := by
  induction es with
  | nil => exact fun h => h
  | cons e es ih =>
    intro m hm
    have he := h e (by simp)
    exact ih (fun e he => h e (by simp [he])) (entries_cset hP hm he.1 he.2)

theorem entries_near {recs : List Rec}
    (h : ∀ (i : Nat) (r : Rec), recs[i]? = some r → ∀ m, r.map = some m → EntriesOk P Q m) :
    ∀ (n : Nat) (o : Option Nat), EntriesOk P Q (nearF recs n o) := by
  intro n
  induction n with
  | zero => intro o e he; simp [nearF] at he
  | succ n ih =>
    intro o e he
    cases o with
    | none => simp [nearF] at he
    | some c =>
      simp only [nearF] at he
      split at he
      · simp at he
      · next r hr =>
        split at he
        · next m hm => exact h c r hr m hm e he
        · exact ih _ e he

theorem Ctx.All.acts (hP : ∀ v, P v → P (canon v)) {x y : Ctx} (h : x.All P Q) (ha : Acts x y)
    (hs : ∀ e ∈ y.sets, e ∈ x.sets ∨ (P e.2.1 ∧ Q e.2.2)) : y.All P Q := by
  have hm : ∀ c, EntriesOk P Q (mapOf x.recs c) := fun c => entries_near h.map _ _
  have key : ∀ (c : Nat) (M : CMap Val Val), EntriesOk P Q M →
      (∀ (i : Nat) (r : Rec), (setMap x.recs c M)[i]? = some r → ∀ es, r.given = some es → EntriesOk P Q es) ∧
      (∀ (i : Nat) (r : Rec), (setMap x.recs c M)[i]? = some r → ∀ m, r.map = some m → EntriesOk P Q m) := by
    intro c M hM
    constructor <;> intro i r hr <;> simp only [setMap_get] at hr <;> split at hr
    · obtain ⟨r', h1, rfl⟩ := Option.map_eq_some_iff.mp hr
      exact h.given i r' h1
    · exact h.given i r hr
    · obtain ⟨r', h1, rfl⟩ := Option.map_eq_some_iff.mp hr
      intro m hm; cases hm; exact hM
    · exact h.map i r hr
  have hs' : ∀ e ∈ y.sets, P e.2.1 ∧ Q e.2.2 := fun e he => (hs e he).elim (h.sets e) id
  cases ha with
  | same => exact h
  | touch hc => exact ⟨(key _ _ (hm _)).1, (key _ _ (hm _)).2, hs'⟩
  | sets hc k v =>
    rename_i c
    have hkv := hs' _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have := key c _ (entries_cset hP (hm c) hkv.1 hkv.2)
    exact ⟨this.1, this.2, hs'⟩

theorem Ctx.All.push (hP : ∀ v, P v → P (canon v)) {x : Ctx} (h : x.All P Q)
    (g : Option (List (Val × Val))) (hg : ∀ es, g = some es → EntriesOk P Q es) : (x.push g).All P Q := by
  have hc : ∀ (i : Nat) (r : Rec), (x.push g).recs[i]? = some r →
      x.recs[i]? = some r ∨ r = ⟨g, x.cur, g.map fun es => mapSets es []⟩ := by
    intro i r hr
    by_cases hi : i < x.recs.length
    · rw [push_get_lt x g hi] at hr; exact .inl hr
    · have hl : i < (x.push g).recs.length := (List.getElem?_eq_some_iff.mp hr).1
      have : i = x.recs.length := by simp [Ctx.push] at hl; omega
      subst this
      rw [push_get_new] at hr
      cases hr; exact .inr rfl
  refine ⟨?_, ?_, h.sets⟩
  · intro i r hr es he
    rcases hc i r hr with h1 | rfl
    · exact h.given i r h1 es he
    · exact hg es he
  · intro i r hr m hm
    rcases hc i r hr with h1 | rfl
    · exact h.map i r h1 m hm
    · obtain ⟨es, h1, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact entries_mapSets hP (hg es h1) (fun e he => by simp at he)

theorem Ctx.All.pop {x : Ctx} (h : x.All P Q) : x.pop.All P Q := by
  unfold Ctx.pop; split
  · exact h
  · exact ⟨h.given, h.map, h.sets⟩

end all

/-! ## The invariant of the heap -/

/-- The object at `a` is the key of a call of `createContext`: a function that it made uses `a`
    (sec-createcontext). -/
def IsKey (heap : List Cell) (a : Nat) : Prop := ∃ (i : Nat) (f : FnKind), heap[i]? = some (Cell.fn f a)

/-- An object value refers to an object of the heap; with `b`, one that is no key of `createContext`. -/
def Own (b : Bool) (heap : List Cell) (v : Val) : Prop :=
  ∀ a, v = .obj a → a < heap.length ∧ (b = true → ¬ IsKey heap a)

/-- The Array at `r` is the result of a call of `createContext` with the key `K` (sec-createcontext
    step 5): it has the three functions `get`, `set` and `has` that use this key. -/
def IsResult (heap : List Cell) (r K : Nat) : Prop :=
  ∃ g t h, heap[r]? = some (.arr [.obj g, .obj t, .obj h]) ∧ heap[g]? = some (.fn .get K) ∧
    heap[t]? = some (.fn .set K) ∧ heap[h]? = some (.fn .has K)

/-- The place of a function among the objects of its call. -/
def FnKind.idx : FnKind → Nat
  | .get => 1
  | .set => 2
  | .has => 3

/-- What holds of the values and the heap at every point of a program; with `b`, of a program that
    does not read keys from a context map. -/
structure Good (b : Bool) (s : St) : Prop where
  vars : ∀ i, Own b s.heap (s.vars i)
  arrs : ∀ (i : Nat) (xs : List Val), s.heap[i]? = some (.arr xs) → ∀ v ∈ xs, Own b s.heap v
  ctx : s.ctx.All (Own false s.heap) (Own b s.heap)
  fns : ∀ (i K : Nat) (f : FnKind), s.heap[i]? = some (.fn f K) → i = K + f.idx ∧ K < s.heap.length

theorem own_canon {b : Bool} {heap : List Cell} (v : Val) (h : Own b heap v) : Own b heap (canon v) := by
  intro a ha
  apply h a
  cases v with
  | num x => cases x <;> simp [canon] at ha
  | _ => exact ha

theorem own_lit (b : Bool) (heap : List Cell) (l : Lit) : Own b heap l.val := by
  intro a ha; cases l <;> simp [Lit.val] at ha

theorem Good.arg {b : Bool} {s : St} (h : Good b s) (a : Arg) : Own b s.heap (s.arg a) := by
  cases a with
  | lit l => exact own_lit b s.heap l
  | var i => exact h.vars i

theorem Own.weak {b : Bool} {heap : List Cell} {v : Val} (h : Own b heap v) : Own false heap v :=
  fun a ha => ⟨(h a ha).1, fun h => by cases h⟩

theorem Ctx.All.mono {P P' Q Q' : Val → Prop} {x : Ctx} (h : x.All P Q) (hp : ∀ v, P v → P' v)
    (hq : ∀ v, Q v → Q' v) : x.All P' Q' :=
  ⟨fun i r hr es he e hm => ⟨hp _ (h.given i r hr es he e hm).1, hq _ (h.given i r hr es he e hm).2⟩,
    fun i r hr es he e hm => ⟨hp _ (h.map i r hr es he e hm).1, hq _ (h.map i r hr es he e hm).2⟩,
    fun e he => ⟨hp _ (h.sets e he).1, hq _ (h.sets e he).2⟩⟩

theorem get_append {heap ext : List Cell} {i : Nat} {c : Cell} (h : (heap ++ ext)[i]? = some c) :
    heap[i]? = some c ∨ (heap.length ≤ i ∧ ext[i - heap.length]? = some c) := by
  by_cases hi : i < heap.length
  · rw [List.getElem?_append_left hi] at h; exact .inl h
  · rw [List.getElem?_append_right (by omega)] at h; exact .inr ⟨by omega, h⟩

/-- New objects whose functions use a new key keep the properties of the old values. -/
theorem Own.grow {b : Bool} {heap ext : List Cell}
    (hx : ∀ (i : Nat) (f : FnKind) (K : Nat), ext[i]? = some (Cell.fn f K) → heap.length ≤ K) {v : Val} (h : Own b heap v) :
    Own b (heap ++ ext) v := by
  intro a ha
  obtain ⟨h1, h2⟩ := h a ha
  refine ⟨by simp; omega, fun hb hk => h2 hb ?_⟩
  obtain ⟨i, f, hi⟩ := hk
  rcases get_append hi with hi | ⟨_, hi⟩
  · exact ⟨i, f, hi⟩
  · have := hx _ _ _ hi; omega

theorem created_get {a i : Nat} {c : Cell} (h : (created a)[i]? = some c) :
    (i = 0 ∧ c = .plain) ∨ (∃ f : FnKind, i = f.idx ∧ c = .fn f a) ∨
      (i = 4 ∧ c = .arr [.obj (a + 1), .obj (a + 2), .obj (a + 3)]) := by
  match i with
  | 0 => simp [created] at h; exact .inl ⟨rfl, h.symm⟩
  | 1 => simp [created] at h; exact .inr (.inl ⟨.get, rfl, h.symm⟩)
  | 2 => simp [created] at h; exact .inr (.inl ⟨.set, rfl, h.symm⟩)
  | 3 => simp [created] at h; exact .inr (.inl ⟨.has, rfl, h.symm⟩)
  | 4 => simp [created] at h; exact .inr (.inr ⟨rfl, h.symm⟩)
  | n + 5 => simp [created] at h

theorem created_new {a : Nat} : ∀ (i : Nat) (f : FnKind) (K : Nat), (created a)[i]? = some (Cell.fn f K) → a ≤ K := by
  intro i f K h
  rcases created_get h with ⟨_, h⟩ | ⟨g, _, h⟩ | ⟨_, h⟩ <;> cases h
  exact Nat.le_refl _

/-- A new object that no function uses as its key. -/
theorem own_new {b : Bool} {heap ext : List Cell} (hf : ∀ (i : Nat) (f : FnKind) (K : Nat), heap[i]? = some (Cell.fn f K) → K < heap.length)
    {n : Nat} (hn : n < ext.length) (hx : ∀ (i : Nat) (f : FnKind) (K : Nat), ext[i]? = some (Cell.fn f K) → K ≠ heap.length + n) :
    Own b (heap ++ ext) (.obj (heap.length + n)) := by
  intro a ha
  cases ha
  refine ⟨by simp; omega, fun _ ⟨i, f, hi⟩ => ?_⟩
  rcases get_append hi with hi | ⟨_, hi⟩
  · have := hf _ _ _ hi; omega
  · exact hx _ _ _ hi rfl

/-! ## The invariant is preserved -/

/-- Whether the statement reads a key from a context map (context.create: the exception
    `getAllContexts`). -/
def Cmd.readsKey : Cmd → Bool
  | .op _ (.keyAt _) => true
  | _ => false

theorem getMap_entries {P Q : Val → Prop} {x : Ctx} (h : x.All P Q) {c : Nat} {m : CMap Val Val} {y : Ctx}
    (hg : x.getMap = some (c, m, y)) : EntriesOk P Q m := by
  unfold Ctx.getMap at hg
  split at hg
  · cases hg
  · split at hg
    · cases hg
    · next hr =>
      split at hg
      · next hm => cases hg; exact h.map _ _ hr _ hm
      · cases hg; exact entries_near h.map _ _

theorem cget_ok {P Q : Val → Prop} {m : CMap Val Val} (h : EntriesOk P Q m) {k v : Val} (hk : cget k m = some v) :
    Q v := by
  induction m with
  | nil => simp [cget] at hk
  | cons e m ih =>
    obtain ⟨k', v'⟩ := e
    simp only [cget] at hk
    split at hk
    · cases hk; exact (h _ List.mem_cons_self).2
    · exact ih (fun e he => h e (by simp [he])) hk

/-- A result is a value that `Q` holds of, a Map or an error. -/
def OutOk (Q : Val → Prop) : Out → Prop
  | .val v => Q v
  | _ => True

section results
variable {P Q : Val → Prop} {x : Ctx}

theorem out_get (h : x.All P Q) (hu : Q .undef) (k : Val) : OutOk Q (x.get k).2 := by
  simp only [Ctx.get]
  split
  · trivial
  · next hg =>
    show Q _
    cases hv : cget (canon k) _ with
    | none => exact hu
    | some v => exact cget_ok (getMap_entries h hg) hv

theorem out_has (hb : ∀ b, Q (.bool b)) (k : Val) : OutOk Q (x.has k).2 := by
  simp only [Ctx.has]; split
  · trivial
  · exact hb _

theorem out_set {k v : Val} (hv : Q v) : OutOk Q (x.set k v).2 := by
  simp only [Ctx.set]; split
  · trivial
  · exact hv

theorem getMap_sets {c : Nat} {m : CMap Val Val} {y : Ctx} (hg : x.getMap = some (c, m, y)) :
    y.sets = x.sets := by
  unfold Ctx.getMap at hg
  repeat' split at hg
  all_goals cases hg
  all_goals rfl

theorem getMap_all (h : x.All P Q) {c : Nat} {m : CMap Val Val} {y : Ctx} (hg : x.getMap = some (c, m, y)) :
    y.All P Q := by
  unfold Ctx.getMap at hg
  split at hg
  · cases hg
  · split at hg
    · cases hg
    · next r hr =>
      split at hg
      · cases hg; exact h
      · cases hg
        have hM := entries_near h.map x.recs.length r.parent
        refine ⟨?_, ?_, h.sets⟩ <;> intro i r' hr' <;> simp only [setMap_get] at hr' <;> split at hr'
        · obtain ⟨r'', h1, rfl⟩ := Option.map_eq_some_iff.mp hr'
          exact h.given i r'' h1
        · exact h.given i r' hr'
        · obtain ⟨r'', h1, rfl⟩ := Option.map_eq_some_iff.mp hr'
          intro m hm; cases hm; exact hM
        · exact h.map i r' hr'

theorem sets_get (k : Val) : (x.get k).1.sets = x.sets := by
  simp only [Ctx.get]; split
  · rfl
  · next hg => exact getMap_sets hg

theorem sets_has (k : Val) : (x.has k).1.sets = x.sets := by
  simp only [Ctx.has]; split
  · rfl
  · next hg => exact getMap_sets hg

theorem sets_all : x.all.1.sets = x.sets := by
  simp only [Ctx.all]; split
  · rfl
  · next hg => exact getMap_sets hg

/-- An entry that `setContext` adds is the one that it was given. -/
theorem sets_set (k v : Val) : ∀ e ∈ (x.set k v).1.sets, e ∈ x.sets ∨ (e.2.1 = k ∧ e.2.2 = v) := by
  intro e he
  simp only [Ctx.set] at he
  split at he
  · exact .inl he
  · next hg =>
    simp only [getMap_sets hg, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact .inl he
    · exact .inr ⟨rfl, rfl⟩

end results

theorem out_callFn {b : Bool} {heap : List Cell} {x : Ctx} (h : x.All (Own false heap) (Own b heap)) (K : Nat)
    (args : List Val) (ha : ∀ v ∈ args, Own b heap v) (f : FnKind) : OutOk (Own b heap) (callFn x K args f).2 := by
  have hu : Own b heap .undef := fun a ha => by cases ha
  have hb : ∀ q, Own b heap (.bool q) := fun q a ha => by cases ha
  cases f with
  | set =>
    apply out_set
    cases args with
    | nil => exact hu
    | cons v _ => exact ha v (by simp)
  | has => exact out_has hb _
  | get =>
    simp only [callFn]
    split
    · trivial
    · next y v _ hh =>
      have h1 : y = (x.has (.obj K)).1 := by rw [hh]
      have hi : y.All (Own false heap) (Own b heap) := by
        rw [h1]
        simp only [Ctx.has]
        split
        · exact h
        · next hg => exact getMap_all h hg
      exact out_get hi hu _
    · next hh =>
      have := (congrArg Prod.snd hh).symm
      rw [this]; exact out_has hb _

theorem sets_callFn {heap : List Cell} {x : Ctx} {K : Nat} (hK : K < heap.length) {b : Bool}
    (args : List Val) (ha : ∀ v ∈ args, Own b heap v) (f : FnKind) :
    ∀ e ∈ (callFn x K args f).1.sets, e ∈ x.sets ∨ (Own false heap e.2.1 ∧ Own b heap e.2.2) := by
  cases f with
  | set =>
    intro e he
    rcases sets_set _ _ e he with h | ⟨h1, h2⟩
    · exact .inl h
    · refine .inr ⟨?_, ?_⟩
      · rw [h1]; intro a ha; cases ha; exact ⟨hK, fun h => by cases h⟩
      · rw [h2]
        cases args with
        | nil => intro a ha; cases ha
        | cons v _ => exact ha v (by simp)
  | has => intro e he; simp only [callFn, sets_has] at he; exact .inl he
  | get =>
    intro e he
    simp only [callFn] at he
    split at he
    · next hh => have := congrArg Prod.fst hh; simp only at this; rw [← this, sets_has] at he; exact .inl he
    · next hh => have := congrArg Prod.fst hh; simp only at this; rw [sets_get, ← this, sets_has] at he; exact .inl he
    · next hh => have := congrArg Prod.fst hh; simp only at this; rw [← this, sets_has] at he; exact .inl he

theorem own_elem {b : Bool} {s : St} (h : Good b s) (a : Arg) (i : Nat) :
    OutOk (Own b s.heap) (elemOf s.heap (s.arg a) i) := by
  unfold elemOf
  split
  · trivial
  · trivial
  · show Own b s.heap _
    intro o ho; split at ho <;> cases ho
  · show Own b s.heap _
    split
    · next xs hx =>
      rw [List.getD_eq_getElem?_getD]
      cases hi : xs[i]? with
      | none => intro o ho; cases ho
      | some v => exact h.arrs _ xs hx v (List.mem_of_getElem? hi)
    · intro o ho; cases ho
  · intro o ho; cases ho

theorem Good.assign {b : Bool} {s : St} (h : Good b s) {o : Out} (ho : OutOk (Own b s.heap) o) (d : Nat)
    (l : List Out) : Good b { s with vars := assign s.vars d o, log := l } := by
  refine ⟨?_, h.arrs, h.ctx, h.fns⟩
  intro i
  cases o with
  | val v =>
    show Own b s.heap (if i = d then v else s.vars i)
    split
    · exact ho
    · exact h.vars i
  | _ => exact h.vars i

theorem Good.heap {b : Bool} {s : St} (h : Good b s) (ext : List Cell)
    (h1 : ∀ (i : Nat) (f : FnKind) (K : Nat), ext[i]? = some (Cell.fn f K) → s.heap.length ≤ K)
    (h2 : ∀ (i : Nat) (xs : List Val), ext[i]? = some (Cell.arr xs) → ∀ v ∈ xs, Own b (s.heap ++ ext) v)
    (h3 : ∀ (i K : Nat) (f : FnKind), ext[i]? = some (.fn f K) →
      s.heap.length + i = K + f.idx ∧ K < (s.heap ++ ext).length) :
    Good b { s with heap := s.heap ++ ext } := by
  refine ⟨fun i => (h.vars i).grow h1, ?_, h.ctx.mono (fun _ hv => hv.grow h1) (fun _ hv => hv.grow h1), ?_⟩
  · intro i xs hi v hv
    rcases get_append hi with hi | ⟨_, hi⟩
    · exact (h.arrs i xs hi v hv).grow h1
    · exact h2 _ xs hi v hv
  · intro i K f hi
    rcases get_append hi with hi | ⟨hle, hi⟩
    · have := h.fns i K f hi
      exact ⟨this.1, by simp; omega⟩
    · have := h3 _ K f hi
      exact ⟨by omega, this.2⟩

theorem good_evalOp {b : Bool} {s : St} (hi : Inv s.ctx) (h : Good b s) (o : Op)
    (ho : b = true → ∀ i, o ≠ .keyAt i) :
    Good b (evalOp s o).1 ∧ OutOk (Own b (evalOp s o).1.heap) (evalOp s o).2 := by
  have hu : Own b s.heap .undef := fun a ha => by cases ha
  have hb : ∀ q, Own b s.heap (.bool q) := fun q a ha => by cases ha
  have hF : ∀ (i : Nat) (f : FnKind) (K : Nat), s.heap[i]? = some (Cell.fn f K) → K < s.heap.length := fun i f K hk => (h.fns i K f hk).2
  have hC : ∀ {y : Ctx}, Acts s.ctx y →
      (∀ e ∈ y.sets, e ∈ s.ctx.sets ∨ (Own false s.heap e.2.1 ∧ Own b s.heap e.2.2)) →
      Good b { s with ctx := y } := fun ha hs => ⟨h.vars, h.arrs, h.ctx.acts own_canon ha hs, h.fns⟩
  have hA : ∀ m, s.ctx.all.2 = .map m → EntriesOk (Own false s.heap) (Own b s.heap) m := by
    intro m hm
    simp only [Ctx.all] at hm
    split at hm
    · cases hm
    · next hg => cases hm; exact getMap_entries h.ctx hg
  cases o with
  | copy a => exact ⟨h, h.arg a⟩
  | object =>
    have hx : ∀ (i : Nat) (c : Cell), [Cell.plain][i]? = some c → c = .plain := by
      intro i c hc; cases i <;> simp at hc; exact hc.symm
    refine ⟨h.heap [.plain] (fun i f K hk => by cases hx _ _ hk) (fun i xs hk => by cases hx _ _ hk)
      (fun i K f hk => by cases hx _ _ hk), ?_⟩
    exact own_new (ext := [.plain]) hF (n := 0) (by simp) (fun i f K hk => by cases hx _ _ hk)
  | create =>
    have hn : ∀ n, n < 5 → n ≠ 0 → Own b (s.heap ++ created s.heap.length) (.obj (s.heap.length + n)) := by
      intro n hn h0
      refine own_new hF (by simpa [created] using hn) ?_
      intro i f K hk
      rcases created_get hk with ⟨_, hk⟩ | ⟨g, _, hk⟩ | ⟨_, hk⟩ <;> cases hk
      exact fun e => h0 (by omega)
    refine ⟨h.heap _ created_new ?_ ?_, hn 4 (by omega) (by omega)⟩
    · intro i xs hk v hv
      rcases created_get hk with ⟨_, hk⟩ | ⟨g, _, hk⟩ | ⟨_, hk⟩ <;> cases hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> exact hn _ (by omega) (by omega)
    · intro i K f hk
      rcases created_get hk with ⟨_, hk⟩ | ⟨g, hg, hk⟩ | ⟨_, hk⟩ <;> cases hk
      exact ⟨by omega, by simp [created]⟩
  | elem a i => exact ⟨h, own_elem h a i⟩
  | set k v =>
    refine ⟨hC (acts_set hi _ _) ?_, out_set (h.arg v)⟩
    intro e he
    rcases sets_set _ _ e he with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · exact .inr ⟨by rw [h1]; exact (h.arg k).weak, by rw [h2]; exact h.arg v⟩
  | get k => exact ⟨hC (acts_get hi _) (fun e he => by rw [sets_get] at he; exact .inl he), out_get h.ctx hu _⟩
  | has k => exact ⟨hC (acts_has hi _) (fun e he => by rw [sets_has] at he; exact .inl he), out_has hb _⟩
  | all =>
    refine ⟨hC (acts_all hi) (fun e he => by rw [sets_all] at he; exact .inl he), ?_⟩
    simp only [evalOp, Ctx.all]; split <;> trivial
  | call f args =>
    simp only [evalOp]
    split
    · split
      · next g K hk =>
        have hargs : ∀ v ∈ args.map s.arg, Own b s.heap v := by
          intro v hv
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
          exact h.arg a
        exact ⟨hC (acts_callFn hi _ _ _) (sets_callFn (hF _ _ _ hk) _ hargs _), out_callFn h.ctx _ _ hargs _⟩
      · exact ⟨h, trivial⟩
    · exact ⟨h, trivial⟩
  | keyAt i =>
    have hc : Good b { s with ctx := s.ctx.all.1 } :=
      hC (acts_all hi) (fun e he => by rw [sets_all] at he; exact .inl he)
    have hbf : b = false := by
      cases b with
      | false => rfl
      | true => exact absurd rfl (ho rfl i)
    subst hbf
    simp only [evalOp]
    split
    · next y m hm =>
      have h1 : s.ctx.all.1 = y := by rw [hm]
      rw [h1] at hc
      refine ⟨hc, ?_⟩
      show Own _ _ _
      split
      · next e he => exact (hA m (by rw [hm]) e (List.mem_of_getElem? he)).1
      · exact hu
    · next y e _ hm =>
      have h1 : s.ctx.all.1 = y := by rw [hm]
      rw [h1] at hc
      refine ⟨hc, ?_⟩
      have h2 : s.ctx.all.2 = e := by rw [hm]
      rw [← h2]
      simp only [Ctx.all]; split <;> trivial
  | valAt i =>
    have hc : Good b { s with ctx := s.ctx.all.1 } :=
      hC (acts_all hi) (fun e he => by rw [sets_all] at he; exact .inl he)
    simp only [evalOp]
    split
    · next y m hm =>
      have h1 : s.ctx.all.1 = y := by rw [hm]
      rw [h1] at hc
      refine ⟨hc, ?_⟩
      show Own _ _ _
      split
      · next e he => exact (hA m (by rw [hm]) e (List.mem_of_getElem? he)).2
      · exact hu
    · next y e _ hm =>
      have h1 : s.ctx.all.1 = y := by rw [hm]
      rw [h1] at hc
      refine ⟨hc, ?_⟩
      have h2 : s.ctx.all.2 = e := by rw [hm]
      rw [← h2]
      simp only [Ctx.all]; split <;> trivial

theorem good_step {b : Bool} {s : St} (hi : Inv s.ctx) (h : Good b s) (c : Cmd)
    (hc : b = true → c.readsKey = false) : Good b (step s c) := by
  cases c with
  | op d o =>
    have := good_evalOp hi h o (fun hb i e => by have := hc hb; rw [e] at this; cases this)
    exact this.1.assign this.2 d _
  | enter => exact ⟨h.vars, h.arrs, h.ctx.push own_canon none (fun es he => by cases he), h.fns⟩
  | leave => exact ⟨h.vars, h.arrs, h.ctx.pop, h.fns⟩
  | mount opt =>
    refine ⟨h.vars, h.arrs, h.ctx.push own_canon _ ?_, h.fns⟩
    intro es he e hm
    cases opt with
    | none => cases he
    | some as =>
      cases he
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨(h.arg a.1).weak, h.arg a.2⟩

theorem good_init (b : Bool) : Good b .init := by
  refine ⟨fun i a ha => (by cases ha), fun i xs h => ?_, ⟨fun i r h => ?_, fun i r h => ?_, fun e h => ?_⟩,
    fun i K f h => ?_⟩
  all_goals simp [St.init] at h

theorem good_run (b : Bool) (cs : List Cmd) (hc : b = true → ∀ c ∈ cs, c.readsKey = false) : Good b (run cs) := by
  suffices ∀ s : St, Inv s.ctx → Good b s → Good b (cs.foldl step s) from this _ inv_init (good_init b)
  induction cs with
  | nil => exact fun _ _ h => h
  | cons c cs ih =>
    intro s hi h
    exact ih (fun hb c' hc' => hc hb c' (by simp [hc'])) _ (inv_step hi c)
      (good_step hi h c fun hb => hc hb c (by simp))

theorem heap_evalOp (s : St) (o : Op) : s.heap <+: (evalOp s o).1.heap := by
  cases o with
  | object | create => exact List.prefix_append _ _
  | call f args =>
    simp only [evalOp]; repeat' split
    all_goals exact List.prefix_refl _
  | keyAt i | valAt i => simp only [evalOp]; split <;> exact List.prefix_refl _
  | _ => exact List.prefix_refl _

theorem heap_step (s : St) (c : Cmd) : s.heap <+: (step s c).heap := by
  cases c with
  | op d o => exact heap_evalOp s o
  | _ => exact List.prefix_refl _

/-! ## The theorems -/

/-- **`createContext()` returns an Array of three functions** (context.create): at every point of every
    program, the result of the call is a new Array of a `get`, a `set` and a `has` function that use one
    key. -/
theorem create_result (cs : List Cmd) :
    ∃ r K, (evalOp (run cs) .create).2 = .val (.obj r) ∧ IsResult (evalOp (run cs) .create).1.heap r K ∧
      (run cs).heap.length ≤ K ∧ (run cs).heap.length ≤ r := by
  refine ⟨(run cs).heap.length + 4, (run cs).heap.length, rfl, ⟨(run cs).heap.length + 1,
    (run cs).heap.length + 2, (run cs).heap.length + 3, ?_, ?_, ?_, ?_⟩, Nat.le_refl _, by omega⟩ <;>
  simp [evalOp, created]

/-- The value occurs in the state: in a variable, in an Array, or as a key or a value of a `context`
    option, of a context map or of a `setContext` call (context.create). -/
inductive Occurs (s : St) : Val → Prop where
  | var (i : Nat) : Occurs s (s.vars i)
  | elem {i : Nat} {xs : List Val} (h : s.heap[i]? = some (.arr xs)) {v : Val} (hv : v ∈ xs) : Occurs s v
  | map {i : Nat} {r : Rec} (h : s.ctx.recs[i]? = some r) {m : CMap Val Val}
      (hm : r.map = some m ∨ r.given = some m) {e : Val × Val} (he : e ∈ m) : Occurs s e.1
  | mapValue {i : Nat} {r : Rec} (h : s.ctx.recs[i]? = some r) {m : CMap Val Val}
      (hm : r.map = some m ∨ r.given = some m) {e : Val × Val} (he : e ∈ m) : Occurs s e.2
  | sets {e : Nat × Val × Val} (he : e ∈ s.ctx.sets) : Occurs s e.2.1
  | setsValue {e : Nat × Val × Val} (he : e ∈ s.ctx.sets) : Occurs s e.2.2

/-- **The key of a call is new** (context.create): it is SameValueZero to no value that occurs in the
    state before the call, to no literal, and it is the key of no function that existed before. -/
theorem create_fresh (cs : List Cmd) {r K : Nat}
    (hv : (evalOp (run cs) .create).2 = .val (.obj r))
    (hr : IsResult (evalOp (run cs) .create).1.heap r K) :
    (∀ v, Occurs (run cs) v → svz v (.obj K) = false) ∧ (∀ l : Lit, svz l.val (.obj K) = false) ∧
      ¬ IsKey (run cs).heap K := by
  have h := good_run false cs (fun h => by cases h)
  have hK : K = (run cs).heap.length := by
    have hv : r = (run cs).heap.length + 4 := by simpa [evalOp, eq_comm] using hv
    obtain ⟨g, t, u, h1, h2, _⟩ := hr
    simp only [hv, evalOp, created, List.getElem?_append_right (Nat.le_add_right _ 4)] at h1
    simp at h1
    rw [← h1.1] at h2
    simp [evalOp, created] at h2
    exact h2.symm
  subst hK
  have key : ∀ v, Own false (run cs).heap v → svz v (.obj (run cs).heap.length) = false := by
    intro v hv
    cases v with
    | obj a => have := (hv a rfl).1; simp [svz]; omega
    | _ => rfl
  refine ⟨?_, fun l => key _ (own_lit _ _ l), ?_⟩
  · intro v ho
    apply key
    cases ho with
    | var i => exact h.vars i
    | elem hi hv => exact h.arrs _ _ hi _ hv
    | map hi hm he => exact (hm.elim (fun hm => h.ctx.map _ _ hi _ hm _ he) (fun hm => h.ctx.given _ _ hi _ hm _ he)).1
    | mapValue hi hm he =>
      exact (hm.elim (fun hm => h.ctx.map _ _ hi _ hm _ he) (fun hm => h.ctx.given _ _ hi _ hm _ he)).2
    | sets he => exact (h.ctx.sets _ he).1
    | setsValue he => exact (h.ctx.sets _ he).2
  · intro ⟨i, f, hi⟩
    have := (h.fns _ _ _ hi).2
    omega

/-- The objects of a call stay what they are for the rest of the program (sec-createcontext). -/
theorem created_persists (cs ds : List Cmd) {r K : Nat} (h : IsResult (run cs).heap r K) :
    IsResult (run (cs ++ ds)).heap r K := by
  have hp : (run cs).heap <+: (run (cs ++ ds)).heap := by
    rw [run_append]
    generalize run cs = s
    induction ds generalizing s with
    | nil => exact List.prefix_refl _
    | cons c ds ih => exact (heap_step s c).trans (ih (step s c))
  obtain ⟨t, ht⟩ := hp
  have g : ∀ {i : Nat} {c : Cell}, (run cs).heap[i]? = some c → (run (cs ++ ds)).heap[i]? = some c := by
    intro i c hc
    rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]
  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := h
  exact ⟨a, b, c, g h1, g h2, g h3, g h4⟩

/-- An Array of the heap is the result of a call of `createContext`, next to its functions. -/
theorem arr_shape (cs : List Cmd) : ∀ (n : Nat) (xs : List Val), (run cs).heap[n]? = some (.arr xs) →
    ∃ a, n = a + 4 ∧ xs = [.obj (a + 1), .obj (a + 2), .obj (a + 3)] := by
  suffices ∀ s : St, (∀ (n : Nat) (xs : List Val), s.heap[n]? = some (.arr xs) →
      ∃ a, n = a + 4 ∧ xs = [.obj (a + 1), .obj (a + 2), .obj (a + 3)]) →
      ∀ (n : Nat) (xs : List Val), (cs.foldl step s).heap[n]? = some (.arr xs) →
        ∃ a, n = a + 4 ∧ xs = [.obj (a + 1), .obj (a + 2), .obj (a + 3)] from
    this .init (fun n xs h => by simp [St.init] at h)
  induction cs with
| nil => exact fun _ h => h
| cons c cs ih =>
  intro s hs
  apply ih
  intro n xs hn
  have same : (step s c).heap = s.heap ∨ (step s c).heap = s.heap ++ [.plain] ∨
      (step s c).heap = s.heap ++ created s.heap.length := by
    cases c with
    | op d o =>
      cases o with
      | object => exact .inr (.inl rfl)
      | create => exact .inr (.inr rfl)
      | call f args =>
        left; simp only [step, evalOp]; repeat' split
        all_goals rfl
      | keyAt i | valAt i => left; simp only [step, evalOp]; split <;> rfl
      | _ => exact .inl rfl
    | _ => exact .inl rfl
  rcases same with e | e | e <;> rw [e] at hn
  · exact hs n xs hn
  · rcases get_append hn with hn | ⟨_, hn⟩
    · exact hs n xs hn
    · cases hk : n - s.heap.length <;> rw [hk] at hn <;> simp at hn
  · rcases get_append hn with hn | ⟨hle, hn⟩
    · exact hs n xs hn
    · rcases created_get hn with ⟨_, hk⟩ | ⟨g, _, hk⟩ | ⟨h4, hk⟩ <;> cases hk
      exact ⟨s.heap.length, by omega, rfl⟩

/-- **Different calls have different keys** (context.create, context.create.key): two results of
    `createContext` in a program with the same key are the same Array, and so are the functions. -/
theorem create_distinct (cs : List Cmd) {r r' K : Nat} (h : IsResult (run cs).heap r K)
    (h' : IsResult (run cs).heap r' K) : r = r' := by
  have fns := (good_run false cs (fun h => by cases h)).fns
  obtain ⟨g, _, _, h1, h2, _⟩ := h
  obtain ⟨g', _, _, h1', h2', _⟩ := h'
  obtain ⟨a, rfl, ha⟩ := arr_shape cs _ _ h1
  obtain ⟨a', rfl, ha'⟩ := arr_shape cs _ _ h1'
  have e1 := (fns _ _ _ h2).1
  have e2 := (fns _ _ _ h2').1
  simp only [List.cons.injEq, Val.obj.injEq] at ha ha'
  omega

/-- **User code cannot obtain a key without reading it from a context map** (context.create): in a program
    that does not read the keys of `getAllContexts()`, at every point, no variable, no element of an
    Array and no value that a context holds is the key of a call of `createContext`. So only the
    functions of the call reach its context. (With such a read, a variable can hold the key: see
    the examples.) -/
theorem key_secret (cs : List Cmd) (hc : ∀ c ∈ cs, c.readsKey = false) (K : Nat) (hK : IsKey (run cs).heap K) :
    (∀ a, (run cs).arg a ≠ .obj K) ∧
      (∀ (i : Nat) (xs : List Val), (run cs).heap[i]? = some (.arr xs) → .obj K ∉ xs) ∧
      (∀ e ∈ (run cs).ctx.sets, e.2.2 ≠ .obj K) ∧
      (∀ c k, (run cs).ctx.cur = some c → (run cs).ctx.nearest c k ≠ some (.obj K)) := by
  have h := good_run true cs (fun _ => hc)
  have no : ∀ v, Own true (run cs).heap v → v ≠ .obj K := fun v hv e => (hv K e).2 rfl hK
  refine ⟨fun a => no _ (h.arg a), fun i xs hi hm => no _ (h.arrs i xs hi _ hm) rfl,
    fun e he => no _ (h.ctx.sets e he).2, ?_⟩
  intro c k hcur hn
  have := out_get h.ctx (fun a ha => by cases ha) k
  rw [get_eq (inv_run cs) hcur, hn] at this
  exact no _ this rfl

/-- The functions of a call of `createContext`, as operands of a program: `f` has the value of element
    `i` of its result (sec-createcontext step 5). -/
def Is (s : St) (f : Arg) (g : FnKind) (K : Nat) : Prop := ∃ a, s.arg f = .obj a ∧ s.heap[a]? = some (.fn g K)

/-- The elements 0, 1 and 2 of the result of `createContext` are `get`, `set` and `has` (context.create). -/
theorem elements (cs : List Cmd) (a : Arg) {r K : Nat} (ha : (run cs).arg a = .obj r)
    (h : IsResult (run cs).heap r K) (d : Nat) :
    Is (run (cs ++ [.op d (.elem a 0)])) (.var d) .get K ∧
      Is (run (cs ++ [.op d (.elem a 1)])) (.var d) .set K ∧
      Is (run (cs ++ [.op d (.elem a 2)])) (.var d) .has K := by
  obtain ⟨g, t, u, h1, h2, h3, h4⟩ := h
  have he : ∀ i, elemOf (run cs).heap ((run cs).arg a) i = .val ([Val.obj g, .obj t, .obj u].getD i .undef) := by
    intro i; simp only [ha, elemOf, h1]
  simp only [run_snoc, step, evalOp, he, assign, Is]
  simp only [St.arg]
  exact ⟨⟨g, by simp, h2⟩, ⟨t, by simp, h3⟩, ⟨u, by simp, h4⟩⟩

theorem evalOp_call {s : St} {f : Arg} {g : FnKind} {K : Nat} (h : Is s f g K) (args : List Arg) :
    evalOp s (.call f args) = ({ s with ctx := (callFn s.ctx K (args.map s.arg) g).1 },
      (callFn s.ctx K (args.map s.arg) g).2) := by
  obtain ⟨a, h1, h2⟩ := h
  simp only [evalOp, h1, h2]

/-- **`set(value)` behaves as `setContext(key, value)` and returns `value`** (context.create.set): where a
    component context is current, the call gives the value; it records the entry (key, value) for the
    current context and changes nothing else; from then on the key has this value in the context, and
    every other key what it had. Its state and result are those of the statement `setContext(k, value)`
    for an operand `k` that holds the key. Without a current context both throw. -/
theorem create_set (cs : List Cmd) (f v : Arg) (K : Nat) (h : Is (run cs) f .set K) :
    let s := run cs
    let r := evalOp s (.call f [v])
    (∀ c, s.ctx.cur = some c →
      r.2 = .val (s.arg v) ∧ r.1.heap = s.heap ∧ r.1.vars = s.vars ∧ r.1.ctx.cur = s.ctx.cur ∧
      r.1.ctx.sets = s.ctx.sets ++ [(c, .obj K, s.arg v)] ∧
      ∀ k', r.1.ctx.nearest c k' = if svz (.obj K) k' then some (s.arg v) else s.ctx.nearest c k') ∧
    (s.ctx.cur = none → r = (s, outside)) ∧
    ∀ k, s.arg k = .obj K → r = evalOp s (.set k v) := by
  intro s r
  have hr : r = ({ s with ctx := (s.ctx.set (.obj K) (s.arg v)).1 }, (s.ctx.set (.obj K) (s.arg v)).2) :=
    evalOp_call h [v]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    have h1 := set_eq (inv_run cs) hc (.obj K) (s.arg v)
    have h2 := nearest_set (inv_run cs) hc (.obj K) (s.arg v)
    rw [hr]
    refine ⟨by rw [h1], rfl, rfl, by rw [h1], by rw [h1], h2⟩
  · intro hc
    rw [hr]; simp [Ctx.set, getMap_none hc]
  · intro k hk
    rw [hr, ← hk]; rfl

/-- **`get()` returns the value of the nearest component that set the key** (context.create.get), as
    `getContext(key)` does for an operand that holds the key. -/
theorem create_get (cs : List Cmd) (f : Arg) (K : Nat) (h : Is (run cs) f .get K) (c : Nat)
    (hc : (run cs).ctx.cur = some c) (v : Val) (hv : (run cs).ctx.nearest c (.obj K) = some v) :
    (evalOp (run cs) (.call f [])).2 = .val v ∧
      ∀ k, (run cs).arg k = .obj K → (evalOp (run cs) (.get k)).2 = .val v := by
  constructor
  · rw [evalOp_call h, callFn_get (inv_run cs) hc, hv]
  · intro k hk
    rw [(read_nearest cs k c hc).1, hk, hv]; rfl

/-- **`get()` throws `missing_context`** (context.create.missing) exactly when no component of the chain, the
    current one or an ancestor, has set the key; without a current component context it throws
    `lifecycle_outside_component`. -/
theorem create_missing (cs : List Cmd) (f : Arg) (K : Nat) (h : Is (run cs) f .get K) :
    (∀ c, (run cs).ctx.cur = some c →
      ((evalOp (run cs) (.call f [])).2 = .err "missing_context" ↔
        ∀ a ∈ chain (run cs).ctx.recs c, ∀ e ∈ (run cs).ctx.setsOf a, svz e.1 (.obj K) = false)) ∧
    ((run cs).ctx.cur = none → (evalOp (run cs) (.call f [])).2 = outside) := by
  constructor
  · intro c hc
    have hn : (run cs).ctx.nearest c (.obj K) = none ↔
        ∀ a ∈ chain (run cs).ctx.recs c, ∀ e ∈ (run cs).ctx.setsOf a, svz e.1 (.obj K) = false := by
      simp only [Ctx.nearest, List.findSome?_eq_none_iff, lastSet_none]
    rw [← hn, evalOp_call h, callFn_get (inv_run cs) hc]
    cases (run cs).ctx.nearest c (.obj K) <;> simp
  · intro hc
    rw [evalOp_call h]
    simp [callFn, Ctx.has, getMap_none hc, outside]

/-- **`has()` behaves as `hasContext(key)`** (context.create.has): true exactly when the current component or
    an ancestor has set the key, whatever the value; the state and the result are those of
    `hasContext(k)` for an operand that holds the key. -/
theorem create_has (cs : List Cmd) (f : Arg) (K : Nat) (h : Is (run cs) f .has K) :
    (∀ c, (run cs).ctx.cur = some c → ∃ b, (evalOp (run cs) (.call f [])).2 = .val (.bool b) ∧
      (b = true ↔ ∃ a ∈ chain (run cs).ctx.recs c, ∃ e ∈ (run cs).ctx.setsOf a, svz e.1 (.obj K) = true)) ∧
    ((run cs).ctx.cur = none → (evalOp (run cs) (.call f [])).2 = outside) ∧
    ∀ k, (run cs).arg k = .obj K → evalOp (run cs) (.call f []) = evalOp (run cs) (.has k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    refine ⟨((run cs).ctx.nearest c (.obj K)).isSome, ?_, ?_⟩
    · rw [evalOp_call h]
      show (Ctx.has _ _).2 = _
      rw [has_eq (inv_run cs) hc]
    · have hn : (run cs).ctx.nearest c (.obj K) = none ↔
          ∀ a ∈ chain (run cs).ctx.recs c, ∀ e ∈ (run cs).ctx.setsOf a, svz e.1 (.obj K) = false := by
        simp only [Ctx.nearest, List.findSome?_eq_none_iff, lastSet_none]
      rw [Option.isSome_iff_ne_none, ne_eq, hn]
      simp
  · intro hc
    rw [evalOp_call h]
    simp [callFn, Ctx.has, getMap_none hc]
  · intro k hk
    rw [evalOp_call h, evalOp, hk]; rfl

end SvelteRender.Pkg15Components06
