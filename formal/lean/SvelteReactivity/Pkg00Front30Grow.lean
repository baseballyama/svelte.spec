/-
  Annex D.1, package 00-front-30: what an evaluation changes (`Calm`, `Acts` of `Pkg00Front30.lean`).

  * `Low a b`: the memory only grew from `a` to `b`: a proxy keeps its record, except for new property sources; a source keeps its
    initial value; no address and no number is used again.
  * `Own`: the objects that an evaluation made itself. `Keep`: only those change in a derived or an expression of a template.
  * `U`: an operation of the runtime only makes the memory grow; with `ro`, it writes no source and changes no object below `n`.
  * `Fi`: the same for a program that also reads deriveds, with the memory cell. `evalN_fi`: every evaluation satisfies it.

  Clause references: sec-state-proxy-records, sec-createpropertysource, sec-createsource, sec-get, sec-untrack.
-/
import SvelteReactivity.Pkg00Front30Js
import SvelteReactivity.Pkg04State06Ops

namespace SvelteReactivity.Pkg00Front30

open SvelteReactivity.StateExt
open SvelteReactivity.Pkg04State05 (putKey setVarX proxySetX objSet objDel setSrc ordSet ordDel)
open SvelteReactivity.Pkg04State06 (beginRun backTo Prm Ev)

set_option linter.unusedSimpArgs false

/-! ## Growth -/

theorem fenced_iff {os : List (HObj Prim)} {a : Nat} : fenced os a = true ↔ ∃ (j lo : Nat), os[j]? = some (.mapOf (.ext lo)) ∧ lo ≤ a ∧ a ≤ j := by
  unfold fenced
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨o, j⟩, hm, h⟩
    rw [List.mem_zipIdx_iff_getElem?] at hm
    dsimp only at hm h
    split at h
    · rw [decide_eq_true_eq] at h; exact ⟨j, _, hm, h⟩
    · cases h
  · rintro ⟨j, lo, hj, h⟩
    exact ⟨(_, j), List.mem_zipIdx_iff_getElem?.mpr hj, by simpa using h⟩

theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by cases a <;> cases b <;> simp_all

/-- New objects at the end fence off no object that was there, if a fence among them starts after those. -/
theorem fenced_push {os l : List (HObj Prim)} (hl : ∀ lo, HObj.mapOf (.ext lo) ∈ l → os.length ≤ lo) {i : Nat} (hi : i < os.length) : fenced (os ++ l) i = fenced os i := by
  refine bool_ext ?_
  rw [fenced_iff, fenced_iff]
  constructor
  · rintro ⟨j, lo, hj, h⟩
    by_cases hlt : j < os.length
    · exact ⟨j, lo, by rw [List.getElem?_append_left hlt] at hj; exact hj, h⟩
    · rw [List.getElem?_append_right (by omega)] at hj
      have := hl lo (List.mem_of_getElem? hj); omega
  · rintro ⟨j, lo, hj, h⟩
    exact ⟨j, lo, by rw [List.getElem?_append_left (lt_of_getElem?_some hj)]; exact hj, h⟩

/-- A new object that is no fence is not fenced off. -/
theorem fenced_new {os : List (HObj Prim)} {o : HObj Prim} (ho : ∀ lo, o ≠ .mapOf (.ext lo)) : fenced (os ++ [o]) os.length = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨j, lo, hj, h1, h2⟩ := fenced_iff.mp h
  have := lt_of_getElem?_some hj
  simp only [List.length_append, List.length_singleton] at this
  have e : j = os.length := by omega
  subst e
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
  exact ho lo (by simpa using hj)

theorem fenced_set {os : List (HObj Prim)} {a : Nat} {o o' : HObj Prim} (ho : os[a]? = some o) (hf : ∀ v, o = .mapOf v ↔ o' = .mapOf v) (i : Nat) :
    fenced (lset os a o') i = fenced os i := by
  refine bool_ext ?_
  rw [fenced_iff, fenced_iff]
  constructor <;> rintro ⟨j, lo, hj, h⟩ <;> refine ⟨j, lo, ?_, h⟩ <;> by_cases e : j = a
  · subst e; rw [lset_self _ _ _ _ ho] at hj; cases hj; rw [ho, (hf _).mpr rfl]
  · exact (lset_getElem?_ne _ _ _ _ e).symm.trans hj
  · subst e; rw [ho] at hj; cases hj; rw [lset_self _ _ _ _ ho, (hf _).mp rfl]
  · exact (lset_getElem?_ne _ _ _ _ e).trans hj

/-- The memory only grew. -/
structure Low (a b : HH) : Prop where
  prx : ∀ (i : Nat) (r : PR Prim), a.prx[i]? = some r → ∃ l, b.prx[i]? = some { r with sources := r.sources ++ l }
  objs : a.objs.length ≤ b.objs.length
  nsrc : a.nsrc ≤ b.nsrc
  inits : ∀ s, s < a.nsrc → M.initOf b.inits s = M.initOf a.inits s

/-- The memory only grew, and which of its objects a nested evaluation has made is the same. -/
structure Gro (a b : HH) : Prop extends Low a b where
  own : ∀ i, i < a.objs.length → fenced b.objs i = fenced a.objs i

/-- The objects with an address below `n` are the same. -/
def Same (n : Nat) (a b : HH) : Prop := ∀ i, i < n → b.objs[i]? = a.objs[i]?

/-- Every object that the evaluation which started with `n` objects did not make itself is the same. -/
def Keep (n : Nat) (a b : HH) : Prop := ∀ i, i < a.objs.length → Own n a i = false → b.objs[i]? = a.objs[i]?

/-- The numbers of all sources that the memory names are in use. -/
structure Neat (h : HH) : Prop where
  keys : ∀ p ∈ h.inits, p.1 < h.nsrc
  srcs : ∀ (i : Nat) (r : PR Prim), h.prx[i]? = some r → r.version < h.nsrc ∧ ∀ q ∈ r.sources, q.2 < h.nsrc

theorem Low.refl (h : HH) : Low h h := ⟨fun _ r hr => ⟨[], by simpa using hr⟩, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩
theorem Gro.refl (h : HH) : Gro h h := ⟨.refl h, fun _ _ => rfl⟩

theorem Low.trans {a b c : HH} (h : Low a b) (k : Low b c) : Low a c := by
  refine ⟨fun i r hr => ?_, Nat.le_trans h.objs k.objs, Nat.le_trans h.nsrc k.nsrc, fun s hs => ?_⟩
  · obtain ⟨l, h1⟩ := h.prx i r hr
    obtain ⟨l', h2⟩ := k.prx i _ h1
    exact ⟨l ++ l', by simpa using h2⟩
  · rw [k.inits s (Nat.lt_of_lt_of_le hs h.nsrc), h.inits s hs]

theorem Gro.trans {a b c : HH} (h : Gro a b) (k : Gro b c) : Gro a c :=
  ⟨h.toLow.trans k.toLow, fun i hi => (k.own i (Nat.lt_of_lt_of_le hi h.objs)).trans (h.own i hi)⟩

theorem Same.refl (n : Nat) (h : HH) : Same n h h := fun _ _ => rfl
theorem Same.trans {n : Nat} {a b c : HH} (h : Same n a b) (k : Same n b c) : Same n a c := fun i hi => (k i hi).trans (h i hi)
theorem Same.mono {n m : Nat} {a b : HH} (h : Same m a b) (hn : n ≤ m) : Same n a b := fun i hi => h i (Nat.lt_of_lt_of_le hi hn)

theorem Gro.own_eq {a b : HH} (h : Gro a b) {n i : Nat} (hi : i < a.objs.length) : Own n b i = Own n a i := by unfold Own; rw [h.own i hi]

theorem Keep.refl (n : Nat) (h : HH) : Keep n h h := fun _ _ _ => rfl
theorem Keep.trans {n : Nat} {a b c : HH} (h : Keep n a b) (l : Gro a b) (k : Keep n b c) : Keep n a c := fun i hi ho =>
  (k i (Nat.lt_of_lt_of_le hi l.objs) ((l.own_eq hi).trans ho)).trans (h i hi ho)
theorem Keep.same {n : Nat} {a b : HH} (h : Keep n a b) (hn : n ≤ a.objs.length) : Same n a b := fun i hi =>
  h i (Nat.lt_of_lt_of_le hi hn) (by simp only [Own, Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact .inl (Nat.not_le.mpr hi))
theorem Same.keep {n : Nat} {a b : HH} (h : Same a.objs.length a b) : Keep n a b := fun i hi _ => h i hi

/-- What an operation does to the memory. -/
def Up (ro : Bool) (n : Nat) (a b : HH) : Prop := Gro a b ∧ Neat b ∧ (ro = true → Keep n a b)

theorem Up.refl {ro : Bool} {n : Nat} {h : HH} (hh : Neat h) : Up ro n h h := ⟨.refl h, hh, fun _ => .refl n h⟩
theorem Up.trans {ro : Bool} {n : Nat} {a b c : HH} (h : Up ro n a b) (k : Up ro n b c) : Up ro n a c :=
  ⟨h.1.trans k.1, k.2.1, fun e => (h.2.2 e).trans h.1 (k.2.2 e)⟩

/-! ## The operations of the runtime -/

/-- The program writes no source. -/
def NoSet {α : Type} : Prg (SV Prim) α → Prop
  | .ret _ => True
  | .get _ k => ∀ v, NoSet (k v)
  | .peek _ k => ∀ v, NoSet (k v)
  | .set _ _ _ => False

theorem NoSet.bind {α β : Type} {f : α → Prg (SV Prim) β} (hf : ∀ a, NoSet (f a)) : ∀ {p : Prg (SV Prim) α}, NoSet p → NoSet (p.bind f)
  | .ret a, _ => hf a
  | .get _ _, h => fun v => NoSet.bind hf (h v)
  | .peek _ _, h => fun v => NoSet.bind hf (h v)
  | .set _ _ _, h => h.elim

/-- What follows an operation in a sequence. -/
def rest {α β : Type} (f : α → MM β) : Res Prim α → Prg (SV Prim) (Res Prim β)
  | .ok a h => f a h
  | .err e h => .ret (.err e h)

theorem bind_rest {α β : Type} (m : MM α) (f : α → MM β) (h : HH) : M.bind m f h = (m h).bind (rest f) := by
  unfold M.bind; congr 1; funext r; cases r <;> rfl

/-- From the memory `h` the memory only grows, whatever values the sources have; with `ro` nothing is written, and only objects that the
    evaluation made itself change. -/
def UA (ro : Bool) (n : Nat) (h : HH) {α : Type} (m : MM α) : Prop := (m h).All (fun r => Up ro n h r.mem) ∧ (ro = true → NoSet (m h))

/-- The same from every memory. -/
def U (ro : Bool) (n : Nat) {α : Type} (m : MM α) : Prop := ∀ h, Neat h → n ≤ h.objs.length → (m h).All (fun r => Up ro n h r.mem) ∧ (ro = true → NoSet (m h))

namespace U
variable {ro : Bool} {n : Nat} {α β : Type}

theorem pure (a : α) : U ro n (M.pure a) := fun _ hh _ => ⟨.refl hh, fun _ => trivial⟩
theorem pure' (a : α) : U ro n (Pure.pure a) := pure a
theorem throw (e : Err) : U ro n (M.throw e : MM α) := fun _ hh _ => ⟨.refl hh, fun _ => trivial⟩

theorem bind {m : MM α} {f : α → MM β} (hf : ∀ a, U ro n (f a)) (hm : U ro n m) : U ro n (M.bind m f) := by
  intro h hh hn
  obtain ⟨h1, h2⟩ := hm h hh hn
  rw [bind_rest]
  constructor
  · refine Prg.All.bind (Q := fun r => Up ro n h r.mem) ?_ _ h1
    intro r hr
    cases r with
    | ok a h' => exact Prg.All.imp (fun r k => hr.trans k) _ (hf a h' hr.2.1 (Nat.le_trans hn hr.1.objs)).1
    | err e h' => exact hr
  · intro e
    -- the rest writes nothing either, from every memory that the first part leaves
    have : ∀ p : Prg (SV Prim) (Res Prim α), p.All (fun r => Up ro n h r.mem) → NoSet p → NoSet (p.bind (rest f)) := by
      intro p
      induction p with
      | ret r =>
        intro hr _
        cases r with
        | ok a h' => exact (hf a h' hr.2.1 (Nat.le_trans hn hr.1.objs)).2 e
        | err e h' => trivial
      | get s k ih => exact fun h1 h2 v => ih v (h1 v) (h2 v)
      | peek s k ih => exact fun h1 h2 v => ih v (h1 v) (h2 v)
      | set s v k ih => exact fun _ h2 => h2.elim
    exact this _ h1 (h2 e)

theorem bind' {m : MM α} {f : α → MM β} (hf : ∀ a, U ro n (f a)) (hm : U ro n m) : U ro n (m >>= f) := bind hf hm

theorem app {m : MM α} (hm : U ro n m) {h : HH} (hh : Neat h) (hn : n ≤ h.objs.length) :
    (m h).All (fun r => Up ro n h r.mem) ∧ (ro = true → NoSet (m h)) := hm h hh hn

theorem getH : U ro n (M.getH : MM HH) := fun _ hh _ => ⟨.refl hh, fun _ => trivial⟩

theorem getS (s : Nat) : U ro n (M.getS s : MM (SV Prim)) := by
  intro h hh _; unfold M.getS; split
  · exact ⟨fun _ => .refl hh, fun _ _ => trivial⟩
  · exact ⟨fun _ => .refl hh, fun _ _ => trivial⟩

theorem peekS (s : Nat) : U ro n (M.peekS s : MM (SV Prim)) := fun _ hh _ => ⟨fun _ => .refl hh, fun _ _ => trivial⟩

/-- An operation that writes one source at most. -/
theorem wr {m : MM Unit} (hm : ∀ h, (m h).All fun r => r.mem = h) : U false n m := fun h hh _ =>
  ⟨Prg.All.imp (fun r e => by rw [e]; exact .refl hh) _ (hm h), fun e => by cases e⟩

theorem setS (s : Nat) (v : SV Prim) : U false n (M.setS s v : MM Unit) := wr fun h cur => by dsimp only; split <;> rfl
theorem setSrc (s : Nat) (v : SV Prim) : U false n (Pkg04State05.setSrc E0.O s v : MM Unit) := wr fun h cur => by dsimp only; split <;> rfl

theorem check (s : Nat) : U ro n (checkMutation s : MM Unit) := by
  intro h hh _
  unfold checkMutation
  split
  · exact ⟨.refl hh, fun _ => trivial⟩
  · split
    · exact ⟨.refl hh, fun _ => trivial⟩
    · split
      · exact ⟨.refl hh, fun _ => trivial⟩
      · exact ⟨.refl hh, fun _ => trivial⟩

end U

theorem initOf_append {l : List (Nat × SV Prim)} {s : Nat} {k : Nat} {v : SV Prim} (h : s ≠ k) : M.initOf (l ++ [(k, v)]) s = M.initOf l s := by
  induction l with
  | nil => simp [M.initOf, Ne.symm h]
  | cons a l ih => obtain ⟨a, b⟩ := a; simp only [List.cons_append, M.initOf, ih]

theorem initOf_last {l : List (Nat × SV Prim)} {k : Nat} {v : SV Prim} (h : ∀ p ∈ l, p.1 < k) : M.initOf (l ++ [(k, v)]) k = v := by
  induction l with
  | nil => simp [M.initOf]
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    have := h _ List.mem_cons_self
    have hne : a ≠ k := by simp only at this; omega
    simp only [List.cons_append, M.initOf, hne, ite_false]
    exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- The memory after CreateSource. -/
theorem up_newSrc {ro : Bool} {n : Nat} {h : HH} (hh : Neat h) (own : Bool) (v : SV Prim) :
    Up ro n h { h with nsrc := h.nsrc + 1, owned := if own then h.owned ++ [h.nsrc] else h.owned, inits := h.inits ++ [(h.nsrc, v)] } :=
  ⟨⟨⟨fun _ r hr => ⟨[], by simpa using hr⟩, Nat.le_refl _, Nat.le_succ _, fun s hs => initOf_append (Nat.ne_of_lt hs)⟩, fun _ _ => rfl⟩,
   ⟨fun p hp => (List.mem_append.mp hp).elim (fun h => Nat.lt_succ_of_lt (hh.keys p h)) fun h => by rw [List.mem_singleton.mp h]; exact Nat.lt_succ_self _,
    fun i r hr => ⟨Nat.lt_succ_of_lt (hh.srcs i r hr).1, fun q hq => Nat.lt_succ_of_lt ((hh.srcs i r hr).2 q hq)⟩⟩, fun _ => .refl n _⟩

/-- A new property source in a record. -/
theorem up_addSource {ro : Bool} {n : Nat} {h : HH} (hh : Neat h) {i : Nat} {r : PR Prim} (hr : h.prx[i]? = some r) (k : PKey) {s : Nat} (hs : s < h.nsrc) :
    Up ro n h { h with prx := lset h.prx i { r with sources := r.sources ++ [(k, s)] } } := by
  refine ⟨⟨⟨fun j q hq => ?_, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩, fun _ _ => rfl⟩, ⟨hh.keys, fun j q hq => ?_⟩, fun _ => .refl n _⟩
  · by_cases hj : j = i
    · subst hj; rw [hr] at hq; cases hq; exact ⟨[(k, s)], lset_self _ _ _ _ hr⟩
    · exact ⟨[], by rw [show (lset h.prx i _)[j]? = h.prx[j]? from lset_getElem?_ne _ _ _ _ hj]; simpa using hq⟩
  · by_cases hj : j = i
    · subst hj
      rw [show (lset h.prx j _)[j]? = _ from lset_self _ _ _ _ hr] at hq; cases hq
      exact ⟨(hh.srcs j r hr).1, fun q hq => (List.mem_append.mp hq).elim ((hh.srcs j r hr).2 q) fun h => by rw [List.mem_singleton.mp h]; exact hs⟩
    · rw [show (lset h.prx i _)[j]? = h.prx[j]? from lset_getElem?_ne _ _ _ _ hj] at hq; exact hh.srcs j q hq

/-- New objects at the end, and a new proxy at the end. -/
theorem up_push {ro : Bool} {n : Nat} {h : HH} (hh : Neat h) (o : List (HObj Prim)) (ho : ∀ lo, HObj.mapOf (.ext lo) ∈ o → h.objs.length ≤ lo) : Up ro n h { h with objs := h.objs ++ o } :=
  ⟨⟨⟨fun _ r hr => ⟨[], by simpa using hr⟩, by simp, Nat.le_refl _, fun _ _ => rfl⟩, fun _ hi => fenced_push ho hi⟩,
   ⟨hh.keys, hh.srcs⟩, fun _ i hi _ => List.getElem?_append_left hi⟩

theorem up_proxy {ro : Bool} {n : Nat} {h : HH} (hh : Neat h) (r : PR Prim) (hv : r.version < h.nsrc) (hs : ∀ q ∈ r.sources, q.2 < h.nsrc) :
    Up ro n h { h with prx := h.prx ++ [r] } := by
  refine ⟨⟨⟨fun i q hq => ⟨[], by rw [show (h.prx ++ [r])[i]? = h.prx[i]? from List.getElem?_append_left (lt_of_getElem?_some hq)]; simpa using hq⟩,
    Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩, fun _ _ => rfl⟩, ⟨hh.keys, fun i q hq => ?_⟩, fun _ => .refl n _⟩
  simp only [List.getElem?_append] at hq
  split at hq
  · exact hh.srcs i q hq
  · have := lt_of_getElem?_some hq
    have e : i - h.prx.length = 0 := by simp at this; omega
    rw [e] at hq; cases hq; exact ⟨hv, hs⟩

/-- A change of one object that is no fence. -/
theorem up_obj {ro : Bool} {n : Nat} {h : HH} (hh : Neat h) {a : Nat} {o o' : HObj Prim} (ho : h.objs[a]? = some o) (hf : ∀ v, o = .mapOf v ↔ o' = .mapOf v)
    (hn : ro = true → Own n h a = true) : Up ro n h { h with objs := lset h.objs a o' } := by
  have hl : ∀ (l : List (HObj Prim)) i, (lset l i o').length = l.length := by
    intro l; induction l with
    | nil => intro i; rfl
    | cons b l ih => intro i; cases i <;> simp [lset, ih]
  refine ⟨⟨⟨fun _ r hr => ⟨[], by simpa using hr⟩, by simp [hl], Nat.le_refl _, fun _ _ => rfl⟩, fun i _ => fenced_set ho hf i⟩, ⟨hh.keys, hh.srcs⟩, fun e i hi hw => ?_⟩
  exact lset_getElem?_ne _ _ _ _ (by rintro rfl; rw [hn e] at hw; cases hw)

/-- The end of a run, or a change of what is no part of the heap. -/
theorem up_flags {ro : Bool} {n : Nat} {h h' : HH} (hh : Neat h) (h1 : h'.prx = h.prx) (h2 : h'.objs = h.objs) (h3 : h'.nsrc = h.nsrc) (h4 : h'.inits = h.inits) :
    Up ro n h h' := by
  refine ⟨⟨⟨fun _ r hr => ⟨[], by rw [h1]; simpa using hr⟩, by rw [h2]; exact Nat.le_refl _, by rw [h3]; exact Nat.le_refl _, fun _ _ => by rw [h4]⟩, fun _ _ => by rw [h2]⟩,
    ⟨by rw [h3, h4]; exact hh.keys, by rw [h1, h3]; exact hh.srcs⟩, fun _ i _ _ => by rw [h2]⟩

namespace U
variable {ro : Bool} {n : Nat} {α β : Type}

theorem newSrc (v : SV Prim) (own : Bool) : U ro n (M.newSrc v own : MM Nat) := fun _ hh _ => ⟨up_newSrc hh own v, fun _ => trivial⟩

theorem createProp (i : Nat) (k : PKey) (v : SV Prim) : U ro n (StateExt.createProp i k v : MM Nat) := by
  intro h hh hn
  unfold StateExt.createProp
  simp only [M.bind, M.newSrc, Prg.bind, addSource_eq, M.pure, Prg.All, addSrcH, prxAt]
  have h1 := fun own => up_newSrc (ro := ro) (n := n) hh own v
  split
  · rename_i r hr
    exact ⟨(h1 _).trans (up_addSource (h1 _).2.1 hr k (Nat.lt_succ_self _)), fun _ => trivial⟩
  · exact ⟨h1 _, fun _ => trivial⟩

theorem proxifyO (own : Bool) (v : XV) : U ro n (StateExt.proxifyO E0 own v : MM XV) := by
  intro h hh hn
  unfold StateExt.proxifyO
  split
  · exact pure _ h hh hn
  · split
    · simp only [mkProxyO, M.bind_eq, M.pure_eq, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All, Bool.false_eq_true, ite_false]
      have h1 := up_newSrc (ro := ro) (n := n) hh own (.ver 0)
      exact ⟨h1.trans (up_proxy h1.2.1 _ (Nat.lt_succ_self _) (by simp)), fun _ => trivial⟩
    · simp only [mkProxyO, M.bind_eq, M.pure_eq, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All, ite_true]
      have h1 := up_newSrc (ro := ro) (n := n) hh own (.ver 0)
      have h2 := h1.trans (up_newSrc (ro := ro) (n := n) h1.2.1 own (.js (.prim (E0.O.ofNat (tLen E0 h.objs v)))))
      exact ⟨h2.trans (up_proxy h2.2.1 _ (by simp only; omega) (by simp)), fun _ => trivial⟩
    · exact pure _ h hh hn

theorem proxify (v : XV) : U ro n (StateExt.proxify E0 v : MM XV) := fun h hh hn => proxifyO _ v h hh hn

theorem allocObj (o : HObj Prim) (ho : ∀ lo, o ≠ .mapOf (.ext lo)) : U ro n (StateExt.allocObj o : MM XV) := fun _ hh _ =>
  ⟨up_push hh [o] fun lo hm => absurd (List.mem_singleton.mp hm).symm (ho lo), fun _ => trivial⟩
theorem allocRec (r : Rec) : U ro n (Pkg00Front30.allocRec r : MM Nat) := fun _ hh _ =>
  ⟨up_push hh [r.enc] fun lo hm => (by cases List.mem_singleton.mp hm), fun _ => trivial⟩
theorem warn (c : String) : U ro n (StateExt.warn c : MM Unit) := fun _ hh _ => ⟨up_flags hh rfl rfl rfl rfl, fun _ => trivial⟩

end U

/-- Closes `U` of a composite operation: sequences, branches, the steps, and the hypotheses. -/
syntax "u_auto" : tactic
macro_rules
  | `(tactic| u_auto) => `(tactic| repeat' (first
      | with_reducible exact U.pure _
      | with_reducible exact U.pure' _
      | with_reducible exact U.throw _
      | with_reducible exact U.getH
      | with_reducible exact U.getS _
      | with_reducible exact U.peekS _
      | with_reducible exact U.check _
      | with_reducible exact U.newSrc _ _
      | with_reducible exact U.createProp _ _ _
      | with_reducible exact U.proxify _
      | ((with_reducible refine U.allocObj _ ?_); intro _ e; cases e; done)
      | with_reducible exact U.warn _
      | with_reducible exact U.setS _ _
      | with_reducible solve_by_elim -intro -constructor -exfalso -symm (maxDepth := 2) only [*]
      | (with_reducible apply U.bind; intro _)
      | (with_reducible apply U.bind'; intro _)
      | split))

/-- The same from a memory, after the branches on it. -/
syntax "u_here" : tactic
macro_rules
  | `(tactic| u_here) => `(tactic| repeat' (first
      | (refine U.app ?_ ‹Neat _› ‹_ ≤ _›; u_auto; done)
      | split))

section ops
variable {ro : Bool} {n : Nat}

/-- The value of a property of these programs: there is no getter, and prototypes have no properties (`T0`). -/
def descV : Option (Desc Prim) → XV
  | some (.data v _ _ _) => v
  | _ => .undef

theorem tInh0 (os : List (HObj Prim)) (t : XV) (k : PKey) : tInh E0 os t k = none := by
  cases t with
  | ho i => simp only [tInh]; split <;> rfl
  | _ => rfl

theorem tGet_eq (t : XV) (k : PKey) (recv : XV) (h : HH) : tGet E0 t k recv h = .ret (.ok (descV (tGop E0 h.objs t k)) h) := by
  unfold tGet
  rw [tInh0]
  cases tGop E0 h.objs t k with
  | none => rfl
  | some d => rcases d with ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩ <;> rfl

theorem u_tGet (t : XV) (k : PKey) (recv : XV) : U ro n (tGet E0 t k recv) := by
  intro h hh hn
  rw [tGet_eq]
  exact ⟨.refl hh, fun _ => trivial⟩

theorem u_initial (born : Nat) (t : XV) (k : PKey) (has : Bool) : U ro n (initial E0 born t k has) := by
  simp only [initial, M.bind_eq, M.pure_eq]
  split
  · exact U.bind (fun x => U.bind (fun _ => .pure _) fun h hh hn => U.proxifyO _ x h hh hn) (u_tGet _ _ _)
  · exact .pure _

theorem u_pget (i : Nat) (k : PKey) : U ro n (pget E0 i k) := by
  intro h hh hn
  simp only [pget]
  have := u_initial (ro := ro) (n := n); have := u_tGet (ro := ro) (n := n)
  u_here

theorem u_phas (i : Nat) (k : PKey) : U ro n (phas E0 i k) := by
  intro h hh hn
  simp only [phas]
  have := u_initial (ro := ro) (n := n)
  split
  · exact U.pure _ h hh hn
  · refine U.app (U.bind (fun has => ?_) ?_) hh hn
    · intro h' hh' hn'
      dsimp only
      u_here
    · u_auto

theorem u_pgop (i : Nat) (k : PKey) : U ro n (pgop E0 i k) := by
  have := u_phas (ro := ro) (n := n) i k
  unfold pgop
  simp only [M.bind_eq]
  u_auto

theorem u_presentKeys (r : PR Prim) (h0 : HH) : ∀ ks, U ro n (presentKeys r h0 ks : MM (List PKey))
  | [] => .pure' _
  | k :: ks => by
    have := u_presentKeys r h0 ks
    simp only [presentKeys]
    u_auto

theorem u_addedKeys (h0 : HH) (t : XV) : ∀ l, U ro n (addedKeys E0 h0 t l)
  | [] => .pure' _
  | (k, s) :: l => by
    have := u_addedKeys h0 t l
    simp only [addedKeys]
    u_auto

theorem u_pownKeys (i : Nat) : U ro n (pownKeys E0 i) := by
  intro h hh hn
  simp only [pownKeys]
  have := u_presentKeys (ro := ro) (n := n); have := u_addedKeys (ro := ro) (n := n)
  split
  · exact U.pure _ h hh hn
  · refine U.app ?_ hh hn
    u_auto

theorem u_vGet (v : XV) (k : PKey) : U ro n (vGet E0 v k) := by
  have := u_pget (ro := ro) (n := n); have := u_tGet (ro := ro) (n := n)
  unfold vGet
  u_auto

theorem u_vHas (v : XV) (k : PKey) : U ro n (vHas E0 v k) := by
  intro h hh hn
  have := u_phas (ro := ro) (n := n)
  simp only [vHas]
  u_here

theorem u_vOwnKeys (v : XV) : U ro n (vOwnKeys E0 v) := by
  intro h hh hn
  have := u_pownKeys (ro := ro) (n := n)
  simp only [vOwnKeys]
  u_here

theorem u_vGop (v : XV) (k : PKey) : U ro n (vGop E0 v k) := by
  intro h hh hn
  have := u_pgop (ro := ro) (n := n)
  simp only [vGop]
  u_here

theorem u_vKeys_go (v : XV) : ∀ ks, U ro n (vKeys.go E0 v ks)
  | [] => .pure' _
  | k :: ks => by
    have := u_vGop (ro := ro) (n := n) v; have := u_vKeys_go v ks
    simp only [vKeys.go]
    u_auto

theorem u_vKeys (v : XV) : U ro n (vKeys E0 v) := by
  have := u_vOwnKeys (ro := ro) (n := n) v; have := u_vKeys_go (ro := ro) (n := n) v
  unfold vKeys
  u_auto

theorem u_getVar (s : Nat) : U ro n (getVar s : MM XV) := by
  unfold getVar
  u_auto

/-! ### Snapshots -/

theorem u_cloneIdx (rc : XV → CSt Prim → MM (XV × CSt Prim)) (hrc : ∀ x st, U ro n (rc x st)) (v : XV) : ∀ ns acc st, U ro n (cloneIdx E0 rc v ns acc st)
  | [], _, _ => .pure' _
  | m :: ns, acc, st => by
    have := u_vHas (ro := ro) (n := n) v; have := u_vGet (ro := ro) (n := n) v; have := u_cloneIdx rc hrc v ns
    simp only [cloneIdx]
    u_auto

theorem u_cloneKeys (rc : XV → CSt Prim → MM (XV × CSt Prim)) (hrc : ∀ x st, U ro n (rc x st)) (v : XV) : ∀ ks acc st, U ro n (cloneKeys E0 rc v ks acc st)
  | [], _, _ => .pure' _
  | k :: ks, acc, st => by
    have := u_vGet (ro := ro) (n := n) v; have := u_cloneKeys rc hrc v ks
    simp only [cloneKeys]
    u_auto

/-- A new object `i`, and what is done with it: the evaluation made it itself, so it can be filled. -/
theorem u_new {β γ : Type} (o : HObj Prim) (ho : ∀ lo, o ≠ .mapOf (.ext lo)) {m : XV → MM β} {g : XV → β → MM γ} (hm : ∀ c, U ro n (m c))
    (hg : ∀ i r h, Neat h → Own n h i = true → UA ro n h (g (.ho i) r)) : U ro n (M.bind (StateExt.allocObj o) fun c => M.bind (m c) (g c)) := by
  intro h hh hn
  have h1 := up_push (ro := ro) (n := n) hh [o] fun lo hm => absurd (List.mem_singleton.mp hm).symm (ho lo)
  have hw : Own n { h with objs := h.objs ++ [o] } h.objs.length = true := by
    simp only [Own, fenced_new ho, Bool.and_eq_true, decide_eq_true_eq, Bool.not_false, and_true]; exact hn
  have hl : h.objs.length < (h.objs ++ [o]).length := by simp
  obtain ⟨h2, h3⟩ := hm (.ho h.objs.length) _ h1.2.1 (Nat.le_trans hn h1.1.objs)
  show UA ro n h (fun _ => M.bind (m (.ho h.objs.length)) (g (.ho h.objs.length)) { h with objs := h.objs ++ [o] })
  unfold UA
  rw [bind_rest]
  have key : ∀ p : Prg (SV Prim) (Res Prim β), p.All (fun r => Up ro n { h with objs := h.objs ++ [o] } r.mem) →
      ((p.bind (rest (g (.ho h.objs.length)))).All fun r => Up ro n h r.mem) ∧ (NoSet p → ro = true → NoSet (p.bind (rest (g (.ho h.objs.length))))) := by
    intro p
    induction p with
    | ret r =>
      intro hr
      cases r with
      | ok a h' =>
        obtain ⟨a1, a2⟩ := hg h.objs.length a h' hr.2.1 ((hr.1.own_eq hl).trans hw)
        exact ⟨Prg.All.imp (fun r k => (h1.trans hr).trans k) _ a1, fun _ => a2⟩
      | err e h' => exact ⟨h1.trans hr, fun _ _ => trivial⟩
    | get s k ih => exact fun h1 => ⟨fun v => (ih v (h1 v)).1, fun h2 e v => (ih v (h1 v)).2 (h2 v) e⟩
    | peek s k ih => exact fun h1 => ⟨fun v => (ih v (h1 v)).1, fun h2 e v => (ih v (h1 v)).2 (h2 v) e⟩
    | set s v k ih => exact fun h1 => ⟨(ih h1).1, fun h2 => h2.elim⟩
  exact ⟨(key _ h2).1, fun e => (key _ h2).2 (h3 e) e⟩

theorem prg_assoc {α β γ : Type} {f : α → Prg (SV Prim) β} {g : β → Prg (SV Prim) γ} : ∀ p : Prg (SV Prim) α, (p.bind f).bind g = p.bind fun a => (f a).bind g
  | .ret _ => rfl
  | .get _ k => by simp only [Prg.bind, prg_assoc (k _)]
  | .peek _ k => by simp only [Prg.bind, prg_assoc (k _)]
  | .set _ _ k => by simp only [Prg.bind, prg_assoc k]

theorem bind_assoc {α β γ : Type} (m : MM α) (f : α → MM β) (g : β → MM γ) : M.bind (M.bind m f) g = M.bind m fun a => M.bind (f a) g := by
  funext h
  rw [bind_rest, bind_rest, bind_rest, prg_assoc]
  congr 1; funext r
  cases r with
  | ok a h' => exact (bind_rest _ _ _).symm
  | err e h' => rfl

/-- The same with two steps in between. -/
theorem u_new2 {β β' γ : Type} (o : HObj Prim) (ho : ∀ lo, o ≠ .mapOf (.ext lo)) {m : XV → MM β} {m' : XV → β → MM β'} {g : XV → β' → MM γ} (hm : ∀ c, U ro n (m c))
    (hm' : ∀ c r, U ro n (m' c r)) (hg : ∀ i r h, Neat h → Own n h i = true → UA ro n h (g (.ho i) r)) :
    U ro n (M.bind (StateExt.allocObj o) fun c => M.bind (m c) fun r => M.bind (m' c r) (g c)) := by
  simp only [← bind_assoc]
  exact u_new o ho (fun c => .bind (hm' c) (hm c)) hg

theorem u_fillObj {i : Nat} {h : HH} (hh : Neat h) (hi : Own n h i = true) (ps : List (PKey × XV)) : UA ro n h (fillObj i ps : MM Unit) := by
  refine ⟨?_, fun _ => trivial⟩
  simp only [fillObj, Prg.All, Res.mem]
  split
  · rename_i o ho
    exact up_obj hh ho (fun v => by cases o <;> simp [HObj.fill]) fun _ => hi
  · exact up_flags hh rfl rfl rfl rfl

theorem u_clone : ∀ (fuel : Nat) (v orig : XV) (st : CSt Prim), U ro n (clone E0 fuel v orig st)
  | 0, _, _, _ => .pure' _
  | fuel + 1, v, orig, (cl, unc) => by
    intro h hh hn
    have hrc : ∀ x st, U ro n (clone E0 fuel x .undef st) := fun x st => u_clone fuel x .undef st
    have := u_cloneIdx _ hrc; have := u_cloneKeys _ hrc; have := u_vGet (ro := ro) (n := n)
    have := u_vKeys (ro := ro) (n := n); have := fun x => u_clone fuel x v (cl, unc)
    have hfill : ∀ (c : XV) (r : List (PKey × XV) × CSt Prim) i h, Neat h → Own n h i = true →
        UA ro n h (M.bind (fillObj (hoIdx (.ho i : XV)) r.1) fun _ => M.pure (c, r.2)) := fun c r i h hh hi => u_fillObj hh hi r.1
    have hmap : ∀ h, vKind E0 h v = some .map → ∀ lo, HObj.mapOf v ≠ .mapOf (.ext lo) := fun h hk lo e => by cases e; cases hk
    have hfn : ∀ f t a, U ro n (E0.fns f t a) := fun _ _ _ => .pure _
    simp only [clone, M.bind_eq, M.pure_eq]
    repeat' (first
      | (refine U.app ?_ ‹Neat _› ‹_ ≤ _›
         first
           | (u_auto; done)
           | (exact U.bind (fun _ => .pure _) (U.allocObj _ (hmap _ ‹_›)))
           | (refine u_new _ (by intro _ e; cases e) (fun _ => by u_auto) fun i r h hh hi => hfill _ r i h hh hi; done)
           | (refine u_new2 _ (by intro _ e; cases e) (fun _ => by u_auto) (fun _ _ => by u_auto) fun i r h hh hi => hfill _ r i h hh hi; done)
           | (refine U.bind (fun l => u_new _ (by intro _ e; cases e) (fun _ => by u_auto) fun i r h hh hi => hfill _ r i h hh hi) (by u_auto); done))
      | split)

theorem u_snapshot (fuel : Nat) (w : Bool) (v : XV) : U ro n (snapshot E0 fuel w v) := by
  have := u_clone (ro := ro) (n := n)
  unfold snapshot
  u_auto

/-! ### Changes of objects, and writes of state -/

theorem u_setEls {a : Nat} {h : HH} (hh : Neat h) (ha : ro = true → Own n h a = true) (f : List (PKey × XV) → List (PKey × XV)) : UA ro n h (setEls a f : MM Unit) := by
  unfold UA setEls
  split
  · rename_i r hr
    refine ⟨?_, fun _ => trivial⟩
    simp only [recAt, Option.bind_eq_some_iff] at hr
    obtain ⟨o, ho, hd⟩ := hr
    exact up_obj hh ho (fun v => ⟨fun e => (by subst e; cases hd), fun e => (by cases e)⟩) ha
  · exact ⟨.refl hh, fun _ => trivial⟩

theorem ordSet_map {o : HObj Prim} {k : PKey} {v w : XV} : o = .mapOf w ↔ ordSet E0 o k v = .mapOf w := by
  cases o <;> simp only [ordSet]
  split
  · split <;> simp
  · simp

theorem ordDel_map {o : HObj Prim} {k : PKey} {w : XV} : o = .mapOf w ↔ ordDel o k = .mapOf w := by
  cases o <;> simp only [ordDel]
  split <;> simp

theorem u_objSet {i : Nat} {h : HH} (hh : Neat h) (hi : ro = true → Own n h i = true) (k : PKey) (v : XV) : UA ro n h (objSet E0 i k v) := by
  unfold UA objSet
  split
  · rename_i o ho
    exact ⟨up_obj hh ho (fun w => ordSet_map) hi, fun _ => trivial⟩
  · exact ⟨.refl hh, fun _ => trivial⟩

theorem u_objDel {i : Nat} {h : HH} (hh : Neat h) (hi : ro = true → Own n h i = true) (k : PKey) : UA ro n h (objDel i k : MM Unit) := by
  unfold UA objDel
  split
  · rename_i o ho
    exact ⟨up_obj hh ho (fun w => ordDel_map) hi, fun _ => trivial⟩
  · exact ⟨.refl hh, fun _ => trivial⟩

/-- The steps of the runtime, for the operations of `Pkg04State06Ops.lean`. -/
theorem prm0 : Prm E0 (fun {α : Type} h (p : Prg (SV Prim) (Res Prim α)) => Neat h → p.All (fun r => Up false 0 h r.mem)) := by
  have hh : ∀ {α : Type} {m : MM α}, U false 0 m → Ev (fun {α : Type} h (p : Prg (SV Prim) (Res Prim α)) => Neat h → p.All (fun r => Up false 0 h r.mem)) m :=
    fun hm h hh => (hm h hh (Nat.zero_le _)).1
  have back : ∀ {α : Type} {m : MM α}, Ev (fun {α : Type} h (p : Prg (SV Prim) (Res Prim α)) => Neat h → p.All (fun r => Up false 0 h r.mem)) m → U false 0 m :=
    fun hm h hh _ => ⟨hm h hh, fun e => by cases e⟩
  exact ⟨fun a => hh (.pure a), hh (.throw _), hh (.throw _), fun hf hm => hh (.bind (fun a => back (hf a)) (back hm)), hh .getH, fun s => hh (.getS s), fun s => hh (.peekS s),
    fun s v => hh (.setS s v), fun s v => hh (.setSrc s v), fun i k v => hh (.createProp i k v), fun s => hh (.check s), fun v => hh (.proxify v),
    fun b v h hn => (U.proxifyO _ v h hn (Nat.zero_le _)).1, fun v h hn => (U.newSrc v _ h hn (Nat.zero_le _)).1, fun i k v => hh fun _ h _ => u_objSet h (by simp) k v, fun i k => hh fun _ h _ => u_objDel h (by simp) k,
    fun _ _ _ => hh (.pure _), fun _ => hh (.pure _)⟩

theorem u_rw {α : Type} {m : MM α} (hm : Ev (fun {α : Type} h (p : Prg (SV Prim) (Res Prim α)) => Neat h → p.All (fun r => Up false 0 h r.mem)) m) : U false n m := fun h hh _ =>
  ⟨Prg.All.imp (fun _ k => ⟨k.1, k.2.1, fun e => by cases e⟩) _ (hm h hh), fun e => by cases e⟩

theorem u_setVarX (s : Nat) (raw : Bool) (v : XV) : U false n (setVarX E0 s raw v) := u_rw (prm0.setVarX s raw v)
theorem u_stateVar (raw : Bool) (v : XV) : U false n (stateVar E0 raw v) := u_rw (prm0.stateVar raw v)
theorem u_pdelete (i : Nat) (k : PKey) : U false n (pdelete E0 i k) := u_rw (prm0.pdelete i k)
theorem u_proxySetX (i : Nat) (k : PKey) (v : XV) : U false n (proxySetX E0 i k v) := u_rw (prm0.setVal (.prx i) k v)

end ops

end SvelteReactivity.Pkg00Front30
