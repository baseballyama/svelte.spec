/-
  Annex D.6 (SvelteRender), package 09-control-flow-10: the requirements of sec-if-block-runtime,
  sec-key-block-runtime and sec-each-block-runtime about content that is removed, kept while its outros run,
  and selected again. They are about every block of the content of every reachable state (`Reach`), for every
  template and every flush.

  `Flushed W vars l s s'`: `s` is a block of the content of `W`, and `s'` the same block, shown, after the flush that
  gives the variables the values `vars`. If the block is nested, the units around it are kept or selected again by
  this flush; if one of them is removed, its content does not change (sec-outros).
-/
import SvelteRender.Pkg09ControlFlow10Flush

set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg09ControlFlow10

open MotionU (UDir schedulesIntro)
open Pkg09ControlFlow05 (JV toBool sameValueZero)

/-! ## The content is an instance of the fragment of its clause -/

mutual
/-- The content is an instance of the template (sec-instantiatefragment). -/
def Inst : N → T → Prop
  | .nil, .nil => True
  | .text _ e _ n, .text e' t => e = e' ∧ Inst n t
  | .el _ id dirs a n, .el id' dirs' ta tn => id = id' ∧ dirs = dirs' ∧ Inst a ta ∧ Inst n tn
  | .slot _ k body _ us n, .slot k' body' t => k = k' ∧ body = body' ∧ InstU us body ∧ Inst n t
  | _, _ => False
/-- Every unit of a block is an instance of the fragment for its key (`Key.body`). -/
def InstU : N → (Nat → T) → Prop
  | .nil, _ => True
  | .unit key _ a n, body => Inst a (body key.body) ∧ InstU n body
  | _, _ => False
end

theorem instU_ofUnits (body : Nat → T) (l : List U) :
    InstU (ofUnits l) body ↔ ∀ u ∈ l, Inst u.2.2 (body u.1.body) := by
  induction l with
  | nil => simp [ofUnits, InstU]
  | cons u l ih => simp [ofUnits, InstU, ih]

theorem instU_units {body : Nat → T} (n : N) (h : InstU n body) : ∀ u ∈ units n, Inst u.2.2 (body u.1.body) := by
  induction n with
  | nil => simp [units]
  | unit key st a n _ ih =>
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1
    · exact ih h.2 u hu
  | _ => exact h.elim

theorem inst_inst (ie : Bool) (t : T) : ∀ (S : St) (sc : Scope) (inn : Option Bool), Inst (inst ie S sc inn t).2 t := by
  induction t with
  | nil => intro S sc inn; trivial
  | text e n ih => intro S sc inn; exact ⟨rfl, ih _ _ _⟩
  | el id dirs a n iha ihn => intro S sc inn; exact ⟨rfl, rfl, iha _ _ _, ihn _ _ _⟩
  | slot k body n ihb ihn =>
    intro S sc inn
    refine ⟨rfl, rfl, (instU_ofUnits _ _).2 fun u hu => ?_, ihn _ _ _⟩
    obtain ⟨x, _, S0, rfl, _⟩ := (instUnits_unit (f := fun S' w => inst ie S' w.2 (some false) (body w.1.body))
      (fun S' w => inst_post _ _ _ _ _) (k.wants sc) S.next).2.2 u hu
    exact ihb _ _ _ _

theorem upd_inst (n : N) :
    (∀ t, Inst n t → ∀ S sc, Inst (upd S sc n).2 t) ∧
    (∀ body, InstU n body → ∀ S w g, ∀ u ∈ (updUnits S w g n).2, Inst u.2.2 (body u.1.body)) := by
  induction n with
  | nil => exact ⟨fun t h S sc => h, fun _ _ S w g u hu => by simp [updUnits] at hu⟩
  | text m e v n ih =>
    refine ⟨fun t h S sc => ?_, fun _ h => h.elim⟩
    cases t with
    | text e' t => exact ⟨h.1, ih.1 t h.2 S sc⟩
    | _ => exact h.elim
  | el e id dirs a n iha ihn =>
    refine ⟨fun t h S sc => ?_, fun _ h => h.elim⟩
    cases t with
    | el id' dirs' ta tn => exact ⟨h.1, h.2.1, iha.1 ta h.2.2.1 S sc, ihn.1 tn h.2.2.2 _ sc⟩
    | _ => exact h.elim
  | slot b k body sc0 us n ihu ihn =>
    refine ⟨fun t h S sc => ?_, fun _ h => h.elim⟩
    cases t with
    | slot k' body' t =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      rw [upd_slot]
      refine ⟨h1, h2, (instU_ofUnits _ _).2 fun u hu => ?_, ihn.1 t h4 _ sc⟩
      rcases List.mem_append.1 ((arrange_perm _ _ _).mem_iff.1 (mem_sweep.1 hu).1) with hu | hu
      · exact ihu.2 body h3 _ _ _ u hu
      · obtain ⟨x, _, S0, rfl, _⟩ := (instUnits_unit (f := fun S' x => inst true S' x.2 (some true) (body x.1.body))
          (fun S' w => inst_post _ _ _ _ _) _ _).2.2 u hu
        exact inst_inst _ _ _ _ _
    | _ => exact h.elim
  | unit key st a n iha ihn =>
    refine ⟨fun t h => by cases t <;> exact h.elim, fun body h S w g u hu => ?_⟩
    simp only [updUnits] at hu
    split at hu
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact iha.1 _ h.1 _ _
      · exact ihn.2 body h.2 _ _ _ u hu
    · split at hu
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact h.1
        · exact ihn.2 body h.2 _ _ _ u hu
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact h.1
        · exact ihn.2 body h.2 _ _ _ u hu

theorem endN_inst (xs : List (Nat × Nat)) (n : N) :
    (∀ t, Inst n t → Inst (endN xs n).2 t) ∧
    (∀ body, InstU n body → ∀ u ∈ (endUnits xs n).2, Inst u.2.2 (body u.1.body)) := by
  induction n with
  | nil => exact ⟨fun t h => h, fun _ _ u hu => by simp [endUnits] at hu⟩
  | text m e v n ih =>
    refine ⟨fun t h => ?_, fun _ h => h.elim⟩
    cases t with
    | text e' t => exact ⟨h.1, ih.1 t h.2⟩
    | _ => exact h.elim
  | el e id dirs a n iha ihn =>
    refine ⟨fun t h => ?_, fun _ h => h.elim⟩
    cases t with
    | el id' dirs' ta tn => exact ⟨h.1, h.2.1, iha.1 ta h.2.2.1, ihn.1 tn h.2.2.2⟩
    | _ => exact h.elim
  | slot b k body sc0 us n ihu ihn =>
    refine ⟨fun t h => ?_, fun _ h => h.elim⟩
    cases t with
    | slot k' body' t =>
      exact ⟨h.1, h.2.1, (instU_ofUnits _ _).2 fun u hu => ihu.2 body h.2.2.1 u (mem_sweep.1 hu).1, ihn.1 t h.2.2.2⟩
    | _ => exact h.elim
  | unit key st a n iha ihn =>
    refine ⟨fun t h => by cases t <;> exact h.elim, fun body h u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact iha.1 _ h.1
    · exact ihn.2 body h.2 u hu

theorem blocks_inst (n : N) :
    (∀ t, Inst n t → ∀ l0, ∀ s ∈ blocks l0 n, InstU s.2.us s.2.body) ∧
    (∀ body, InstU n body → ∀ l0, ∀ s ∈ blocks l0 n, InstU s.2.us s.2.body) := by
  induction n with
  | nil => simp [blocks]
  | text m e v n ih =>
    refine ⟨fun t h => ?_, fun _ h => h.elim⟩
    cases t with
    | text e' t => exact ih.1 t h.2
    | _ => exact h.elim
  | el e id dirs a n iha ihn =>
    refine ⟨fun t h l0 s hs => ?_, fun _ h => h.elim⟩
    cases t with
    | el id' dirs' ta tn => exact (List.mem_append.1 hs).elim (iha.1 ta h.2.2.1 l0 s) (ihn.1 tn h.2.2.2 l0 s)
    | _ => exact h.elim
  | slot b k body sc0 us n ihu ihn =>
    refine ⟨fun t h l0 s hs => ?_, fun _ h => h.elim⟩
    cases t with
    | slot k' body' t =>
      simp only [blocks, List.mem_cons, List.mem_append] at hs
      rcases hs with rfl | hs | hs
      · exact h.2.2.1
      · exact ihu.2 body h.2.2.1 l0 s hs
      · exact ihn.1 t h.2.2.2 l0 s hs
    | _ => exact h.elim
  | unit key st a n iha ihn =>
    exact ⟨fun t h => by cases t <;> exact h.elim, fun body h l0 s hs =>
      (List.mem_append.1 hs).elim (iha.1 _ h.1 _ s) (ihn.2 body h.2 l0 s)⟩

/-- In every reachable state the content of every unit is an instance of the fragment of its clause. -/
theorem unit_inst {W : World} (h : Reach W) {l : Bool} {s : Blk} (hs : (l, s) ∈ blocks true W.tree) :
    ∀ u ∈ units s.us, Inst u.2.2 (s.body u.1.body) := by
  obtain ⟨P, vars, intro, ops, rfl⟩ := h
  have : ∀ (ops : List Op) (W : World), Inst W.tree P → Inst (run W ops).tree P := by
    intro ops
    induction ops with
    | nil => exact fun W h => h
    | cons op ops ih =>
      intro W h
      refine ih _ ?_
      cases op with
      | flush vars => exact (upd_inst W.tree).1 P h _ _
      | ends xs => exact (endN_inst xs W.tree).1 P h
  exact instU_units _ ((blocks_inst _).1 P (this ops _ (inst_inst _ _ _ _ _)) true _ hs)

/-! ## The statements -/

/-- See the head of the file. -/
structure Flushed (W : World) (vars : Nat → JV) (l : Bool) (s s' : Blk) : Prop where
  reach : Reach W
  before : (l, s) ∈ blocks true W.tree
  after : (true, s') ∈ blocks true (flush W vars).tree
  same : s'.b = s.b

/-- From the state `W` on, the unit with the key `key` and the content `a` of the block `b` waits for its outro `x`:
    whatever operations follow, all nodes of its content are in the document, unless the outro has ended, or after
    some of the operations its block has shown it again (with the same nodes), or the block was destroyed with a
    unit around it. -/
def StaysFor (W : World) (b : Nat) (key : Key) (a : N) (x : Nat × Nat) : Prop :=
  ∀ ops, (∀ i ∈ nodes a, i ∈ ids (run W ops).tree) ∨ .ended x.1 x.2 ∈ news W (run W ops) ∨
    (∃ o1 o2, ops = o1 ++ o2 ∧ Has (Back key (frame a)) (run W o1).tree b) ∨ .gone b ∈ news W (run W ops)

/-- The unit `u` is removed after its outros by the operation from `W` to `W'`, after which its block is `s'`: the outros of
    TransitionsOf the unit start. If there is one, the unit stays with the same content (`StaysFor` each of them),
    and is destroyed when all have ended; otherwise it is destroyed in this operation. -/
def Removed (W W' : World) (s' : Blk) (u : U) : Prop :=
  (∀ x ∈ outs u.2.2, .outro x.1 x.2 ∈ news W W') ∧
  (outs u.2.2 ≠ [] → (∃ g, (u.1, .leaving g (outs u.2.2), u.2.2) ∈ units s'.us) ∧
    (∀ x ∈ outs u.2.2, StaysFor W' s'.b u.1 u.2.2 x) ∧
    ∀ xs, (∀ x ∈ outs u.2.2, x ∈ xs) → ∀ i ∈ ids u.2.2, i ∉ ids (ends W' xs).tree) ∧
  (outs u.2.2 = [] → ∀ i ∈ ids u.2.2, .gone i ∈ news W W' ∧ i ∉ ids W'.tree)

/-- The unit `u` is kept, shown, by the operation from `W` to `W'`, with the scope `sc`: it is the only unit with its key, its
    nodes outside of nested blocks are the same nodes in the same order (the theorems about blocks apply to the nested
    ones), its content is up to date in the scope `sc`, and if it was being removed, its outros are aborted and the
    intros of TransitionsOf the unit start. -/
def Kept (W W' : World) (s' : Blk) (u : U) (sc : Scope) : Prop :=
  ∃ a, (u.1, .on, a) ∈ units s'.us ∧ (∀ v ∈ units s'.us, (v.1 == u.1) = true → v = (u.1, .on, a)) ∧
    frame a = frame u.2.2 ∧ Good W'.S.nid sc a ∧
    ∀ g t, u.2.1 = .leaving g t →
      (∀ x ∈ t, .abort x.1 x.2 ∈ news W W') ∧ ∀ x ∈ ins u.2.2, .intro x.1 x.2 ∈ news W W'

/-- The content `a` of the unit `x` is created by the operation from `W` to `W'`: an instance of the fragment `t` that is up
    to date, all nodes of which are new (their numbers have not been used in `W` or before, `fresh_nodes`), and whose
    intros start, those of the elements directly in it and the global ones (transition.intro.local). -/
def Created (W W' : World) (t : T) (x : Key × Scope) (a : N) : Prop :=
  Inst a t ∧ Good W'.S.nid x.2 a ∧ (∀ i ∈ ids a, W.S.nid ≤ i) ∧
    ∀ y : Nat × Nat, y.1 ∈ ids a → (.intro y.1 y.2 ∈ news W W' ↔ y ∈ ins a)

/-- A number that is new in `W` is not a node of `W` or of any state before it. -/
theorem fresh_nodes {W0 : World} (h : Reach W0) (ops : List Op) {i : Nat} (hi : (run W0 ops).S.nid ≤ i) :
    i ∉ ids W0.tree := fun h' => by
  have := h.inv.lt i h'
  have := (run_grows h.inv ops).1
  omega

/-- The texts outside of nested blocks: node, expression, shown value. -/
def texts : N → List (Expr × JV)
  | .text _ e v n => (e, v) :: texts n
  | .el _ _ _ a n => texts a ++ texts n
  | .slot _ _ _ _ _ n => texts n
  | _ => []

/-- Content that is up to date shows the values of its expressions. -/
theorem good_texts {m : Nat} (n : N) : ∀ sc, Good m sc n → ∀ x ∈ texts n, x.2 = x.1 sc := by
  induction n with
  | nil => simp [texts]
  | text k e v n ih =>
    intro sc h x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact ih sc h.2 x hx
  | el e id dirs a n iha ihn => exact fun sc h x hx => (List.mem_append.1 hx).elim (iha sc h.1 x) (ihn sc h.2 x)
  | slot b k body sc0 us n _ ihn => exact fun sc h x hx => ihn sc h.2.2.2 x hx
  | unit key st a n _ _ => exact fun sc h => h.elim

theorem flushed_reach {W : World} (h : Reach W) (vars : Nat → JV) : Reach (flush W vars) := h.step (.flush vars)

/-- What `unit_waits` and `unit_ends` say of a unit that is being removed. -/
theorem leaving_after {W : World} (h : Reach W) {l : Bool} {s : Blk} (hs : (l, s) ∈ blocks true W.tree) {key : Key} {g : Nat}
    {t : List (Nat × Nat)} {a : N} (hu : (key, .leaving g t, a) ∈ units s.us) : ∀ x ∈ t, StaysFor W s.b key a x := by
  intro x hx ops
  rcases unit_waits h (b := s.b) ⟨l, s, hs, rfl, g, t, a, hu, hx, rfl, rfl⟩ ops with h1 | h1 | h1 | h1
  · exact .inl (waits_there h1)
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr h1))
  · exact .inr (.inl h1)

section
variable {W : World} {vars : Nat → JV} {l : Bool} {s s' : Blk} (B : Flushed W vars l s s')
include B

/-- A shown unit has a key that the block selected in its last run. -/
theorem on_key {u : U} (hu : u ∈ units s.us) (hon : u.2.1 = .on) : ∃ x ∈ s.k.wants s.sc, (x.1 == u.1) = true := by
  obtain ⟨v0, hg⟩ := B.reach.inv.good
  obtain ⟨_, hgu⟩ := (good_block W.tree).1 _ hg true _ B.before
  have := (goodU_units _ hgu).2 u hu
  unfold UnitOk at this
  rw [hon] at this
  obtain ⟨sc', h1, _⟩ := this
  obtain ⟨x, hx, h2, _⟩ := sel_some h1
  exact ⟨x, hx, h2⟩

theorem keys_distinct : Distinct (units s.us) := by
  obtain ⟨v0, hg⟩ := B.reach.inv.good
  exact ((good_block W.tree).1 _ hg true _ B.before).1.keys

/-- A shown unit that is not an item of an each block is removed on its own, after its outros. -/
theorem alone_removed {u : U} (hu : u ∈ units s.us) (hon : u.2.1 = .on) (hi : u.1.isItem = false)
    (hsel : sel (s.k.wants s'.sc) u.1 = none) : Removed W (flush W vars) s' u := by
  obtain ⟨h1, _, h3, h4⟩ := unit_removed B.reach vars B.before B.after B.same hu hon hsel
  have one : ∀ v ∈ units s.us, v.2.1 = .on → v = u := by
    intro v hv hvon
    obtain ⟨x, hx, e1⟩ := on_key B hu hon
    obtain ⟨y, hy, e2⟩ := on_key B hv hvon
    rcases wants_alone _ _ x hx y hy with e3 | e3
    · exact (keys_distinct B).eq hv hu (Key.beq_trans (Key.beq_symm e2) (Key.beq_trans (Key.beq_symm e3) e1))
    · rw [isItem_congr e1, hi] at e3; simp at e3
  refine ⟨h1, fun hne => ?_, fun he => (h4 (fun v hv hvon _ => by rw [one v hv hvon]; exact he)).2⟩
  obtain ⟨g, h5⟩ := h3 ⟨u, hu, hon, hsel, hne⟩
  have hr := flushed_reach B.reach vars
  refine ⟨⟨g, h5⟩, leaving_after hr B.after h5, fun xs hxs => ?_⟩
  intro i hi'
  refine (unit_ends hr xs B.after h5 rfl (fun v hv t' ht' h6 => ?_) i hi').2
  rcases h6 with rfl | h6
  · obtain ⟨_, rfl⟩ := USt.leaving.inj ht'; exact hxs
  · rw [hi] at h6; simp at h6

/-- A unit that the block selects is kept. -/
theorem selected_kept {u : U} (hu : u ∈ units s.us) {sc' : Scope} (hsel : sel (s.k.wants s'.sc) u.1 = some sc') :
    Kept W (flush W vars) s' u sc' :=
  unit_kept B.reach vars B.before B.after B.same hu hsel

/-- A unit that the block selects and does not have is created. -/
theorem selected_created {x : Key × Scope} (hx : x ∈ s.k.wants s'.sc) (hn : ∀ u ∈ units s.us, (u.1 == x.1) = false) :
    ∃ a, (x.1, .on, a) ∈ units s'.us ∧ Created W (flush W vars) (s.body x.1.body) x a := by
  obtain ⟨a, h1, h2, h3, h4⟩ := unit_created B.reach vars B.before B.after B.same hx hn
  have h5 := unit_inst (flushed_reach B.reach vars) B.after _ h1
  rw [(flush_block B.reach vars B.before B.after B.same).2.1] at h5
  exact ⟨a, h1, h5, h2, h3, h4⟩

/-- Every unit that is shown after the flush is one that the block selects. -/
theorem shown_selected {v : U} (hv : v ∈ units s'.us) (hon : v.2.1 = .on) : ∃ x ∈ s.k.wants s'.sc, (x.1 == v.1) = true := by
  obtain ⟨sc', h1, _⟩ := (block_shows B.reach vars B.before B.after B.same).2 v hv hon
  obtain ⟨x, hx, h2, _⟩ := sel_some h1
  exact ⟨x, hx, h2⟩

end

theorem sel_of_not {w : List (Key × Scope)} {key : Key} (h : ∀ x ∈ w, (x.1 == key) = false) : sel w key = none := by
  cases hs : sel w key with
  | none => rfl
  | some sc =>
    obtain ⟨x, hx, h1, _⟩ := sel_some hs
    rw [h x hx] at h1; simp at h1

/-! ## If blocks -/

theorem firstTruthy_iff (sc : Scope) (ts : List Expr) : ∀ (j : Nat) (i : Nat), firstTruthy sc ts j = some i ↔
    ∃ k t, i = j + k ∧ ts[k]? = some t ∧ toBool (t sc) = true ∧ ∀ k' t', k' < k → ts[k']? = some t' → toBool (t' sc) = false := by
  induction ts with
  | nil => simp [firstTruthy]
  | cons t ts ih =>
    intro j i
    simp only [firstTruthy]
    split
    · rename_i h
      constructor
      · intro e; cases e; exact ⟨0, t, rfl, rfl, h, by omega⟩
      · rintro ⟨k, t', rfl, h1, h2, h3⟩
        cases k with
        | zero => rfl
        | succ k => rw [h3 0 t (by omega) rfl] at h; simp at h
    · rename_i h
      rw [ih]
      constructor
      · rintro ⟨k, t', rfl, h1, h2, h3⟩
        refine ⟨k + 1, t', by omega, by simpa using h1, h2, fun k' t2 hk ht => ?_⟩
        cases k' with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht; simpa using h
        | succ k' => exact h3 k' t2 (by omega) (by simpa using ht)
      · rintro ⟨k, t', rfl, h1, h2, h3⟩
        cases k with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1; exact absurd h2 h
        | succ k => exact ⟨k, t', by omega, by simpa using h1, h2, fun k' t2 hk ht => h3 (k' + 1) t2 (by omega) (by simpa using ht)⟩

/-- What an if block selects: the first clause whose test is truthy, or else the `{:else}`, if it has one (if.select). -/
theorem if_wants (tests : List Expr) (els : Bool) (sc : Scope) (x : Key × Scope) :
    x ∈ (Kind.ifs tests els).wants sc ↔ x.2 = sc ∧
      ((∃ i t, x.1 = .clause i ∧ tests[i]? = some t ∧ toBool (t sc) = true ∧
        ∀ j t', j < i → tests[j]? = some t' → toBool (t' sc) = false) ∨
      (x.1 = .fallback ∧ els = true ∧ ∀ t ∈ tests, toBool (t sc) = false)) := by
  obtain ⟨key, sc'⟩ := x
  simp only [Kind.wants]
  cases h : firstTruthy sc tests 0 with
  | some i =>
    obtain ⟨k, t, rfl, h1, h2, h3⟩ := (firstTruthy_iff sc tests 0 i).1 h
    simp only [Nat.zero_add, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, .inl ⟨k, t, rfl, h1, h2, h3⟩⟩
    · rintro ⟨rfl, ⟨i, t', rfl, h4, h5, h6⟩ | ⟨_, _, h4⟩⟩
      · have : i = k := by
          rcases Nat.lt_trichotomy i k with h7 | h7 | h7
          · rw [h3 i t' h7 h4] at h5; simp at h5
          · exact h7
          · rw [h6 k t h7 h1] at h2; simp at h2
        exact ⟨by rw [this], rfl⟩
      · rw [h4 t (List.mem_of_getElem? h1)] at h2; simp at h2
  | none =>
    have hall : ∀ t ∈ tests, toBool (t sc) = false := by
      intro t ht
      cases hb : toBool (t sc) with
      | false => rfl
      | true =>
        exfalso
        have key : ∀ (ts : List Expr) j, t ∈ ts → firstTruthy sc ts j ≠ none := by
          intro ts
          induction ts with
          | nil => simp
          | cons a ts ih =>
            intro j hm
            simp only [firstTruthy]
            split
            · simp
            · rename_i hn
              rcases List.mem_cons.1 hm with rfl | hm
              · exact absurd hb hn
              · exact ih _ hm
        exact key tests 0 ht h
    cases els with
    | true =>
      simp only [ite_true, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, .inr ⟨rfl, trivial, hall⟩⟩
      · rintro ⟨rfl, ⟨i, t', rfl, h4, h5, h6⟩ | ⟨rfl, _⟩⟩
        · rw [hall t' (List.mem_of_getElem? h4)] at h5; simp at h5
        · exact ⟨rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.not_mem_nil, false_iff]
      rintro ⟨_, ⟨i, t', rfl, h4, h5, h6⟩ | ⟨_, h, _⟩⟩
      · rw [hall t' (List.mem_of_getElem? h4)] at h5; simp at h5
      · simp at h

theorem if_not_item {tests : List Expr} {els : Bool} {sc : Scope} {x : Key × Scope} (hx : x ∈ (Kind.ifs tests els).wants sc) :
    x.1.isItem = false := by
  rcases ((if_wants _ _ _ _).1 hx).2 with ⟨i, _, h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> rfl

/-- **if.update.switch.** When the flush makes an if block select another clause than that of the shown unit `u`, or the
    `{:else}`, or nothing (`if_wants`), the content of `u` is removed after its outros. The content of what is selected is
    created, with new nodes, unless it is still being removed (`if_resume`), and nothing else is shown. A clause that was
    removed and is selected again later has no unit any more, so its content is new too. -/
theorem if_switch {W : World} {vars : Nat → JV} {l : Bool} {s s' : Blk} (B : Flushed W vars l s s') {tests : List Expr}
    {els : Bool} (hk : s.k = .ifs tests els) {u : U} (hu : u ∈ units s.us) (hon : u.2.1 = .on)
    (hsw : ∀ x ∈ (Kind.ifs tests els).wants s'.sc, (x.1 == u.1) = false) :
    Removed W (flush W vars) s' u ∧
    (∀ x ∈ (Kind.ifs tests els).wants s'.sc, (∀ v ∈ units s.us, (v.1 == x.1) = false) →
      ∃ a, (x.1, .on, a) ∈ units s'.us ∧ Created W (flush W vars) (s.body x.1.body) x a) ∧
    ∀ v ∈ units s'.us, v.2.1 = .on → ∃ x ∈ (Kind.ifs tests els).wants s'.sc, (x.1 == v.1) = true := by
  have hi : u.1.isItem = false := by
    obtain ⟨x, hx, e⟩ := on_key B hu hon
    rw [hk] at hx
    rw [← isItem_congr e]; exact if_not_item hx
  rw [← hk] at hsw ⊢
  exact ⟨alone_removed B hu hon hi (sel_of_not hsw), fun x hx hn => selected_created B hx hn,
    fun v hv hvon => shown_selected B hv hvon⟩

/-- **if.update.resume-outro.** When the flush makes an if block select the clause of the unit `u`, which is being removed,
    `u` is kept, its outros are aborted, and there is no other unit for the clause. -/
theorem if_resume {W : World} {vars : Nat → JV} {l : Bool} {s s' : Blk} (B : Flushed W vars l s s') {tests : List Expr}
    {els : Bool} (hk : s.k = .ifs tests els) {u : U} (hu : u ∈ units s.us) {g : Nat} {t : List (Nat × Nat)}
    (hst : u.2.1 = .leaving g t) {x : Key × Scope} (hx : x ∈ (Kind.ifs tests els).wants s'.sc) (hxu : (x.1 == u.1) = true) :
    Kept W (flush W vars) s' u s'.sc ∧ ∀ y ∈ t, .abort y.1 y.2 ∈ news W (flush W vars) := by
  have h1 := selected_kept B hu (sc' := s'.sc) (by
    rw [hk, sel_mem (wants_distinct _ _) hx hxu, ((if_wants _ _ _ _).1 hx).1])
  exact ⟨h1, let ⟨_, _, _, _, _, h2⟩ := h1; (h2 g t hst).1⟩

/-! ### Local transitions -/

/-- The elements of the content that is not being removed, with their directives, and whether no nested block encloses the
    element (`d` for the content itself): the element is directly in the unit (sec-transition-scopes). -/
def elsOf (d : Bool) : N → List (Nat × List UDir × Bool)
  | .nil => []
  | .text _ _ _ n => elsOf d n
  | .el e _ dirs a n => (e, dirs, d) :: (elsOf d a ++ elsOf d n)
  | .slot _ _ _ _ us n => elsOf false us ++ elsOf d n
  | .unit _ st a n => (if st = .on then elsOf d a else []) ++ elsOf d n

theorem mem_tOf (p : UDir → Bool) (n : N) : ∀ (d : Bool) (x : Nat × Nat), x ∈ tOf p d n ↔
    ∃ dirs dc dir, (x.1, dirs, dc) ∈ elsOf d n ∧ dirs[x.2]? = some dir ∧ p dir = true ∧ (dir.global = true ∨ dc = true) := by
  have or_ex : ∀ (A B : List (Nat × List UDir × Bool)) (x : Nat × Nat),
      (∃ dirs dc dir, (x.1, dirs, dc) ∈ A ++ B ∧ dirs[x.2]? = some dir ∧ p dir = true ∧ (dir.global = true ∨ dc = true)) ↔
      (∃ dirs dc dir, (x.1, dirs, dc) ∈ A ∧ dirs[x.2]? = some dir ∧ p dir = true ∧ (dir.global = true ∨ dc = true)) ∨
      (∃ dirs dc dir, (x.1, dirs, dc) ∈ B ∧ dirs[x.2]? = some dir ∧ p dir = true ∧ (dir.global = true ∨ dc = true)) := by
    intro A B x
    constructor
    · rintro ⟨a, b, c, h, h'⟩
      exact (List.mem_append.1 h).imp (fun h => ⟨a, b, c, h, h'⟩) (fun h => ⟨a, b, c, h, h'⟩)
    · rintro (⟨a, b, c, h, h'⟩ | ⟨a, b, c, h, h'⟩)
      · exact ⟨a, b, c, List.mem_append_left _ h, h'⟩
      · exact ⟨a, b, c, List.mem_append_right _ h, h'⟩
  induction n with
  | nil => simp [tOf, elsOf]
  | text m e v n ih => exact ih
  | el e id dirs a n iha ihn =>
    intro d x
    simp only [tOf, elsOf]
    rw [show (e, dirs, d) :: (elsOf d a ++ elsOf d n) = [(e, dirs, d)] ++ (elsOf d a ++ elsOf d n) from rfl, or_ex, or_ex,
      List.mem_append, List.mem_append, iha, ihn]
    refine or_congr ?_ Iff.rfl
    obtain ⟨y, i⟩ := x
    simp only [List.mem_map, picks, List.mem_filter, List.mem_range, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl, rfl⟩
      cases h3 : dirs[j]? with
      | none => rw [h3] at h2; simp at h2
      | some dir =>
        rw [h3] at h2
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h2
        exact ⟨dirs, d, dir, ⟨rfl, rfl, rfl⟩, h3, h2.1, h2.2⟩
    · rintro ⟨_, _, dir, ⟨rfl, rfl, rfl⟩, h1, h2, h3⟩
      refine ⟨i, ⟨(List.getElem?_eq_some_iff.1 h1).1, ?_⟩, rfl, rfl⟩
      rw [h1]
      simp [h2, h3]
  | slot b k body sc us n ihu ihn =>
    intro d x
    simp only [tOf, elsOf]
    rw [or_ex, List.mem_append, ihu, ihn]
  | unit key st a n iha ihn =>
    intro d x
    simp only [tOf, elsOf]
    rw [or_ex, List.mem_append, ihn]
    refine or_congr ?_ Iff.rfl
    split
    · exact iha d x
    · simp

theorem elsOf_sub (n : N) : ∀ d, ((elsOf d n).map (·.1)).Sublist (ids n) := by
  induction n with
  | nil => intro d; exact List.Sublist.slnil
  | text m e v n ih => intro d; exact (ih d).cons _
  | el e id dirs a n iha ihn =>
    intro d
    simp only [elsOf, List.map_cons, List.map_append, ids]
    exact ((iha d).append (ihn d)).cons_cons _
  | slot b k body sc us n ihu ihn =>
    intro d
    simp only [elsOf, List.map_append, ids]
    exact ((ihu false).append (ihn d)).cons _
  | unit key st a n iha ihn =>
    intro d
    simp only [elsOf, List.map_append, ids]
    refine List.Sublist.append ?_ (ihn d)
    split
    · exact iha d
    · exact List.nil_sublist _

theorem elsOf_unique {n : N} {d : Bool} (hd : (ids n).Nodup) {e : Nat} {x y : List UDir × Bool}
    (hx : (e, x) ∈ elsOf d n) (hy : (e, y) ∈ elsOf d n) : x = y := by
  have h : ((elsOf d n).map (·.1)).Nodup := (elsOf_sub n d).nodup hd
  generalize elsOf d n = L at h hx hy
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with h1 | h1 <;> rcases List.mem_cons.1 hy with h2 | h2
    · exact (Prod.mk.inj (h1.trans h2.symm)).2
    · rw [← h1] at h; exact absurd (List.mem_map_of_mem (f := (·.1)) h2) h.1
    · rw [← h2] at h; exact absurd (List.mem_map_of_mem (f := (·.1)) h1) h.1
    · exact ih h.2 h1 h2

/-- For one element of the content: a directive is in TransitionsOf the unit if and only if it is global or the element is
    directly in the unit. -/
theorem mem_tOf_el {p : UDir → Bool} {n : N} {d : Bool} (hd : (ids n).Nodup) {e : Nat} {dirs : List UDir} {dc : Bool}
    (he : (e, dirs, dc) ∈ elsOf d n) {i : Nat} {dir : UDir} (hi : dirs[i]? = some dir) :
    (e, i) ∈ tOf p d n ↔ p dir = true ∧ (dir.global = true ∨ dc = true) := by
  rw [mem_tOf]
  constructor
  · rintro ⟨dirs', dc', dir', h1, h2, h3, h4⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (elsOf_unique hd he h1)
    rw [hi] at h2
    obtain rfl := Option.some.inj h2
    exact ⟨h3, h4⟩
  · exact fun h => ⟨dirs, dc, dir, he, hi, h⟩

theorem elsOf_false (n : N) : ∀ x ∈ elsOf false n, x.2.2 = false := by
  induction n with
  | nil => simp [elsOf]
  | text m e v n ih => exact ih
  | el e id dirs a n iha ihn =>
    intro x hx
    simp only [elsOf, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · rfl
    · exact iha x hx
    · exact ihn x hx
  | slot b k body sc us n ihu ihn => exact fun x hx => (List.mem_append.1 hx).elim (ihu x) (ihn x)
  | unit key st a n iha ihn =>
    intro x hx
    simp only [elsOf, List.mem_append] at hx
    rcases hx with hx | hx
    · split at hx
      · exact iha x hx
      · simp at hx
    · exact ihn x hx

/-- An element is directly in the unit if and only if it is in no block of the content of the unit. -/
theorem direct_iff (n : N) (hd : (ids n).Nodup) : Shape false n → ∀ x ∈ elsOf true n, ∀ l0,
    (x.2.2 = true ↔ ∀ s ∈ blocks l0 n, x.1 ∉ ids s.2.us) := by
  have mem : ∀ (n : N) d, ∀ x ∈ elsOf d n, x.1 ∈ ids n := fun n d x hx => (elsOf_sub n d).subset (List.mem_map_of_mem hx)
  induction n with
  | nil => simp [elsOf]
  | text m e v n ih =>
    intro hs x hx l0
    exact ih (List.nodup_cons.1 hd).2 hs.2 x hx l0
  | el e id dirs a n iha ihn =>
    intro hs x hx l0
    have hd1 := List.nodup_cons.1 hd
    have hd' := List.nodup_append.1 hd1.2
    simp only [elsOf, List.mem_cons, List.mem_append] at hx
    simp only [blocks, List.mem_append]
    rcases hx with rfl | hx | hx
    · refine ⟨fun _ s hs h => hd1.1 ?_, fun _ => rfl⟩
      exact List.mem_append.2 (hs.imp (fun hs => (blocks_ids _ _ _ hs).2 _ h) (fun hs => (blocks_ids _ _ _ hs).2 _ h))
    · rw [iha hd'.1 hs.2.1 x hx l0]
      refine ⟨fun h s hs => hs.elim (h s) (fun hs hc => ?_), fun h s hs => h s (.inl hs)⟩
      exact hd'.2.2 _ (mem _ _ x hx) _ ((blocks_ids _ _ _ hs).2 _ hc) rfl
    · rw [ihn hd'.2.1 hs.2.2 x hx l0]
      refine ⟨fun h s hs => hs.elim (fun hs hc => ?_) (h s), fun h s hs => h s (.inr hs)⟩
      exact hd'.2.2 _ ((blocks_ids _ _ _ hs).2 _ hc) _ (mem _ _ x hx) rfl
  | slot b k body sc us n ihu ihn =>
    intro hs x hx l0
    have hd1 := List.nodup_cons.1 hd
    have hd' := List.nodup_append.1 hd1.2
    simp only [elsOf, List.mem_append] at hx
    simp only [blocks, List.mem_cons, List.mem_append]
    rcases hx with hx | hx
    · rw [elsOf_false _ x hx]
      refine ⟨fun h => by simp at h, fun h => absurd (mem _ _ x hx) (h _ (.inl rfl))⟩
    · rw [ihn hd'.2.1 hs.2.2 x hx l0]
      refine ⟨fun h s hs => ?_, fun h s hs => h s (.inr (.inr hs))⟩
      rcases hs with rfl | hs | hs
      · exact fun hc => hd'.2.2 _ hc _ (mem _ _ x hx) rfl
      · exact fun hc => hd'.2.2 _ ((blocks_ids _ _ _ hs).2 _ hc) _ (mem _ _ x hx) rfl
      · exact h s hs
  | unit key st a n _ _ => exact fun hs => absurd hs.1 (by simp)

/-- **if.elseif.local-transitions.** When a shown if block selects another clause, whichever test caused the change, then for
    the unit `u` that it removes and the content `a` that it creates, whether they belong to the `{#if}`, an `{:else if}` or
    the `{:else}`: the outro (intro) of a directive starts if and only if the directive is global or its element is in no
    block nested in the clause. So the local transitions of the content of a clause itself play, and those in an if block
    in the clause, such as one in an `{:else}`, do not: it is a separate block. -/
theorem if_local {W : World} {vars : Nat → JV} {s s' : Blk} (B : Flushed W vars true s s') {tests : List Expr}
    {els : Bool} (hk : s.k = .ifs tests els) :
    (∀ u ∈ units s.us, u.2.1 = .on → (∀ x ∈ (Kind.ifs tests els).wants s'.sc, (x.1 == u.1) = false) →
      ∀ e dirs dc, (e, dirs, dc) ∈ elsOf true u.2.2 → ∀ i dir, dirs[i]? = some dir →
        (.outro e i ∈ news W (flush W vars) ↔ dir.isOut = true ∧
          (dir.global = true ∨ ∀ b ∈ blocks true u.2.2, e ∉ ids b.2.us))) ∧
    (∀ x ∈ (Kind.ifs tests els).wants s'.sc, (∀ v ∈ units s.us, (v.1 == x.1) = false) →
      ∃ a, (x.1, .on, a) ∈ units s'.us ∧ Inst a (s.body x.1.body) ∧
        ∀ e dirs dc, (e, dirs, dc) ∈ elsOf true a → ∀ i dir, dirs[i]? = some dir →
          (.intro e i ∈ news W (flush W vars) ↔ dir.isIn = true ∧
            (dir.global = true ∨ ∀ b ∈ blocks true a, e ∉ ids b.2.us))) := by
  rw [← hk]
  have shape : ∀ {W : World}, Reach W → ∀ {l s}, (l, s) ∈ blocks true W.tree → ∀ u ∈ units s.us,
      Shape false u.2.2 ∧ (ids u.2.2).Nodup := by
    intro W hr l s hs u hu
    obtain ⟨v0, hg⟩ := hr.inv.good
    have ho := (good_own _).2 _ ((good_block W.tree).1 _ hg true _ hs).2
    exact ⟨(units_own _ ho.1 ho.2 u hu).1, units_nodup _ (blocks_nodup _ _ hr.inv.nd _ hs) u hu⟩
  refine ⟨fun u hu hon hsw e dirs dc he i dir hi => ?_, fun x hx hn => ?_⟩
  · obtain ⟨h1, h2, _⟩ := unit_removed B.reach vars B.before B.after B.same hu hon (sel_of_not hsw)
    obtain ⟨h3, h4⟩ := shape B.reach B.before u hu
    have h5 := direct_iff _ h4 h3 _ he true
    rw [← h5, ← mem_tOf_el (p := (·.isOut)) h4 he hi]
    refine ⟨fun h => ?_, fun h => h1 _ h⟩
    have : e ∈ ids u.2.2 := (elsOf_sub _ _).subset (List.mem_map_of_mem (f := (·.1)) he)
    rcases h2 rfl _ h this with ⟨y, hy, e1⟩ | ⟨j, e1⟩
    · cases e1; exact hy
    · cases e1
  · obtain ⟨a, h1, h2, _, _, h3⟩ := selected_created B hx hn
    obtain ⟨h4, h5⟩ := shape (flushed_reach B.reach vars) B.after _ h1
    refine ⟨a, h1, h2, fun e dirs dc he i dir hi => ?_⟩
    have h6 := direct_iff _ h5 h4 _ he true
    rw [← h6, ← mem_tOf_el (p := (·.isIn)) h5 he hi]
    exact h3 (e, i) ((elsOf_sub _ _).subset (List.mem_map_of_mem (f := (·.1)) he))

/-! ## Key blocks -/

theorem key_wants (e : Expr) (sc : Scope) (x : Key × Scope) : x ∈ (Kind.keyb e).wants sc ↔ x = (.key (e sc), sc) := by
  simp [Kind.wants]

theorem key_not_item {W : World} {vars : Nat → JV} {l : Bool} {s s' : Blk} (B : Flushed W vars l s s') {e : Expr}
    (hk : s.k = .keyb e) {u : U} (hu : u ∈ units s.us) (hon : u.2.1 = .on) :
    u.1.isItem = false ∧ ∃ v, u.1 = .key v := by
  obtain ⟨x, hx, h⟩ := on_key B hu hon
  rw [hk, key_wants] at hx
  subst hx
  cases hu1 : u.1 <;> rw [hu1] at h <;> simp [Key.beq_def, Key.eqv, Key.isItem] at h ⊢

/-- **key.resume-outro.** When the flush gives the key a value that is SameValueZero to the key `v` of earlier content `u` that is
    being removed, `u` is kept, with its outros aborted, and the content `c` of the current key is removed after its
    outros. -/
theorem key_resume {W : World} {vars : Nat → JV} {l : Bool} {s s' : Blk} (B : Flushed W vars l s s') {e : Expr}
    (hk : s.k = .keyb e) {u c : U} (hu : u ∈ units s.us) {v : JV} (huk : u.1 = .key v) {g : Nat} {t : List (Nat × Nat)}
    (hst : u.2.1 = .leaving g t) (hv : sameValueZero (e s'.sc) v = true) (hc : c ∈ units s.us) (hon : c.2.1 = .on) :
    Kept W (flush W vars) s' u s'.sc ∧ (∀ y ∈ t, .abort y.1 y.2 ∈ news W (flush W vars)) ∧
      Removed W (flush W vars) s' c := by
  have hxu : ((Key.key (e s'.sc)) == u.1) = true := by rw [huk]; exact hv
  have hsel : sel (s.k.wants s'.sc) u.1 = some s'.sc := by
    rw [hk]; exact sel_mem (x := (.key (e s'.sc), s'.sc)) (wants_distinct _ _) ((key_wants _ _ _).2 rfl) hxu
  have h1 := selected_kept B hu hsel
  refine ⟨h1, let ⟨_, _, _, _, _, h2⟩ := h1; (h2 g t hst).1,
    alone_removed B hc hon (key_not_item B hk hc hon).1 (sel_of_not fun x hx => ?_)⟩
  rw [hk, key_wants] at hx
  subst hx
  cases h3 : (Key.key (e s'.sc) == c.1) with
  | false => rfl
  | true =>
    exfalso
    have := (keys_distinct B).eq hc hu (Key.beq_trans (Key.beq_symm h3) hxu)
    rw [this, hst] at hon; simp at hon

/-- **key.transition.** When the flush changes the key and the content `u` of the old key has an outro, then after the flush the
    content `a` of the new key is there, created with new nodes, with its intros started, and the content of `u` is still
    there, unchanged; it stays until each of its outros has ended. In the units of the block, so in the document, the
    new content comes after the old one. `hn`: no earlier content with the new key is still being removed
    (`key_resume`). -/
theorem key_transition {W : World} {vars : Nat → JV} {l : Bool} {s s' : Blk} (B : Flushed W vars l s s') {e : Expr}
    (hk : s.k = .keyb e) {u : U} (hu : u ∈ units s.us) (hon : u.2.1 = .on) (ho : outs u.2.2 ≠ [])
    (hch : ∀ v, u.1 = .key v → sameValueZero (e s'.sc) v = false)
    (hn : ∀ w ∈ units s.us, (w.1 == .key (e s'.sc)) = false) :
    ∃ a g l1 l2, Created W (flush W vars) (s.body 1) (.key (e s'.sc), s'.sc) a ∧
      units s'.us = l1 ++ l2 ∧ ids s'.us = idsU l1 ++ idsU l2 ∧
      (u.1, .leaving g (outs u.2.2), u.2.2) ∈ l1 ∧ (.key (e s'.sc), .on, a) ∈ l2 ∧
      (∀ x ∈ outs u.2.2, .outro x.1 x.2 ∈ news W (flush W vars)) ∧
      (∀ x ∈ outs u.2.2, StaysFor (flush W vars) s'.b u.1 u.2.2 x) ∧
      ∀ xs, (∀ x ∈ outs u.2.2, x ∈ xs) → ∀ i ∈ ids u.2.2, i ∉ ids (ends (flush W vars) xs).tree := by
  obtain ⟨hni, v, huv⟩ := key_not_item B hk hu hon
  have hsel : sel (s.k.wants s'.sc) u.1 = none := by
    refine sel_of_not fun x hx => ?_
    rw [hk, key_wants] at hx
    subst hx
    rw [huv]; exact hch v huv
  obtain ⟨h1, h2, _⟩ := alone_removed B hu hon hni hsel
  obtain ⟨⟨g, h3⟩, h4, h5⟩ := h2 ho
  obtain ⟨a, h6, h7⟩ := selected_created B (x := (.key (e s'.sc), s'.sc)) (by rw [hk]; exact (key_wants _ _ _).2 rfl) hn
  obtain ⟨l1, l2, h8, h9, h10, h11⟩ := new_after_old B.reach vars B.before B.after B.same (by rw [hk]; simp)
  refine ⟨a, g, l1, l2, h7, h8, h9, ?_, ?_, h1, h4, h5⟩
  · rw [h8] at h3
    rcases List.mem_append.1 h3 with h3 | h3
    · exact h3
    · have := h11 _ h3 u hu
      rw [show (u.1 == u.1) = true from Key.beq_refl _] at this; simp at this
  · rw [h8] at h6
    rcases List.mem_append.1 h6 with h6 | h6
    · obtain ⟨w, hw, h12⟩ := h10 _ h6
      have := hn w hw
      rw [← h12] at this
      rw [show ((Key.key (e s'.sc)) == .key (e s'.sc)) = true from Key.beq_refl _] at this; simp at this
    · exact h6

/-! ## The `{:else}` of each blocks -/

theorem fallback_eq {k : Key} (h : (k == .fallback) = true) : k = .fallback := by
  cases k <;> simp [Key.beq_def, Key.eqv] at h ⊢

/-- **each.fallback**, first sentence: in every reachable state, an each block with an `{:else}` whose list is empty shows an
    instance of the `{:else}` fragment that is up to date, and nothing else; with a list that is not empty it does
    not show the `{:else}`. The list is that of the last run of the block, for a shown block the current one
    (`shown_scope`). -/
theorem each_fallback_shows {W : World} (h : Reach W) {l : Bool} {s : Blk} (hs : (l, s) ∈ blocks true W.tree)
    {coll : Scope → List JV} {key : Option Expr} (hk : s.k = .each coll key true) :
    (coll s.sc = [] → ∃ a, (.fallback, .on, a) ∈ units s.us ∧ Inst a (s.body 0) ∧ Good W.S.nid s.sc a ∧
      ∀ v ∈ units s.us, v.2.1 = .on → v = (.fallback, .on, a)) ∧
    (coll s.sc ≠ [] → ∀ v ∈ units s.us, v.2.1 = .on → v.1 ≠ .fallback) := by
  obtain ⟨v0, hg⟩ := h.inv.good
  obtain ⟨hok, hgu⟩ := (good_block W.tree).1 _ hg true _ hs
  dsimp only at hok hgu
  rw [hk] at hok hgu
  have hun := (goodU_units _ hgu).2
  refine ⟨fun he => ?_, fun hne v hv hon hf => ?_⟩
  · have hw : (Kind.each coll key true).wants s.sc = [(.fallback, s.sc)] := by rw [wants_empty he]; rfl
    rw [hw] at hok hun
    obtain ⟨u, hu, hon, hku'⟩ := hok.shown _ (List.mem_singleton_self _)
    have hku := fallback_eq (Key.beq_symm hku')
    clear hku'
    obtain ⟨k, st, a⟩ := u
    dsimp only at hon hku
    subst hon hku
    have h1 := hun _ hu
    unfold UnitOk at h1
    obtain ⟨sc', h2, h3⟩ := h1
    obtain ⟨x, hx, _, h4⟩ := sel_some h2
    rw [List.mem_singleton.1 hx] at h4
    dsimp only at h4 h3
    subst h4
    refine ⟨a, hu, unit_inst h hs _ hu, h3, fun v hv hvon => ?_⟩
    have h5 := hun _ hv
    unfold UnitOk at h5
    rw [hvon] at h5
    obtain ⟨sc2, h6, _⟩ := h5
    obtain ⟨y, hy, h7, _⟩ := sel_some h6
    rw [List.mem_singleton.1 hy] at h7
    exact hok.keys.eq hv hu (Key.beq_symm h7)
  · have h5 := hun _ hv
    unfold UnitOk at h5
    rw [hon] at h5
    obtain ⟨sc2, h6, _⟩ := h5
    rw [hf, sel_no_fallback hne] at h6
    simp at h6

/-- After a flush, the shown blocks have run in a scope with the values of the variables. -/
theorem shown_scope {W : World} (h : Reach W) (vars : Nat → JV) {s : Blk}
    (hs : (true, s) ∈ blocks true (flush W vars).tree) : s.sc.vars = vars :=
  (good_vars _).1 _ (flush_good h.inv vars) s hs

/-- **each.fallback**, second sentence: when the list becomes non-empty, the content of the `{:else}` is removed after its
    outros. -/
theorem each_fallback_removed {W : World} {vars : Nat → JV} {l : Bool} {s s' : Blk} (B : Flushed W vars l s s')
    {coll : Scope → List JV} {key : Option Expr} {els : Bool} (hk : s.k = .each coll key els) {u : U}
    (hu : u ∈ units s.us) (hf : u.1 = .fallback) (hon : u.2.1 = .on) (hne : coll s'.sc ≠ []) :
    Removed W (flush W vars) s' u :=
  alone_removed B hu hon (by rw [hf]; rfl) (by rw [hk, hf]; exact sel_no_fallback hne)

/-- **each.fallback.resume-outro.** When the list becomes empty again while the content of the `{:else}` is being removed, it is kept
    with its outros aborted, the only content of the `{:else}`. It stays in the block's place: the nodes of the component
    outside of blocks and the blocks themselves are where they were (for a block in a unit of another block, `Kept` says it
    of the content of that unit). -/
theorem each_fallback_resume {W : World} {vars : Nat → JV} {l : Bool} {s s' : Blk} (B : Flushed W vars l s s')
    {coll : Scope → List JV} {key : Option Expr} (hk : s.k = .each coll key true) {u : U} (hu : u ∈ units s.us)
    (hf : u.1 = .fallback) {g : Nat} {t : List (Nat × Nat)} (hst : u.2.1 = .leaving g t) (he : coll s'.sc = []) :
    Kept W (flush W vars) s' u s'.sc ∧ (∀ y ∈ t, .abort y.1 y.2 ∈ news W (flush W vars)) ∧
      frame (flush W vars).tree = frame W.tree := by
  have h1 := selected_kept B hu (sc' := s'.sc) (by
    rw [hk, hf, wants_empty he]
    exact sel_mem (x := (.fallback, s'.sc)) (List.pairwise_singleton _ _) (List.mem_singleton_self _) (Key.beq_refl _))
  exact ⟨h1, let ⟨_, _, _, _, _, h2⟩ := h1; (h2 g t hst).1, upd_frame _ _ _⟩

/-! ## Items of each blocks -/

/-- What the removal of the item `u` in the operation from `W` to `W'` does. The outros of TransitionsOf the item start. The
    items that the same update removes are a group (transition.outro.each-group): if one of them has an outro, `u` stays,
    unchanged, for each of its own outros, and it is destroyed when all outros of the group have ended. Otherwise it is destroyed
    in the operation. `gone` says which units of the block `s` the update removes. -/
def ItemRemoved (W W' : World) (s s' : Blk) (gone : U → Prop) (u : U) : Prop :=
  (∀ x ∈ outs u.2.2, .outro x.1 x.2 ∈ news W W') ∧
  ((∃ v ∈ units s.us, gone v ∧ outs v.2.2 ≠ []) →
    ∃ g, (u.1, .leaving g (outs u.2.2), u.2.2) ∈ units s'.us ∧
      (∀ x ∈ outs u.2.2, StaysFor W' s'.b u.1 u.2.2 x) ∧
      ∀ xs, (∀ v ∈ units s'.us, ∀ t, v.2.1 = .leaving g t → ∀ x ∈ t, x ∈ xs) → ∀ i ∈ ids u.2.2, i ∉ ids (ends W' xs).tree) ∧
  ((∀ v ∈ units s.us, gone v → outs v.2.2 = []) → ∀ i ∈ ids u.2.2, .gone i ∈ news W W' ∧ i ∉ ids W'.tree)

theorem item_removed {W : World} {vars : Nat → JV} {l : Bool} {s s' : Blk} (B : Flushed W vars l s s') {u : U}
    (hu : u ∈ units s.us) (hon : u.2.1 = .on) (hsel : sel (s.k.wants s'.sc) u.1 = none) :
    ItemRemoved W (flush W vars) s s' (fun v => v.2.1 = .on ∧ sel (s.k.wants s'.sc) v.1 = none) u := by
  obtain ⟨h1, _, h3, h4⟩ := unit_removed B.reach vars B.before B.after B.same hu hon hsel
  refine ⟨h1, fun ⟨v, hv, ⟨h5, h6⟩, h7⟩ => ?_, fun h => (h4 (fun v hv h5 h6 => h v hv ⟨h5, h6⟩)).2⟩
  obtain ⟨g, h8⟩ := h3 ⟨v, hv, h5, h6, h7⟩
  have hr := flushed_reach B.reach vars
  exact ⟨g, h8, leaving_after hr B.after h8, fun xs hxs i hi =>
    (unit_ends hr xs B.after h8 rfl (fun v hv t' ht' _ => hxs v hv t' ht') i hi).2⟩

/-- **each.keyed.remove.** A shown item of a keyed each block whose key `kv` is not SameValueZero to the key of an element of the
    new list is removed, after its outros. -/
theorem keyed_remove {W : World} {vars : Nat → JV} {l : Bool} {s s' : Blk} (B : Flushed W vars l s s')
    {coll : Scope → List JV} {e : Expr} {els : Bool} (hk : s.k = .each coll (some e) els) {u : U}
    (hu : u ∈ units s.us) (hon : u.2.1 = .on) {kv : JV} (huk : u.1 = .item kv)
    (hno : ∀ i v, (coll s'.sc)[i]? = some v → sameValueZero (e (s'.sc.push v i)) kv = false) :
    ItemRemoved W (flush W vars) s s' (fun v => v.2.1 = .on ∧ sel (s.k.wants s'.sc) v.1 = none) u :=
  item_removed B hu hon (by rw [hk, huk]; exact sel_no_item rfl hno)

/-- **each.keyed.resume-outro.** When the key of an element `v` of the new list is SameValueZero to the key `kv` of an item that is
    being removed, the item is kept, with its outros aborted, the only item with this key, and its context refers to `v` and
    its position. `hd`: the keys of the list differ (each.key.duplicate). -/
theorem keyed_resume {W : World} {vars : Nat → JV} {l : Bool} {s s' : Blk} (B : Flushed W vars l s s')
    {coll : Scope → List JV} {e : Expr} {els : Bool} (hk : s.k = .each coll (some e) els) {u : U}
    (hu : u ∈ units s.us) {g : Nat} {t : List (Nat × Nat)} (hst : u.2.1 = .leaving g t) {kv : JV} (huk : u.1 = .item kv)
    (hd : KeysDiffer (some e) s'.sc (coll s'.sc)) {i : Nat} {v : JV} (hv : (coll s'.sc)[i]? = some v)
    (he : sameValueZero (e (s'.sc.push v i)) kv = true) :
    Kept W (flush W vars) s' u (s'.sc.push v i) ∧ ∀ y ∈ t, .abort y.1 y.2 ∈ news W (flush W vars) := by
  have h1 := selected_kept B hu (sc' := s'.sc.push v i) (by rw [hk, huk]; exact sel_item hd hv he)
  exact ⟨h1, let ⟨_, _, _, _, _, h2⟩ := h1; (h2 g t hst).1⟩

/-- **each.unkeyed.shrink.** A shown item of an unkeyed each block at a position that the new list does not have is removed, after
    its outros. -/
theorem unkeyed_shrink {W : World} {vars : Nat → JV} {l : Bool} {s s' : Blk} (B : Flushed W vars l s s')
    {coll : Scope → List JV} {els : Bool} (hk : s.k = .each coll none els) {u : U}
    (hu : u ∈ units s.us) (hon : u.2.1 = .on) {i : Nat} (huk : u.1 = .pos i) (hi : (coll s'.sc).length ≤ i) :
    ItemRemoved W (flush W vars) s s' (fun v => v.2.1 = .on ∧ sel (s.k.wants s'.sc) v.1 = none) u := by
  refine item_removed B hu hon ?_
  rw [hk, huk]
  refine sel_no_item rfl fun j v hj => ?_
  have : j < (coll s'.sc).length := (List.getElem?_eq_some_iff.1 hj).1
  simp only [itemKey, Key.beq_def, Key.eqv, beq_eq_false_iff_ne]
  omega

/-- **each.unkeyed.resume-outro.** An item of an unkeyed each block at the position `i` is being removed. If the new list has an
    element `v` at `i`, the item is kept, with its outros aborted, and its context refers to `v`: every text of it shows the
    value of its expression for `v` and `i`. If the list has no element at `i`, and the item waits for an outro, it goes on: it is
    unchanged, no event is about its nodes (if the block was shown), and it stays until the outro has ended. -/
theorem unkeyed_resume {W : World} {vars : Nat → JV} {l : Bool} {s s' : Blk} (B : Flushed W vars l s s')
    {coll : Scope → List JV} {els : Bool} (hk : s.k = .each coll none els) {u : U}
    (hu : u ∈ units s.us) {g : Nat} {t : List (Nat × Nat)} (hst : u.2.1 = .leaving g t) {i : Nat} (huk : u.1 = .pos i) :
    (∀ v, (coll s'.sc)[i]? = some v → Kept W (flush W vars) s' u (s'.sc.push v i) ∧
      (∀ y ∈ t, .abort y.1 y.2 ∈ news W (flush W vars)) ∧
      ∃ a, (u.1, .on, a) ∈ units s'.us ∧ frame a = frame u.2.2 ∧ ∀ x ∈ texts a, x.2 = x.1 (s'.sc.push v i)) ∧
    ((coll s'.sc)[i]? = none → t ≠ [] → u ∈ units s'.us ∧
      (l = true → ∀ ev ∈ news W (flush W vars), ev.node ∉ ids u.2.2) ∧
      ∀ x ∈ t, StaysFor (flush W vars) s'.b u.1 u.2.2 x) := by
  refine ⟨fun v hv => ?_, fun hno ht => ?_⟩
  · have h1 := selected_kept B hu (sc' := s'.sc.push v i) (by
      rw [hk, huk]; exact sel_item (keysDiffer_none _ _) hv (Key.beq_refl _))
    have ⟨a, h2, _, h3, h4, h5⟩ := h1
    exact ⟨h1, (h5 g t hst).1, a, h2, h3, good_texts a _ h4⟩
  · obtain ⟨h1, h2⟩ := unit_goes_on B.reach vars B.before B.after B.same hu hst ht (by
      rw [hk, huk]
      refine sel_no_item rfl fun j v hj => ?_
      have : j < (coll s'.sc).length := (List.getElem?_eq_some_iff.1 hj).1
      have : ¬ i < (coll s'.sc).length := fun h => by rw [List.getElem?_eq_getElem h] at hno; simp at hno
      simp only [itemKey, Key.beq_def, Key.eqv, beq_eq_false_iff_ne]
      omega)
    refine ⟨h1, h2, ?_⟩
    obtain ⟨k, st, a⟩ := u
    dsimp only at hst
    subst hst
    exact leaving_after (flushed_reach B.reach vars) B.after h1

/-- **each.remove-transition.** In every reachable state, for every unit of an each block that is being removed, an item or the
    `{:else}`: it stays in the document, with all nodes of its content, as long as one of its outros has not ended, unless its
    block shows it again or is destroyed. An item that this state has not removed yet, or the `{:else}`, gets into this state
    by `keyed_remove`, `unkeyed_shrink` and `each_fallback_removed`. And it is destroyed when all outros of its group have
    ended; the `{:else}` is alone in its group. -/
theorem each_remove {W : World} (h : Reach W) {l : Bool} {s : Blk} (hs : (l, s) ∈ blocks true W.tree)
    {coll : Scope → List JV} {key : Option Expr} {els : Bool} (_ : s.k = .each coll key els)
    {u : U} (hu : u ∈ units s.us) {g : Nat} {t : List (Nat × Nat)} (hst : u.2.1 = .leaving g t) :
    (∀ i ∈ nodes u.2.2, i ∈ ids W.tree) ∧ (∀ x ∈ t, StaysFor W s.b u.1 u.2.2 x) ∧
    ∀ xs, (∀ v ∈ units s.us, ∀ t', v.2.1 = .leaving g t' → (v = u ∨ (u.1.isItem = true ∧ v.1.isItem = true)) →
      ∀ x ∈ t', x ∈ xs) → ∀ i ∈ ids u.2.2, i ∉ ids (ends W xs).tree := by
  refine ⟨fun i hi => ?_, ?_, fun xs hxs i hi => (unit_ends h xs hs hu hst hxs i hi).2⟩
  · exact (blocks_ids _ _ _ hs).2 _ (ids_units _ _ (List.mem_flatMap.2 ⟨u, hu, nodes_ids _ i hi⟩))
  · obtain ⟨k, st, a⟩ := u
    dsimp only at hst
    subst hst
    exact leaving_after h hs hu

end SvelteRender.Pkg09ControlFlow10
