/-
  Annex D.6 (SvelteRender), work package 14-element-directives-08: what each step of
  ApplySpreadAttachments (sec-applyspreadattachments) and of a flush does to one attachment of one element
  (`Page.view`), also when a step throws.
-/
import SvelteRender.Pkg14ElementDirectives08

namespace SvelteRender.Pkg14ElementDirectives08

open SvelteCore
open SvelteStatic (Mode)
open SvelteRender.Integ (PKey getP)
open SvelteRender.Pkg14ElementDirectives05 (HM hostH)
open SvelteRender.Pkg14ElementDirectives07 (Ev Deps Phase callClean changed assign)

section
variable {V H : Type} {W : World V H}

/-- The effect of the attachment `x` and its events. -/
def Page.view (p : Page V H) (x : Nat × Nat) : Option (Kid V) × List (Ev V) := (p.kidAt x, p.logAt x)

/-- The call of a returned function: with null as this value and no arguments (sec-runteardown). -/
def evClean (W : World V H) : Option V → List (Ev V)
  | none => []
  | some g => [.clean g W.O.null []]

/-- The destruction of the effect of an attachment. -/
def tear (W : World V H) (s : Option (Kid V) × List (Ev V)) : Option (Kid V) × List (Ev V) :=
  (none, s.2 ++ evClean W (s.1.bind (·.clean)))

theorem callClean_evs (sc : Scope V) (g : Option V) (h : H) :
    (callClean W.O (hostH sc) g h).2.1 = evClean W g := by
  cases g <;> rfl

/-! ## Lists of effects -/

theorem find_filter (l : List (Kid V)) (x y : Nat × Nat) :
    (l.filter (fun d => d.id ≠ x)).find? (fun c => c.id = y) =
      if y = x then none else l.find? (fun c => c.id = y) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    by_cases hd : d.id = x
    · rw [List.filter_cons_of_neg (by simp [hd]), ih]
      by_cases hy : y = x
      · simp [hy]
      · rw [ite_eq_right hy, ite_eq_right hy, List.find?_cons_of_neg]
        simp [hd]; exact fun h => hy h.symm
    · rw [List.filter_cons_of_pos (by simp [hd])]
      by_cases hy : d.id = y
      · rw [List.find?_cons_of_pos (by simp [hy]), List.find?_cons_of_pos (by simp [hy]),
          ite_eq_right (by rw [← hy]; exact hd)]
      · rw [List.find?_cons_of_neg (by simp [hy]), List.find?_cons_of_neg (by simp [hy]), ih]

theorem find_ins (c : Kid V) (l : List (Kid V)) (y : Nat × Nat)
    (hn : l.find? (fun d => d.id = c.id) = none) :
    (ins c l).find? (fun d => d.id = y) = if y = c.id then some c else l.find? (fun d => d.id = y) := by
  have hl : l = l.takeWhile (fun d => decide (d.id.1 ≤ c.id.1)) ++ l.dropWhile (fun d => decide (d.id.1 ≤ c.id.1)) :=
    List.takeWhile_append_dropWhile.symm
  unfold ins
  rw [List.find?_append]
  rw [hl, List.find?_append] at hn
  conv => rhs; rw [hl, List.find?_append]
  by_cases hy : y = c.id
  · subst hy
    rw [ite_eq_left rfl]
    cases h : (l.takeWhile (fun d => decide (d.id.1 ≤ c.id.1))).find? (fun d => d.id = c.id) with
    | some d => rw [h] at hn; cases hn
    | none => simp
  · rw [ite_eq_right hy, List.find?_cons_of_neg (by simp; exact fun h => hy h.symm)]

theorem mem_ins {c d : Kid V} {l : List (Kid V)} : d ∈ ins c l ↔ d = c ∨ d ∈ l := by
  have hl : l = l.takeWhile (fun d => decide (d.id.1 ≤ c.id.1)) ++ l.dropWhile (fun d => decide (d.id.1 ≤ c.id.1)) :=
    List.takeWhile_append_dropWhile.symm
  unfold ins
  conv => rhs; rw [hl]
  simp only [List.mem_append, List.mem_cons]
  constructor
  · rintro (h | h | h)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
  · rintro (h | h | h)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)

theorem ins_perm (c : Kid V) (l : List (Kid V)) : (ins c l).Perm (c :: l) := by
  have hl : l = l.takeWhile (fun d => decide (d.id.1 ≤ c.id.1)) ++ l.dropWhile (fun d => decide (d.id.1 ≤ c.id.1)) :=
    List.takeWhile_append_dropWhile.symm
  unfold ins
  conv => rhs; rw [hl]
  exact List.perm_middle

theorem kidAt_some {p : Page V H} {x : Nat × Nat} {c : Kid V} (h : p.kidAt x = some c) : c ∈ p.kids ∧ c.id = x :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem kidAt_none {p : Page V H} {x : Nat × Nat} (h : p.kidAt x = none) : ∀ c ∈ p.kids, c.id ≠ x := by
  intro c hc he
  have := List.find?_eq_none.mp h c hc
  simp [he] at this

theorem kidAt_of_mem {p : Page V H} (hnd : (p.kids.map (·.id)).Nodup) {c : Kid V} (hc : c ∈ p.kids) :
    p.kidAt c.id = some c := by
  unfold Page.kidAt
  generalize p.kids = l at hnd hc
  induction l with
  | nil => cases hc
  | cons d l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hc with rfl | hc
    · simp
    · rw [List.find?_cons_of_neg, ih hnd.2 hc]
      simp only [decide_eq_true_eq]
      intro he
      exact hnd.1 (List.mem_map.mpr ⟨c, hc, he.symm⟩)

/-! ## The events of one attachment -/

theorem logAt_mark (p : Page V H) (x y : Nat × Nat) (evs : List (Ev V)) (q : Page V H) (hq : q.log = p.mark x evs) :
    q.logAt y = p.logAt y ++ if y = x then evs else [] := by
  unfold Page.logAt
  rw [hq]
  unfold Page.mark
  rw [List.filterMap_append]
  congr 1
  rw [List.filterMap_map]
  by_cases h : y = x
  · subst h
    rw [ite_eq_left rfl]
    simp [Function.comp_def]
  · rw [ite_eq_right h, List.filterMap_eq_nil_iff]
    intro e _
    exact ite_eq_right (fun h' => h h'.symm)

/-! ## The steps, seen from one attachment -/

theorem merge_view (p : Page V H) (i : Nat) (o : Obj V) (x : Nat × Nat) :
    (doCmd W p (.merge i o)).1.view x = p.view x := rfl

theorem destroy_none {p : Page V H} {x : Nat × Nat} (h : p.kidAt x = none) :
    doCmd W p (.destroy x) = (p, none) := by
  simp only [doCmd, destroyAt, h]

theorem destroy_some {p : Page V H} {x : Nat × Nat} {c : Kid V} (h : p.kidAt x = some c) :
    doCmd W p (.destroy x) =
      ({ p with heap := (callClean W.O (hostH p.sc) c.clean p.heap).1
                kids := p.kids.filter (fun d => d.id ≠ x)
                log := p.mark x (callClean W.O (hostH p.sc) c.clean p.heap).2.1 },
        (callClean W.O (hostH p.sc) c.clean p.heap).2.2) := by
  simp only [doCmd, destroyAt, h]

theorem run_none {p : Page V H} {x : Nat × Nat} (h : p.kidAt x = none) : doCmd W p (.run x) = (p, none) := by
  simp only [doCmd, h]

theorem run_some {p : Page V H} {x : Nat × Nat} {c : Kid V} (h : p.kidAt x = some c) :
    doCmd W p (.run x) =
      ({ p with heap := (runKid W p.sc (W.el x.1) c p.heap).heap
                kids := p.kids.map (fun d => if d.id = x then ⟨x, c.fn, (runKid W p.sc (W.el x.1) c p.heap).clean,
                  (runKid W p.sc (W.el x.1) c p.heap).own, false⟩ else d)
                log := p.mark x (runKid W p.sc (W.el x.1) c p.heap).evs }, (runKid W p.sc (W.el x.1) c p.heap).err) := by
  simp only [doCmd, h]

theorem destroy_view (p : Page V H) (y x : Nat × Nat) :
    (doCmd W p (.destroy y)).1.view x = if x = y then tear W (p.view x) else p.view x := by
  cases h : p.kidAt y with
  | none =>
    rw [destroy_none h]
    by_cases hx : x = y
    · subst hx
      simp [tear, Page.view, h, evClean]
    · simp [hx]
  | some c =>
    rw [destroy_some h]
    refine Prod.ext ?_ ?_
    · show (p.kids.filter (fun d => d.id ≠ y)).find? (fun c => c.id = x) = _
      rw [find_filter]
      by_cases hx : x = y
      · simp [hx, tear]
      · simp only [hx, ite_false]; rfl
    · show Page.logAt _ x = _
      rw [logAt_mark p y x _ _ rfl, callClean_evs]
      by_cases hx : x = y
      · subst hx; simp [tear, Page.view, h]
      · simp [hx, Page.view]

theorem create_view (p : Page V H) (y : Nat × Nat) (n : PV V) (x : Nat × Nat) (hy : p.kidAt y = none) :
    (createAt W p y n).view x =
      if x = y then (if truthy W n then some ⟨y, n, none, [], true⟩ else none, p.logAt y) else p.view x := by
  have key : (createAt W p y n).kidAt x =
      if x = y then (if truthy W n then some ⟨y, n, none, [], true⟩ else none) else p.kidAt x := by
    show List.find? _ (if truthy W n then _ else _) = _
    by_cases ht : truthy W n = true
    · rw [ite_eq_left ht, ite_eq_left ht, find_ins (⟨y, n, none, [], true⟩ : Kid V) p.kids x hy]
      rfl
    · rw [ite_eq_right ht, ite_eq_right ht]
      by_cases hx : x = y
      · rw [ite_eq_left hx, hx]; exact hy
      · rw [ite_eq_right hx]; rfl
  refine Prod.ext ?_ ?_
  · show (createAt W p y n).kidAt x = _
    rw [key]
    by_cases hx : x = y <;> simp [hx, Page.view]
  · show p.logAt x = _
    by_cases hx : x = y <;> simp [hx, Page.view]

theorem destroy_kid (p : Page V H) (x : Nat × Nat) : (doCmd W p (.destroy x)).1.kidAt x = none := by
  have := congrArg Prod.fst (destroy_view (W := W) p x x)
  rwa [ite_eq_left rfl] at this

/-- A new value: the previous attachment is destroyed, and unless that throws, there is a new effect. -/
theorem apply_ok {p : Page V H} {x : Nat × Nat} {n : PV V} (h : (doCmd W p (.destroy x)).2 = none) :
    doCmd W p (.apply x n) = (createAt W (doCmd W p (.destroy x)).1 x n, none) := by
  have h : (destroyAt W p x).2 = none := h
  show (match (destroyAt W p x).2 with | none => _ | some e => _) = _
  rw [h]; rfl

theorem apply_err {p : Page V H} {x : Nat × Nat} {n : PV V} {e : Err V} (h : (doCmd W p (.destroy x)).2 = some e) :
    doCmd W p (.apply x n) = ((doCmd W p (.destroy x)).1, some e) := by
  have h : (destroyAt W p x).2 = some e := h
  show (match (destroyAt W p x).2 with | none => _ | some e => _) = _
  rw [h]; rfl

theorem apply_view (p : Page V H) (y : Nat × Nat) (n : PV V) (x : Nat × Nat) :
    (doCmd W p (.apply y n)).1.view x = if x = y then
      (if (doCmd W p (.apply y n)).2.isNone && truthy W n then some ⟨y, n, none, [], true⟩ else none,
        (tear W (p.view y)).2) else p.view x := by
  have hd := destroy_view (W := W) p y x
  cases h : (doCmd W p (.destroy y)).2 with
  | none =>
    rw [apply_ok h, create_view _ _ _ _ (destroy_kid p y), hd]
    have hl : (doCmd W p (.destroy y)).1.logAt y = (tear W (p.view y)).2 := by
      have := congrArg Prod.snd (destroy_view (W := W) p y y)
      rwa [ite_eq_left rfl] at this
    rw [hl]
    by_cases hx : x = y <;> simp [hx]
  | some e =>
    rw [apply_err h, hd]
    by_cases hx : x = y
    · subst hx; simp [tear]
    · simp [hx]

theorem run_view (p : Page V H) (y x : Nat × Nat) :
    (doCmd W p (.run y)).1.view x = if x = y then
      (match p.kidAt y with
        | none => p.view y
        | some c => (some ⟨y, c.fn, (runKid W p.sc (W.el y.1) c p.heap).clean, (runKid W p.sc (W.el y.1) c p.heap).own, false⟩,
            p.logAt y ++ (runKid W p.sc (W.el y.1) c p.heap).evs))
      else p.view x := by
  cases h : p.kidAt y with
  | none => rw [run_none h]; by_cases hx : x = y <;> simp [hx]
  | some c =>
    rw [run_some h]
    generalize hr : runKid W p.sc (W.el y.1) c p.heap = r
    have hk : ∀ l : List (Kid V), (l.map (fun d => if d.id = y then (⟨y, c.fn, r.clean, r.own, false⟩ : Kid V) else d)).find?
        (fun d => d.id = x) = if x = y then (l.find? (fun d => d.id = y)).map (fun _ => ⟨y, c.fn, r.clean, r.own, false⟩)
          else l.find? (fun d => d.id = x) := by
      intro l
      induction l with
      | nil => simp
      | cons d l ih =>
        rw [List.map_cons]
        by_cases hd : d.id = y
        · by_cases hx : x = y
          · simp [hd, hx]
          · have h1 : ¬ y = x := fun h => hx h.symm
            simp only [hd, ite_true, List.find?_cons, h1, decide_false, ih, hx, ite_false]
        · by_cases hx : x = y
          · subst hx
            simp only [hd, ite_false, List.find?_cons, decide_false, ih, ite_true]
          · simp only [hd, ite_false, List.find?_cons, ih, hx]
    refine Prod.ext ?_ ?_
    · show List.find? _ (List.map _ p.kids) = _
      rw [hk]
      by_cases hx : x = y
      · have h' : p.kids.find? (fun d => d.id = y) = some c := h
        simp only [hx, ite_true, h', Option.map_some, hr]
      · simp only [hx, ite_false]; rfl
    · show Page.logAt _ x = _
      rw [logAt_mark p y x _ _ rfl]
      by_cases hx : x = y
      · subst hx; simp [hr]
      · simp [hx, Page.view]

/-! ## Exceptions -/

/-- What the steps and the exceptions keep: a property of one attachment that holds before is one that holds
    after, if each step keeps it, and the destruction and the end of a flush do. -/
structure Kept (W : World V H) (x : Nat × Nat) (P : Option (Kid V) × List (Ev V) → Prop) : Prop where
  tear : ∀ s, P s → P (tear W s)
  drop : ∀ s, P s → P (s.1.map (fun c => { c with due := false }), s.2)

variable {x : Nat × Nat} {P : Option (Kid V) × List (Ev V) → Prop}

theorem destroy_kept (hP : Kept W x P) (p : Page V H) (y : Nat × Nat) (h : P (p.view x)) :
    P ((doCmd W p (.destroy y)).1.view x) := by
  rw [destroy_view]
  split
  · exact hP.tear _ h
  · exact h

theorem tearAll_kept (hP : Kept W x P) (live : Bool) : ∀ (xs : List (Nat × Nat)) (p : Page V H), P (p.view x) →
    P ((tearAll W live xs p).1.view x)
  | [], _, h => h
  | y :: xs, p, h => by
    have h1 := destroy_kept hP p y h
    unfold tearAll
    dsimp only
    split
    · exact tearAll_kept hP live xs _ h1
    · split
      · exact tearAll_kept hP live xs _ h1
      · exact h1
    · exact h1

theorem remove_kept (hP : Kept W x P) (live : Bool) (p : Page V H) (h : P (p.view x)) :
    P ((remove W live p).1.view x) := by
  unfold remove
  split
  · exact h
  · exact tearAll_kept hP live _ _ h

theorem drop_view (p : Page V H) (x : Nat × Nat) :
    p.drop.view x = ((p.kidAt x).map (fun c => { c with due := false }), p.logAt x) := by
  refine Prod.ext ?_ rfl
  show List.find? _ (List.map _ p.kids) = _
  rw [List.find?_map]
  rfl

theorem fail_kept (hP : Kept W x P) (b : Bool) (p : Page V H) (e : Err V) (h : P (p.view x)) :
    P ((fail W b p e).1.view x) := by
  have hd : P (p.drop.view x) := by rw [drop_view]; exact hP.drop _ h
  unfold fail
  split
  · split
    · exact remove_kept hP true p h
    · exact hd
  · exact hd

theorem exec_kept (hP : Kept W x P) (b : Bool) : ∀ (cs : List (Cmd V)) (p : Page V H),
    (∀ c ∈ cs, ∀ q : Page V H, P (q.view x) → P ((doCmd W q c).1.view x)) → P (p.view x) →
    P ((exec W b cs p).1.view x)
  | [], _, _, h => h
  | c :: cs, p, hc, h => by
    have h1 := hc c List.mem_cons_self p h
    unfold exec
    dsimp only
    split
    · exact exec_kept hP b cs _ (fun d hd => hc d (List.mem_cons_of_mem _ hd)) h1
    · exact fail_kept hP b _ _ h1

theorem destroyAt_phase (p : Page V H) (x : Nat × Nat) : (destroyAt W p x).1.phase = p.phase := by
  unfold destroyAt; split <;> rfl

theorem doCmd_phase (p : Page V H) (c : Cmd V) : (doCmd W p c).1.phase = p.phase := by
  cases c with
  | merge => rfl
  | destroy x => exact destroyAt_phase p x
  | apply x n => unfold doCmd; dsimp only; split <;> exact destroyAt_phase p x
  | run x => unfold doCmd; dsimp only; split <;> rfl

theorem tearAll_phase (live : Bool) : ∀ (xs : List (Nat × Nat)) (p : Page V H), (tearAll W live xs p).1.phase = p.phase
  | [], _ => rfl
  | y :: xs, p => by
    unfold tearAll
    dsimp only
    split
    · rw [tearAll_phase live xs]; exact doCmd_phase _ _
    · split
      · rw [tearAll_phase live xs]; exact doCmd_phase _ _
      · exact doCmd_phase _ _
    · exact doCmd_phase _ _

theorem remove_phase (live : Bool) (p : Page V H) : (remove W live p).1.phase = .gone := by
  unfold remove
  split
  · assumption
  · exact tearAll_phase _ _ _

/-- An exception ends the operation with an exception, or the boundary has destroyed the elements. -/
theorem fail_ends (b : Bool) (p : Page V H) (e : Err V) :
    (fail W b p e).2 ≠ none ∨ (fail W b p e).1.phase = .gone := by
  unfold fail
  split
  · split
    · exact .inr (remove_phase _ _)
    · exact .inl (by simp)
  · exact .inl (by simp)

/-! ## Steps without an exception -/

/-- No step throws. -/
def AllOk (W : World V H) : List (Cmd V) → Page V H → Prop
  | [], _ => True
  | c :: cs, p => (doCmd W p c).2 = none ∧ AllOk W cs (doCmd W p c).1

/-- The page after steps that do not throw. -/
def doAll (W : World V H) (cs : List (Cmd V)) (p : Page V H) : Page V H := cs.foldl (fun p c => (doCmd W p c).1) p

theorem exec_quiet (b : Bool) : ∀ (cs : List (Cmd V)) (p : Page V H), (exec W b cs p).2 = none →
    (exec W b cs p).1.phase ≠ .gone → AllOk W cs p ∧ (exec W b cs p).1 = doAll W cs p
  | [], _, _, _ => ⟨trivial, rfl⟩
  | c :: cs, p, h1, h2 => by
    unfold exec at h1 h2 ⊢
    dsimp only at h1 h2 ⊢
    cases hr : (doCmd W p c).2 with
    | none =>
      rw [hr] at h1 h2
      have := exec_quiet b cs _ h1 h2
      exact ⟨⟨hr, this.1⟩, this.2⟩
    | some e =>
      rw [hr] at h1 h2
      rcases fail_ends (W := W) b (doCmd W p c).1 e with h | h
      · exact absurd h1 h
      · exact absurd h h2

theorem doAll_phase (cs : List (Cmd V)) : ∀ p : Page V H, (doAll W cs p).phase = p.phase := by
  induction cs with
  | nil => intro p; rfl
  | cons c cs ih => intro p; exact (ih _).trans (doCmd_phase p c)

/-- Whether a step concerns the attachment `x`. -/
def Cmd.about (x : Nat × Nat) : Cmd V → Bool
  | .merge _ _ => false
  | .destroy y | .apply y _ | .run y => decide (x = y)

/-- What a step of ApplySpreadAttachments does to the attachment that it concerns. -/
def trans (W : World V H) (s : Option (Kid V) × List (Ev V)) : Cmd V → Option (Kid V) × List (Ev V)
  | .destroy _ => tear W s
  | .apply x n => (if truthy W n then some ⟨x, n, none, [], true⟩ else none, (tear W s).2)
  | _ => s

/-- Whether a step is one of ApplySpreadAttachments, and not a run of a `user` effect. -/
def Cmd.block : Cmd V → Bool
  | .run _ => false
  | _ => true

theorem doCmd_other (p : Page V H) (c : Cmd V) (h : c.about x = false) : (doCmd W p c).1.view x = p.view x := by
  cases c with
  | merge i o => rfl
  | destroy y => rw [destroy_view, ite_eq_right (by simpa [Cmd.about] using h)]
  | apply y n => rw [apply_view, ite_eq_right (by simpa [Cmd.about] using h)]
  | run y => rw [run_view, ite_eq_right (by simpa [Cmd.about] using h)]

theorem doAll_view : ∀ (cs : List (Cmd V)) (p : Page V H), (∀ c ∈ cs, c.block = true) → AllOk W cs p →
    (doAll W cs p).view x = (cs.filter (Cmd.about x)).foldl (trans W) (p.view x)
  | [], _, _, _ => rfl
  | c :: cs, p, hb, hok => by
    show (doAll W cs (doCmd W p c).1).view x = _
    rw [doAll_view cs _ (fun d hd => hb d (List.mem_cons_of_mem _ hd)) hok.2]
    cases ha : c.about x with
    | false => rw [List.filter_cons_of_neg (by simp [ha]), doCmd_other p c ha]
    | true =>
      rw [List.filter_cons_of_pos ha, List.foldl_cons]
      congr 1
      cases c with
      | merge i o => cases ha
      | destroy y => rw [destroy_view, ite_eq_left (by simpa [Cmd.about] using ha)]; rfl
      | apply y n =>
        have hx : x = y := by simpa [Cmd.about] using ha
        subst hx
        rw [apply_view, ite_eq_left rfl, hok.1]; rfl
      | run y => have := hb _ List.mem_cons_self; cases this

/-- The runs of `user` effects, one for each of the attachments `ids`: the attachment `x` runs once if it is
    one of them, in some state of the heap, and is unchanged otherwise. -/
theorem runs_view : ∀ (ids : List (Nat × Nat)) (p : Page V H), ids.Nodup → AllOk W (ids.map .run) p →
    ((x ∉ ids ∨ p.kidAt x = none) → (doAll W (ids.map .run) p).view x = p.view x) ∧
    (x ∈ ids → ∀ c, p.kidAt x = some c → ∃ h, (runKid W p.sc (W.el x.1) c h).err = none ∧
      (doAll W (ids.map .run) p).view x = (some ⟨x, c.fn, (runKid W p.sc (W.el x.1) c h).clean,
        (runKid W p.sc (W.el x.1) c h).own, false⟩, p.logAt x ++ (runKid W p.sc (W.el x.1) c h).evs))
  | [], p, _, _ => ⟨fun _ => rfl, fun h => by cases h⟩
  | y :: ids, p, hnd, hok => by
    rw [List.nodup_cons] at hnd
    have hsc : (doCmd W p (.run y)).1.sc = p.sc := by unfold doCmd; dsimp only; split <;> rfl
    have ih := runs_view ids (doCmd W p (.run y)).1 hnd.2 hok.2
    rw [hsc] at ih
    have hv := run_view (W := W) p y x
    by_cases hx : x = y
    · subst hx
      rw [ite_eq_left rfl] at hv
      refine ⟨fun h => ?_, fun _ c hc => ?_⟩
      · rcases h with h | h
        · exact absurd List.mem_cons_self h
        · exact (ih.1 (.inl hnd.1)).trans (by rw [hv, h])
      · rw [hc] at hv
        refine ⟨p.heap, ?_, (ih.1 (.inl hnd.1)).trans hv⟩
        have := hok.1
        rw [run_some hc] at this
        exact this
    · rw [ite_eq_right hx] at hv
      have h1 : (doCmd W p (.run y)).1.kidAt x = p.kidAt x := congrArg Prod.fst hv
      have h2 : (doCmd W p (.run y)).1.logAt x = p.logAt x := congrArg Prod.snd hv
      refine ⟨fun h => ?_, fun hm c hc => ?_⟩
      · refine (ih.1 ?_).trans hv
        rcases h with h | h
        · exact .inl (fun hm => h (List.mem_cons_of_mem _ hm))
        · exact .inr (h1.trans h)
      · have hm : x ∈ ids := (List.mem_cons.mp hm).resolve_left hx
        have := ih.2 hm c (h1.trans hc)
        rw [h2] at this
        exact this

/-- The complete destruction of the effects `xs`. -/
theorem tearAll_view (live : Bool) : ∀ (xs : List (Nat × Nat)) (p : Page V H), (tearAll W live xs p).2 = none →
    (tearAll W live xs p).1.view x = if x ∈ xs then tear W (p.view x) else p.view x
  | [], _, _ => by simp [tearAll]
  | y :: xs, p, h => by
    have hv := destroy_view (W := W) p y x
    have go : ∀ q : Page V H, q.view x = (doCmd W p (.destroy y)).1.view x → (tearAll W live xs q).2 = none →
        (tearAll W live xs q).1.view x = if x ∈ y :: xs then tear W (p.view x) else p.view x := by
      intro q hq hn
      rw [tearAll_view live xs q hn, hq, hv]
      by_cases hx : x = y
      · subst hx
        by_cases hm : x ∈ xs <;> simp [hm, tear, evClean]
      · simp [hx]
    unfold tearAll at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i hr; exact go _ rfl h
    · rename_i v hr
      split at h
      · rename_i hl; rw [ite_eq_left hl]
        exact go { (doCmd W p (.destroy y)).1 with handled := (doCmd W p (.destroy y)).1.handled ++ [v] } rfl h
      · cases h
    · cases h

end

end SvelteRender.Pkg14ElementDirectives08
