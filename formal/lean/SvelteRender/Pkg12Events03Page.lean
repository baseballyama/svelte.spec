/-
  Annex D.6 (SvelteRender), work package 12-events-03: what each operation on a page does to the listeners
  and delegated handlers that come from one attribute or key of one element.

  * `slot D x s` are the listeners of the node `x` whose handler comes from `s`; `delOf D x t` is the
    delegated handler of `x` for the type `t`.
  * `keep_other`: the operations on the tree, on the roots and of user code change neither.
  * `attach_spec` (sec-attacheventattribute) and `spread_spec` (sec-applyspreadeventhandler): the exact
    change that attaching one event attribute, or applying one key, makes.
-/
import SvelteRender.Pkg12Events03Names

namespace SvelteRender.Pkg12Events03

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02

variable {U : Type}

/-- The listener is a managed listener whose handler comes from `s`. -/
def isFrom (s : Src) (l : PLis U) : Bool := match l.lis with
  | .managed _ _ h => h.src == s
  | _ => false

/-- The managed listeners of the node `x` whose handler comes from `s`. -/
def slot (D : Page U) (x : Nat) (s : Src) : List (PLis U) := (D.ls x).filter (isFrom s)

/-- The delegated handler of the node `x` for the type `t` (sec-setdelegatedhandler). -/
def delOf (D : Page U) (x : Nat) (t : String) : Option (H U) := (D.doc.nd x).dels.lookup t

/-- A source that is an event attribute of an element or a key of a merged object. -/
def ofElement : Src → Bool
  | .attr .. | .spread .. => true
  | _ => false

/-- The listeners and delegated handlers of `x` that come from its attributes or keys, and its merged
    object, are the same on both pages. -/
structure Keeps (D D' : Page U) (x : Nat) : Prop where
  slot : ∀ s, ofElement s = true → slot D' x s = slot D x s
  del : ∀ t, delOf D' x t = delOf D x t
  merged : D'.merged x = D.merged x
  elem : IsElement D.doc x → IsElement D'.doc x

theorem Keeps.rfl' {D : Page U} {x : Nat} : Keeps D D x := ⟨fun _ _ => rfl, fun _ => rfl, rfl, id⟩

theorem Keeps.trans {D D' D'' : Page U} {x : Nat} (h : Keeps D D' x) (h' : Keeps D' D'' x) :
    Keeps D D'' x :=
  ⟨fun s hs => (h'.slot s hs).trans (h.slot s hs), fun t => (h'.del t).trans (h.del t),
    h'.merged.trans h.merged, fun e => h'.elem (h.elem e)⟩

/-! ## Delegation listeners -/

theorem addRootP_from (ls : List (PLis U)) (t : String) (s : Src) :
    (addRootP ls t).filter (isFrom s) = ls.filter (isFrom s) := by
  unfold addRootP
  split
  · rfl
  · simp [List.filter_append, isFrom]

theorem addRootsP_from (s : Src) : ∀ (ts : List String) (ls : List (PLis U)),
    (ts.foldl addRootP ls).filter (isFrom s) = ls.filter (isFrom s)
  | [], _ => rfl
  | t :: ts, ls => by rw [List.foldl_cons, addRootsP_from s ts, addRootP_from]

theorem listenLs_from (roots : List Nat) (ls : Nat → List (PLis U)) (ts : List String) (x : Nat) (s : Src) :
    (listenLs roots ls ts x).filter (isFrom s) = (ls x).filter (isFrom s) := by
  unfold listenLs
  split
  · exact addRootsP_from s ts _
  · rfl

theorem unlistenLs_from (roots : List Nat) (ls : Nat → List (PLis U)) (x : Nat) (s : Src) :
    (unlistenLs roots ls x).filter (isFrom s) = (ls x).filter (isFrom s) := by
  unfold unlistenLs
  split
  · rfl
  · rw [List.filter_filter]
    apply List.filter_congr
    intro l _
    obtain ⟨l, _⟩ := l
    cases l <;> simp [isFrom, isRootAny]

theorem register_keeps (D : Page U) (t : String) (x : Nat) : Keeps D (D.register t) x where
  slot s _ := by
    show ((D.register t).ls x).filter _ = _
    unfold Page.register
    simp only
    split
    · rfl
    · exact listenLs_from ..
  del u := by unfold delOf; rw [show ((D.register t).doc.nd x).dels = _ from (register_nd D.doc t x).2.2.1]
  merged := rfl
  elem h := by
    have e := register_nd D.doc t x
    exact ⟨h.1, by rw [show (D.register t).doc.size = _ from e.2.2.2.2.2.1]; exact h.2.1,
      by rw [show ((D.register t).doc.nd x).host = _ from e.2.1]; exact h.2.2⟩

/-! ## The operations of user code -/

/-- An operation that keeps the listeners of `x`. -/
theorem keeps_of {D D' : Page U} {x : Nat} (h1 : D'.ls x = D.ls x)
    (h2 : (D'.doc.nd x).dels = (D.doc.nd x).dels) (h3 : D'.merged x = D.merged x)
    (h4 : (D'.doc.nd x).host = (D.doc.nd x).host) (h5 : D.doc.size ≤ D'.doc.size) : Keeps D D' x :=
  ⟨fun s _ => by unfold Pkg12Events03.slot; rw [h1], fun t => by unfold delOf; rw [h2], h3,
    fun e => ⟨e.1, Nat.lt_of_lt_of_le e.2.1 h5, by rw [h4]; exact e.2.2⟩⟩

theorem upd_keeps (D : Page U) (o : Op (H U)) (y : Nat) (f : Nd (H U) → Nd (H U))
    (ho : o.run D.doc = D.doc.upd y f) (h1 : ∀ n, (f n).dels = n.dels) (h2 : ∀ n, (f n).host = n.host)
    (x : Nat) : Keeps D (D.move o) x := by
  unfold Page.move step
  split
  · rw [ho]
    refine keeps_of rfl ?_ rfl ?_ (Nat.le_refl _)
    · by_cases e : x = y
      · subst e; simp only [upd_self]; exact h1 _
      · simp only [upd_other _ _ e]
    · by_cases e : x = y
      · subst e; simp only [upd_self]; exact h2 _
      · simp only [upd_other _ _ e]
  · exact keeps_of rfl rfl rfl rfl (Nat.le_refl _)

/-- Adding a listener to `y`: a managed one from `h.src`, or a native one. -/
theorem addListener_spec (D : Page U) (m : Bool) (y : Nat) (t : String) (c : Bool) (p : Option Bool)
    (h : H U) (hy : y < D.doc.size) (x : Nat) :
    (∀ s, slot (D.addListener m y t c p h) x s =
      slot D x s ++ if x = y ∧ m = true ∧ h.src = s then [⟨.managed t c h, p⟩] else []) ∧
    (∀ u, delOf (D.addListener m y t c p h) x u = delOf D x u) ∧
    (D.addListener m y t c p h).merged = D.merged ∧
    (IsElement D.doc x → IsElement (D.addListener m y t c p h).doc x) := by
  unfold Page.addListener
  rw [ite_eq_left hy]
  have hd : ∀ (f : Nd (H U) → Nd (H U)), (∀ n, (f n).dels = n.dels) → (∀ n, (f n).host = n.host) →
      (((D.doc.upd y f).nd x).dels = (D.doc.nd x).dels ∧ ((D.doc.upd y f).nd x).host = (D.doc.nd x).host) := by
    intro f h1 h2
    by_cases e : x = y
    · subst e; rw [upd_self]; exact ⟨h1 _, h2 _⟩
    · rw [upd_other _ _ e]; exact ⟨rfl, rfl⟩
  have hrun : ∃ f : Nd (H U) → Nd (H U), (∀ n, (f n).dels = n.dels) ∧ (∀ n, (f n).host = n.host) ∧
      (if m then Op.managed y t c h else Op.native y t c h).run D.doc = D.doc.upd y f := by
    cases m with
    | true => exact ⟨fun n => { n with listeners := n.listeners ++ [.managed t c h] }, fun _ => rfl, fun _ => rfl, rfl⟩
    | false => exact ⟨fun n => { n with listeners := n.listeners ++ [.native t c h] }, fun _ => rfl, fun _ => rfl, rfl⟩
  obtain ⟨f, f1, f2, f3⟩ := hrun
  obtain ⟨d1, d2⟩ := hd f f1 f2
  refine ⟨fun s => ?_, fun u => ?_, rfl, fun e => ?_⟩
  · unfold slot updLs
    simp only
    by_cases e : x = y
    · subst e
      simp only [ite_true, List.filter_append, true_and]
      congr 1
      cases m with
      | true =>
        by_cases hs : h.src = s
        · simp [isFrom, hs]
        · simp [isFrom, hs]
      | false => simp [isFrom]
    · simp [e]
  · unfold delOf; simp only; rw [f3, d1]
  · refine ⟨e.1, ?_, ?_⟩
    · simp only; rw [f3]; exact e.2.1
    · simp only; rw [f3, d2]; exact e.2.2

theorem addListener_other (D : Page U) (m : Bool) (y : Nat) (t : String) (c : Bool) (p : Option Bool)
    (h : H U) (x : Nat) (hs : ofElement h.src = false) : Keeps D (D.addListener m y t c p h) x := by
  by_cases hy : y < D.doc.size
  · obtain ⟨a1, a2, a3, a4⟩ := addListener_spec D m y t c p h hy x
    refine ⟨fun s e => ?_, a2, by rw [a3], a4⟩
    rw [a1 s, ite_eq_right (by rintro ⟨_, _, rfl⟩; rw [hs] at e; cases e), List.append_nil]
  · unfold Page.addListener; rw [ite_eq_right hy]; exact Keeps.rfl'

/-- **The operations on the tree, on the delegation roots and of user code, and the event attributes of
    special elements, do not change what the attributes of an element attached** (event.attach.delegated,
    event.attach.direct, event.spread.delegated). -/
theorem keep_other (D : Page U) (o : POp U) (ho : isOther o = true) {x : Nat} (hx : x < D.doc.size) :
    Keeps D (pstep D o) x := by
  have hne : x ≠ D.doc.size := Nat.ne_of_lt hx
  cases o with
  | create =>
    refine keeps_of ?_ ?_ rfl ?_ (Nat.le_succ _)
    · simp [pstep, updLs, hne]
    · simp [pstep, Page.move, step, Op.ok, Op.run, hne]
    · simp [pstep, Page.move, step, Op.ok, Op.run, hne]
  | attachShadow h c =>
    simp only [pstep]
    split
    · rename_i ho
      refine keeps_of ?_ ?_ rfl ?_ ?_
      · simp [updLs, hne]
      · simp only [Page.move, step_ok ho]; simp [Op.run, hne]
      · simp only [Page.move, step_ok ho]; simp [Op.run, hne]
      · simp only [Page.move, step_ok ho]; exact Nat.le_succ _
    · exact Keeps.rfl'
  | insert y p => exact upd_keeps D _ y (fun n => { n with parent := some p }) rfl (fun _ => rfl) (fun _ => rfl) x
  | remove y => exact upd_keeps D _ y (fun n => { n with parent := none }) rfl (fun _ => rfl) (fun _ => rfl) x
  | disable y b => exact upd_keeps D _ y (fun n => { n with disabled := b }) rfl (fun _ => rfl) (fun _ => rfl) x
  | register t => exact register_keeps D t x
  | mount r =>
    simp only [pstep]
    split
    · rename_i ho
      have e := listen_nd { D.doc with roots := r :: D.doc.roots } D.doc.registered x
      refine ⟨fun s _ => listenLs_from .., fun t => ?_, rfl, fun h => ⟨h.1, ?_, ?_⟩⟩
      · unfold delOf; simp only [Page.move, step_ok ho, Op.run]; rw [e.2.2.1]
      · simp only [Page.move, step_ok ho]; exact h.2.1
      · simp only [Page.move, step_ok ho, Op.run]; rw [e.2.1]; exact h.2.2
    · exact Keeps.rfl'
  | unmount r =>
    simp only [pstep]
    split
    · rename_i ho
      refine ⟨fun s _ => unlistenLs_from .., fun t => ?_, rfl, fun h => ⟨h.1, ?_, ?_⟩⟩
      · unfold delOf; simp only [Page.move, step_ok ho, Op.run]; split <;> rfl
      · simp only [Page.move, step_ok ho]; exact h.2.1
      · simp only [Page.move, step_ok ho, Op.run]; split <;> exact h.2.2
    · exact Keeps.rfl'
  | attr => cases ho
  | spread => cases ho
  | special y n e =>
    simp only [pstep, Page.attach]
    split
    · exact Keeps.rfl'
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      exact addListener_other _ _ _ _ _ _ _ _ rfl
  | on y t c p u => exact addListener_other _ _ _ _ _ _ _ _ rfl
  | listen y t c p u => exact addListener_other _ _ _ _ _ _ _ _ rfl

/-! ## One event attribute -/

theorem lookup_setDel' {W : Type} (dels : List (String × W)) (t u : String) (g : Option W) :
    (setDel dels t g).lookup u = if u = t then g else dels.lookup u := by
  have hf : ∀ l : List (String × W), (l.filter (fun p => p.1 != t)).lookup u =
      if u = t then none else l.lookup u := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      obtain ⟨k, w⟩ := p
      by_cases hk : k = t
      · subst hk
        rw [List.filter_cons_of_neg (by simp), ih]
        by_cases hu : u = k
        · simp [hu]
        · have : (u == k) = false := by simpa using hu
          simp [hu, List.lookup, this]
      · rw [List.filter_cons_of_pos (by simpa using hk)]
        by_cases hu : u = k
        · subst hu; simp [List.lookup, hk]
        · have : (u == k) = false := by simpa using hu
          simp only [List.lookup, this, ih]
  unfold setDel
  cases g with
  | none => simp [hf]
  | some g =>
    by_cases hu : u = t
    · subst hu; simp
    · have : (u == t) = false := by simpa using hu
      simp [List.lookup, this, hf, hu]

/-- SetDelegatedHandler on an element (sec-setdelegatedhandler): it changes only the handler of the type
    of that element. -/
theorem setDelegated_spec (D : Page U) (y : Nat) (t : String) (g : Option (H U)) (hy : IsElement D.doc y)
    (x : Nat) :
    (∀ s, slot (D.setDelegated y t g) x s = slot D x s) ∧
    (∀ u, delOf (D.setDelegated y t g) x u = if x = y ∧ u = t then g else delOf D x u) ∧
    (D.setDelegated y t g).merged = D.merged ∧
    (IsElement D.doc x → IsElement (D.setDelegated y t g).doc x) := by
  have hok : (Op.delegate y t g).ok D.doc = true := by
    simp [Op.ok, hy.1, hy.2.1, hy.2.2]
  unfold Page.setDelegated
  rw [ite_eq_left hok]
  have e := register_nd (D.doc.upd y fun n => { n with dels := setDel n.dels t g }) t x
  refine ⟨fun s => ?_, fun u => ?_, rfl, fun h => ⟨h.1, ?_, ?_⟩⟩
  · by_cases hs : ofElement s = true
    · exact (register_keeps D t x).slot s hs
    · show ((D.register t).ls x).filter _ = _
      unfold Page.register
      simp only
      split
      · rfl
      · exact listenLs_from ..
  · unfold delOf
    simp only [Op.run]
    rw [e.2.2.1]
    by_cases h : x = y
    · subst h; rw [upd_self]; simp only [true_and]; exact lookup_setDel' ..
    · rw [upd_other _ _ h]; simp [h]
  · simp only [Op.run]; rw [e.2.2.2.2.2.1]; exact h.2.1
  · simp only [Op.run]; rw [e.2.1]
    by_cases h' : x = y
    · subst h'; rw [upd_self]; exact h.2.2
    · rw [upd_other _ _ h']; exact h.2.2

/-- The handler of an event attribute of the element `x` (sec-createhandlerfunction). -/
def attrH (x : Nat) (n : String) (e : HExpr U) : H U := ⟨.attr x n, createHandlerFunction e⟩

/-- The managed listener of an event attribute of the element `x` that is not delegated
    (sec-attacheventattribute step 4). -/
def attrLis (x : Nat) (n : String) (e : HExpr U) : PLis U :=
  ⟨.managed (eventAttributeTarget n).type (eventAttributeTarget n).capture (attrH x n e),
    passiveOption (eventAttributeTarget n).type⟩

/-- **AttachEventAttribute for one event attribute of a regular element** (event.attach.delegated,
    event.attach.direct, sec-attacheventattribute). When the type is a delegated event type and the name has
    no `capture` suffix, it sets the delegated handler of the element for the type, and adds no managed
    listener; otherwise it adds one managed listener to the element, for the type and the phase of
    EventAttributeTarget, and no delegated handler. Nothing else changes, on this and on other nodes. -/
theorem attach_spec (D : Page U) {y : Nat} (hy : IsElement D.doc y) {n : String}
    (hn : startsWithOn n = true) (e : HExpr U) (x : Nat) :
    (∀ s, slot (pstep D (.attr y n e)) x s =
      slot D x s ++ if x = y ∧ s = .attr y n ∧ delegates n = false then [attrLis y n e] else []) ∧
    (∀ u, delOf (pstep D (.attr y n e)) x u =
      if x = y ∧ delegates n = true ∧ u = (eventAttributeTarget n).type then some (attrH y n e)
      else delOf D x u) ∧
    (pstep D (.attr y n e)).merged = D.merged ∧
    (IsElement D.doc x → IsElement (pstep D (.attr y n e)).doc x) := by
  simp only [pstep, Page.attach, hn, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and, ite_true]
  cases hd : delegates n with
  | true =>
    unfold delegates at hd
    rw [ite_eq_left hd]
    obtain ⟨a1, a2, a3, a4⟩ := setDelegated_spec D y (eventAttributeTarget n).type (some (attrH y n e)) hy x
    refine ⟨fun s => ?_, fun u => ?_, a3, a4⟩
    · simp only [Bool.true_eq_false, and_false, ite_false, List.append_nil]; exact a1 s
    · simp only [true_and]; exact a2 u
  | false =>
    unfold delegates at hd
    rw [ite_eq_right (by rw [hd]; simp)]
    obtain ⟨a1, a2, a3, a4⟩ := addListener_spec D true y (eventAttributeTarget n).type
      (eventAttributeTarget n).capture (passiveOption (eventAttributeTarget n).type) (attrH y n e) hy.2.1 x
    refine ⟨fun s => ?_, fun u => ?_, a3, a4⟩
    · refine (a1 s).trans ?_
      congr 1
      by_cases h : x = y ∧ s = .attr y n
      · rw [ite_eq_left ⟨h.1, rfl, h.2.symm⟩, ite_eq_left ⟨h.1, h.2, rfl⟩]; rfl
      · rw [ite_eq_right (fun k => h ⟨k.1, k.2.2.symm⟩), ite_eq_right (fun k => h ⟨k.1, k.2.1⟩)]
    · simp only [Bool.false_eq_true, false_and, and_false, ite_false]; exact a2 u

/-! ## One key of a merged object -/

/-- The managed listener of the key `k` of the merged object of `x` (sec-applyspreadeventhandler
    steps 5 to 7). -/
def keyLis (x : Nat) (k : String) : PLis U :=
  ⟨.managed (eventAttributeTarget k).type (eventAttributeTarget k).capture ⟨.spread x k, .current x k⟩, none⟩

/-- What the key `k` with the value `v` attaches to the element `x`: the delegated handler `v`, or one
    managed listener that calls the current value; nothing for undefined or null. -/
def KeyOK (D : Page U) (x : Nat) (k : String) (v : Val U) : Prop :=
  if delegates k then
    delOf D x (eventAttributeTarget k).type =
        (if v.isNullish then none else some ⟨.spread x k, .value v⟩) ∧ slot D x (.spread x k) = []
  else slot D x (.spread x k) = if v.isNullish then [] else [keyLis x k]

theorem isSpreadLis_eq (x : Nat) (k : String) (l : PLis U) : isSpreadLis x k l.lis = isFrom (.spread x k) l := by
  obtain ⟨l, _⟩ := l
  cases l <;> rfl

theorem removeSpread_spec (D : Page U) (y : Nat) (k : String) (hy : y < D.doc.size) (x : Nat) :
    (∀ s, slot (D.removeSpread y k) x s = if x = y ∧ s = .spread y k then [] else slot D x s) ∧
    (∀ u, delOf (D.removeSpread y k) x u = delOf D x u) ∧
    (D.removeSpread y k).merged = D.merged ∧
    (IsElement D.doc x → IsElement (D.removeSpread y k).doc x) := by
  unfold Page.removeSpread
  rw [ite_eq_left hy]
  refine ⟨fun s => ?_, fun u => ?_, rfl, fun h => ⟨h.1, h.2.1, ?_⟩⟩
  · unfold slot updLs
    simp only
    by_cases e : x = y
    · subst e
      simp only [ite_true, true_and, List.filter_filter]
      split
      · rename_i hs
        subst hs
        rw [List.filter_eq_nil_iff]
        intro l _
        simp only [isSpreadLis_eq]
        cases isFrom (.spread x k) l <;> simp
      · rename_i hs
        apply List.filter_congr
        intro l _
        rw [isSpreadLis_eq]
        obtain ⟨l, _⟩ := l
        cases l with
        | managed t c h =>
          simp only [isFrom]
          by_cases h1 : h.src = s
          · have h2 : (h.src == Src.spread x k) = false := by rw [h1]; simpa using hs
            rw [h2]; simp
          · have : (h.src == s) = false := by simpa using h1
            rw [this]; simp
        | _ => simp [isFrom]
    · simp [e]
  · unfold delOf
    by_cases e : x = y
    · subst e; simp only [upd_self]
    · simp only [upd_other _ _ e]
  · by_cases e : x = y
    · subst e; simp only [upd_self]; exact h.2.2
    · simp only [upd_other _ _ e]; exact h.2.2

/-- **ApplySpreadEventHandler for one key** (event.spread.delegated, sec-applyspreadeventhandler): when the
    element has what the previous value of the key attaches (`KeyOK`), it has afterwards what the new value
    attaches: the delegated handler of the type when the type is a delegated event type and the key has no
    `capture` suffix, and otherwise one managed listener for the type and the phase of
    EventAttributeTarget. Nothing else changes on this node, and nothing on other nodes. -/
theorem spread_spec (D : Page U) {y : Nat} (hy : IsElement D.doc y) {k : String}
    (hk : startsWithOn k = true) (v : Val U) (hD : KeyOK D y k (D.merged y k)) :
    KeyOK (pstep D (.spread y k v)) y k v ∧
    (∀ x s, ¬ (x = y ∧ s = .spread y k) → slot (pstep D (.spread y k v)) x s = slot D x s) ∧
    (∀ x u, ¬ (x = y ∧ delegates k = true ∧ u = (eventAttributeTarget k).type) →
      delOf (pstep D (.spread y k v)) x u = delOf D x u) ∧
    (∀ x m, (pstep D (.spread y k v)).merged x m = if x = y ∧ m = k then v else D.merged x m) ∧
    (∀ x, IsElement D.doc x → IsElement (pstep D (.spread y k v)).doc x) := by
  simp only [pstep, Page.applySpread, hk, Bool.not_true, Bool.false_eq_true, ite_false]
  generalize hm : (fun z m => if z = y ∧ m = k then v else D.merged z m) = M
  have hM : ∀ x m, M x m = if x = y ∧ m = k then v else D.merged x m := fun x m => by rw [← hm]
  have s0 : ∀ x s, slot ({ D with merged := M } : Page U) x s = slot D x s := fun _ _ => rfl
  have d0 : ∀ x u, delOf ({ D with merged := M } : Page U) x u = delOf D x u := fun _ _ => rfl
  have e0 : ∀ x, IsElement D.doc x → IsElement ({ D with merged := M } : Page U).doc x := fun _ h => h
  cases hd : delegates k with
  | true =>
    have hd' := hd
    unfold delegates at hd'
    rw [ite_eq_left hd']
    have a := fun x => setDelegated_spec ({ D with merged := M } : Page U) y (eventAttributeTarget k).type
      (if v.isNullish then none else some ⟨.spread y k, .value v⟩) hy x
    unfold KeyOK at hD ⊢
    rw [ite_eq_left hd] at hD ⊢
    refine ⟨⟨?_, ?_⟩, fun x s _ => (a x).1 s, fun x u h => ?_, fun x m => ?_, fun x => (a x).2.2.2⟩
    · rw [(a y).2.1, ite_eq_left ⟨rfl, rfl⟩]
    · rw [(a y).1]; exact hD.2
    · rw [(a x).2.1, ite_eq_right (fun h' => h ⟨h'.1, rfl, h'.2⟩)]; rfl
    · rw [(a x).2.2.1]; exact hM x m
  | false =>
    have hd' := hd
    unfold delegates at hd'
    rw [ite_eq_right (by rw [hd']; simp)]
    unfold KeyOK at hD ⊢
    rw [ite_eq_right (by rw [hd]; simp)] at hD ⊢
    cases hp : (D.merged y k).isNullish with
    | false =>
      rw [hp] at hD
      simp only [Bool.not_false, ite_true]
      cases hv : v.isNullish with
      | false =>
        simp only [Bool.not_false, ite_true]
        exact ⟨hD, fun x s _ => rfl, fun x u _ => rfl, hM, e0⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have a := fun x => removeSpread_spec ({ D with merged := M } : Page U) y k hy.2.1 x
        refine ⟨?_, fun x s h => ?_, fun x u _ => (a x).2.1 u, fun x m => ?_, fun x => (a x).2.2.2⟩
        · rw [(a y).1, ite_eq_left ⟨rfl, rfl⟩]; rfl
        · rw [(a x).1, ite_eq_right h]; rfl
        · rw [(a x).2.2.1]; exact hM x m
    | true =>
      rw [hp] at hD
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      cases hv : v.isNullish with
      | true => exact ⟨hD, fun x s _ => rfl, fun x u _ => rfl, hM, e0⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have a := fun x => addListener_spec ({ D with merged := M } : Page U) true y
          (eventAttributeTarget k).type (eventAttributeTarget k).capture none
          ⟨.spread y k, .current y k⟩ hy.2.1 x
        refine ⟨?_, fun x s h => ?_, fun x u _ => (a x).2.1 u, fun x m => ?_, fun x => (a x).2.2.2⟩
        · rw [(a y).1, ite_eq_left ⟨rfl, rfl, rfl⟩, s0, hD]; rfl
        · rw [(a x).1, ite_eq_right (fun h' => h ⟨h'.1, h'.2.2.symm⟩), List.append_nil]; rfl
        · rw [(a x).2.2.1]; exact hM x m

end SvelteRender.Pkg12Events03
