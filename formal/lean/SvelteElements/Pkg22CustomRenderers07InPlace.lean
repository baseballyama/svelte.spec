/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-07": content with crossings against the same content in
  place (renderer.cross.boundary, sec-crossrenderers-requirements).

  `life` is a mount and the updates after it, as the command runs them. `own r t` is the template `t` when every component and
  snippet belongs to `r`, so that nothing crosses. `life_in_place`: both show the same texts, elements, blocks and boundary
  states after every sequence of updates, and the same exception leaves them; what a boundary shows says which
  exception it handled, so the boundary that handles an exception is the same.
-/
import SvelteElements.Pkg22CustomRenderers07Pure

namespace SvelteElements.Pkg22CustomRenderers07

open SvelteElements

set_option autoImplicit false

variable {E : Type}

/-! ## Runs -/

/-- Updates to the scopes, one after the other, until one throws. -/
def ups (P : Answers) (r : Rd) : List E → Inst E → World → Out E
  | [], i, w => ⟨w, i, none⟩
  | σ :: l, i, w =>
    let o := upd P i r σ w
    match o.err with
    | some e => ⟨o.w, o.i, some e⟩
    | none => ups P r l o.i o.w

/-- **A mount and the updates after it** (`mount`, `upd`), until one throws. -/
def life (P : Answers) (t : Tm E) (r : Rd) (σ : E) (target : Nat) (anchor : Option Nat) (l : List E) (w : World) : Out E :=
  let o := (mount P t r σ target anchor w).2
  match o.err with
  | some e => ⟨o.w, o.i, some e⟩
  | none => ups P r l o.i o.w

/-- The anchor of a mount, and the world where it is in the tree: the given one, or a new marker at the end of the target. -/
def anchored (r : Rd) (target : Nat) (anchor : Option Nat) (w : World) : Nat × World :=
  match anchor with
  | some a => (a, w)
  | none => (w.next, (w.new r cm).app r target w.next)

theorem mount_eq (P : Answers) (t : Tm E) (r : Rd) (σ : E) (target : Nat) (anchor : Option Nat) (w : World) :
    (mount P t r σ target anchor w).2 =
      match (mk P t r σ (anchored r target anchor w).1 (anchored r target anchor w).2).err with
      | none => mk P t r σ (anchored r target anchor w).1 (anchored r target anchor w).2
      | some e => ⟨kill (mk P t r σ (anchored r target anchor w).1 (anchored r target anchor w).2).i r
          (mk P t r σ (anchored r target anchor w).1 (anchored r target anchor w).2).w, .nil, some e⟩ := by
  unfold mount anchored
  cases anchor with
  | some a => dsimp only; cases (mk P t r σ a w).err <;> rfl
  | none => dsimp only; cases (mk P t r σ w.next ((w.new r cm).app r target w.next)).err <;> rfl

/-- The same without stores. -/
def pups : List E → Inst E → POut E
  | [], i => ⟨i, none⟩
  | σ :: l, i => match (pupd i σ).err with
    | some e => ⟨(pupd i σ).i, some e⟩
    | none => pups l (pupd i σ).i

def plife (t : Tm E) (σ : E) (l : List E) : POut E := match (pmk t σ).err with
  | some e => ⟨.nil, some e⟩
  | none => pups l (pmk t σ).i

/-- The scope after the updates. -/
def last (σ : E) (l : List E) : E := l.getLast?.getD σ

theorem last_cons (σ σ' : E) (l : List E) : last σ (σ' :: l) = last σ' l := by simp [last, List.getLast?_cons]

theorem ups_of (P : Answers) {r : Rd} {t : Tm E} : ∀ (l : List E) (σ : E) (i : Inst E) (w : World), Of r t σ i → (ups P r l i w).err = none →
    Of r t (last σ l) (ups P r l i w).i
  | [], _, _, _, h, _ => h
  | σ' :: l, σ, i, w, h, he => by
    unfold ups at he ⊢
    dsimp only at he ⊢
    cases e : (upd P i r σ' w).err with
    | some e' => rw [e] at he; cases he
    | none =>
      rw [e] at he
      rw [last_cons]
      exact ups_of P l σ' _ _ (upd_of P h e) he

theorem ups_pure {P : Answers} (hP : Connects P) {r : Rd} {t : Tm E} (hl : Linked r t) : ∀ (l : List E) (σ : E) (i : Inst E) (w : World), Of r t σ i →
    norm (ups P r l i w).i = (pups l (norm i)).i ∧ (ups P r l i w).err = (pups l (norm i)).err
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | σ' :: l, σ, i, w, h => by
    obtain ⟨h1, h2⟩ := (upd_pure_both hP i r (of_linked h hl)).1 σ' w
    unfold ups pups
    dsimp only
    rw [← h1, ← h2]
    cases e : (upd P i r σ' w).err with
    | some e' => exact ⟨rfl, rfl⟩
    | none => exact ups_pure hP hl l σ' _ _ (upd_of P h e)

theorem life_pure {P : Answers} (hP : Connects P) {r : Rd} {t : Tm E} (hl : Linked r t) (σ : E) (target : Nat) (anchor : Option Nat) (l : List E) (w : World) :
    norm (life P t r σ target anchor l w).i = (plife t σ l).i ∧ (life P t r σ target anchor l w).err = (plife t σ l).err := by
  unfold life
  rw [mount_eq]
  generalize (anchored r target anchor w).1 = a
  generalize (anchored r target anchor w).2 = w1
  obtain ⟨h1, h2⟩ := mk_pure hP t r a σ w1 hl
  unfold plife
  rw [← h1, ← h2]
  cases e : (mk P t r σ a w1).err with
  | some e' => exact ⟨rfl, rfl⟩
  | none =>
    dsimp only
    rw [e]
    exact ups_pure hP hl l σ _ _ (mk_of P t r _ σ _ e)

/-! ## The same templates in one renderer -/

/-- An instance whose templates have their components and snippets in the renderer `r`. -/
def ownI (r : Rd) : Inst E → Inst E
  | .seq a b => .seq (ownI r a) (ownI r b)
  | .elem n m name k => .elem n m name (ownI r k)
  | .here props k => .here props (ownI r k)
  | .cross c props k => .cross c props (ownI r k)
  | .cond m b c x y k => .cond m b c (own r x) (own r y) (ownI r k)
  | .each m items t its => .each m items (own r t) (ownI r its)
  | .item key a rest => .item key (ownI r a) (ownI r rest)
  | .bnd m h arg f p t s k q => .bnd m h arg (own r f) (own r p) (own r t) s (ownI r k) (ownI r q)
  | i => i

theorem busy_own (r : Rd) (i : Inst E) : busy (ownI r i) = busy i := by
  induction i <;> simp_all [ownI, busy]

theorem look_own (r : Rd) (i : Inst E) : look (ownI r i) = look i := by
  induction i <;> simp_all [ownI, look]

/-- The result with these templates. -/
def POut.own (r : Rd) (o : POut E) : POut E := ⟨ownI r o.i, o.err⟩

def ownL (r : Rd) (l : List (String × Inst E)) : List (String × Inst E) := l.map fun x => (x.1, ownI r x.2)

theorem own_ofL (r : Rd) : ∀ l : List (String × Inst E), ownI r (ofL l) = ofL (ownL r l)
  | [] => rfl
  | (k, a) :: l => by simp only [ofL, ownI, ownL, List.map_cons, own_ofL r l]

theorem own_toL (r : Rd) (i : Inst E) : toL (ownI r i) = ownL r (toL i) := by
  induction i with
  | item k a rest _ ih => simp only [ownI, toL, ownL, List.map_cons, ih]
  | _ => rfl

theorem ownL_append (r : Rd) (A B : List (String × Inst E)) : ownL r (A ++ B) = ownL r A ++ ownL r B := by simp [ownL]

theorem pull_own (r : Rd) (key : String) : ∀ l : List (String × Inst E), pull key (ownL r l) = (pull key l).map fun x => (ownI r x.1, ownL r x.2)
  | [] => rfl
  | (k, a) :: l => by
    have ih := pull_own r key l
    simp only [ownL] at ih
    simp only [ownL, List.map_cons, pull, ih]
    by_cases e : k = key
    · simp [e]
    · simp only [e, ite_false]; cases pull key l <;> rfl

theorem parr_own (r : Rd) {go go' : E → POut E} (h : ∀ σ, go' σ = (go σ).own r) : ∀ (l : List (String × E)) (rem done : List (String × Inst E)),
    parr go' l (ownL r rem) (ownL r done) = ⟨ownL r (parr go l rem done).l, (parr go l rem done).err⟩
  | [], rem, done => by simp only [parr, ownL_append]
  | (key, σ) :: l, rem, done => by
    unfold parr
    rw [pull_own, h σ]
    cases pull key rem with
    | some x =>
      have := parr_own r h l x.2 (done ++ [(key, x.1)])
      rw [ownL_append] at this
      exact this
    | none =>
      dsimp only [Option.map_none, POut.own]
      cases (go σ).err with
      | some e => simp only [ownL_append]; rfl
      | none =>
        have := parr_own r h l rem (done ++ [(key, (go σ).i)])
        rw [ownL_append] at this
        exact this

theorem pcaught_own (r : Rd) {go go' : E → POut E} (hg : ∀ σ, go' σ = (go σ).own r) (σ : E) (h : Props) (arg : Err → E → E) (f p t : Tm E) (s : Shown)
    (k q : Inst E) (e : Err) :
    pcaught go' σ h arg (own r f) (own r p) (own r t) s (ownI r k) (ownI r q) e = (pcaught go σ h arg f p t s k q e).own r := by
  unfold pcaught
  rw [hg]
  by_cases hA : h.able = true
  · by_cases hF : h.failed = true
    · simp only [hA, hF, ite_true]; rfl
    · simp only [hA, hF]; rfl
  · simp only [hA]; rfl

theorem pmk_own (r : Rd) (t : Tm E) : ∀ σ : E, pmk (own r t) σ = (pmk t σ).own r := by
  induction t with
  | nil => intro σ; rfl
  | seq x y ihx ihy =>
    intro σ
    unfold own pmk
    rw [ihx, ihy]
    dsimp only [POut.own]
    cases (pmk x σ).err <;> rfl
  | text e => intro σ; unfold own pmk; cases e σ <;> rfl
  | wait e =>
    intro σ
    unfold own pmk
    cases e σ with
    | none => rfl
    | some x => cases x <;> rfl
  | elem name k ih => intro σ; unfold own pmk; rw [ih]; rfl
  | place g props k ih => intro σ; unfold own pmk; rw [ih]; rfl
  | cond c x y ihx ihy =>
    intro σ
    unfold own pmk
    cases c σ with
    | error e => rfl
    | ok b => cases b with
      | true => dsimp only; rw [ihx]; rfl
      | false => dsimp only; rw [ihy]; rfl
  | each items k ih =>
    intro σ
    unfold own pmk
    cases items σ with
    | error e => rfl
    | ok l =>
      by_cases hn : (l.map (·.1)).Nodup
      · have := parr_own r ih l [] []
        simp only [hn, ite_true]
        rw [show (ownL r [] : List (String × Inst E)) = [] from rfl] at this
        rw [this]
        simp only [POut.own, ownI, own_ofL]
      · simp only [hn]; rfl
  | bnd h arg f p k ihf ihp ihk =>
    intro σ
    unfold own pmk
    rw [ihk, ihp]
    dsimp only [POut.own]
    simp only [busy_own]
    cases (pmk k σ).err with
    | some e => exact pcaught_own r ihf σ h arg f p k .ok (pmk k σ).i .nil e
    | none =>
      dsimp only
      by_cases hw : (h.pending && busy (pmk k σ).i) = true
      · simp only [hw, ite_true]
        cases (pmk p σ).err with
        | some e => exact pcaught_own r ihf σ h arg f p k (.wait 0) (pmk k σ).i (pmk p σ).i e
        | none => rfl
      · simp only [hw]; rfl

theorem pupd_own (r : Rd) (i : Inst E) : (∀ σ : E, pupd (ownI r i) σ = (pupd i σ).own r) ∧
    ∀ l : List (String × E), pupdIts (ownI r i) l = ⟨ownL r (pupdIts i l).l, (pupdIts i l).err⟩ := by
  induction i with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | seq a b iha ihb =>
    refine ⟨fun σ => ?_, fun _ => rfl⟩
    unfold ownI pupd
    rw [iha.1, ihb.1]
    dsimp only [POut.own]
    cases (pupd a σ).err <;> rfl
  | text n s e => refine ⟨fun σ => ?_, fun _ => rfl⟩; unfold ownI pupd; cases e σ <;> rfl
  | wait n s b e =>
    refine ⟨fun σ => ?_, fun _ => rfl⟩
    unfold ownI pupd
    cases e σ with
    | none => rfl
    | some x => cases x <;> rfl
  | elem n m name k ih => refine ⟨fun σ => ?_, fun _ => rfl⟩; unfold ownI pupd; rw [ih.1]; rfl
  | here props k ih => refine ⟨fun σ => ?_, fun _ => rfl⟩; unfold ownI pupd; rw [ih.1]; rfl
  | cross c props k ih => refine ⟨fun σ => ?_, fun _ => rfl⟩; unfold ownI pupd; rw [ih.1]; rfl
  | cond m b c x y k ih =>
    refine ⟨fun σ => ?_, fun _ => rfl⟩
    unfold ownI pupd
    cases c σ with
    | error e => rfl
    | ok b' =>
      by_cases hb : b' = b
      · simp only [hb, ite_true]; rw [ih.1]; rfl
      · simp only [hb, ite_false]
        cases b' with
        | true => simp only [ite_true]; rw [pmk_own]; rfl
        | false => simp only [Bool.false_eq_true, ite_false]; rw [pmk_own]; rfl
  | each m items t its ih =>
    refine ⟨fun σ => ?_, fun _ => rfl⟩
    unfold ownI pupd
    cases items σ with
    | error e => rfl
    | ok l =>
      by_cases hn : (l.map (·.1)).Nodup
      · simp only [hn, ite_true]
        rw [ih.2 l]
        dsimp only
        cases (pupdIts its l).err with
        | some e => simp only [POut.own, ownI, own_ofL]
        | none =>
          have := parr_own r (pmk_own r t) l (pupdIts its l).l []
          rw [show (ownL r [] : List (String × Inst E)) = [] from rfl] at this
          dsimp only
          rw [this]
          simp only [POut.own, ownI, own_ofL]
      · simp only [hn]; rfl
  | item key a rest iha ihr =>
    refine ⟨fun _ => rfl, fun l => ?_⟩
    unfold ownI pupdIts
    cases l.lookup key with
    | none => exact ihr.2 l
    | some σ =>
      dsimp only
      rw [iha.1, ihr.2, own_toL]
      dsimp only [POut.own]
      cases (pupd a σ).err <;> rfl
  | bnd m h arg f p t s k q ihk ihq =>
    refine ⟨fun σ => ?_, fun _ => rfl⟩
    unfold ownI pupd
    rw [ihk.1, ihq.1]
    dsimp only [POut.own]
    simp only [busy_own]
    cases (pupd k (shownScope arg σ s)).err with
    | some e => exact pcaught_own r (pmk_own r f) σ h arg f p t s _ q e
    | none =>
      cases s with
      | wait v =>
        dsimp only
        by_cases hb : busy (pupd k (shownScope arg σ (.wait v))).i = true
        · simp only [hb, ite_true]; rfl
        · simp only [hb]; rfl
      | ok => rfl
      | failed e => rfl

theorem pups_own (r : Rd) : ∀ (l : List E) (i : Inst E), pups l (ownI r i) = (pups l i).own r
  | [], _ => rfl
  | σ :: l, i => by
    unfold pups
    rw [(pupd_own r i).1]
    dsimp only [POut.own]
    cases (pupd i σ).err with
    | some e => rfl
    | none => exact pups_own r l _

theorem plife_own (r : Rd) (t : Tm E) (σ : E) (l : List E) : plife (own r t) σ l = (plife t σ l).own r := by
  unfold plife
  rw [pmk_own]
  dsimp only [POut.own]
  cases (pmk t σ).err with
  | some e => rfl
  | none => exact pups_own r l _

/-- **Crossings change nothing in what is shown and in where an exception goes** (renderer.cross.boundary): after a mount and any
    updates, content whose components and snippets belong to any renderers that connect shows what the same content shows
    in place, with everything in one renderer `r0`: the same texts, elements and blocks, and each boundary the same of
    its three states, `failed` with the same exception. And the same exception leaves both, if any. -/
theorem life_in_place {P P0 : Answers} (hP : Connects P) (hP0 : Connects P0) {r : Rd} (r0 : Rd) {t : Tm E} (hl : Linked r t) (σ : E) (l : List E)
    (target target0 : Nat) (anchor anchor0 : Option Nat) (w w0 : World) :
    look (life P t r σ target anchor l w).i = look (life P0 (own r0 t) r0 σ target0 anchor0 l w0).i ∧
      (life P t r σ target anchor l w).err = (life P0 (own r0 t) r0 σ target0 anchor0 l w0).err := by
  obtain ⟨h1, h2⟩ := life_pure hP hl σ target anchor l w
  obtain ⟨h3, h4⟩ := life_pure hP0 (own_linked r0 t) σ target0 anchor0 l w0
  rw [plife_own] at h3 h4
  constructor
  · rw [← look_norm, h1, ← look_norm (life P0 (own r0 t) r0 σ target0 anchor0 l w0).i, h3]
    exact (look_own r0 _).symm
  · rw [h2, h4]; rfl

end SvelteElements.Pkg22CustomRenderers07
