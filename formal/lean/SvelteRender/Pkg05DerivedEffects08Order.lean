/-
  Annex D.6 (SvelteRender), package 05-derived-effects-08: the order of the events of a phase
  (effect.order.component, effect.pre.timing): in tree order, the events of the `$effect.pre`s and roots of an
  instance come before those of its template and of the components that the template renders, and the
  events of the top-level `$effect`s of the instance come after them.
-/
import SvelteRender.Pkg05DerivedEffects08Inv

namespace SvelteRender.Pkg05DerivedEffects08

set_option autoImplicit false

/-! ## The order of the parts of the instances -/

/-- The position of a part in its instance. -/
def Zone.rank : Zone → Nat
  | .early => 0
  | .tmpl => 1
  | .late => 2

/-- `q` is the place of a component that the template of `p` renders, directly or in another component. -/
def Below (p q : Path) : Prop := p <+: q ∧ p ≠ q

/-- The part `a` goes before the part `b` (effect.order.component):
    * in one instance: what the script creates at once, then the template, then the deferred `$effect`s;
    * `a` belongs to a component below the instance of `b`, and `b` is the part of the deferred `$effect`s;
    * `b` belongs to a component below the instance of `a`, and `a` is the part that the script creates at
      once. -/
def Bef (a b : Tag) : Prop :=
  (a.p = b.p ∧ a.z.rank < b.z.rank) ∨ (Below b.p a.p ∧ b.z = .late) ∨ (Below a.p b.p ∧ a.z = .early)

/-- No event stands after an event whose part it goes before. -/
def Ord (evs : List Ev) : Prop := evs.Pairwise fun x y => ¬ Bef y.tag x.tag

theorem Ord.after {evs xs ys : List Ev} {x y : Ev} (h : Ord evs) (e : evs = xs ++ x :: ys) (hy : y ∈ ys) :
    ¬ Bef y.tag x.tag := by
  subst e
  exact (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 y hy

theorem ord_append {a b : List Ev} (ha : Ord a) (hb : Ord b) (h : ∀ x ∈ a, ∀ y ∈ b, ¬ Bef y.tag x.tag) :
    Ord (a ++ b) := List.pairwise_append.mpr ⟨ha, hb, h⟩

theorem bef_irrefl (t : Tag) : ¬ Bef t t := by
  rintro (⟨_, h⟩ | ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩)
  · exact Nat.lt_irrefl _ h
  · exact h rfl
  · exact h rfl

/-! ## The events of one place -/

/-- All events belong to `t`. -/
def AllT (t : Tag) (evs : List Ev) : Prop := ∀ e ∈ evs, e.tag = t

theorem AllT.append {t : Tag} {a b : List Ev} (h : AllT t a) (k : AllT t b) : AllT t (a ++ b) :=
  fun e he => (List.mem_append.mp he).elim (h e) (k e)

theorem AllT.ord {t : Tag} : ∀ {evs : List Ev}, AllT t evs → Ord evs
  | [], _ => List.Pairwise.nil
  | _ :: _, h => List.pairwise_cons.mpr ⟨fun y hy => by
      rw [h y (List.mem_cons_of_mem _ hy), h _ (List.mem_cons_self ..)]; exact bef_irrefl t,
      AllT.ord fun e he => h e (List.mem_cons_of_mem _ he)⟩

/-- The events of a template node at `L` of the instance `p`: of the template of `p`, or of components at
    or below `L`; in order. -/
def Good (p L : Path) (evs : List Ev) : Prop :=
  (∀ e ∈ evs, e.tag = ⟨p, .tmpl⟩ ∨ L <+: e.tag.p) ∧ Ord evs

/-- The same for the nodes of a fragment at `L` from position `i`. -/
def GoodF (p L : Path) (i : Nat) (evs : List Ev) : Prop :=
  (∀ e ∈ evs, e.tag = ⟨p, .tmpl⟩ ∨ ∃ j, i ≤ j ∧ L ++ [j] <+: e.tag.p) ∧ Ord evs

theorem goodF_nil (p L : Path) (i : Nat) : GoodF p L i [] := ⟨by simp, List.Pairwise.nil⟩
theorem good_nil (p L : Path) : Good p L [] := ⟨by simp, List.Pairwise.nil⟩

theorem good_text (p L : Path) (v : Nat) : Good p L [.text p v] :=
  ⟨by simp [Ev.tag], List.pairwise_singleton ..⟩

/-- Two different places of the content of a fragment have no order. -/
theorem prefix_pos {L q : Path} {i j : Nat} (h : L ++ [i] <+: q) (k : L ++ [j] <+: q) : i = j := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, hb⟩ := k
  simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append,
    List.cons.injEq] at hb
  exact hb.1.symm

theorem not_prefix {p L q : Path} {i : Nat} (hp : p <+: L) (h : L ++ [i] <+: q) : Below p q := by
  refine ⟨hp.trans ((List.prefix_append L [i]).trans h), ?_⟩
  rintro rfl
  have := hp.length_le; have := h.length_le
  simp at this; omega

/-- The event of a place `i` and one of another place `j` of the same fragment. -/
theorem places {p L : Path} (hp : p <+: L) {i j : Nat} (hij : i ≠ j) {x y : Tag}
    (hx : x = ⟨p, .tmpl⟩ ∨ L ++ [i] <+: x.p) (hy : y = ⟨p, .tmpl⟩ ∨ L ++ [j] <+: y.p) : ¬ Bef y x := by
  have lem : ∀ {k : Nat} {t : Tag}, L ++ [k] <+: t.p → ¬ Bef ⟨p, .tmpl⟩ t ∧ ¬ Bef t ⟨p, .tmpl⟩ := by
    intro k t h
    have b := not_prefix hp h
    constructor
    · rintro (⟨h1, _⟩ | ⟨⟨h1, h2⟩, _⟩ | ⟨_, h1⟩)
      · exact b.2 h1
      · exact h2 (h1.eq_of_length_le b.1.length_le)
      · cases h1
    · rintro (⟨h1, _⟩ | ⟨_, h1⟩ | ⟨⟨h1, h2⟩, _⟩)
      · exact b.2 h1.symm
      · cases h1
      · exact h2 (h1.eq_of_length_le b.1.length_le)
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact bef_irrefl _
  · exact (lem hy).2
  · exact (lem hx).1
  · rintro (⟨h1, _⟩ | ⟨⟨h1, _⟩, _⟩ | ⟨⟨h1, _⟩, _⟩)
    · exact hij (prefix_pos hx (h1 ▸ hy))
    · exact hij (prefix_pos (hx.trans h1) hy)
    · exact hij (prefix_pos hx (hy.trans h1))

theorem goodF_cons {p L : Path} (hp : p <+: L) {i : Nat} {a b : List Ev} (ha : Good p (L ++ [i]) a)
    (hb : GoodF p L (i + 1) b) : GoodF p L i (a ++ b) := by
  refine ⟨fun e he => ?_, ord_append ha.2 hb.2 fun x hx y hy => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact (ha.1 e he).imp id fun h => ⟨i, Nat.le_refl _, h⟩
    · exact (hb.1 e he).imp id fun ⟨j, h1, h2⟩ => ⟨j, by omega, h2⟩
  · rcases hb.1 y hy with h | ⟨j, h1, h2⟩
    · exact places hp (i := i) (j := i + 1) (by omega) (ha.1 x hx) (.inl h)
    · exact places hp (i := i) (j := j) (by omega) (ha.1 x hx) (.inr h2)

/-- An instance: its early effects, its template, its deferred effects. -/
theorem good_inst {p L : Path} {a b c : List Ev} (ha : AllT ⟨L, .early⟩ a) (hb : GoodF L L 0 b)
    (hc : AllT ⟨L, .late⟩ c) : Good p L (a ++ b ++ c) := by
  have hb' : ∀ e ∈ b, e.tag = ⟨L, .tmpl⟩ ∨ Below L e.tag.p := fun e he =>
    (hb.1 e he).imp id fun ⟨_, _, h⟩ => not_prefix (List.prefix_refl L) h
  have anti : ∀ {q : Path}, Below L q → ¬ Below q L := fun h k => k.2 (k.1.eq_of_length_le h.1.length_le)
  refine ⟨fun e he => .inr ?_, ord_append (ord_append ha.ord hb.2 ?_) hc.ord ?_⟩
  · simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · rw [ha e he]; exact List.prefix_refl L
    · rcases hb' e he with h | h
      · rw [h]; exact List.prefix_refl L
      · exact h.1
    · rw [hc e he]; exact List.prefix_refl L
  · intro x hx y hy
    rw [ha x hx]
    rcases hb' y hy with h | h
    · rw [h]; rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
      · simp [Zone.rank] at h
      · cases h
      · cases h
    · rintro (⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩)
      · exact h.2 h1.symm
      · cases h1
      · exact anti h h1
  · intro x hx y hy
    rw [hc y hy]
    rcases List.mem_append.mp hx with hx | hx
    · rw [ha x hx]; rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
      · simp [Zone.rank] at h
      · cases h
      · cases h
    · rcases hb' x hx with h | h
      · rw [h]; rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
        · simp [Zone.rank] at h
        · cases h
        · cases h
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩)
        · exact h.2 h1
        · exact anti h h1
        · cases h1

theorem good_arm {p L : Path} {on : Bool} {evs : List Ev} (h : GoodF p (arm L on) 0 evs) : Good p L evs :=
  ⟨fun e he => (h.1 e he).imp id fun ⟨_, _, k⟩ =>
    (List.prefix_append L _).trans ((List.prefix_append _ _).trans k), h.2⟩

theorem good_swap {p L : Path} (hp : p <+: L) {on on' : Bool} (hne : on ≠ on') {x y : List Ev}
    (hx : GoodF p (arm L on) 0 x) (hy : GoodF p (arm L on') 0 y) : Good p L (x ++ y) := by
  have w : ∀ {o : Bool} {z : List Ev}, GoodF p (arm L o) 0 z →
      ∀ e ∈ z, e.tag = ⟨p, .tmpl⟩ ∨ L ++ [if o then 0 else 1] <+: e.tag.p := fun h e he =>
    (h.1 e he).imp id fun ⟨_, _, k⟩ => (List.prefix_append _ _).trans k
  refine ⟨fun e he => ?_, ord_append hx.2 hy.2 fun a ha b hb => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact (good_arm hx).1 e he
    · exact (good_arm hy).1 e he
  · refine places hp ?_ (w hx a ha) (w hy b hb)
    cases on <;> cases on' <;> simp_all

/-! ## The phases -/

theorem prefix_arm {p L : Path} (h : p <+: L) (on : Bool) : p <+: arm L on := h.trans (List.prefix_append _ _)

mutual
theorem instN_good (S : Store) (p : Path) : ∀ (t : Tm) (L : Path), p <+: L → Good p L (instN S p L t).1
  | .text e, L, _ => good_text p L _
  | .comp script body, L, _ => by
    simp only [instN]
    have := good_inst (p := p) (script_ok L script S).tag (instL_good S L body L 0 (List.prefix_refl L))
      (c := []) (by simp [AllT])
    simpa using this
  | .ifb f a b, L, h => by
    simp only [instN]
    split
    · exact good_arm (instL_good S p a _ 0 (prefix_arm h _))
    · exact good_arm (instL_good S p b _ 0 (prefix_arm h _))

theorem instL_good (S : Store) (p : Path) : ∀ (ts : List Tm) (L : Path) (i : Nat), p <+: L →
    GoodF p L i (instL S p L i ts).1
  | [], L, i, _ => goodF_nil p L i
  | t :: ts, L, i, h =>
    goodF_cons h (instN_good S p t _ (h.trans (List.prefix_append _ _))) (instL_good S p ts L (i + 1) h)
end

mutual
theorem stopN_tag {S : Store} {t : Tag} : ∀ (n : Node), EffN S t n → AllT t (stopN n)
  | .eff t' _ l _ ran _ _ kids, h => by
    simp only [stopN]
    refine (stopL_tag kids h.2.2).append ?_
    split
    · intro e he; rw [List.mem_singleton.mp he]; exact h.1
    · simp [AllT]
  | .root _, _ => by simp [stopN, AllT]
  | .text .., h => h.elim
  | .inst .., h => h.elim
  | .block .., h => h.elim

theorem stopL_tag {S : Store} {t : Tag} : ∀ (ns : List Node), EffL S t ns → AllT t (stopL ns)
  | [], _ => by simp [stopL, AllT]
  | n :: ns, h => (stopN_tag n h.1).append (stopL_tag ns h.2)
end

mutual
theorem stopN_good {S : Store} {p : Path} : ∀ (t : Tm) (L : Path) (n : Node), p <+: L → RepN S p L t n →
    Good p L (stopN n)
  | .text _, L, .text .., _, _ => good_nil p L
  | .comp _ body, L, .inst q a b c, _, h =>
    good_inst (stopL_tag a h.2.1) (stopL_good body L 0 b (List.prefix_refl L) h.2.2.1) (stopL_tag c h.2.2.2.1)
  | .ifb f a b, L, .block p' L' f' a' b' v on _ kids, hp, h => by
    obtain ⟨_, _, _, _, _, _, _, h8, h9⟩ := h
    cases on with
    | true => exact good_arm (stopL_good a _ 0 kids (prefix_arm hp _) (h8 rfl))
    | false => exact good_arm (stopL_good b _ 0 kids (prefix_arm hp _) (h9 rfl))
  | .text _, _, .eff .., _, h | .text _, _, .root _, _, h | .text _, _, .inst .., _, h
  | .text _, _, .block .., _, h => h.elim
  | .comp .., _, .eff .., _, h | .comp .., _, .root _, _, h | .comp .., _, .text .., _, h
  | .comp .., _, .block .., _, h => h.elim
  | .ifb .., _, .eff .., _, h | .ifb .., _, .root _, _, h | .ifb .., _, .text .., _, h
  | .ifb .., _, .inst .., _, h => h.elim

theorem stopL_good {S : Store} {p : Path} : ∀ (ts : List Tm) (L : Path) (i : Nat) (ns : List Node), p <+: L →
    RepL S p L i ts ns → GoodF p L i (stopL ns)
  | [], L, i, [], _, _ => goodF_nil p L i
  | t :: ts, L, i, n :: ns, hp, h => goodF_cons hp (stopN_good t _ n (hp.trans (List.prefix_append _ _)) h.1)
      (stopL_good ts L (i + 1) ns hp h.2)
  | [], _, _, _ :: _, _, h | _ :: _, _, _, [], _, h => h.elim
end

mutual
theorem travN_tag (S : Store) {t : Tag} : ∀ (n : Node), EffN S t n → AllT t (travN S n).1
  | .eff t' true l fn ran mark deps kids, h => by
    have ht : t' = t := h.1
    simp only [travN]
    split
    · refine (stopL_tag kids h.2.2).append fun e he => ?_
      rcases List.mem_cons.mp he with rfl | he
      · exact ht
      rcases List.mem_cons.mp he with rfl | he
      · exact ht
      · exact ((execL_ok _ fn S).tag e he).trans ht
    · exact travL_tag S kids h.2.2
  | .eff _ false _ _ _ _ _ kids, h => travL_tag S kids h.2.2
  | .root kids, h => travL_tag S kids h
  | .text .., h => h.elim
  | .inst .., h => h.elim
  | .block .., h => h.elim

theorem travL_tag (S : Store) {t : Tag} : ∀ (ns : List Node), EffL S t ns → AllT t (travL S ns).1
  | [], _ => by simp [travL, AllT]
  | n :: ns, h => (travN_tag S n h.1).append (travL_tag S ns h.2)
end

mutual
theorem travN_good (S : Store) {p : Path} : ∀ (t : Tm) (L : Path) (n : Node), p <+: L → RepN S p L t n →
    Good p L (travN S n).1
  | .text _, L, .text p' x deps v, _, h => by
    simp only [travN]
    split
    · rw [h.1]; exact good_text p L _
    · exact good_nil p L
  | .comp _ body, L, .inst q a b c, _, h =>
    good_inst (travL_tag S a h.2.1) (travL_good S body L 0 b (List.prefix_refl L) h.2.2.1)
      (travL_tag S c h.2.2.2.1)
  | .ifb f a b, L, .block p' L' f' a' b' v on _ kids, hp, h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    subst h1 h2 h3 h4 h5
    simp only [travN]
    split
    · cases on with
      | true => exact good_arm (travL_good S a' _ 0 kids (prefix_arm hp _) (h8 rfl))
      | false => exact good_arm (travL_good S b' _ 0 kids (prefix_arm hp _) (h9 rfl))
    · rename_i hc
      have hne : sel S f' ≠ on := fun e => hc (.inr e)
      cases on with
      | true =>
        have hs : sel S f' = false := by simpa using hne
        simp only [instB, hs, Bool.false_eq_true, ↓reduceIte]
        exact good_swap hp (by decide) (instL_good S p' b' _ 0 (prefix_arm hp _))
          (stopL_good a' _ 0 kids (prefix_arm hp _) (h8 rfl))
      | false =>
        have hs : sel S f' = true := by simpa using hne
        simp only [instB, hs, ↓reduceIte]
        exact good_swap hp (by decide) (instL_good S p' a' _ 0 (prefix_arm hp _))
          (stopL_good b' _ 0 kids (prefix_arm hp _) (h9 rfl))
  | .text _, _, .eff .., _, h | .text _, _, .root _, _, h | .text _, _, .inst .., _, h
  | .text _, _, .block .., _, h => h.elim
  | .comp .., _, .eff .., _, h | .comp .., _, .root _, _, h | .comp .., _, .text .., _, h
  | .comp .., _, .block .., _, h => h.elim
  | .ifb .., _, .eff .., _, h | .ifb .., _, .root _, _, h | .ifb .., _, .text .., _, h
  | .ifb .., _, .inst .., _, h => h.elim

theorem travL_good (S : Store) {p : Path} : ∀ (ts : List Tm) (L : Path) (i : Nat) (ns : List Node), p <+: L →
    RepL S p L i ts ns → GoodF p L i (travL S ns).1
  | [], L, i, [], _, _ => goodF_nil p L i
  | t :: ts, L, i, n :: ns, hp, h => goodF_cons hp (travN_good S t _ n (hp.trans (List.prefix_append _ _)) h.1)
      (travL_good S ts L (i + 1) ns hp h.2)
  | [], _, _, _ :: _, _, h | _ :: _, _, _, [], _, h => h.elim
end

mutual
theorem userN_tag {S0 : Store} (S1 : Store) (d : List Nat) {t : Tag} : ∀ (n : Node) (S : Store), EffN S0 t n →
    AllT t (userN S1 d n S).2.1
  | .eff t' false l fn ran mark deps kids, S, h => by
    have ht : t' = t := h.1
    simp only [userN]
    split
    · refine ((stopL_tag kids h.2.2).append ?_).append fun e he => ?_
      · split
        · intro e he; rw [List.mem_singleton.mp he]; exact ht
        · simp [AllT]
      · rcases List.mem_cons.mp he with rfl | he
        · exact ht
        · exact ((execL_ok _ fn S).tag e he).trans ht
    · exact userL_tag S1 d kids S h.2.2
  | .eff _ true _ _ _ _ _ kids, S, h => userL_tag S1 d kids S h.2.2
  | .root kids, S, h => userL_tag S1 d kids S h
  | .text .., _, h => h.elim
  | .inst .., _, h => h.elim
  | .block .., _, h => h.elim

theorem userL_tag {S0 : Store} (S1 : Store) (d : List Nat) {t : Tag} : ∀ (ns : List Node) (S : Store),
    EffL S0 t ns → AllT t (userL S1 d ns S).2.1
  | [], _, _ => by simp [userL, AllT]
  | n :: ns, S, h => (userN_tag S1 d n S h.1).append (userL_tag S1 d ns _ h.2)
end

mutual
theorem userN_good {S0 : Store} (S1 : Store) (d : List Nat) {p : Path} : ∀ (t : Tm) (L : Path) (n : Node)
    (S : Store), p <+: L → RepN S0 p L t n → Good p L (userN S1 d n S).2.1
  | .text _, L, .text .., _, _, _ => good_nil p L
  | .comp _ body, L, .inst q a b c, S, _, h =>
    good_inst (userL_tag S1 d a S h.2.1) (userL_good S1 d body L 0 b _ (List.prefix_refl L) h.2.2.1)
      (userL_tag S1 d c _ h.2.2.2.1)
  | .ifb f a b, L, .block p' L' f' a' b' v on _ kids, S, hp, h => by
    obtain ⟨_, _, _, _, _, _, _, h8, h9⟩ := h
    cases on with
    | true => exact good_arm (userL_good S1 d a _ 0 kids S (prefix_arm hp _) (h8 rfl))
    | false => exact good_arm (userL_good S1 d b _ 0 kids S (prefix_arm hp _) (h9 rfl))
  | .text _, _, .eff .., _, _, h | .text _, _, .root _, _, _, h | .text _, _, .inst .., _, _, h
  | .text _, _, .block .., _, _, h => h.elim
  | .comp .., _, .eff .., _, _, h | .comp .., _, .root _, _, _, h | .comp .., _, .text .., _, _, h
  | .comp .., _, .block .., _, _, h => h.elim
  | .ifb .., _, .eff .., _, _, h | .ifb .., _, .root _, _, _, h | .ifb .., _, .text .., _, _, h
  | .ifb .., _, .inst .., _, _, h => h.elim

theorem userL_good {S0 : Store} (S1 : Store) (d : List Nat) {p : Path} : ∀ (ts : List Tm) (L : Path) (i : Nat)
    (ns : List Node) (S : Store), p <+: L → RepL S0 p L i ts ns → GoodF p L i (userL S1 d ns S).2.1
  | [], L, i, [], _, _, _ => goodF_nil p L i
  | t :: ts, L, i, n :: ns, S, hp, h =>
    goodF_cons hp (userN_good S1 d t _ n S (hp.trans (List.prefix_append _ _)) h.1)
      (userL_good S1 d ts L (i + 1) ns _ hp h.2)
  | [], _, _, _ :: _, _, _, h | _ :: _, _, _, [], _, _, h => h.elim
end

/-! ## No user effect runs in the other phases -/

/-- No event is the start of a user effect. -/
def Quiet (evs : List Ev) : Prop := ∀ e ∈ evs, e.isUser = false

theorem Quiet.append {a b : List Ev} (h : Quiet a) (k : Quiet b) : Quiet (a ++ b) :=
  fun e he => (List.mem_append.mp he).elim (h e) (k e)

theorem quiet_nil : Quiet [] := by simp [Quiet]

mutual
theorem instN_quiet (S : Store) (p : Path) : ∀ (t : Tm) (L : Path), Quiet (instN S p L t).1
  | .text e, L => by simp [instN, Quiet, Ev.isUser]
  | .comp script body, L => by
    simp only [instN]; exact Quiet.append (script_ok L script S).quiet (instL_quiet S L body L 0)
  | .ifb f a b, L => by
    simp only [instN]; split
    · exact instL_quiet S p a _ 0
    · exact instL_quiet S p b _ 0

theorem instL_quiet (S : Store) (p : Path) : ∀ (ts : List Tm) (L : Path) (i : Nat), Quiet (instL S p L i ts).1
  | [], _, _ => quiet_nil
  | t :: ts, L, i => (instN_quiet S p t _).append (instL_quiet S p ts L (i + 1))
end

mutual
theorem stopN_quiet : ∀ (n : Node), Quiet (stopN n)
  | .eff t' _ l _ ran _ _ kids => by
    simp only [stopN]
    refine (stopL_quiet kids).append ?_
    split <;> simp [Quiet, Ev.isUser]
  | .root _ => quiet_nil
  | .text .. => quiet_nil
  | .inst _ a b c => ((stopL_quiet a).append (stopL_quiet b)).append (stopL_quiet c)
  | .block _ _ _ _ _ _ _ _ kids => stopL_quiet kids

theorem stopL_quiet : ∀ (ns : List Node), Quiet (stopL ns)
  | [] => quiet_nil
  | n :: ns => (stopN_quiet n).append (stopL_quiet ns)
end

mutual
/-- The traversal starts no user effect: they wait for the second phase (effect.pre.timing). -/
theorem travN_quiet (S : Store) : ∀ (n : Node), Quiet (travN S n).1
  | .eff t' true l fn ran mark deps kids => by
    simp only [travN]
    split
    · refine (stopL_quiet kids).append fun e he => ?_
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact (execL_ok _ fn S).quiet e he
    · exact travL_quiet S kids
  | .eff _ false _ _ _ _ _ kids => travL_quiet S kids
  | .root kids => travL_quiet S kids
  | .text .. => by simp only [travN]; split <;> simp [Quiet, Ev.isUser]
  | .inst _ a b c => ((travL_quiet S a).append (travL_quiet S b)).append (travL_quiet S c)
  | .block p L f a b v on _ kids => by
    simp only [travN]
    split
    · exact travL_quiet S kids
    · refine Quiet.append ?_ (stopL_quiet kids)
      simp only [instB]; split
      · exact instL_quiet S p a _ 0
      · exact instL_quiet S p b _ 0

theorem travL_quiet (S : Store) : ∀ (ns : List Node), Quiet (travL S ns).1
  | [] => quiet_nil
  | n :: ns => (travN_quiet S n).append (travL_quiet S ns)
end

/-- What the second phase logs: teardowns, starts of user effects and `console.log`, but no start of a
    `pre` effect that exists, and no write of the template; and each start of a user effect carries `d`. -/
def UserEv (d : List Nat) (e : Ev) : Prop := (∀ p v, e ≠ .text p v) ∧ ∀ t l d', e = .user t l d' → d' = d

theorem stop_userEv (d : List Nat) : ∀ (evs : List Ev), Quiet evs → (∀ e ∈ evs, ∀ p v, e ≠ .text p v) →
    ∀ e ∈ evs, UserEv d e := fun _ h k e he => ⟨k e he, fun t l d' r => by
      have := h e he; rw [r] at this; cases this⟩

mutual
theorem stopN_notext : ∀ (n : Node), ∀ e ∈ stopN n, ∀ p v, e ≠ .text p v
  | .eff t' _ l _ ran _ _ kids, e, he => by
    simp only [stopN, List.mem_append] at he
    rcases he with he | he
    · exact stopL_notext kids e he
    · split at he
      · rw [List.mem_singleton.mp he]; exact fun _ _ h => by cases h
      · cases he
  | .root _, _, he => by simp [stopN] at he
  | .text .., _, he => by simp [stopN] at he
  | .inst _ a b c, e, he => by
    simp only [stopN, List.mem_append] at he
    rcases he with (he | he) | he
    · exact stopL_notext a e he
    · exact stopL_notext b e he
    · exact stopL_notext c e he
  | .block _ _ _ _ _ _ _ _ kids, e, he => stopL_notext kids e he

theorem stopL_notext : ∀ (ns : List Node), ∀ e ∈ stopL ns, ∀ p v, e ≠ .text p v
  | [], _, he => by simp [stopL] at he
  | n :: ns, e, he => (List.mem_append.mp he).elim (stopN_notext n e) (stopL_notext ns e)
end

mutual
theorem userN_ev (S1 : Store) (d : List Nat) : ∀ (n : Node) (S : Store), ∀ e ∈ (userN S1 d n S).2.1, UserEv d e
  | .eff t' false l fn ran mark deps kids, S, e, he => by
    simp only [userN] at he
    split at he
    · simp only [List.mem_append, List.mem_cons] at he
      rcases he with (he | he) | rfl | he
      · exact stop_userEv d _ (stopL_quiet kids) (stopL_notext kids) e he
      · split at he
        · rw [List.mem_singleton.mp he]; exact ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
        · cases he
      · exact ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h; rfl)⟩
      · have k := execL_ok ⟨t', false, true⟩ fn S
        exact stop_userEv d _ k.quiet k.notext e he
    · exact userL_ev S1 d kids S e he
  | .eff _ true _ _ _ _ _ kids, S, e, he => userL_ev S1 d kids S e he
  | .root kids, S, e, he => userL_ev S1 d kids S e he
  | .text .., _, _, he => by simp [userN] at he
  | .inst _ a b c, S, e, he => by
    simp only [userN, List.mem_append] at he
    rcases he with (he | he) | he
    · exact userL_ev S1 d a _ e he
    · exact userL_ev S1 d b _ e he
    · exact userL_ev S1 d c _ e he
  | .block _ _ _ _ _ _ _ _ kids, S, e, he => userL_ev S1 d kids S e he

theorem userL_ev (S1 : Store) (d : List Nat) : ∀ (ns : List Node) (S : Store),
    ∀ e ∈ (userL S1 d ns S).2.1, UserEv d e
  | [], _, _, he => by simp [userL] at he
  | n :: ns, S, e, he => (List.mem_append.mp he).elim (userN_ev S1 d n S e) (userL_ev S1 d ns _ e)
end

end SvelteRender.Pkg05DerivedEffects08
