/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-07": content is rendered, updated and destroyed with the
  renderer that it belongs to (renderer.cross.reactivity). A renderer to which no part of the content belongs is not
  used: its store is the same function before and after (`mk_unused`, `upd_unused`, `kill_unused`), also when an exception is
  thrown. For a crossing whose content is all of the guest this says that the store of the host does not change.
-/
import SvelteElements.Pkg22CustomRenderers07Update

namespace SvelteElements.Pkg22CustomRenderers07

open SvelteElements

set_option autoImplicit false

variable {E : Type}

/-- No component and no snippet of the template belongs to the renderer `q`. -/
def Without (q : Rd) : Tm E → Prop
  | .seq x y => Without q x ∧ Without q y
  | .elem _ k => Without q k
  | .place g _ k => g ≠ q ∧ Without q k
  | .cond _ x y => Without q x ∧ Without q y
  | .each _ k => Without q k
  | .bnd _ _ f p k => Without q f ∧ Without q p ∧ Without q k
  | _ => True

/-- The same for an instance, with the templates that it can render later. -/
def WithoutI (q : Rd) : Inst E → Prop
  | .seq a b => WithoutI q a ∧ WithoutI q b
  | .elem _ _ _ k => WithoutI q k
  | .here _ k => WithoutI q k
  | .cross c _ k => c.guest ≠ q ∧ WithoutI q k
  | .cond _ _ _ x y k => Without q x ∧ Without q y ∧ WithoutI q k
  | .each _ _ t its => Without q t ∧ WithoutI q its
  | .item _ a rest => WithoutI q a ∧ WithoutI q rest
  | .bnd _ _ _ f _ _ _ k p => Without q f ∧ WithoutI q k ∧ WithoutI q p
  | _ => True

/-! ## One operation -/

section
variable {q r : Rd} (h : q ≠ r)
include h

theorem on_other (w : World) (f : S → S) : (w.on r f).st q = w.st q := by rw [on_st]; simp [h]

theorem new_other (w : World) (k : NewKind) : (w.new r k).st q = w.st q := by
  unfold World.new; dsimp only; rw [on_st]; simp [h]

theorem bef_other (w : World) (a c : Nat) : (w.bef r a c).st q = w.st q := by unfold World.bef; exact on_other h w _

theorem app_other (w : World) (p c : Nat) : (w.app r p c).st q = w.st q := by unfold World.app; exact on_other h w _

theorem text_other (w : World) (n : Nat) (s : String) : (w.on r (·.setText n s)).st q = w.st q := on_other h w _

theorem give_other (w : World) (b : NewKind) (o : List NewKind) : (w.give r b o).st q = w.st q := by
  unfold World.give; dsimp only; rw [on_st]; simp [h]

theorem add_other (w : World) (k : NewKind) (a : Nat) : (w.add r k a).st q = w.st q :=
  (bef_other h _ _ _).trans (new_other h w k)

theorem befs_other (a : Nat) : ∀ (X : List Nat) (w : World), (w.befs r a X).st q = w.st q
  | [], _ => rfl
  | _ :: X, _ => (befs_other a X _).trans (bef_other h _ _ _)

theorem apps_other (p : Nat) : ∀ (X : List Nat) (w : World), (w.apps r p X).st q = w.st q
  | [], _ => rfl
  | _ :: X, _ => (apps_other p X _).trans (app_other h _ _ _)

theorem drop_other : ∀ (X : List Nat) (w : World), (w.drop r X).st q = w.st q
  | [], _ => rfl
  | _ :: X, _ => (drop_other X _).trans (on_other h _ _)

theorem elem_other (w : World) (name : String) (a : Nat) : (w.openElem r name a).st q = w.st q :=
  (bef_other h _ _ _).trans ((app_other h _ _ _).trans ((new_other h _ _).trans (new_other h _ _)))

theorem cross_other {g : Rd} (hg : q ≠ g) (w : World) (c : Conn) (a : Nat) : (w.cross r g c a).st q = w.st q := by
  unfold World.cross World.marks
  dsimp only
  refine (app_other hg _ _ _).trans ((app_other hg _ _ _).trans ((new_other hg _ _).trans ((new_other hg _ _).trans ?_)))
  exact (give_other hg _ _ _).trans (add_other h _ _ _)

/-! ## Destroying -/

omit h in
theorem fin_other : ∀ (i : Inst E) (r' : Rd) (w : World), WithoutI q i → q ≠ r' → (fin i r' w).st q = w.st q
  | .nil, _, _, _, _ => rfl
  | .text _ _ _, _, _, _, _ => rfl
  | .wait _ _ _ _, _, _, _, _ => rfl
  | .seq a b, r, _, hi, hr => (fin_other b r _ hi.2 hr).trans (fin_other a r _ hi.1 hr)
  | .elem _ _ _ k, r, _, hi, hr => fin_other k r _ hi hr
  | .here _ k, r, _, hi, hr => fin_other k r _ hi hr
  | .cross c _ k, _, _, hi, _ => (drop_other (Ne.symm hi.1) _ _).trans (fin_other k c.guest _ hi.2 (Ne.symm hi.1))
  | .cond _ _ _ _ _ k, r, _, hi, hr => fin_other k r _ hi.2.2 hr
  | .each _ _ _ its, r, _, hi, hr => fin_other its r _ hi.2 hr
  | .item _ a b, r, _, hi, hr => (fin_other b r _ hi.2 hr).trans (fin_other a r _ hi.1 hr)
  | .bnd _ _ _ _ _ _ _ k p, r, _, hi, hr => (fin_other p r _ hi.2.2 hr).trans (fin_other k r _ hi.2.1 hr)

/-- Destroying content uses only the renderers of the content. -/
theorem kill_unused (i : Inst E) (w : World) (hi : WithoutI q i) : (kill i r w).st q = w.st q :=
  (fin_other i r _ hi h).trans (drop_other h _ _)

/-! ## Rendering -/

theorem arr_unused {go : E → World → Out E} {m : Nat} (hg : ∀ σ w, (go σ w).w.st q = w.st q ∧ WithoutI q (go σ w).i) :
    ∀ (l : List (String × E)) (rem done : List (String × Inst E)) (w : World), (∀ x ∈ rem ++ done, WithoutI q x.2) →
      (arr go r m l rem done w).w.st q = w.st q ∧ ∀ x ∈ (arr go r m l rem done w).l, WithoutI q x.2
  | [], _, _, _, hx => ⟨rfl, hx⟩
  | (key, σ) :: l, rem, done, w, hx => by
    unfold arr
    cases e : pull key rem with
    | some y =>
      obtain ⟨a, rem'⟩ := y
      obtain ⟨A, B, rfl, rfl⟩ := pull_eq key rem a rem' e
      obtain ⟨h1, h2⟩ := arr_unused hg l (A ++ B) (done ++ [(key, a)]) (w.befs r m (tops a)) (fun x h => hx x (by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with (h | h) | h | h <;> simp [h]))
      exact ⟨h1.trans (befs_other h _ _ _), h2⟩
    | none =>
      obtain ⟨g1, g2⟩ := hg σ w
      have hx' : ∀ x ∈ rem ++ (done ++ [(key, (go σ w).i)]), WithoutI q x.2 := fun x h => by
        rw [← List.append_assoc] at h
        rcases List.mem_append.mp h with h | h
        · exact hx x h
        · obtain rfl := List.mem_singleton.mp h; exact g2
      dsimp only
      cases e2 : (go σ w).err with
      | some e => exact ⟨g1, hx'⟩
      | none => exact ⟨(arr_unused hg l rem _ _ hx').1.trans g1, (arr_unused hg l rem _ _ hx').2⟩

omit h in
theorem withoutI_ofL : ∀ l : List (String × Inst E), (∀ x ∈ l, WithoutI q x.2) → WithoutI q (ofL l)
  | [], _ => trivial
  | _ :: l, h => ⟨h _ List.mem_cons_self, withoutI_ofL l fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem caught_unused {go : E → World → Out E} {m : Nat} {b : Props} {arg : Err → E → E} {f p t : Tm E} {s : Shown} {k u : Inst E}
    (σ : E) (e : Err) (w : World) (hf : Without q f) (hk : WithoutI q k) (hu : WithoutI q u)
    (hg : ∀ σ w, (go σ w).w.st q = w.st q ∧ WithoutI q (go σ w).i) :
    (caught go r σ m b arg f p t s k u e w).w.st q = w.st q ∧ WithoutI q (caught go r σ m b arg f p t s k u e w).i := by
  unfold caught
  by_cases hA : b.able = true
  · have h0 : (kill u r (kill k r w)).st q = w.st q := (kill_unused h u _ hu).trans (kill_unused h k _ hk)
    have h1 : (if b.on = true then (kill u r (kill k r w)).say (.onerror e) else kill u r (kill k r w)).st q = w.st q := by
      split
      · exact h0
      · exact h0
    simp only [hA, ite_true]
    generalize (if b.on = true then (kill u r (kill k r w)).say (.onerror e) else kill u r (kill k r w)) = w1 at h1
    by_cases hF : b.failed = true
    · simp only [hF, ite_true]
      exact ⟨(hg _ _).1.trans h1, hf, (hg _ _).2, trivial⟩
    · simp only [hF]; exact ⟨h1, hf, trivial, trivial⟩
  · simp only [hA]; exact ⟨rfl, hf, hk, hu⟩

end

/-- **Rendering uses only the renderers of the content**: the one of the anchor and those of its components and snippets. -/
theorem mk_unused (P : Answers) {q : Rd} (t : Tm E) : ∀ (r : Rd) (a : Nat) (σ : E) (w : World), q ≠ r → Without q t →
    (mk P t r σ a w).w.st q = w.st q ∧ WithoutI q (mk P t r σ a w).i := by
  induction t with
  | nil => intro r a σ w _ _; exact ⟨rfl, trivial⟩
  | seq x y ihx ihy =>
    intro r a σ w h ht
    obtain ⟨h1, h2⟩ := ihx r a σ w h ht.1
    unfold mk
    dsimp only
    cases e : (mk P x r σ a w).err with
    | some e => exact ⟨h1, h2, trivial⟩
    | none => obtain ⟨h3, h4⟩ := ihy r a σ (mk P x r σ a w).w h ht.2; exact ⟨h3.trans h1, h2, h4⟩
  | text e =>
    intro r a σ w h _
    unfold mk
    cases e σ with
    | error x => exact ⟨rfl, trivial⟩
    | ok s => exact ⟨add_other h _ _ _, trivial⟩
  | wait e =>
    intro r a σ w h _
    unfold mk
    cases e σ with
    | none => exact ⟨add_other h _ _ _, trivial⟩
    | some x => cases x with
      | error x => exact ⟨rfl, trivial⟩
      | ok s => exact ⟨add_other h _ _ _, trivial⟩
  | elem name k ih =>
    intro r a σ w h ht
    obtain ⟨h1, h2⟩ := ih r (w.next + 1) σ (w.openElem r name a) h ht
    exact ⟨h1.trans (elem_other h _ _ _), h2⟩
  | place g props k ih =>
    intro r a σ w h ht
    have hc : ∀ c, _ := fun c => ih g (crOf w r g c).stop (props σ) (w.cross r g c a) (Ne.symm ht.1) ht.2
    unfold mk
    cases place r g with
    | inPlace => exact ih r a (props σ) w h ht.2
    | cannotCross => exact ⟨rfl, trivial⟩
    | embed =>
      cases P w.calls with
      | error x => exact ⟨rfl, trivial⟩
      | ok c => exact ⟨(hc c).1.trans (cross_other h (Ne.symm ht.1) _ _ _), ht.1, (hc c).2⟩
    | host =>
      cases P w.calls with
      | error x => exact ⟨rfl, trivial⟩
      | ok c => exact ⟨(hc c).1.trans (cross_other h (Ne.symm ht.1) _ _ _), ht.1, (hc c).2⟩
  | cond c x y ihx ihy =>
    intro r a σ w h ht
    unfold mk
    dsimp only
    cases c σ with
    | error e => exact ⟨rfl, trivial⟩
    | ok b => cases b with
      | true => obtain ⟨h1, h2⟩ := ihx r w.next σ (w.add r cm a) h ht.1; exact ⟨h1.trans (add_other h _ _ _), ht.1, ht.2, h2⟩
      | false => obtain ⟨h1, h2⟩ := ihy r w.next σ (w.add r cm a) h ht.2; exact ⟨h1.trans (add_other h _ _ _), ht.1, ht.2, h2⟩
  | each items k ih =>
    intro r a σ w h ht
    unfold mk
    dsimp only
    cases items σ with
    | error e => exact ⟨rfl, trivial⟩
    | ok l =>
      by_cases hn : (l.map (·.1)).Nodup
      · simp only [hn, ite_true]
        obtain ⟨h1, h2⟩ := arr_unused h (go := fun σ w' => mk P k r σ w.next w') (m := w.next) (fun σ w' => ih r w.next σ w' h ht) l [] []
          (w.add r cm a) (by simp)
        exact ⟨h1.trans (add_other h _ _ _), ht, withoutI_ofL _ h2⟩
      · simp only [hn]; exact ⟨rfl, trivial⟩
  | bnd b arg f p k ihf ihp ihk =>
    intro r a σ w h ht
    have hg : ∀ σ w', (mk P f r σ w.next w').w.st q = w'.st q ∧ WithoutI q (mk P f r σ w.next w').i := fun σ w' => ihf r w.next σ w' h ht.1
    unfold mk
    dsimp only
    obtain ⟨h1, h2⟩ := ihk r w.next σ (w.add r cm a) h ht.2.2
    rw [add_other h] at h1
    generalize mk P k r σ w.next (w.add r cm a) = o at h1 h2 ⊢
    cases o.err with
    | some e =>
      obtain ⟨h3, h4⟩ := caught_unused (b := b) (arg := arg) (p := p) (t := k) (s := .ok) (u := .nil) h σ e o.w ht.1 h2 trivial hg
      exact ⟨h3.trans h1, h4⟩
    | none =>
      dsimp only
      by_cases hw : (b.pending && busy o.i) = true
      · simp only [hw, ite_true]
        obtain ⟨h3, h4⟩ := ihp r w.next σ ((o.w.new r .fragment).apps r o.w.next (tops o.i)) h ht.2.1
        rw [apps_other h, new_other h, h1] at h3
        generalize mk P p r σ w.next ((o.w.new r .fragment).apps r o.w.next (tops o.i)) = u at h3 h4 ⊢
        cases u.err with
        | some e =>
          obtain ⟨h5, h6⟩ := caught_unused (b := b) (arg := arg) (p := p) (t := k) (s := .wait o.w.next) h σ e u.w ht.1 h2 h4 hg
          exact ⟨h5.trans h3, h6⟩
        | none => exact ⟨h3, ht.1, h2, h4⟩
      · simp only [hw]; exact ⟨h1, ht.1, h2, trivial⟩

theorem withoutI_toL {q : Rd} : ∀ i : Inst E, WithoutI q i → ∀ x ∈ toL i, WithoutI q x.2
  | .item _ _ rest, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact withoutI_toL rest h.2 x hx
  | .nil, _, _, hx | .seq _ _, _, _, hx | .text _ _ _, _, _, hx | .wait _ _ _ _, _, _, hx | .elem _ _ _ _, _, _, hx | .here _ _, _, _, hx
  | .cross _ _ _, _, _, hx | .cond _ _ _ _ _ _, _, _, hx | .each _ _ _ _, _, _, hx | .bnd _ _ _ _ _ _ _ _ _, _, _, hx => by simp [toL] at hx

/-! ## Updating -/

theorem upd_unused_both (P : Answers) {q : Rd} (i : Inst E) : ∀ (r : Rd), q ≠ r → WithoutI q i →
    (∀ (σ : E) (w : World), (upd P i r σ w).w.st q = w.st q ∧ WithoutI q (upd P i r σ w).i) ∧
      ∀ (l : List (String × E)) (w : World), (updIts P i r l w).w.st q = w.st q ∧ ∀ x ∈ (updIts P i r l w).l, WithoutI q x.2 := by
  induction i with
  | nil => intro r _ _; exact ⟨fun _ _ => ⟨rfl, trivial⟩, fun _ _ => ⟨rfl, by simp [updIts]⟩⟩
  | seq a b iha ihb =>
    intro r h hi
    refine ⟨fun σ w => ?_, fun _ _ => ⟨rfl, by simp [updIts]⟩⟩
    obtain ⟨h1, h2⟩ := (iha r h hi.1).1 σ w
    unfold upd
    dsimp only
    cases e : (upd P a r σ w).err with
    | some e => exact ⟨h1, h2, hi.2⟩
    | none => obtain ⟨h3, h4⟩ := (ihb r h hi.2).1 σ (upd P a r σ w).w; exact ⟨h3.trans h1, h2, h4⟩
  | text n s e =>
    intro r h _
    refine ⟨fun σ w => ?_, fun _ _ => ⟨rfl, by simp [updIts]⟩⟩
    unfold upd
    cases e σ with
    | error x => exact ⟨rfl, trivial⟩
    | ok s => exact ⟨text_other h _ _ _, trivial⟩
  | wait n s b e =>
    intro r h _
    refine ⟨fun σ w => ?_, fun _ _ => ⟨rfl, by simp [updIts]⟩⟩
    unfold upd
    cases e σ with
    | none => exact ⟨rfl, trivial⟩
    | some x => cases x with
      | error x => exact ⟨rfl, trivial⟩
      | ok s => exact ⟨text_other h _ _ _, trivial⟩
  | elem n m name k ih => intro r h hi; exact ⟨fun σ w => (ih r h hi).1 σ w, fun _ _ => ⟨rfl, by simp [updIts]⟩⟩
  | here props k ih => intro r h hi; exact ⟨fun σ w => (ih r h hi).1 (props σ) w, fun _ _ => ⟨rfl, by simp [updIts]⟩⟩
  | cross c props k ih =>
    intro r h hi
    exact ⟨fun σ w => have := (ih c.guest (Ne.symm hi.1) hi.2).1 (props σ) w; ⟨this.1, hi.1, this.2⟩, fun _ _ => ⟨rfl, by simp [updIts]⟩⟩
  | cond m b c x y k ih =>
    intro r h hi
    refine ⟨fun σ w => ?_, fun _ _ => ⟨rfl, by simp [updIts]⟩⟩
    unfold upd
    cases c σ with
    | error e => exact ⟨rfl, hi⟩
    | ok b' =>
      by_cases hb : b' = b
      · obtain ⟨h1, h2⟩ := (ih r h hi.2.2).1 σ w
        simp only [hb, ite_true]; exact ⟨h1, hi.1, hi.2.1, h2⟩
      · have hz : Without q (if b' = true then x else y) := by cases b' <;> simp [hi.1, hi.2.1]
        obtain ⟨h1, h2⟩ := mk_unused P (if b' = true then x else y) r m σ (kill k r w) h hz
        simp only [hb, ite_false]; exact ⟨h1.trans (kill_unused h _ _ hi.2.2), hi.1, hi.2.1, h2⟩
  | each m items t its ih =>
    intro r h hi
    refine ⟨fun σ w => ?_, fun _ _ => ⟨rfl, by simp [updIts]⟩⟩
    unfold upd
    cases items σ with
    | error e => exact ⟨rfl, hi⟩
    | ok l =>
      by_cases hn : (l.map (·.1)).Nodup
      · simp only [hn, ite_true]
        obtain ⟨h1, h2⟩ := (ih r h hi.2).2 l w
        cases (updIts P its r l w).err with
        | some e => exact ⟨h1, hi.1, withoutI_ofL _ h2⟩
        | none =>
          obtain ⟨h3, h4⟩ := arr_unused h (go := fun σ w' => mk P t r σ m w') (m := m) (fun σ w' => mk_unused P t r m σ w' h hi.1) l
            (updIts P its r l w).l [] (updIts P its r l w).w (by simpa using h2)
          exact ⟨h3.trans h1, hi.1, withoutI_ofL _ h4⟩
      · simp only [hn]; exact ⟨rfl, hi⟩
  | item key a rest iha ihr =>
    intro r h hi
    refine ⟨fun σ w => ⟨rfl, hi⟩, fun l w => ?_⟩
    unfold updIts
    cases l.lookup key with
    | none => obtain ⟨h1, h2⟩ := (ihr r h hi.2).2 l (kill a r w); exact ⟨h1.trans (kill_unused h _ _ hi.1), h2⟩
    | some σ =>
      obtain ⟨h1, h2⟩ := (iha r h hi.1).1 σ w
      dsimp only
      cases (upd P a r σ w).err with
      | some e =>
        refine ⟨h1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h2
        · exact withoutI_toL rest hi.2 x hx
      | none =>
        obtain ⟨h3, h4⟩ := (ihr r h hi.2).2 l (upd P a r σ w).w
        refine ⟨h3.trans h1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h2
        · exact h4 x hx
  | bnd m b arg f p t s k u ihk ihu =>
    intro r h hi
    refine ⟨fun σ w => ?_, fun _ _ => ⟨rfl, by simp [updIts]⟩⟩
    unfold upd
    dsimp only
    obtain ⟨h1, h2⟩ := (ihk r h hi.2.1).1 (shownScope arg σ s) w
    generalize upd P k r (shownScope arg σ s) w = o at h1 h2 ⊢
    cases o.err with
    | some e =>
      obtain ⟨h3, h4⟩ := caught_unused (b := b) (arg := arg) (p := p) (t := t) (s := s) h σ e o.w hi.1 h2 hi.2.2 (fun σ w' => mk_unused P f r m σ w' h hi.1)
      exact ⟨h3.trans h1, h4⟩
    | none =>
      cases s with
      | ok => exact ⟨h1, hi.1, h2, hi.2.2⟩
      | failed e => exact ⟨h1, hi.1, h2, hi.2.2⟩
      | wait v =>
        dsimp only
        by_cases hb : busy o.i = true
        · obtain ⟨h3, h4⟩ := (ihu r h hi.2.2).1 σ o.w
          simp only [hb, ite_true]; exact ⟨h3.trans h1, hi.1, h2, h4⟩
        · simp only [hb]
          show ((kill u r o.w).befs r m (tops o.i)).st q = _ ∧ _
          exact ⟨(befs_other h _ _ _).trans ((kill_unused h _ _ hi.2.2).trans h1), hi.1, h2, trivial⟩

/-- **Updating uses only the renderers of the content** (renderer.cross.reactivity). -/
theorem upd_unused (P : Answers) {q r : Rd} (i : Inst E) (σ : E) (w : World) (h : q ≠ r) (hi : WithoutI q i) :
    (upd P i r σ w).w.st q = w.st q := ((upd_unused_both P i r h hi).1 σ w).1

end SvelteElements.Pkg22CustomRenderers07
