/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-07": what an instance shows.

  `Of r t σ i` says that the instance `i` is the content of the template `t` in the scope `σ`, rendered by `r`: every
  text is the value of its expression in `σ`, every block has the branch or the items of `σ`, and the content of a
  component or a snippet of another renderer is that of its template in the scope that its props give, in a crossing.
  Rendering without an exception gives such an instance (`mk_of`), and updating it to another scope gives the
  content of the new scope (`upd_of`), on both sides of every crossing. `fixed` are the crossings that an update keeps.
-/
import SvelteElements.Pkg22CustomRenderers07Update

namespace SvelteElements.Pkg22CustomRenderers07

open SvelteElements

set_option autoImplicit false

variable {E : Type}

/-- **The instance is the content of the template in the scope**, where the renderer `r` is current. A boundary shows
    its content; its `pending` snippet while something in the content waits; its `failed` snippet in the scope that has
    the exception; or nothing, when it handled an exception and has no `failed` snippet. -/
inductive Of : Rd → Tm E → E → Inst E → Prop where
  | nil (r : Rd) (σ : E) : Of r .nil σ .nil
  | seq (r : Rd) (x y : Tm E) (σ : E) (a b : Inst E) : Of r x σ a → Of r y σ b → Of r (.seq x y) σ (.seq a b)
  | text (r : Rd) (e : E → Except Err String) (σ : E) (n : Nat) (s : String) : e σ = .ok s → Of r (.text e) σ (.text n s e)
  | settled (r : Rd) (e : E → Option (Except Err String)) (σ : E) (n : Nat) (s : String) : e σ = some (.ok s) →
      Of r (.wait e) σ (.wait n s false e)
  | waits (r : Rd) (e : E → Option (Except Err String)) (σ : E) (n : Nat) (s : String) : e σ = none →
      Of r (.wait e) σ (.wait n s true e)
  | elem (r : Rd) (name : String) (k : Tm E) (σ : E) (n m : Nat) (i : Inst E) : Of r k σ i → Of r (.elem name k) σ (.elem n m name i)
  | here (r : Rd) (props : E → E) (k : Tm E) (σ : E) (i : Inst E) : Of r k (props σ) i → Of r (.place r props k) σ (.here props i)
  | cross (c : Cr) (props : E → E) (k : Tm E) (σ : E) (i : Inst E) : c.guest ≠ c.host → Of c.guest k (props σ) i →
      Of c.host (.place c.guest props k) σ (.cross c props i)
  | cond (r : Rd) (b : Bool) (c : E → Except Err Bool) (x y : Tm E) (σ : E) (m : Nat) (i : Inst E) : c σ = .ok b →
      Of r (if b then x else y) σ i → Of r (.cond c x y) σ (.cond m b c x y i)
  | each (r : Rd) (items : E → Except Err (List (String × E))) (k : Tm E) (σ : E) (m : Nat) (l : List (String × E))
      (its : List (String × Inst E)) : items σ = .ok l → (l.map (·.1)).Nodup → its.map (·.1) = l.map (·.1) →
      (∀ x ∈ l.zip its, Of r k x.1.2 x.2.2) → Of r (.each items k) σ (.each m items k (ofL its))
  | ok (r : Rd) (h : Props) (arg : Err → E → E) (f p k : Tm E) (σ : E) (m : Nat) (i : Inst E) : Of r k σ i →
      Of r (.bnd h arg f p k) σ (.bnd m h arg f p k .ok i .nil)
  | wait (r : Rd) (h : Props) (arg : Err → E → E) (f p k : Tm E) (σ : E) (m v : Nat) (i q : Inst E) : h.pending = true →
      busy i = true → Of r k σ i → Of r p σ q → Of r (.bnd h arg f p k) σ (.bnd m h arg f p k (.wait v) i q)
  | failed (r : Rd) (h : Props) (arg : Err → E → E) (f p k : Tm E) (σ : E) (m : Nat) (e : Err) (i : Inst E) : h.failed = true →
      Of r f (arg e σ) i → Of r (.bnd h arg f p k) σ (.bnd m h arg f p k (.failed e) i .nil)
  | quiet (r : Rd) (h : Props) (arg : Err → E → E) (f p k : Tm E) (σ : E) (m : Nat) (e : Err) : h.failed = false →
      h.on = true → Of r (.bnd h arg f p k) σ (.bnd m h arg f p k (.failed e) .nil .nil)

/-! ## Items -/

theorem toL_ofL : ∀ l : List (String × Inst E), toL (ofL l) = l
  | [] => rfl
  | (k, a) :: l => by simp only [ofL, toL, toL_ofL l]

theorem pull_none (key : String) : ∀ l : List (String × Inst E), pull key l = none → key ∉ l.map (·.1)
  | [], _ => by simp
  | (k, b) :: l, h => by
    unfold pull at h
    by_cases e : k = key
    · simp [e] at h
    · simp only [e, ite_false, Option.map_eq_none_iff] at h
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨Ne.symm e, pull_none key l h⟩

theorem lookup_mem {V : Type} {key : String} {v : V} : ∀ {l : List (String × V)}, l.lookup key = some v → (key, v) ∈ l
  | [], h => by simp at h
  | (k, x) :: l, h => by
    rw [List.lookup_cons] at h
    by_cases e : key = k
    · subst e; simp at h; simp [h]
    · have : (key == k) = false := by simpa using e
      rw [this] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem mem_lookup {V : Type} {key : String} {v : V} : ∀ {l : List (String × V)}, (l.map (·.1)).Nodup → (key, v) ∈ l → l.lookup key = some v
  | [], _, h => by simp at h
  | (k, x) :: l, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.lookup_cons]
    rcases List.mem_cons.mp h with h | h
    · cases h; simp
    · have e : key ≠ k := fun e => hn.1 (e ▸ List.mem_map_of_mem (f := (·.1)) h)
      have : (key == k) = false := by simpa using e
      rw [this]; exact mem_lookup hn.2 h

/-- The items in the order of the collection: each that exists already, in its scope, and the others new. -/
theorem arr_of {r : Rd} {k : Tm E} {go : E → World → Out E} {m : Nat} (hgo : ∀ σ w, (go σ w).err = none → Of r k σ (go σ w).i) :
    ∀ (l : List (String × E)) (rem done : List (String × Inst E)) (w : World), (l.map (·.1)).Nodup → (rem.map (·.1)).Nodup →
      (∀ x ∈ rem, x.1 ∈ l.map (·.1)) → (∀ x ∈ rem, ∀ σ, (x.1, σ) ∈ l → Of r k σ x.2) → (arr go r m l rem done w).err = none →
      ∃ its, (arr go r m l rem done w).l = done ++ its ∧ its.map (·.1) = l.map (·.1) ∧ ∀ x ∈ l.zip its, Of r k x.1.2 x.2.2
  | [], rem, done, w, _, _, h, _, _ => by
    have : rem = [] := by
      cases rem with
      | nil => rfl
      | cons x l => simpa using h x (by simp)
    subst this
    exact ⟨[], by simp [arr], rfl, by simp⟩
  | (key, σ) :: l, rem, done, w, hn, hr, hs, ho, he => by
    simp only [List.map_cons, List.nodup_cons] at hn
    unfold arr at he ⊢
    cases h : pull key rem with
    | some x =>
      obtain ⟨a, rem'⟩ := x
      obtain ⟨A, B, rfl, rfl⟩ := pull_eq key rem a rem' h
      simp only [h] at he
      have hk : ∀ x ∈ A ++ B, x.1 ≠ key ∧ x ∈ A ++ (key, a) :: B := fun x hx => by
        rw [List.map_append, List.map_cons, List.nodup_append] at hr
        obtain ⟨_, h2, h3⟩ := hr
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨h3 _ (List.mem_map_of_mem hx) key (by simp), by simp [hx]⟩
        · exact ⟨fun e => (List.nodup_cons.mp h2).1 (e ▸ List.mem_map_of_mem (f := (·.1)) hx), by simp [hx]⟩
      obtain ⟨its, h1, h2, h3⟩ := arr_of hgo l (A ++ B) (done ++ [(key, a)]) _ hn.2
        (hr.sublist (List.Sublist.map _ (List.Sublist.append_left (List.sublist_cons_self _ _) _)))
        (fun x hx => ((List.mem_cons.mp (hs x (hk x hx).2)).resolve_left (hk x hx).1))
        (fun x hx σ' h => ho x (hk x hx).2 σ' (List.mem_cons_of_mem _ h)) he
      refine ⟨(key, a) :: its, by rw [h1]; simp, by simp [h2], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ho (key, a) (by simp) σ (by simp)
      · exact h3 x hx
    | none =>
      have hk := pull_none key rem h
      cases h2 : (go σ w).err with
      | some e => simp only [h, h2] at he; cases he
      | none =>
        simp only [h, h2] at he
        obtain ⟨its, h1, h3, h4⟩ := arr_of hgo l rem (done ++ [(key, (go σ w).i)]) _ hn.2 hr
          (fun x hx => (List.mem_cons.mp (hs x hx)).resolve_left fun e => hk (by
            have h := List.mem_map_of_mem (f := (·.1)) hx
            rw [show x.1 = key from e] at h; exact h))
          (fun x hx σ' h => ho x hx σ' (List.mem_cons_of_mem _ h)) he
        refine ⟨(key, (go σ w).i) :: its, by simp only [h2]; rw [h1]; simp, by simp [h3], fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hgo σ w h2
        · exact h4 x hx

/-! ## Rendering and updating -/

theorem caught_of {r : Rd} {go : E → World → Out E} {m : Nat} {h : Props} {arg : Err → E → E} {f p t : Tm E} {s : Shown}
    {k q : Inst E} (σ : E) (e : Err) (w : World) (hgo : ∀ σ w, (go σ w).err = none → Of r f σ (go σ w).i)
    (he : (caught go r σ m h arg f p t s k q e w).err = none) :
    Of r (.bnd h arg f p t) σ (caught go r σ m h arg f p t s k q e w).i := by
  unfold caught at he ⊢
  by_cases hA : h.able = true
  · simp only [hA, ite_true] at he ⊢
    by_cases hF : h.failed = true
    · simp only [hF, ite_true] at he ⊢
      exact .failed _ _ _ _ _ _ _ _ _ _ hF (hgo _ _ he)
    · simp only [hF]
      exact .quiet _ _ _ _ _ _ _ _ _ (by simpa using hF) (by simpa [Props.able, hF] using hA)
  · simp only [hA] at he; cases he

/-- **Rendering without an exception** gives the content of the template in the scope. -/
theorem mk_of (P : Answers) (t : Tm E) : ∀ (r : Rd) (a : Nat) (σ : E) (w : World), (mk P t r σ a w).err = none → Of r t σ (mk P t r σ a w).i := by
  induction t with
  | nil => intro r a σ w _; exact .nil r σ
  | seq x y ihx ihy =>
    intro r a σ w he
    unfold mk at he ⊢
    cases h : (mk P x r σ a w).err with
    | some e => simp only [h] at he; cases he
    | none => simp only [h] at he ⊢; exact .seq _ _ _ _ _ _ (ihx _ _ _ _ h) (ihy _ _ _ _ he)
  | text e =>
    intro r a σ w he
    unfold mk at he ⊢
    cases h : e σ with
    | error x => simp only [h] at he; cases he
    | ok s => exact .text _ _ _ _ _ h
  | wait e =>
    intro r a σ w he
    unfold mk at he ⊢
    cases h : e σ with
    | none => exact .waits _ _ _ _ _ h
    | some x => cases x with
      | error x => simp only [h] at he; cases he
      | ok s => exact .settled _ _ _ _ _ h
  | elem name k ih => intro r a σ w he; exact .elem _ _ _ _ _ _ _ (ih _ _ _ _ he)
  | place gu props k ih =>
    intro r a σ w he
    unfold mk at he ⊢
    have hc : gu ≠ r → ∀ c, (mk P k gu (props σ) (crOf w r gu c).stop (w.cross r gu c a)).err = none →
        Of r (.place gu props k) σ (.cross (crOf w r gu c) props (mk P k gu (props σ) (crOf w r gu c).stop (w.cross r gu c a)).i) :=
      fun hg c he => Of.cross (crOf w r gu c) props k σ _ hg (ih _ _ _ _ he)
    cases h : place r gu with
    | inPlace =>
      obtain rfl := (place_inPlace_iff r gu).mp h
      simp only [h] at he
      exact .here _ _ _ _ _ (ih _ _ _ _ he)
    | cannotCross => simp only [h] at he; cases he
    | embed =>
      simp only [h] at he ⊢
      cases h2 : P w.calls with
      | error x => simp only [h2] at he; cases he
      | ok c => simp only [h2] at he; exact hc (fun e => by rw [(place_inPlace_iff r gu).mpr e] at h; cases h) c he
    | host =>
      simp only [h] at he ⊢
      cases h2 : P w.calls with
      | error x => simp only [h2] at he; cases he
      | ok c => simp only [h2] at he; exact hc (fun e => by rw [(place_inPlace_iff r gu).mpr e] at h; cases h) c he
  | cond c x y ihx ihy =>
    intro r a σ w he
    unfold mk at he ⊢
    cases h : c σ with
    | error e => simp only [h] at he; cases he
    | ok b => cases b with
      | true => simp only [h] at he; exact .cond _ true _ _ _ _ _ _ h (ihx _ _ _ _ he)
      | false => simp only [h] at he; exact .cond _ false _ _ _ _ _ _ h (ihy _ _ _ _ he)
  | each items k ih =>
    intro r a σ w he
    unfold mk at he ⊢
    cases h : items σ with
    | error e => simp only [h] at he; cases he
    | ok l =>
      by_cases hn : (l.map (·.1)).Nodup
      · simp only [h, hn, ite_true] at he ⊢
        obtain ⟨its, h1, h2, h3⟩ := arr_of (r := r) (k := k) (fun σ w h => ih _ _ _ _ h) l [] [] _ hn (by simp) (by simp) (by simp) he
        rw [h1]
        exact .each _ _ _ _ _ l its h hn h2 h3
      · simp only [h, hn] at he; cases he
  | bnd h arg f pe k ihf ihp ihk =>
    intro r a σ w he
    unfold mk at he ⊢
    dsimp only at he ⊢
    have hk := ihk r w.next σ (w.add r cm a)
    generalize mk P k r σ w.next (w.add r cm a) = o at hk he ⊢
    cases h1 : o.err with
    | some e => simp only [h1] at he ⊢; exact caught_of σ e _ (fun σ w h => ihf _ _ _ _ h) he
    | none =>
      simp only [h1] at he ⊢
      by_cases hw : (h.pending && busy o.i) = true
      · simp only [hw, ite_true] at he ⊢
        have hp := ihp r w.next σ ((o.w.new r .fragment).apps r o.w.next (tops o.i))
        generalize mk P pe r σ w.next ((o.w.new r .fragment).apps r o.w.next (tops o.i)) = u at hp he ⊢
        rw [Bool.and_eq_true] at hw
        cases h2 : u.err with
        | some e => simp only [h2] at he ⊢; exact caught_of σ e _ (fun σ w h => ihf _ _ _ _ h) he
        | none => exact .wait _ _ _ _ _ _ _ _ _ _ _ hw.1 hw.2 (hk h1) (hp h2)
      · simp only [hw]; exact .ok _ _ _ _ _ _ _ _ _ (hk h1)

/-- **Updating without an exception** gives the content of the template in the new scope, whatever the old scope was; and the
    items of an each block that stay are those with a key of the new collection, in the scope of this key. -/
theorem upd_of_both (P : Answers) (i : Inst E) :
    (∀ (r : Rd) (t : Tm E) (σ σ' : E) (w : World), Of r t σ i → (upd P i r σ' w).err = none → Of r t σ' (upd P i r σ' w).i) ∧
      ∀ (r : Rd) (t : Tm E) (l : List (String × E)) (w : World), (∀ x ∈ toL i, ∃ σ, Of r t σ x.2) → (updIts P i r l w).err = none →
        List.Sublist ((updIts P i r l w).l.map (·.1)) ((toL i).map (·.1)) ∧
          ∀ x ∈ (updIts P i r l w).l, ∃ σ, l.lookup x.1 = some σ ∧ Of r t σ x.2 := by
  induction i with
  | nil => exact ⟨fun r t σ σ' w h _ => by cases h; exact .nil _ _, fun r t l w _ _ => ⟨by simp [updIts, toL], by simp [updIts]⟩⟩
  | seq a b iha ihb =>
    refine ⟨fun r t σ σ' w h he => ?_, fun r t l w _ _ => ⟨by simp [updIts, toL], by simp [updIts]⟩⟩
    cases h with
    | seq _ x y _ _ _ ha hb =>
      unfold upd at he ⊢
      cases h : (upd P a r σ' w).err with
      | some e => simp only [h] at he; cases he
      | none => simp only [h] at he ⊢; exact .seq _ _ _ _ _ _ (iha.1 _ _ _ _ _ ha h) (ihb.1 _ _ _ _ _ hb he)
  | text n s e =>
    refine ⟨fun r t σ σ' w h he => ?_, fun r t l w _ _ => ⟨by simp [updIts, toL], by simp [updIts]⟩⟩
    cases h with
    | text _ _ _ _ _ h =>
      unfold upd at he ⊢
      cases h : e σ' with
      | error x => simp only [h] at he; cases he
      | ok s' => exact .text _ _ _ _ _ h
  | wait n s b e =>
    refine ⟨fun r t σ σ' w h he => ?_, fun r t l w _ _ => ⟨by simp [updIts, toL], by simp [updIts]⟩⟩
    have : t = .wait e := by cases h <;> rfl
    subst this
    unfold upd at he ⊢
    cases h : e σ' with
    | none => exact .waits _ _ _ _ _ h
    | some x => cases x with
      | error x => simp only [h] at he; cases he
      | ok s' => exact .settled _ _ _ _ _ h
  | elem n m name k ih =>
    refine ⟨fun r t σ σ' w h he => ?_, fun r t l w _ _ => ⟨by simp [updIts, toL], by simp [updIts]⟩⟩
    cases h with
    | elem _ _ _ _ _ _ _ h => exact .elem _ _ _ _ _ _ _ (ih.1 _ _ _ _ _ h he)
  | here props k ih =>
    refine ⟨fun r t σ σ' w h he => ?_, fun r t l w _ _ => ⟨by simp [updIts, toL], by simp [updIts]⟩⟩
    cases h with
    | here _ _ _ _ _ h => exact .here _ _ _ _ _ (ih.1 _ _ _ _ _ h he)
  | cross c props k ih =>
    refine ⟨fun r t σ σ' w h he => ?_, fun r t l w _ _ => ⟨by simp [updIts, toL], by simp [updIts]⟩⟩
    cases h with
    | cross _ _ _ _ _ hg h => exact .cross _ _ _ _ _ hg (ih.1 _ _ _ _ _ h he)
  | cond m b c x y k ih =>
    refine ⟨fun r t σ σ' w h he => ?_, fun r t l w _ _ => ⟨by simp [updIts, toL], by simp [updIts]⟩⟩
    cases h with
    | cond _ _ _ _ _ _ _ _ h1 h2 =>
      unfold upd at he ⊢
      cases h : c σ' with
      | error e => simp only [h] at he; cases he
      | ok b' =>
        by_cases hb : b' = b
        · subst hb
          simp only [h, ite_true] at he ⊢
          exact .cond _ _ _ _ _ _ _ _ h (ih.1 _ _ _ _ _ h2 he)
        · simp only [h, hb, ite_false] at he ⊢
          exact .cond _ _ _ _ _ _ _ _ h (mk_of P _ _ _ _ _ he)
  | each m items t its ih =>
    refine ⟨fun r t σ σ' w h he => ?_, fun r t l w _ _ => ⟨by simp [updIts, toL], by simp [updIts]⟩⟩
    cases h with
    | each _ _ _ _ _ l0 its h1 h2 h3 h4 =>
      unfold upd at he ⊢
      cases h : items σ' with
      | error e => simp only [h] at he; cases he
      | ok l =>
        by_cases hn : (l.map (·.1)).Nodup
        · simp only [h, hn, ite_true] at he ⊢
          have hlen : l0.length = its.length := by simpa using (congrArg List.length h3).symm
          have hold : ∀ x ∈ toL (ofL its), ∃ σ, Of r t σ x.2 := fun x hx => by
            rw [toL_ofL] at hx
            obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hx
            exact ⟨_, h4 (l0[n], its[n]) (List.mem_iff_getElem.mpr ⟨n, by simp [hlen, hn], by simp⟩)⟩
          cases h5 : (updIts P (ofL its) r l w).err with
          | some e => simp only [h5] at he; cases he
          | none =>
            simp only [h5] at he ⊢
            obtain ⟨k1, k2⟩ := ih.2 r t l w hold h5
            rw [toL_ofL, h3] at k1
            obtain ⟨its', e1, e2, e3⟩ := arr_of (r := r) (k := t) (fun σ w h => mk_of P _ _ _ _ _ h) l _ [] _ hn (h2.sublist k1)
              (fun x hx => by obtain ⟨σ, e, _⟩ := k2 x hx; exact List.mem_map_of_mem (f := (·.1)) (lookup_mem e))
              (fun x hx σ hm => by
                obtain ⟨σ1, e, o⟩ := k2 x hx
                rw [mem_lookup hn hm] at e
                cases e; exact o) he
            rw [e1]
            exact .each _ _ _ _ _ l its' h hn e2 e3
        · simp only [h, hn, ite_false] at he; cases he
  | item key a rest iha ihr =>
    refine ⟨fun r t σ σ' w h he => (by cases h), fun r t l w h he => ?_⟩
    have hr : ∀ x ∈ toL rest, ∃ σ, Of r t σ x.2 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    unfold updIts at he ⊢
    cases h1 : l.lookup key with
    | none =>
      simp only [h1] at he ⊢
      obtain ⟨k1, k2⟩ := ihr.2 r t l _ hr he
      exact ⟨k1.trans (by simp [toL]), k2⟩
    | some σ' =>
      simp only [h1] at he ⊢
      obtain ⟨σ, ha⟩ := h (key, a) (by simp [toL])
      cases h2 : (upd P a r σ' w).err with
      | some e => simp only [h2] at he; cases he
      | none =>
        simp only [h2] at he ⊢
        obtain ⟨k1, k2⟩ := ihr.2 r t l _ hr he
        refine ⟨by simpa [toL] using k1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨σ', h1, iha.1 _ _ _ _ _ ha h2⟩
        · exact k2 x hx
  | bnd m h arg f pe t s k q ihk ihq =>
    refine ⟨fun r t σ σ' w ho he => ?_, fun r t l w _ _ => ⟨by simp [updIts, toL], by simp [updIts]⟩⟩
    have hgo : ∀ σ w, (mk P f r σ m w).err = none → Of r f σ (mk P f r σ m w).i := fun σ w h => mk_of P f r m σ w h
    unfold upd at he ⊢
    dsimp only at he ⊢
    have hk := fun t σ0 => ihk.1 r t σ0 (shownScope arg σ' s) w
    generalize upd P k r (shownScope arg σ' s) w = o at hk he ⊢
    cases h1 : o.err with
    | some e =>
      simp only [h1] at he ⊢
      cases ho <;> exact caught_of σ' e _ hgo he
    | none =>
      simp only [h1] at he ⊢
      cases ho with
      | ok _ _ _ _ _ _ _ _ _ ho => exact .ok _ _ _ _ _ _ _ _ _ (hk _ _ ho h1)
      | failed _ _ _ _ _ _ _ _ e _ hF ho => exact .failed _ _ _ _ _ _ _ _ _ _ hF (hk _ _ ho h1)
      | quiet _ _ _ _ _ _ _ _ e hF hO =>
        have h2 := hk _ _ (Of.nil r σ) h1
        generalize o.i = oi at h2
        cases h2
        exact .quiet _ _ _ _ _ _ _ _ _ hF hO
      | wait _ _ _ _ _ _ _ _ v _ _ hP _ ho hq =>
        by_cases hb : busy o.i = true
        · simp only [hb, ite_true] at he ⊢
          exact .wait _ _ _ _ _ _ _ _ _ _ _ hP hb (hk _ _ ho h1) (ihq.1 _ _ _ _ _ hq he)
        · simp only [hb]; exact .ok _ _ _ _ _ _ _ _ _ (hk _ _ ho h1)

/-- **Updating without an exception** gives the content of the template in the new scope (renderer.cross.reactivity). -/
theorem upd_of (P : Answers) {r : Rd} {t : Tm E} {σ σ' : E} {w : World} {i : Inst E} (h : Of r t σ i) (he : (upd P i r σ' w).err = none) :
    Of r t σ' (upd P i r σ' w).i := (upd_of_both P i).1 r t σ σ' w h he

/-! ## What an update keeps -/

/-- The crossings of an instance that no block of it contains: those of its components and snippets, also in elements and
    in the content of other crossings. -/
def fixed : Inst E → List Cr
  | .seq a b => fixed a ++ fixed b
  | .elem _ _ _ k => fixed k
  | .here _ k => fixed k
  | .cross c _ k => c :: fixed k
  | _ => []

/-- An update keeps them: the node, the container and the markers of a crossing are the same, also when the update throws. -/
theorem upd_fixed (P : Answers) (i : Inst E) : ∀ (r : Rd) (σ : E) (w : World), fixed (upd P i r σ w).i = fixed i := by
  induction i with
  | seq a b iha ihb =>
    intro r σ w
    unfold upd
    cases h : (upd P a r σ w).err <;> simp only [h, fixed, iha, ihb]
  | text n s e => intro r σ w; unfold upd; cases h : e σ <;> rfl
  | wait n s b e =>
    intro r σ w
    unfold upd
    cases h : e σ with
    | none => rfl
    | some x => cases x <;> rfl
  | elem n m name k ih => intro r σ w; exact ih _ _ _
  | here props k ih => intro r σ w; exact ih _ _ _
  | cross c props k ih => intro r σ w; simp only [upd, fixed, ih]
  | cond m b c x y k ih =>
    intro r σ w
    unfold upd
    cases h : c σ with
    | error e => rfl
    | ok b' => by_cases hb : b' = b <;> simp [hb, fixed]
  | each m items t its ih =>
    intro r σ w
    unfold upd
    cases h : items σ with
    | error e => rfl
    | ok l =>
      by_cases hn : (l.map (·.1)).Nodup
      · simp only [hn, ite_true]; cases h2 : (updIts P its r l w).err <;> rfl
      · simp only [hn]; rfl
  | bnd m h arg f pe t s k q ihk ihq =>
    intro r σ w
    have hc : ∀ (go : E → World → Out E) k e w, fixed (caught go r σ m h arg f pe t s k q e w).i = [] := fun go k e w => by
      unfold caught
      by_cases hA : h.able = true
      · by_cases hF : h.failed = true <;> simp [hA, hF, fixed]
      · simp [hA, fixed]
    unfold upd
    dsimp only
    cases h1 : (upd P k r (shownScope arg σ s) w).err with
    | some e => simp only [hc]; rfl
    | none =>
      cases s with
      | wait v => dsimp only; by_cases hb : busy (upd P k r (shownScope arg σ (.wait v)) w).i = true <;> simp [hb, fixed]
      | ok => rfl
      | failed e => rfl
  | _ => intro r σ w; rfl

/-- The items that are not placed yet, and those that are, are all in the result. -/
theorem arr_keeps {go : E → World → Out E} {r : Rd} {m : Nat} : ∀ (l : List (String × E)) (rem done : List (String × Inst E)) (w : World),
    ∀ x ∈ rem ++ done, x ∈ (arr go r m l rem done w).l
  | [], _, _, _, _, hx => hx
  | (key, σ) :: l, rem, done, w, x, hx => by
    unfold arr
    cases h : pull key rem with
    | some y =>
      obtain ⟨a, rem'⟩ := y
      obtain ⟨A, B, rfl, rfl⟩ := pull_eq key rem a rem' h
      refine arr_keeps l _ _ _ x ?_
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (hx | hx | hx) | hx <;> simp [hx]
    | none =>
      dsimp only
      cases h2 : (go σ w).err with
      | some e => simp only [List.mem_append] at hx ⊢; exact hx.imp_right .inl
      | none => exact arr_keeps l _ _ _ x (by simp only [List.mem_append] at hx ⊢; exact hx.imp_right .inl)

/-- An item whose key is in the new collection stays, with its crossings. -/
theorem updIts_keeps (P : Answers) (r : Rd) (l : List (String × E)) : ∀ (i : Inst E) (w : World), (updIts P i r l w).err = none →
    ∀ key a, (key, a) ∈ toL i → key ∈ l.map (·.1) → ∃ a', (key, a') ∈ (updIts P i r l w).l ∧ fixed a' = fixed a := by
  intro i
  induction i with
  | item k b rest _ ihr =>
    intro w he key a hm hk
    unfold updIts at he ⊢
    have hl : ∀ k, l.lookup k = none → k ∉ l.map (·.1) := fun k h hm => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      have := List.lookup_eq_none_iff.mp h x hx
      simp at this
    cases h1 : l.lookup k with
    | none =>
      simp only [h1] at he ⊢
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact absurd hk (hl _ h1)
      · exact ihr _ he key a hm hk
    | some σ =>
      simp only [h1] at he ⊢
      cases h2 : (upd P b r σ w).err with
      | some e => simp only [h2] at he; cases he
      | none =>
        simp only [h2] at he ⊢
        rcases List.mem_cons.mp hm with hm | hm
        · cases hm; exact ⟨_, List.mem_cons_self, upd_fixed P b r σ w⟩
        · obtain ⟨a', h3, h4⟩ := ihr _ he key a hm hk
          exact ⟨a', List.mem_cons_of_mem _ h3, h4⟩
  | _ => intro w he key a hm; simp [toL] at hm

end SvelteElements.Pkg22CustomRenderers07
