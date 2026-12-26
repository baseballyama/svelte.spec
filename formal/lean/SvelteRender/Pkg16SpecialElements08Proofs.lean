/-
  Annex D.6 (SvelteRender), package 16-special-elements-08, part 2: the invariants of the machine of
  SvelteRender/Pkg16SpecialElements08.lean.

  * `planOf_ok`: the context that the machine hands down agrees with the walk over the enclosing
    constructs (sec-svelteelementnamespace step 2), at every node.
  * `Upd`: what an instantiation or an update makes of the elements that were there: each element that a
    `svelte:element` shows afterwards is an old one with the same namespace, or it is new and was created
    in the namespace of ElementCreationNamespace (`Made`); no two elements have the same identity.
  * `run_inv`: the same for all states of a run.
-/
import SvelteRender.Pkg16SpecialElements08

namespace SvelteRender.Pkg16SpecialElements08

open SvelteCore SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt

variable {V : Type}

/-! ## Completions -/

theorem rbind_ok {α β ε : Type} {m : Except ε α} {k : α → Except ε β} {b : β} (h : (m >>= k) = .ok b) :
    ∃ a, m = .ok a ∧ k a = .ok b := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem bind_ok {α β : Type} {m : M V α} {k : α → M V β} {c c' : Nat} {b : β}
    (h : (m >>= k) c = .ok (b, c')) : ∃ a c1, m c = .ok (a, c1) ∧ k a c1 = .ok (b, c') := by
  obtain ⟨⟨a, c1⟩, h1, h2⟩ := rbind_ok (m := m c) (k := fun p => k p.1 p.2) h
  exact ⟨a, c1, h1, h2⟩

theorem pure_ok {α : Type} {a b : α} {c c' : Nat} (h : (pure a : M V α) c = .ok (b, c')) :
    b = a ∧ c' = c := by
  cases h; exact ⟨rfl, rfl⟩

theorem rpure_ok {α ε : Type} {a b : α} (h : (pure a : Except ε α) = .ok b) : b = a := by
  cases h; rfl

theorem ev_ok {α : Type} {r : R V α} {a : α} {c c' : Nat} (h : ev r c = .ok (a, c')) :
    r = .ok a ∧ c' = c := by
  cases r with
  | error e => cases h
  | ok x => cases h; exact ⟨rfl, rfl⟩

theorem fresh_ok {i c c' : Nat} (h : (fresh : M V Nat) c = .ok (i, c')) : i = c ∧ c' = c + 1 := by
  cases h; exact ⟨rfl, rfl⟩

/-! ## The static contexts agree with SvelteElementNamespace -/

/-- The namespace that a context hands down is that of step 2 of SvelteElementNamespace for the enclosing
    constructs `A` (sec-svelteelementnamespace). -/
def Cx (f : FCtx) (A : List Frame) : Prop := f.seNs = ancNs f.optNs A

theorem snsOf_eq {f : FCtx} {A : List Frame} (h : Cx f A) (x : Xm) : snsOf f x = staticNs f.optNs x A := by
  cases x <;> first | rfl | exact h

/-- What a plan says about the context of its content, below the constructs `A` (`planOf_ok`). -/
def PlanOk (f : FCtx) (A : List Frame) : Plan V → Prop
  | .none => True
  | .el name ens f' _ _ => f'.optNs = f.optNs ∧ Cx f' (.regular name ens :: A)
  | .dyn x sns _ xv f' _ => sns = staticNs f.optNs x A ∧ (x = .expr ↔ xv.isSome) ∧ f'.optNs = f.optNs ∧
      Cx f' (.dynamic x :: A)
  | .block _ _ f' _ _ => f'.optNs = f.optNs ∧ Cx f' (.block :: A)
  | .each _ _ => True
  | .tmpl _ f' _ => Cx f' []

theorem xvOf_ok {C : RCtx V} {sc : Sc V} {a : Option AVal} {xv : Option V} (h : xvOf C sc a = .ok xv) :
    xmOf a = .expr ↔ xv.isSome := by
  unfold xvOf at h
  split at h
  · cases h; simp [xmOf]
  · cases h; simp [xmOf]
  · rename_i a hne
    obtain ⟨v, -, h⟩ := rbind_ok h
    cases h
    cases a <;> simp_all [xmOf]

theorem planDyn_ok {C : RCtx V} {sc : Sc V} {f : FCtx} {A : List Frame} (hf : Cx f A) {e : Element}
    {p : Plan V} (h : planDyn C sc f e = .ok p) : PlanOk f A p := by
  unfold planDyn at h
  split at h
  · cases h
  obtain ⟨v, -, h⟩ := rbind_ok h
  split at h
  · split at h
    · cases h
    · obtain ⟨xv, hx, h⟩ := rbind_ok h
      cases h
      refine ⟨snsOf_eq hf _, xvOf_ok hx, rfl, ?_⟩
      show snsOf f _ = ancNs f.optNs _
      rw [snsOf_eq hf]
      cases xmOf (xmlnsAttr e.attributes) <;> rfl
  · cases h; trivial

theorem planComp_ok {E : Env} {C : RCtx V} {sc : Sc V} {f : FCtx} {A : List Frame} {fns : Ns}
    {e : Element} {p : Plan V} (h : planComp E C sc f fns e = .ok p) : PlanOk f A p := by
  unfold planComp at h
  split at h
  · obtain ⟨_, -, h⟩ := rbind_ok h
    obtain ⟨_, -, h⟩ := rbind_ok h
    cases h
    exact rfl
  all_goals cases h

theorem planRender_ok {C : RCtx V} {rc : Js → Option (String × List Js × Bool)} {sc : Sc V} {f : FCtx}
    {A : List Frame} {js : Js} {p : Plan V} (h : planRender C rc sc js = .ok p) : PlanOk f A p := by
  unfold planRender at h
  split at h
  · cases h
  split at h
  · obtain ⟨_, -, h⟩ := rbind_ok h
    dsimp only at h
    split at h <;>
      (obtain ⟨_, -, h⟩ := rbind_ok h
       cases h
       exact rfl)
  · split at h
    · cases h; trivial
    · cases h
  · cases h

theorem planEach_ok {C : RCtx V} {sc : Sc V} {f : FCtx} {A : List Frame} (hf : Cx f A) {b : EachBlock}
    {p : Plan V} (h : planEach C sc f b = .ok p) : PlanOk f A p := by
  unfold planEach at h
  obtain ⟨_, -, h⟩ := rbind_ok h
  obtain ⟨_, -, h⟩ := rbind_ok h
  obtain ⟨_, -, h⟩ := rbind_ok h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨rfl, hf⟩
    · cases h; trivial

theorem planAwait_ok {C : RCtx V} {sc : Sc V} {f : FCtx} {A : List Frame} (hf : Cx f A) {b : AwaitBlock}
    {p : Plan V} (h : planAwait C sc f b = .ok p) : PlanOk f A p := by
  unfold planAwait at h
  obtain ⟨_, -, h⟩ := rbind_ok h
  obtain ⟨_, -, h⟩ := rbind_ok h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, hf⟩
  · split at h <;>
      (obtain ⟨_, -, h⟩ := rbind_ok h
       cases h; exact ⟨rfl, hf⟩)
  · split at h
    · split at h <;>
        (obtain ⟨_, -, h⟩ := rbind_ok h
         cases h; exact ⟨rfl, hf⟩)
    · cases h

theorem planElement_ok {E : Env} {C : RCtx V} {sc : Sc V} {f : FCtx} {A : List Frame} (hf : Cx f A)
    {fns : Ns} {e : Element} {p : Plan V} (h : planElement E C sc f fns e = .ok p) : PlanOk f A p := by
  unfold planElement at h
  split at h
  · cases h
    refine ⟨rfl, ?_⟩
    simp only [Cx, FCtx.inside, ancNs, beq_iff_eq]
  · exact planDyn_ok hf h
  · exact planComp_ok h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, hf⟩
  · cases h; exact ⟨rfl, hf⟩
  all_goals first
    | (cases h; trivial)
    | cases h

/-- **The machine hands down the namespace of SvelteElementNamespace** (sec-svelteelementnamespace step
    2): below the constructs `A`, every node of a fragment gives the context of its content the namespace
    of the walk over `A` and the construct of the node itself. -/
theorem planOf_ok {E : Env} {C : RCtx V} {rc : Js → Option (String × List Js × Bool)} {sc : Sc V}
    {f : FCtx} {A : List Frame} (hf : Cx f A) {fns : Ns} {nd : Node} {p : Plan V}
    (h : planOf E C rc sc f fns nd = .ok p) : PlanOk f A p := by
  unfold planOf at h
  split at h
  · exact planElement_ok hf h
  · obtain ⟨_, -, h⟩ := rbind_ok h
    cases h; exact ⟨rfl, hf⟩
  · exact planEach_ok hf h
  · exact planAwait_ok hf h
  · obtain ⟨_, -, h⟩ := rbind_ok h
    cases h; exact ⟨rfl, hf⟩
  · exact planRender_ok h
  · cases h
  · cases h; trivial

/-! ## What an update makes of the elements -/

/-- The element was created in the namespace of ElementCreationNamespace (sec-elementcreationnamespace):
    with an `xmlns` attribute that is not a text, the HTML namespace if its value `xv` is nullish and else
    the String of that value (step 1); otherwise the namespace of steps 2 to 5 for the static namespace of
    SvelteElementNamespace. -/
def Made (C : RCtx V) (o : Occ V) : Prop :=
  match o.x with
  | .expr => ∃ v, o.xv = some v ∧ (C.nullish v = true → o.ns = htmlUri) ∧
      (C.nullish v = false → C.text v = .ok o.ns)
  | x => o.ns = nsUri (creationNs (staticNs o.opt x o.anc) o.tag)

/-- `o` is the element `o0` later (svelte-element.tag-same): the same node, in the same place of the
    template, with the same tag and the same namespace. Only the value of the attribute can differ. -/
def Kept (o0 o : Occ V) : Prop :=
  o.id = o0.id ∧ o.ns = o0.ns ∧ o.tag = o0.tag ∧ o.x = o0.x ∧ o.opt = o0.opt ∧ o.anc = o0.anc

theorem Kept.refl (o : Occ V) : Kept o o := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {a b c : Occ V} (h1 : Kept a b) (h2 : Kept b c) : Kept a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

/-- What a step of the machine makes, from the next identity `c` to `c'`, of the elements `oi` and the
    shown `svelte:element`s `oo`: the elements `ni` and the shown `svelte:element`s `no`. -/
structure Upd (C : RCtx V) (c : Nat) (oi : List Nat) (oo : List (Occ V)) (ni : List Nat)
    (no : List (Occ V)) (c' : Nat) : Prop where
  le : c ≤ c'
  sub : ∀ i ∈ ni, i ∈ oi ∨ (c ≤ i ∧ i < c')
  nodup : oi.Nodup → (∀ i ∈ oi, i < c) → ni.Nodup
  occs : ∀ o ∈ no, (∃ o0 ∈ oo, Kept o0 o) ∨ (Made C o ∧ c ≤ o.id ∧ o.id < c')

theorem Upd.nil {C : RCtx V} {c : Nat} {oi : List Nat} {oo : List (Occ V)} : Upd C c oi oo [] [] c :=
  ⟨Nat.le_refl _, fun _ h => (by cases h), fun _ _ => List.nodup_nil, fun _ h => (by cases h)⟩

theorem Upd.weaken {C : RCtx V} {c c' : Nat} {ni oi : List Nat} {no oo : List (Occ V)}
    (h : Upd C c [] [] ni no c') : Upd C c oi oo ni no c' :=
  ⟨h.le, fun i hi => (h.sub i hi).elim (fun h => by cases h) .inr,
    fun _ _ => h.nodup List.nodup_nil (fun _ h => by cases h),
    fun o ho => (h.occs o ho).elim (fun ⟨_, h, _⟩ => by cases h) .inr⟩

theorem Upd.append {C : RCtx V} {c c1 c' : Nat} {oi oi1 oi2 ni1 ni2 : List Nat}
    {oo oo1 oo2 no1 no2 : List (Occ V)} (h1 : Upd C c oi1 oo1 ni1 no1 c1)
    (h2 : Upd C c1 oi2 oo2 ni2 no2 c') (hi : oi.Perm (oi1 ++ oi2)) (ho1 : ∀ o ∈ oo1, o ∈ oo)
    (ho2 : ∀ o ∈ oo2, o ∈ oo) : Upd C c oi oo (ni1 ++ ni2) (no1 ++ no2) c' where
  le := Nat.le_trans h1.le h2.le
  sub := fun i h => by
    have l1 := h1.le
    have l2 := h2.le
    rcases List.mem_append.mp h with h | h
    · rcases h1.sub i h with h | h
      · exact .inl (hi.mem_iff.mpr (List.mem_append_left _ h))
      · exact .inr ⟨h.1, by omega⟩
    · rcases h2.sub i h with h | h
      · exact .inl (hi.mem_iff.mpr (List.mem_append_right _ h))
      · exact .inr ⟨by omega, h.2⟩
  nodup := fun hn hlt => by
    have hn' := hi.nodup_iff.mp hn
    obtain ⟨hn1, hn2, hd⟩ := List.nodup_append.mp hn'
    have hl1 : ∀ i ∈ oi1, i < c := fun i h => hlt i (hi.mem_iff.mpr (List.mem_append_left _ h))
    have hl2 : ∀ i ∈ oi2, i < c := fun i h => hlt i (hi.mem_iff.mpr (List.mem_append_right _ h))
    have l1 := h1.le
    refine List.nodup_append.mpr ⟨h1.nodup hn1 hl1, h2.nodup hn2 (fun i h => ?_), ?_⟩
    · have := hl2 i h; omega
    · intro a ha b hb hab
      subst hab
      rcases h1.sub a ha with h | h <;> rcases h2.sub a hb with h' | h'
      · exact hd a h a h' rfl
      · have := hl1 a h; omega
      · have := hl2 a h'; omega
      · omega
  occs := fun o h => by
    have l1 := h1.le
    have l2 := h2.le
    rcases List.mem_append.mp h with h | h
    · rcases h1.occs o h with ⟨o0, h0, hk⟩ | ⟨hm, h3, h4⟩
      · exact .inl ⟨o0, ho1 _ h0, hk⟩
      · exact .inr ⟨hm, h3, by omega⟩
    · rcases h2.occs o h with ⟨o0, h0, hk⟩ | ⟨hm, h3, h4⟩
      · exact .inl ⟨o0, ho2 _ h0, hk⟩
      · exact .inr ⟨hm, by omega, h4⟩

/-- A new element. -/
theorem Upd.new {C : RCtx V} {c : Nat} {no : List (Occ V)} (h : ∀ o ∈ no, Made C o ∧ o.id = c) :
    Upd C c [] [] [c] no (c + 1) :=
  ⟨Nat.le_succ _, fun i hi => .inr (by have := List.mem_singleton.mp hi; omega),
    fun _ _ => by simp, fun o ho => .inr ⟨(h o ho).1, by have := (h o ho).2; omega⟩⟩

/-- An element that stays. -/
theorem Upd.stay {C : RCtx V} {c id : Nat} {oo no : List (Occ V)}
    (h : ∀ o ∈ no, ∃ o0 ∈ oo, Kept o0 o) : Upd C c [id] oo [id] no c :=
  ⟨Nat.le_refl _, fun _ hi => .inl hi, fun h _ => h, fun o ho => .inl (h o ho)⟩

/-! ## Taking an item of an each block -/

theorem takeKey_ok {C : RCtx V} {k : V} : ∀ {olds : List (Inst V)} {k' : V} {ks rest : List (Inst V)},
    takeKey C k olds = some (k', ks, rest) →
      (idsL olds).Perm (idsL ks ++ idsL rest) ∧
      ∀ (opt : Ns) (A : List Frame), (∀ o ∈ occL opt (.block :: A) ks, o ∈ occL opt A olds) ∧
        (∀ o ∈ occL opt A rest, o ∈ occL opt A olds)
  | [], _, _, _, h => by cases h
  | x :: r, k', ks, rest, h => by
    have skip : ∀ {a : V} {b c : List (Inst V)}, takeKey C k r = some (a, b, c) → ks = b → rest = x :: c →
        (idsL (x :: r)).Perm (idsL ks ++ idsL rest) ∧
        ∀ (opt : Ns) (A : List Frame), (∀ o ∈ occL opt (.block :: A) ks, o ∈ occL opt A (x :: r)) ∧
          (∀ o ∈ occL opt A rest, o ∈ occL opt A (x :: r)) := by
      intro a b c ht h1 h2
      subst h1 h2
      obtain ⟨hp, ho⟩ := takeKey_ok ht
      refine ⟨?_, fun opt A => ⟨fun o h => ?_, fun o h => ?_⟩⟩
      · simp only [idsL]
        refine (hp.append_left _).trans ?_
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right _
      · exact List.mem_append_right _ ((ho opt A).1 o h)
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ ((ho opt A).2 o h)
    unfold takeKey at h
    split at h
    · cases h
    · rename_i heq
      cases heq
      split at h
      · cases h
        refine ⟨List.Perm.refl _, fun opt A => ⟨fun o h => List.mem_append_left _ h,
          fun o h => List.mem_append_right _ h⟩⟩
      · split at h
        · rename_i ht
          cases h
          exact skip ht rfl rfl
        · cases h
    · rename_i heq
      cases heq
      split at h
      · rename_i ht
        cases h
        exact skip ht rfl rfl
      · cases h

/-! ## Instantiation and updates -/

section
variable (E : Env) (C : RCtx V) (rc : Js → Option (String × List Js × Bool))

theorem createNs_ok {C : RCtx V} {sns : Ns} {opt : Ns} {x : Xm} {A : List Frame} {t : String}
    {xv : Option V} {ns : String} {id : Nat} (hs : sns = staticNs opt x A) (hx : x = .expr ↔ xv.isSome)
    (h : createNs C sns t xv = .ok ns) : Made C ⟨opt, A, id, x, ns, t, xv⟩ := by
  unfold createNs at h
  cases xv with
  | none =>
    cases rpure_ok h
    subst hs
    cases x with
    | expr => simp at hx
    | none => rfl
    | text t => rfl
  | some v =>
    simp only [Option.isSome_some, iff_true] at hx
    subst hx
    refine ⟨v, rfl, fun hn => ?_, fun hn => ?_⟩
    · simp only [hn, ↓reduceIte] at h
      exact rpure_ok h
    · simpa only [hn, Bool.false_eq_true, ↓reduceIte] using h

/-- Instantiation: every element is new and has the namespace of ElementCreationNamespace. -/
theorem mount_ok : ∀ n : Nat,
    (∀ sc f A pk nodes c is c', Cx f A → mF E C rc n sc f pk nodes c = .ok (is, c') →
      Upd C c [] [] (idsL is) (occL f.optNs A is) c') ∧
    (∀ sc f A fns nodes c is c', Cx f A → mL E C rc n sc f fns nodes c = .ok (is, c') →
      Upd C c [] [] (idsL is) (occL f.optNs A is) c') ∧
    (∀ f A body items c is c', Cx f A → mI E C rc n f body items c = .ok (is, c') →
      Upd C c [] [] (idsL is) (occL f.optNs A is) c') ∧
    (∀ sc f A p c i c', Cx f A → PlanOk f A p → mP E C rc n sc f p c = .ok (i, c') →
      Upd C c [] [] (ids i) (occ f.optNs A i) c') := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> 
      first
      | (unfold mF at h; cases h)
      | (unfold mL at h; cases h)
      | (unfold mI at h; cases h)
      | (unfold mP at h; cases h)
  | succ n ih =>
    obtain ⟨ihF, ihL, ihI, ihP⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sc f A pk nodes c is c' hf h
      unfold mF at h
      replace h := bind_ok h; obtain ⟨s, c1, h1, h⟩ := h
      obtain ⟨-, rfl⟩ := ev_ok h1
      exact ihL _ (f.below _) A _ _ _ _ _ hf h
    · intro sc f A fns nodes c is c' hf h
      cases nodes with
      | nil =>
        unfold mL at h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact .nil
      | cons nd r =>
        unfold mL at h
        replace h := bind_ok h; obtain ⟨p, c1, h1, h⟩ := h
        obtain ⟨hp, rfl⟩ := ev_ok h1
        replace h := bind_ok h; obtain ⟨a, c2, h2, h⟩ := h
        replace h := bind_ok h; obtain ⟨b, c3, h3, h⟩ := h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact (ihP _ _ _ _ _ _ _ hf (planOf_ok hf hp) h2).append (ihL _ _ _ _ _ _ _ _ hf h3)
          (.refl _) (fun _ h => h) (fun _ h => h)
    · intro f A body items c is c' hf h
      cases items with
      | nil =>
        unfold mI at h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact .nil
      | cons it r =>
        obtain ⟨s, k⟩ := it
        unfold mI at h
        replace h := bind_ok h; obtain ⟨a, c2, h2, h⟩ := h
        replace h := bind_ok h; obtain ⟨b, c3, h3, h⟩ := h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact (ihF _ f (.block :: A) _ _ _ _ _ hf h2).append (ihI _ _ _ _ _ _ _ hf h3)
          (.refl _) (fun _ h => h) (fun _ h => h)
    · intro sc f A p c i c' hf hp h
      unfold mP at h
      split at h
      · obtain ⟨rfl, rfl⟩ := pure_ok h
        exact .nil
      · replace h := bind_ok h; obtain ⟨id, c1, h1, h⟩ := h
        obtain ⟨rfl, rfl⟩ := fresh_ok h1
        replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        have hk := ihF _ _ _ _ _ _ _ _ hp.2 h2
        rw [hp.1] at hk
        exact (Upd.new (no := []) (fun _ h => by cases h)).append hk (.refl _) (fun _ h => h) (fun _ h => h)
      · replace h := bind_ok h; obtain ⟨ns, c0, h0, h⟩ := h
        obtain ⟨hn, rfl⟩ := ev_ok h0
        replace h := bind_ok h; obtain ⟨id, c1, h1, h⟩ := h
        obtain ⟨rfl, rfl⟩ := fresh_ok h1
        replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        have hk := ihF _ _ _ _ _ _ _ _ hp.2.2.2 h2
        rw [hp.2.2.1] at hk
        refine (Upd.new (fun o ho => ?_)).append hk (.refl _) (fun _ h => h) (fun _ h => h)
        cases List.mem_singleton.mp ho
        exact ⟨createNs_ok hp.1 hp.2.1 hn, rfl⟩
      · replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        have hk := ihF _ _ _ _ _ _ _ _ hp.2 h2
        rw [hp.1] at hk
        exact hk
      · replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact ihI _ (.block :: A) _ _ _ _ _ hf h2
      · replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact ihF _ _ _ _ _ _ _ _ hp h2

/-- Updates: every element that is shown afterwards is new and has the namespace of
    ElementCreationNamespace, or was shown before and has the namespace that it had. -/
theorem update_ok : ∀ n : Nat,
    (∀ sc f A pk nodes olds c is c', Cx f A → uF E C rc n sc f pk nodes olds c = .ok (is, c') →
      Upd C c (idsL olds) (occL f.optNs A olds) (idsL is) (occL f.optNs A is) c') ∧
    (∀ sc f A fns nodes olds c is c', Cx f A → uL E C rc n sc f fns nodes olds c = .ok (is, c') →
      Upd C c (idsL olds) (occL f.optNs A olds) (idsL is) (occL f.optNs A is) c') ∧
    (∀ f A body items olds c is c', Cx f A → uI E C rc n f body items olds c = .ok (is, c') →
      Upd C c (idsL olds) (occL f.optNs A olds) (idsL is) (occL f.optNs A is) c') ∧
    (∀ sc f A p old c i c', Cx f A → PlanOk f A p → uP E C rc n sc f p old c = .ok (i, c') →
      Upd C c (ids old) (occ f.optNs A old) (ids i) (occ f.optNs A i) c') := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> 
      first
      | (unfold uF at h; cases h)
      | (unfold uL at h; cases h)
      | (unfold uI at h; cases h)
      | (unfold uP at h; cases h)
  | succ n ih =>
    obtain ⟨ihF, ihL, ihI, ihP⟩ := ih
    obtain ⟨mtF, mtL, mtI, mtP⟩ := mount_ok E C rc n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sc f A pk nodes olds c is c' hf h
      unfold uF at h
      replace h := bind_ok h; obtain ⟨s, c1, h1, h⟩ := h
      obtain ⟨-, rfl⟩ := ev_ok h1
      exact ihL _ (f.below _) A _ _ _ _ _ _ hf h
    · intro sc f A fns nodes olds c is c' hf h
      cases nodes with
      | nil =>
        unfold uL at h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact .nil
      | cons nd r =>
        cases olds with
        | nil =>
          unfold uL at h
          exact mtL _ _ _ _ _ _ _ _ hf h
        | cons x xs =>
          unfold uL at h
          replace h := bind_ok h; obtain ⟨p, c1, h1, h⟩ := h
          obtain ⟨hp, rfl⟩ := ev_ok h1
          replace h := bind_ok h; obtain ⟨a, c2, h2, h⟩ := h
          replace h := bind_ok h; obtain ⟨b, c3, h3, h⟩ := h
          obtain ⟨rfl, rfl⟩ := pure_ok h
          exact (ihP _ _ _ _ _ _ _ _ hf (planOf_ok hf hp) h2).append (ihL _ _ _ _ _ _ _ _ _ hf h3)
            (.refl _) (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)
    · intro f A body items olds c is c' hf h
      cases items with
      | nil =>
        unfold uI at h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact .nil
      | cons it r =>
        obtain ⟨s, k⟩ := it
        unfold uI at h
        cases ht : takeKey C k olds with
        | some t =>
          obtain ⟨k', ks, rest⟩ := t
          simp only [ht] at h
          replace h := bind_ok h; obtain ⟨a, c2, h2, h⟩ := h
          replace h := bind_ok h; obtain ⟨b, c3, h3, h⟩ := h
          obtain ⟨rfl, rfl⟩ := pure_ok h
          obtain ⟨hperm, ho⟩ := takeKey_ok ht
          exact (ihF _ f (.block :: A) _ _ _ _ _ _ hf h2).append (ihI _ _ _ _ _ _ _ _ hf h3)
            hperm (ho _ _).1 (ho _ _).2
        | none =>
          simp only [ht] at h
          replace h := bind_ok h; obtain ⟨a, c2, h2, h⟩ := h
          replace h := bind_ok h; obtain ⟨b, c3, h3, h⟩ := h
          obtain ⟨rfl, rfl⟩ := pure_ok h
          exact (mtF _ f (.block :: A) _ _ _ _ _ hf h2).append (ihI _ _ _ _ _ _ _ _ hf h3)
            (.refl _) (fun _ h => by cases h) (fun _ h => h)
    · intro sc f A p old c i c' hf hp h
      unfold uP at h
      split at h
      · split at h
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := heq
          replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
          obtain ⟨rfl, rfl⟩ := pure_ok h
          have hk := ihF _ _ _ _ _ _ _ _ _ hp.2 h2
          rw [hp.1] at hk
          exact (Upd.stay (oo := []) (no := []) (fun _ h => by cases h)).append hk (.refl _)
            (fun _ h => by cases h) (fun _ h => h)
        · exact (mtP _ _ _ _ _ _ _ hf hp h).weaken
      · split at h
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := heq
          replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
          obtain ⟨rfl, rfl⟩ := pure_ok h
          have hk := ihF _ _ _ _ _ _ _ _ _ hp.2.2.2 h2
          rw [hp.2.2.1] at hk
          refine (Upd.stay (fun o ho => ?_)).append hk (.refl _)
            (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)
          cases List.mem_singleton.mp ho
          exact ⟨_, List.mem_singleton.mpr rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact (mtP _ _ _ _ _ _ _ hf hp h).weaken
      · split at h
        · replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
          obtain ⟨rfl, rfl⟩ := pure_ok h
          have hk := ihF _ _ _ _ _ _ _ _ _ hp.2 h2
          rw [hp.1] at hk
          exact hk
        · exact (mtP _ _ _ _ _ _ _ hf hp h).weaken
      · replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact ihI _ (.block :: A) _ _ _ _ _ _ hf h2
      · split at h
        · rename_i heq
          subst heq
          replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
          obtain ⟨rfl, rfl⟩ := pure_ok h
          exact ihF _ _ _ _ _ _ _ _ _ hp h2
        · exact (mtP _ _ _ _ _ _ _ hf hp h).weaken
      · exact (mtP _ _ _ _ _ _ _ hf hp h).weaken

/-! ## Runs -/

/-- The element `o` of the newest state of the run `h` was created in the state `s0` of the run: `s0`
    shows it with the namespace that it has now and with the namespace of ElementCreationNamespace, and no
    earlier state has an element with its identity. -/
def CreatedIn (d : Comp) (h : List (St V)) (o : Occ V) : Prop :=
  ∃ later s0 earlier, h = later ++ s0 :: earlier ∧
    (∃ o0 ∈ s0.occs E d, Kept o0 o ∧ Made C o0) ∧ ∀ s ∈ earlier, o.id ∉ idsL s.root

theorem root_cx (d : Comp) : Cx (Rows.rootCtxCo E.co d.fragment) [] := rfl

theorem occ_ids : ∀ (opt : Ns) (A : List Frame) (i : Inst V) (o : Occ V), o ∈ occ opt A i → o.id ∈ ids i := by
  intro opt A i
  refine Inst.rec (motive_1 := fun i => ∀ opt A, ∀ o ∈ occ opt A i, o.id ∈ ids i)
    (motive_2 := fun is => ∀ opt A, ∀ o ∈ occL opt A is, o.id ∈ idsL is) ?_ ?_ ?_ ?_ ?_ ?_ ?_ i opt A
  · intro _ _ o h; cases h
  · intro id name ns kids ih opt A o h
    exact List.mem_append_right _ (ih _ _ o h)
  · intro id x ns tag xv kids ih opt A o h
    rcases List.mem_append.mp h with h | h
    · cases List.mem_singleton.mp h; exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
    · exact List.mem_append_right _ (ih _ _ o h)
  · intro sel kids ih opt A o h; exact ih _ _ o h
  · intro opt' kids ih opt A o h; exact ih _ _ o h
  · intro _ _ o h; cases h
  · intro i is h1 h2 opt A o h
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (h1 _ _ o h)
    · exact List.mem_append_right _ (h2 _ _ o h)

theorem occL_ids (opt : Ns) (A : List Frame) : ∀ (is : List (Inst V)) (o : Occ V), o ∈ occL opt A is →
    o.id ∈ idsL is
  | [], _, h => by cases h
  | i :: is, o, h => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (occ_ids _ _ _ _ h)
    · exact List.mem_append_right _ (occL_ids opt A is o h)

/-- The invariant of the runs: the identities of the newest state are pairwise different, all identities
    of the run are smaller than the next one, and every shown element was created in some state. -/
theorem run_inv {d : Comp} {h : List (St V)} (hr : Run E C rc d h) :
    ∃ s t, h = s :: t ∧ (idsL s.root).Nodup ∧ (∀ s' ∈ h, ∀ i ∈ idsL s'.root, i < s.next) ∧
      ∀ o ∈ s.occs E d, CreatedIn E C d h o := by
  induction hr with
  | @mount sc s hs =>
    unfold start at hs
    split at hs
    · rename_i is c hm
      cases hs
      have hu := (mount_ok E C rc bound).1 _ _ _ _ _ _ _ _ (root_cx E d) hm
      refine ⟨_, [], rfl, hu.nodup List.nodup_nil (fun _ h => by cases h), ?_, ?_⟩
      · intro s' hs' i hi
        cases List.mem_singleton.mp hs'
        exact (hu.sub i hi).elim (fun h => by cases h) (·.2)
      · intro o ho
        refine ⟨[], _, [], rfl, ⟨o, ho, .refl o, ?_⟩, fun _ h => by cases h⟩
        exact (hu.occs o ho).elim (fun ⟨_, h, _⟩ => by cases h) (·.1)
    · cases hs
  | @flush sc s s' t _ hs ih =>
    obtain ⟨_, _, heq, hn, hlt, hc⟩ := ih
    cases heq
    unfold step at hs
    split at hs
    · rename_i is c hm
      cases hs
      have hu := (update_ok E C rc bound).1 _ _ _ _ _ _ _ _ _ (root_cx E d) hm
      refine ⟨_, _, rfl, hu.nodup hn (fun i h => hlt s List.mem_cons_self i h), ?_, ?_⟩
      · intro s1 hs1 i hi
        have hl := hu.le
        rcases List.mem_cons.mp hs1 with rfl | hs1
        · rcases hu.sub i hi with h | h
          · have := hlt s List.mem_cons_self i h; exact Nat.lt_of_lt_of_le this hl
          · exact h.2
        · exact Nat.lt_of_lt_of_le (hlt s1 hs1 i hi) hl
      · intro o ho
        rcases hu.occs o ho with ⟨o0, h0, hk⟩ | ⟨hm, hle, -⟩
        · obtain ⟨later, s0, earlier, e, ⟨o1, h1, hk1, hm1⟩, hne⟩ := hc o0 h0
          exact ⟨_ :: later, s0, earlier, by rw [e]; rfl, ⟨o1, h1, hk1.trans hk, hm1⟩,
            fun s2 h2 => by rw [hk.1]; exact hne s2 h2⟩
        · refine ⟨[], _, _, rfl, ⟨o, ho, .refl o, hm⟩, fun s2 h2 hi => ?_⟩
          have := hlt s2 h2 _ hi
          omega
    · cases hs

/-- The states that the command computes are a run. -/
theorem runFrom_run {d : Comp} : ∀ (scs : List (List (String × V))) (s : St V) (h : List (St V)),
    Run E C rc d (s :: h) → Run E C rc d (runFrom E C rc d s h scs).1
  | [], _, _, hr => hr
  | sc :: scs, s, h, hr => by
    unfold runFrom
    split
    · rename_i s' hs
      exact runFrom_run scs s' (s :: h) (.flush hr hs)
    · exact hr

/-- **The states that the command computes are a run**, or there are none because the mount throws. -/
theorem runAll_run (d : Comp) (scs : List (List (String × V))) :
    (runAll E C rc d scs).1 = [] ∨ Run E C rc d (runAll E C rc d scs).1 := by
  cases scs with
  | nil => exact .inl rfl
  | cons sc scs =>
    simp only [runAll]
    cases hs : start E C rc d sc with
    | ok s => exact .inr (runFrom_run E C rc scs s [] (.mount hs))
    | error e => exact .inl rfl

end

end SvelteRender.Pkg16SpecialElements08
