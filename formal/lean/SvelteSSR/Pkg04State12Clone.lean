/-
  Annex D.7 (SvelteSSR), package 04-state-12: what Snapshot returns (sec-snapshot, sec-snapshot-clone): a copy with the values of the
  original at that time, which shares no object with it.
-/
import SvelteSSR.Pkg04State12Trace

namespace SvelteSSR.Pkg04State12

/-- `v'` is the image of `v`: the value itself (a primitive value, a function, or an instance that cannot be cloned), or the copy of
  the object, `R` being the pairs of objects and copies. -/
def Img (h0 : Heap) (R : List (Nat × Nat)) (v v' : Val) : Prop :=
  (v' = v ∧ ∀ a, v = .ref a → ∃ o, h0[a]? = some o ∧ o.kind ≠ .arr ∧ o.kind ≠ .plain) ∨ ∃ a b, v = .ref a ∧ v' = .ref b ∧ (a, b) ∈ R

/-- The same keys in the same order, with images as values. -/
def Pairs (I : Val → Val → Prop) : Props → Props → Prop
  | [], [] => True
  | (k, v) :: ps, (k', v') :: qs => k = k' ∧ I v v' ∧ Pairs I ps qs
  | _, _ => False

/-- The object `p.2` is a finished copy of `p.1`: of its kind, with the images of its public properties. -/
def Done (h0 h : Heap) (R : List (Nat × Nat)) (p : Nat × Nat) : Prop :=
  ∃ o ps, h0[p.1]? = some o ∧ h[p.2]? = some ⟨o.kind.copy, ps⟩ ∧ Pairs (Img h0 R) (o.props.filter pub) ps

theorem Img.mono {h0 : Heap} {R R' : List (Nat × Nat)} (hR : ∀ p ∈ R, p ∈ R') {v v' : Val} (h : Img h0 R v v') : Img h0 R' v v' :=
  h.imp id (fun ⟨a, b, h1, h2, h3⟩ => ⟨a, b, h1, h2, hR _ h3⟩)

theorem Pairs.mono {I J : Val → Val → Prop} (h : ∀ v v', I v v' → J v v') : ∀ {ps qs : Props}, Pairs I ps qs → Pairs J ps qs
  | [], [], _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨h1, h2, h3⟩ => ⟨h1, h _ _ h2, h3.mono h⟩

theorem Done.mono {h0 h h' : Heap} {R R' : List (Nat × Nat)} (hR : ∀ p ∈ R, p ∈ R') (e : Ext h h') {p : Nat × Nat} (d : Done h0 h R p) :
    Done h0 h' R' p := by
  obtain ⟨o, ps, h1, h2, h3⟩ := d
  exact ⟨o, ps, h1, (e.2 _ (List.getElem?_eq_some_iff.mp h2).1).trans h2, h3.mono (fun _ _ => Img.mono hR)⟩

/-- What a call of Clone adds: copies that are finished, all of them new objects. -/
def Adds (h0 h h' : Heap) (R R' cl' : List (Nat × Nat)) : Prop :=
  (∀ p ∈ R, p ∈ R') ∧ (∀ p ∈ cl', p ∈ R') ∧ ∀ p ∈ R', p ∈ R ∨ (h.length ≤ p.2 ∧ Done h0 h' R' p)

theorem cloneProps_adds {h0 : Heap} {f : Val → Heap → List (Nat × Nat) → Bool → CR Val}
    (hx : ∀ v h cl bad v' h' cl' bad', f v h cl bad = .ok v' h' cl' bad' → Ext h h')
    (hf : ∀ v h cl bad v' h' cl' bad', f v h cl bad = .ok v' h' cl' bad' → ∀ R, (∀ p ∈ cl, p ∈ R) → ∃ R', Adds h0 h h' R R' cl' ∧ Img h0 R' v v') :
    ∀ (ps : Props) {h cl bad ps' h' cl' bad'}, cloneProps f ps h cl bad = .ok ps' h' cl' bad' → ∀ R, (∀ p ∈ cl, p ∈ R) →
      ∃ R', Adds h0 h h' R R' cl' ∧ Pairs (Img h0 R') ps ps'
  | [], _, _, _, _, _, _, _, e, R, hR => by cases e; exact ⟨R, ⟨fun _ h => h, hR, fun _ h => Or.inl h⟩, trivial⟩
  | (k, v) :: ps, h, cl, bad, _, _, _, _, e, R, hR => by
    unfold cloneProps at e
    split at e
    · rename_i v1 h1 cl1 bad1 e1
      split at e
      · rename_i ps2 h2 cl2 bad2 e2; cases e
        obtain ⟨R1, ⟨a1, a2, a3⟩, i1⟩ := hf _ _ _ _ _ _ _ _ e1 R hR
        obtain ⟨R2, ⟨b1, b2, b3⟩, i2⟩ := cloneProps_adds hx hf ps e2 R1 a2
        have x1 := hx _ _ _ _ _ _ _ _ e1
        have x2 := cloneProps_ext hx ps e2
        refine ⟨R2, ⟨fun p hp => b1 p (a1 p hp), b2, fun p hp => ?_⟩, rfl, i1.mono b1, i2⟩
        rcases b3 p hp with hp | ⟨hp, hd⟩
        · rcases a3 p hp with hp | ⟨hp, hd⟩
          · exact Or.inl hp
          · exact Or.inr ⟨hp, hd.mono b1 x2⟩
        · exact Or.inr ⟨Nat.le_trans x1.1 hp, hd⟩
      · cases e
      · cases e
    · cases e
    · cases e

theorem lookup_mem {cl : List (Nat × Nat)} {a b : Nat} (h : cl.lookup a = some b) : (a, b) ∈ cl := by
  induction cl with
  | nil => cases h
  | cons p cl ih =>
    obtain ⟨c, d⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · rename_i hc; cases h
      rw [beq_iff_eq] at hc; subst hc; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem clone_adds (h0 : Heap) : ∀ (n : Nat) (st : Bool) (v : Val) (h : Heap) (cl : List (Nat × Nat)) (bad : Bool) (v' : Val) (h' : Heap)
    (cl' : List (Nat × Nat)) (bad' : Bool), clone h0 n st v h cl bad = .ok v' h' cl' bad' → ∀ R, (∀ p ∈ cl, p ∈ R) →
      ∃ R', Adds h0 h h' R R' cl' ∧ Img h0 R' v v'
  | 0, _, _, _, _, _, _, _, _, _, e => by cases e
  | n + 1, st, v, h, cl, bad, v', h', cl', bad', e => by
    intro R hR
    have self : ∀ cl'', (∀ p ∈ cl'', p ∈ R) → Adds h0 h h R R cl'' := fun _ hc => ⟨fun _ h => h, hc, fun _ h => Or.inl h⟩
    unfold clone at e
    cases v with
    | ref a =>
      simp only at e
      split at e
      · rename_i b hb; cases e
        exact ⟨R, self _ hR, Or.inr ⟨a, b, rfl, rfl, hR _ (lookup_mem hb)⟩⟩
      · split at e
        · cases e
        · rename_i o ho
          split at e
          · rename_i hk
            split at e
            · rename_i h1; cases e
              obtain ⟨R', ⟨a1, _, a3⟩, i⟩ := clone_adds h0 n _ _ _ _ _ _ _ _ _ h1 R (by simp)
              exact ⟨R', ⟨a1, fun p hp => a1 p (hR p hp), a3⟩, i⟩
            · cases e
              refine ⟨R, self _ hR, Or.inl ⟨rfl, fun a' ha' => ?_⟩⟩
              cases ha'; exact ⟨o, ho, hk.1⟩
            · cases e
          · split at e
            · rename_i ps h2 cl2 bad2 e2; cases e
              obtain ⟨R', ⟨a1, a2, a3⟩, i⟩ := cloneProps_adds (clone_ext h0 n st) (clone_adds h0 n st) _ e2 ((a, h.length) :: R) (by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hR p hp))
              have x := cloneProps_ext (clone_ext h0 n st) _ e2
              simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at a3
              have hl : h.length < h2.length := by have := x.1; simp at this; omega
              refine ⟨R', ⟨fun p hp => a1 p (List.mem_cons_of_mem _ hp), a2, fun p hp => ?_⟩, Or.inr ⟨a, _, rfl, rfl, a1 _ List.mem_cons_self⟩⟩
              rcases a3 p hp with hp | ⟨hp, o', qs, d1, d2, d3⟩
              · rcases List.mem_cons.mp hp with rfl | hp
                · exact Or.inr ⟨Nat.le_refl _, o, ps, ho, by simp [hl], i⟩
                · exact Or.inl hp
              · exact Or.inr ⟨by omega, o', qs, d1, by rw [List.getElem?_set_ne (by omega)]; exact d2, d3⟩
            · cases e
            · cases e
    | fn i env =>
      simp only at e; split at e <;> cases e
      exact ⟨R, self _ hR, Or.inl ⟨rfl, fun _ h => by cases h⟩⟩
    | _ => cases e; exact ⟨R, self _ hR, Or.inl ⟨rfl, fun _ h => by cases h⟩⟩

/-! ## No object is shared -/

theorem cloneProps_bad {f : Val → Heap → List (Nat × Nat) → Bool → CR Val}
    (hf : ∀ v h cl bad v' h' cl' bad', f v h cl bad = .ok v' h' cl' bad' → bad' = false → bad = false) :
    ∀ (ps : Props) {h cl bad ps' h' cl' bad'}, cloneProps f ps h cl bad = .ok ps' h' cl' bad' → bad' = false → bad = false
  | [], _, _, _, _, _, _, _, e, hb => by cases e; exact hb
  | (k, v) :: ps, h, cl, bad, _, _, _, _, e, hb => by
    unfold cloneProps at e
    split at e
    · rename_i e1
      split at e
      · rename_i e2; cases e
        exact hf _ _ _ _ _ _ _ _ e1 (cloneProps_bad hf ps e2 hb)
      · cases e
      · cases e
    · cases e
    · cases e

theorem clone_bad (h0 : Heap) : ∀ (n : Nat) (st : Bool) (v : Val) (h : Heap) (cl : List (Nat × Nat)) (bad : Bool) (v' : Val) (h' : Heap)
    (cl' : List (Nat × Nat)) (bad' : Bool), clone h0 n st v h cl bad = .ok v' h' cl' bad' → bad' = false → bad = false
  | 0, _, _, _, _, _, _, _, _, _, e, _ => by cases e
  | n + 1, st, v, h, cl, bad, v', h', cl', bad', e, hb => by
    unfold clone at e
    cases v with
    | ref a =>
      simp only at e
      split at e
      · cases e; exact hb
      · split at e
        · cases e
        · split at e
          · split at e
            · rename_i h1; cases e; exact clone_bad h0 n _ _ _ _ _ _ _ _ _ h1 hb
            · cases e; cases hb
            · cases e
          · split at e
            · rename_i h1; cases e; exact cloneProps_bad (clone_bad h0 n st) _ h1 hb
            · cases e
            · cases e
    | fn i env =>
      simp only at e; split at e <;> cases e; cases hb
    | _ => cases e; exact hb

/-- The value is no object with an address below `b0`. -/
def Above (b0 : Nat) (v : Val) : Prop := ∀ a, v = .ref a → b0 ≤ a

/-- The copies, which have addresses from `b0` on, refer only to copies. -/
def Sep (b0 : Nat) (h : Heap) : Prop := ∀ b o, b0 ≤ b → h[b]? = some o → ∀ q ∈ o.props, Above b0 q.2

theorem cloneProps_sep {b0 : Nat} {f : Val → Heap → List (Nat × Nat) → Bool → CR Val}
    (hx : ∀ v h cl bad v' h' cl' bad', f v h cl bad = .ok v' h' cl' bad' → Ext h h')
    (hm : ∀ v h cl bad v' h' cl' bad', f v h cl bad = .ok v' h' cl' bad' → bad' = false → bad = false)
    (hf : ∀ v h cl bad v' h' cl' bad', f v h cl bad = .ok v' h' cl' bad' → bad' = false → b0 ≤ h.length → (∀ p ∈ cl, b0 ≤ p.2) → Sep b0 h →
      (∀ p ∈ cl', b0 ≤ p.2) ∧ Sep b0 h' ∧ Above b0 v') :
    ∀ (ps : Props) {h cl bad ps' h' cl' bad'}, cloneProps f ps h cl bad = .ok ps' h' cl' bad' → bad' = false → b0 ≤ h.length → (∀ p ∈ cl, b0 ≤ p.2) → Sep b0 h →
      (∀ p ∈ cl', b0 ≤ p.2) ∧ Sep b0 h' ∧ ∀ q ∈ ps', Above b0 q.2
  | [], _, _, _, _, _, _, _, e, _, _, h1, h2 => by cases e; exact ⟨h1, h2, by simp⟩
  | (k, v) :: ps, h, cl, bad, _, _, _, _, e, hb, hl, h1, h2 => by
    unfold cloneProps at e
    split at e
    · rename_i e1
      split at e
      · rename_i e2; cases e
        obtain ⟨a1, a2, a3⟩ := hf _ _ _ _ _ _ _ _ e1 (cloneProps_bad hm ps e2 hb) hl h1 h2
        obtain ⟨b1, b2, b3⟩ := cloneProps_sep hx hm hf ps e2 hb (Nat.le_trans hl (hx _ _ _ _ _ _ _ _ e1).1) a1 a2
        refine ⟨b1, b2, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact a3
        · exact b3 q hq
      · cases e
      · cases e
    · cases e
    · cases e

theorem clone_sep (h0 : Heap) (b0 : Nat) : ∀ (n : Nat) (st : Bool) (v : Val) (h : Heap) (cl : List (Nat × Nat)) (bad : Bool) (v' : Val) (h' : Heap)
    (cl' : List (Nat × Nat)) (bad' : Bool), clone h0 n st v h cl bad = .ok v' h' cl' bad' → bad' = false → b0 ≤ h.length → (∀ p ∈ cl, b0 ≤ p.2) → Sep b0 h →
      (∀ p ∈ cl', b0 ≤ p.2) ∧ Sep b0 h' ∧ Above b0 v'
  | 0, _, _, _, _, _, _, _, _, _, e, _, _, _, _ => by cases e
  | n + 1, st, v, h, cl, bad, v', h', cl', bad', e, hb, hl, h1, h2 => by
    unfold clone at e
    cases v with
    | ref a =>
      simp only at e
      split at e
      · rename_i b hb'; cases e
        exact ⟨h1, h2, fun c hc => by cases hc; exact h1 _ (lookup_mem hb')⟩
      · split at e
        · cases e
        · rename_i ob _
          split at e
          · split at e
            · rename_i e1; cases e
              obtain ⟨_, a2, a3⟩ := clone_sep h0 b0 n _ _ _ _ _ _ _ _ _ e1 hb hl (by simp) h2
              exact ⟨h1, a2, a3⟩
            · cases e; cases hb
            · cases e
          · split at e
            · rename_i ps h3 cl3 bad3 e1; cases e
              have x := cloneProps_ext (clone_ext h0 n st) _ e1
              have hs : Sep b0 (h ++ [⟨ob.kind.copy, []⟩]) := by
                intro b o hb1 hb2 q hq
                rw [List.getElem?_append] at hb2
                split at hb2
                · exact h2 b o hb1 hb2 q hq
                · rw [List.getElem?_singleton] at hb2
                  split at hb2
                  · cases hb2; cases hq
                  · cases hb2
              obtain ⟨a1, a2, a3⟩ := cloneProps_sep (clone_ext h0 n st) (clone_bad h0 n st) (clone_sep h0 b0 n st) _ e1 hb (by simp; omega) (by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp
                · exact hl
                · exact h1 p hp) hs
              refine ⟨a1, fun b o hb1 hb2 q hq => ?_, fun c hc => by cases hc; exact hl⟩
              rw [List.getElem?_set] at hb2
              split at hb2
              · split at hb2
                · cases hb2; exact a3 q hq
                · cases hb2
              · exact a2 b o hb1 hb2 q hq
            · cases e
            · cases e
    | fn i env => simp only at e; split at e <;> cases e; cases hb
    | _ => cases e; exact ⟨h1, h2, fun _ h => by cases h⟩

/-! ## Reading through a snapshot -/

/-- The value at a path of keys: `v.k1.k2...`, own properties only. -/
def follow (h : Heap) : Val → List String → Option Val
  | v, [] => some v
  | .ref a, k :: ks => (h[a]?).bind (fun o => (o.props.lookup k).bind (fun w => follow h w ks))
  | _, _ :: _ => none

theorem follow_ext {h h' : Heap} (e : Ext h h') : ∀ (p : List String) (v x : Val), follow h v p = some x → follow h' v p = some x
  | [], _, _, hx => hx
  | k :: ks, v, x, hx => by
    cases v with
    | ref a =>
      simp only [follow, Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨o, h1, w, h2, h3⟩ := hx
      exact ⟨o, (e.2 a (List.getElem?_eq_some_iff.mp h1).1).trans h1, w, h2, follow_ext e ks w x h3⟩
    | _ => cases hx

theorem pairs_lookup {I : Val → Val → Prop} {k : String} {v : Val} : ∀ {ps qs : Props}, Pairs I ps qs → ps.lookup k = some v →
    ∃ v', qs.lookup k = some v' ∧ I v v'
  | [], [], _, h => by cases h
  | (a, b) :: ps, (a', b') :: qs, ⟨h1, h2, h3⟩, h => by
    subst h1
    rw [List.lookup_cons] at h ⊢
    split at h
    · cases h; exact ⟨b', rfl, h2⟩
    · exact pairs_lookup h3 h

theorem lookup_filter {k : String} (hk : k.startsWith "#" = false) : ∀ ps : Props, (ps.filter pub).lookup k = ps.lookup k
  | [] => rfl
  | (a, b) :: ps => by
    rw [List.filter_cons]
    split
    · rw [List.lookup_cons, List.lookup_cons, lookup_filter hk ps]
    · rename_i h
      have : (k == a) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; simp [pub, hk] at h
      rw [List.lookup_cons, this, lookup_filter hk ps]

/-- Every value that can be read from the original by public keys can be read from the image by the same keys: the same primitive
  value or function, or the image of the object. -/
theorem follow_img {h0 h' : Heap} {R : List (Nat × Nat)} (e : Ext h0 h') (hd : ∀ p ∈ R, Done h0 h' R p) :
    ∀ (p : List String) (v v' x : Val), Img h0 R v v' → (∀ k ∈ p, k.startsWith "#" = false) → follow h0 v p = some x →
      ∃ x', follow h' v' p = some x' ∧ (Img h0 R x x' ∨ x' = x)
  | [], v, v', x, i, _, hx => by cases hx; exact ⟨v', rfl, Or.inl i⟩
  | k :: ks, v, v', x, i, hk, hx => by
    rcases i with ⟨rfl, _⟩ | ⟨a, b, rfl, rfl, hR⟩
    · exact ⟨x, follow_ext e _ _ _ hx, Or.inr rfl⟩
    · simp only [follow, Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨o, h1, w, h2, h3⟩ := hx
      obtain ⟨o', ps, d1, d2, d3⟩ := hd _ hR
      rw [h1] at d1; cases d1
      rw [← lookup_filter (hk k List.mem_cons_self)] at h2
      obtain ⟨w', g1, g2⟩ := pairs_lookup d3 h2
      obtain ⟨x', g3, g4⟩ := follow_img e hd ks w w' x g2 (fun k' h => hk k' (List.mem_cons_of_mem _ h)) h3
      exact ⟨x', ⟨_, d2, w', g1, g3⟩, g4⟩

/-- What is read from a value that refers only to copies does not depend on the other objects. -/
theorem follow_sep {b0 : Nat} {h h2 : Heap} (hs : Sep b0 h) (hag : ∀ b, b0 ≤ b → h2[b]? = h[b]?) : ∀ (p : List String) (v : Val), Above b0 v →
    follow h2 v p = follow h v p
  | [], _, _ => rfl
  | k :: ks, v, hv => by
    cases v with
    | ref a =>
      simp only [follow, hag a (hv a rfl)]
      cases ho : h[a]? with
      | none => rfl
      | some o =>
        simp only [Option.bind_some]
        cases hl : o.props.lookup k with
        | none => rfl
        | some w =>
          simp only [Option.bind_some]
          have hm : (k, w) ∈ o.props := by
            clear hs ho
            generalize o.props = ps at hl
            induction ps with
            | nil => cases hl
            | cons q ps ih =>
              obtain ⟨c, d⟩ := q
              rw [List.lookup_cons] at hl
              split at hl
              · rename_i hc; cases hl; rw [beq_iff_eq] at hc; subst hc; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ih hl)
          exact follow_sep hs hag ks w (hs a o (hv a rfl) ho _ hm)
    | _ => rfl

theorem madeAll_warn : ∀ (os : Heap) (a : Nat) (tr : List Ev), ∃ n, madeAll a os tr = n ++ tr ∧ Ev.warn ∉ n
  | [], _, _ => ⟨[], rfl, by simp⟩
  | o :: os, a, tr => by
    obtain ⟨n, h1, h2⟩ := madeAll_warn os (a + 1) (.made a o.props :: tr)
    exact ⟨n ++ [.made a o.props], by simp [madeAll, h1], by simp [h2]⟩

/-- Whether a snapshot of the value has a value that could not be cloned (`uncloned` of sec-snapshot is not empty). -/
def uncloned (v : Val) (s : S) : Bool :=
  match clone s.objs (2 * s.objs.length + 3) false v s.objs [] false with
  | .ok _ _ _ bad => bad
  | _ => true

/-- **Snapshot** (sec-snapshot): the objects that exist do not change. An array or plain object gives a new object. Every primitive
  value that can be read from the value by public keys is read from the copy by the same keys. And if everything could be cloned, what
  is read from the copy does not depend on the objects that existed, whatever is written to them later. The warning is emitted
  exactly when it is enabled and a value could not be cloned. -/
theorem snapshot_spec {dev ign : Bool} {v v' : Val} {s s' : S} (e : snapshot dev ign v s = some (v', s')) :
    Ext s.objs s'.objs ∧ s'.cells = s.cells ∧
    (∀ a o, v = .ref a → s.objs[a]? = some o → (o.kind = .arr ∨ o.kind = .plain) → ∃ b, v' = .ref b ∧ s.objs.length ≤ b ∧
      ∃ ps, s'.objs[b]? = some ⟨o.kind, ps⟩ ∧ ps.map (·.1) = (o.props.filter pub).map (·.1)) ∧
    (∀ p x, (∀ k ∈ p, k.startsWith "#" = false) → follow s.objs v p = some x → (∀ a, x ≠ .ref a) → follow s'.objs v' p = some x) ∧
    ((∃ tr, s'.tr = .warn :: tr ∧ ∃ n, tr = n ++ s.tr ∧ Ev.warn ∉ n) ↔ dev = true ∧ ign = false ∧ uncloned v s = true) ∧
    (uncloned v s = false →
      ∀ h2 : Heap, (∀ b, s.objs.length ≤ b → h2[b]? = s'.objs[b]?) → ∀ p, follow h2 v' p = follow s'.objs v' p) := by
  unfold snapshot at e
  split at e
  · rename_i w h' cl bad h1
    have hu : uncloned v s = bad := by unfold uncloned; rw [h1]
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hx := clone_ext _ _ _ _ _ _ _ _ _ _ _ h1
    obtain ⟨R, ⟨_, _, a3⟩, i⟩ := clone_adds _ _ _ _ _ _ _ _ _ _ _ h1 [] (by simp)
    have hd : ∀ p ∈ R, s.objs.length ≤ p.2 ∧ Done s.objs h' R p := fun p hp => (a3 p hp).resolve_left (by simp)
    refine ⟨hx, rfl, ?_, ?_, ?_, ?_⟩
    · intro a o hv ho hk
      subst hv
      rcases i with ⟨_, i⟩ | ⟨a', b, h2, h3, h4⟩
      · obtain ⟨o', h5, h6, h7⟩ := i a rfl
        rw [ho] at h5; cases h5
        exact absurd hk (by simp [h6, h7])
      · cases h2
        obtain ⟨h5, o', ps, h6, h7, h8⟩ := hd _ h4
        rw [ho] at h6; cases h6
        refine ⟨b, h3, h5, ps, ?_, ?_⟩
        · have : o.kind.copy = o.kind := by rcases hk with hk | hk <;> rw [hk] <;> rfl
          rw [← this]; exact h7
        · have key : ∀ {I : Val → Val → Prop} {ps qs : Props}, Pairs I ps qs → qs.map (·.1) = ps.map (·.1) := by
            intro I ps
            induction ps with
            | nil => intro qs h; cases qs with
              | nil => rfl
              | cons _ _ => exact h.elim
            | cons p ps ih => intro qs h; cases qs with
              | nil => exact h.elim
              | cons q qs => simp only [List.map_cons, ih h.2.2]; rw [h.1]
          exact key h8
    · intro p x hk hxx hnr
      obtain ⟨x', g1, g2⟩ := follow_img hx (fun p hp => (hd p hp).2) p v _ x i hk hxx
      rw [g1]
      rcases g2 with (⟨g2, _⟩ | ⟨a, _, g2, _⟩) | g2
      · rw [g2]
      · exact absurd g2 (hnr a)
      · rw [g2]
    · obtain ⟨n, hn, hw⟩ := madeAll_warn (h'.drop s.objs.length) s.objs.length s.tr
      rw [hu]
      cases hb : (bad && dev && !ign) with
      | true =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
        exact ⟨fun _ => ⟨hb.1.2, hb.2, hb.1.1⟩, fun _ => ⟨_, rfl, n, hn, hw⟩⟩
      | false =>
        refine ⟨fun ⟨tr, h2, m, h3, h4⟩ => ?_, fun ⟨h2, h3, h4⟩ => by simp [h2, h3, h4] at hb⟩
        simp only [Bool.false_eq_true, ite_false] at h2
        rw [hn, h3] at h2
        have : n = .warn :: m := List.append_cancel_right (by simpa using h2)
        exact absurd (this ▸ List.mem_cons_self) hw
    · intro hb h2 hag p
      rw [hu] at hb; subst hb
      obtain ⟨_, b2, b3⟩ := clone_sep _ s.objs.length _ _ _ _ _ _ _ _ _ _ h1 rfl (Nat.le_refl _) (by simp) (by
        intro b o hb1 hb2
        have := (List.getElem?_eq_some_iff.mp hb2).1; omega)
      exact follow_sep b2 hag p _ b3
  · cases e

/-! ## A snapshot always exists -/

/-- The value is no address outside of the memory. -/
def Within (n : Nat) (v : Val) : Prop := ∀ a, v = .ref a → a < n

/-- No property refers to an address outside of the memory. -/
def Closed (h : Heap) : Prop := ∀ (a : Nat) (o : Obj), h[a]? = some o → ∀ p ∈ o.props, Within h.length p.2

/-- The objects that have a copy: each one time, and all of them in the memory. -/
def Seen (n : Nat) (cl : List (Nat × Nat)) : Prop := (cl.map (·.1)).Nodup ∧ ∀ a ∈ cl.map (·.1), a < n

theorem Seen.le {n : Nat} {cl : List (Nat × Nat)} (h : Seen n cl) : cl.length ≤ n := by
  have := h.1.length_le_of_subset (l₂ := List.range n) (fun a ha => List.mem_range.mpr (h.2 a ha))
  simpa using this

theorem lookup_none {a : Nat} : ∀ {cl : List (Nat × Nat)}, cl.lookup a = none → a ∉ cl.map (·.1)
  | [], _ => by simp
  | (c, d) :: cl, h => by
    rw [List.lookup_cons] at h
    split at h
    · cases h
    · rename_i hc
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · simp at hc
      · exact lookup_none h hm

/-- What is needed of the result of Clone: it is no lack of depth, an exception only of a structured clone, and the objects seen grow. -/
def Fine {α : Type} (n : Nat) (st : Bool) (cl : List (Nat × Nat)) : CR α → Prop
  | .ok _ _ cl' _ => Seen n cl' ∧ cl.length ≤ cl'.length
  | .fail => st = true
  | .stop => False

theorem cloneProps_fine {n m : Nat} {st : Bool} {f : Val → Heap → List (Nat × Nat) → Bool → CR Val}
    (hf : ∀ v h cl bad, Within n v → Seen n cl → m ≤ cl.length → Fine n st cl (f v h cl bad)) : ∀ (ps : Props) (h : Heap) (cl : List (Nat × Nat)) (bad : Bool),
    (∀ p ∈ ps, Within n p.2) → Seen n cl → m ≤ cl.length → Fine n st cl (cloneProps f ps h cl bad)
  | [], _, _, _, _, hs, _ => ⟨hs, Nat.le_refl _⟩
  | (k, v) :: ps, h, cl, bad, hp, hs, hm => by
    have h1 := hf v h cl bad (hp _ List.mem_cons_self) hs hm
    unfold cloneProps
    cases e1 : f v h cl bad with
    | fail => rw [e1] at h1; exact h1
    | stop => rw [e1] at h1; exact h1
    | ok v1 h1' cl1 bad1 =>
      rw [e1] at h1
      have h2 := cloneProps_fine hf ps h1' cl1 bad1 (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) h1.1 (Nat.le_trans hm h1.2)
      cases e2 : cloneProps f ps h1' cl1 bad1 with
      | fail => rw [e2] at h2; simpa [Fine, e2] using h2
      | stop => rw [e2] at h2; exact h2.elim
      | ok ps2 h2' cl2 bad2 => rw [e2] at h2; simp only [e2]; exact ⟨h2.1, Nat.le_trans h1.2 h2.2⟩

theorem clone_fine {h0 : Heap} (hc : Closed h0) : ∀ (n : Nat) (st : Bool) (v : Val) (h : Heap) (cl : List (Nat × Nat)) (bad : Bool),
    Within h0.length v → Seen h0.length cl → (if st then 0 else h0.length + 1) + (h0.length - cl.length) + 1 ≤ n → Fine h0.length st cl (clone h0 n st v h cl bad)
  | 0, _, _, _, _, _, _, _, hn => by omega
  | n + 1, st, v, h, cl, bad, hv, hs, hn => by
    unfold clone
    cases v with
    | ref a =>
      have ha : a < h0.length := hv a rfl
      simp only
      cases hl : cl.lookup a with
      | some b => exact ⟨hs, Nat.le_refl _⟩
      | none =>
        have ho : h0[a]? = some h0[a] := List.getElem?_eq_getElem ha
        simp only [ho]
        have hs' : Seen h0.length ((a, h.length) :: cl) := by
          refine ⟨List.nodup_cons.mpr ⟨lookup_none hl, hs.1⟩, fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ha
          · exact hs.2 b hb
        have hle := hs'.le
        simp only [List.length_cons] at hle
        split
        · rename_i hk
          have hst := hk.2; subst hst
          simp only [Bool.false_eq_true, ite_false] at hn
          have h1 := clone_fine hc n true (.ref a) h [] bad hv ⟨List.nodup_nil, by simp⟩ (by simp; omega)
          cases e1 : clone h0 n true (.ref a) h [] bad with
          | ok _ _ _ _ => exact ⟨hs, Nat.le_refl _⟩
          | fail => exact ⟨hs, Nat.le_refl _⟩
          | stop => rw [e1] at h1; exact h1.elim
        · have h1 := cloneProps_fine (m := cl.length + 1) (f := clone h0 n st) (fun v h cl' bad hv hs hm =>
              clone_fine hc n st v h cl' bad hv hs (by omega)) (h0[a].props.filter pub) (h ++ [⟨h0[a].kind.copy, []⟩]) ((a, h.length) :: cl) bad
            (fun p hp => hc a _ ho p (List.mem_filter.mp hp).1) hs' (by simp)
          cases e1 : cloneProps (clone h0 n st) (h0[a].props.filter pub) (h ++ [⟨h0[a].kind.copy, []⟩]) ((a, h.length) :: cl) bad with
          | ok _ _ _ _ => rw [e1] at h1; exact ⟨h1.1, Nat.le_trans (by simp) h1.2⟩
          | fail => rw [e1] at h1; exact h1
          | stop => rw [e1] at h1; exact h1.elim
    | fn i env => cases st <;> simp [Fine, hs]
    | _ => exact ⟨hs, Nat.le_refl _⟩

/-- **Snapshot always returns a value** (sec-snapshot, sec-snapshot-clone), cycles included, for every value in a memory in which every reference is one
  to an object: neither the bound of the recursion nor an exception of the structured clone shows. So the hypothesis of `snapshot_spec` that
  there is a result excludes no such value. -/
theorem snapshot_total (dev ign : Bool) {v : Val} {s : S} (hc : Closed s.objs) (hv : Within s.objs.length v) :
    ∃ r, snapshot dev ign v s = some r := by
  have h := clone_fine hc (2 * s.objs.length + 3) false v s.objs [] false hv ⟨List.nodup_nil, by simp⟩ (by simp; omega)
  unfold snapshot
  cases e : clone s.objs (2 * s.objs.length + 3) false v s.objs [] false with
  | ok _ _ _ _ => exact ⟨_, rfl⟩
  | fail => rw [e] at h; cases h
  | stop => rw [e] at h; exact h.elim

end SvelteSSR.Pkg04State12
