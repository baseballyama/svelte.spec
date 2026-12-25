/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-05: the requirements, for `hydrate` over a target
  that holds the server output of the same component.

  The server renders with the values `σ`, the client hydrates with the values `ρ`; nothing relates
  the two. `Holds sdev it D` says that the children `D` of the target contain the output of the server
  instance `it`, with other nodes around it, and with texts that the parser may have split
  (hydrate.text.split). A node of the target has the identity that `it` gives it.
-/
import SvelteSSR.Pkg18SsrHydration05Proofs
import SvelteSSR.Pkg18SsrHydration05Attrs

namespace SvelteSSR.Pkg18SsrHydration05

set_option autoImplicit false

/-- The children `D` of the target contain the output of the server instance `it`, after nodes without
    a start marker; texts may be split. -/
def Holds (sdev : Bool) (it : IT) (D : List DN) : Prop :=
  ∃ before after, findStart before = none ∧ Split (before ++ output sdev it ++ after) D

/-! ## Finding the start marker -/

theorem findStart_append {a : List DN} (h : findStart a = none) (b : List DN) :
    findStart (a ++ .mk .openR :: b) = some (a, b) := by
  induction a with
  | nil => rfl
  | cons n a ih =>
    have : findStart a = none ∧ n ≠ .mk .openR := by
      cases n with
      | mk m => cases m <;> simp_all [findStart]
      | _ => simp_all [findStart]
    cases n with
    | mk m => cases m <;> simp_all [findStart]
    | _ => simp_all [findStart]

theorem findStart_texts (xs : List (Nat × Str)) (b : List DN) :
    findStart (xs.map (fun x => DN.text x.1 x.2) ++ b) =
      (findStart b).map fun r => (xs.map (fun x => DN.text x.1 x.2) ++ r.1, r.2) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.cons_append, findStart, ih]; cases findStart b <;> rfl

theorem Split.start {a b : List DN} (h : Split a b) :
    (findStart a = none ∧ findStart b = none) ∨
    ∃ a1 a2 b1 b2, findStart a = some (a1, a2) ∧ findStart b = some (b1, b2) ∧ Split a1 b1 ∧ Split a2 b2 := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | text i d0 xs h r ih =>
    simp only [List.cons_append, findStart, findStart_texts]
    rcases ih with ⟨h1, h2⟩ | ⟨a1, a2, b1, b2, h1, h2, h3, h4⟩
    · simp [h1, h2]
    · exact .inr ⟨_, _, _, _, by rw [h1]; rfl, by rw [h2]; rfl, by simpa using Split.text i d0 xs h h3, h4⟩
  | el i tag st k r _ ih =>
    have e : ∀ ks l, findStart (.el i tag st ks :: l) = (findStart l).map fun r => (.el i tag st ks :: r.1, r.2) :=
      fun _ _ => rfl
    rcases ih with ⟨h1, h2⟩ | ⟨a1, a2, b1, b2, h1, h2, h3, h4⟩
    · simp [findStart, h1, h2]
    · exact .inr ⟨_, _, _, _, by rw [e, h1]; rfl, by rw [e, h2]; rfl, .el i tag st k h3, h4⟩
  | raw s r ih =>
    have e : ∀ l, findStart (.raw s :: l) = (findStart l).map fun r => (.raw s :: r.1, r.2) := fun _ => rfl
    rcases ih with ⟨h1, h2⟩ | ⟨a1, a2, b1, b2, h1, h2, h3, h4⟩
    · simp [findStart, h1, h2]
    · exact .inr ⟨_, _, _, _, by rw [e, h1]; rfl, by rw [e, h2]; rfl, .raw s h3, h4⟩
  | mk m r ih =>
    by_cases hm : m = .openR
    · subst hm; exact .inr ⟨_, _, _, _, rfl, rfl, .nil, r⟩
    · have e : ∀ l, findStart (.mk m :: l) = (findStart l).map fun r => (.mk m :: r.1, r.2) := by
        intro l; cases m <;> first | rfl | exact absurd rfl hm
      rw [e, e]
      rcases ih with ⟨h1, h2⟩ | ⟨a1, a2, b1, b2, h1, h2, h3, h4⟩
      · simp [h1, h2]
      · exact .inr ⟨_, _, _, _, by rw [h1]; rfl, by rw [h2]; rfl, .mk m h3, h4⟩

/-! ## hydrate -/

/-- What `hydrate` gives over a target that holds a server output: it succeeds, and the instance
    corresponds to that of the server. -/
theorem hydrate_srv (σ ρ : Env) (sdev cdev : Bool) (pre : Str) (r : Root) (s0 s : S) (D : List DN)
    (hw : wfL r.body = true) (hD : Holds sdev (render σ pre r s0).2 D) :
    ∃ x w, hydrate ρ cdev r D s = some x ∧ x.s.warns = s.warns ++ w ∧
      HydL ρ sdev cdev [(render σ pre r s0).2] [x.root] w := by
  obtain ⟨before, after, hb, hs⟩ := hD
  obtain ⟨s', it, w, h, h2, h3⟩ := inst_srv ρ σ sdev cdev pre r.tm none s0 s (.mk .closeR :: after)
    (by simpa [Root.tm, Tm.wf] using hw) (fun h => by simp [Root.tm, Tm.isText] at h)
  have e : before ++ output sdev (render σ pre r s0).2 ++ after =
      before ++ .mk .openR :: (ser sdev (srv σ pre none r.tm s0).2 ++ .mk .closeR :: after) := by
    simp [output, render]
  rw [e] at hs
  rcases hs.start with ⟨h1, _⟩ | ⟨a1, a2, b1, b2, h1, h4, _, h5⟩
  · rw [findStart_append hb] at h1; cases h1
  · rw [findStart_append hb] at h1
    cases h1
    have hsp := inst_split ρ cdev r.tm none _ _ s (.claimed h5)
    rw [h] at hsp
    generalize hy : inst ρ cdev none r.tm (some b2) s = y at hsp
    cases hsp with
    | ok _ _ hc =>
      cases hc with
      | claimed hc =>
        cases hc with
        | mk _ hr => simp only [hydrate, h4, hy]; exact ⟨_, w, rfl, h2, h3⟩

/-- **Hydration succeeds** over the server output of the component, whatever the values of the two
    sides are: a difference of a text, an attribute, an `{@html}` value or a branch is no hydration
    mismatch (hydrate.attribute.repair: "without failing"). -/
theorem hydrate_succeeds (σ ρ : Env) (sdev cdev : Bool) (pre : Str) (r : Root) (s0 s : S) (D : List DN)
    (hw : wfL r.body = true) (hD : Holds sdev (render σ pre r s0).2 D) :
    ∃ x, hydrate ρ cdev r D s = some x :=
  let ⟨x, _, h, _⟩ := hydrate_srv σ ρ sdev cdev pre r s0 s D hw hD
  ⟨x, h⟩

/-! ## Places -/

theorem atL_nil (ts : List IT) : atL ts [] = none := by cases ts <;> rfl

/-- What is at one path in the two trees corresponds: the server's node and the client's are those of
    one node of the template, and the client claimed the one of the server. -/
theorem HydL.at_ {ρ : Env} {sdev cdev : Bool} {ss cs : List IT} {w : List Warn} (h : HydL ρ sdev cdev ss cs w) :
    ∀ (p : List Nat) (x y : IT), atL ss p = some x → atL cs p = some y → ∃ w', HydL ρ sdev cdev [x] [y] w' := by
  induction h with
  | nil => intro p x y h; simp [atL] at h
  | text i j d ps h r ih =>
    intro p x y h1 h2
    match p with
    | [] => simp [atL] at h1
    | (n + 1) :: p => exact ih (n :: p) x y h1 h2
    | [0] => simp only [atL, IT.at_] at h1 h2; cases h1; cases h2; exact ⟨_, .text i j d ps h .nil⟩
    | 0 :: c :: p => simp [atL, IT.at_] at h1
  | html c v v' r ih =>
    intro p x y h1 h2
    match p with
    | [] => simp [atL] at h1
    | (n + 1) :: p => exact ih (n :: p) x y h1 h2
    | [0] => simp only [atL, IT.at_] at h1 h2; cases h1; cases h2; exact ⟨_, .html c v v' .nil⟩
    | 0 :: c :: p => simp [atL, IT.at_] at h1
  | el i tag st as use k r ihk ih =>
    intro p x y h1 h2
    match p with
    | [] => simp [atL] at h1
    | (n + 1) :: p => exact ih (n :: p) x y h1 h2
    | [0] => simp only [atL, IT.at_] at h1 h2; cases h1; cases h2; exact ⟨_, .el i tag st as use k .nil⟩
    | 0 :: c :: p => simp only [atL, IT.at_] at h1 h2; exact ihk _ _ _ h1 h2
  | comp n u e k r ihk ih =>
    intro p x y h1 h2
    match p with
    | [] => simp [atL] at h1
    | (n + 1) :: p => exact ih (n :: p) x y h1 h2
    | [0] => simp only [atL, IT.at_] at h1 h2; cases h1; cases h2; exact ⟨_, .comp n u e k .nil⟩
    | 0 :: c :: p => simp only [atL, IT.at_] at h1 h2; exact ihk _ _ _ h1 h2
  | same b k r ihk ih =>
    intro p x y h1 h2
    match p with
    | [] => simp [atL] at h1
    | (n + 1) :: p => exact ih (n :: p) x y h1 h2
    | [0] => simp only [atL, IT.at_] at h1 h2; cases h1; cases h2; exact ⟨_, .same b k .nil⟩
    | 0 :: c :: p =>
      simp only [atL, IT.at_] at h1 h2
      split at h1
      · rename_i e; rw [ite_eq_left e] at h2; exact ihk _ _ _ h1 h2
      · cases h1
  | diff b b' ne r ih =>
    intro p x y h1 h2
    match p with
    | [] => simp [atL] at h1
    | (n + 1) :: p => exact ih (n :: p) x y h1 h2
    | [0] => simp only [atL, IT.at_] at h1 h2; cases h1; cases h2; exact ⟨_, .diff b b' ne .nil⟩
    | 0 :: c :: p =>
      simp only [atL, IT.at_] at h1 h2
      split at h1
      · rename_i e; split at h2
        · rename_i e2; cases b <;> cases b' <;> simp_all [branchIx]
        · cases h2
      · cases h1

/-- Every node of the server instance has its counterpart in the hydrated instance, except inside a
    block for which the two sides selected different branches. -/
theorem HydL.total {ρ : Env} {sdev cdev : Bool} {ss cs : List IT} {w : List Warn} (h : HydL ρ sdev cdev ss cs w) :
    ∀ (p : List Nat) (x : IT), atL ss p = some x → (∃ y, atL cs p = some y) ∨
      ∃ q c q' b ks b' ks', p = q ++ c :: q' ∧ b ≠ b' ∧
        atL ss q = some (.ifb b ks) ∧ atL cs q = some (.ifb b' ks') := by
  have lift : ∀ {t t' : IT} {ts ts' : List IT} {ks0 ks0' : List IT} {c : Nat} {p : List Nat},
      (∀ q, q ≠ [] → t.at_ q = atL ks0 q) → (∀ q, q ≠ [] → t'.at_ q = atL ks0' q) →
      ((∃ y, atL ks0' (c :: p) = some y) ∨ ∃ q c1 q' b ks b' ks', c :: p = q ++ c1 :: q' ∧ b ≠ b' ∧
        atL ks0 q = some (.ifb b ks) ∧ atL ks0' q = some (.ifb b' ks')) →
      (∃ y, atL (t' :: ts') (0 :: c :: p) = some y) ∨ ∃ q c1 q' b ks b' ks', 0 :: c :: p = q ++ c1 :: q' ∧ b ≠ b' ∧
        atL (t :: ts) q = some (.ifb b ks) ∧ atL (t' :: ts') q = some (.ifb b' ks') := by
    intro t t' ts ts' ks0 ks0' c p h1 h2 h
    rcases h with ⟨y, hy⟩ | ⟨q, c1, q', b, ks, b', ks', e, ne, a1, a2⟩
    · exact .inl ⟨y, by simp only [atL]; rw [h2 _ (by simp)]; exact hy⟩
    · have hq : q ≠ [] := by rintro rfl; rw [atL_nil] at a1; cases a1
      exact .inr ⟨0 :: q, c1, q', b, ks, b', ks', by rw [e]; rfl, ne,
        by simp only [atL]; rw [h1 _ hq]; exact a1, by simp only [atL]; rw [h2 _ hq]; exact a2⟩
  have next : ∀ {t t' : IT} {ts ts' : List IT} {n : Nat} {p : List Nat},
      ((∃ y, atL ts' (n :: p) = some y) ∨ ∃ q c1 q' b ks b' ks', n :: p = q ++ c1 :: q' ∧ b ≠ b' ∧
        atL ts q = some (.ifb b ks) ∧ atL ts' q = some (.ifb b' ks')) →
      (∃ y, atL (t' :: ts') ((n + 1) :: p) = some y) ∨ ∃ q c1 q' b ks b' ks', (n + 1) :: p = q ++ c1 :: q' ∧ b ≠ b' ∧
        atL (t :: ts) q = some (.ifb b ks) ∧ atL (t' :: ts') q = some (.ifb b' ks') := by
    intro t t' ts ts' n p h
    rcases h with ⟨y, hy⟩ | ⟨q, c1, q', b, ks, b', ks', e, ne, a1, a2⟩
    · exact .inl ⟨y, hy⟩
    · cases q with
      | nil => rw [atL_nil] at a1; cases a1
      | cons m q =>
        simp only [List.cons_append, List.cons.injEq] at e
        exact .inr ⟨(m + 1) :: q, c1, q', b, ks, b', ks', by simp [e.1, e.2], ne, a1, a2⟩
  have ne_cons : ∀ {q : List Nat}, q ≠ [] → ∃ c q', q = c :: q' := by
    intro q h; cases q with
    | nil => exact absurd rfl h
    | cons c q => exact ⟨c, q, rfl⟩
  induction h with
  | nil => intro p x h; simp [atL] at h
  | text i j d ps h r ih =>
    intro p x h1
    match p with
    | [] => simp [atL] at h1
    | (n + 1) :: p => exact next (ih (n :: p) x h1)
    | [0] => exact .inl ⟨_, rfl⟩
    | 0 :: c :: p => simp [atL, IT.at_] at h1
  | html c v v' r ih =>
    intro p x h1
    match p with
    | [] => simp [atL] at h1
    | (n + 1) :: p => exact next (ih (n :: p) x h1)
    | [0] => exact .inl ⟨_, rfl⟩
    | 0 :: c :: p => simp [atL, IT.at_] at h1
  | el i tag st as use k r ihk ih =>
    intro p x h1
    match p with
    | [] => simp [atL] at h1
    | (n + 1) :: p => exact next (ih (n :: p) x h1)
    | [0] => exact .inl ⟨_, rfl⟩
    | 0 :: c :: p =>
      refine lift ?_ ?_ (ihk (c :: p) x (by simpa only [atL, IT.at_] using h1)) <;>
        (intro q hq; obtain ⟨c, q', rfl⟩ := ne_cons hq; simp only [IT.at_])
  | comp n u e k r ihk ih =>
    intro p x h1
    match p with
    | [] => simp [atL] at h1
    | (n + 1) :: p => exact next (ih (n :: p) x h1)
    | [0] => exact .inl ⟨_, rfl⟩
    | 0 :: c :: p =>
      refine lift ?_ ?_ (ihk (c :: p) x (by simpa only [atL, IT.at_] using h1)) <;>
        (intro q hq; obtain ⟨c, q', rfl⟩ := ne_cons hq; simp only [IT.at_])
  | same b k r ihk ih =>
    intro p x h1
    match p with
    | [] => simp [atL] at h1
    | (n + 1) :: p => exact next (ih (n :: p) x h1)
    | [0] => exact .inl ⟨_, rfl⟩
    | 0 :: c :: p =>
      simp only [atL, IT.at_] at h1
      split at h1
      · rename_i e
        rcases ihk p x h1 with ⟨y, hy⟩ | ⟨q, c1, q', b1, ks, b2, ks', e1, ne, a1, a2⟩
        · exact .inl ⟨y, by simp only [atL, IT.at_]; rw [ite_eq_left e]; exact hy⟩
        · exact .inr ⟨0 :: c :: q, c1, q', b1, ks, b2, ks', by rw [e1]; rfl, ne,
            by simp only [atL, IT.at_]; rw [ite_eq_left e]; exact a1,
            by simp only [atL, IT.at_]; rw [ite_eq_left e]; exact a2⟩
      · cases h1
  | diff b b' ne r ih =>
    intro p x h1
    match p with
    | [] => simp [atL] at h1
    | (n + 1) :: p => exact next (ih (n :: p) x h1)
    | [0] => exact .inl ⟨_, rfl⟩
    | 0 :: c :: p => exact .inr ⟨[0], c, p, b, _, b', _, rfl, ne, rfl, rfl⟩

/-! ## hydrate.attribute.repair -/

section reqs
variable (σ ρ : Env) (sdev cdev : Bool) (pre : Str) (r : Root) (s0 s : S) (D : List DN)

/-- **hydrate.attribute.repair**: `hydrate` succeeds; an element of the template that both sides
    render is the element of the server (its identity `i`), and for every attribute `(k, v)` that the
    client renders with an expression value or in a spread object (`entries true`), it shows the
    client value: `shown` is what `wants` asks for, the content attribute, no attribute for `undefined`
    and `null`, and the property for `value` (`input`, `textarea`) and `checked` (`input`); whatever the server rendered,
    or did not render. For the attributes of attr.runtime.hydration-src it shows what the server
    rendered. An attribute that the client does not render is not in this statement. -/
theorem attribute_repair (hw : wfL r.body = true) (hD : Holds sdev (render σ pre r s0).2 D) :
    ∃ x, hydrate ρ cdev r D s = some x ∧
      ∀ (p : List Nat) (i : Nat) (tag : Str) (st : ElSt) (as : List Attr) (use : List (Bool × Str))
        (ks : List IT) (y : IT),
        (render σ pre r s0).2.at_ p = some (.el i tag st as use ks) → x.root.at_ p = some y →
        ∃ st' ks', y = .el i tag st' as use ks' ∧ ∀ (k : Str) (v : Val), (k, v) ∈ entries true ρ as →
          shown tag k st' = if keepsServerValue tag k then shown tag k st else wants tag (hasSpread as) k v := by
  obtain ⟨x, w, h, _, h3⟩ := hydrate_srv σ ρ sdev cdev pre r s0 s D hw hD
  refine ⟨x, h, fun p i tag st as use ks y h1 h2 => ?_⟩
  obtain ⟨w', hh⟩ := h3.at_ (0 :: p) _ y h1 h2
  cases hh with
  | el _ _ _ _ _ k r0 => cases r0; exact ⟨_, _, rfl, fun k v hm => repair cdev ρ tag as st k v hm⟩

/-- The local warnings: those that hydrating the client's node `y` over the server's `x` gives, without
    those of its content. -/
def localWarns (ρ : Env) (sdev cdev : Bool) : IT → IT → List Warn
  | .el _ tag st as _ _, .el _ _ _ _ _ _ => (applyAll true cdev ρ tag as st).2
  | .html _ v, .html _ v' => if sdev && cdev && decide (v ≠ v') then [.htmlChanged] else []
  | _, _ => []

/-- A local warning at some path of the two trees. -/
def Warns (ρ : Env) (sdev cdev : Bool) (z : Warn) (ss cs : List IT) : Prop :=
  ∃ p x y, atL ss p = some x ∧ atL cs p = some y ∧ z ∈ localWarns ρ sdev cdev x y

theorem at_nil (t : IT) : t.at_ [] = some t := by cases t <;> rfl

theorem Warns.cons {ρ : Env} {sdev cdev : Bool} {z : Warn} {t t' : IT} {ts ts' : List IT} :
    Warns ρ sdev cdev z (t :: ts) (t' :: ts') ↔ z ∈ localWarns ρ sdev cdev t t' ∨
      (∃ c p x y, t.at_ (c :: p) = some x ∧ t'.at_ (c :: p) = some y ∧ z ∈ localWarns ρ sdev cdev x y) ∨
      Warns ρ sdev cdev z ts ts' := by
  constructor
  · rintro ⟨p, x, y, a, b, c⟩
    match p with
    | [] => simp [atL] at a
    | (n + 1) :: p => exact .inr (.inr ⟨n :: p, x, y, a, b, c⟩)
    | [0] =>
      simp only [atL, at_nil] at a b
      cases a; cases b; exact .inl c
    | 0 :: d :: p => exact .inr (.inl ⟨d, p, x, y, a, b, c⟩)
  · rintro (h | ⟨d, p, x, y, a, b, c⟩ | ⟨p, x, y, a, b, c⟩)
    · exact ⟨[0], t, t', at_nil t, at_nil t', h⟩
    · exact ⟨0 :: d :: p, x, y, a, b, c⟩
    · cases p with
      | nil => rw [atL_nil] at a; cases a
      | cons n p => exact ⟨(n + 1) :: p, x, y, a, b, c⟩

theorem Warns.kids {ρ : Env} {sdev cdev : Bool} {z : Warn} {ks ks' : List IT} :
    (∃ c p x y, atL ks (c :: p) = some x ∧ atL ks' (c :: p) = some y ∧ z ∈ localWarns ρ sdev cdev x y) ↔
      Warns ρ sdev cdev z ks ks' := by
  constructor
  · rintro ⟨c, p, x, y, h⟩; exact ⟨c :: p, x, y, h⟩
  · rintro ⟨p, x, y, a, h⟩
    cases p with
    | nil => rw [atL_nil] at a; cases a
    | cons c p => exact ⟨c, p, x, y, a, h⟩

theorem false_or_iff (a : Prop) {z : Warn} : (z ∈ ([] : List Warn)) ∨ a ↔ a := by simp

/-- The warnings of a hydration are the local ones. -/
theorem HydL.warns {ρ : Env} {sdev cdev : Bool} {ss cs : List IT} {w : List Warn} (h : HydL ρ sdev cdev ss cs w)
    (z : Warn) : z ∈ w ↔ Warns ρ sdev cdev z ss cs := by
  induction h with
  | nil => simp [Warns, atL]
  | text i j d ps h r ih => rw [Warns.cons, ih]; simp [localWarns, IT.at_]
  | html c v v' r ih => rw [Warns.cons, List.mem_append, ih]; simp [localWarns, IT.at_]
  | el i tag st as use k r ihk ih =>
    rw [Warns.cons, List.append_assoc, List.mem_append, List.mem_append, ihk, ih]
    refine or_congr Iff.rfl (or_congr ?_ Iff.rfl)
    simp only [IT.at_]; exact Warns.kids.symm
  | comp n u e k r ihk ih =>
    rw [Warns.cons, List.mem_append, ihk, ih]
    refine Iff.trans (or_congr ?_ Iff.rfl) (false_or_iff _).symm
    simp only [IT.at_]; exact Warns.kids.symm
  | same b k r ihk ih =>
    rw [Warns.cons, List.mem_append, ihk, ih]
    refine Iff.trans (or_congr ?_ Iff.rfl) (false_or_iff _).symm
    simp only [IT.at_]
    constructor
    · rintro ⟨p, x, y, a, c, d⟩; exact ⟨branchIx b, p, x, y, by simpa using a, by simpa using c, d⟩
    · rintro ⟨c, p, x, y, a, b', d⟩
      split at a
      · rename_i e; rw [ite_eq_left e] at b'; exact ⟨p, x, y, a, b', d⟩
      · cases a
  | diff b b' ne r ih =>
    rw [Warns.cons, ih]
    simp only [IT.at_]
    constructor
    · exact fun h => .inr (.inr h)
    · rintro (h | ⟨c, p, x, y, a, a', d⟩ | h)
      · cases h
      · cases b <;> cases b' <;> simp_all [branchIx]
      · exact h

theorem warns_root {ρ : Env} {sdev cdev : Bool} {z : Warn} {t t' : IT} :
    Warns ρ sdev cdev z [t] [t'] ↔ ∃ p x y, t.at_ p = some x ∧ t'.at_ p = some y ∧ z ∈ localWarns ρ sdev cdev x y := by
  constructor
  · rintro ⟨p, x, y, a, b, c⟩
    match p with
    | [] => simp [atL] at a
    | (n + 1) :: p => simp [atL] at a
    | 0 :: p => exact ⟨p, x, y, a, b, c⟩
  · rintro ⟨p, x, y, a, b, c⟩; exact ⟨0 :: p, x, y, a, b, c⟩

/-- Two nodes at one path whose values differ in a way that hydration keeps and reports: an attribute of
    attr.runtime.hydration-src that the client renders with another value than the server's. -/
def SrcDiffers (ρ : Env) : IT → IT → Prop
  | .el _ tag st as _ _, .el _ _ _ _ _ _ => ∃ k v, (k, v) ∈ entries true ρ as ∧ keepsServerValue tag k = true ∧
      (attrLookup k st.attrs).getD [] ≠ v.text
  | _, _ => False

/-- Two `{@html}` tags at one path with different values. -/
def HtmlDiffers : IT → IT → Prop
  | .html _ v, .html _ v' => v ≠ v'
  | _, _ => False

theorem local_attr (ρ : Env) (sdev cdev : Bool) (x y : IT) :
    .attributeChanged ∈ localWarns ρ sdev cdev x y ↔ cdev = true ∧ SrcDiffers ρ x y := by
  cases x <;> cases y <;> simp only [localWarns, SrcDiffers, List.not_mem_nil, and_false]
  · rw [applyAll_warn]; simp
  · split <;> simp

theorem local_html (ρ : Env) (sdev cdev : Bool) (x y : IT) :
    .htmlChanged ∈ localWarns ρ sdev cdev x y ↔ sdev = true ∧ cdev = true ∧ HtmlDiffers x y := by
  cases x <;> cases y <;> simp only [localWarns, HtmlDiffers, List.not_mem_nil, and_false]
  · rw [applyAll_warn]; simp
  · split <;> rename_i h <;> simp_all

/-- **hydrate.attribute.repair**, the warnings: `hydration_attribute_changed` is emitted exactly when both
    sides render an element whose attribute of attr.runtime.hydration-src has another value on the client, and
    the client is in development mode. The type `Warn` has no third code; `html_warning` is about the other
    one. So a difference of any other attribute, or of a text, emits nothing (`no_warning`). -/
theorem attribute_warning (hw : wfL r.body = true) (hD : Holds sdev (render σ pre r s0).2 D) (hs : s.warns = []) :
    ∃ x, hydrate ρ cdev r D s = some x ∧ (.attributeChanged ∈ x.s.warns ↔ cdev = true ∧
      ∃ p a b, (render σ pre r s0).2.at_ p = some a ∧ x.root.at_ p = some b ∧ SrcDiffers ρ a b) := by
  obtain ⟨x, w, h, h2, h3⟩ := hydrate_srv σ ρ sdev cdev pre r s0 s D hw hD
  refine ⟨x, h, ?_⟩
  rw [h2, hs, List.nil_append, h3.warns, warns_root]
  simp only [local_attr]
  constructor
  · rintro ⟨p, a, b, h1, h2, h3, h4⟩; exact ⟨h3, p, a, b, h1, h2, h4⟩
  · rintro ⟨h3, p, a, b, h1, h2, h4⟩; exact ⟨p, a, b, h1, h2, h3, h4⟩

/-! ## hydrate.html.no-warning -/

/-- **hydrate.html.no-warning**, as an equivalence: `hydration_html_changed` is emitted exactly when the
    server render and the client are both in development mode and some `{@html}` tag that both sides render
    has another String value on the client. In particular never in production mode, and not when the values
    are equal (`html_no_warning`). -/
theorem html_warning (hw : wfL r.body = true) (hD : Holds sdev (render σ pre r s0).2 D) (hs : s.warns = []) :
    ∃ x, hydrate ρ cdev r D s = some x ∧ (.htmlChanged ∈ x.s.warns ↔ sdev = true ∧ cdev = true ∧
      ∃ p a b, (render σ pre r s0).2.at_ p = some a ∧ x.root.at_ p = some b ∧ HtmlDiffers a b) := by
  obtain ⟨x, w, h, h2, h3⟩ := hydrate_srv σ ρ sdev cdev pre r s0 s D hw hD
  refine ⟨x, h, ?_⟩
  rw [h2, hs, List.nil_append, h3.warns, warns_root]
  simp only [local_html]
  constructor
  · rintro ⟨p, a, b, h1, h2, h3, h4, h5⟩; exact ⟨h3, h4, p, a, b, h1, h2, h5⟩
  · rintro ⟨h3, h4, p, a, b, h1, h2, h5⟩; exact ⟨p, a, b, h1, h2, h3, h4, h5⟩

/-- **hydrate.html.no-warning**: no `hydration_html_changed` in production mode, nor when every `{@html}`
    tag that both sides render has the value that the server rendered. -/
theorem html_no_warning (hw : wfL r.body = true) (hD : Holds sdev (render σ pre r s0).2 D) (hs : s.warns = [])
    (h : cdev = false ∨ ∀ x, hydrate ρ cdev r D s = some x → ∀ p c v c' v',
      (render σ pre r s0).2.at_ p = some (.html c v) → x.root.at_ p = some (.html c' v') → v = v') :
    ∃ x, hydrate ρ cdev r D s = some x ∧ .htmlChanged ∉ x.s.warns := by
  obtain ⟨x, h1, h2⟩ := html_warning σ ρ sdev cdev pre r s0 s D hw hD hs
  refine ⟨x, h1, fun hm => ?_⟩
  obtain ⟨_, hd, p, a, b, ha, hb, hne⟩ := h2.mp hm
  rcases h with h | h
  · rw [h] at hd; cases hd
  · cases a <;> cases b <;> simp only [HtmlDiffers] at hne
    exact hne (h x h1 p _ _ _ _ ha hb)

/-- **hydrate.attribute.repair**, "without emitting a warning": when no `{@html}` value and no attribute
    of attr.runtime.hydration-src differs, hydration emits nothing, whatever else differs: texts, other
    attributes, properties, branches. In production mode it never does. -/
theorem no_warning (hw : wfL r.body = true) (hD : Holds sdev (render σ pre r s0).2 D) (hs : s.warns = []) :
    ∃ x, hydrate ρ cdev r D s = some x ∧ ((cdev = false ∨ ∀ p a b, (render σ pre r s0).2.at_ p = some a →
      x.root.at_ p = some b → ¬ SrcDiffers ρ a b ∧ ¬ HtmlDiffers a b) → x.s.warns = []) := by
  obtain ⟨x, h1, h2⟩ := html_warning σ ρ sdev cdev pre r s0 s D hw hD hs
  obtain ⟨x', h1', h3⟩ := attribute_warning σ ρ sdev cdev pre r s0 s D hw hD hs
  rw [h1] at h1'; cases h1'
  refine ⟨x, h1, fun h => List.eq_nil_iff_forall_not_mem.mpr fun z hz => ?_⟩
  cases z with
  | attributeChanged =>
    obtain ⟨hd, p, a, b, ha, hb, hne⟩ := h3.mp hz
    rcases h with h | h
    · rw [h] at hd; cases hd
    · exact (h p a b ha hb).1 hne
  | htmlChanged =>
    obtain ⟨_, hd, p, a, b, ha, hb, hne⟩ := h2.mp hz
    rcases h with h | h
    · rw [h] at hd; cases hd
    · exact (h p a b ha hb).2 hne

/-! ## hydrate.text.split -/

/-- **hydrate.text.split**, for any component and any target: hydrating a target in which texts are split
    has the same result as hydrating the target in which they are not: the same instance, so one Text node
    for each text, the same warnings, the same callbacks; or no hydration in both cases. -/
theorem hydrate_split {D D' : List DN} (h : Split D D') :
    (hydrate ρ cdev r D s = none ∧ hydrate ρ cdev r D' s = none) ∨
    ∃ x x', hydrate ρ cdev r D s = some x ∧ hydrate ρ cdev r D' s = some x' ∧ x'.root = x.root ∧ x'.s = x.s := by
  rcases h.start with ⟨h1, h2⟩ | ⟨a1, a2, b1, b2, h1, h2, _, h4⟩
  · exact .inl ⟨by simp [hydrate, h1], by simp [hydrate, h2]⟩
  · have hsp := inst_split ρ cdev r.tm none _ _ s (.claimed h4)
    simp only [hydrate, h1, h2]
    generalize inst ρ cdev none r.tm (some a2) s = y at hsp ⊢
    generalize inst ρ cdev none r.tm (some b2) s = y' at hsp ⊢
    cases hsp with
    | fail s => exact .inl ⟨rfl, rfl⟩
    | ok s' it hc =>
      cases hc with
      | created => exact .inl ⟨rfl, rfl⟩
      | claimed hc =>
        cases hc with
        | mk m r => cases m <;> first | exact .inr ⟨_, _, rfl, rfl, rfl, rfl⟩ | exact .inl ⟨rfl, rfl⟩
        | _ => exact .inl ⟨rfl, rfl⟩

mutual
theorem upd_at (ρ : Env) : ∀ (t : IT) (p : List Nat), (t.upd ρ).at_ p = (t.at_ p).map (IT.upd ρ)
  | t, [] => by rw [at_nil, at_nil]; rfl
  | .text _ _ _, _ :: _ => rfl
  | .html _ _, _ :: _ => rfl
  | .el _ _ _ _ _ kids, c :: p => by simp only [IT.upd, IT.at_]; exact updL_at ρ kids (c :: p)
  | .comp _ _ _ kids, c :: p => by simp only [IT.upd, IT.at_]; exact updL_at ρ kids (c :: p)
  | .ifb b kids, c :: p => by
    simp only [IT.upd, IT.at_]
    split
    · exact updL_at ρ kids p
    · rfl
theorem updL_at (ρ : Env) : ∀ (ts : List IT) (p : List Nat), atL (updL ρ ts) p = (atL ts p).map (IT.upd ρ)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | t :: _, 0 :: p => upd_at ρ t p
  | _ :: ts, (n + 1) :: p => updL_at ρ ts (n :: p)
end

mutual
/-- The data of a text of a server instance is the text of the whole sequence. -/
theorem srv_text (σ : Env) (pre : Str) : ∀ (t : Tm) (u : Option Str) (s : S) (p : List Nat) (i : Nat) (d : Str)
    (ps : List Ex), (srv σ pre u t s).2.at_ p = some (.text i d ps) → d = textOf σ ps
  | .text qs, u, s, p, i, d, ps, h => by
    cases p with
    | nil => simp only [srv, IT.at_, Option.some.injEq, IT.text.injEq] at h; rw [← h.2.1, ← h.2.2]
    | cons c p => simp [srv, IT.at_] at h
  | .html e, u, s, p, i, d, ps, h => by cases p <;> simp [srv, IT.at_] at h
  | .el tag as use kids, u, s, p, i, d, ps, h => by
    cases p with
    | nil => simp [srv, IT.at_] at h
    | cons c p => simp only [srv, IT.at_] at h; exact srvL_text σ pre kids _ _ _ i d ps h
  | .comp n id effs body, u, s, p, i, d, ps, h => by
    cases p with
    | nil => simp [srv, IT.at_] at h
    | cons c p => simp only [srv, IT.at_] at h; exact srvL_text σ pre body _ _ _ i d ps h
  | .ifb n a b, u, s, p, i, d, ps, h => by
    cases p with
    | nil => simp [srv, IT.at_] at h
    | cons c p =>
      simp only [srv, IT.at_] at h
      split at h
      · split at h
        · exact srvL_text σ pre a _ _ _ i d ps h
        · exact srvL_text σ pre b _ _ _ i d ps h
      · cases h
theorem srvL_text (σ : Env) (pre : Str) : ∀ (ts : List Tm) (u : Option Str) (s : S) (p : List Nat) (i : Nat) (d : Str)
    (ps : List Ex), atL (srvL σ pre u ts s).2 p = some (.text i d ps) → d = textOf σ ps
  | [], u, s, p, i, d, ps, h => by simp [srvL, atL] at h
  | t :: ts, u, s, p, i, d, ps, h => by
    match p with
    | [] => simp [srvL, atL] at h
    | 0 :: p => simp only [srvL, atL] at h; exact srv_text σ pre t _ _ p i d ps h
    | (n + 1) :: p => simp only [srvL, atL] at h; exact srvL_text σ pre ts _ _ (n :: p) i d ps h
end

/-- **hydrate.text.split** over the server output of the component, in which the parser split any of the
    texts whose first part has at least 65536 code units (`Holds`): `hydrate` succeeds (there is no
    hydration mismatch), and a text sequence that the server rendered with a non-empty text is held by one
    Text node, the first of the server's (its identity `i`), whose data is the client value of the whole
    sequence; when that is the server's, it is `d`, the text of the target before the split, so the
    concatenation of the data of the parts (`Split.text`); and after the values change to any
    `ρ'`, the same node holds the whole new text. The sequence `ps` is any list of static texts and
    expression tags. -/
theorem text_split (hw : wfL r.body = true) (hD : Holds sdev (render σ pre r s0).2 D) :
    ∃ x, hydrate ρ cdev r D s = some x ∧
      ∀ (p : List Nat) (i : Nat) (d : Str) (ps : List Ex) (y : IT), d ≠ [] →
        (render σ pre r s0).2.at_ p = some (.text i d ps) → x.root.at_ p = some y →
        y = .text i (textOf ρ ps) ps ∧ (textOf ρ ps = textOf σ ps → y = .text i d ps) ∧
        ∀ ρ', (x.update ρ').root.at_ p = some (.text i (textOf ρ' ps) ps) := by
  obtain ⟨x, w, h, _, h3⟩ := hydrate_srv σ ρ sdev cdev pre r s0 s D hw hD
  refine ⟨x, h, fun p i d ps y hd h1 h2 => ?_⟩
  obtain ⟨w', hh⟩ := h3.at_ (0 :: p) _ y h1 h2
  cases hh with
  | text _ j _ _ hj r0 =>
    cases r0; cases hj hd
    refine ⟨rfl, fun e => by rw [e, ← srv_text σ pre r.tm none s0 p i d ps h1], fun ρ' => ?_⟩
    simp only [App.update, upd_at, h2, Option.map, IT.upd]

/-! ## hydrate.props-id -/

/-- **hydrate.props-id**: `hydrate` succeeds, and every component instance that corresponds to an instance
    of the server output (the same path in the tree: nested instances, siblings, instances in blocks and
    elements) has the identifier `u` of that instance as the value of `$props.id()`. An instance of the
    server output has such an instance on the client, unless it is in a block for which the two sides
    selected different branches. -/
theorem props_id (hw : wfL r.body = true) (hD : Holds sdev (render σ pre r s0).2 D) :
    ∃ x, hydrate ρ cdev r D s = some x ∧
      ∀ (p : List Nat) (n : Str) (u : Option Str) (es : List (Bool × Str)) (ks : List IT),
        (render σ pre r s0).2.at_ p = some (.comp n u es ks) →
        (∀ y, x.root.at_ p = some y → ∃ ks', y = .comp n u es ks') ∧
        ((∃ y, x.root.at_ p = some y) ∨ ∃ q c q' b ks b' ks', p = q ++ c :: q' ∧ b ≠ b' ∧
          (render σ pre r s0).2.at_ q = some (.ifb b ks) ∧ x.root.at_ q = some (.ifb b' ks')) := by
  obtain ⟨x, w, h, _, h3⟩ := hydrate_srv σ ρ sdev cdev pre r s0 s D hw hD
  refine ⟨x, h, fun p n u es ks h1 => ⟨fun y h2 => ?_, ?_⟩⟩
  · obtain ⟨w', hh⟩ := h3.at_ (0 :: p) _ y h1 h2
    cases hh with
    | comp _ _ _ k r0 => cases r0; exact ⟨_, rfl⟩
  · rcases h3.total (0 :: p) _ h1 with ⟨y, hy⟩ | ⟨q, c, q', b, ks, b', ks', e, ne, a1, a2⟩
    · exact .inl ⟨y, hy⟩
    · cases q with
      | nil => rw [atL_nil] at a1; cases a1
      | cons m q =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨e1, e2⟩ := e
        subst e1
        exact .inr ⟨q, c, q', b, ks, b', ks', e2, ne, a1, a2⟩

/-! ## hydrate.effects -/

/-- The instance `x` has the callback `cb`: an element, with the node of the element, or a component
    instance. -/
def Owns (x : IT) (cb : Cb) : Prop :=
  match x with
  | .el i _ _ _ use _ => cb ∈ useCbs i use
  | .comp _ _ effs _ => cb ∈ effCbs effs
  | _ => False

mutual
theorem cbs_at : ∀ (t : IT) (p q : List Nat) (cb : Cb), (q, cb) ∈ t.cbs p →
    ∃ r' x, q = p ++ r' ∧ t.at_ r' = some x ∧ Owns x cb
  | .text _ _ _, p, q, cb, h => by simp [IT.cbs] at h
  | .html _ _, p, q, cb, h => by simp [IT.cbs] at h
  | .el i tag st as use kids, p, q, cb, h => by
    simp only [IT.cbs, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨c, hc, e⟩
    · obtain ⟨m, r', x, e, h1, h2⟩ := cbsL_at kids p 0 q cb h
      exact ⟨m :: r', x, by simpa using e, by simpa only [IT.at_] using h1, h2⟩
    · cases e; exact ⟨[], _, by simp, rfl, hc⟩
  | .comp n u effs kids, p, q, cb, h => by
    simp only [IT.cbs, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨c, hc, e⟩
    · obtain ⟨m, r', x, e, h1, h2⟩ := cbsL_at kids p 0 q cb h
      exact ⟨m :: r', x, by simpa using e, by simpa only [IT.at_] using h1, h2⟩
    · cases e; exact ⟨[], _, by simp, rfl, hc⟩
  | .ifb b kids, p, q, cb, h => by
    simp only [IT.cbs] at h
    obtain ⟨m, r', x, e, h1, h2⟩ := cbsL_at kids _ 0 q cb h
    exact ⟨branchIx b :: m :: r', x, by simpa using e, by simpa [IT.at_] using h1, h2⟩
theorem cbsL_at : ∀ (ts : List IT) (p : List Nat) (n : Nat) (q : List Nat) (cb : Cb), (q, cb) ∈ cbsL p n ts →
    ∃ m r' x, q = p ++ (n + m) :: r' ∧ atL ts (m :: r') = some x ∧ Owns x cb
  | [], _, _, _, _, h => by simp [cbsL] at h
  | t :: ts, p, n, q, cb, h => by
    simp only [cbsL, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨r', x, e, h1, h2⟩ := cbs_at t _ q cb h
      exact ⟨0, r', x, by simpa using e, h1, h2⟩
    · obtain ⟨m, r', x, e, h1, h2⟩ := cbsL_at ts p (n + 1) q cb h
      exact ⟨m + 1, r', x, by rw [e]; congr 2; omega, h1, h2⟩
end

/-- The callbacks of the elements and component instances of a hydrated or mounted root: `hydrate` and
    `mount` run none of them, and the next flush runs them all, once, in tree order. -/
def FlushRuns (s : S) (x : App) (L : List (List Nat × Cb)) : Prop :=
  x.s.ran = s.ran ∧ (flush x).s.ran = s.ran ++ L.map (·.2) ∧ (flush x).s.queue = [] ∧
    ∀ q cb, (q, cb) ∈ L → ∃ y, x.root.at_ q = some y ∧ Owns y cb

theorem flushRuns_of {ρ : Env} {dev : Bool} {t : Tm} {c c' : Cur} {s s' : S} {it : IT} {x : App}
    (h : inst ρ dev none t c s = (s', some (it, c'))) (hq : s.queue = []) (h1 : x.root = it) (h2 : x.s = s') :
    FlushRuns s x (it.cbs []) ∧ (it.cbs []).map stripCb = t.cbs ρ [] := by
  obtain ⟨a, b⟩ := inst_cbs ρ dev t none c s s' it c' h
  refine ⟨⟨by rw [h2, a], ?_, rfl, fun q cb hm => ?_⟩, (b []).2⟩
  · simp only [flush, h2, a, (b []).1, hq, List.nil_append]
  · obtain ⟨r', y, e, h3, h4⟩ := cbs_at it [] q cb hm
    simp only [List.nil_append] at e
    subst e
    exact ⟨y, by rw [h1]; exact h3, h4⟩

/-- **hydrate.effects**: with an empty queue, `hydrate` over the server output succeeds and runs no
    callback of an effect, `onMount`, an action or an attachment; the next flush runs those of the
    instance (`L`), once each. `mount` of the same component with the same values, in any other state `t`,
    runs none either, and its next flush runs the same callbacks (kind, name, and the element or instance
    that has them, given by its path) in the same order, which is that of the template (`Tm.cbs`). An action
    or attachment receives the element that has it (`FlushRuns`, `Owns`), and this is the element of the server
    output (its identity), when the server rendered it. -/
theorem effects (hw : wfL r.body = true) (hD : Holds sdev (render σ pre r s0).2 D) (hq : s.queue = [])
    (t : S) (ht : t.queue = []) :
    ∃ x m L M, hydrate ρ cdev r D s = some x ∧ mount ρ cdev r t = some m ∧
      FlushRuns s x L ∧ FlushRuns t m M ∧ L.map stripCb = M.map stripCb ∧ L.map stripCb = r.tm.cbs ρ [] ∧
      ∀ (q : List Nat) (cb : Cb), (q, cb) ∈ L → cb.kind = .action ∨ cb.kind = .attachment →
        ∃ i tag st as use ks, x.root.at_ q = some (.el i tag st as use ks) ∧ cb.node = some i ∧
          ∀ y, (render σ pre r s0).2.at_ q = some y → ∃ st0 ks0, y = .el i tag st0 as use ks0 := by
  obtain ⟨x, w, h, _, h3⟩ := hydrate_srv σ ρ sdev cdev pre r s0 s D hw hD
  obtain ⟨s2, i2, h4, _⟩ := inst_fresh ρ cdev r.tm none t
  have hh := h
  simp only [hydrate] at hh
  split at hh
  · cases hh
  · split at hh
    · rename_i s' it after hi
      cases hh
      obtain ⟨f1, g1⟩ := flushRuns_of (x := ⟨it, s', _, after⟩) hi hq rfl rfl
      obtain ⟨f2, g2⟩ := flushRuns_of (x := ⟨i2, s2, [], []⟩) h4 ht rfl rfl
      refine ⟨_, ⟨i2, s2, [], []⟩, _, _, h, by simp only [mount, h4], f1, f2, g1.trans g2.symm, g1, ?_⟩
      intro q cb hm hk
      obtain ⟨y, hy, ho⟩ := f1.2.2.2 q cb hm
      cases y with
      | el i tag st as use ks =>
        refine ⟨i, tag, st, as, use, ks, hy, ?_, fun y0 h0 => ?_⟩
        · simp only [Owns, useCbs, List.mem_map] at ho
          obtain ⟨_, _, rfl⟩ := ho; rfl
        · obtain ⟨w', hc⟩ := h3.at_ (0 :: q) y0 _ h0 hy
          cases hc with
          | el _ _ st0 _ _ k r0 => exact ⟨_, _, rfl⟩
      | comp n u es ks =>
        simp only [Owns, effCbs, List.mem_map] at ho
        obtain ⟨⟨b, _⟩, _, rfl⟩ := ho
        cases b <;> simp at hk
      | _ => exact ho.elim
    · cases hh

end reqs

end SvelteSSR.Pkg18SsrHydration05
