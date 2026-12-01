/-
  Annex D.1: invariants of the derived machinery and their preservation by UpdateDerived.
-/
import SvelteReactivity.Derived

namespace SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-- The per-derived fields of `x` are the same in `ds` and `ds'`. -/
def Same (ds ds' : DSt V) (x : Nat) : Prop :=
  ds'.val x = ds.val x ∧ ds'.ver x = ds.ver x ∧ ds'.deps x = ds.deps x ∧
  ds'.status x = ds.status x ∧ ds'.runs x = ds.runs x

/-- Frame condition of an operation that may only touch deriveds with an index below `b`
  and never touches a clean derived. -/
structure Frame (b : Nat) (ds ds' : DSt V) : Prop where
  above : ∀ x, b ≤ x → Same ds ds' x
  clean : ∀ x, ds.status x = .clean → Same ds ds' x
  wv : ds.wv ≤ ds'.wv
  /-- Each derived's function runs at most once, and a derived whose function ran is
    left clean. -/
  runs : ∀ x, ds'.runs x ≤ ds.runs x + 1 ∧ (ds'.runs x ≠ ds.runs x → ds'.status x = .clean)

theorem Frame.refl (b : Nat) (ds : DSt V) : Frame b ds ds :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, Nat.le_refl _,
   fun _ => ⟨Nat.le_succ _, fun h => absurd rfl h⟩⟩

theorem Same.trans {ds₁ ds₂ ds₃ : DSt V} {x : Nat} (h₁ : Same ds₁ ds₂ x) (h₂ : Same ds₂ ds₃ x) :
    Same ds₁ ds₃ x := by
  obtain ⟨a1, b1, c1, d1, e1⟩ := h₁
  obtain ⟨a2, b2, c2, d2, e2⟩ := h₂
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1⟩

theorem Frame.trans {b : Nat} {ds₁ ds₂ ds₃ : DSt V} (h₁ : Frame b ds₁ ds₂) (h₂ : Frame b ds₂ ds₃) :
    Frame b ds₁ ds₃ where
  above x hx := (h₁.above x hx).trans (h₂.above x hx)
  clean x hx := by
    have s1 := h₁.clean x hx
    exact s1.trans (h₂.clean x (by rw [s1.2.2.2.1]; exact hx))
  wv := Nat.le_trans h₁.wv h₂.wv
  runs x := by
    obtain ⟨a1, b1⟩ := h₁.runs x
    obtain ⟨a2, b2⟩ := h₂.runs x
    by_cases e1 : ds₂.runs x = ds₁.runs x
    · refine ⟨by omega, fun h => b2 (by omega)⟩
    · have c1 := b1 e1
      have s2 := h₂.clean x c1
      refine ⟨by rw [s2.2.2.2.2]; exact a1, fun _ => by rw [s2.2.2.2.1]; exact c1⟩

theorem Frame.mono {b b' : Nat} {ds ds' : DSt V} (h : Frame b ds ds') (hb : b ≤ b') :
    Frame b' ds ds' :=
  ⟨fun x hx => h.above x (Nat.le_trans hb hx), h.clean, h.wv, h.runs⟩

/-- The invariant of the derived machinery. -/
structure Good (g : Graph V) (σ : Src V) (ds : DSt V) : Prop where
  /-- WriteVersion bounds every version (sec-newversion). -/
  srcVer : ∀ i, σ.ver i ≤ ds.wv
  derVer : ∀ j, ds.ver j ≤ ds.wv
  depVer : ∀ x, ∀ d ∈ ds.deps x, d.ver ≤ ds.wv
  /-- A version identifies a value: a recorded dependency whose version is still current
    still has the recorded value. -/
  ghost : ∀ x, ∀ d ∈ ds.deps x, curVer σ ds d.sig = d.ver → curVal σ ds d.sig = d.val
  /-- Recorded dependencies respect the topological numbering. -/
  below : ∀ x, ∀ d ∈ ds.deps x, ∀ j, d.sig = .der j → j < x
  /-- The cached value is the result of the function on the recorded reads. -/
  trace : ∀ x v, ds.val x = some v →
    (g.fn x).eval (oracle (ds.deps x)) = v ∧
    ∀ s ∈ (g.fn x).reads (oracle (ds.deps x)), (lookup (ds.deps x) s).isSome
  /-- A clean derived has a value, its dependencies have their recorded versions, and the
    deriveds it depends on are clean. -/
  clean : ∀ x, ds.status x = .clean → (ds.val x).isSome ∧
    ∀ d ∈ ds.deps x, curVer σ ds d.sig = d.ver ∧ ∀ j, d.sig = .der j → ds.status j = .clean

/-! ### Consistency of clean deriveds -/

/-- **Consistency.** Under the invariant, the cached value of every clean derived is its
  function evaluated on the current values of the sources (sec-reactivity-deriveds,
  reactivity.derived.glitch-free). -/
theorem Good.clean_val {g : Graph V} {σ : Src V} {ds : DSt V} (hg : g.Acyclic)
    (hgood : Good g σ ds) : ∀ x, ds.status x = .clean → ds.val x = some (trueDer g σ x) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
  intro hx
  obtain ⟨hsome, hdeps⟩ := hgood.clean x hx
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨heval, hreads⟩ := hgood.trace x v hv
  rw [hv, trueDer_eq g hg]
  congr 1
  rw [← heval]
  apply (Prog.eval_congr _ _ _ _).1
  intro s hs
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hreads s hs)
  obtain ⟨d, hd, hds, hdv⟩ := lookup_mem hw
  have ⟨hver, hcl⟩ := hdeps d hd
  have hval := hgood.ghost x d hd hver
  simp only [oracle, hw, Option.getD_some]
  rw [← hdv, ← hval, hds]
  cases s with
  | src i => rfl
  | der j =>
    have hj : j < x := hgood.below x d hd j hds
    have := ih j hj (hcl j hds)
    simp [curVal, trueVal, this]

/-! ### Status update of a clean check -/

theorem Good.set_clean {g : Graph V} {σ : Src V} {ds : DSt V} (hgood : Good g σ ds) (k : Nat)
    (hsome : (ds.val k).isSome)
    (hdeps : ∀ d ∈ ds.deps k, curVer σ ds d.sig = d.ver ∧ ∀ j, d.sig = .der j → ds.status j = .clean) :
    Good g σ { ds with status := fset ds.status k .clean } where
  srcVer := hgood.srcVer
  derVer := hgood.derVer
  depVer := hgood.depVer
  ghost := by
    intro x d hd h
    have := hgood.ghost x d hd (by cases h' : d.sig <;> simp_all [curVer])
    cases h' : d.sig <;> simp_all [curVal]
  below := hgood.below
  trace := hgood.trace
  clean := by
    intro x hx
    by_cases hxk : x = k
    · subst hxk
      refine ⟨hsome, fun d hd => ?_⟩
      obtain ⟨h1, h2⟩ := hdeps d hd
      refine ⟨by cases h' : d.sig <;> simp_all [curVer], fun j hj => ?_⟩
      simp only [fset_apply]
      split
      · rfl
      · exact h2 j hj
    · have hx' : ds.status x = .clean := by simpa [fset_ne _ _ hxk] using hx
      obtain ⟨h1, h2⟩ := hgood.clean x hx'
      refine ⟨h1, fun d hd => ?_⟩
      obtain ⟨h3, h4⟩ := h2 d hd
      refine ⟨by cases h' : d.sig <;> simp_all [curVer], fun j hj => ?_⟩
      simp only [fset_apply]
      split
      · rfl
      · exact h4 j hj

/-! ### Specification of the bounded recursion handle -/

/-- What UpdateDerived guarantees, for the deriveds below `k`. -/
def RecOK (g : Graph V) (σ : Src V) (k : Nat) (rec : Rec V k) : Prop :=
  ∀ j (h : j < k) ds, Good g σ ds →
    Good g σ (rec j h ds) ∧ (rec j h ds).status j = .clean ∧ Frame (j + 1) ds (rec j h ds)

/-! ### checkDeps -/

theorem checkDeps_ok {g : Graph V} {σ : Src V} {k : Nat} {rec : Rec V k} (hrec : RecOK g σ k rec) :
    ∀ (l : List (Dep V)) (ds : DSt V), Good g σ ds →
    Good g σ (checkDeps σ k rec l ds).2 ∧ Frame k ds (checkDeps σ k rec l ds).2 ∧
    ((checkDeps σ k rec l ds).1 = false → ∀ d ∈ l,
      curVer σ (checkDeps σ k rec l ds).2 d.sig = d.ver ∧
      ∀ j, d.sig = .der j → (checkDeps σ k rec l ds).2.status j = .clean)
  | [], ds, hg => by simp [checkDeps]; exact ⟨hg, Frame.refl _ _⟩
  | d :: rest, ds, hg => by
    unfold checkDeps
    split
    · rename_i i hsig
      split
      · rename_i hv
        obtain ⟨h1, h2, h3⟩ := checkDeps_ok hrec rest ds hg
        refine ⟨h1, h2, fun hb d' hd' => ?_⟩
        simp only [List.mem_cons] at hd'
        rcases hd' with hd' | hd'
        · subst hd'
          refine ⟨by simp [hsig, curVer, hv], fun j hj => by simp [hsig] at hj⟩
        · exact h3 hb d' hd'
      · exact ⟨hg, Frame.refl _ _, fun hb => by simp at hb⟩
    · rename_i j hsig
      split
      · rename_i hj
        obtain ⟨g1, c1, f1⟩ := hrec j hj ds hg
        dsimp only
        split
        · rename_i hv
          obtain ⟨h1, h2, h3⟩ := checkDeps_ok hrec rest _ g1
          refine ⟨h1, (f1.mono hj).trans h2, fun hb d' hd' => ?_⟩
          simp only [List.mem_cons] at hd'
          rcases hd' with hd' | hd'
          · subst hd'
            have hs := h2.clean j c1
            refine ⟨by simp [hsig, curVer, hs.2.1, hv], fun j' hj' => ?_⟩
            simp [hsig] at hj'; subst hj'
            rw [hs.2.2.2.1]; exact c1
          · exact h3 hb d' hd'
        · exact ⟨g1, f1.mono hj, fun hb => by simp at hb⟩
      · exact ⟨hg, Frame.refl _ _, fun hb => by simp at hb⟩

/-! ### isDirty -/

theorem isDirtyDer_ok {g : Graph V} {σ : Src V} {k : Nat} {rec : Rec V k} (hrec : RecOK g σ k rec)
    (ds : DSt V) (hg : Good g σ ds) :
    Good g σ (isDirtyDer σ k rec ds).2 ∧ Frame (k + 1) ds (isDirtyDer σ k rec ds).2 ∧
    ((isDirtyDer σ k rec ds).1 = false → (isDirtyDer σ k rec ds).2.status k = .clean) ∧
    ((isDirtyDer σ k rec ds).1 = true → (isDirtyDer σ k rec ds).2.status k ≠ .clean) := by
  unfold isDirtyDer
  split
  · rename_i hs
    exact ⟨hg, Frame.refl _ _, fun _ => hs, fun h => by simp at h⟩
  · rename_i hs
    exact ⟨hg, Frame.refl _ _, fun h => by simp at h, fun _ => by simp [hs]⟩
  · rename_i hs
    split
    · exact ⟨hg, Frame.refl _ _, fun h => by simp at h, fun _ => by simp [hs]⟩
    · rename_i hnone
      obtain ⟨h1, h2, h3⟩ := checkDeps_ok hrec (ds.deps k) ds hg
      have hk := h2.above k (Nat.le_refl k)
      dsimp only
      split
      · rename_i hb
        refine ⟨h1, h2.mono (Nat.le_succ k), fun h => by simp at h, fun _ => ?_⟩
        rw [hk.2.2.2.1, hs]; simp
      · rename_i hb
        have hb' : (checkDeps σ k rec (ds.deps k) ds).1 = false := by simpa using hb
        refine ⟨?_, ?_, fun _ => by simp, fun h => by simp at h⟩
        · apply h1.set_clean k
          · rw [hk.1]; cases h : ds.val k <;> simp_all
          · rw [hk.2.2.1]; exact h3 hb'
        · refine ⟨fun x hx => ?_, fun x hx => ?_, h2.wv, fun x => ?_⟩
          · have hxk : x ≠ k := by omega
            have := h2.above x (by omega)
            simp only [Same, fset_ne _ _ hxk] at this ⊢
            exact this
          · have hxk : x ≠ k := by intro e; subst e; simp [hs] at hx
            have := h2.clean x hx
            simp only [Same, fset_ne _ _ hxk] at this ⊢
            exact this
          · obtain ⟨a, b⟩ := h2.runs x
            refine ⟨a, fun h => ?_⟩
            simp only [fset_apply]
            split
            · rfl
            · exact b h

/-! ### runProg -/

/-- Invariant of the reads recorded so far by a run of derived `k`. -/
def AccOK (σ : Src V) (k : Nat) (ds : DSt V) (acc : List (Dep V)) : Prop :=
  ∀ d ∈ acc, curVer σ ds d.sig = d.ver ∧ curVal σ ds d.sig = d.val ∧
    (∀ j, d.sig = .der j → j < k ∧ ds.status j = .clean) ∧ d.ver ≤ ds.wv

theorem AccOK.frame {σ : Src V} {k : Nat} {ds ds' : DSt V} {acc : List (Dep V)}
    (h : AccOK σ k ds acc) (hf : Frame k ds ds') : AccOK σ k ds' acc := by
  intro d hd
  obtain ⟨h1, h2, h3, h4⟩ := h d hd
  refine ⟨?_, ?_, ?_, Nat.le_trans h4 hf.wv⟩
  · cases hs : d.sig with
    | src i => simpa [hs, curVer] using h1
    | der j =>
      have := hf.clean j (h3 j hs).2
      simpa [hs, curVer, this.2.1] using h1
  · cases hs : d.sig with
    | src i => simpa [hs, curVal] using h2
    | der j =>
      have := hf.clean j (h3 j hs).2
      simpa [hs, curVal, this.1] using h2
  · intro j hj
    have := hf.clean j (h3 j hj).2
    exact ⟨(h3 j hj).1, by rw [this.2.2.2.1]; exact (h3 j hj).2⟩

theorem getBelow_ok {g : Graph V} {σ : Src V} {k : Nat} {rec : Rec V k} (hrec : RecOK g σ k rec)
    (s : Sig) (hs : ∀ j, s = .der j → j < k) (ds : DSt V) (hg : Good g σ ds) :
    Good g σ (getBelow σ k rec s ds).1 ∧ Frame k ds (getBelow σ k rec s ds).1 ∧
    (getBelow σ k rec s ds).2 = curVal σ (getBelow σ k rec s ds).1 s ∧
    (∀ j, s = .der j → (getBelow σ k rec s ds).1.status j = .clean) := by
  cases s with
  | src i => exact ⟨hg, Frame.refl _ _, rfl, fun j h => by cases h⟩
  | der j =>
    have hj := hs j rfl
    obtain ⟨g1, c1, f1⟩ := hrec j hj ds hg
    simp only [getBelow, hj, dite_true]
    exact ⟨g1, f1.mono hj, rfl, fun j' h => by cases h; exact c1⟩

theorem runProg_ok {g : Graph V} {σ : Src V} {k : Nat} {rec : Rec V k} (hrec : RecOK g σ k rec) :
    ∀ (p : Prog V) (acc : List (Dep V)) (ds : DSt V), p.Below k → Good g σ ds → AccOK σ k ds acc →
    let r := runProg σ (getBelow σ k rec) p acc ds
    Good g σ r.1 ∧ Frame k ds r.1 ∧ AccOK σ k r.1 r.2.2 ∧ (∃ more, r.2.2 = acc ++ more) ∧
    p.eval (oracle r.2.2) = r.2.1 ∧ ∀ s ∈ p.reads (oracle r.2.2), (lookup r.2.2 s).isSome
  | .pure v, acc, ds, _, hg, hacc => by
    simp only [runProg, Prog.eval, Prog.reads]
    exact ⟨hg, Frame.refl _ _, hacc, ⟨[], by simp⟩, trivial, by simp⟩
  | .read s kp, acc, ds, hb, hg, hacc => by
    obtain ⟨hbs, hbk⟩ := hb
    obtain ⟨g1, f1, v1, c1⟩ := getBelow_ok hrec s hbs ds hg
    generalize hr : getBelow σ k rec s ds = r at g1 f1 v1 c1
    obtain ⟨ds1, x⟩ := r
    simp only at g1 f1 v1 c1
    have hacc1 : AccOK σ k ds1 acc := hacc.frame f1
    have hrecd : AccOK σ k ds1 (record acc s (curVer σ ds1 s) x) := by
      unfold record
      split
      · exact hacc1
      · intro d hd
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | hd
        · exact hacc1 d hd
        · subst hd
          refine ⟨rfl, v1.symm, fun j hj => ⟨hbs j hj, c1 j hj⟩, ?_⟩
          cases s with
          | src i => exact g1.srcVer i
          | der j => exact g1.derVer j
    have hlook : lookup (record acc s (curVer σ ds1 s) x) s = some x := by
      unfold record
      split
      · rename_i hsome
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨d, hd, hds, hdv⟩ := lookup_mem hw
        have := (hacc1 d hd).2.1
        rw [hw, ← hdv, ← this, hds, v1]
      · rename_i hnone
        rw [lookup_append_of_none _ (by simpa using hnone)]
        simp [lookup]
    obtain ⟨g2, f2, a2, ⟨more, hmore⟩, e2, r2⟩ :=
      runProg_ok hrec (kp x) _ ds1 (hbk x) g1 hrecd
    simp only [runProg, hr]
    generalize hrp : runProg σ (getBelow σ k rec) (kp x) (record acc s (curVer σ ds1 s) x) ds1 = rp
      at g2 f2 a2 hmore e2 r2
    have hlook2 : lookup rp.2.2 s = some x := by
      rw [hmore, lookup_append_of_isSome _ (by simp [hlook]), hlook]
    have ho : oracle rp.2.2 s = x := by simp [oracle, hlook2]
    refine ⟨g2, f1.trans f2, a2, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact (record acc s (curVer σ ds1 s) x).drop acc.length ++ more
    · rw [hmore]
      unfold record
      split <;> simp
    · simp only [Prog.eval, ho]; exact e2
    · intro s' hs'
      simp only [Prog.reads, ho, List.mem_cons] at hs'
      rcases hs' with hs' | hs'
      · subst hs'; simp [hlook2]
      · exact r2 s' hs'

/-! ### Commit -/

theorem Good.commit_core {g : Graph V} {σ : Src V} {ds₁ ds₂ : DSt V} {k : Nat} {acc : List (Dep V)}
    {v : V} (hg : Good g σ ds₁) (hk : ds₁.status k ≠ .clean) (hacc : AccOK σ k ds₁ acc)
    (heval : (g.fn k).eval (oracle acc) = v)
    (hreads : ∀ s ∈ (g.fn k).reads (oracle acc), (lookup acc s).isSome)
    (hsame : ∀ x, x ≠ k → ds₂.val x = ds₁.val x ∧ ds₂.ver x = ds₁.ver x ∧
      ds₂.deps x = ds₁.deps x ∧ ds₂.status x = ds₁.status x)
    (hval : ds₂.val k = some v) (hdeps : ds₂.deps k = acc) (hstat : ds₂.status k = .clean)
    (hver : (ds₂.ver k = ds₁.ver k ∧ ds₂.val k = ds₁.val k) ∨ ds₁.wv < ds₂.ver k)
    (hwv : ds₁.wv ≤ ds₂.wv) (hverk : ds₂.ver k ≤ ds₂.wv) : Good g σ ds₂ := by
  -- current version/value of a signal other than `der k` is unchanged
  have cv : ∀ s, s ≠ .der k → curVer σ ds₂ s = curVer σ ds₁ s ∧ curVal σ ds₂ s = curVal σ ds₁ s := by
    intro s hs
    cases s with
    | src i => exact ⟨rfl, rfl⟩
    | der j =>
      have hj : j ≠ k := fun e => hs (by rw [e])
      simp [curVer, curVal, (hsame j hj).1, (hsame j hj).2.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact Nat.le_trans (hg.srcVer i) hwv
  · intro j
    by_cases hj : j = k
    · subst hj; exact hverk
    · rw [(hsame j hj).2.1]; exact Nat.le_trans (hg.derVer j) hwv
  · intro x d hd
    by_cases hx : x = k
    · subst hx; rw [hdeps] at hd; exact Nat.le_trans (hacc d hd).2.2.2 hwv
    · rw [(hsame x hx).2.2.1] at hd; exact Nat.le_trans (hg.depVer x d hd) hwv
  · intro x d hd hcur
    by_cases hx : x = k
    · subst hx
      rw [hdeps] at hd
      obtain ⟨_, h2, h3, _⟩ := hacc d hd
      have hne : d.sig ≠ .der x := fun e => Nat.lt_irrefl x (h3 x e).1
      rw [(cv _ hne).2]; exact h2
    · rw [(hsame x hx).2.2.1] at hd
      by_cases hs : d.sig = .der k
      · rcases hver with ⟨e1, e2⟩ | hlt
        · have := hg.ghost x d hd (by rw [hs] at hcur ⊢; simpa [curVer, e1] using hcur)
          rw [hs] at this ⊢; simpa [curVal, e2] using this
        · exfalso
          have := hg.depVer x d hd
          rw [hs] at hcur; simp [curVer] at hcur; omega
      · rw [(cv _ hs).2]
        exact hg.ghost x d hd (by rw [← (cv _ hs).1]; exact hcur)
  · intro x d hd j hj
    by_cases hx : x = k
    · subst hx; rw [hdeps] at hd; exact ((hacc d hd).2.2.1 j hj).1
    · rw [(hsame x hx).2.2.1] at hd; exact hg.below x d hd j hj
  · intro x w hw
    by_cases hx : x = k
    · subst hx
      rw [hval] at hw; cases hw
      rw [hdeps]; exact ⟨heval, hreads⟩
    · rw [(hsame x hx).1] at hw; rw [(hsame x hx).2.2.1]; exact hg.trace x w hw
  · intro x hx
    by_cases hxk : x = k
    · subst hxk
      refine ⟨by simp [hval], fun d hd => ?_⟩
      rw [hdeps] at hd
      obtain ⟨h1, _, h3, _⟩ := hacc d hd
      have hne : d.sig ≠ .der x := fun e => Nat.lt_irrefl x (h3 x e).1
      refine ⟨by rw [(cv _ hne).1]; exact h1, fun j hj => ?_⟩
      have hjx : j ≠ x := fun e => Nat.lt_irrefl x (by have := (h3 j hj).1; rw [e] at this; exact this)
      rw [(hsame j hjx).2.2.2]; exact (h3 j hj).2
    · rw [(hsame x hxk).2.2.2] at hx
      obtain ⟨h1, h2⟩ := hg.clean x hx
      refine ⟨by rw [(hsame x hxk).1]; exact h1, fun d hd => ?_⟩
      rw [(hsame x hxk).2.2.1] at hd
      obtain ⟨h3, h4⟩ := h2 d hd
      have hne : d.sig ≠ .der k := fun e => hk (h4 k e)
      refine ⟨by rw [(cv _ hne).1]; exact h3, fun j hj => ?_⟩
      have hjk : j ≠ k := fun e => hne (by rw [hj, e])
      rw [(hsame j hjk).2.2.2]; exact h4 j hj

theorem commitDer_ok {g : Graph V} {σ : Src V} {ds : DSt V} {k : Nat} {acc : List (Dep V)}
    {v : V} (hg : Good g σ ds) (hk : ds.status k ≠ .clean) (hacc : AccOK σ k ds acc)
    (heval : (g.fn k).eval (oracle acc) = v)
    (hreads : ∀ s ∈ (g.fn k).reads (oracle acc), (lookup acc s).isSome) :
    Good g σ (commitDer k acc v ds) ∧ (commitDer k acc v ds).status k = .clean ∧
    Frame (k + 1) ds (commitDer k acc v ds) := by
  have hframe : ∀ ds' : DSt V, (∀ x, x ≠ k → Same ds ds' x) → ds.wv ≤ ds'.wv →
      ds'.runs k = ds.runs k + 1 → ds'.status k = .clean →
      Frame (k + 1) ds ds' := fun ds' h hw hr hc =>
    ⟨fun x hx => h x (by omega), fun x hx => h x (by intro e; subst e; exact hk hx), hw,
     fun x => by
       by_cases hx : x = k
       · subst hx; exact ⟨by omega, fun _ => hc⟩
       · have := h x hx; exact ⟨by rw [this.2.2.2.2]; omega, fun h' => absurd this.2.2.2.2 h'⟩⟩
  unfold commitDer
  by_cases hv : ds.val k = some v
  · simp only [hv, ite_true]
    refine ⟨?_, by simp, ?_⟩
    · refine hg.commit_core hk hacc heval hreads ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro x hx; simp [fset_ne _ _ hx]
      · exact hv
      · simp
      · simp
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Nat.le_refl _
      · exact hg.derVer k
    · exact hframe _ (fun x hx => by simp [Same, fset_ne _ _ hx]) (Nat.le_refl _) (by simp) (by simp)
  · simp only [hv, ite_false]
    refine ⟨?_, by simp, ?_⟩
    · refine hg.commit_core hk hacc heval hreads ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro x hx; simp [fset_ne _ _ hx]
      · simp
      · simp
      · simp
      · exact Or.inr (by simp)
      · exact Nat.le_succ _
      · simp
    · exact hframe _ (fun x hx => by simp [Same, fset_ne _ _ hx]) (Nat.le_succ _) (by simp) (by simp)

/-! ### ExecuteDerived and UpdateDerived -/

theorem executeDer_ok {g : Graph V} {σ : Src V} (hgr : g.Acyclic) {k : Nat} {rec : Rec V k}
    (hrec : RecOK g σ k rec) (ds : DSt V) (hg : Good g σ ds) (hk : ds.status k ≠ .clean) :
    Good g σ (executeDer g σ k rec ds) ∧ (executeDer g σ k rec ds).status k = .clean ∧
    Frame (k + 1) ds (executeDer g σ k rec ds) := by
  have hacc0 : AccOK σ k ds [] := fun d hd => by simp at hd
  obtain ⟨g1, f1, a1, _, e1, r1⟩ := runProg_ok hrec (g.fn k) [] ds (hgr k) hg hacc0
  unfold executeDer
  generalize runProg σ (getBelow σ k rec) (g.fn k) [] ds = r at g1 f1 a1 e1 r1
  have hk1 : r.1.status k ≠ .clean := by rw [(f1.above k (Nat.le_refl k)).2.2.2.1]; exact hk
  obtain ⟨g2, c2, f2⟩ := commitDer_ok g1 hk1 a1 e1 r1
  exact ⟨g2, c2, (f1.mono (Nat.le_succ k)).trans f2⟩

theorem updStep_ok {g : Graph V} {σ : Src V} (hgr : g.Acyclic) {k : Nat} {rec : Rec V k}
    (hrec : RecOK g σ k rec) (ds : DSt V) (hg : Good g σ ds) :
    Good g σ (updStep g σ k rec ds) ∧ (updStep g σ k rec ds).status k = .clean ∧
    Frame (k + 1) ds (updStep g σ k rec ds) := by
  obtain ⟨g1, f1, c1, d1⟩ := isDirtyDer_ok hrec ds hg
  unfold updStep
  generalize isDirtyDer σ k rec ds = r at g1 f1 c1 d1
  obtain ⟨b, ds1⟩ := r
  cases b with
  | false => exact ⟨g1, c1 rfl, f1⟩
  | true =>
    obtain ⟨g2, c2, f2⟩ := executeDer_ok hgr hrec ds1 g1 (d1 rfl)
    exact ⟨g2, c2, f1.trans f2⟩

/-- **UpdateDerived preserves the invariant**, leaves the derived clean, and only touches
  non-clean deriveds with an index not greater than `k`. -/
theorem upd_ok {g : Graph V} {σ : Src V} (hgr : g.Acyclic) (k : Nat) (ds : DSt V)
    (hg : Good g σ ds) :
    Good g σ (upd g σ k ds) ∧ (upd g σ k ds).status k = .clean ∧ Frame (k + 1) ds (upd g σ k ds) := by
  rw [upd_eq]
  apply updStep_ok hgr _ ds hg
  intro j hj ds' hg'
  exact upd_ok hgr j ds' hg'
termination_by k

/-- UpdateDerived on a clean derived does nothing (step 1 of IsDirty). -/
theorem upd_clean (g : Graph V) (σ : Src V) (k : Nat) (ds : DSt V) (h : ds.status k = .clean) :
    upd g σ k ds = ds := by
  rw [upd_eq]
  simp [updStep, isDirtyDer, h]

end SvelteReactivity
