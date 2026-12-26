/-
  Annex D.6 (SvelteRender), package 15-components-08: which DOM nodes belong to an instance. The elements that the
  template of an instance has in no block are in the branch that has the marker of the instance, and those in
  a block are below this branch (`fitS`); a new branch keeps this (`instL_laid`). So the nodes of an instance
  are inserted together, and DestroyEffect removes all of them (lifecycle.onmount.timing,
  lifecycle.ondestroy.after-removal).
-/
import SvelteRender.Pkg15Components08Create

namespace SvelteRender.Pkg15Components08

open SvelteRender.Comp (Path)

/-! ## Elements and their instances -/

theorem owns_lt {M : List Made} {n i : Nat} (h : owns M n i = true) : i < M.length := by
  unfold owns at h
  cases hm : M[i]? with
  | none => simp [hm] at h
  | some m => exact getElem?_lt hm

theorem owns_append {M N : List Made} {n i : Nat} (h : i < M.length) : owns (M ++ N) n i = owns M n i := by
  simp [owns, List.getElem?_append_left h]

theorem direct_owns {M : List Made} {n i : Nat} (h : direct M n i = true) : owns M n i = true := by
  simp only [direct, Bool.and_eq_true] at h; exact h.1

theorem direct_append {M N : List Made} {n i : Nat} (h : i < M.length) (hn : n < M.length) :
    direct (M ++ N) n i = direct M n i := by
  simp [direct, owns, List.getElem?_append_left h, List.getElem?_append_left hn]

theorem direct_spec {M : List Made} {n i : Nat} (h : direct M n i = true) :
    ∃ a m, M[n]? = some a ∧ M[i]? = some m ∧ a.isInst = true ∧ m.path.length = a.path.length + 1 := by
  simp only [direct, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  · rename_i a m h1 h2
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨a, m, h1, h2, h.1, h.2⟩
  · cases h

theorem owns_spec {M : List Made} {n i : Nat} (h : owns M n i = true) :
    ∃ m, M[i]? = some m ∧ m.isInst = false ∧ m.env.inst = n := by
  unfold owns at h
  split at h
  · rename_i m hm; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h; exact ⟨m, hm, h.1, h.2⟩
  · cases h

/-- The instance of an element that exists has been created before. -/
theorem SInv.owns_old {s : St} (h : SInv s) {N : List Made} {n i : Nat} (hi : i < s.made.length)
    (ho : owns (s.made ++ N) n i = true) : n < s.made.length := by
  rw [owns_append hi] at ho
  obtain ⟨m, h1, _, h3⟩ := owns_spec ho
  rw [← h3]; exact instEnv_ne (h.owner i m h1)

/-! ## The elements of the instances in the tree -/

mutual
/-- `fitS` below an effect: the instance of a block is one of `anc`, and the place of the block is below that of
    the instance. See sec-instantiatefragment. -/
def fitE (M : List Made) (anc : List Nat) : Eff → Prop
  | .user _ => True
  | .block b _ subs => (b.env.inst ∈ anc ∧ ∃ m, M[b.env.inst]? = some m ∧ m.path.length < b.path.length) ∧ fitSL M anc subs

/-- `fitE` of a list of effects. See sec-instantiatefragment. -/
def fitEL (M : List Made) (anc : List Nat) : List Eff → Prop
  | [] => True
  | e :: es => fitE M anc e ∧ fitEL M anc es

/-- The instance of each element of the branch is in the branch, or in one that contains it (`anc`); and the
    elements of an instance of the branch that are in no block are in the branch too.
    See sec-instantiatefragment. -/
def fitS (M : List Made) (anc : List Nat) : Sub → Prop
  | .mk _ _ _ _ ns kids => (∀ i ∈ ns, ∀ n, owns M n i = true → n ∈ ns ∨ n ∈ anc) ∧
      (∀ n ∈ ns, ∀ i, direct M n i = true → i ∈ ns) ∧ fitEL M (ns ++ anc) kids

/-- `fitS` of a list of branches. See sec-instantiatefragment. -/
def fitSL (M : List Made) (anc : List Nat) : List Sub → Prop
  | [] => True
  | x :: xs => fitS M anc x ∧ fitSL M anc xs
end

theorem fitEL_app {M : List Made} {anc : List Nat} : ∀ (a b : List Eff), fitEL M anc (a ++ b) ↔ fitEL M anc a ∧ fitEL M anc b
  | [], b => by simp [fitEL]
  | e :: es, b => by simp [fitEL, fitEL_app es b, and_assoc]

theorem fitSL_app {M : List Made} {anc : List Nat} : ∀ (a b : List Sub), fitSL M anc (a ++ b) ↔ fitSL M anc a ∧ fitSL M anc b
  | [], b => by simp [fitSL]
  | e :: es, b => by simp [fitSL, fitSL_app es b, and_assoc]

theorem fitEL_users {M : List Made} {anc : List Nat} : ∀ (es : List Eff), (∀ e ∈ es, ∃ u, e = .user u) → fitEL M anc es
  | [], _ => trivial
  | e :: es, h => by
    obtain ⟨u, rfl⟩ := h _ (List.mem_cons_self ..)
    exact ⟨trivial, fitEL_users es fun e he => h e (List.mem_cons_of_mem _ he)⟩

mutual
theorem fitE_mono {M : List Made} {a b : List Nat} (h : ∀ n ∈ a, n ∈ b) : ∀ (e : Eff), fitE M a e → fitE M b e
  | .user _, _ => trivial
  | .block _ _ subs, ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h _ h1, h2⟩, fitSL_mono h subs h3⟩

theorem fitEL_mono {M : List Made} {a b : List Nat} (h : ∀ n ∈ a, n ∈ b) : ∀ (es : List Eff), fitEL M a es → fitEL M b es
  | [], _ => trivial
  | e :: es, ⟨h1, h2⟩ => ⟨fitE_mono h e h1, fitEL_mono h es h2⟩

theorem fitS_mono {M : List Made} {a b : List Nat} (h : ∀ n ∈ a, n ∈ b) : ∀ (x : Sub), fitS M a x → fitS M b x
  | .mk _ _ _ _ ns kids, ⟨h1, h2, h3⟩ => by
    refine ⟨fun i hi n hn => (h1 i hi n hn).imp id (h n), h2, fitEL_mono (fun n hn => ?_) kids h3⟩
    simp only [List.mem_append] at hn ⊢; exact hn.imp id (h n)

theorem fitSL_mono {M : List Made} {a b : List Nat} (h : ∀ n ∈ a, n ∈ b) : ∀ (xs : List Sub), fitSL M a xs → fitSL M b xs
  | [], _ => trivial
  | x :: xs, ⟨h1, h2⟩ => ⟨fitS_mono h x h1, fitSL_mono h xs h2⟩
end

/-- The nodes added to `M` are no element of the instance `n` outside of its blocks. See sec-instantiatefragment. -/
def Apart (M M' : List Made) (n : Nat) : Prop := n < M.length ∧ ∀ i, M.length ≤ i → direct M' n i = false

mutual
theorem fitE_append {M N : List Made} {anc : List Nat} : ∀ (e : Eff), fitE M anc e →
    (∀ n ∈ (nodesE true e).map (·.1), Apart M (M ++ N) n) → fitE (M ++ N) anc e
  | .user _, _, _ => trivial
  | .block _ _ subs, ⟨⟨h1, m, h2, h3⟩, h4⟩, h =>
    ⟨⟨h1, m, by rw [List.getElem?_append_left (getElem?_lt h2)]; exact h2, h3⟩, fitSL_append true subs h4 h⟩

theorem fitEL_append {M N : List Made} {anc : List Nat} (v : Bool) : ∀ (es : List Eff), fitEL M anc es →
    (∀ n ∈ (nodesEL v es).map (·.1), Apart M (M ++ N) n) → fitEL (M ++ N) anc es
  | [], _, _ => trivial
  | e :: es, ⟨h1, h2⟩, h => by
    simp only [nodesEL, List.map_append, List.mem_append] at h
    refine ⟨?_, fitEL_append v es h2 fun n hn => h n (.inr hn)⟩
    match e, h1, h with
    | .user _, _, _ => trivial
    | .block _ _ subs, ⟨⟨h1, m, h2, h3⟩, h4⟩, h =>
      exact ⟨⟨h1, m, by rw [List.getElem?_append_left (getElem?_lt h2)]; exact h2, h3⟩,
        fitSL_append v subs h4 fun n hn => h n (.inl hn)⟩

theorem fitS_append {M N : List Made} {anc : List Nat} (v : Bool) : ∀ (x : Sub), fitS M anc x →
    (∀ n ∈ (nodesS v x).map (·.1), Apart M (M ++ N) n) → fitS (M ++ N) anc x
  | .mk _ sh _ _ ns kids, ⟨h1, h2, h3⟩, h => by
    simp only [nodesS, List.map_append, List.map_map, List.mem_append] at h
    have hns : ∀ n ∈ ns, Apart M (M ++ N) n := fun n hn => h n (.inl (by simpa [Function.comp_def] using hn))
    refine ⟨fun i hi n hn => ?_, fun n hn i hi => ?_, fitEL_append _ kids h3 fun n hn => h n (.inr hn)⟩
    · rw [owns_append (hns i hi).1] at hn; exact h1 i hi n hn
    · by_cases hl : i < M.length
      · rw [direct_append hl (hns n hn).1] at hi; exact h2 n hn i hi
      · rw [(hns n hn).2 i (by omega)] at hi; cases hi

theorem fitSL_append {M N : List Made} {anc : List Nat} (v : Bool) : ∀ (xs : List Sub), fitSL M anc xs →
    (∀ n ∈ (nodesSL v xs).map (·.1), Apart M (M ++ N) n) → fitSL (M ++ N) anc xs
  | [], _, _ => trivial
  | x :: xs, ⟨h1, h2⟩, h => by
    simp only [nodesSL, List.map_append, List.mem_append] at h
    exact ⟨fitS_append v x h1 fun n hn => h n (.inl hn), fitSL_append v xs h2 fun n hn => h n (.inr hn)⟩
end

mutual
/-- The instance of an element of the tree is in the tree, or in a branch that contains this part of it. -/
theorem fitE_owner {M : List Made} (v : Bool) : ∀ (e : Eff) {anc : List Nat}, fitE M anc e → ∀ i ∈ (nodesE v e).map (·.1), ∀ n,
    owns M n i = true → n ∈ (nodesE v e).map (·.1) ∨ n ∈ anc
  | .user _, _, _, i, hi, _, _ => by simp [nodesE] at hi
  | .block _ _ subs, _, h, i, hi, n, hn => fitSL_owner v subs h.2 i hi n hn

theorem fitEL_owner {M : List Made} (v : Bool) : ∀ (es : List Eff) {anc : List Nat}, fitEL M anc es → ∀ i ∈ (nodesEL v es).map (·.1), ∀ n,
    owns M n i = true → n ∈ (nodesEL v es).map (·.1) ∨ n ∈ anc
  | [], _, _, i, hi, _, _ => by simp [nodesEL] at hi
  | e :: es, _, h, i, hi, n, hn => by
    simp only [nodesEL, List.map_append, List.mem_append] at hi ⊢
    rcases hi with hi | hi
    · rcases fitE_owner v e h.1 i hi n hn with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · rcases fitEL_owner v es h.2 i hi n hn with h | h
      · exact .inl (.inr h)
      · exact .inr h

theorem fitS_owner {M : List Made} (v : Bool) : ∀ (x : Sub) {anc : List Nat}, fitS M anc x → ∀ i ∈ (nodesS v x).map (·.1), ∀ n,
    owns M n i = true → n ∈ (nodesS v x).map (·.1) ∨ n ∈ anc
  | .mk _ sh _ _ ns kids, _, ⟨h1, _, h3⟩, i, hi, n, hn => by
    simp only [nodesS, List.map_append, List.map_map, List.mem_append, Function.comp_def, List.map_id'] at hi ⊢
    rcases hi with hi | hi
    · rcases h1 i hi n hn with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · rcases fitEL_owner _ kids h3 i hi n hn with h | h
      · exact .inl (.inr h)
      · rcases List.mem_append.mp h with h | h
        · exact .inl (.inl h)
        · exact .inr h

theorem fitSL_owner {M : List Made} (v : Bool) : ∀ (xs : List Sub) {anc : List Nat}, fitSL M anc xs → ∀ i ∈ (nodesSL v xs).map (·.1), ∀ n,
    owns M n i = true → n ∈ (nodesSL v xs).map (·.1) ∨ n ∈ anc
  | [], _, _, i, hi, _, _ => by simp [nodesSL] at hi
  | x :: xs, _, h, i, hi, n, hn => by
    simp only [nodesSL, List.map_append, List.mem_append] at hi ⊢
    rcases hi with hi | hi
    · rcases fitS_owner v x h.1 i hi n hn with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · rcases fitSL_owner v xs h.2 i hi n hn with h | h
      · exact .inl (.inr h)
      · exact .inr h
end

mutual
/-- An instance and its elements that are in no block are in the document at the same times. -/
theorem fitE_direct {M : List Made} (v : Bool) : ∀ (e : Eff) {anc : List Nat}, fitE M anc e → ∀ n b, (n, b) ∈ nodesE v e →
    ∀ i, direct M n i = true → (i, b) ∈ nodesE v e
  | .user _, _, _, n, _, hn, _, _ => by simp [nodesE] at hn
  | .block _ _ subs, _, h, n, b, hn, i, hi => fitSL_direct v subs h.2 n b hn i hi

theorem fitEL_direct {M : List Made} (v : Bool) : ∀ (es : List Eff) {anc : List Nat}, fitEL M anc es → ∀ n b, (n, b) ∈ nodesEL v es →
    ∀ i, direct M n i = true → (i, b) ∈ nodesEL v es
  | [], _, _, n, _, hn, _, _ => by simp [nodesEL] at hn
  | e :: es, _, h, n, b, hn, i, hi => by
    simp only [nodesEL, List.mem_append] at hn ⊢
    exact hn.imp (fun hn => fitE_direct v e h.1 n b hn i hi) (fun hn => fitEL_direct v es h.2 n b hn i hi)

theorem fitS_direct {M : List Made} (v : Bool) : ∀ (x : Sub) {anc : List Nat}, fitS M anc x → ∀ n b, (n, b) ∈ nodesS v x →
    ∀ i, direct M n i = true → (i, b) ∈ nodesS v x
  | .mk _ sh _ _ ns kids, _, ⟨_, h2, h3⟩, n, b, hn, i, hi => by
    simp only [nodesS, List.mem_append, List.mem_map, Prod.mk.injEq] at hn ⊢
    rcases hn with ⟨m, hn, rfl, rfl⟩ | hn
    · exact .inl ⟨i, h2 m hn i hi, rfl, rfl⟩
    · exact .inr (fitEL_direct _ kids h3 n b hn i hi)

theorem fitSL_direct {M : List Made} (v : Bool) : ∀ (xs : List Sub) {anc : List Nat}, fitSL M anc xs → ∀ n b, (n, b) ∈ nodesSL v xs →
    ∀ i, direct M n i = true → (i, b) ∈ nodesSL v xs
  | [], _, _, n, _, hn, _, _ => by simp [nodesSL] at hn
  | x :: xs, _, h, n, b, hn, i, hi => by
    simp only [nodesSL, List.mem_append] at hn ⊢
    exact hn.imp (fun hn => fitS_direct v x h.1 n b hn i hi) (fun hn => fitSL_direct v xs h.2 n b hn i hi)
end

/-! ## Creation -/

/-- The fragment `f` that code of the instance `e` creates at places of length `len` or more, where the created
    nodes `M` become `M'`. See sec-instantiatefragment. -/
structure Laid (M M' : List Made) (e len : Nat) (f : Frag) : Prop where
  owner : ∀ i ∈ f.ns, ∀ n, owns M' n i = true → n ∈ f.ns ∨ n = e
  dir : ∀ n ∈ f.ns, ∀ i, direct M' n i = true → i ∈ f.ns
  far : ∀ i, M.length ≤ i → ∀ n, owns M' n i = true → M.length ≤ n ∨ (n = e ∧ ∀ m, M'[i]? = some m → len ≤ m.path.length)
  top : ∀ i, M.length ≤ i → direct M' e i = true → i ∈ f.ns
  kids : fitEL M' (f.ns ++ [e]) f.effs

/-- `Laid` for a new instance with its content. See sec-instantiatecomponent. -/
structure LaidComp (M M' : List Made) (f : Frag) : Prop where
  owner : ∀ i ∈ f.ns, ∀ n, owns M' n i = true → n ∈ f.ns
  dir : ∀ n ∈ f.ns, ∀ i, direct M' n i = true → i ∈ f.ns
  far : ∀ i, M.length ≤ i → ∀ n, owns M' n i = true → M.length ≤ n
  kids : fitEL M' f.ns f.effs

/-- The nodes that a block of the instance creates are apart from those of all existing instances. -/
theorem Laid.apart {M N : List Made} {e len : Nat} {f : Frag} (h : Laid M (M ++ N) e len f) {m : Made} (hm : M[e]? = some m)
    (hl : m.path.length + 1 < len) {n : Nat} (hn : n < M.length) : Apart M (M ++ N) n := by
  refine ⟨hn, fun i hi => ?_⟩
  cases hd : direct (M ++ N) n i with
  | false => rfl
  | true =>
    rcases h.far i hi n (direct_owns hd) with h1 | ⟨rfl, h1⟩
    · omega
    · obtain ⟨a, x, h2, h3, _, h4⟩ := direct_spec hd
      rw [List.getElem?_append_left hn, hm] at h2
      cases h2
      have := h1 x h3
      omega

theorem laid_append {M N K : List Made} {e len : Nat} {x y : Frag} (he : e < M.length)
    (hx : Laid M (M ++ N) e len x) (hy : Laid (M ++ N) (M ++ N ++ K) e len y)
    (ix : ∀ n, n ∈ x.ns ++ (nodesEL true x.effs).map (·.1) → M.length ≤ n ∧ n < (M ++ N).length) :
    Laid M (M ++ N ++ K) e len ⟨x.ns ++ y.ns, x.effs ++ y.effs⟩ := by
  have hle : M.length ≤ (M ++ N).length := by simp
  have ap : ∀ n, n ∈ x.ns ++ (nodesEL true x.effs).map (·.1) → Apart (M ++ N) (M ++ N ++ K) n := by
    intro n hn
    obtain ⟨h1, h2⟩ := ix n hn
    refine ⟨h2, fun i hi => ?_⟩
    cases hd : direct (M ++ N ++ K) n i with
    | false => rfl
    | true =>
      rcases hy.far i hi n (direct_owns hd) with h3 | ⟨rfl, _⟩ <;> omega
  refine ⟨fun i hi n hn => ?_, fun n hn i hi => ?_, fun i hi n hn => ?_, fun i hi hd => ?_, ?_⟩
  · simp only [List.mem_append] at hi ⊢
    rcases hi with hi | hi
    · rw [owns_append (ix i (List.mem_append_left _ hi)).2] at hn
      exact (hx.owner i hi n hn).imp .inl id
    · exact (hy.owner i hi n hn).imp .inr id
  · simp only [List.mem_append] at hn ⊢
    rcases hn with hn | hn
    · have := ap n (List.mem_append_left _ hn)
      by_cases hl : i < (M ++ N).length
      · rw [direct_append hl this.1] at hi; exact .inl (hx.dir n hn i hi)
      · rw [this.2 i (by omega)] at hi; cases hi
    · exact .inr (hy.dir n hn i hi)
  · by_cases hl : i < (M ++ N).length
    · rw [owns_append hl] at hn
      rw [List.getElem?_append_left hl]
      exact hx.far i hi n hn
    · rcases hy.far i (by omega) n hn with h | h
      · exact .inl (by omega)
      · exact .inr h
  · simp only [List.mem_append]
    by_cases hl : i < (M ++ N).length
    · rw [direct_append hl (by omega)] at hd; exact .inl (hx.top i hi hd)
    · exact .inr (hy.top i (by omega) hd)
  · rw [fitEL_app]
    refine ⟨fitEL_append true _ (fitEL_mono (fun n hn => ?_) _ hx.kids) fun n hn => ap n (List.mem_append_right _ hn),
      fitEL_mono (fun n hn => ?_) _ hy.kids⟩
    · simp only [List.mem_append] at hn ⊢; exact hn.imp .inl id
    · simp only [List.mem_append] at hn ⊢; exact hn.imp .inr id

/-- The nodes that InstantiateComponent (sec-instantiatecomponent) creates, if `instL_laid` holds of its
    template. -/
theorem comp_laid_of (e : Env) (p : Path) (ps : List Nat) (ss : List Stmt) (b : List Tmpl) (s : St) (h : SInv s)
    (hb : ∀ (e' : Env) (s' : St), SInv s' → InstEnv s'.made e' → (∀ m, s'.made[e'.inst]? = some m → m.path.length ≤ p.length) →
      Laid s'.made (instL e' p 0 b s').2.made e'.inst (p.length + 1) (instL e' p 0 b s').1) :
    LaidComp s.made (instE e p (.comp ps ss b) s).2.made (instE e p (.comp ps ss b) s).1 := by
  have g := runScript_spec ps ss 0 ⟨s.made.length, []⟩ [] s
    ⟨rfl, ⟨fun x hx i a hi => ?_, fun x y hx hy i j a hi hj => ?_, fun x y hx hy hxy => ?_⟩, h.log, fun i _ => h.fresh _ i (Nat.le_refl _)⟩
  · simp only [instE]
    have h1 := sinv_inst h p ps ss g
    generalize hx : runScript ps 0 ss ⟨s.made.length, []⟩ [] s = x at g h1
    have hm := g.calm.made
    generalize hs2 : ({ x.2.2 with made := x.2.2.made ++ [⟨p, x.1, .inst ps ss⟩] } : St) = s2 at h1
    have hm2 : s2.made = s.made ++ [⟨p, x.1, .inst ps ss⟩] := by rw [← hs2, ← hm]
    have own : InstEnv s2.made x.1 := ⟨⟨p, x.1, .inst ps ss⟩, by rw [g.inst, hm2]; simp, rfl, rfl⟩
    have hin : x.1.inst = s.made.length := g.inst
    have i2 := (instL_spec x.1 p b 0 s2 h1 own).2.1
    have l := hb x.1 s2 h1 own (fun m hm => by
      rw [hin, hm2] at hm; simp at hm; subst hm; exact Nat.le_refl _)
    generalize instL x.1 p 0 b s2 = y at i2 l
    obtain ⟨ms, hms⟩ := i2.made
    have hself : y.2.made[s.made.length]? = some ⟨p, x.1, .inst ps ss⟩ := by
      rw [hms, hm2, List.getElem?_append_left (by simp)]; simp
    have hlen : s2.made.length = s.made.length + 1 := by rw [hm2]; simp
    rw [hin] at l
    have hno : ∀ n, owns y.2.made n s.made.length = true → False := by
      intro n hn
      obtain ⟨m, h1, h2, _⟩ := owns_spec hn
      rw [hself] at h1; cases h1; cases h2
    simp only [St.put]
    refine ⟨fun i hi n hn => ?_, fun n hn i hi => ?_, fun i hi n hn => ?_, ?_⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact (hno n hn).elim
      · rcases l.owner i hi n hn with h | rfl
        · exact List.mem_cons_of_mem _ h
        · exact List.mem_cons_self ..
    · rcases List.mem_cons.mp hn with rfl | hn
      · refine List.mem_cons_of_mem _ (l.top i ?_ hi)
        have ho := direct_owns hi
        by_cases hl : i < s.made.length
        · rw [hms, hm2, List.append_assoc] at ho
          have := h.owns_old hl ho; omega
        · by_cases hi' : i = s.made.length
          · subst hi'; exact (hno _ ho).elim
          · omega
      · exact List.mem_cons_of_mem _ (l.dir n hn i hi)
    · by_cases hi' : i = s.made.length
      · subst hi'; exact (hno _ hn).elim
      · rcases l.far i (by omega) n hn with h | ⟨h, _⟩ <;> omega
    · rw [fitEL_app]
      refine ⟨fitEL_mono (fun n hn => ?_) _ l.kids, fitEL_users _ fun z hz => ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; exact hn.symm
      · simp only [deferred, List.mem_map] at hz; obtain ⟨d, _, rfl⟩ := hz; exact ⟨_, rfl⟩
  · rcases hx with hx | rfl
    · exact h.vars.val x hx i a hi
    · simp at hi
  · rcases hx with hx | rfl
    · rcases hy with hy | rfl
      · exact h.vars.inj x y hx hy i j a hi hj
      · simp at hj
    · simp at hi
  · rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · exact h.vars.fn x y hx hy hxy
    · have := instEnv_ne hx; simp at hxy; omega
    · have := instEnv_ne hy; simp at hxy; omega
    · rfl

mutual
/-- The nodes that InstantiateFragment (sec-instantiatefragment) creates for one node of a template. -/
theorem instE_laid (e : Env) (p : Path) : ∀ (t : Tmpl) (s : St), SInv s → InstEnv s.made e →
    (∀ m, s.made[e.inst]? = some m → m.path.length < p.length) →
    Laid s.made (instE e p t s).2.made e.inst p.length (instE e p t s).1
  | .comp ps ss b, s, h, he, _ => by
    have c := comp_laid_of e p ps ss b s h fun e' s' h1 h2 h3 => instL_laid e' p b 0 s' h1 h2 h3
    have hlt := instEnv_ne he
    refine ⟨fun i hi n hn => .inl (c.owner i hi n hn), c.dir, fun i hi n hn => .inl (c.far i hi n hn), fun i hi hd => ?_,
      fitEL_mono (fun n hn => List.mem_append_left _ hn) _ c.kids⟩
    have := c.far i hi _ (direct_owns hd); omega
  | .el f ds, s, h, he, _ => by
    have hself : (s.made ++ [(⟨p, e, .el ds⟩ : Made)])[s.made.length]? = some ⟨p, e, .el ds⟩ := by simp
    have only : ∀ i, s.made.length ≤ i → i < (s.made ++ [(⟨p, e, .el ds⟩ : Made)]).length → i = s.made.length := by
      intro i h1 h2; simp at h2; omega
    simp only [instE, St.put]
    refine ⟨fun i hi n hn => ?_, fun n hn i hi => ?_, fun i hi n hn => ?_, fun i hi hd => ?_, fitEL_users _ (dirEffs_users _ e ds 0)⟩
    · simp only [List.mem_singleton] at hi; subst hi
      obtain ⟨m, h1, _, h3⟩ := owns_spec hn
      rw [hself] at h1; cases h1; exact .inr h3.symm
    · simp only [List.mem_singleton] at hn; subst hn
      obtain ⟨a, _, h1, _, h3, _⟩ := direct_spec hi
      rw [hself] at h1; cases h1; cases h3
    · have := only i hi (owns_lt hn); subst this
      obtain ⟨m, h1, _, h3⟩ := owns_spec hn
      refine .inr ⟨?_, fun m' hm' => ?_⟩
      · rw [hself] at h1; cases h1; exact h3.symm
      · rw [hself] at hm'; cases hm'; exact Nat.le_refl _
    · simp only [List.mem_singleton]; exact only i hi (owns_lt (direct_owns hd))
  | .iff i a b, s, h, he, hp => by
    have hlt := instEnv_ne he
    have wrap : ∀ (k : Nat) (fd : Bool) (y : Frag × St), Grown s y.2 → Laid s.made y.2.made e.inst (p.length + 1 + 1) y.1 →
        Laid s.made y.2.made e.inst p.length ⟨[], [.block ⟨i, e, p, a, b⟩ k [.mk k true false fd y.1.ns y.1.effs]]⟩ := by
      intro k fd y g l
      obtain ⟨ms, hms⟩ := g.made
      have hme : s.made[e.inst]? = some s.made[e.inst] := List.getElem?_eq_getElem hlt
      have hpl := hp _ hme
      rw [hms] at l ⊢
      refine ⟨by simp, by simp, fun j hj n hn => ?_, fun j hj hd => ?_, ?_⟩
      · refine (l.far j hj n hn).imp id fun ⟨h1, h2⟩ => ⟨h1, fun m hm => ?_⟩
        have := h2 m hm; omega
      · rw [(l.apart hme (by omega) hlt).2 j hj] at hd; cases hd
      · refine ⟨⟨⟨by simp, _, by rw [List.getElem?_append_left hlt]; exact hme, hpl⟩, ⟨fun j hj n hn => ?_, l.dir, ?_⟩, trivial⟩, trivial⟩
        · simpa using l.owner j hj n hn
        · simpa using l.kids
    have hp' : ∀ k m, s.made[e.inst]? = some m → m.path.length < (p ++ [k]).length := by
      intro k m hm; have := hp m hm; simp; omega
    simp only [instE]
    split
    · exact wrap _ _ _ (instL_spec e (p ++ [0]) a 0 s h he).2.1 (by
        have := instL_laid e (p ++ [0]) a 0 s h he (fun m hm => Nat.le_of_lt (hp' 0 m hm))
        rw [List.length_append] at this; exact this)
    · exact wrap _ _ _ (instL_spec e (p ++ [1]) b 0 s h he).2.1 (by
        have := instL_laid e (p ++ [1]) b 0 s h he (fun m hm => Nat.le_of_lt (hp' 1 m hm))
        rw [List.length_append] at this; exact this)

/-- The nodes that InstantiateFragment (sec-instantiatefragment) creates for a fragment. -/
theorem instL_laid (e : Env) (p : Path) : ∀ (ts : List Tmpl) (j : Nat) (s : St), SInv s → InstEnv s.made e →
    (∀ m, s.made[e.inst]? = some m → m.path.length ≤ p.length) →
    Laid s.made (instL e p j ts s).2.made e.inst (p.length + 1) (instL e p j ts s).1
  | [], j, s, h, _, _ => by
    simp only [instL]
    exact ⟨by simp, by simp, fun i hi n hn => by have := owns_lt hn; omega, fun i hi hd => by have := owns_lt (direct_owns hd); omega, trivial⟩
  | t :: ts, j, s, h, he, hp => by
    obtain ⟨a1, a2, l, _, a4⟩ := instE_spec e (p ++ [j]) t s h (.inr he)
    have he' : InstEnv (instE e (p ++ [j]) t s).2.made e := by
      obtain ⟨ms, hm⟩ := a2.made; rw [hm]; exact instEnv_append he
    have hlt := instEnv_ne he
    have x := instE_laid e (p ++ [j]) t s h he (fun m hm => by have := hp m hm; simp; omega)
    have b2 := (instL_spec e p ts (j + 1) _ a1 he').2.1
    obtain ⟨ms, hms⟩ := a2.made
    obtain ⟨ms', hms'⟩ := b2.made
    have y := instL_laid e p ts (j + 1) _ a1 he' (fun m hm => hp m (by
      rw [hms, List.getElem?_append_left hlt] at hm; exact hm))
    have hi := fun n => (a4.ids n).mp
    simp only [instL]
    rw [hms'] at y ⊢
    rw [hms] at x y hi ⊢
    rw [List.length_append, List.length_singleton] at x
    exact laid_append hlt x y hi

end

/-- The nodes that InstantiateComponent (sec-instantiatecomponent) creates. -/
theorem comp_laid (e : Env) (p : Path) (ps : List Nat) (ss : List Stmt) (b : List Tmpl) (s : St) (h : SInv s) :
    LaidComp s.made (instE e p (.comp ps ss b) s).2.made (instE e p (.comp ps ss b) s).1 :=
  comp_laid_of e p ps ss b s h fun e' s' h1 h2 h3 => instL_laid e' p b 0 s' h1 h2 h3

end SvelteRender.Pkg15Components08
