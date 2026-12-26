/-
  Annex D.7 (SvelteSSR), package 16-special-elements-07: creation and updates of instances.

  * `mkL_fresh`: a new instance has new nodes; `mkL_seen`: it shows what its template renders (`outL`);
  * `updL_upd`: the operations of an update turn what the document shows of the instances into what the updated instances
    record, at the same places; `updL_seen`: and that is what the template renders for the new values.
-/
import SvelteSSR.Pkg16SpecialElements07Doc
import SvelteRender.Pkg16SpecialElements06Make

namespace SvelteSSR.Pkg16SpecialElements07

/-! ## Members -/

theorem mem_idsL {x : Nat} : ∀ {is : List Inst}, x ∈ idsL is ↔ ∃ i ∈ is, x ∈ ids i
  | [] => by simp [idsL]
  | i :: is => by simp [idsL, mem_idsL (is := is)]

theorem mem_segsL {g : Seg} : ∀ {is : List Inst}, g ∈ segsL is ↔ ∃ i ∈ is, g ∈ segs i
  | [] => by simp [segsL]
  | i :: is => by simp [segsL, mem_segsL (is := is)]

theorem ids_uniq {x : Nat} : ∀ {is : List Inst}, (idsL is).Nodup → ∀ {i j : Inst}, i ∈ is → j ∈ is → x ∈ ids i → x ∈ ids j → i = j
  | [], _, _, _, h, _, _, _ => by cases h
  | a :: is, nd, i, j, hi, hj, xi, xj => by
    simp only [idsL] at nd
    obtain ⟨-, n2, d⟩ := List.nodup_append.1 nd
    rcases List.mem_cons.1 hi with e | h1 <;> rcases List.mem_cons.1 hj with f | h2
    · rw [e, f]
    · exact absurd rfl (d x (e ▸ xi) x (mem_idsL.2 ⟨j, h2, xj⟩))
    · exact absurd rfl (d x (f ▸ xj) x (mem_idsL.2 ⟨i, h1, xi⟩))
    · exact ids_uniq n2 h1 h2 xi xj

theorem nodup_mem {i : Inst} : ∀ {is : List Inst}, (idsL is).Nodup → i ∈ is → (ids i).Nodup
  | a :: is, nd, h => by
    simp only [idsL] at nd
    obtain ⟨n1, n2, -⟩ := List.nodup_append.1 nd
    rcases List.mem_cons.1 h with rfl | h
    · exact n1
    · exact nodup_mem n2 h

theorem segs_ids {i : Inst} (nd : (ids i).Nodup) {g : Seg} (hg : g ∈ segs i) {x : Nat} (hx : x ∈ idsF g.2) : x ∈ ids i := by
  have := (view_ok1 i nd).sgm (g := g) (by simpa [view, segsL] using hg) hx
  simpa [view, idsL] using this

theorem segs_key {i : Inst} (nd : (ids i).Nodup) {g : Seg} (hg : g ∈ segs i) : g.1 ∈ ids i :=
  segs_ids nd hg ((view_ok1 i nd).key g (by simpa [view, segsL] using hg))

theorem sgs_nodup {v : View} (h : v.OK) : (v.sgs.map (·.1)).Nodup := by
  have h1 := (List.nodup_append.1 (cnt_nodup h.cnt h.nd)).2.1
  have h2 := h.key
  generalize v.sgs = S at h1 h2
  induction S with
  | nil => exact List.nodup_nil
  | cons g S ih =>
    simp only [idsS, List.flatMap_cons] at h1
    obtain ⟨-, n2, d⟩ := List.nodup_append.1 h1
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun m => ?_, ih n2 fun f hf => h2 f (.tail _ hf)⟩
    obtain ⟨f, hf, e⟩ := List.mem_map.1 m
    exact d g.1 (h2 g (.head _)) g.1 (List.mem_flatMap.2 ⟨f, hf, e ▸ h2 f (.tail _ hf)⟩) rfl

theorem homs_appends (S : List Seg) (F : List DN) : homs (appends S) F = F :=
  homs_frame _ _ fun i h => by simp [touches, appends, List.flatMap_map, Op.touch] at h

theorem tails_appends : ∀ (S : List Seg), tails (appends S) = S.flatMap (·.2)
  | [] => rfl
  | g :: S => by
    have : appends (g :: S) = .append g.2 :: appends S := rfl
    simp only [this, tails, homs_appends, tails_appends S, List.flatMap_cons, Op.tail]

/-! ## New nodes -/

theorem numT_spec : ∀ (x : DN) (n : Nat), n < (numT n x).2 ∧ (idsT (numT n x).1).Nodup ∧
    (∀ i ∈ idsT (numT n x).1, n ≤ i ∧ i < (numT n x).2) ∧ er (numT n x).1 = er x := by
  intro x
  exact go x
where
  go : ∀ (x : DN) (n : Nat), n < (numT n x).2 ∧ (idsT (numT n x).1).Nodup ∧
    (∀ i ∈ idsT (numT n x).1, n ≤ i ∧ i < (numT n x).2) ∧ er (numT n x).1 = er x
  | .text _ _, n => by simp [numT, idsT, er]
  | .com _ _, n => by simp [numT, idsT, er]
  | .el _ t as cs, n => by
    obtain ⟨h1, h2, h3, h4⟩ := goL cs (n + 1)
    simp only [numT, idsT, er, h4, and_true]
    refine ⟨by omega, ?_, ?_⟩
    · rw [List.nodup_cons]; exact ⟨fun m => by have := h3 n m; omega, h2⟩
    · intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · omega
      · have := h3 i hi; omega
  goL : ∀ (F : List DN) (n : Nat), n ≤ (numF n F).2 ∧ (idsF (numF n F).1).Nodup ∧
    (∀ i ∈ idsF (numF n F).1, n ≤ i ∧ i < (numF n F).2) ∧ erL (numF n F).1 = erL F
  | [], n => by simp [numF, idsF]
  | x :: F, n => by
    obtain ⟨h1, h2, h3, h4⟩ := go x n
    obtain ⟨g1, g2, g3, g4⟩ := goL F (numT n x).2
    simp only [numF, idsF, erL, h4, g4, and_true]
    refine ⟨by omega, ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨h2, g2, fun a ha b hb e => by have := h3 a ha; have := g3 b hb; omega⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · have := h3 i hi; omega
      · have := g3 i hi; omega

theorem numF_spec (F : List DN) (n : Nat) : n ≤ (numF n F).2 ∧ (idsF (numF n F).1).Nodup ∧
    (∀ i ∈ idsF (numF n F).1, n ≤ i ∧ i < (numF n F).2) ∧ erL (numF n F).1 = erL F := numT_spec.goL F n

/-- The instances `r.1` are new: their identities are different, and from `n` to `r.2`. -/
def Fresh (r : List Inst × Nat) (n : Nat) : Prop :=
  n ≤ r.2 ∧ (idsL r.1).Nodup ∧ ∀ x ∈ idsL r.1, n ≤ x ∧ x < r.2

theorem Fresh.app {a b : List Inst × Nat} {n : Nat} (h1 : Fresh a n) (h2 : Fresh b a.2) : Fresh (a.1 ++ b.1, b.2) n := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  refine ⟨Nat.le_trans a1 b1, ?_, ?_⟩
  · simp only [idsL_append]; rw [List.nodup_append]
    exact ⟨a2, b2, fun x hx y hy e => by have := a3 x hx; have := b3 y hy; omega⟩
  · intro x hx
    simp only [idsL_append, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · have := a3 x hx; omega
    · have := b3 x hx; omega

/-- An instance around new instances, with new nodes of its own. -/
theorem Fresh.on {r : List Inst × Nat} {n m : Nat} {k : Kind} (h : Fresh r m) (hm : n ≤ m) (nd : k.ids.Nodup)
    (hk : ∀ x ∈ k.ids, n ≤ x ∧ x < m) : Fresh ([.mk k r.1], r.2) n := by
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨Nat.le_trans hm a1, ?_, ?_⟩
  · simp only [idsL, ids, List.append_nil]; rw [List.nodup_append]
    exact ⟨nd, a2, fun x hx y hy e => by have := hk x hx; have := a3 y hy; omega⟩
  · intro x hx
    simp only [idsL, ids, List.append_nil, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · have := hk x hx; omega
    · have := a3 x hx; omega

theorem Fresh.nil (n : Nat) : Fresh ([], n) n := ⟨Nat.le_refl _, List.nodup_nil, fun _ h => by cases h⟩

theorem mkTitles_ids (E : Env) : ∀ ns, idsL (mkTitles E ns) = []
  | [] => rfl
  | n :: ns => by cases n <;> simp [mkTitles, idsL, ids, Kind.ids, mkTitles_ids E ns]

theorem Fresh.titles {r : List Inst × Nat} {n : Nat} (h : Fresh r n) (E : Env) (ns : List Node) : Fresh (r.1 ++ mkTitles E ns, r.2) n := by
  unfold Fresh at h ⊢
  simpa [idsL_append, mkTitles_ids] using h

theorem mkKeys_fresh {f : Nat → Nat → List Inst × Nat} (hf : ∀ k n, Fresh (f k n) n) : ∀ (ks : List Nat) (n : Nat), Fresh (mkKeys f ks n) n
  | [], n => .nil n
  | k :: ks, n =>
    Fresh.app (a := ([.mk (.branch n k) (f k (n + 1)).1], (f k (n + 1)).2))
      ((hf k (n + 1)).on (k := .branch n k) (by omega) (by simp [Kind.ids]) (by simp [Kind.ids])) (mkKeys_fresh hf ks _)

mutual
theorem mkN_fresh (E : Env) : ∀ (x : Node) (n : Nat), Fresh (mkN E x n) n
  | .text p, n => by simp only [mkN]; exact (Fresh.nil (n + 2)).on (by omega) (by simp [Kind.ids]) (by simp [Kind.ids])
  | .el tag ats cs, n => by simp only [mkN]; exact (mkL_fresh E cs (n + 1)).on (by omega) (by simp [Kind.ids]) (by simp [Kind.ids])
  | .html e, n => by
    simp only [mkN]
    obtain ⟨h1, h2, h3, -⟩ := numF_spec (markF (E.html e)) (n + 2)
    refine ⟨by simp only; omega, ?_, ?_⟩
    · simp only [idsL, ids, Kind.ids, List.append_nil, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨by omega, fun m => by have := h3 _ m; omega⟩, fun m => by have := h3 _ m; omega, h2⟩
    · intro x hx
      simp only [idsL, ids, Kind.ids, List.append_nil, List.mem_cons] at hx ⊢
      rcases hx with rfl | rfl | hx
      · omega
      · omega
      · have := h3 x hx; omega
  | .title _, n => .nil n
  | .head _, n => .nil n
  | .glob g its, n => by simp only [mkN]; exact (Fresh.nil n).on (by omega) (by simp [Kind.ids]) (by simp [Kind.ids])
  | .block e body, n => by
    simp only [mkN]
    exact (mkKeys_fresh (fun k m => (mkL_fresh E (body k) m).titles E (body k)) (keys E e) (n + 2)).on
      (by omega) (by simp [Kind.ids]) (by simp [Kind.ids])
  | .comp h body, n => by
    simp only [mkN]
    exact ((mkH_fresh E h body (n + 2)).app (mkL_fresh E body _)).on (by omega) (by simp [Kind.ids]) (by simp [Kind.ids])
/-- New instances have new nodes. -/
theorem mkL_fresh (E : Env) : ∀ (xs : List Node) (n : Nat), Fresh (mkL E xs n) n
  | [], n => .nil n
  | x :: xs, n => by simp only [mkL]; exact (mkN_fresh E x n).app (mkL_fresh E xs _)
theorem mkH_fresh (E : Env) (h : Str) : ∀ (xs : List Node) (n : Nat), Fresh (mkH E h xs n) n
  | [], n => .nil n
  | .head content :: xs, n => by
    simp only [mkH]
    exact Fresh.app (a := ([.mk (.seg h n) _], _)) (((mkL_fresh E content (n + 1)).titles E content).on (by omega) (by simp [Kind.ids])
      (by simp [Kind.ids])) (mkH_fresh E h xs _)
  | .text _ :: xs, n | .el .. :: xs, n | .html _ :: xs, n | .title _ :: xs, n | .block .. :: xs, n | .comp .. :: xs, n
  | .glob .. :: xs, n => by simp only [mkH]; exact mkH_fresh E h xs n
end

/-! ## What instances show -/

/-- What an instance of the kind `k` shows, when `o` is what the instances in it show. -/
def Kind.show (k : Kind) (o : Out) : Out :=
  match k with
  | .text _ _ _ s => { o with here := [.comment tO, .text s] }
  | .el _ tag _ as => { o with here := [.element .html tag as [] o.here] }
  | .html _ _ _ f => { o with here := .comment hO :: erL f ++ [.comment hC] }
  | .title _ s _ => { o with here := [], titles := s :: o.titles }
  | .glob .. => { o with here := [] }
  | .block .. => o.between bO bC
  | .branch .. => o.branch
  | .comp .. => o.between cO cC
  | .seg h _ => o.asHead h

mutual
/-- What an instance shows: what its effects wrote last. -/
def seen : Inst → Out
  | .mk k cs => k.show (seenL cs)
/-- `seen` for a list. -/
def seenL : List Inst → Out
  | [] => {}
  | i :: is => (seen i).add (seenL is)
end

mutual
/-- What an instance has to show for the values of `E`: its expressions, evaluated now. -/
def want (E : Env) : Inst → Out
  | .mk k cs => match k with
    | .block _ _ e body => (outKeys (fun k => outF E (body k)) (keys E e)).between bO bC
    | k => (k.now E).show (wantL E cs)
/-- `want` for a list. -/
def wantL (E : Env) : List Inst → Out
  | [] => {}
  | i :: is => (want E i).add (wantL E is)
end

mutual
/-- The instances in a block are branches with different keys, each an instance of the body for its key. -/
def Good : Inst → Prop
  | .mk k cs => (match k with
    | .block _ _ _ body => (keysOf cs).Nodup ∧ ∀ b ∈ cs, ∃ a k ds, b = .mk (.branch a k) ds ∧ ∀ E, wantL E ds = outF E (body k)
    | _ => True) ∧ GoodL cs
/-- `Good` for a list. -/
def GoodL : List Inst → Prop
  | [] => True
  | i :: is => Good i ∧ GoodL is
end

theorem seenL_append : ∀ (a b : List Inst), seenL (a ++ b) = (seenL a).add (seenL b)
  | [], b => by simp [seenL, Out.nil_add]
  | x :: a, b => by simp [seenL, seenL_append a b, Out.add_assoc]

theorem wantL_append (E : Env) : ∀ (a b : List Inst), wantL E (a ++ b) = (wantL E a).add (wantL E b)
  | [], b => by simp [wantL, Out.nil_add]
  | x :: a, b => by simp [wantL, wantL_append E a b, Out.add_assoc]

theorem GoodL_append : ∀ {a b : List Inst}, GoodL (a ++ b) ↔ GoodL a ∧ GoodL b
  | [], b => by simp [GoodL]
  | x :: a, b => by simp [GoodL, GoodL_append (a := a), and_assoc]

theorem GoodL_mem : ∀ {is : List Inst}, GoodL is ↔ ∀ i ∈ is, Good i
  | [] => by simp [GoodL]
  | i :: is => by simp [GoodL, GoodL_mem (is := is)]

mutual
theorem seen_here1 : ∀ (i : Inst), (seen i).here = erL (shape i) ∧ (seen i).heads.map (fun h => h.2 ++ [.comment sC]) = (segs i).map fun g => erL g.2
  | .mk k cs => by
    obtain ⟨h1, h2⟩ := seen_here cs
    cases k <;> simp [seen, Kind.show, shape, Kind.wrap, segs, Kind.sgs, Out.between, Out.branch, Out.asHead, erL, er, erL_append, h1, h2]
/-- What instances show is what their nodes are. -/
theorem seen_here : ∀ (is : List Inst), (seenL is).here = erL (shapeL is) ∧
    (seenL is).heads.map (fun h => h.2 ++ [.comment sC]) = (segsL is).map fun g => erL g.2
  | [] => ⟨rfl, rfl⟩
  | i :: is => by
    obtain ⟨h1, h2⟩ := seen_here1 i
    obtain ⟨h3, h4⟩ := seen_here is
    simp [seenL, Out.add, shapeL, segsL, erL_append, h1, h2, h3, h4]
end

/-- The three facts about an instance `r` of a template that renders `out`: it shows this for the values of `E`, it has to
    show this for any values, and it is well formed. -/
def Is (E : Env) (r : List Inst) (out : Env → Out) : Prop := seenL r = out E ∧ (∀ E', wantL E' r = out E') ∧ GoodL r

theorem Is.app {E : Env} {a b : List Inst} {f g : Env → Out} (h1 : Is E a f) (h2 : Is E b g) : Is E (a ++ b) fun E => (f E).add (g E) :=
  ⟨by rw [seenL_append, h1.1, h2.1], fun E' => by rw [wantL_append, h1.2.1, h2.2.1], GoodL_append.2 ⟨h1.2.2, h2.2.2⟩⟩

theorem Is.nil (E : Env) : Is E [] fun _ => {} := ⟨rfl, fun _ => rfl, trivial⟩

theorem Is.titles (E : Env) : ∀ ns, Is E (mkTitles E ns) fun E => { titles := outTitles E ns }
  | [] => ⟨rfl, fun _ => rfl, trivial⟩
  | n :: ns => by
    obtain ⟨h1, h2, h3⟩ := Is.titles E ns
    cases n with
    | title p =>
      refine ⟨?_, fun E' => ?_, ?_⟩
      · simp [mkTitles, seenL, seen, Kind.show, Out.add, h1, outTitles]
      · simp [mkTitles, wantL, want, Kind.show, Kind.now, Out.add, h2, outTitles]
      · simp [mkTitles, GoodL, Good, h3]
    | _ => exact ⟨h1, h2, h3⟩

theorem Is.frag {E : Env} {r : List Inst} {ns : List Node} (h : Is E r fun E => outL E ns) : Is E (r ++ mkTitles E ns) fun E => outF E ns :=
  h.app (Is.titles E ns)

theorem Is.on {E : Env} {r : List Inst} {f : Env → Out} (h : Is E r f) {k : Kind} (g : Env → Out) (hk : ∀ o c e b, k ≠ .block o c e b)
    (h1 : k.show (f E) = g E) (h2 : ∀ E', (k.now E').show (f E') = g E') : Is E [.mk k r] g := by
  refine ⟨?_, fun E' => ?_, ?_⟩
  · simp only [seenL, seen, h.1, Out.add_nil, h1]
  · have : want E' (.mk k r) = (k.now E').show (wantL E' r) := by
      cases k <;> first | rfl | exact absurd rfl (hk _ _ _ _)
    simp only [wantL, this, h.2.1, Out.add_nil, h2]
  · have := h.2.2
    cases k <;> first | simpa [GoodL, Good] using this | exact absurd rfl (hk _ _ _ _)

/-- Branches with the keys `ks` that show `f` show the output of the block. -/
theorem seen_keys {f : Nat → Out} : ∀ (bs : List Inst), (∀ b ∈ bs, ∃ k, b.key = some k ∧ seen b = (f k).branch) → seenL bs = outKeys f (keysOf bs)
  | [], _ => rfl
  | b :: bs, h => by
    obtain ⟨k, h1, h2⟩ := h b (.head _)
    have : keysOf (b :: bs) = k :: keysOf bs := by simp [keysOf, h1]
    rw [this, seenL, outKeys, h2, seen_keys bs fun b hb => h b (.tail _ hb)]

/-- The branches that a block creates. -/
theorem mkKeys_is {E : Env} {body : Nat → List Node} {f : Nat → Nat → List Inst × Nat}
    (hf : ∀ k n, Is E (f k n).1 fun E => outF E (body k)) : ∀ (ks : List Nat) (n : Nat),
    keysOf (mkKeys f ks n).1 = ks ∧ ∀ b ∈ (mkKeys f ks n).1, ∃ a k ds, b = .mk (.branch a k) ds ∧ Is E ds fun E => outF E (body k)
  | [], n => ⟨rfl, fun _ h => by cases h⟩
  | k :: ks, n => by
    obtain ⟨h1, h2⟩ := mkKeys_is hf ks (f k (n + 1)).2
    refine ⟨by simp only [mkKeys, keysOf, List.filterMap_cons, Inst.key] at h1 ⊢; rw [h1], ?_⟩
    intro b hb
    simp only [mkKeys] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, _, _, rfl, hf k (n + 1)⟩
    · exact h2 b hb

/-- A block with these branches. -/
theorem Is.block {E : Env} {body : Nat → List Node} {e : Ex} {bs : List Inst} (o c : Nat) (hk : keysOf bs = keys E e) (hn : (keys E e).Nodup)
    (h : ∀ b ∈ bs, ∃ a k ds, b = .mk (.branch a k) ds ∧ Is E ds fun E => outF E (body k)) :
    Is E [.mk (.block o c e body) bs] fun E => outN E (.block e body) := by
  refine ⟨?_, fun E' => ?_, ?_⟩
  · have : seenL bs = outKeys (fun k => outF E (body k)) (keysOf bs) := seen_keys bs fun b hb => by
      obtain ⟨a, k, ds, rfl, h1, -⟩ := h b hb
      exact ⟨k, rfl, by simp only [seen, Kind.show, h1]⟩
    simp only [seenL, seen, Kind.show, this, hk, Out.add_nil]; rfl
  · simp only [wantL, want, Out.add_nil]; rfl
  · refine ⟨⟨⟨hk ▸ hn, fun b hb => ?_⟩, GoodL_mem.2 fun b hb => ?_⟩, trivial⟩ <;> obtain ⟨a, k, ds, rfl, -, h2, h3⟩ := h b hb
    · exact ⟨a, k, ds, rfl, h2⟩
    · exact ⟨trivial, h3⟩

theorem keys_nodup (E : Env) (e : Ex) : (keys E e).Nodup :=
  SvelteRender.Pkg16SpecialElements06.nodup_eraseDups _ _ (Nat.le_refl _)

mutual
theorem mkN_is (E : Env) : ∀ (x : Node) (n : Nat), Is E (mkN E x n).1 fun E => outN E x
  | .text p, n => (Is.nil E).on _ (by simp) rfl fun _ => rfl
  | .el tag ats cs, n => (mkL_is E cs (n + 1)).on _ (by simp) rfl fun _ => rfl
  | .html e, n => (Is.nil E).on _ (by simp)
      (by simp only [Kind.show, (numF_spec _ _).2.2.2]; rfl) fun _ => rfl
  | .title _, n => ⟨rfl, fun _ => rfl, trivial⟩
  | .head _, n => ⟨rfl, fun _ => rfl, trivial⟩
  | .glob g its, n => (Is.nil E).on _ (by simp) rfl fun _ => rfl
  | .block e body, n =>
    have h := mkKeys_is (fun k m => (mkL_is E (body k) m).frag) (keys E e) (n + 2)
    Is.block _ _ h.1 (keys_nodup E e) h.2
  | .comp h body, n => ((mkH_is E h body (n + 2)).app (mkL_is E body _)).on _ (by simp) rfl fun _ => rfl
/-- **A new instance shows what its template renders.** -/
theorem mkL_is (E : Env) : ∀ (xs : List Node) (n : Nat), Is E (mkL E xs n).1 fun E => outL E xs
  | [], _ => ⟨rfl, fun _ => rfl, trivial⟩
  | x :: xs, n => (mkN_is E x n).app (mkL_is E xs _)
theorem mkH_is (E : Env) (h : Str) : ∀ (xs : List Node) (n : Nat), Is E (mkH E h xs n).1 fun E => outH E h xs
  | [], n => ⟨rfl, fun _ => rfl, trivial⟩
  | .head content :: xs, n =>
    Is.app (a := [.mk (.seg h n) _]) (f := fun E => (outF E content).asHead h)
      ((mkL_is E content (n + 1)).frag.on _ (by simp) rfl fun _ => rfl) (mkH_is E h xs _)
  | .text _ :: xs, n | .el .. :: xs, n | .html _ :: xs, n | .title _ :: xs, n | .block .. :: xs, n | .comp .. :: xs, n
  | .glob .. :: xs, n => mkH_is E h xs n
end

/-! ## The effects of one instance -/

mutual
theorem same_er : ∀ (x y : DN), same x y = true → er x = er y
  | .text _ _, .text _ _, h => by simpa [same, er] using h
  | .com _ _, .com _ _, h => by simpa [same, er] using h
  | .el _ _ _ cs, .el _ _ _ cs', h => by
    simp only [same, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [er, h.1.1, h.1.2, sameL_er cs cs' h.2]
  | .text _ _, .com _ _, h | .text _ _, .el .., h | .com _ _, .text _ _, h | .com _ _, .el .., h | .el .., .text _ _, h
  | .el .., .com _ _, h => by simp [same] at h
theorem sameL_er : ∀ (x y : List DN), sameL x y = true → erL x = erL y
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameL] at h
  | _ :: _, [], h => by simp [sameL] at h
  | x :: xs, y :: ys, h => by
    simp only [sameL, Bool.and_eq_true] at h
    simp only [erL, same_er x y h.1, sameL_er xs ys h.2]
end

/-- An instance whose own effects run: the operations name its own nodes and new ones, and append nothing. -/
theorem Upd.own_ {k k' : Kind} {v : View} {n n' : Nat} {ops : List Op} (hv : v.OK) (nd : (k.ids ++ v.ids).Nodup) (lt : ∀ x ∈ k.ids ++ v.ids, x < n)
    (le : n ≤ n') (hk : ∀ ds, k.sgs ds = []) (hk' : ∀ ds, k'.sgs ds = []) (n2 : k'.ids.Nodup)
    (own : ∀ x ∈ k'.ids, x ∈ k.ids ∨ (n ≤ x ∧ x < n')) (tch : ∀ x ∈ touches ops, x ∈ k.ids)
    (shp : homs ops (k.wrap v.shp) = k'.wrap v.shp) (tl : tails ops = []) : Upd (k.on v) n (k'.on v) ops n' := by
  obtain ⟨-, n1, d⟩ := List.nodup_append.1 nd
  have nin : ∀ x ∈ k'.ids, x ∉ v.ids := fun x hx m => by
    rcases own x hx with h | h
    · exact d x h x m rfl
    · have := lt x (by simp [m]); omega
  have ok : (k'.on v).OK := ok_on hv (by rw [List.nodup_append]; exact ⟨n2, n1, fun x hx y hy e => nin x hx (e ▸ hy)⟩)
  refine ⟨le, ok, ?_, ?_, shp, ?_, [], List.nodup_nil, by simp, tl, ?_⟩
  · intro x hx
    simp only [Kind.on, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · rcases own x hx with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · exact .inl (.inr hx)
  · intro x hx; exact .inl (by simp [Kind.on, tch x hx])
  · intro g hg
    simp only [Kind.on, hk, List.nil_append] at hg
    have := ok.look (g := g) (by simp only [Kind.on, hk', List.nil_append]; exact hg)
    rw [this]
    exact homs_frame _ _ fun i hi m => d i (tch i hi) i (hv.sgm hg m) rfl
  · intro g hg
    simp only [Kind.on, hk, hk', List.nil_append] at hg ⊢
    exact .inr (List.mem_map_of_mem hg)

theorem kind_upd (E : Env) (n : Nat) (k : Kind) {v : View} (hk : ∀ o c e b, k ≠ .block o c e b) (hv : v.OK) (nd : (k.ids ++ v.ids).Nodup)
    (lt : ∀ x ∈ k.ids ++ v.ids, x < n) : Upd (k.on v) n ((k.upd E n).1.on v) (k.upd E n).2.1 (k.upd E n).2.2 := by
  have nk := (List.nodup_append.1 nd).1
  have rf : Upd (k.on v) n (k.on v) [] n := .refl (ok_on hv nd)
  cases k with
  | block => exact absurd rfl (hk _ _ _ _)
  | title | glob => exact rf
  | branch | comp | seg => exact rf
  | text o i p s =>
    simp only [Kind.upd]
    split
    · rename_i h; rw [← h]; exact rf
    · simp only [Kind.ids, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at nk
      refine .own_ hv nd lt (Nat.le_refl _) (fun _ => rfl) (fun _ => rfl) (by simp [Kind.ids, nk]) (fun x hx => .inl hx)
        (by simp [touches, Op.touch, Kind.ids]) ?_ rfl
      simp [homs, homF, homT, Kind.wrap, Op.at_, Op.data]
  | el i tag ats as =>
    simp only [Kind.upd]
    split
    · rename_i h; rw [← h]; exact rf
    · refine .own_ hv nd lt (Nat.le_refl _) (fun _ => rfl) (fun _ => rfl) (by simp [Kind.ids]) (fun x hx => .inl hx)
        (by simp [touches, Op.touch, Kind.ids]) ?_ rfl
      have hi : i ∉ idsF v.shp := fun m => (List.nodup_append.1 nd).2.2 i (by simp [Kind.ids]) i (hv.shp m) rfl
      simp only [homs, List.foldl_cons, List.foldl_nil, homF, homT, Kind.wrap, Op.at_, Op.ats, ite_true, List.append_nil]
      rw [homF_frame _ _ (by simpa [Op.touch] using hi)]
  | html o c e f =>
    simp only [Kind.upd]
    split
    · exact rf
    · obtain ⟨h1, h2, h3, -⟩ := numF_spec (markF (E.html e)) n
      generalize numF n (markF (E.html e)) = r at h1 h2 h3
      simp only [Kind.ids, List.nodup_cons, List.mem_cons, not_or] at nk
      have lo := lt o (by simp [Kind.ids]); have lc := lt c (by simp [Kind.ids])
      refine .own_ hv nd lt h1 (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_ rfl
      · simp only [Kind.ids, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨nk.1.1, fun m => by have := h3 _ m; omega⟩, fun m => by have := h3 _ m; omega, h2⟩
      · intro x hx
        simp only [Kind.ids, List.mem_cons] at hx ⊢
        rcases hx with h | h | h
        · exact .inl (.inl h)
        · exact .inl (.inr (.inl h))
        · exact .inr (h3 x h)
      · intro x hx
        simp only [touches, List.flatMap_cons, List.flatMap_nil, Op.touch, List.append_nil, List.mem_append, List.mem_singleton] at hx
        simp only [Kind.ids, List.mem_cons]
        rcases hx with h | h
        · exact .inr (.inr h)
        · exact .inr (.inl h)
      · have d1 : homF (.del (idsF f)) f = [] := homF_del _ _ fun _ h => h
        simp [homs, Kind.wrap, homF, homF_append, d1, homT, Op.at_, nk.1.2, nk.2.1, nk.1.1]

/-! ## The effect of a block -/

theorem mem_pick {ks : List Nat} {L : List Inst} {b : Inst} (h : b ∈ pick ks L) : b ∈ L ∧ ∃ k ∈ ks, b.key = some k := by
  simp only [pick, List.mem_flatMap, Option.mem_toList] at h
  obtain ⟨k, hk, h⟩ := h
  exact ⟨List.mem_of_find?_eq_some h, k, hk, by simpa using List.find?_some h⟩

theorem key_uniq : ∀ {L : List Inst}, (keysOf L).Nodup → ∀ {a b : Inst} {k : Nat}, a ∈ L → b ∈ L → a.key = some k → b.key = some k → a = b
  | [], _, _, _, _, h, _, _, _ => by cases h
  | x :: L, nd, a, b, k, ha, hb, ka, kb => by
    have hm : ∀ {y : Inst}, y ∈ L → y.key = some k → k ∈ keysOf L := fun hy e => List.mem_filterMap.2 ⟨_, hy, e⟩
    have hx : ∀ {y : Inst}, x.key = some k → y ∈ L → y.key = some k → False := fun e hy e' => by
      have : keysOf (x :: L) = k :: keysOf L := by simp [keysOf, e]
      rw [this, List.nodup_cons] at nd
      exact nd.1 (hm hy e')
    have nd' : (keysOf L).Nodup := by
      cases e : x.key with
      | none => have : keysOf (x :: L) = keysOf L := by simp [keysOf, e]
                rwa [this] at nd
      | some j => have : keysOf (x :: L) = j :: keysOf L := by simp [keysOf, e]
                  rw [this, List.nodup_cons] at nd; exact nd.2
    rcases List.mem_cons.1 ha with e | h1 <;> rcases List.mem_cons.1 hb with f | h2
    · rw [e, f]
    · exact (hx (e ▸ ka) h2 kb).elim
    · exact (hx (f ▸ kb) h1 ka).elim
    · exact key_uniq nd' h1 h2 ka kb

theorem find_key {L : List Inst} (nd : (keysOf L).Nodup) {b : Inst} {k : Nat} (hb : b ∈ L) (e : b.key = some k) :
    L.find? (fun b => b.key = some k) = some b := by
  cases h : L.find? (fun b => b.key = some k) with
  | none => have := List.find?_eq_none.1 h b hb; simp [e] at this
  | some a => rw [key_uniq nd (List.mem_of_find?_eq_some h) hb (by simpa using List.find?_some h) e]

theorem pick_mem {ks : List Nat} {L : List Inst} (nd : (keysOf L).Nodup) {b : Inst} {k : Nat} (hb : b ∈ L) (e : b.key = some k) (hk : k ∈ ks) :
    b ∈ pick ks L := by
  simp only [pick, List.mem_flatMap, Option.mem_toList]
  exact ⟨k, hk, find_key nd hb e⟩

theorem pick_keys {L : List Inst} : ∀ {ks : List Nat}, (∀ k ∈ ks, k ∈ keysOf L) → keysOf (pick ks L) = ks
  | [], _ => rfl
  | k :: ks, h => by
    obtain ⟨b, hb, e⟩ := List.mem_filterMap.1 (h k (.head _))
    have ih := pick_keys (L := L) fun j hj => h j (.tail _ hj)
    cases hf : L.find? (fun b => b.key = some k) with
    | none => have := List.find?_eq_none.1 hf b hb; simp [e] at this
    | some a =>
      have ha : a.key = some k := by simpa using List.find?_some hf
      simp only [pick, keysOf, List.flatMap_cons, hf, Option.toList_some, List.cons_append, List.nil_append, List.filterMap_cons, ha] at ih ⊢
      rw [ih]

theorem pick_nodup {L : List Inst} (nd : (idsL L).Nodup) : ∀ {ks : List Nat}, ks.Nodup → (idsL (pick ks L)).Nodup
  | [], _ => List.nodup_nil
  | k :: ks, h => by
    rw [List.nodup_cons] at h
    have ih := pick_nodup nd h.2
    have e : pick (k :: ks) L = (L.find? fun b => b.key = some k).toList ++ pick ks L := by simp [pick]
    rw [e, idsL_append, List.nodup_append]
    refine ⟨?_, ih, ?_⟩
    · cases hf : L.find? fun b => b.key = some k with
      | none => exact List.nodup_nil
      | some a => simpa [idsL] using nodup_mem nd (List.mem_of_find?_eq_some hf)
    · intro x hx y hy e'
      subst e'
      cases hf : L.find? fun b => b.key = some k with
      | none => rw [hf] at hx; cases hx
      | some a =>
        rw [hf] at hx
        have hx : x ∈ ids a := by simpa [idsL] using hx
        obtain ⟨b, hb, hxb⟩ := mem_idsL.1 hy
        obtain ⟨h1, j, hj, h2⟩ := mem_pick hb
        have ha : a.key = some k := by simpa using List.find?_some hf
        have := ids_uniq nd (List.mem_of_find?_eq_some hf) h1 hx hxb
        rw [← this, ha] at h2
        cases h2; exact h.1 hj

theorem keysOf_append (a b : List Inst) : keysOf (a ++ b) = keysOf a ++ keysOf b := by simp [keysOf]

/-- The branches that are there after the effect of a block. -/
theorem place_mem {E : Env} {c : Nat} {body : Nat → List Node} {ks : List Nat} {bs : List Inst} {n : Nat}
    (nd : (keysOf bs).Nodup) (hks : ks.Nodup) :
    (keysOf (bs ++ (mkKeys (fun k => mkF E (body k)) (ks.filter fun k => !decide (k ∈ keysOf bs)) n).1)).Nodup ∧
    keysOf (place E c body ks bs n).1 = ks ∧
    ∀ b ∈ (place E c body ks bs n).1, (b ∈ bs ∧ ∃ k ∈ ks, b.key = some k) ∨
      ∃ a k ds, b = .mk (.branch a k) ds ∧ Is E ds fun E => outF E (body k) := by
  have hm := mkKeys_is (E := E) (body := body) (f := fun k => mkF E (body k)) (fun k m => (mkL_is E (body k) m).frag)
    (ks.filter fun k => !decide (k ∈ keysOf bs)) n
  have h1 : (keysOf (bs ++ (mkKeys (fun k => mkF E (body k)) (ks.filter fun k => !decide (k ∈ keysOf bs)) n).1)).Nodup := by
    rw [keysOf_append, hm.1, List.nodup_append]
    exact ⟨nd, hks.filter _, fun a ha b hb e => by
      have := (List.mem_filter.1 hb).2
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
      exact this (e ▸ ha)⟩
  refine ⟨h1, pick_keys fun k hk => ?_, fun b hb => ?_⟩
  · rw [keysOf_append, hm.1, List.mem_append]
    by_cases h : k ∈ keysOf bs
    · exact .inl h
    · exact .inr (List.mem_filter.2 ⟨hk, by simp [h]⟩)
  · obtain ⟨h2, h3⟩ := mem_pick hb
    rcases List.mem_append.1 h2 with h2 | h2
    · exact .inl ⟨h2, h3⟩
    · exact .inr (hm.2 b h2)

/-- **The effect of a block** destroys, creates and moves its branches, and touches nothing else. -/
theorem place_upd {E : Env} {o c : Nat} {e : Ex} {body : Nat → List Node} {ks : List Nat} {bs : List Inst} {n : Nat}
    (hb : ∀ b ∈ bs, ∃ k, b.key = some k) (hkb : (keysOf bs).Nodup) (hks : ks.Nodup)
    (nd : ((Kind.block o c e body).ids ++ idsL bs).Nodup) (lt : ∀ x ∈ (Kind.block o c e body).ids ++ idsL bs, x < n) :
    Upd ((Kind.block o c e body).on (view bs)) n ((Kind.block o c e body).on (view (place E c body ks bs n).1)) (place E c body ks bs n).2.1
      (place E c body ks bs n).2.2 := by
  obtain ⟨hkL, -, -⟩ := place_mem (E := E) (c := c) (body := body) (n := n) hkb hks
  have hmf : Fresh (mkKeys (fun k => mkF E (body k)) (ks.filter fun k => !decide (k ∈ keysOf bs)) n) n :=
    mkKeys_fresh (fun k m => (mkL_fresh E (body k) m).titles E (body k)) _ n
  have hmk := mkKeys_is (E := E) (body := body) (f := fun k => mkF E (body k)) (fun k m => (mkL_is E (body k) m).frag)
    (ks.filter fun k => !decide (k ∈ keysOf bs)) n
  simp only [place]
  generalize mkKeys (fun k => mkF E (body k)) (ks.filter fun k => !decide (k ∈ keysOf bs)) n = m at hkL hmf hmk
  obtain ⟨f1, f2, f3⟩ := hmf
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 nd
  have hoc : o ≠ c := by simpa [Kind.ids] using n1
  have ho : o ∉ idsL bs := fun h => n3 o (by simp [Kind.ids]) o h rfl
  have hc : c ∉ idsL bs := fun h => n3 c (by simp [Kind.ids]) c h rfl
  have lo : o < n := lt o (by simp [Kind.ids])
  have lc : c < n := lt c (by simp [Kind.ids])
  have lb : ∀ x ∈ idsL bs, x < n := fun x hx => lt x (by simp [hx])
  have ndL : (idsL (bs ++ m.1)).Nodup := by
    rw [idsL_append, List.nodup_append]
    exact ⟨n2, f2, fun a ha b hb e => by have := lb a ha; have := f3 b hb; omega⟩
  have okb := view_ok bs n2
  have ndA := pick_nodup ndL hks
  have okA := view_ok _ ndA
  have sub : ∀ x ∈ idsL (pick ks (bs ++ m.1)), x ∈ idsL bs ∨ (n ≤ x ∧ x < m.2) := by
    intro x hx
    obtain ⟨b, h1, h2⟩ := mem_idsL.1 hx
    rcases List.mem_append.1 (mem_pick h1).1 with h3 | h3
    · exact .inl (mem_idsL.2 ⟨b, h3, h2⟩)
    · exact .inr (f3 x (mem_idsL.2 ⟨b, h3, h2⟩))
  have hoA : o ∉ idsL (pick ks (bs ++ m.1)) := fun h => by
    rcases sub o h with h | h
    · exact ho h
    · omega
  have hcA : c ∉ idsL (pick ks (bs ++ m.1)) := fun h => by
    rcases sub c h with h | h
    · exact hc h
    · omega
  have ok' : ((Kind.block o c e body).on (view (pick ks (bs ++ m.1)))).OK := by
    refine ok_on okA ?_
    rw [List.nodup_append]
    refine ⟨n1, ndA, fun x hx y hy e => ?_⟩
    subst e
    simp only [Kind.ids, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hoA hy
    · exact hcA hy
  generalize hX : idsF (shapeL bs) ++ (segsL (bs.filter fun b => !decide (b.key ∈ ks.map some))).flatMap (fun g => idsF g.2) = X
  have segin : ∀ {b : Inst}, b ∈ bs → ∀ {g : Seg}, g ∈ segs b → ∀ x ∈ idsF g.2, x ∈ ids b := fun hb g hg x hx => segs_ids (nodup_mem n2 hb) hg hx
  have hXs : ∀ x ∈ X, x ∈ idsL bs := by
    intro x hx
    rw [← hX, List.mem_append] at hx
    rcases hx with hx | hx
    · exact okb.shp hx
    · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨b, hb, hg⟩ := mem_segsL.1 hg
      have hb := (List.mem_filter.1 hb).1
      exact mem_idsL.2 ⟨b, hb, segin hb hg x hx⟩
  have oX : o ∉ X := fun h => ho (hXs o h)
  have cX : c ∉ X := fun h => hc (hXs c h)
  have hh : ∀ F, homs (.del X :: .before c (shapeL (pick ks (bs ++ m.1))) :: appends (segsL m.1)) F =
      homF (.before c (shapeL (pick ks (bs ++ m.1)))) (homF (.del X) F) := fun F => by simp only [homs_cons, homs_appends]
  refine ⟨f1, ok', ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Kind.on, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact .inl (.inl hx)
    · rcases sub x hx with h | h
      · exact .inl (.inr h)
      · exact .inr h
  · intro x hx
    have ha : touches (appends (segsL m.1)) = [] := by simp [touches, appends, List.flatMap_map, Op.touch]
    simp only [touches, List.flatMap_cons, Op.touch, List.mem_append, List.mem_singleton] at hx ha
    rw [ha] at hx
    simp only [Kind.on, List.mem_append, Kind.ids, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with hx | hx
    · exact .inl (.inr (hXs x hx))
    · exact .inl (.inl (.inr hx))
  · rw [hh]
    have d1 : homF (.del X) (shapeL bs) = [] := homF_del _ _ fun i hi => by rw [← hX]; exact List.mem_append_left _ hi
    simp [Kind.on, Kind.wrap, view, homF, homT, homF_append, Op.at_, d1, oX, cX, hoc]
  · intro g hg
    have hg : g ∈ segsL bs := by simpa [Kind.on, Kind.sgs, view] using hg
    have e1 : look ((Kind.block o c e body).on (view (pick ks (bs ++ m.1)))).sgs g.1 = look (segsL (pick ks (bs ++ m.1))) g.1 := by
      simp [Kind.on, Kind.sgs, view]
    rw [hh, e1]
    obtain ⟨b, hbb, hgb⟩ := mem_segsL.1 hg
    obtain ⟨k, hk⟩ := hb b hbb
    by_cases hkk : k ∈ ks
    · have hp : b ∈ pick ks (bs ++ m.1) := pick_mem hkL (List.mem_append_left _ hbb) hk hkk
      rw [show look (segsL (pick ks (bs ++ m.1))) g.1 = g.2 from okA.look (g := g) (mem_segsL.2 ⟨b, hp, hgb⟩)]
      have h1 : ∀ i ∈ X, i ∉ idsF g.2 := by
        intro i hi m'
        rw [← hX, List.mem_append] at hi
        rcases hi with hi | hi
        · exact okb.sep (g := g) hg m' hi
        · obtain ⟨g2, hg2, hx⟩ := List.mem_flatMap.1 hi
          obtain ⟨b2, hb2, hg2⟩ := mem_segsL.1 hg2
          obtain ⟨hb2, hd⟩ := List.mem_filter.1 hb2
          have := ids_uniq n2 hbb hb2 (segin hbb hgb i m') (segin hb2 hg2 i hx)
          subst this
          simp [hk, hkk] at hd
      rw [homF_frame (.del X) g.2 h1, homF_frame]
      intro i hi m'
      rw [List.mem_singleton.1 hi] at m'
      exact hc (mem_idsL.2 ⟨b, hbb, segin hbb hgb c m'⟩)
    · have d1 : homF (.del X) g.2 = [] := homF_del _ _ fun i hi => by
        rw [← hX]
        refine List.mem_append_right _ (List.mem_flatMap.2 ⟨g, mem_segsL.2 ⟨b, List.mem_filter.2 ⟨hbb, ?_⟩, hgb⟩, hi⟩)
        simp [hk, hkk]
      rw [d1, look_none]
      · rfl
      · intro m'
        obtain ⟨g', hg', e'⟩ := List.mem_map.1 m'
        obtain ⟨b', hb', hg'⟩ := mem_segsL.1 hg'
        obtain ⟨h1, j, hj, h2⟩ := mem_pick hb'
        have h3 : g'.1 ∈ ids b' := segs_key (nodup_mem ndL h1) hg'
        have := ids_uniq ndL h1 (List.mem_append_left _ hbb) h3 (e' ▸ segs_key (nodup_mem n2 hbb) hgb)
        rw [this, hk] at h2
        cases h2; exact hkk hj
  · have okm := view_ok m.1 f2
    refine ⟨(segsL m.1).map (·.1), sgs_nodup okm, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
      exact f3 _ (okm.sgk (g := g) hg)
    · have t1 : ∀ l F, tails (.del X :: .before c F :: l) = tails l := fun l F => by simp [tails, Op.tail, homs_nil]
      rw [t1, tails_appends, List.flatMap_map, List.flatMap_def, List.flatMap_def]
      congr 1
      refine List.map_congr_left fun g hg => ?_
      have e1 : look ((Kind.block o c e body).on (view (pick ks (bs ++ m.1)))).sgs g.1 = look (segsL (pick ks (bs ++ m.1))) g.1 := by
        simp [Kind.on, Kind.sgs, view]
      obtain ⟨b, hbb, hgb⟩ := mem_segsL.1 hg
      obtain ⟨a, k, ds, hbe, -⟩ := hmk.2 b hbb
      have hbk : b.key = some k := by rw [hbe]; rfl
      have hkk : k ∈ ks := by
        have : k ∈ keysOf m.1 := List.mem_filterMap.2 ⟨b, hbb, hbk⟩
        rw [hmk.1] at this; exact (List.mem_filter.1 this).1
      rw [e1]
      exact (okA.look (g := g) (mem_segsL.2 ⟨b, pick_mem hkL (List.mem_append_right _ hbb) hbk hkk, hgb⟩)).symm
    · intro g hg
      have hg : g ∈ segsL (pick ks (bs ++ m.1)) := by simpa [Kind.on, Kind.sgs, view] using hg
      obtain ⟨b, hbb, hgb⟩ := mem_segsL.1 hg
      rcases List.mem_append.1 (mem_pick hbb).1 with h | h
      · refine .inr ?_
        have : (Kind.block o c e body).sgs (view bs).shp ++ (view bs).sgs = segsL bs := by simp [Kind.sgs, view]
        simp only [Kind.on, this]
        exact List.mem_map_of_mem (mem_segsL.2 ⟨b, h, hgb⟩)
      · exact .inl (List.mem_map_of_mem (mem_segsL.2 ⟨b, h, hgb⟩))

/-! ## Updates -/

theorem view_nil_add (v : View) : (view []).add v = v := by simp [view, idsL, shapeL, segsL, View.add]

theorem add_view_nil (v : View) : v.add (view []) = v := by simp [view, idsL, shapeL, segsL, View.add]

theorem nil_ok : (view []).OK := view_ok [] List.nodup_nil

/-- Two updates, one after the other, of two parts that are side by side. -/
theorem Upd.pair {v1 v2 w1 w2 : View} {n m l : Nat} {o1 o2 : List Op} (h1 : Upd v1 n w1 o1 m) (h2 : Upd v2 m w2 o2 l) (k1 : v1.OK) (k2 : v2.OK)
    (nd : (v1.ids ++ v2.ids).Nodup) (lt : ∀ x ∈ v1.ids ++ v2.ids, x < n) : Upd (v1.add v2) n (w1.add w2) (o1 ++ o2) l := by
  have s1 := h1.frame (A := view []) (B := v2) nil_ok k2 k1 (by simpa [view, idsL] using nd) (by simpa [view, idsL] using lt)
  rw [view_nil_add, view_nil_add] at s1
  obtain ⟨-, -, d⟩ := List.nodup_append.1 nd
  have le := h1.le
  have nd2 : (w1.ids ++ v2.ids).Nodup := s1.ok.nd
  have lt2 : ∀ x ∈ w1.ids ++ v2.ids, x < m := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases h1.own x hx with h | h
      · have := lt x (by simp [h]); omega
      · exact h.2
    · have := lt x (by simp [hx]); omega
  have s2 := h2.frame (A := w1) (B := view []) h1.ok nil_ok k2 (by simpa [view, idsL] using nd2) (by simpa [view, idsL] using lt2)
  rw [add_view_nil, add_view_nil] at s2
  exact Upd.trans lt (ok_add k1 k2 fun x hx m => d x hx x m rfl) s1 s2

theorem Upd.cons {i i' : Inst} {is is' : List Inst} {n m l : Nat} {o1 o2 : List Op} (h1 : Upd (view [i]) n (view [i']) o1 m)
    (h2 : Upd (view is) m (view is') o2 l) (nd : (idsL (i :: is)).Nodup) (lt : ∀ x ∈ idsL (i :: is), x < n) :
    Upd (view (i :: is)) n (view (i' :: is')) (o1 ++ o2) l := by
  have nd := nd
  simp only [idsL] at nd lt
  obtain ⟨n1, n2, -⟩ := List.nodup_append.1 nd
  have := Upd.pair h1 h2 (view_ok1 i n1) (view_ok is n2) (by simpa [view, idsL] using nd) (by simpa [view, idsL] using lt)
  rwa [← view_append, ← view_append] at this

/-- What an update of an instance `i` for the values of `E` gives: it shows what `i` has to show; what the result has to show is the
    same as before for any values; and it is well formed. -/
def New (E : Env) (i i' : Inst) : Prop := seen i' = want E i ∧ (∀ E', want E' i' = want E' i) ∧ Good i' ∧ i'.key = i.key

theorem upd_kind (E : Env) (n : Nat) {k : Kind} (cs : List Inst) (hk : ∀ o c e b, k ≠ .block o c e b) :
    updI E (.mk k cs) n = (.mk (k.upd E (updL E cs n).2.2).1 (updL E cs n).1, (updL E cs n).2.1 ++ (k.upd E (updL E cs n).2.2).2.1,
      (k.upd E (updL E cs n).2.2).2.2) := by
  cases k <;> first | rfl | exact absurd rfl (hk _ _ _ _)

theorem want_kind (E : Env) {k : Kind} (cs : List Inst) (hk : ∀ o c e b, k ≠ .block o c e b) : want E (.mk k cs) = (k.now E).show (wantL E cs) := by
  cases k <;> first | rfl | exact absurd rfl (hk _ _ _ _)

theorem kind_now (E : Env) (n : Nat) (k : Kind) (hk : ∀ o c e b, k ≠ .block o c e b) (o : Out) :
    (k.upd E n).1.show o = (k.now E).show o ∧ (∀ E', ((k.upd E n).1.now E').show o = (k.now E').show o) ∧
      (∀ o c e b, (k.upd E n).1 ≠ .block o c e b) ∧ ∀ cs cs', (Inst.mk (k.upd E n).1 cs).key = (Inst.mk k cs').key := by
  cases k with
  | block => exact absurd rfl (hk _ _ _ _)
  | html o c e f =>
    simp only [Kind.upd]
    split
    · rename_i h; exact ⟨by simp only [Kind.show, Kind.now, sameL_er _ _ h], fun _ => rfl, by simp, fun _ _ => rfl⟩
    · exact ⟨by simp only [Kind.show, Kind.now, (numF_spec _ _).2.2.2], fun _ => rfl, by simp, fun _ _ => rfl⟩
  | _ => exact ⟨rfl, fun _ => rfl, by simp [Kind.upd, Kind.now], fun _ _ => rfl⟩

theorem Good_kind {k : Kind} {cs : List Inst} (hk : ∀ o c e b, k ≠ .block o c e b) : Good (.mk k cs) ↔ GoodL cs := by
  cases k <;> first | exact absurd rfl (hk _ _ _ _) | simp [Good]

theorem Out.branch_inj {a b : Out} (h : a.branch = b.branch) : a = b := by
  cases a; cases b; simpa [Out.branch] using h

/-- A branch of a block after an update of the branch. -/
theorem New.branch {E : Env} {a k : Nat} {ds : List Inst} {body : Nat → List Node} {m : Nat} (h : New E (.mk (.branch a k) ds) (updI E (.mk (.branch a k) ds) m).1)
    (hw : ∀ E, wantL E ds = outF E (body k)) :
    ∃ ds', (updI E (.mk (.branch a k) ds) m).1 = .mk (.branch a k) ds' ∧ Is E ds' fun E => outF E (body k) := by
  have e : (updI E (.mk (.branch a k) ds) m).1 = .mk (.branch a k) (updL E ds m).1 := rfl
  rw [e] at h ⊢
  obtain ⟨h1, h2, h3, -⟩ := h
  refine ⟨_, rfl, ?_, fun E' => ?_, ?_⟩
  · have : (seenL (updL E ds m).1).branch = (wantL E ds).branch := h1
    rw [Out.branch_inj this, hw]
  · have : (wantL E' (updL E ds m).1).branch = (wantL E' ds).branch := h2 E'
    rw [Out.branch_inj this, hw]
  · exact h3.2

mutual
theorem updI_spec (E : Env) : ∀ (i : Inst), Good i → (ids i).Nodup → ∀ n, (∀ x ∈ ids i, x < n) →
    Upd (view [i]) n (view [(updI E i n).1]) (updI E i n).2.1 (updI E i n).2.2 ∧ New E i (updI E i n).1
  | .mk k cs, g, nd, n, lt => by
    by_cases hk : ∀ o c e b, k ≠ .block o c e b
    · have nd' := nd; have lt' := lt
      simp only [ids] at nd' lt'
      have nc := (List.nodup_append.1 nd').2.1
      obtain ⟨u, s1, s2, s3⟩ := updL_spec E cs ((Good_kind hk).1 g) nc n fun x hx => lt' x (by simp [hx])
      rw [upd_kind E n cs hk]
      have uw := u.wrap (k := k) (view_ok cs nc) nd' lt'
      have lt2 : ∀ x ∈ k.ids ++ idsL (updL E cs n).1, x < (updL E cs n).2.2 := by
        intro x hx
        have := u.le
        rcases uw.own x hx with h | h
        · have := lt' x h; omega
        · exact h.2
      have uk := kind_upd E (updL E cs n).2.2 k hk u.ok uw.ok.nd lt2
      obtain ⟨e1, e2, e3, e4⟩ := kind_now E (updL E cs n).2.2 k hk (wantL E cs)
      refine ⟨?_, ?_, fun E' => ?_, (Good_kind e3).2 s3, e4 _ _⟩
      · rw [view_mk, view_mk]
        exact Upd.trans lt' (ok_on (view_ok cs nc) nd') uw uk
      · rw [want_kind E cs hk, ← e1, ← s1]; rfl
      · rw [want_kind E' _ e3, want_kind E' cs hk, s2 E']
        exact (kind_now E (updL E cs n).2.2 k hk (wantL E' cs)).2.1 E'
    · obtain ⟨o, c, e, body, rfl⟩ : ∃ o c e b, k = .block o c e b := by
        cases k <;> first | exact ⟨_, _, _, _, rfl⟩ | exact absurd (by simp) hk
      have nd' := nd; have lt' := lt
      simp only [ids] at nd' lt'
      have nc := (List.nodup_append.1 nd').2.1
      obtain ⟨⟨g1, g2⟩, g3⟩ := g
      obtain ⟨u, s1, s2⟩ := updK_spec E (keys E e) cs g3 nc n fun x hx => lt' x (by simp [hx])
      have uw := u.wrap (k := .block o c e body) (view_ok cs nc) nd' lt'
      have form : ∀ b' ∈ (updK E (keys E e) cs n).1, ∃ a k ds, b' = .mk (.branch a k) ds ∧ (∀ E, wantL E ds = outF E (body k)) ∧ GoodL ds ∧
          (k ∈ keys E e → seenL ds = outF E (body k)) := by
        intro b' hb'
        obtain ⟨b, hb, h⟩ := s2 b' hb'
        obtain ⟨a, k, ds, rfl, hw⟩ := g2 b hb
        have hg := ((Good_kind (k := .branch a k) (by simp)).1 (GoodL_mem.1 g3 _ hb))
        rcases h with ⟨rfl, h⟩ | ⟨-, m, rfl, h⟩
        · exact ⟨a, k, ds, rfl, hw, hg, fun hk => absurd (List.mem_map_of_mem hk) h⟩
        · obtain ⟨ds', e1, e2, e3, e4⟩ := h.branch (body := body) hw
          exact ⟨a, k, ds', e1, e3, e4, fun _ => e2⟩
      have fin : ∀ (bs : List Inst) , keysOf bs = keys E e → (∀ b ∈ bs, ∃ a k ds, b = .mk (.branch a k) ds ∧ Is E ds fun E => outF E (body k)) →
          New E (.mk (.block o c e body) cs) (.mk (.block o c e body) bs) := by
        intro bs h1 h2
        obtain ⟨i1, -, i3⟩ := Is.block o c h1 (keys_nodup E e) h2
        refine ⟨?_, fun _ => rfl, i3.1, rfl⟩
        simp only [seenL, Out.add_nil] at i1
        exact i1
      simp only [updI]
      split
      · rename_i h
        rw [view_mk, view_mk]
        refine ⟨uw, fin _ (by rw [s1, h]) fun b' hb' => ?_⟩
        obtain ⟨a, k, ds, rfl, h1, h2, h3⟩ := form b' hb'
        have : k ∈ keysOf (updK E (keys E e) cs n).1 := List.mem_filterMap.2 ⟨_, hb', rfl⟩
        exact ⟨a, k, ds, rfl, h3 (by rw [h, ← s1]; exact this), h1, h2⟩
      · have lt2 : ∀ x ∈ (Kind.block o c e body).ids ++ idsL (updK E (keys E e) cs n).1, x < (updK E (keys E e) cs n).2.2 := by
          intro x hx
          have := u.le
          rcases uw.own x hx with h | h
          · have := lt' x h; omega
          · exact h.2
        have kb : (keysOf (updK E (keys E e) cs n).1).Nodup := by rw [s1]; exact g1
        have up := place_upd (E := E) (o := o) (e := e) (body := body) (c := c) (ks := keys E e) (fun b hb => by obtain ⟨a, k, ds, rfl, -⟩ := form b hb; exact ⟨k, rfl⟩)
          kb (keys_nodup E e) uw.ok.nd lt2
        obtain ⟨-, p2, p3⟩ := place_mem (E := E) (c := c) (body := body) (n := (updK E (keys E e) cs n).2.2) kb (keys_nodup E e)
        refine ⟨?_, fin _ p2 fun b hb => ?_⟩
        · rw [view_mk, view_mk]
          exact Upd.trans lt' (ok_on (view_ok cs nc) nd') uw up
        · rcases p3 b hb with ⟨h1, k, hk, h2⟩ | h1
          · obtain ⟨a, k', ds, rfl, h3, h4, h5⟩ := form b h1
            cases h2
            exact ⟨a, k, ds, rfl, h5 hk, h3, h4⟩
          · exact h1
/-- **An update leaves the document showing what the template renders for the new values.** -/
theorem updL_spec (E : Env) : ∀ (is : List Inst), GoodL is → (idsL is).Nodup → ∀ n, (∀ x ∈ idsL is, x < n) →
    Upd (view is) n (view (updL E is n).1) (updL E is n).2.1 (updL E is n).2.2 ∧ seenL (updL E is n).1 = wantL E is ∧
      (∀ E', wantL E' (updL E is n).1 = wantL E' is) ∧ GoodL (updL E is n).1
  | [], _, _, n, _ => ⟨.refl nil_ok, rfl, fun _ => rfl, trivial⟩
  | i :: is, g, nd, n, lt => by
    have nd' := nd; have lt' := lt
    simp only [idsL] at nd' lt'
    obtain ⟨n1, n2, -⟩ := List.nodup_append.1 nd'
    obtain ⟨u1, a1, a2, a3, -⟩ := updI_spec E i g.1 n1 n fun x hx => lt' x (by simp [hx])
    have l1 := u1.le
    obtain ⟨u2, b1, b2, b3⟩ := updL_spec E is g.2 n2 (updI E i n).2.2 fun x hx => by have := lt' x (by simp [hx]); omega
    refine ⟨u1.cons u2 nd lt, ?_, fun E' => ?_, a3, b3⟩
    · simp only [updL, seenL, wantL, a1, b1]
    · simp only [updL, wantL, a2, b2]
theorem updK_spec (E : Env) (ks : List Nat) : ∀ (is : List Inst), GoodL is → (idsL is).Nodup → ∀ n, (∀ x ∈ idsL is, x < n) →
    Upd (view is) n (view (updK E ks is n).1) (updK E ks is n).2.1 (updK E ks is n).2.2 ∧ keysOf (updK E ks is n).1 = keysOf is ∧
      ∀ i' ∈ (updK E ks is n).1, ∃ i ∈ is, (i' = i ∧ i.key ∉ ks.map some) ∨ (i.key ∈ ks.map some ∧ ∃ m, i' = (updI E i m).1 ∧ New E i (updI E i m).1)
  | [], _, _, n, _ => ⟨.refl nil_ok, rfl, fun _ h => by cases h⟩
  | i :: is, g, nd, n, lt => by
    have nd' := nd; have lt' := lt
    simp only [idsL] at nd' lt'
    obtain ⟨n1, n2, -⟩ := List.nodup_append.1 nd'
    simp only [updK]
    split
    · rename_i hk
      obtain ⟨u1, hn⟩ := updI_spec E i g.1 n1 n fun x hx => lt' x (by simp [hx])
      have l1 := u1.le
      obtain ⟨u2, b1, b2⟩ := updK_spec E ks is g.2 n2 (updI E i n).2.2 fun x hx => by have := lt' x (by simp [hx]); omega
      refine ⟨u1.cons u2 nd lt, ?_, ?_⟩
      · simp only [keysOf, List.filterMap_cons, hn.2.2.2] at b1 ⊢; rw [b1]
      · intro i' hi'
        rcases List.mem_cons.1 hi' with rfl | hi'
        · exact ⟨i, .head _, .inr ⟨hk, n, rfl, hn⟩⟩
        · obtain ⟨j, hj, h⟩ := b2 i' hi'; exact ⟨j, .tail _ hj, h⟩
    · rename_i hk
      obtain ⟨u2, b1, b2⟩ := updK_spec E ks is g.2 n2 n fun x hx => lt' x (by simp [hx])
      refine ⟨(Upd.refl (view_ok1 i n1)).cons u2 nd lt, ?_, ?_⟩
      · simp only [keysOf, List.filterMap_cons] at b1 ⊢; rw [b1]
      · intro i' hi'
        rcases List.mem_cons.1 hi' with rfl | hi'
        · exact ⟨_, .head _, .inl ⟨rfl, hk⟩⟩
        · obtain ⟨j, hj, h⟩ := b2 i' hi'; exact ⟨j, .tail _ hj, h⟩
end

end SvelteSSR.Pkg16SpecialElements07
