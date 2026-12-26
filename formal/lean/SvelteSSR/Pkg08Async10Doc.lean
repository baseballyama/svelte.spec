/-
  Annex D.7 (SvelteSSR), package 08-async-10: the document shows what the instances record (sec-async-hydration).

  `Upd I F n ops I' F' n'` says that the operations `ops` turn the nodes `F`, wherever they are in the document, into `F'`;
  `I` and `I'` are the identities of the instances, with those of content that is apart from the document, and the new ones
  are from `n` to `n'`. `claimL_upd`, `setL_upd` and `micL_upd` prove it for hydration, settlements and microtasks,
  for all values; so a change is always at the place of the instance that makes it.
-/
import SvelteSSR.Pkg08Async10

namespace SvelteSSR.Pkg08Async10

open SvelteRender.Pkg16SpecialElements06 (Val)
open Pkg16SpecialElements07 (DN Op D er erL idsT idsF homT homF homs touches markT markF pruneT pruneL numT numF tagText
  homs_append_ops homs_append homs_frame homs_el homF_del homs_cons homs_nil_ops touches_append idsF_append)

/-! ## Induction -/

/-- Induction on templates: the content of a block is smaller for every value of its expression. -/
theorem Node.ind {P : List Node → Prop} (nil : P []) (text : ∀ p ns, P ns → P (.text p :: ns))
    (el : ∀ t ats cs ns, P cs → P ns → P (.el t ats cs :: ns))
    (block : ∀ e b ns, (∀ v, P (b v)) → P ns → P (.block e b :: ns))
    (boundary : ∀ sn ct ns, P sn → P ct → P ns → P (.boundary sn ct :: ns)) : ∀ ns, P ns :=
  goL
where
  go : ∀ (x : Node) (ns : List Node), P ns → P (x :: ns)
  | .text p, ns, h => text p ns h
  | .el t ats cs, ns, h => el t ats cs ns (goL cs) h
  | .block e b, ns, h => block e b ns (fun v => goL (b v)) h
  | .boundary sn ct, ns, h => boundary sn ct ns (goL sn) (goL ct) h
  goL : ∀ ns, P ns
  | [] => nil
  | x :: xs => go x xs (goL xs)

/-- Induction on instances. -/
theorem Inst.ind {P : List Inst → Prop} (nil : P []) (text : ∀ i j s sl is, P is → P (.text i j s sl :: is))
    (el : ∀ i t as sl cs is, P cs → P is → P (.el i t as sl cs :: is))
    (grp : ∀ o c m cs is, P cs → P is → P (.grp o c m cs :: is))
    (held : ∀ o c a b X is, P is → P (.held o c a b X :: is))
    (wait : ∀ o c a b is, P is → P (.wait o c a b :: is))
    (todo : ∀ o c ks ct is, P ks → P is → P (.todo o c ks ct :: is))
    (apart : ∀ o c ks ms is, P ks → P ms → P is → P (.apart o c ks ms :: is)) : ∀ is, P is :=
  goL
where
  go : ∀ (x : Inst) (is : List Inst), P is → P (x :: is)
  | .text i j s sl, is, h => text i j s sl is h
  | .el i t as sl cs, is, h => el i t as sl cs is (goL cs) h
  | .grp o c m cs, is, h => grp o c m cs is (goL cs) h
  | .held o c a b X, is, h => held o c a b X is h
  | .wait o c a b, is, h => wait o c a b is h
  | .todo o c ks ct, is, h => todo o c ks ct is (goL ks) h
  | .apart o c ks ms, is, h => apart o c ks ms is (goL ks) (goL ms) h
  goL : ∀ is, P is
  | [] => nil
  | x :: xs => go x xs (goL xs)

/-! ## Identities -/

mutual
/-- The identities of the nodes of an instance, also of those that are apart from the document. -/
def idsI : Inst → List Nat
  | .text i j _ _ => [i, j]
  | .el i _ _ _ cs => i :: idsL cs
  | .grp o c _ cs => o :: idsL cs ++ [c]
  | .held o c _ _ X => o :: idsF X ++ [c]
  | .wait o c _ _ => [o, c]
  | .todo o c ks _ => o :: idsL ks ++ [c]
  | .apart o c ks ms => o :: idsL ks ++ [c] ++ idsL ms
/-- `idsI` for a list. -/
def idsL : List Inst → List Nat
  | [] => []
  | x :: xs => idsI x ++ idsL xs
end

/-- The nodes in the document are nodes of the instances. -/
theorem view_ids : ∀ is, ∀ x ∈ idsF (viewL is), x ∈ idsL is := by
  intro is
  induction is using Inst.ind with
  | nil => simp [viewL, idsF]
  | text i j s sl is ih => intro x; simp [viewL, view, idsF, idsT, idsL, idsI]; have := ih x; grind
  | el i t as sl cs is h1 h2 => intro x; simp [viewL, view, idsF, idsT, idsL, idsI]; have := h1 x; have := h2 x; grind
  | grp o c m cs is h1 h2 => intro x; simp [viewL, view, idsF, idsT, idsL, idsI, idsF_append]; have := h1 x; have := h2 x; grind
  | held o c a b X is h2 => intro x; simp [viewL, view, idsF, idsT, idsL, idsI, idsF_append]; have := h2 x; grind
  | wait o c a b is h2 => intro x; simp [viewL, view, idsF, idsT, idsL, idsI]; have := h2 x; grind
  | todo o c ks ct is h1 h2 => intro x; simp [viewL, view, idsF, idsT, idsL, idsI, idsF_append]; have := h1 x; have := h2 x; grind
  | apart o c ks ms is h1 _ h2 => intro x; simp [viewL, view, idsF, idsT, idsL, idsI, idsF_append]; have := h1 x; have := h2 x; grind

/-! ## Updates -/

/-- The operations `ops` turn the nodes `F` into `F'` (see the head of the file). -/
structure Upd (I : List Nat) (F : List DN) (n : Nat) (ops : List Op) (I' : List Nat) (F' : List DN) (n' : Nat) : Prop where
  le : n ≤ n'
  nd : I'.Nodup
  own : ∀ x ∈ I', x ∈ I ∨ (n ≤ x ∧ x < n')
  tch : ∀ x ∈ touches ops, x ∈ I ∨ (n ≤ x ∧ x < n')
  sub : ∀ x ∈ idsF F', x ∈ I'
  shp : homs ops F = F'

/-- Identities that are different, below `n`, and those of the nodes `F` among them. -/
structure Ok (I : List Nat) (F : List DN) (n : Nat) : Prop where
  nd : I.Nodup
  lt : ∀ x ∈ I, x < n
  sub : ∀ x ∈ idsF F, x ∈ I

theorem Upd.refl {I : List Nat} {F : List DN} {n : Nat} (h : Ok I F n) : Upd I F n [] I F n :=
  ⟨Nat.le_refl _, h.nd, fun _ h => .inl h, fun _ h => by simp [touches] at h, h.sub, rfl⟩

theorem Upd.good {I I' : List Nat} {F F' : List DN} {n n' : Nat} {ops : List Op} (h : Upd I F n ops I' F' n') (hI : Ok I F n) :
    Ok I' F' n' :=
  ⟨h.nd, fun x hx => (h.own x hx).elim (fun m => Nat.lt_of_lt_of_le (hI.lt x m) h.le) (·.2), h.sub⟩

theorem Ok.left {I J : List Nat} {F G : List DN} {n : Nat} (h : Ok (I ++ J) (F ++ G) n) (h1 : ∀ x ∈ idsF F, x ∈ I) : Ok I F n :=
  ⟨(List.nodup_append.1 h.nd).1, fun x hx => h.lt x (List.mem_append_left _ hx), h1⟩

theorem Ok.right {I J : List Nat} {F G : List DN} {n : Nat} (h : Ok (I ++ J) (F ++ G) n) (h1 : ∀ x ∈ idsF G, x ∈ J) : Ok J G n :=
  ⟨(List.nodup_append.1 h.nd).2.1, fun x hx => h.lt x (List.mem_append_right _ hx), h1⟩

theorem Ok.mono {I : List Nat} {F : List DN} {n m : Nat} (h : Ok I F n) (l : n ≤ m) : Ok I F m :=
  ⟨h.nd, fun x hx => Nat.lt_of_lt_of_le (h.lt x hx) l, h.sub⟩

/-- One update after another. -/
theorem Upd.trans {I I1 I2 : List Nat} {F F1 F2 : List DN} {n n1 n2 : Nat} {o1 o2 : List Op}
    (h1 : Upd I F n o1 I1 F1 n1) (h2 : Upd I1 F1 n1 o2 I2 F2 n2) : Upd I F n (o1 ++ o2) I2 F2 n2 := by
  have l1 := h1.le; have l2 := h2.le
  refine ⟨Nat.le_trans l1 l2, h2.nd, ?_, ?_, h2.sub, by rw [homs_append_ops, h1.shp, h2.shp]⟩
  · intro x hx
    rcases h2.own x hx with h | h
    · rcases h1.own x h with h | h
      · exact .inl h
      · exact .inr ⟨h.1, by omega⟩
    · exact .inr ⟨by omega, h.2⟩
  · intro x hx
    rw [touches_append] at hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases h1.tch x hx with h | h
      · exact .inl h
      · exact .inr ⟨h.1, by omega⟩
    · rcases h2.tch x hx with h | h
      · rcases h1.own x h with h | h
        · exact .inl h
        · exact .inr ⟨h.1, by omega⟩
      · exact .inr ⟨by omega, h.2⟩

/-- Two updates side by side: neither changes the nodes of the other. -/
theorem Upd.app {I J I1 J1 : List Nat} {F G F1 G1 : List DN} {n n1 n2 : Nat} {o1 o2 : List Op}
    (nd : (I ++ J).Nodup) (lt : ∀ x ∈ I ++ J, x < n) (sG : ∀ x ∈ idsF G, x ∈ J)
    (h1 : Upd I F n o1 I1 F1 n1) (h2 : Upd J G n1 o2 J1 G1 n2) : Upd (I ++ J) (F ++ G) n (o1 ++ o2) (I1 ++ J1) (F1 ++ G1) n2 := by
  have l1 := h1.le; have l2 := h2.le
  obtain ⟨ndI, ndJ, d⟩ := List.nodup_append.1 nd
  have lI : ∀ x ∈ I, x < n := fun x hx => lt x (List.mem_append_left _ hx)
  have lJ : ∀ x ∈ J, x < n := fun x hx => lt x (List.mem_append_right _ hx)
  refine ⟨Nat.le_trans l1 l2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨h1.nd, h2.nd, fun x hx y hy e => ?_⟩
    subst e
    rcases h1.own x hx with a | a <;> rcases h2.own x hy with b | b
    · exact d x a x b rfl
    · have := lI x a; omega
    · have := lJ x b; omega
    · omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases h1.own x hx with h | h
      · exact .inl (List.mem_append_left _ h)
      · exact .inr ⟨h.1, by omega⟩
    · rcases h2.own x hx with h | h
      · exact .inl (List.mem_append_right _ h)
      · exact .inr ⟨by omega, h.2⟩
  · intro x hx
    rw [touches_append] at hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases h1.tch x hx with h | h
      · exact .inl (List.mem_append_left _ h)
      · exact .inr ⟨h.1, by omega⟩
    · rcases h2.tch x hx with h | h
      · exact .inl (List.mem_append_right _ h)
      · exact .inr ⟨by omega, h.2⟩
  · intro x hx
    rw [idsF_append] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ (h1.sub x hx)
    · exact List.mem_append_right _ (h2.sub x hx)
  · have e1 : homs o1 G = G := homs_frame _ _ fun i hi m => by
      have mj := sG i m
      rcases h1.tch i hi with a | a
      · exact d i a i mj rfl
      · have := lJ i mj; omega
    have e2 : homs o2 F1 = F1 := homs_frame _ _ fun i hi m => by
      rcases h1.own i (h1.sub i m) with a | a <;> rcases h2.tch i hi with b | b
      · exact d i a i b rfl
      · have := lI i a; omega
      · have := lJ i b; omega
      · omega
    rw [homs_append_ops, homs_append, h1.shp, e1, homs_append, e2, h2.shp]

theorem Upd.com (i : Nat) (m : Str) {n : Nat} (h : i < n) : Upd [i] [.com i m] n [] [i] [.com i m] n :=
  .refl ⟨by simp, by simpa using h, by simp [idsF, idsT]⟩

/-- An update between two markers. -/
theorem Upd.between {o c : Nat} {m : Str} {I I' : List Nat} {F F' : List DN} {n n' : Nat} {ops : List Op}
    (nd : (o :: I ++ [c]).Nodup) (lt : ∀ x ∈ o :: I ++ [c], x < n) (s : ∀ x ∈ idsF F, x ∈ I) (h : Upd I F n ops I' F' n') :
    Upd (o :: I ++ [c]) (.com o m :: F ++ [.com c bC]) n ops (o :: I' ++ [c]) (.com o m :: F' ++ [.com c bC]) n' := by
  have h1 := Upd.app (I := [o]) (J := I) (n := n) (F := [.com o m]) (G := F) (by simp at nd ⊢; grind) (by simp at lt ⊢; grind) s (.com o m (lt o (by simp))) h
  have h2 := Upd.app (I := [o] ++ I) (J := [c]) (F := [.com o m] ++ F) (G := [.com c bC]) (n := n) (by simpa using nd) (by simpa using lt)
    (by simp [idsF, idsT]) h1 (.com c bC (Nat.lt_of_lt_of_le (lt c (by simp)) h.le))
  simpa using h2

/-- An update of the children of an element. -/
theorem Upd.kids {i : Nat} {t : Str} {as : List (Str × Str)} {I I' : List Nat} {F F' : List DN} {n n' : Nat} {ops : List Op}
    (nd : (i :: I).Nodup) (lt : ∀ x ∈ i :: I, x < n) (h : Upd I F n ops I' F' n') :
    Upd (i :: I) [.el i t as F] n ops (i :: I') [.el i t as F'] n' := by
  have li := lt i (.head _)
  refine ⟨h.le, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨fun m => ?_, h.nd⟩
    rcases h.own i m with a | a
    · exact (List.nodup_cons.1 nd).1 a
    · omega
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl (.head _)
    · exact (h.own x hx).imp (.tail _) id
  · intro x hx; exact (h.tch x hx).imp (.tail _) id
  · intro x hx
    simp only [idsF, idsT, List.append_nil] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .head _
    · exact .tail _ (h.sub x hx)
  · rw [homs_el _ _ _ _ _ fun m => ?_, h.shp]
    rcases h.tch i m with a | a
    · exact (List.nodup_cons.1 nd).1 a
    · omega

/-- New attributes for an element. -/
theorem Upd.attrs {i : Nat} {t : Str} {as as' : List (Str × Str)} {I : List Nat} {F : List DN} {n : Nat}
    (nd : (i :: I).Nodup) (lt : ∀ x ∈ i :: I, x < n) (s : ∀ x ∈ idsF F, x ∈ I) :
    Upd (i :: I) [.el i t as F] n [.attrs i as'] (i :: I) [.el i t as' F] n := by
  refine ⟨Nat.le_refl _, nd, fun _ h => .inl h, ?_, ?_, ?_⟩
  · intro x hx; simp [touches, Op.touch] at hx; subst hx; exact .inl (.head _)
  · intro x hx
    simp only [idsF, idsT, List.append_nil] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .head _
    · exact .tail _ (s x hx)
  · have : homF (.attrs i as') F = F := Pkg16SpecialElements07.homF_frame _ _ fun x hx m => by
      simp [Op.touch] at hx; subst hx
      exact (List.nodup_cons.1 nd).1 (s _ m)
    simp [homs, homF, homT, Op.at_, Op.ats, this]

/-- New data for the Text node of a text run. -/
theorem Upd.data {i j : Nat} {s s' : Str} {n : Nat} (nd : [i, j].Nodup) (lt : ∀ x ∈ [i, j], x < n) :
    Upd [i, j] [.com i tO, .text j s] n [.text j s'] [i, j] [.com i tO, .text j s'] n := by
  refine ⟨Nat.le_refl _, nd, fun _ h => .inl h, ?_, ?_, ?_⟩
  · intro x hx; simp [touches, Op.touch] at hx; subst hx; exact .inl (by simp)
  · intro x hx; simpa [idsF, idsT] using hx
  · simp [homs, homF, homT, Op.at_, Op.data]

/-- New nodes after the marker `o`. -/
theorem Upd.insert {o : Nat} {m : Str} {n n' : Nat} {I : List Nat} {F : List DN} (ho : o < n) (l : n ≤ n') (nd : I.Nodup)
    (lt : ∀ x ∈ I, n ≤ x ∧ x < n') (s : ∀ x ∈ idsF F, x ∈ I) :
    Upd [o] [.com o m] n [.after o F] (o :: I) (.com o m :: F) n' := by
  refine ⟨l, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_cons]; exact ⟨fun m => by have := lt o m; omega, nd⟩
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl (.head _)
    · exact .inr (lt x hx)
  · intro x hx; simp [touches, Op.touch] at hx; subst hx; exact .inl (.head _)
  · intro x hx
    simp only [idsF, idsT, List.singleton_append] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .head _
    · exact .tail _ (s x hx)
  · simp [homs, homF, homT, Op.at_]

/-- The nodes `G`, which are apart from the document, come at the place of the nodes `F` between two markers. -/
theorem Upd.swap {o c : Nat} {I J : List Nat} {F G : List DN} {n : Nat} (nd : (o :: I ++ [c] ++ J).Nodup)
    (s : ∀ x ∈ idsF F, x ∈ I) (s' : ∀ x ∈ idsF G, x ∈ J) :
    Upd (o :: I ++ [c] ++ J) (.com o pO :: F ++ [.com c bC]) n [.del (idsF F), .after o G] (o :: J ++ [c])
      (.com o pO :: G ++ [.com c bC]) n := by
  have h1 : o ∉ idsF F := fun m => by have := s o m; simp at nd; grind
  have h2 : c ∉ idsF F := fun m => by have := s c m; simp [List.nodup_append] at nd; grind
  have h3 : o ≠ c := by simp at nd; grind
  refine ⟨Nat.le_refl _, ?_, ?_, ?_, ?_, ?_⟩
  · simp [List.nodup_append] at nd ⊢; grind
  · intro x hx; simp at hx ⊢; grind
  · intro x hx
    simp only [touches, Op.touch, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
    rcases hx with hx | hx
    · have := s x hx; simp; grind
    · simp at hx; simp [hx]
  · intro x hx
    simp only [List.cons_append, idsF, idsT, List.mem_cons, idsF_append, List.mem_append] at hx ⊢
    have := s' x; grind
  · have e : homF (.del (idsF F)) (.com o pO :: F ++ [.com c bC]) = [.com o pO, .com c bC] := by
      rw [List.cons_append, homF, Pkg16SpecialElements07.homF_append, homF_del _ _ fun _ h => h]
      simp [homF, homT, Op.at_, h1, h2]
    rw [homs_cons, e]
    simp [homs, homF, homT, Op.at_, Ne.symm h3]

/-! ## New instances -/

/-- New instances: their identities are different, and from `n` to `r.2`. -/
def Fresh (r : List Inst × Nat) (n : Nat) : Prop := n ≤ r.2 ∧ (idsL r.1).Nodup ∧ ∀ x ∈ idsL r.1, n ≤ x ∧ x < r.2

theorem Fresh.cons {x : Inst} {m n : Nat} {r : List Inst × Nat} (l : n ≤ m) (nd : (idsI x).Nodup)
    (lt : ∀ y ∈ idsI x, n ≤ y ∧ y < m) (h : Fresh r m) : Fresh (x :: r.1, r.2) n := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Nat.le_trans l h1, ?_, ?_⟩
  · simp only [idsL]; rw [List.nodup_append]
    exact ⟨nd, h2, fun a ha b hb e => by have := lt a ha; have := h3 b hb; omega⟩
  · intro y hy
    simp only [idsL, List.mem_append] at hy
    rcases hy with hy | hy
    · have := lt y hy; simp only; omega
    · have := h3 y hy; simp only; omega

theorem mkL_fresh : ∀ (ns : List Node) (n : Nat), Fresh (mkL ns n) n := by
  intro ns
  induction ns using Node.ind with
  | nil => intro n; simp [mkL, Fresh, idsL]
  | text p ns ih =>
    intro n; exact .cons (m := n + 2) (by omega) (by simp [mkN, idsI]) (by simp [mkN, idsI]) (ih _)
  | el t ats cs ns h ih =>
    intro n
    obtain ⟨h1, h2, h3⟩ := h (n + 1)
    refine .cons (m := (mkL cs (n + 1)).2) (by omega) ?_ ?_ (ih _)
    · simp only [mkN, idsI, List.nodup_cons]; exact ⟨fun m => by have := h3 n m; omega, h2⟩
    · intro y hy
      simp only [mkN, idsI, List.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · have := h3 y hy; omega
  | block e b ns h ih =>
    intro n
    cases e with
    | wait a => exact .cons (m := n + 2) (by omega) (by simp [mkN, idsI]) (by simp [mkN, idsI]) (ih _)
    | known v =>
      obtain ⟨h1, h2, h3⟩ := h v (n + 2)
      refine .cons (m := (mkL (b v) (n + 2)).2) (by omega) ?_ ?_ (ih _)
      · simp only [mkN, idsI, List.cons_append, List.nodup_cons, List.nodup_append]; grind
      · intro y hy; simp only [mkN, idsI, List.cons_append, List.mem_cons, List.mem_append] at hy; grind
  | boundary sn ct ns h g ih =>
    intro n
    obtain ⟨h1, h2, h3⟩ := g (n + 2)
    obtain ⟨g1, g2, g3⟩ := h (mkL ct (n + 2)).2
    by_cases hp : pendL (mkL ct (n + 2)).1 = []
    · have e : mkN (.boundary sn ct) n = (.grp n (n + 1) pO (mkL ct (n + 2)).1, (mkL ct (n + 2)).2) := by simp only [mkN, hp, ite_true]
      simp only [mkL, e]
      refine .cons (m := (mkL ct (n + 2)).2) (by omega) ?_ ?_ (ih _)
      · simp only [idsI, List.cons_append, List.nodup_cons, List.nodup_append]; grind
      · intro y hy; simp only [idsI, List.cons_append, List.mem_cons, List.mem_append] at hy; grind
    · have e : mkN (.boundary sn ct) n = (.apart n (n + 1) (mkL sn (mkL ct (n + 2)).2).1 (mkL ct (n + 2)).1, (mkL sn (mkL ct (n + 2)).2).2) := by
        simp only [mkN, hp, ite_false]
      simp only [mkL, e]
      refine .cons (m := (mkL sn (mkL ct (n + 2)).2).2) (by omega) ?_ ?_ (ih _)
      · simp only [idsI, List.cons_append, List.nodup_cons, List.nodup_append, List.append_assoc]; grind
      · intro y hy; simp only [idsI, List.cons_append, List.mem_cons, List.mem_append, List.append_assoc] at hy; grind

/-! ## Hydration -/

theorem cut_eq : ∀ {X : List DN} {d : Nat} {Y : List DN} {c : Nat} {Z : List DN}, cut d X = some (Y, c, Z) → X = Y ++ .com c bC :: Z := by
  intro X
  induction X with
  | nil => intro d Y c Z h; simp [cut] at h
  | cons x X ih =>
    intro d Y c Z h
    cases x with
    | text i s => simp only [cut, Option.map_eq_some_iff] at h; obtain ⟨⟨a, b, e⟩, h, r⟩ := h; have := ih h; grind
    | el i t as cs => simp only [cut, Option.map_eq_some_iff] at h; obtain ⟨⟨a, b, e⟩, h, r⟩ := h; have := ih h; grind
    | com i m =>
      simp only [cut] at h
      split at h
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨a, b, e⟩, h, r⟩ := h; have := ih h; grind
      · split at h
        · split at h
          · grind
          · simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨a, b, e⟩, h, r⟩ := h; have := ih h; grind
        · simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨a, b, e⟩, h, r⟩ := h; have := ih h; grind

/-- What a claim has done to the nodes that it has claimed. -/
def Did (X : List DN) (n : Nat) (r : Claim (List Inst)) : Prop :=
  ∃ Y, X = Y ++ r.rest ∧ (Ok (idsF Y) Y n → Upd (idsF Y) Y n r.ops (idsL r.is) (viewL r.is) r.n)

theorem Ok.self {F G : List DN} {n : Nat} (h : Ok (idsF (F ++ G)) (F ++ G) n) : Ok (idsF F) F n ∧ Ok (idsF G) G n := by
  rw [idsF_append] at h
  exact ⟨h.left fun _ h => h, h.right fun _ h => h⟩

theorem Did.cons {X : List DN} {n : Nat} {a : Claim Inst} {b : Claim (List Inst)}
    (h1 : ∃ Y, X = Y ++ a.rest ∧ (Ok (idsF Y) Y n → Upd (idsF Y) Y n a.ops (idsI a.is) (view a.is) a.n))
    (h2 : Did a.rest a.n b) : Did X n ⟨a.is :: b.is, b.rest, b.n, a.ops ++ b.ops⟩ := by
  obtain ⟨Y, e1, u1⟩ := h1
  obtain ⟨Z, e2, u2⟩ := h2
  refine ⟨Y ++ Z, by rw [e1, e2, List.append_assoc], fun ok => ?_⟩
  obtain ⟨o1, o2⟩ := ok.self
  have v1 := u1 o1
  have := Upd.app (by simpa [idsF_append] using ok.nd) (by simpa [idsF_append] using ok.lt) (fun _ h => h) v1 (u2 (o2.mono v1.le))
  simpa [idsF_append, idsL, viewL] using this

/-- A claim between two markers. -/
theorem Did.between {X X' : List DN} {n o c : Nat} {m : Str} {ks : List Inst} {n' : Nat} {ops : List Op}
    (h : Did X n ⟨ks, .com c bC :: X', n', ops⟩) :
    ∃ Y, .com o m :: X = Y ++ X' ∧ (Ok (idsF Y) Y n → Upd (idsF Y) Y n ops (o :: idsL ks ++ [c]) (.com o m :: viewL ks ++ [.com c bC]) n') := by
  obtain ⟨Y, e, u⟩ := h
  refine ⟨.com o m :: Y ++ [.com c bC], by simp [e], fun ok => ?_⟩
  have e1 : idsF (.com o m :: Y ++ [.com c bC]) = o :: idsF Y ++ [c] := by simp [idsF, idsT, idsF_append]
  have ok1 : Ok (idsF Y) Y n := by
    have : Ok (idsF ([.com o m] ++ (Y ++ [.com c bC]))) ([.com o m] ++ (Y ++ [.com c bC])) n := by simpa using ok
    exact this.self.2.self.1
  rw [e1] at ok ⊢
  exact .between ok.nd ok.lt (fun _ h => h) (u ok1)

theorem claimN_text {p : List Part} {X : List DN} {n : Nat} {a : Claim Inst} (h : claimN (.text p) X n = some a) :
    ∃ i, (∃ j s X', X = .com i tO :: .text j s :: X' ∧
        ((runs (p.map slot) = [] ∧ s ≠ join (p.map slot) ∧
            a = ⟨.text i j (join (p.map slot)) (p.map slot), X', n, [.text j (join (p.map slot))]⟩) ∨
          (¬(runs (p.map slot) = [] ∧ s ≠ join (p.map slot)) ∧ a = ⟨.text i j s (p.map slot), X', n, []⟩))) ∨
      ∃ X', X = .com i tO :: X' ∧
        a = ⟨.text i n (first (p.map slot)) (p.map slot), X', n + 1, [.after i [.text n (first (p.map slot))]]⟩ := by
  match X, h with
  | [], h => simp [claimN] at h
  | .text .. :: _, h => simp [claimN] at h
  | .el .. :: _, h => simp [claimN] at h
  | .com i m :: X, h =>
    simp only [claimN] at h
    split at h
    · rename_i hm; subst hm
      split at h
      · split at h
        · rename_i j s X' hc
          cases h; exact ⟨i, .inl ⟨j, s, X', rfl, .inl ⟨hc.1, hc.2, rfl⟩⟩⟩
        · rename_i j s X' hc
          cases h; exact ⟨i, .inl ⟨j, s, X', rfl, .inr ⟨hc, rfl⟩⟩⟩
      · cases h; exact ⟨i, .inr ⟨X, rfl, rfl⟩⟩
    · cases h

theorem claimN_el {t : Str} {ats : List (Str × List Part)} {cs : List Node} {X : List DN} {n : Nat} {a : Claim Inst}
    (h : claimN (.el t ats cs) X n = some a) : ∃ i u as Y X' ks n' ops, X = .el i u as Y :: X' ∧ claimL cs Y n = some ⟨ks, [], n', ops⟩ ∧
      ((aruns (aslot ats) = [] ∧ as ≠ ajoin (aslot ats) ∧
          a = ⟨.el i u (ajoin (aslot ats)) (aslot ats) ks, X', n', ops ++ [.attrs i (ajoin (aslot ats))]⟩) ∨
        a = ⟨.el i u as (aslot ats) ks, X', n', ops⟩) := by
  match X, h with
  | [], h => simp [claimN] at h
  | .text .. :: _, h => simp [claimN] at h
  | .com .. :: _, h => simp [claimN] at h
  | .el i u as Y :: X, h =>
    simp only [claimN] at h
    split at h
    · rename_i ks n' ops hc
      split at h
      · rename_i hq; cases h; exact ⟨i, u, as, Y, X, ks, n', ops, rfl, hc, .inl ⟨hq.1, hq.2, rfl⟩⟩
      · cases h; exact ⟨i, u, as, Y, X, ks, n', ops, rfl, hc, .inr rfl⟩
    · cases h

theorem claimN_known {v : Val} {b : Val → List Node} {X : List DN} {n : Nat} {a : Claim Inst} (h : claimN (.block (.known v) b) X n = some a) :
    ∃ o X' ks c X'' n' ops, X = .com o bO :: X' ∧ claimL (b v) X' n = some ⟨ks, .com c bC :: X'', n', ops⟩ ∧
      a = ⟨.grp o c bO ks, X'', n', ops⟩ := by
  match X, h with
  | [], h => simp [claimN] at h
  | .text .. :: _, h => simp [claimN] at h
  | .el .. :: _, h => simp [claimN] at h
  | .com o m :: X, h =>
    simp only [claimN] at h
    split at h
    · rename_i hm; subst hm
      split at h
      · rename_i ks c m' X' n' ops hc
        split at h
        · rename_i hm; subst hm; cases h; exact ⟨o, X, ks, c, X', n', ops, rfl, hc, rfl⟩
        · cases h
      · cases h
    · cases h

theorem claimN_wait {w : Name} {b : Val → List Node} {X : List DN} {n : Nat} {a : Claim Inst} (h : claimN (.block (.wait w) b) X n = some a) :
    ∃ o X' Y c X'', X = .com o bO :: X' ∧ cut 0 X' = some (Y, c, X'') ∧ a = ⟨.held o c w b Y, X'', n, []⟩ := by
  match X, h with
  | [], h => simp [claimN] at h
  | .text .. :: _, h => simp [claimN] at h
  | .el .. :: _, h => simp [claimN] at h
  | .com o m :: X, h =>
    simp only [claimN] at h
    split at h
    · rename_i hm; subst hm
      split at h
      · rename_i Y c X' hc; cases h; exact ⟨o, X, Y, c, X', rfl, hc, rfl⟩
      · cases h
    · cases h

theorem claimN_boundary {sn ct : List Node} {X : List DN} {n : Nat} {a : Claim Inst} (h : claimN (.boundary sn ct) X n = some a) :
    ∃ o X' ks c X'' n' ops, X = .com o pO :: X' ∧ claimL sn X' n = some ⟨ks, .com c bC :: X'', n', ops⟩ ∧
      a = ⟨.todo o c ks ct, X'', n', ops⟩ := by
  match X, h with
  | [], h => simp [claimN] at h
  | .text .. :: _, h => simp [claimN] at h
  | .el .. :: _, h => simp [claimN] at h
  | .com o m :: X, h =>
    simp only [claimN] at h
    split at h
    · rename_i hm; subst hm
      split at h
      · rename_i ks c m' X' n' ops hc
        split at h
        · rename_i hm; subst hm; cases h; exact ⟨o, X, ks, c, X', n', ops, rfl, hc, rfl⟩
        · cases h
      · cases h
    · cases h

/-- **Hydration changes only the nodes that it claims**, and the instances have them. -/
theorem claimL_upd : ∀ (ns : List Node) (X : List DN) (n : Nat) (r : Claim (List Inst)), claimL ns X n = some r → Did X n r := by
  intro ns
  have step : ∀ (x : Node) (ns : List Node),
      (∀ X n a, claimN x X n = some a → ∃ Y, X = Y ++ a.rest ∧ (Ok (idsF Y) Y n → Upd (idsF Y) Y n a.ops (idsI a.is) (view a.is) a.n)) →
      (∀ X n r, claimL ns X n = some r → Did X n r) → ∀ X n r, claimL (x :: ns) X n = some r → Did X n r := by
    intro x ns h1 h2 X n r h
    simp only [claimL] at h
    split at h
    · cases h
    · rename_i a ha
      split at h
      · cases h
      · rename_i b hb
        cases h
        exact .cons (h1 _ _ _ ha) (h2 _ _ _ hb)
  induction ns using Node.ind with
  | nil => intro X n r h; simp only [claimL, Option.some.injEq] at h; subst h; exact ⟨[], rfl, fun ok => by simpa [idsF, idsL, viewL] using Upd.refl ok⟩
  | text p ns ih =>
    refine step _ _ ?_ ih
    intro X n a h
    obtain ⟨i, ⟨j, s, X', rfl, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨X', rfl, rfl⟩⟩ := claimN_text h
    · exact ⟨[.com i tO, .text j s], rfl, fun ok => by simpa [idsF, idsT, idsI, view] using Upd.data (by simpa [idsF, idsT] using ok.nd) (by simpa [idsF, idsT] using ok.lt)⟩
    · exact ⟨[.com i tO, .text j s], rfl, fun ok => by simpa [idsF, idsT, idsI, view] using Upd.refl ok⟩
    · refine ⟨[.com i tO], rfl, fun ok => ?_⟩
      simpa [idsF, idsT, idsI, view] using Upd.insert (o := i) (m := tO) (n := n) (n' := n + 1) (I := [n]) (F := [.text n (first (p.map slot))])
        (ok.lt i (by simp [idsF, idsT])) (by omega) (by simp) (by simp) (by simp [idsF, idsT])
  | el t ats cs ns h1 ih =>
    refine step _ _ ?_ ih
    intro X n a h
    obtain ⟨i, u, as, Y, X', ks, n', ops, rfl, hc, h⟩ := claimN_el h
    obtain ⟨Z, e, up⟩ := h1 _ _ _ hc
    simp only [List.append_nil] at e; subst e
    have key : Ok (idsF [.el i u as Y]) [.el i u as Y] n → Upd (i :: idsF Y) [.el i u as Y] n ops (i :: idsL ks) [.el i u as (viewL ks)] n' := by
      intro ok
      have nd : (i :: idsF Y).Nodup := by simpa [idsF, idsT] using ok.nd
      have lt : ∀ x ∈ i :: idsF Y, x < n := by simpa [idsF, idsT] using ok.lt
      exact .kids nd lt (up ⟨(List.nodup_cons.1 nd).2, fun x hx => lt x (.tail _ hx), fun _ h => h⟩)
    rcases h with ⟨_, _, rfl⟩ | rfl
    · refine ⟨[.el i u as Y], rfl, fun ok => ?_⟩
      have k := key ok
      have g := k.good ⟨by simpa [idsF, idsT] using ok.nd, by simpa [idsF, idsT] using ok.lt, by simp [idsF, idsT]⟩
      simpa [idsF, idsT, idsI, view] using k.trans (.attrs g.nd g.lt (view_ids ks))
    · exact ⟨[.el i u as Y], rfl, fun ok => by simpa [idsF, idsT, idsI, view] using key ok⟩
  | block e b ns h1 ih =>
    refine step _ _ ?_ ih
    intro X n a h
    cases e with
    | known v =>
      obtain ⟨o, X', ks, c, X'', n', ops, rfl, hc, rfl⟩ := claimN_known h
      simpa [idsI, view] using Did.between (o := o) (m := bO) (h1 _ _ _ _ hc)
    | wait w =>
      obtain ⟨o, X', Y, c, X'', rfl, hc, rfl⟩ := claimN_wait h
      refine ⟨.com o bO :: Y ++ [.com c bC], by simp [cut_eq hc], fun ok => ?_⟩
      simpa [idsF, idsT, idsF_append, idsI, view] using Upd.refl ok
  | boundary sn ct ns h1 _ ih =>
    refine step _ _ ?_ ih
    intro X n a h
    obtain ⟨o, X', ks, c, X'', n', ops, rfl, hc, rfl⟩ := claimN_boundary h
    simpa [idsI, view] using Did.between (o := o) (m := pO) (h1 _ _ _ hc)

/-! ## Settlements and microtasks -/

/-- What an instance is for an update. -/
def Good (is : List Inst) (n : Nat) : Prop := (idsL is).Nodup ∧ ∀ x ∈ idsL is, x < n

theorem Good.ok {is : List Inst} {n : Nat} (h : Good is n) : Ok (idsL is) (viewL is) n := ⟨h.1, h.2, view_ids is⟩

/-- A change of instances. -/
def Chg (is : List Inst) (n : Nat) (r : Res (List Inst)) : Prop := Upd (idsL is) (viewL is) n r.ops (idsL r.is) (viewL r.is) r.n

theorem Chg.cons {x : Inst} {is : List Inst} {n : Nat} {r : Res Inst} {q : Res (List Inst)} (g : Good (x :: is) n)
    (h1 : Upd (idsI x) (view x) n r.ops (idsI r.is) (view r.is) r.n) (h2 : Good is r.n → Chg is r.n q) :
    Chg (x :: is) n ⟨r.is :: q.is, q.n, r.ops ++ q.ops, r.ok && q.ok⟩ := by
  obtain ⟨nd, lt⟩ := g
  simp only [idsL] at nd lt
  exact .app nd lt (view_ids is) h1 (h2 ⟨(List.nodup_append.1 nd).2.1, fun y hy => Nat.lt_of_lt_of_le (lt y (List.mem_append_right _ hy)) h1.le⟩)

theorem Good.one {x : Inst} {is : List Inst} {n : Nat} (g : Good (x :: is) n) : (idsI x).Nodup ∧ ∀ y ∈ idsI x, y < n := by
  obtain ⟨nd, lt⟩ := g
  simp only [idsL] at nd lt
  exact ⟨(List.nodup_append.1 nd).1, fun y hy => lt y (List.mem_append_left _ hy)⟩

theorem mid {o c : Nat} {I : List Nat} {n : Nat} (nd : (o :: I ++ [c]).Nodup) (lt : ∀ x ∈ o :: I ++ [c], x < n) :
    I.Nodup ∧ ∀ x ∈ I, x < n := by
  refine ⟨?_, fun x hx => lt x (by simp [hx])⟩
  simp only [List.cons_append, List.nodup_cons, List.nodup_append] at nd
  exact nd.2.1

/-- The reveal of a boundary, and otherwise no change of the document. -/
theorem reveal_upd {o c : Nat} {ks ms : List Inst} {n : Nat} (nd : (idsI (.apart o c ks ms)).Nodup) (lt : ∀ x ∈ idsI (.apart o c ks ms), x < n) :
    Upd (idsI (.apart o c ks ms)) (view (.apart o c ks ms)) n (reveal o c ks ms).2 (idsI (reveal o c ks ms).1) (view (reveal o c ks ms).1) n := by
  unfold reveal
  split
  · exact .swap nd (view_ids ks) (view_ids ms)
  · refine .refl ⟨nd, lt, ?_⟩
    have := view_ids [.apart o c ks ms]
    simpa [viewL, idsL] using this

/-- Content that is apart gets its identities; the document does not change. -/
theorem Upd.more {I : List Nat} {F : List DN} {n n' : Nat} {ops : List Op} {I' : List Nat} {F' : List DN} {J J' : List Nat} {n2 : Nat}
    (h : Upd I F n ops I' F' n') (nd : (I ++ J).Nodup) (lt : ∀ x ∈ I ++ J, x < n) (l : n' ≤ n2) (nJ : J'.Nodup)
    (oJ : ∀ x ∈ J', x ∈ J ∨ (n' ≤ x ∧ x < n2)) : Upd (I ++ J) F n ops (I' ++ J') F' n2 := by
  have l1 := h.le
  refine ⟨by omega, ?_, ?_, ?_, ?_, h.shp⟩
  · rw [List.nodup_append]
    refine ⟨h.nd, nJ, fun x hx y hy e => ?_⟩
    subst e
    rcases h.own x hx with a | a <;> rcases oJ x hy with b | b
    · exact (List.nodup_append.1 nd).2.2 x a x b rfl
    · have := lt x (List.mem_append_left _ a); omega
    · have := lt x (List.mem_append_right _ b); omega
    · omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases h.own x hx with a | a
      · exact .inl (List.mem_append_left _ a)
      · exact .inr ⟨a.1, by omega⟩
    · rcases oJ x hx with a | a
      · exact .inl (List.mem_append_right _ a)
      · exact .inr ⟨by omega, a.2⟩
  · intro x hx
    rcases h.tch x hx with a | a
    · exact .inl (List.mem_append_left _ a)
    · exact .inr ⟨a.1, by omega⟩
  · intro x hx; exact List.mem_append_left _ (h.sub x hx)

/-- **A settlement changes the document at the place of what waits for it**: the nodes in the document are those of the
    instances again. -/
theorem setL_upd (a : Name) (v : Val) : ∀ (is : List Inst) (n : Nat), Good is n → Chg is n (setL a v is n) := by
  intro is
  induction is using Inst.ind with
  | nil => intro n g; exact .refl g.ok
  | text i j s sl is ih =>
    intro n g
    refine .cons g ?_ (ih _)
    obtain ⟨nd, lt⟩ := g.one
    simp only [idsI] at nd lt
    simp only [setN]
    split
    · exact .data nd lt
    · exact .refl ⟨nd, lt, by simp [idsF, idsT, view, idsI]⟩
  | el i t as sl cs is h ih =>
    intro n g
    refine .cons g ?_ (ih _)
    obtain ⟨nd, lt⟩ := g.one
    simp only [idsI] at nd lt
    have k := Upd.kids (t := t) (as := as) nd lt (h n ⟨(List.nodup_cons.1 nd).2, fun x hx => lt x (.tail _ hx)⟩)
    simp only [setN]
    split
    · have g := k.good ⟨nd, lt, by have := view_ids cs; simp [idsF, idsT]; grind⟩
      exact k.trans (.attrs g.nd g.lt (view_ids _))
    · exact k
  | grp o c m cs is h ih =>
    intro n g
    refine .cons g ?_ (ih _)
    obtain ⟨nd, lt⟩ := g.one
    exact .between nd lt (view_ids cs) (h n (mid nd lt))
  | held o c b body X is ih =>
    intro n g
    refine .cons g ?_ (ih _)
    obtain ⟨nd, lt⟩ := g.one
    have rf : Upd (idsI (.held o c b body X)) (view (.held o c b body X)) n [] (idsI (.held o c b body X)) (view (.held o c b body X)) n :=
      .refl ⟨nd, lt, by simp [view, idsI, idsF, idsT, idsF_append]⟩
    simp only [setN]
    split
    · split
      · rename_i ks n' ops hc
        obtain ⟨Y, e, u⟩ := claimL_upd _ _ _ _ hc
        simp only [List.append_nil] at e; subst e
        have := mid nd lt
        exact .between nd lt (fun _ h => h) (u ⟨this.1, this.2, fun _ h => h⟩)
      · exact rf
    · exact rf
  | wait o c b body is ih =>
    intro n g
    refine .cons g ?_ (ih _)
    obtain ⟨nd, lt⟩ := g.one
    simp only [setN]
    split
    · obtain ⟨h1, h2, h3⟩ := mkL_fresh (body v) n
      have h := Upd.insert (m := bO) (lt o (by simp [idsI])) h1 h2 h3 (view_ids _)
      have := Upd.app (I := [o]) (J := [c]) (F := [.com o bO]) (G := [.com c bC]) (by simpa [idsI] using nd) (by simpa [idsI] using lt)
        (by simp [idsF, idsT]) h (.com c bC (Nat.lt_of_lt_of_le (lt c (by simp [idsI])) h1))
      simpa [idsI, view] using this
    · exact .refl ⟨nd, lt, by simp [view, idsI, idsF, idsT]⟩
  | todo o c ks ct is h ih =>
    intro n g
    refine .cons g ?_ (ih _)
    obtain ⟨nd, lt⟩ := g.one
    exact .between nd lt (view_ids ks) (h n (mid nd lt))
  | apart o c ks ms is h h' ih =>
    intro n g
    refine .cons g ?_ (ih _)
    obtain ⟨nd, lt⟩ := g.one
    simp only [idsI] at nd lt
    have nd1 := List.nodup_append.1 nd
    have lt1 : ∀ x ∈ o :: idsL ks ++ [c], x < n := fun x hx => lt x (List.mem_append_left _ hx)
    have k1 := Upd.between (m := pO) nd1.1 lt1 (view_ids ks) (h n (mid nd1.1 lt1))
    have k2 := h' (setL a v ks n).n ⟨nd1.2.1, fun x hx => Nat.lt_of_lt_of_le (lt x (List.mem_append_right _ hx)) k1.le⟩
    have k := k1.more nd lt k2.le k2.nd k2.own
    have g := k.good ⟨nd, lt, by have := view_ids [.apart o c ks ms]; simpa [viewL, idsL, view, idsI] using this⟩
    exact k.trans (reveal_upd g.nd g.lt)

/-- **The microtask changes the document at the place of the boundaries** that wait for it. -/
theorem micL_upd : ∀ (is : List Inst) (n : Nat), Good is n → Chg is n (micL is n) := by
  intro is
  have same : ∀ {x : Inst} {is : List Inst} {n : Nat}, Good (x :: is) n → Upd (idsI x) (view x) n [] (idsI x) (view x) n := by
    intro x is n g
    obtain ⟨nd, lt⟩ := g.one
    exact .refl ⟨nd, lt, by have := view_ids [x]; simpa [viewL, idsL] using this⟩
  induction is using Inst.ind with
  | nil => intro n g; exact .refl g.ok
  | text i j s sl is ih => intro n g; exact .cons g (by simpa only [micN] using same g) (ih _)
  | el i t as sl cs is h ih =>
    intro n g
    refine .cons g ?_ (ih _)
    obtain ⟨nd, lt⟩ := g.one
    simp only [idsI] at nd lt
    exact .kids nd lt (h n ⟨(List.nodup_cons.1 nd).2, fun x hx => lt x (.tail _ hx)⟩)
  | grp o c m cs is h ih =>
    intro n g
    refine .cons g ?_ (ih _)
    obtain ⟨nd, lt⟩ := g.one
    exact .between nd lt (view_ids cs) (h n (mid nd lt))
  | held o c b body X is ih => intro n g; exact .cons g (by simpa only [micN] using same g) (ih _)
  | wait o c b body is ih => intro n g; exact .cons g (by simpa only [micN] using same g) (ih _)
  | todo o c ks ct is h ih =>
    intro n g
    refine .cons g ?_ (ih _)
    obtain ⟨nd, lt⟩ := g.one
    simp only [idsI] at nd lt
    have k1 := Upd.between (m := pO) nd lt (view_ids ks) (h n (mid nd lt))
    obtain ⟨h1, h2, h3⟩ := mkL_fresh ct (micL ks n).n
    have k := k1.more (J := []) (by simpa using nd) (by simpa using lt) h1 h2 fun x hx => .inr (h3 x hx)
    simp only [List.append_nil] at k
    have g := k.good ⟨nd, lt, by have := view_ids [.todo o c ks ct]; simpa [viewL, idsL, view, idsI] using this⟩
    exact k.trans (reveal_upd g.nd g.lt)
  | apart o c ks ms is h _ ih =>
    intro n g
    refine .cons g ?_ (ih _)
    obtain ⟨nd, lt⟩ := g.one
    simp only [idsI] at nd lt
    have nd1 := List.nodup_append.1 nd
    have lt1 : ∀ x ∈ o :: idsL ks ++ [c], x < n := fun x hx => lt x (List.mem_append_left _ hx)
    have k1 := Upd.between (m := pO) nd1.1 lt1 (view_ids ks) (h n (mid nd1.1 lt1))
    exact k1.more nd lt (Nat.le_refl _) nd1.2.1 fun x hx => .inl hx

end SvelteSSR.Pkg08Async10
