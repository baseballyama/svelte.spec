/-
  Annex D.7 (SvelteSSR), work package 00-front-24: the [[Reactions]] of the signals and the order of eager blocks
  (conformance.runtime.client).

  `Sto.ed` holds the [[Reactions]] of all signals. `sync_mem`: after each step the lists are exactly the pairs that the effects of the
  component need, themselves and through deriveds. `sync_split`: what stays keeps its order, what is new comes after it. `sync_nodup`:
  no pair is there twice.

  `eager_mem`: MarkReactions, which goes through these lists (`Sto.walk`), finds every block that the writes of an effect reach, so
  no block that waits is missing in the list that RunEagerBlocks goes through (`eager_turn`, `eager_step`).
-/
import SvelteSSR.Pkg00Front22Run

namespace SvelteSSR.Pkg00Front24

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front22

set_option autoImplicit false

/-! ## The lists -/

/-- The pairs that `Sto.sync` appends. -/
def fresh (S : Sto) (n : Nd) : Edges :=
  let w := n.links S
  let kept := S.ed.filter (w.contains ·)
  let new := (w.filter (!kept.contains ·)).eraseDups
  let old : CE × Rn → Bool := fun e => match e.2 with | .der d => S.ed.any (·.1 == d) | _ => false
  new.filter old ++ new.filter (!old ·)

/-- What stays in the [[Reactions]] keeps its order, and what is new is appended (sec-commitdependencies, sec-removereaction). -/
theorem sync_split (S : Sto) (n : Nd) : (S.sync n).ed = S.ed.filter ((n.links S).contains ·) ++ fresh S n := rfl

theorem mem_eraseDups {α : Type} [BEq α] [LawfulBEq α] {a : α} {l : List α} : a ∈ l.eraseDups ↔ a ∈ l := by
  exact List.mem_eraseDups

theorem fresh_mem {S : Sto} {n : Nd} {e : CE × Rn} : e ∈ fresh S n ↔ e ∈ n.links S ∧ e ∉ S.ed := by
  simp only [fresh, List.mem_append, List.mem_filter, mem_eraseDups]
  constructor
  · rintro (⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩) <;>
      exact ⟨h1, fun h => by simp [h, h1] at h2⟩
  · rintro ⟨h1, h2⟩
    generalize (match e.2 with | .der d => S.ed.any (·.1 == d) | _ => false : Bool) = o
    cases o
    · right; exact ⟨⟨h1, by simp [h2]⟩, rfl⟩
    · left; exact ⟨⟨h1, by simp [h2]⟩, rfl⟩

/-- **The lists hold exactly the reactions that the component needs** (sec-reactivity-sources, sec-commitdependencies): a reaction is
    in the [[Reactions]] of a signal after a step if and only if an effect of the component read the signal, or a derived that an
    effect of the component keeps connected did. -/
theorem sync_mem {S : Sto} {n : Nd} {e : CE × Rn} : e ∈ (S.sync n).ed ↔ e ∈ n.links S := by
  rw [sync_split, List.mem_append, List.mem_filter, fresh_mem, List.contains_iff_mem]
  constructor
  · rintro (h | h)
    · exact h.2
    · exact h.1
  · intro h
    by_cases h' : e ∈ S.ed
    · exact .inl ⟨h', h⟩
    · exact .inr ⟨h, h'⟩

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, nodup_eraseDups n _ (Nat.le_trans (List.length_filter_le _ _) (by simpa using h))⟩
    rw [mem_eraseDups]; simp

/-- No reaction is in a list twice. -/
theorem sync_nodup {S : Sto} (n : Nd) (h : S.ed.Nodup) : (S.sync n).ed.Nodup := by
  rw [sync_split, List.nodup_append]
  refine ⟨h.filter _, ?_, fun a ha b hb e => (fresh_mem.mp hb).2 (e ▸ (List.mem_filter.mp ha).1)⟩
  have hn : ((n.links S).filter (!(S.ed.filter ((n.links S).contains ·)).contains ·)).eraseDups.Nodup := nodup_eraseDups _ _ (Nat.le_refl _)
  refine List.nodup_append.mpr ⟨hn.filter _, hn.filter _, fun a ha b hb e => ?_⟩
  subst e
  have h1 := (List.mem_filter.mp ha).2; have h2 := (List.mem_filter.mp hb).2
  simp [h1] at h2

/-! ## The walk of MarkReactions -/

theorem mem_rs {S : Sto} {c : CE} {r : Rn} : r ∈ S.rs c ↔ (c, r) ∈ S.ed := by
  simp only [Sto.rs, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩; split at h <;> simp_all; rename_i h'; rw [← h', ← h]; exact he
  · intro h; exact ⟨_, h, by simp⟩

theorem walk_der {S : Sto} {n : Nat} {c d : CE} {b : BName} (h : (c, .der d) ∈ S.ed) (hb : b ∈ S.walk n d) : b ∈ S.walk (n + 1) c := by
  simp only [Sto.walk, List.mem_flatMap]
  exact ⟨.der d, mem_rs.mpr h, hb⟩

theorem walk_blk {S : Sto} {c : CE} {b : BName} (n : Nat) (h : (c, .blk b) ∈ S.ed) : b ∈ S.walk (n + 1) c := by
  simp only [Sto.walk, List.mem_flatMap]
  exact ⟨.blk b, mem_rs.mpr h, by simp⟩

theorem walk_mono {S : Sto} {b : BName} : ∀ {n m : Nat} {c : CE}, n ≤ m → b ∈ S.walk n c → b ∈ S.walk m c
  | 0, _, _, _, h => by simp [Sto.walk] at h
  | n + 1, 0, _, h, _ => by omega
  | n + 1, m + 1, c, hm, h => by
    simp only [Sto.walk, List.mem_flatMap] at h ⊢
    obtain ⟨r, hr, h⟩ := h
    refine ⟨r, hr, ?_⟩
    cases r with
    | blk _ => exact h
    | eff _ _ _ => exact h
    | der d => exact walk_mono (by omega) h

theorem newest_le {ns : List Nat} {n : Nat} (h : n ∈ ns) : n ≤ newest ns := by
  induction ns with
  | nil => cases h
  | cons a as ih =>
    simp only [newest, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem depth_top {S : Sto} {c d : CE} (h : (c, .der d) ∈ S.ed) : d.depth ≤ S.top :=
  newest_le (List.mem_map.mpr ⟨_, h, rfl⟩)

/-- `c` has a change behind it: MarkReactions of one of `ws` reaches `c` after `c.depth` lists. -/
def Way (S : Sto) (ws : List CE) (c : CE) : Prop :=
  (∃ x, (x, Rn.der c) ∈ S.ed) ∧ ∃ w ∈ ws, ∀ n b, b ∈ S.walk n c → b ∈ S.walk (n + c.depth) w

theorem lookup_app {α β : Type} [BEq α] {a : α} {l m : List (α × β)} : (l ++ m).lookup a = (l.lookup a).or (m.lookup a) := by
  exact List.lookup_append

/-- The pairs of the deriveds in an expression are in the lists. -/
def Has (S : Sto) (T : List (CE × Edges)) (c : CE) : Prop := ∀ x ∈ (T.lookup c).getD [], x ∈ S.ed

theorem key_eq (S : Sto) (ws : List CE) : ∀ (e c : CE), ((hitT S ws e).lookup c).isSome = ((conT S e).lookup c).isSome
  | .lit _, _ | .get _, _ => rfl
  | .memo s e, c => by
    unfold hitT conT
    split
    · rfl
    · simp only [List.lookup_cons]; split
      · rfl
      · exact key_eq S ws e c
  | .prop e, c | .nth e _, c | .un _ e, c => key_eq S ws e c
  | .add a b, c | .cat a b, c | .eq a b, c => by
    unfold hitT conT; rw [lookup_app, lookup_app, Option.isSome_or, Option.isSome_or, key_eq S ws a, key_eq S ws b]
  | .cond c' a b, c => by
    unfold hitT conT
    simp only [lookup_app, Option.isSome_or, key_eq S ws a, key_eq S ws b, key_eq S ws c']

theorem has_two {S : Sto} {T T' : List (CE × Bool)} {U U' : List (CE × Edges)} {c : CE} (hk : (T.lookup c).isSome = (U.lookup c).isSome)
    (h : (T ++ T').lookup c = some true) (hc : Has S (U ++ U') c) :
    T.lookup c = some true ∧ Has S U c ∨ T'.lookup c = some true ∧ Has S U' c := by
  unfold Has at hc ⊢
  rw [lookup_app] at h hc
  cases h1 : T.lookup c with
  | some x =>
    rw [h1] at h hk
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hk.symm
    rw [hy] at hc
    exact .inl ⟨by simpa using h, by rw [hy]; exact hc⟩
  | none =>
    rw [h1] at h hk
    have hy : U.lookup c = none := by rw [← Option.not_isSome_iff_eq_none, ← hk]; simp
    rw [hy] at hc
    exact .inr ⟨h, hc⟩

theorem sigs_way {S : Sto} (ws : List CE) : ∀ (e c : CE), (hitT S ws e).lookup c = some true → Has S (conT S e) c → Way S ws c ∧ c.depth ≤ e.depth
  | .lit _, _, h, _ | .get _, _, h, _ => by simp [hitT] at h
  | .memo s e, c, h, hc => by
    unfold hitT at h; unfold Has conT at hc
    split at h
    · simp at h
    · rename_i hs
      simp only [hs, Bool.false_eq_true, ite_false] at hc
      simp only [List.lookup_cons] at h hc
      split at h
      · rename_i he
        have he : c = .memo s e := by simpa using he
        subst he
        simp only [beq_self_eq_true, Option.getD_some, List.mem_flatMap] at hc
        obtain ⟨d, hd, h⟩ := List.any_eq_true.mp (Option.some.inj h)
        have h0 : (d.1, Rn.der (.memo s e)) ∈ S.ed := hc _ ⟨d, hd, by simp⟩
        refine ⟨⟨⟨_, h0⟩, ?_⟩, Nat.le_refl _⟩
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        · exact ⟨d.1, by simpa using h, fun n b hb => walk_mono (by simp [CE.depth]) (walk_der h0 hb)⟩
        · have h' : (hitT S ws e).lookup d.1 = some true := by
            cases hq : (hitT S ws e).lookup d.1 with
            | none => simp [hq] at h
            | some x => simpa [hq] using h
          obtain ⟨⟨_, w, hw, hn⟩, hd'⟩ := sigs_way ws e d.1 h' fun x hx => hc x ⟨d, hd, by simp [hx]⟩
          exact ⟨w, hw, fun n b hb => walk_mono (by simp [CE.depth]; omega) (hn (n + 1) b (walk_der h0 hb))⟩
      · rename_i he
        have he : (c == CE.memo s e) = false := by simpa using he
        rw [he] at hc
        have := sigs_way ws e c h hc
        exact ⟨this.1, Nat.le_trans this.2 (by simp [CE.depth])⟩
  | .prop e, c, h, hc | .nth e _, c, h, hc | .un _ e, c, h, hc => sigs_way ws e c h hc
  | .add a b, c, h, hc | .cat a b, c, h, hc | .eq a b, c, h, hc => by
    have key := key_eq S ws a c
    rcases has_two key h hc with ⟨h, hc⟩ | ⟨h, hc⟩
    · have := sigs_way ws a c h hc; exact ⟨this.1, Nat.le_trans this.2 (Nat.le_max_left _ _)⟩
    · have := sigs_way ws b c h hc; exact ⟨this.1, Nat.le_trans this.2 (Nat.le_max_right _ _)⟩
  | .cond c' a b, c, h, hc => by
    have key : ((hitT S ws c' ++ hitT S ws a).lookup c).isSome = ((conT S c' ++ conT S a).lookup c).isSome := by
      simp only [lookup_app, Option.isSome_or, key_eq S ws]
    rcases has_two key h hc with ⟨h, hc⟩ | ⟨h, hc⟩
    · rcases has_two (key_eq S ws c' c) h hc with ⟨h, hc⟩ | ⟨h, hc⟩
      · have := sigs_way ws c' c h hc; exact ⟨this.1, Nat.le_trans this.2 (by simp [CE.depth]; omega)⟩
      · have := sigs_way ws a c h hc; exact ⟨this.1, Nat.le_trans this.2 (by simp [CE.depth]; omega)⟩
    · have := sigs_way ws b c h hc; exact ⟨this.1, Nat.le_trans this.2 (by simp [CE.depth]; omega)⟩

/-- **MarkReactions finds what a write reaches** (sec-markreactions): a block that read a signal which one of the writes reaches, itself
    or through deriveds, is in the order of eager blocks. -/
theorem eager_mem {S : Sto} {ws : List CE} {e : CE} {ds : Deps} {b : BName} (h : hits S ws e ds = true)
    (h1 : ∀ x ∈ touchE S e ds, x ∈ S.ed) (h2 : ∀ x ∈ linkE (.blk b) ds, x ∈ S.ed) : b ∈ S.eager ws := by
  obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
  have hb : (d.1, Rn.blk b) ∈ S.ed := h2 _ (List.mem_map.mpr ⟨d, hd, rfl⟩)
  simp only [Sto.eager, List.mem_flatMap]
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact ⟨d.1, by simpa using h, walk_blk _ hb⟩
  · have h' : (hitT S ws e).lookup d.1 = some true := by
      cases hq : (hitT S ws e).lookup d.1 with
      | none => simp [hq] at h
      | some x => simpa [hq] using h
    obtain ⟨⟨⟨x, hx⟩, w, hw, hn⟩, _⟩ := sigs_way ws e d.1 h' fun x hx => h1 x (List.mem_flatMap.mpr ⟨d, hd, hx⟩)
    exact ⟨w, hw, walk_mono (by have := depth_top hx; omega) (hn 1 b (walk_blk 0 hb))⟩

/-! ## The blocks of the tree -/

/-- The pairs of a node are in the lists. -/
def In (S : Sto) (x : Edges × Edges) : Prop := (∀ e ∈ x.1, e ∈ S.ed) ∧ ∀ e ∈ x.2, e ∈ S.ed

theorem in_app {S : Sto} {x y : Edges × Edges} (h : In S (x.1 ++ y.1, x.2 ++ y.2)) : In S x ∧ In S y :=
  ⟨⟨fun e he => h.1 e (List.mem_append_left _ he), fun e he => h.2 e (List.mem_append_left _ he)⟩,
    ⟨fun e he => h.1 e (List.mem_append_right _ he), fun e he => h.2 e (List.mem_append_right _ he)⟩⟩

theorem mark_eag {S : Sto} {ws : List CE} {e : CE} {x : Eff} (h : (x.mark .user true S ws e).eag = some 1) :
    x.eag = some 1 ∨ hits S ws e x.deps = true := by
  unfold Eff.mark at h
  split at h
  · exact .inr ‹_›
  · exact .inl h

theorem blk_in {S : Sto} {b : Blk} {L L' : Path} {env : Env} {born n : Nat} {p : Bool} {r : Rec} {items : List Nd}
    (h : In S ((Nd.blk b L' env n p r items).edges S L born)) :
    (∀ x ∈ touchE S r.e r.x.deps, x ∈ S.ed) ∧ (∀ x ∈ linkE (.blk (L', n)) r.x.deps, x ∈ S.ed) ∧ ∀ x ∈ edgesI S L' items, x ∈ S.ed :=
  ⟨fun x hx => h.1 x (by simp [Nd.edges, hx]), fun x hx => h.1 x (by simp [Nd.edges, hx]), fun x hx => h.1 x (by simp [Nd.edges, hx])⟩

mutual
/-- After the marks of the writes `ws` a block waits for RunEagerBlocks only if it waited before or MarkReactions finds it. -/
theorem eags_mark {S : Sto} {ws : List CE} {m : Mk} (hm : m.b = (markM .user S ws).b) {b : BName} : ∀ (n : Nd) (L : Path) (born : Nat),
    In S (n.edges S L born) → b ∈ (n.map m).eags → b ∈ n.eags ∨ b ∈ S.eager ws
  | .text _, _, _, _, h => by simp [Nd.map, Nd.eags] at h
  | .el _ _ _ kids, L, born, hi, h => by
    refine eags_markL hm kids L born 0 ⟨hi.1, fun e he => hi.2 e ?_⟩ h
    simp [Nd.edges, he]
  | .blk _ L' _ n _ r items, L, born, hi, h => by
    obtain ⟨h1, h2, h3⟩ := blk_in hi
    simp only [Nd.map, Nd.eags, List.mem_append] at h ⊢
    rcases h with h | h
    · split at h
      · rename_i he
        rw [hm] at he
        rcases mark_eag he with he | he
        · left; left; rw [ite_eq_left he]; exact h
        · right; rw [List.mem_singleton.mp h]; exact eager_mem he h1 h2
      · cases h
    · rcases eags_markI hm items L' h3 h with h | h
      · exact .inl (.inr h)
      · exact .inr h
  | .item k n _ hs kids, L, born, hi, h => by
    simp only [Nd.map, Nd.eags] at h ⊢
    split at h
    · cases h
    · rename_i he
      simp only [he, Bool.false_eq_true, ite_false]
      exact eags_markL hm kids (L ++ [k]) n 0 ⟨fun e he => hi.1 e (by simp [Nd.edges, he]), fun e he => hi.1 e (by simp [Nd.edges, he])⟩ h
  | .inst L' n _ tpl _, L, born, hi, h =>
    eags_markL hm tpl L' n 0 ⟨fun e he => hi.1 e (by simp [Nd.edges, he]), fun e he => hi.1 e (by simp [Nd.edges, he])⟩ h

theorem eags_markL {S : Sto} {ws : List CE} {m : Mk} (hm : m.b = (markM .user S ws).b) {b : BName} : ∀ (ns : List Nd) (L : Path) (born i : Nat),
    In S (edgesL S L born i ns) → b ∈ eagsL (mapL m ns) → b ∈ eagsL ns ∨ b ∈ S.eager ws
  | [], _, _, _, _, h => by cases h
  | n :: ns, L, born, i, hi, h => by
    obtain ⟨h1, h2⟩ := in_app hi
    simp only [mapL, eagsL, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases eags_mark hm n _ born h1 h with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · rcases eags_markL hm ns L born (i + 1) h2 h with h | h
      · exact .inl (.inr h)
      · exact .inr h

theorem eags_markI {S : Sto} {ws : List CE} {m : Mk} (hm : m.b = (markM .user S ws).b) {b : BName} : ∀ (ns : List Nd) (L : Path),
    (∀ e ∈ edgesI S L ns, e ∈ S.ed) → b ∈ eagsL (mapL m ns) → b ∈ eagsL ns ∨ b ∈ S.eager ws
  | [], _, _, h => by cases h
  | n :: ns, L, hi, h => by
    simp only [mapL, eagsL, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases eags_mark hm n L 0 ⟨fun e he => hi e (by simp [edgesI, he]), fun e he => hi e (by simp [edgesI, he])⟩ h with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · rcases eags_markI hm ns L (fun e he => hi e (by simp [edgesI, he])) h with h | h
      · exact .inl (.inr h)
      · exact .inr h
end

theorem skip_eags {f : Nat → Bool} {m : Mk} {P : Prop} {b : BName} : ∀ (ns : List Nd),
    (∀ n ∈ ns, b ∈ (n.map m).eags → b ∈ n.eags ∨ P) → (∀ n ∈ ns, ∀ k born s h kids, n = .item k born s h kids → b ∈ eagsL (mapL m kids) → b ∈ eagsL kids ∨ P) →
    b ∈ eagsL ((mapL m ns).map fun n => n.skipIf (f n.key)) → b ∈ eagsL (ns.map fun n => n.skipIf (f n.key)) ∨ P
  | [], _, _, h => by cases h
  | n :: ns, h1, h2, h => by
    simp only [mapL, List.map_cons, eagsL, List.mem_append] at h ⊢
    rcases h with h | h
    · cases n with
      | item k born s hh kids =>
        simp only [Nd.map, Nd.skipIf, Nd.key, Nd.eags] at h ⊢
        split at h
        · cases h
        · rename_i he
          simp only [he, Bool.false_eq_true, ite_false]
          rcases h2 _ (.head _) k born s hh kids rfl h with h | h
          · exact .inl (.inl h)
          · exact .inr h
      | text _ | el _ _ _ _ | blk _ _ _ _ _ _ _ | inst _ _ _ _ _ =>
        rcases h1 _ (.head _) h with h | h
        · exact .inl (.inl h)
        · exact .inr h
    · rcases skip_eags ns (fun n hn => h1 n (.tail _ hn)) (fun n hn => h2 n (.tail _ hn)) h with h | h
      · exact .inl (.inr h)
      · exact .inr h

theorem edgesI_mem {S : Sto} {L : Path} : ∀ {ns : List Nd} {n : Nd}, n ∈ ns → (∀ e ∈ edgesI S L ns, e ∈ S.ed) → In S (n.edges S L 0)
  | m :: ns, n, h, hi => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨fun e he => hi e (by simp [edgesI, he]), fun e he => hi e (by simp [edgesI, he])⟩
    · exact edgesI_mem h fun e he => hi e (by simp [edgesI, he])

theorem eagsL_append : ∀ a b : List Nd, eagsL (a ++ b) = eagsL a ++ eagsL b
  | [], _ => rfl
  | n :: a, b => by simp only [List.cons_append, eagsL, eagsL_append a b, List.append_assoc]

mutual
/-- The same for the re-run of a block: what waits after its marks waited before them or is found by MarkReactions. -/
theorem eags_stp {S : Sto} {k b : BName} : ∀ (n : Nd) (L : Path) (born : Nat) (q : Res Nd), In S (n.edges S L born) → stp (some k) S n = some q →
    ∀ ws, b ∈ (q.n (markM .user S ws)).eags → b ∈ (q.n .id).eags ∨ b ∈ S.eager ws
  | .text _, _, _, _, _, hs, _, _ => by simp [stp] at hs
  | .el _ _ _ kids, L, born, q, hi, hs, ws, h => by
    simp only [stp, Option.isSome_some, ite_true, Option.map_eq_some_iff] at hs
    obtain ⟨q0, h1, rfl⟩ := hs
    refine eags_stpL kids L born 0 q0 ⟨hi.1, fun e he => hi.2 e ?_⟩ h1 ws h
    simp [Nd.edges, he]
  | .blk b' L' env n p r items, L, born, q, hi, hs, ws, h => by
    obtain ⟨h1, h2, h3⟩ := blk_in hi
    simp only [stp] at hs
    split at hs
    · cases hs
      simp only [runB, ite_true, Nd.eags, List.mem_append, eagsL_append, map_idL] at h ⊢
      rcases h with h | h | h
      · exact .inl (.inl h)
      · rcases skip_eags (f := fun k => !(b'.keys (Pkg00Front22.run r.e S).2.1.v).contains k) (P := b ∈ S.eager ws) items (fun n hn => eags_mark rfl n L' 0 (edgesI_mem hn h3))
          (fun n hn k' born' s hh kids he => by
            have := edgesI_mem hn h3; subst he
            exact eags_markL rfl kids (L' ++ [k']) born' 0 ⟨fun e he => this.1 e (by simp [Nd.edges, he]), fun e he => this.1 e (by simp [Nd.edges, he])⟩) h with h | h
        · exact .inl (.inr (.inl h))
        · exact .inr h
      · exact .inl (.inr (.inr h))
    · simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at hs
      obtain ⟨q0, hq, rfl⟩ := hs
      simp only [Nd.eags, List.mem_append] at h ⊢
      rcases h with h | h
      · split at h
        · rename_i he
          rcases mark_eag he with he | he
          · left; left; rw [show Mk.id.b r = r from rfl, ite_eq_left he]; exact h
          · right; rw [List.mem_singleton.mp h]; exact eager_mem he h1 h2
        · cases h
      · rcases eags_stpI items L' q0 h3 hq ws h with h | h
        · exact .inl (.inr h)
        · exact .inr h
  | .item k' n s hh kids, L, born, q, hi, hs, ws, h => by
    simp only [stp] at hs
    split at hs
    · cases hs
    · rename_i he
      obtain ⟨q0, hq, rfl⟩ := Option.map_eq_some_iff.mp hs
      simp only [Nd.eags, he, Bool.false_eq_true, ite_false] at h ⊢
      exact eags_stpL kids (L ++ [k']) n 0 q0 ⟨fun e he => hi.1 e (by simp [Nd.edges, he]), fun e he => hi.1 e (by simp [Nd.edges, he])⟩ hq ws h
  | .inst L' n _ tpl _, L, born, q, hi, hs, ws, h => by
    simp only [stp, Option.isSome_some, ite_true] at hs
    split at hs
    · rename_i q0 hq; cases hs
      exact eags_stpL tpl L' n 0 q0 ⟨fun e he => hi.1 e (by simp [Nd.edges, he]), fun e he => hi.1 e (by simp [Nd.edges, he])⟩ hq ws h
    · cases hs

theorem eags_stpL {S : Sto} {k b : BName} : ∀ (ns : List Nd) (L : Path) (born i : Nat) (q : Res (List Nd)), In S (edgesL S L born i ns) →
    stpL (some k) S ns = some q → ∀ ws, b ∈ eagsL (q.n (markM .user S ws)) → b ∈ eagsL (q.n .id) ∨ b ∈ S.eager ws
  | [], _, _, _, _, _, hs, _, _ => by simp [stpL] at hs
  | n :: ns, L, born, i, q, hi, hs, ws, h => by
    obtain ⟨h1, h2⟩ := in_app hi
    simp only [stpL] at hs
    split at hs
    · rename_i q0 hq; cases hs
      simp only [eagsL, List.mem_append, map_idL] at h ⊢
      rcases h with h | h
      · rcases eags_stp n _ born q0 h1 hq ws h with h | h
        · exact .inl (.inl h)
        · exact .inr h
      · rcases eags_markL rfl ns L born (i + 1) h2 h with h | h
        · exact .inl (.inr h)
        · exact .inr h
    · obtain ⟨q0, hq, rfl⟩ := Option.map_eq_some_iff.mp hs
      simp only [eagsL, List.mem_append, map_id] at h ⊢
      rcases h with h | h
      · rcases eags_mark rfl n _ born h1 h with h | h
        · exact .inl (.inl h)
        · exact .inr h
      · rcases eags_stpL ns L born (i + 1) q0 h2 hq ws h with h | h
        · exact .inl (.inr h)
        · exact .inr h

theorem eags_stpI {S : Sto} {k b : BName} : ∀ (ns : List Nd) (L : Path) (q : Res (List Nd)), (∀ e ∈ edgesI S L ns, e ∈ S.ed) →
    stpL (some k) S ns = some q → ∀ ws, b ∈ eagsL (q.n (markM .user S ws)) → b ∈ eagsL (q.n .id) ∨ b ∈ S.eager ws
  | [], _, _, _, hs, _, _ => by simp [stpL] at hs
  | n :: ns, L, q, hi, hs, ws, h => by
    have h1 : In S (n.edges S L 0) := edgesI_mem (.head _) hi
    have h2 : ∀ e ∈ edgesI S L ns, e ∈ S.ed := fun e he => hi e (by simp [edgesI, he])
    simp only [stpL] at hs
    split at hs
    · rename_i q0 hq; cases hs
      simp only [eagsL, List.mem_append, map_idL] at h ⊢
      rcases h with h | h
      · rcases eags_stp n _ 0 q0 h1 hq ws h with h | h
        · exact .inl (.inl h)
        · exact .inr h
      · rcases eags_markI rfl ns L h2 h with h | h
        · exact .inl (.inr h)
        · exact .inr h
    · obtain ⟨q0, hq, rfl⟩ := Option.map_eq_some_iff.mp hs
      simp only [eagsL, List.mem_append, map_id] at h ⊢
      rcases h with h | h
      · rcases eags_mark rfl n _ 0 h1 h with h | h
        · exact .inl (.inl h)
        · exact .inr h
      · rcases eags_stpI ns L q0 h2 hq ws h with h | h
        · exact .inl (.inr h)
        · exact .inr h
end

theorem con_ed (S : Sto) (ed : Edges) : ∀ e : CE, conT { S with ed := ed } e = conT S e
  | .lit _ | .get _ => rfl
  | .memo s e => by unfold conT; rw [con_ed S ed e]
  | .prop e | .nth e _ | .un _ e => con_ed S ed e
  | .add a b | .cat a b | .eq a b => by unfold conT; rw [con_ed S ed a, con_ed S ed b]
  | .cond c a b => by unfold conT; rw [con_ed S ed a, con_ed S ed b, con_ed S ed c]

theorem touch_ed (S : Sto) (ed : Edges) (e : CE) (ds : Deps) : touchE { S with ed := ed } e ds = touchE S e ds := by
  unfold touchE; rw [con_ed]

theorem edgesOf_ed {α : Type} (S : Sto) (ed : Edges) (L : Path) (born : Nat) (f : α → CE × Eff) : ∀ (j : Nat) (xs : List α),
    edgesOf { S with ed := ed } L born f j xs = edgesOf S L born f j xs
  | _, [] => rfl
  | j, x :: xs => by simp only [edgesOf, touch_ed, edgesOf_ed S ed L born f (j + 1) xs]

mutual
theorem edges_ed (S : Sto) (ed : Edges) : ∀ (n : Nd) (L : Path) (born : Nat), n.edges { S with ed := ed } L born = n.edges S L born
  | .text _, _, _ => by simp only [Nd.edges, edgesOf_ed]
  | .el _ _ _ kids, L, born => by simp only [Nd.edges, edgesOf_ed, edgesL_ed S ed kids]
  | .blk _ _ _ _ _ _ items, _, _ => by simp only [Nd.edges, touch_ed, edgesI_ed S ed items]
  | .item _ _ _ _ kids, _, _ => by simp only [Nd.edges, edgesL_ed S ed kids]
  | .inst _ _ _ tpl _, _, _ => by simp only [Nd.edges, edgesOf_ed, edgesL_ed S ed tpl]

theorem edgesL_ed (S : Sto) (ed : Edges) : ∀ (ns : List Nd) (L : Path) (born i : Nat), edgesL { S with ed := ed } L born i ns = edgesL S L born i ns
  | [], _, _, _ => rfl
  | n :: ns, L, born, i => by simp only [edgesL, edges_ed S ed n, edgesL_ed S ed ns]

theorem edgesI_ed (S : Sto) (ed : Edges) : ∀ (ns : List Nd) (L : Path), edgesI { S with ed := ed } L ns = edgesI S L ns
  | [], _ => rfl
  | n :: ns, L => by simp only [edgesI, edges_ed S ed n, edgesI_ed S ed ns]
end

theorem links_sync (S : Sto) (n : Nd) : n.links (S.sync n) = n.links S := by
  unfold Nd.links Sto.sync; rw [edges_ed]

theorem sync_in (S : Sto) (n : Nd) : In (S.sync n) (n.edges (S.sync n) [] 0) := by
  have h : ∀ e ∈ n.links (S.sync n), e ∈ (S.sync n).ed := fun e he => sync_mem.mpr (by rwa [links_sync] at he)
  exact ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩

/-- **No block that a user effect invalidates is forgotten** (step 1.d.i of sec-markreactions): each block that waits after the marks of
    the writes `ws` of a user effect waited before, or is in the list that RunEagerBlocks gets. -/
theorem eager_turn (S : Sto) (n : Nd) (s : Spec) (ran : Bool) (x : Eff) (ws : List CE) {b : BName}
    (hb : b ∈ (n.map (withE (markM .user (S.sync n) ws) s ran x)).eags) : b ∈ n.eags ∨ b ∈ (S.sync n).eager ws :=
  eags_mark (m := withE (markM .user (S.sync n) ws) s ran x) rfl n [] 0 (sync_in S n) hb

mutual
/-- After the turn of a user effect no block waits any longer (step 1.d.iv of sec-runusereffects). -/
theorem eags_calm : ∀ n : Nd, (n.map calmM).eags = []
  | .text _ => rfl
  | .el _ _ _ kids => eags_calmL kids
  | .blk _ _ _ _ _ _ items => by simp only [Nd.map, Nd.eags, eags_calmL items]; rfl
  | .item _ _ _ _ kids => by simp [Nd.map, Nd.eags, eags_calmL kids]
  | .inst _ _ _ tpl _ => eags_calmL tpl

theorem eags_calmL : ∀ ns : List Nd, eagsL (mapL calmM ns) = []
  | [] => rfl
  | n :: ns => by simp [mapL, eagsL, eags_calm n, eags_calmL ns]
end

/-- The same for the writes of a block that RunEagerBlocks runs: each block that waits then waited before, or is in what is appended to
    the list. -/
theorem eager_step (S : Sto) (n : Nd) {k b : BName} {q : Res Nd} (hq : stp (some k) (S.sync n) n = some q)
    (hb : b ∈ (q.n (markM .user (S.sync n) q.ws)).eags) : b ∈ (q.n .id).eags ∨ b ∈ (S.sync n).eager q.ws :=
  eags_stp n [] 0 q (sync_in S n) hq q.ws hb

end SvelteSSR.Pkg00Front24
