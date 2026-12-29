/-
  Annex D.1, package 00-front-35: the [[Reactions]] of the signals, and what decides whether an effect runs again, for any values
  (conformance.runtime.client).

  These are the declarations of the machine for whole components that are about its edges and its schedule, for the store of
  `Pkg00Front30Store.lean`, where a signal has a number and a program decides from values what it reads:

  | in the machine | here |
  | `conT`, `touchE`, `linkE` (`Pkg00Front22Store.lean`, `Pkg00Front22.lean`) | `con`, `needs` |
  | `Sto.sync`, `Sto.walk`, `Sto.eager` | `sync`, `walk`, `eager` |
  | `dec`, `freshT`, `selfNx` | `dec`, `freshB`, `selfNx` |
  | `sigs_way`, `eager_mem`, `con_ed` (`Pkg00Front24Reactions.lean`) | `eager_iff`; `con` does not name the lists, so `con_ed` is not needed |

  In the machine the deriveds that an effect can reach are the subterms of its expression. Here they are found in the store: `con` follows the
  dependencies of the last evaluations (sec-reconnect), and passes through each derived once. So nothing has to be known about the program, and the lists are
  right also if deriveds depend on themselves (derived.self-reference).

  * `con_closed`, `con_sound`: the pairs that an effect needs are the ones of the signals that it reads, and of all deriveds that these reach, and no others.
  * `sync_mem`: after a step the lists hold exactly the pairs that the effects need.
  * `eager_iff`: MarkReactions finds a block through these lists **if and only if** a write reaches one of its dependencies.
  * `dec_ok`, `fresh_iff`, `self_none`: IsDirty and the check after the own run of an effect are right.

  Clause references: sec-reactivity-sources, sec-commitdependencies, sec-reconnect, sec-removereaction, sec-markreactions, sec-runeagerblocks, sec-isdirty,
  sec-updatereaction.
-/
import SvelteReactivity.Pkg00Front33Mean

namespace SvelteReactivity.Pkg00Front35

open SvelteReactivity.StateExt (Prg)
open SvelteReactivity.Pkg00Front30

set_option autoImplicit false

variable {C α β : Type}

/-! ## The pairs that an effect needs -/

/-- A reaction in a [[Reactions]] list (sec-reactivity-sources): a block effect, another effect, or a derived. -/
inductive Rn (β : Type) where
  | blk (b : β)
  | eff (b : β)
  | der (d : Nat)
deriving DecidableEq, Repr

/-- A signal and a reaction in its [[Reactions]]. -/
abbrev Edge (β : Type) := Nat × Rn β

/-- The pairs of a derived: one for each dependency of its last evaluation. A source has none. -/
def own (S : Sto C) (s : Nat) : List (Edge β) := ((S.dd s).getD []).map fun d => (d.1, .der s)

/-- Reconnect (sec-reconnect), at most `n` pairs: each pair is appended, and after it the pairs of its signal, if this is a derived that was not reached
    before (`seen`). `none` if the bound is reached. -/
def con (S : Sto C) : Nat → List (Edge β) → List Nat → Option (List (Edge β))
  | _, [], _ => some []
  | 0, _ :: _, _ => none
  | n + 1, e :: es, seen => (if seen.contains e.1 then con S n es seen else con S n (own S e.1 ++ es) (e.1 :: seen)).map (e :: ·)

/-- What CommitDependencies adds for the reaction itself (step 4 of sec-commitdependencies). -/
def link (r : Rn β) (ds : Deps) : List (Edge β) := ds.map fun d => (d.1, r)

/-- The pair is one of a derived. -/
def isDer (e : Edge β) : Bool := match e.2 with
  | .der _ => true
  | _ => false

/-- All pairs that an effect with these dependencies needs: a derived that it reads is connected when it is read (step 3 of sec-get), the effect itself at the end of its run. -/
def needs (S : Sto C) (n : Nat) (r : Rn β) (ds : Deps) : Option (List (Edge β)) :=
  (con S n (link r ds) []).map fun es => es.filter isDer ++ link r ds

/-- **What is connected is closed** (sec-reconnect): with a pair of a signal, all pairs of the signal are there. -/
theorem con_closed {S : Sto C} : ∀ {n : Nat} {es r : List (Edge β)} {seen : List Nat}, con S n es seen = some r →
    (∀ e ∈ es, e ∈ r) ∧ ∀ e ∈ r, e.1 ∈ seen ∨ ∀ x ∈ own S e.1, x ∈ r
  | _, [], r, _, h => by simp only [con, Option.some.injEq] at h; subst h; simp
  | 0, _ :: _, _, _, h => by simp [con] at h
  | n + 1, e :: es, r, seen, h => by
    simp only [con, Option.map_eq_some_iff] at h
    obtain ⟨r', h, rfl⟩ := h
    split at h
    · rename_i hs
      obtain ⟨h1, h2⟩ := con_closed h
      refine ⟨fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ .head _) fun hx => .tail _ (h1 x hx), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl (by simpa using hs)
      · exact (h2 x hx).imp id fun k y hy => .tail _ (k y hy)
    · obtain ⟨h1, h2⟩ := con_closed h
      have he : ∀ x ∈ own S e.1, x ∈ e :: r' := fun x hx => .tail _ (h1 x (List.mem_append_left _ hx))
      refine ⟨fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ .head _) fun hx => .tail _ (h1 x (List.mem_append_right _ hx)), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr he
      · rcases h2 x hx with k | k
        · rcases List.mem_cons.mp k with k | k
          · exact .inr (k ▸ he)
          · exact .inl k
        · exact .inr fun y hy => .tail _ (k y hy)

theorem reach_trans {S : Sto C} {a b c : Nat} (h : Pkg00Front30.Reach S a b) (k : Pkg00Front30.Reach S b c) : Pkg00Front30.Reach S a c := by
  induction k with
  | self => exact h
  | der hd hm _ ih => exact .der hd hm ih

theorem mem_own {S : Sto C} {s : Nat} {x : Edge β} : x ∈ own S s ↔ x.2 = .der s ∧ ∃ ds d, S.dd s = some ds ∧ d ∈ ds ∧ d.1 = x.1 := by
  simp only [own, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    cases h : S.dd s with
    | none => rw [h] at hd; cases hd
    | some ds => rw [h] at hd; exact ⟨rfl, ds, d, rfl, hd, rfl⟩
  · rintro ⟨h, ds, d, hs, hd, e⟩
    exact ⟨d, by rw [hs]; exact hd, by rw [e, ← h]⟩

/-- **Nothing else is connected**: each pair is one of the start, or that of a derived which a signal of the start reaches through dependencies. -/
theorem con_sound {S : Sto C} : ∀ {n : Nat} {es r : List (Edge β)} {seen : List Nat}, con S n es seen = some r →
    ∀ x ∈ r, x ∈ es ∨ ∃ s, x ∈ own S s ∧ ∃ e ∈ es, Pkg00Front30.Reach S s e.1
  | _, [], r, _, h => by simp only [con, Option.some.injEq] at h; subst h; simp
  | 0, _ :: _, _, _, h => by simp [con] at h
  | n + 1, e :: es, r, seen, h => by
    simp only [con, Option.map_eq_some_iff] at h
    obtain ⟨r', h, rfl⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl (.head _)
    split at h
    · rcases con_sound h x hx with k | ⟨s, h1, e', h2, h3⟩
      · exact .inl (.tail _ k)
      · exact .inr ⟨s, h1, e', .tail _ h2, h3⟩
    · rcases con_sound h x hx with k | ⟨s, h1, e', h2, h3⟩
      · rcases List.mem_append.mp k with k | k
        · exact .inr ⟨e.1, k, e, .head _, .self⟩
        · exact .inl (.tail _ k)
      · rcases List.mem_append.mp h2 with h2 | h2
        · obtain ⟨-, ds, d, k1, k2, k3⟩ := mem_own.mp h2
          exact .inr ⟨s, h1, e, .head _, .der k1 k2 (by rw [k3]; exact h3)⟩
        · exact .inr ⟨s, h1, e', .tail _ h2, h3⟩

/-- A pair of an effect is one of its own dependencies, or that of a derived that such a dependency reaches. -/
theorem needs_mem {S : Sto C} {n : Nat} {r : Rn β} {ds : Deps} {es : List (Edge β)} (h : needs S n r ds = some es) {x : Edge β} :
    x ∈ es ↔ (∃ d ∈ ds, x = (d.1, r)) ∨ ∃ s, x ∈ own S s ∧ ∃ d ∈ ds, Pkg00Front30.Reach S s d.1 := by
  simp only [needs, Option.map_eq_some_iff] at h
  obtain ⟨es, h, rfl⟩ := h
  have hl : ∀ {x : Edge β}, x ∈ link r ds ↔ ∃ d ∈ ds, x = (d.1, r) := fun {x} => by simp only [link, List.mem_map]; exact ⟨fun ⟨d, a, b⟩ => ⟨d, a, b.symm⟩, fun ⟨d, a, b⟩ => ⟨d, a, b.symm⟩⟩
  rw [List.mem_append, List.mem_filter, hl]
  constructor
  · rintro (⟨h1, h2⟩ | h1)
    · rcases con_sound h x h1 with k | ⟨s, k1, e, k2, k3⟩
      · exact .inl (hl.mp k)
      · obtain ⟨d, hd, rfl⟩ := hl.mp k2; exact .inr ⟨s, k1, d, hd, k3⟩
    · exact .inl h1
  · rintro (h1 | ⟨s, h1, d, hd, h2⟩)
    · exact .inr h1
    · refine .inl ⟨?_, by obtain ⟨e, -⟩ := mem_own.mp h1; simp [isDer, e]⟩
      obtain ⟨c1, c2⟩ := con_closed h
      have key : ∀ {t : Nat}, Pkg00Front30.Reach S s t → (∃ e ∈ es, e.1 = t) → ∀ y ∈ own S s, y ∈ es := by
        intro t ht
        induction ht with
        | self => rintro ⟨e, he, rfl⟩; exact (c2 e he).resolve_left (by simp)
        | @der t ds' d' h1 h2 _ ih =>
          rintro ⟨e, he, rfl⟩
          refine ih ⟨(d'.1, .der e.1), (c2 e he).resolve_left (by simp) _ (mem_own.mpr ⟨rfl, ds', d', h1, h2, rfl⟩), rfl⟩
      exact key h2 ⟨(d.1, r), c1 _ (hl.mpr ⟨d, hd, rfl⟩), rfl⟩ x h1

/-! ## The lists -/

section
variable [DecidableEq β]

/-- CommitDependencies and RemoveReaction (sec-commitdependencies, sec-removereaction) after a step, if the effects need the pairs `w`: those that are still needed stay, in their order; new
    ones are appended, first those of deriveds that were connected before and ran again. -/
def sync (ed w : List (Edge β)) : List (Edge β) :=
  let kept := ed.filter (w.contains ·)
  let new := (w.filter (!kept.contains ·)).eraseDups
  let old : Edge β → Bool := fun e => match e.2 with | .der d => ed.any (·.1 == d) | _ => false
  kept ++ (new.filter old ++ new.filter (!old ·))

/-- **The lists hold exactly the pairs that the effects need** (sec-reactivity-sources). -/
theorem sync_mem {ed w : List (Edge β)} {e : Edge β} : e ∈ sync ed w ↔ e ∈ w := by
  simp only [sync, List.mem_append, List.mem_filter, List.mem_eraseDups, List.contains_iff_mem]
  constructor
  · rintro (h | ⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩)
    · exact h.2
    · exact h
    · exact h
  · intro h
    by_cases h' : e ∈ ed
    · exact .inl ⟨h', h⟩
    · generalize (match e.2 with | .der d => ed.any (·.1 == d) | _ => false : Bool) = o
      cases o
      · exact .inr (.inr ⟨⟨h, by simp [h']⟩, rfl⟩)
      · exact .inr (.inl ⟨⟨h, by simp [h']⟩, rfl⟩)

/-- What stays keeps its order, and what is new comes after it. -/
theorem sync_split (ed w : List (Edge β)) : ∃ new, sync ed w = ed.filter (w.contains ·) ++ new ∧ ∀ e ∈ new, e ∉ ed := by
  refine ⟨_, rfl, fun e he => ?_⟩
  simp only [List.mem_append, List.mem_filter, List.mem_eraseDups] at he
  rcases he with ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩ <;> exact fun h => by simp [h, h1] at h2

/-! ## The way of MarkReactions -/

/-- The blocks that MarkReactions finds from a signal, in order (sec-markreactions): it goes through the [[Reactions]] in order, and for a derived through those of the derived. -/
def walk (ed : List (Edge β)) : Nat → Nat → List β
  | 0, _ => []
  | n + 1, s => (ed.filter (·.1 == s)).flatMap fun e => match e.2 with
    | .blk b => [b]
    | .eff _ => []
    | .der d => walk ed n d

/-- EagerBlocks after the writes `ws` of a user effect (step 1.d.i of sec-markreactions): each block once, at the place where it was found first. The bound is never reached (`walk_all`). -/
def eager (ed : List (Edge β)) (ws : List Nat) : List β := (ws.flatMap (walk ed (ed.length + 1))).eraseDups

omit [DecidableEq β] in
/-- A way from a signal to a block through the lists. -/
inductive Way (ed : List (Edge β)) (b : β) : Nat → Prop
  | blk {s : Nat} : (s, .blk b) ∈ ed → Way ed b s
  | der {s d : Nat} : (s, .der d) ∈ ed → Way ed b d → Way ed b s

omit [DecidableEq β] in
theorem walk_way {ed : List (Edge β)} {b : β} : ∀ {n s : Nat}, b ∈ walk ed n s → Way ed b s
  | 0, _, h => by cases h
  | n + 1, s, h => by
    simp only [walk, List.mem_flatMap, List.mem_filter, beq_iff_eq] at h
    obtain ⟨⟨s', r⟩, ⟨h1, rfl⟩, h2⟩ := h
    cases r with
    | blk b' => cases List.mem_singleton.mp h2; exact .blk h1
    | eff _ => cases h2
    | der d => exact .der h1 (walk_way h2)

omit [DecidableEq β] in
theorem walk_mono {ed : List (Edge β)} {b : β} : ∀ {n m s : Nat}, n ≤ m → b ∈ walk ed n s → b ∈ walk ed m s
  | 0, _, _, _, h => by cases h
  | n + 1, 0, _, h, _ => by omega
  | n + 1, m + 1, s, hm, h => by
    simp only [walk, List.mem_flatMap] at h ⊢
    obtain ⟨⟨s', r⟩, h1, h2⟩ := h
    refine ⟨_, h1, ?_⟩
    cases r with
    | blk _ => exact h2
    | eff _ => exact h2
    | der d => exact walk_mono (by omega) h2

omit [DecidableEq β] in
/-- The part of a way after it was at `w` for the last time. -/
theorem way_last {X : List (Edge β)} {b : β} (w : Nat) {s : Nat} (h : Way X b s) : Way (X.filter (·.1 != w)) b s ∨ (w, .blk b) ∈ X ∨
    ∃ d, (w, .der d) ∈ X ∧ Way (X.filter (·.1 != w)) b d := by
  induction h with
  | @blk s h =>
    by_cases e : s = w
    · subst e; exact .inr (.inl h)
    · exact .inl (.blk (List.mem_filter.mpr ⟨h, by simpa using e⟩))
  | @der s d h _ ih =>
    rcases ih with ih | ih
    · by_cases e : s = w
      · subst e; exact .inr (.inr ⟨d, h, ih⟩)
      · exact .inl (.der (List.mem_filter.mpr ⟨h, by simpa using e⟩) ih)
    · exact .inr ih

omit [DecidableEq β] in
theorem filter_lt {X : List (Edge β)} {w : Nat} {r : Rn β} (h : (w, r) ∈ X) : (X.filter (·.1 != w)).length < X.length := by
  rcases Nat.lt_or_ge (X.filter (·.1 != w)).length X.length with k | k
  · exact k
  · have := List.length_filter_eq_length_iff.mp (Nat.le_antisymm (List.length_filter_le _ _) k) _ h
    simp at this

omit [DecidableEq β] in
/-- **The bound of `eager` is enough**: a way need not use a list twice, so it has at most as many steps as there are pairs. This also holds if deriveds depend on themselves. -/
theorem walk_all {ed : List (Edge β)} {b : β} : ∀ (n : Nat) {X : List (Edge β)} {s : Nat}, X.length ≤ n → (∀ e ∈ X, e ∈ ed) → Way X b s → b ∈ walk ed (X.length + 1) s
  | n, X, s, hn, hX, h => by
    have one : (s, .blk b) ∈ X → b ∈ walk ed (X.length + 1) s := fun k => by
      simp only [walk, List.mem_flatMap, List.mem_filter, beq_iff_eq]
      exact ⟨_, ⟨hX _ k, rfl⟩, by simp⟩
    have two : ∀ d, (s, .der d) ∈ X → Way (X.filter (·.1 != s)) b d → b ∈ walk ed (X.length + 1) s := fun d k hw => by
      have hl := filter_lt k
      match n with
      | 0 => omega
      | n + 1 =>
        have := walk_all n (by omega) (fun e he => hX e (List.mem_filter.mp he).1) hw
        have := walk_mono (m := X.length) (by omega) this
        simp only [walk, List.mem_flatMap, List.mem_filter, beq_iff_eq]
        exact ⟨_, ⟨hX _ k, rfl⟩, this⟩
    rcases way_last s h with k | k | ⟨d, k1, k2⟩
    · cases k with
      | blk k => have := (List.mem_filter.mp k).2; simp at this
      | der k _ => have := (List.mem_filter.mp k).2; simp at this
    · exact one k
    · exact two d k1 k2

theorem eager_way {ed : List (Edge β)} {ws : List Nat} {b : β} : b ∈ eager ed ws ↔ ∃ w ∈ ws, Way ed b w := by
  simp only [eager, List.mem_eraseDups, List.mem_flatMap]
  exact ⟨fun ⟨w, h, k⟩ => ⟨w, h, walk_way k⟩, fun ⟨w, h, k⟩ => ⟨w, h, walk_all _ (Nat.le_refl _) (fun _ => id) k⟩⟩

/-- No block is in EagerBlocks twice. -/
theorem eager_nodup (ed : List (Edge β)) (ws : List Nat) : (eager ed ws).Nodup := by
  unfold eager
  generalize ws.flatMap (walk ed (ed.length + 1)) = l
  have : ∀ (n : Nat) (l : List β), l.length ≤ n → l.eraseDups.Nodup := by
    intro n
    induction n with
    | zero => intro l h; cases l with | nil => simp | cons => simp at h
    | succ n ih =>
      intro l h
      cases l with
      | nil => simp
      | cons a l =>
        rw [List.eraseDups_cons, List.nodup_cons]
        exact ⟨by rw [List.mem_eraseDups]; simp, ih _ (Nat.le_trans (List.length_filter_le _ _) (by simpa using h))⟩
  exact this _ l (Nat.le_refl _)

/-- The pairs that all effects need, each with its name and its dependencies. -/
def needsL (S : Sto C) (n : Nat) : List (Rn β × Deps) → Option (List (Edge β))
  | [] => some []
  | x :: xs => match needs S n x.1 x.2, needsL S n xs with
    | some a, some b => some (a ++ b)
    | _, _ => none

omit [DecidableEq β] in
theorem needsL_mem {S : Sto C} {n : Nat} : ∀ {xs : List (Rn β × Deps)} {w : List (Edge β)}, needsL S n xs = some w → ∀ {e : Edge β},
    e ∈ w ↔ ∃ x ∈ xs, (∃ d ∈ x.2, e = (d.1, x.1)) ∨ ∃ s, e ∈ own S s ∧ ∃ d ∈ x.2, Pkg00Front30.Reach S s d.1
  | [], w, h, e => by simp only [needsL, Option.some.injEq] at h; subst h; simp
  | x :: xs, w, h, e => by
    simp only [needsL] at h
    split at h
    · rename_i a b h1 h2
      cases h
      rw [List.mem_append, needs_mem h1, needsL_mem h2]
      simp only [List.mem_cons]
      exact ⟨fun h => h.elim (fun h => ⟨x, .inl rfl, h⟩) fun ⟨y, hy, h⟩ => ⟨y, .inr hy, h⟩, fun ⟨y, hy, h⟩ => hy.elim (fun e => .inl (e ▸ h)) fun hy => .inr ⟨y, hy, h⟩⟩
    · cases h

/-- **MarkReactions finds a block if and only if a write reaches it** (sec-markreactions, sec-reactivity-sources): in the lists that the effects `xs` need, a block is in EagerBlocks after the writes `ws` exactly if
    one of the writes invalidates a signal that its last run read, itself or through deriveds. So RunEagerBlocks forgets no block and runs none for another reason. -/
theorem eager_iff {S : Sto C} {n : Nat} {xs : List (Rn β × Deps)} {w ed : List (Edge β)} (hr : ∀ x ∈ xs, ∀ d, x.1 ≠ .der d) (h : needsL S n xs = some w) {ws : List Nat} {b : β} :
    b ∈ eager (sync ed w) ws ↔ ∃ ds, (.blk b, ds) ∈ xs ∧ ∃ d ∈ ds, Hit S ws d.1 := by
  rw [eager_way]
  have hm : ∀ {e : Edge β}, e ∈ sync ed w ↔ _ := fun {e} => sync_mem.trans (needsL_mem h (e := e))
  constructor
  · rintro ⟨s, hs, hw⟩
    have key : ∀ {s : Nat}, Way (sync ed w) b s → ∃ ds, (.blk b, ds) ∈ xs ∧ ∃ d ∈ ds, Pkg00Front30.Reach S s d.1 := by
      intro s hw
      induction hw with
      | blk k =>
        obtain ⟨x, hx, ⟨d, hd, e⟩ | ⟨t, ht, -⟩⟩ := hm.mp k
        · injection e with e1 e2; exact ⟨x.2, by rw [e2]; exact hx, d, hd, by rw [e1]; exact .self⟩
        · have := (mem_own.mp ht).1; cases this
      | @der s t k _ ih =>
        obtain ⟨ds, h1, d, h2, h3⟩ := ih
        obtain ⟨x, hx, ⟨d', hd, e⟩ | ⟨t', ht, -⟩⟩ := hm.mp k
        · injection e with e1 e2; exact absurd e2.symm (hr x hx t)
        · obtain ⟨e, ds', d', k1, k2, k3⟩ := mem_own.mp ht
          have e : t = t' := by injection e
          subst e
          exact ⟨ds, h1, d, h2, reach_trans (.der k1 k2 (by rw [k3]; exact .self)) h3⟩
    obtain ⟨ds, h1, d, h2, h3⟩ := key hw
    exact ⟨ds, h1, d, h2, s, hs, h3⟩
  · rintro ⟨ds, h1, d, h2, s, hs, h3⟩
    refine ⟨s, hs, ?_⟩
    have key : ∀ {t : Nat}, Pkg00Front30.Reach S s t → Pkg00Front30.Reach S t d.1 → Way (sync ed w) b t → Way (sync ed w) b s := by
      intro t ht
      induction ht with
      | self => exact fun _ => id
      | @der t ds' d' k1 k2 _ ih =>
        exact fun k3 k4 => ih (reach_trans (.der k1 k2 .self) k3) (.der (hm.mpr ⟨_, h1, .inr ⟨t, mem_own.mpr ⟨rfl, ds', d', k1, k2, rfl⟩, d, h2, k3⟩⟩) k4)
    exact key h3 .self (.blk (hm.mpr ⟨_, h1, .inl ⟨d, h2, rfl⟩⟩))

end

/-! ## Whether an effect runs again -/

variable (K : Vals C)

/-- A [[Status]] other than `clean` (sec-reactivity-reactions). `none` stands for `clean`. -/
inductive Mark where
  | maybe | dirty
deriving DecidableEq, Repr

/-- A mark does not weaken the status (step 1.d of sec-markreactions). -/
def Mark.up (s : Mark) (old : Option Mark) : Mark := if old = some .dirty then .dirty else s

/-- The state after a check or a run. An exception that ends the check of a derived (`Sto.fail`, `Sto.trip`; step 4.a.i of sec-isdirty) ends the flush, or reaches the function of an effect:
    these operations do not follow that, and say that they are stuck, as at a bound. -/
def finS (S : Sto C) : Sto C := { S with stuck := S.stuck || S.trip || S.fail.isSome }

/-- A run of an effect. -/
def runS {α : Type} (K : Vals C) (n : Nat) (p : Prg C α) (S : Sto C) : Sto C × α × Deps × List Nat := (finS (run K n p S).1, (run K n p S).2)

theorem finS_ok {S : Sto C} (h : (finS S).stuck = false) : S.stuck = false ∧ S.trip = false ∧ S.fail = none := by
  simpa [finS, Bool.or_eq_false_iff, and_assoc] using h
theorem finS_step (K : Vals C) (S : Sto C) : Step K [] S (finS S) := flags_step S S.busy _ S.fail S.trip
theorem finS_stick {S : Sto C} (h : S.stuck = true) : (finS S).stuck = true := by simp [finS, h]
theorem held_finS {K : Vals C} {S : Sto C} {ds : Deps} (h : Held K S ds) : Held K (finS S) ds := h.step (finS_step K S)

/-- IsDirty (sec-isdirty) of an effect with this status and these dependencies, `n` deriveds deep. -/
def dec (n : Nat) (st : Option Mark) (ds : Deps) (S : Sto C) : Sto C × Bool := match st with
  | none => (S, false)
  | some .dirty => (S, true)
  | some .maybe => let q := chk K (bring K n) ds { S with fail := none, trip := false }; (finS q.1, q.2)

/-- Whether a signal is up to date, `n` deriveds deep; nothing is evaluated. -/
def freshB (S : Sto C) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, s => match K.der S.world s with
    | none => !S.lost s
    | some _ => !S.lost s && match S.dd s with
      | none => false
      | some ds => ds.all fun d => S.ver d.1 == d.2 && freshB S n d.1

/-- The status of an effect after its own run (steps 7.c to 7.e of sec-updatereaction): `dirty` if the run wrote a signal that it read, or if a signal has another version than the
    run read; `maybe` if a derived that it read is not up to date. -/
def selfNx (n : Nat) (S : Sto C) (ds : Deps) (ws : List Nat) : Option Mark :=
  if ds.any fun d => ws.contains d.1 || S.ver d.1 != d.2 then some .dirty
  else if ds.all fun d => freshB K S n d.1 then none
  else some .maybe

variable {K}

theorem dec_stick {n : Nat} {st : Option Mark} {ds : Deps} {S : Sto C} (h : S.stuck = true) : (dec K n st ds S).1.stuck = true := by
  match st with
  | none => exact h
  | some .dirty => exact h
  | some .maybe => exact finS_stick (chk_stuck (bring_ok n) ds (S := { S with fail := none, trip := false }) h)

/-- **The check of an effect is right** (sec-isdirty; reactivity.derived.maybe-dirty-check), if it finishes: it changes nothing that was up to date; when it says that a marked effect does not run, all dependencies of the
    effect are up to date and have the versions that its last run read; and when it says that an effect runs which was only marked `maybe`, a dependency has another version. -/
theorem dec_ok {n : Nat} {st : Option Mark} {ds : Deps} {S : Sto C} (hw : Wf K S) (hk : ∀ d ∈ ds, K.known S.world d.1) (hs : (dec K n st ds S).1.stuck = false) :
    Step K [] S (dec K n st ds S).1 ∧ ((dec K n st ds S).2 = false → st ≠ none → Held K (dec K n st ds S).1 ds) ∧
      ((dec K n st ds S).2 = true → st = some .maybe → ∃ d ∈ ds, (dec K n st ds S).1.ver d.1 ≠ d.2) := by
  match st with
  | none => exact ⟨.refl S, fun _ h => absurd rfl h, fun h => by cases h⟩
  | some .dirty => exact ⟨.refl S, fun h => (by cases h), fun _ h => by cases h⟩
  | some .maybe =>
    obtain ⟨s1, s2, s3⟩ := finS_ok hs
    obtain ⟨h1, -, h3, h4, -⟩ := chk_ok (bring_ok n) (S := { S with fail := none, trip := false }) ((start_step S).wf hw) hk rfl s1
    exact ⟨((start_step S).trans hw h1.step).trans hw (finS_step K _), fun h _ => held_finS (h3 s3 h s2), fun h _ => (h4 h).2⟩

theorem fresh_ok {S : Sto C} (hw : Wf K S) : ∀ {n s : Nat}, K.known S.world s → freshB K S n s = true → Fresh K S s
  | 0, _, _, h => by cases h
  | n + 1, s, hk, h => by
    simp only [freshB] at h
    split at h
    · exact .src hk ‹_› (by simpa using h)
    · rename_i p hp
      obtain ⟨hl, h⟩ := Bool.and_eq_true_iff.mp h
      split at h
      · cases h
      · rename_i ds hd
        obtain ⟨-, -, _, -, hh, -⟩ := hw.der s ds hd
        simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        exact .der hk hp hd (by simpa using hl) (fun d hm => (h d hm).1) fun d hm => fresh_ok hw (hh d hm).1 (h d hm).2

theorem fresh_mono {S : Sto C} : ∀ {n m s : Nat}, n ≤ m → freshB K S n s = true → freshB K S m s = true
  | 0, _, _, _, h => by cases h
  | n + 1, 0, _, h, _ => by omega
  | n + 1, m + 1, s, hm, h => by
    simp only [freshB] at h ⊢
    split at h
    · exact h
    · obtain ⟨hl, h⟩ := Bool.and_eq_true_iff.mp h
      refine Bool.and_eq_true_iff.mpr ⟨hl, ?_⟩
      split at h
      · cases h
      · simp only [List.all_eq_true, Bool.and_eq_true] at h ⊢
        exact fun d hd => ⟨(h d hd).1, fresh_mono (by omega) (h d hd).2⟩

/-- One bound for the signals of a list. -/
theorem fresh_all {S : Sto C} {ds : Deps} (h : ∀ d ∈ ds, ∃ n, freshB K S n d.1 = true) : ∃ n, ∀ d ∈ ds, freshB K S n d.1 = true := by
  induction ds with
  | nil => exact ⟨0, by simp⟩
  | cons d ds jh =>
    obtain ⟨n, hn⟩ := jh fun d hd => h d (.tail _ hd)
    obtain ⟨m, hm⟩ := h d (.head _)
    refine ⟨max n m, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact fresh_mono (Nat.le_max_right _ _) hm
    · exact fresh_mono (Nat.le_max_left _ _) (hn x hx)

theorem fresh_deep {S : Sto C} {s : Nat} (h : Fresh K S s) : ∃ n, freshB K S n s = true := by
  induction h with
  | src _ h hl => exact ⟨1, by simp [freshB, h, hl]⟩
  | @der s p ds _ hp hd hl h1 _ ih =>
    obtain ⟨n, hn⟩ := fresh_all ih
    refine ⟨n + 1, ?_⟩
    simp only [freshB, hp, hd, hl, Bool.not_false, Bool.true_and, List.all_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact fun d hm => ⟨h1 d hm, hn d hm⟩

/-- **The test finds exactly the signals that are up to date** (`freshT_ok` of package 00-front-22), for a depth that is large enough. -/
theorem fresh_iff {S : Sto C} (hw : Wf K S) {s : Nat} (hk : K.known S.world s) : Fresh K S s ↔ ∃ n, freshB K S n s = true :=
  ⟨fresh_deep, fun ⟨_, h⟩ => fresh_ok hw hk h⟩

/-- **An effect that its own run does not mark is up to date** (`self_ok` of package 00-front-22; steps 7.c to 7.e of sec-updatereaction): it wrote nothing that it read, and all signals that it read have the versions that it read and are up to date. -/
theorem self_none {n : Nat} {S : Sto C} (hw : Wf K S) {ds : Deps} {ws : List Nat} (hk : ∀ d ∈ ds, K.known S.world d.1) (h : selfNx K n S ds ws = none) :
    Held K S ds ∧ ∀ d ∈ ds, d.1 ∉ ws := by
  unfold selfNx at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · rename_i h2
      have h1 : ∀ d ∈ ds, S.ver d.1 = d.2 ∧ d.1 ∉ ws := fun d hd => by
        have := fun k => h1 (List.any_eq_true.mpr ⟨d, hd, k⟩)
        simp only [Bool.or_eq_true, bne_iff_ne, List.contains_iff_mem] at this
        exact ⟨Decidable.byContradiction fun k => this (.inr k), fun k => this (.inl k)⟩
      have h2 := List.all_eq_true.mp h2
      exact ⟨fun d hd => ⟨(h1 d hd).1, fresh_ok hw (hk d hd) (h2 d hd)⟩, fun d hd => (h1 d hd).2⟩
    · cases h

/-- **And one that is up to date is not marked**: an effect does not run again without a reason. -/
theorem self_calm {S : Sto C} {ds : Deps} {ws : List Nat} (h : Held K S ds) (hn : ∀ d ∈ ds, d.1 ∉ ws) : ∃ n, selfNx K n S ds ws = none := by
  obtain ⟨n, hf⟩ := fresh_all fun d hd => fresh_deep (h d hd).2
  refine ⟨n, ?_⟩
  have h1 : (ds.any fun d => ws.contains d.1 || S.ver d.1 != d.2) = false := List.any_eq_false.mpr fun d hd => by
    simp only [Bool.or_eq_true, bne_iff_ne, List.contains_iff_mem, not_or, Decidable.not_not]; exact ⟨hn d hd, (h d hd).1⟩
  have h2 : (ds.all fun d => freshB K S n d.1) = true := List.all_eq_true.mpr hf
  unfold selfNx; rw [h1, h2]; rfl

/-- The status `dirty` after the own run has one of the two reasons of steps 7.c and 7.d. -/
theorem self_dirty {n : Nat} {S : Sto C} {ds : Deps} {ws : List Nat} : selfNx K n S ds ws = some .dirty ↔ ∃ d ∈ ds, d.1 ∈ ws ∨ S.ver d.1 ≠ d.2 := by
  unfold selfNx
  split
  · rename_i h
    simp only [List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem, bne_iff_ne] at h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    simp only [List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem, bne_iff_ne] at h
    exact ⟨fun k => (by split at k <;> cases k), fun k => absurd k h⟩

end SvelteReactivity.Pkg00Front35
