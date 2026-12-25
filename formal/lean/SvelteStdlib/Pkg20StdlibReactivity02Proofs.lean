/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-02: the theorems about the arguments of
  `new SvelteMap` and `new SvelteSet` (lib.reactivity.map.constructor,
  lib.reactivity.map.constructor-invalid, lib.reactivity.map.constructor-unvalidated,
  lib.reactivity.set.constructor, lib.reactivity.set.constructor-unvalidated), for every host.
-/
import SvelteStdlib.Pkg20StdlibReactivity02

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity02

variable {S α β γ : Type}

/-! ### Association lists -/

theorem mem_firstOcc (l : List Val) (k : Val) : k ∈ firstOcc l ↔ k ∈ l := by
  induction l with
  | nil => simp [firstOcc]
  | cons a l ih =>
    simp only [firstOcc, List.mem_cons, List.mem_filter, ih, decide_eq_true_eq]
    by_cases h : k = a <;> simp [h]

theorem firstOcc_nodup (l : List Val) : (firstOcc l).Nodup := by
  induction l with
  | nil => simp [firstOcc]
  | cons a l ih =>
    simp only [firstOcc, List.nodup_cons, List.mem_filter]
    exact ⟨by simp, ih.filter _⟩

/-- The distinct values are in the order of the list: they are a sublist of it, and the part of a
    list before a value `k` that is not in it gives exactly the distinct values before `k`. -/
theorem firstOcc_order (l r : List Val) (k : Val) (hk : k ∉ l) :
    ∃ t, firstOcc (l ++ k :: r) = firstOcc l ++ k :: t := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at hk
    obtain ⟨t, ht⟩ := ih hk.2
    refine ⟨t.filter (· ≠ a), ?_⟩
    simp [firstOcc, ht, List.filter_append, hk.1]

theorem aset_append {K : Type} [DecidableEq K] (l : List (K × β)) (k : K) (v : β) (h : k ∉ akeys l) :
    aset l k v = l ++ [(k, v)] := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [akeys, List.map_cons, List.mem_cons, not_or] at h
    have h1 : ¬ p.1 = k := fun e => h.1 e.symm
    simp only [aset, h1, ite_false, List.cons_append]
    rw [ih h.2]

/-- Adding entries with new, distinct keys appends them. -/
theorem foldl_aset_nodup {K : Type} [DecidableEq K] (d acc : List (K × β)) (h : (akeys (acc ++ d)).Nodup) :
    d.foldl (fun d p => aset d p.1 p.2) acc = acc ++ d := by
  induction d generalizing acc with
  | nil => simp
  | cons p d ih =>
    have hk : p.1 ∉ akeys acc := by
      rw [akeys_append, List.nodup_append] at h
      intro hm; exact h.2.2 _ hm p.1 (by simp [akeys]) rfl
    simp only [List.foldl_cons]
    rw [aset_append _ _ _ hk, ih]
    · simp
    · simpa using h

theorem alookup_fold (L : List (Val × β)) (d : List (Val × β)) (k : Val) :
    alookup (L.foldl addEntry d) k = (lastVal L k).or (alookup d k) := by
  induction L generalizing d with
  | nil => simp [lastVal]
  | cons p L ih =>
    rw [List.foldl_cons, ih]
    simp only [lastVal, addEntry]
    cases lastVal L k with
    | some v => rfl
    | none =>
      by_cases h : p.1.canon = k
      · subst h; simp [alookup_aset_self]
      · simp [h, alookup_aset_other _ _ (fun e => h e.symm)]

theorem akeys_fold (L : List (Val × β)) (d : List (Val × β)) :
    akeys (L.foldl addEntry d) = akeys d ++ (firstOcc (L.map (·.1.canon))).filter (· ∉ akeys d) := by
  induction L generalizing d with
  | nil => simp [firstOcc]
  | cons p L ih =>
    rw [List.foldl_cons, ih, addEntry]
    simp only [List.map_cons, firstOcc, List.filter_cons]
    by_cases h : p.1.canon ∈ akeys d
    · rw [akeys_aset_mem _ _ h]
      simp only [h, not_true, decide_false, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro x _
      by_cases hx : x = p.1.canon <;> simp [hx, h]
    · rw [aset_append _ _ _ h]
      simp only [akeys_append, h, not_false_eq_true, decide_true, ite_true, List.filter_filter]
      simp only [akeys, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
      congr 2
      apply List.filter_congr
      intro x _
      by_cases hx : x = p.1.canon <;> by_cases hm : x ∈ d.map Prod.fst <;> simp [hx, hm]

/-- Two lists of entries with the same distinct keys and the same values are equal. -/
theorem assoc_ext {d d' : List (Val × β)} (hk : akeys d = akeys d') (hn : (akeys d).Nodup)
    (hl : ∀ k, alookup d k = alookup d' k) : d = d' := by
  induction d generalizing d' with
  | nil => cases d' with
    | nil => rfl
    | cons p d' => simp [akeys] at hk
  | cons p d ih =>
    cases d' with
    | nil => simp [akeys] at hk
    | cons q d' =>
      obtain ⟨k, v⟩ := p
      obtain ⟨j, u⟩ := q
      simp only [akeys_cons, List.cons.injEq] at hk
      obtain ⟨rfl, hk⟩ := hk
      simp only [akeys_cons, List.nodup_cons] at hn
      have h0 := hl k
      simp only [alookup_cons, ite_true, Option.some.injEq] at h0
      subst h0
      congr 1
      refine ih hk hn.2 fun j => ?_
      have := hl j
      simp only [alookup_cons] at this
      by_cases e : k = j
      · subst e
        rw [alookup_eq_none.mpr hn.1, alookup_eq_none.mpr (hk ▸ hn.1)]
      · simpa [e] using this

theorem lastVal_isSome (L : List (Val × β)) (k : Val) : (lastVal L k).isSome = decide (k ∈ L.map (·.1.canon)) := by
  induction L with
  | nil => simp [lastVal]
  | cons p L ih =>
    simp only [lastVal, List.map_cons, List.mem_cons]
    cases h : lastVal L k with
    | some v => simp only [h, Option.isSome_some] at ih ⊢; have := of_decide_eq_true ih.symm; simp [this]
    | none =>
      simp only [h, Option.isSome_none] at ih
      have := of_decide_eq_false ih.symm
      by_cases e : p.1.canon = k
      · simp [e]
      · have e' : ¬ k = p.1.canon := fun x => e x.symm
        simp [e, e', this]

theorem filterMap_keys (L : List (Val × β)) : ∀ ks : List Val, (∀ k ∈ ks, k ∈ L.map (·.1.canon)) →
    akeys (ks.filterMap fun k => (lastVal L k).map (k, ·)) = ks
  | [], _ => rfl
  | k :: ks, h => by
    have hs : (lastVal L k).isSome := by rw [lastVal_isSome]; exact decide_eq_true (h k (List.mem_cons_self ..))
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    simp only [List.filterMap_cons, hv, Option.map_some, akeys_cons]
    rw [filterMap_keys L ks fun j hj => h j (List.mem_cons_of_mem _ hj)]

/-- The keys of `contents L`. -/
theorem contents_keys (L : List (Val × β)) : akeys (contents L) = firstOcc (L.map (·.1.canon)) :=
  filterMap_keys L _ fun _ hk => (mem_firstOcc _ _).mp hk

theorem alookup_filterMap (f : Val → Option β) (k : Val) : ∀ ks : List Val,
    alookup (ks.filterMap fun k => (f k).map (k, ·)) k = if k ∈ ks then f k else none
  | [] => by simp
  | j :: ks => by
    have ih := alookup_filterMap f k ks
    simp only [List.filterMap_cons, List.mem_cons]
    cases hj : f j with
    | none =>
      simp only [Option.map_none, ih]
      by_cases e : k = j
      · subst e; simp [hj]
      · simp [e]
    | some v =>
      simp only [Option.map_some, alookup_cons, ih]
      by_cases e : j = k
      · subst e; simp [hj]
      · have e' : ¬ k = j := fun x => e x.symm
        simp [e, e']

/-- The values of `contents L`. -/
theorem contents_lookup (L : List (Val × β)) (k : Val) : alookup (contents L) k = lastVal L k := by
  unfold contents
  rw [alookup_filterMap]
  split
  · rfl
  · rename_i h
    rw [mem_firstOcc] at h
    have := lastVal_isSome L k
    rw [decide_eq_false h] at this
    exact (Option.isNone_iff_eq_none.mp (by simpa using this)).symm

theorem contents_nodup (L : List (Val × β)) : (akeys (contents L)).Nodup := by
  rw [contents_keys]; exact firstOcc_nodup _

/-- Adding the entries one after the other with the built-in method gives `contents`. -/
theorem fold_contents (L : List (Val × β)) : L.foldl addEntry [] = contents L := by
  have hk : akeys (L.foldl addEntry []) = akeys (contents L) := by
    rw [akeys_fold, contents_keys]; simp only [akeys_nil, List.nil_append]
    exact List.filter_eq_self.mpr (by simp)
  refine assoc_ext hk (hk ▸ contents_nodup L) fun k => ?_
  rw [alookup_fold, contents_lookup]; simp

/-- Adding the entries of a built-in map to a new map (step 9 after step 8) gives the same entries. -/
theorem create_contents (L : List (Val × β)) : SMap.create (contents L) = ofData (contents L) := by
  have h : (contents L).foldl (fun d p => aset d p.1 p.2) [] = contents L := by
    have := foldl_aset_nodup (contents L) [] (by simpa using contents_nodup L)
    simpa using this
  simp only [SMap.create, ofData, h]

/-- A new instance satisfies the invariant of `Map.lean`, the hypothesis of the theorems about reads
    and writes of `MapReq.lean`, `SetReq.lean` and `MapTrack.lean`. -/
theorem ofData_inv (d : List (Val × β)) (h : (akeys d).Nodup) : SMap.Inv (ofData d) := by
  constructor
  · exact h
  all_goals simp [ofData, Heap.empty]

/-! ### The iteration -/

variable (H : Host S)

/-- The iteration of a list of items: the loop consumes one step for each and adds it. -/
theorem loop_items {read : S → Val → Option (S × Except Err α)} {onErr : S → Nat → S} {add : γ → α → γ} {it : Nat}
    {s s' : S} {l : List α} (h : Items H read it s l s') (fuel : Nat) (acc : γ) :
    loop H read onErr add (l.length + fuel) s it acc = loop H read onErr add fuel s' it (l.foldl add acc) := by
  induction h generalizing acc with
  | nil s => simp
  | cons hn hr _ ih =>
    rw [List.length_cons, Nat.add_right_comm, loop]
    simp only [hn, hr]
    rw [ih, List.foldl_cons]

/-- Every result of the loop is that of an iteration. -/
theorem loop_result {read : S → Val → Option (S × Except Err α)} {onErr : S → Nat → S} {add : γ → α → γ} {it : Nat} :
    ∀ (fuel : Nat) (s : S) (acc : γ) (s' : S) (r : Except Err γ),
      loop H read onErr add fuel s it acc = some (s', r) →
      ∃ l s2, Items H read it s l s2 ∧
        ((H.next s2 it = (s', .done) ∧ r = .ok (l.foldl add acc)) ∨
         (∃ e, H.next s2 it = (s', .throws e) ∧ r = .error e) ∨
         (∃ s3 x s4 e, H.next s2 it = (s3, .value x) ∧ read s3 x = some (s4, .error e) ∧ s' = onErr s4 it ∧ r = .error e))
  | 0, _, _, _, _, h => by simp [loop] at h
  | fuel + 1, s, acc, s', r, h => by
    rw [loop] at h
    split at h
    · rename_i s1 hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], s, .nil s, .inl ⟨hn, rfl⟩⟩
    · rename_i s1 e hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], s, .nil s, .inr (.inl ⟨e, hn, rfl⟩)⟩
    · rename_i s1 v hn
      split at h
      · cases h
      · rename_i s2 e hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], s, .nil s, .inr (.inr ⟨s1, v, s2, e, hn, hr, rfl, rfl⟩)⟩
      · rename_i s2 a hr
        obtain ⟨l, s3, hl, hx⟩ := loop_result fuel s2 (add acc a) s' r h
        exact ⟨a :: l, s3, .cons hn hr hl, by simpa using hx⟩

/-- A complete iteration of `l`: every number of steps greater than its length suffices. -/
theorem loop_done {read : S → Val → Option (S × Except Err α)} {onErr : S → Nat → S} {add : γ → α → γ} {it : Nat}
    {s s1 s' : S} {l : List α} (h : Items H read it s l s1) (hd : H.next s1 it = (s', .done)) (fuel : Nat)
    (hf : l.length < fuel) (acc : γ) :
    loop H read onErr add fuel s it acc = some (s', .ok (l.foldl add acc)) := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = l.length + (n + 1) := ⟨fuel - l.length - 1, by omega⟩
  rw [loop_items H h, loop]; simp only [hd]

theorem loop_throw {read : S → Val → Option (S × Except Err α)} {onErr : S → Nat → S} {add : γ → α → γ} {it : Nat}
    {s s1 s' : S} {l : List α} {e : Err} (h : Items H read it s l s1) (hd : H.next s1 it = (s', .throws e)) (fuel : Nat)
    (hf : l.length < fuel) (acc : γ) : loop H read onErr add fuel s it acc = some (s', .error e) := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = l.length + (n + 1) := ⟨fuel - l.length - 1, by omega⟩
  rw [loop_items H h, loop]; simp only [hd]

theorem loop_bad {read : S → Val → Option (S × Except Err α)} {onErr : S → Nat → S} {add : γ → α → γ} {it : Nat}
    {s s1 s2 s3 : S} {l : List α} {x : Val} {e : Err} (h : Items H read it s l s1)
    (hd : H.next s1 it = (s2, .value x)) (hr : read s2 x = some (s3, .error e)) (fuel : Nat)
    (hf : l.length < fuel) (acc : γ) : loop H read onErr add fuel s it acc = some (onErr s3 it, .error e) := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = l.length + (n + 1) := ⟨fuel - l.length - 1, by omega⟩
  rw [loop_items H h, loop]; simp only [hd, hr]

theorem getIterator_iter {s s1 : S} {v : Val} {it : Nat} : getIterator H s v = (s1, .ok it) ↔ H.getIter s v = (s1, .iter it) := by
  unfold getIterator; split <;> simp_all

theorem collect_ok {read : Reader S β} {s s' : S} {v : Val} {L : List (Val × β)}
    (h : Iterates H (fun s v => some (read s v)) s v L s') (fuel : Nat) (hf : L.length < fuel) :
    collect H read fuel s v = some (s', .ok (contents L)) := by
  obtain ⟨s1, it, s2, h1, h2, h3⟩ := h
  unfold collect
  rw [(getIterator_iter H).mpr h1]
  simp only [loop_done H h2 h3 fuel hf, fold_contents]

/-- The result of an iteration that ends: the entries that the iterable gives, or the exception. -/
theorem collect_result {read : Reader S β} {fuel : Nat} {s s' : S} {v : Val} {r : Except Err (List (Val × β))}
    (h : collect H read fuel s v = some (s', r)) :
    (∃ L, Iterates H (fun s v => some (read s v)) s v L s' ∧ r = .ok (contents L)) ∨
    (∃ e, Fails H read s v e s' ∧ r = .error e) := by
  unfold collect at h
  split at h
  · rename_i s1 e hg
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨e, .inl hg, rfl⟩
  · rename_i s1 it hg
    have hg' := (getIterator_iter H).mp hg
    obtain ⟨l, s2, hl, hx⟩ := loop_result H fuel s1 [] s' r h
    rcases hx with ⟨hd, rfl⟩ | ⟨e, hd, rfl⟩ | ⟨s3, x, s4, e, hd, hr, rfl, rfl⟩
    · exact .inl ⟨l, ⟨s1, it, s2, hg', hl, hd⟩, by rw [fold_contents]⟩
    · exact .inr ⟨e, .inr ⟨s1, it, l, s2, hg', hl, .inl hd⟩, rfl⟩
    · exact .inr ⟨e, .inr ⟨s1, it, l, s2, hg', hl, .inr ⟨s3, x, s4, hd, by simpa using hr, rfl⟩⟩, rfl⟩

theorem collect_fails {read : Reader S β} {s s' : S} {v : Val} {e : Err} (h : Fails H read s v e s') :
    ∃ n, ∀ fuel, n < fuel → collect H read fuel s v = some (s', .error e) := by
  rcases h with hg | ⟨s1, it, l, s2, hg, hl, hx⟩
  · exact ⟨0, fun fuel _ => by unfold collect; simp only [hg]⟩
  · refine ⟨l.length, fun fuel hf => ?_⟩
    unfold collect
    rw [(getIterator_iter H).mpr hg]
    rcases hx with hd | ⟨s3, x, s4, hd, hr, rfl⟩
    · exact loop_throw H hl hd fuel hf []
    · exact loop_bad H hl hd (by simp only [hr]) fuel hf []

theorem native_skipped (rn : Reader S β) (fuel : Nat) (s : S) {arg : Option Val} (h : Skipped .dev arg) :
    native H rn fuel s arg = some (s, .ok []) := by
  unfold native
  rcases h with h | h <;> rw [h]

theorem native_collect (rn : Reader S β) (fuel : Nat) (s : S) {arg : Option Val} (h : ¬ Skipped .dev arg) :
    native H rn fuel s arg = collect H rn fuel s (arg.getD .undef) := by
  unfold native
  split
  · rename_i e; exact absurd (.inl e) h
  · rename_i e; exact absurd (.inr e) h
  · rfl

/-! ### All results of the constructors -/

variable (rn rc : Reader S β)

theorem construct_gives {m : Mode} {s s' : S} {arg : Option Val} {L : List (Val × β)}
    (h : Gives H rn rc m s arg L s') (fuel : Nat) (hf : L.length < fuel) :
    construct H rn rc m fuel s arg = some (s', .ok (build m L)) := by
  unfold Gives at h
  split at h
  · rename_i hs
    obtain ⟨rfl, rfl⟩ := h
    cases m with
    | prod => simp only [Skipped] at hs; simp [construct, hs, build, contents, firstOcc]
    | dev =>
      simp only [construct, native_skipped H rn fuel s' (arg := arg) hs]
      rfl
    | server =>
      simp only [construct, native_skipped H rn fuel s' (arg := arg) hs]
      rfl
  · rename_i hs
    cases m with
    | prod =>
      simp only [Skipped, Bool.not_eq_false] at hs
      simp only [construct, hs, ite_true]
      rw [show collect H rc fuel s (arg.getD .undef) = _ from collect_ok H h fuel hf]
      rfl
    | dev =>
      simp only [construct, native_collect H rn fuel s (arg := arg) hs]
      rw [show collect H rn fuel s (arg.getD .undef) = _ from collect_ok H h fuel hf]
      simp only [Option.map_some, Except.map, create_contents]; rfl
    | server =>
      simp only [construct, native_collect H rn fuel s (arg := arg) hs]
      rw [show collect H rn fuel s (arg.getD .undef) = _ from collect_ok H h fuel hf]
      rfl

theorem construct_fails {m : Mode} {s s' : S} {arg : Option Val} {e : Err} (hs : ¬ Skipped m arg)
    (h : Fails H (readerOf rn rc m) s (arg.getD .undef) e s') :
    ∃ n, ∀ fuel, n < fuel → construct H rn rc m fuel s arg = some (s', .error e) := by
  obtain ⟨n, hn⟩ := collect_fails H h
  refine ⟨n, fun fuel hf => ?_⟩
  have hc := hn fuel hf
  cases m with
  | prod =>
    simp only [Skipped, Bool.not_eq_false] at hs
    simp only [readerOf] at hc
    simp only [construct, hs, ite_true, hc]; rfl
  | dev => simp only [readerOf] at hc; simp only [construct, native_collect H rn fuel s (arg := arg) hs, hc]; rfl
  | server => simp only [readerOf] at hc; simp only [construct, native_collect H rn fuel s (arg := arg) hs, hc]; rfl

/-- Every result: the instance with the entries that the argument gives, or the exception of the
    iteration. -/
theorem construct_result {m : Mode} {fuel : Nat} {s s' : S} {arg : Option Val} {r : Except Err (Made β)}
    (h : construct H rn rc m fuel s arg = some (s', r)) :
    (∃ L, Gives H rn rc m s arg L s' ∧ r = .ok (build m L)) ∨
    (¬ Skipped m arg ∧ ∃ e, Fails H (readerOf rn rc m) s (arg.getD .undef) e s' ∧ r = .error e) := by
  by_cases hs : Skipped m arg
  · left
    have hg : Gives H rn rc m s arg [] s := by unfold Gives; rw [ite_eq_left hs]; exact ⟨rfl, rfl⟩
    refine ⟨[], ?_⟩
    cases m with
    | prod =>
      simp only [Skipped] at hs
      simp only [construct, hs, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨hg, rfl⟩
    | dev =>
      simp only [construct, native_skipped H rn fuel s (arg := arg) hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨hg, rfl⟩
    | server =>
      simp only [construct, native_skipped H rn fuel s (arg := arg) hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨hg, rfl⟩
  · have key : ∀ (rd : Reader S β) (f : List (Val × β) → Made β), rd = readerOf rn rc m → (∀ L, f (contents L) = build m L) →
        (collect H rd fuel s (arg.getD .undef)).map (fun r => (r.1, r.2.map f)) = some (s', r) →
        (∃ L, Gives H rn rc m s arg L s' ∧ r = .ok (build m L)) ∨
        (¬ Skipped m arg ∧ ∃ e, Fails H (readerOf rn rc m) s (arg.getD .undef) e s' ∧ r = .error e) := by
      intro rd f hrd hf hm
      subst hrd
      rw [Option.map_eq_some_iff] at hm
      obtain ⟨⟨s1, r1⟩, hc, he⟩ := hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases collect_result H hc with ⟨L, hL, rfl⟩ | ⟨e, hF, rfl⟩
      · exact .inl ⟨L, by unfold Gives; rw [ite_eq_right hs]; exact hL, by simp only [Except.map, hf]⟩
      · exact .inr ⟨hs, e, hF, rfl⟩
    cases m with
    | prod =>
      have hs' := hs
      simp only [Skipped, Bool.not_eq_false] at hs'
      simp only [construct, hs', ite_true] at h
      exact key rc _ rfl (fun _ => rfl) h
    | dev =>
      simp only [construct, native_collect H rn fuel s (arg := arg) hs] at h
      exact key rn _ rfl (fun L => by rw [create_contents]; rfl) h
    | server =>
      simp only [construct, native_collect H rn fuel s (arg := arg) hs] at h
      exact key rn _ rfl (fun _ => rfl) h

/-- The reads of a new instance are those of a built-in one with the entries, and a client instance is a
    state that satisfies the invariant of `Map.lean`. -/
theorem build_reads (m : Mode) (L : List (Val × β)) :
    (∀ r, (build m L).read r = SMap.builtin r (contents L)) ∧
    ∀ st, build m L = .client st → SMap.Inv st ∧ st.data = contents L ∧ st.ks = [] := by
  have hi := ofData_inv (contents L) (contents_nodup L)
  have hr : ∀ r, (SMap.read (ofData (contents L)) r).1 = SMap.builtin r (contents L) := fun r => SMap.read_builtin _ hi r
  cases m
  case server => exact ⟨fun _ => rfl, fun _ h => by cases h⟩
  all_goals exact ⟨hr, fun st h => by cases h; exact ⟨hi, rfl, rfl⟩⟩

/-! ### lib.reactivity.map.constructor, lib.reactivity.set.constructor -/

/-- What a requirement says of a constructor `new` with the readers `rn` and `rc`: when the iterable
    gives the entries `L`, a map is created whose reads are those of the entries `contents L`; and
    nothing else creates a map. -/
theorem created {m : Mode} {s s' : S} {arg : Option Val} :
    (∀ L, Gives H rn rc m s arg L s' → ∃ o, (∀ fuel, L.length < fuel → construct H rn rc m fuel s arg = some (s', .ok o)) ∧
      (∀ r, o.read r = SMap.builtin r (contents L)) ∧ ∀ st, o = .client st → SMap.Inv st ∧ st.data = contents L) ∧
    (∀ fuel o, construct H rn rc m fuel s arg = some (s', .ok o) →
      ∃ L, Gives H rn rc m s arg L s' ∧ ∀ r, o.read r = SMap.builtin r (contents L)) := by
  refine ⟨fun L hL => ⟨build m L, fun fuel hf => construct_gives H rn rc hL fuel hf, (build_reads m L).1,
    fun st h => ⟨((build_reads m L).2 st h).1, ((build_reads m L).2 st h).2.1⟩⟩, fun fuel o h => ?_⟩
  rcases construct_result H rn rc h with ⟨L, hL, he⟩ | ⟨_, e, _, he⟩
  · cases he; exact ⟨L, hL, (build_reads m L).1⟩
  · cases he

/-- lib.reactivity.map.constructor, first part, for every program (`Host`), in both variants and both
    modes: when the argument gives the entries `L` one after the other, `new SvelteMap(arg)` creates a map
    of which every read (`get`, `has`, `keys`, `values`, `size`, and those that read the same) gives what
    a built-in map with the entries `contents L` gives: the distinct keys (SameValueZero) in order of first occurrence
    (`contents_keys`, `firstOcc_order`), each with its last value (`contents_lookup`); and a map
    is created only so. A client instance satisfies the invariant of the theorems about later reads and writes. -/
theorem map_constructor {m : Mode} {s s' : S} {arg : Option Val} :
    (∀ L, MapGives H m s arg L s' → ∃ o, (∀ fuel, L.length < fuel → newMap H m fuel s arg = some (s', .ok o)) ∧
      (∀ r, o.read r = SMap.builtin r (contents L)) ∧ ∀ st, o = .client st → SMap.Inv st ∧ st.data = contents L) ∧
    (∀ fuel o, newMap H m fuel s arg = some (s', .ok o) →
      ∃ L, MapGives H m s arg L s' ∧ ∀ r, o.read r = SMap.builtin r (contents L)) :=
  created H (entryOf H) (destructure H)

theorem construct_empty (m : Mode) (fuel : Nat) (s : S) {arg : Option Val} (ha : arg = none ∨ arg = some .undef ∨ arg = some .null) :
    ∃ o, construct H rn rc m fuel s arg = some (s, .ok o) ∧ (∀ r, o.read r = SMap.builtin r []) ∧
      ∀ st, o = .client st → SMap.Inv st := by
  have hs : Skipped m arg := by
    cases m <;> rcases ha with rfl | rfl | rfl <;> simp [Skipped, Val.truthy]
  refine ⟨build m [], ?_, (build_reads m []).1, fun st h => ((build_reads m []).2 st h).1⟩
  cases m with
  | prod => simp only [Skipped] at hs; simp [construct, hs, build, contents, firstOcc]
  | dev => simp only [construct, native_skipped H rn fuel s (arg := arg) hs]; rfl
  | server => simp only [construct, native_skipped H rn fuel s (arg := arg) hs]; rfl

/-- lib.reactivity.map.constructor, second part: no argument, `undefined` and `null` create an empty map, in both
    variants and both modes, and run no user code (the state of the program stays). -/
theorem map_constructor_empty (m : Mode) (fuel : Nat) (s : S) {arg : Option Val}
    (ha : arg = none ∨ arg = some .undef ∨ arg = some .null) :
    ∃ o, newMap H m fuel s arg = some (s, .ok o) ∧ (∀ r, o.read r = SMap.builtin r []) ∧
      ∀ st, o = .client st → SMap.Inv st :=
  construct_empty H _ _ m fuel s ha

/-! ### lib.reactivity.map.constructor-invalid -/

theorem construct_not_iterable (m : Mode) (fuel : Nat) {s s' : S} {v : Val} (ht : v.truthy = true)
    (hv : H.getIter s v = (s', .notIterable)) : construct H rn rc m fuel s (some v) = some (s', .error .typeError) := by
  have hc : ∀ rd : Reader S β, collect H rd fuel s v = some (s', .error .typeError) := fun rd => by
    simp only [collect, getIterator, hv]
  have hs : ¬ Skipped .dev (some v) := by
    rintro (h | h) <;> (simp only [Option.getD_some] at h; subst h; cases ht)
  cases m with
  | prod => simp only [construct, Option.getD_some, ht, ite_true, hc]; rfl
  | dev => simp only [construct, native_collect H rn fuel s hs, Option.getD_some, hc]; rfl
  | server => simp only [construct, native_collect H rn fuel s hs, Option.getD_some, hc]; rfl

/-- lib.reactivity.map.constructor-invalid, first case: a truthy argument that is not iterable is a
    TypeError, in both variants and both modes. -/
theorem map_not_iterable (m : Mode) (fuel : Nat) {s s' : S} {v : Val} (ht : v.truthy = true)
    (hv : H.getIter s v = (s', .notIterable)) : newMap H m fuel s (some v) = some (s', .error .typeError) :=
  construct_not_iterable H _ _ m fuel ht hv

/-- lib.reactivity.map.constructor-invalid, second case, in both variants and both modes: the elements
    before it gave entries, and the next element `e` is no Object and is not iterable. The
    constructor throws a TypeError, after it closed the iterator of the argument. -/
theorem map_bad_element (m : Mode) {s s1 s2 s3 : S} {v e : Val} {it : Nat} {L : List (Val × Val)}
    (ht : v.truthy = true) (hg : H.getIter s v = (s1, .iter it))
    (hL : Items H (fun s v => some (readerOf (entryOf H) (destructure H) m s v)) it s1 L s2)
    (hn : H.next s2 it = (s3, .value e)) (ho : e.isObject = false) (he : (H.getIter s3 e).2 = .notIterable) :
    ∃ s4, (s4 = s3 ∨ s4 = (H.getIter s3 e).1) ∧ ∃ n, ∀ fuel, n < fuel →
      newMap H m fuel s (some v) = some (closeErr H s4 it, .error .typeError) := by
  have hs : ¬ Skipped m (some v) := by
    cases m
    case prod => simp [Skipped, ht]
    all_goals (rintro (h | h) <;> (simp only [Option.getD_some] at h; subst h; cases ht))
  have hr : ∃ s4, (s4 = s3 ∨ s4 = (H.getIter s3 e).1) ∧ readerOf (entryOf H) (destructure H) m s3 e = (s4, .error .typeError) := by
    cases m
    case prod =>
      refine ⟨_, .inr rfl, ?_⟩
      have : H.getIter s3 e = ((H.getIter s3 e).1, .notIterable) := by rw [← he]
      simp only [readerOf, destructure, getIterator]; rw [this]
    all_goals exact ⟨_, .inl rfl, by simp [readerOf, entryOf, ho]⟩
  obtain ⟨s4, h4, hr⟩ := hr
  exact ⟨s4, h4, construct_fails H _ _ hs (.inr ⟨s1, it, L, s2, hg, hL, .inr ⟨s3, e, s4, hn, hr, rfl⟩⟩)⟩

theorem construct_dev_throws (fuel : Nat) (s s' : S) (arg : Option Val) (e : Err) :
    construct H rn rc .dev fuel s arg = some (s', .error e) ↔ native H rn fuel s arg = some (s', .error e) := by
  simp only [construct, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨s1, r⟩, h, h1, h2⟩
    cases r with
    | ok d => cases h2
    | error x => cases h2; subst h1; exact h
  · intro h; exact ⟨_, h, rfl, rfl⟩

/-- lib.reactivity.map.constructor-invalid, third case: in development mode `new SvelteMap(arg)` throws
    exactly when `new Map(arg)` throws, with the same exception (in particular a TypeError) and the same
    effects on the program. `nativeMap` is the constructor of ECMA-262. -/
theorem map_dev_throws (fuel : Nat) (s s' : S) (arg : Option Val) (e : Err) :
    newMap H .dev fuel s arg = some (s', .error e) ↔ nativeMap H fuel s arg = some (s', .error e) :=
  construct_dev_throws H _ _ fuel s s' arg e

/-- When `new Map(arg)` throws, in terms of the program: no iterator, an exception of the iterator, or an
    element that is no Object or whose property "0" or "1" throws. -/
theorem nativeMap_throws (s s' : S) (arg : Option Val) (e : Err) :
    (∃ fuel, nativeMap H fuel s arg = some (s', .error e)) ↔
      ¬ Skipped .dev arg ∧ Fails H (entryOf H) s (arg.getD .undef) e s' := by
  constructor
  · rintro ⟨fuel, h⟩
    rcases construct_result H (entryOf H) (destructure H) ((map_dev_throws H fuel s s' arg e).mpr h) with ⟨L, _, he⟩ | ⟨hs, x, hF, he⟩
    · cases he
    · cases he; exact ⟨hs, hF⟩
  · rintro ⟨hs, hF⟩
    obtain ⟨n, hn⟩ := construct_fails H (entryOf H) (destructure H) (m := .dev) hs hF
    exact ⟨n + 1, (map_dev_throws H _ s s' arg e).mp (hn _ (Nat.lt_succ_self n))⟩

/-! ### lib.reactivity.map.constructor-unvalidated -/

theorem construct_falsy (fuel : Nat) (s : S) (v : Val) (hv : v.truthy = false) :
    ∃ st, construct H rn rc .prod fuel s (some v) = some (s, .ok (.client st)) ∧ SMap.Inv st ∧ st.data = [] ∧
      ∀ r, (SMap.read st r).1 = SMap.builtin r [] := by
  have hi : SMap.Inv (ofData ([] : List (Val × β))) := ofData_inv [] (by simp)
  exact ⟨ofData [], by simp [construct, hv], hi, rfl, fun r => SMap.read_builtin _ hi r⟩

/-- lib.reactivity.map.constructor-unvalidated, first part: in production mode every falsy argument gives an
    empty map, and no user code runs. -/
theorem map_prod_falsy (fuel : Nat) (s : S) (v : Val) (hv : v.truthy = false) :
    ∃ st, newMap H .prod fuel s (some v) = some (s, .ok (.client st)) ∧ SMap.Inv st ∧ st.data = [] ∧
      ∀ r, (SMap.read st r).1 = SMap.builtin r [] :=
  construct_falsy H _ _ fuel s v hv

/-- The falsy values are those of the requirement: `undefined`, `null`, `false`, `0`, `-0`, `NaN`, `0n` and the empty
    String. -/
theorem falsy_iff (v : Val) : v.truthy = false ↔
    v ∈ [.undef, .null, .bool false, .num 0, .negZero, .nan, .bigint 0, .str ""] := by
  cases v <;> simp [Val.truthy]

/-- lib.reactivity.map.constructor-unvalidated, second part: the key and the value of an element in production
    mode are the first two values of its iteration, `undefined` for a missing one. An iterator that gave two
    values is closed; one that ended is not. -/
theorem element_first_two {s s1 s2 : S} {e : Val} {it : Nat} (hg : H.getIter s e = (s1, .iter it)) :
    (H.next s1 it = (s2, .done) → destructure H s e = (s2, .ok (.undef, .undef))) ∧
    (∀ a s3, H.next s1 it = (s2, .value a) → H.next s2 it = (s3, .done) → destructure H s e = (s3, .ok (a, .undef))) ∧
    (∀ a b s3 s4, H.next s1 it = (s2, .value a) → H.next s2 it = (s3, .value b) → H.close s3 it = (s4, none) →
      destructure H s e = (s4, .ok (a, b))) := by
  refine ⟨fun h => ?_, fun a s3 h h' => ?_, fun a b s3 s4 h h' hc => ?_⟩ <;>
    simp only [destructure, (getIterator_iter H).mpr hg, h] <;> simp only [h'] <;> simp only [hc]

/-- The reader of production mode is the one of `element_first_two`: the entries that `map_constructor` speaks
    about in production mode are the first two values of the elements. -/
theorem map_prod_gives (s s' : S) (v : Val) (hv : v.truthy = true) (L : List (Val × Val)) :
    MapGives H .prod s (some v) L s' ↔ Iterates H (fun s v => some (destructure H s v)) s v L s' := by
  simp [MapGives, Gives, Skipped, hv, readerOf]

/-- lib.reactivity.map.constructor-unvalidated, third part: in production mode an element that is not iterable is a
    TypeError, also when it is an Object with the properties "0" and "1"; the iterator of the argument
    is closed. -/
theorem map_prod_bad_element {s s1 s2 s3 s4 : S} {v e : Val} {it : Nat} {L : List (Val × Val)}
    (ht : v.truthy = true) (hg : H.getIter s v = (s1, .iter it))
    (hL : Items H (fun s v => some (destructure H s v)) it s1 L s2)
    (hn : H.next s2 it = (s3, .value e)) (he : H.getIter s3 e = (s4, .notIterable)) :
    ∃ n, ∀ fuel, n < fuel → newMap H .prod fuel s (some v) = some (closeErr H s4 it, .error .typeError) :=
  construct_fails H _ _ (by simp [Skipped, ht])
    (.inr ⟨s1, it, L, s2, hg, hL, .inr ⟨s3, e, s4, hn, by simp [readerOf, destructure, getIterator, he], rfl⟩⟩)

/-! ### lib.reactivity.set.constructor, lib.reactivity.set.constructor-unvalidated -/

/-- The keys of `contents` for a set: `values()` gives the distinct elements in order of first occurrence. -/
theorem set_values (l : List Val) : akeys (contents (l.map fun v => (v, ()))) = firstOcc (l.map Val.canon) := by
  rw [contents_keys, List.map_map]; rfl

/-- lib.reactivity.set.constructor, first part, for every program, in both variants and both modes: when the argument
    gives the values `l`, `new SvelteSet(arg)` creates a set whose reads are those of a built-in set with
    the distinct values of `l` (SameValueZero) in order of first occurrence (`values`: `.keys`; `has`; `size`);
    and a set is created only so. -/
theorem set_constructor {m : Mode} {s s' : S} {arg : Option Val} :
    (∀ l : List Val, SetGives H m s arg (l.map fun v => (v, ())) s' →
      ∃ o, (∀ fuel, l.length < fuel → newSet H m fuel s arg = some (s', .ok o)) ∧
        o.read .keys = .keys (firstOcc (l.map Val.canon)) ∧
        (∀ k, o.read (.has k) = .bool (decide (k ∈ firstOcc (l.map Val.canon)))) ∧
        o.read .size = .num (firstOcc (l.map Val.canon)).length ∧
        ∀ st, o = .client st → SMap.Inv st ∧ SSet.elems st = firstOcc (l.map Val.canon)) ∧
    (∀ fuel o, newSet H m fuel s arg = some (s', .ok o) →
      ∃ l : List Val, SetGives H m s arg (l.map fun v => (v, ())) s' ∧ o.read .keys = .keys (firstOcc (l.map Val.canon))) := by
  constructor
  · intro l hl
    obtain ⟨o, h1, h2, h3⟩ := (created H (element H) (element H)).1 _ hl
    refine ⟨o, fun fuel hf => h1 fuel (by simpa using hf), ?_, fun k => ?_, ?_, fun st h => ?_⟩
    · rw [h2, SMap.builtin, set_values]
    · rw [h2, SMap.builtin, set_values]
    · rw [h2, SMap.builtin, ← set_values]; simp [akeys]
    · exact ⟨(h3 st h).1, by rw [SSet.elems, (h3 st h).2, set_values]⟩
  · intro fuel o h
    obtain ⟨L, hL, hr⟩ := (created H (element H) (element H)).2 fuel o h
    have e : ∀ L : List (Val × Unit), L = (L.map (·.1)).map fun v => (v, ()) := fun L => by
      induction L with
      | nil => rfl
      | cons p L ih => rw [List.map_cons, List.map_cons, ← ih]
    refine ⟨L.map (·.1), e L ▸ hL, ?_⟩
    rw [hr, SMap.builtin, ← set_values, ← e L]

/-- lib.reactivity.set.constructor, second part: no argument, `undefined` and `null` create an empty set. -/
theorem set_constructor_empty (m : Mode) (fuel : Nat) (s : S) {arg : Option Val}
    (ha : arg = none ∨ arg = some .undef ∨ arg = some .null) :
    ∃ o, newSet H m fuel s arg = some (s, .ok o) ∧ (∀ r, o.read r = SMap.builtin r []) ∧
      ∀ st, o = .client st → SMap.Inv st :=
  construct_empty H _ _ m fuel s ha

/-- lib.reactivity.set.constructor, third part: a truthy argument that is not iterable is a TypeError, in both variants
    and both modes. -/
theorem set_not_iterable (m : Mode) (fuel : Nat) {s s' : S} {v : Val} (ht : v.truthy = true)
    (hv : H.getIter s v = (s', .notIterable)) : newSet H m fuel s (some v) = some (s', .error .typeError) :=
  construct_not_iterable H _ _ m fuel ht hv

/-- lib.reactivity.set.constructor, fourth part: in development mode `new SvelteSet(arg)` throws exactly when
    `new Set(arg)` throws, with the same exception. -/
theorem set_dev_throws (fuel : Nat) (s s' : S) (arg : Option Val) (e : Err) :
    newSet H .dev fuel s arg = some (s', .error e) ↔ nativeSet H fuel s arg = some (s', .error e) :=
  construct_dev_throws H _ _ fuel s s' arg e

/-- When `new Set(arg)` throws, in terms of the program: a value that is not `undefined` or `null` and gives no
    iterator, or an exception of the iterator (an element never throws). -/
theorem nativeSet_throws (s s' : S) (arg : Option Val) (e : Err) :
    (∃ fuel, nativeSet H fuel s arg = some (s', .error e)) ↔
      ¬ Skipped .dev arg ∧ (getIterator H s (arg.getD .undef) = (s', .error e) ∨
        ∃ s1 it l s2, H.getIter s (arg.getD .undef) = (s1, .iter it) ∧
          Items H (fun s v => some (element H s v)) it s1 l s2 ∧ H.next s2 it = (s', .throws e)) := by
  constructor
  · rintro ⟨fuel, h⟩
    rcases construct_result H (element H) (element H) ((set_dev_throws H fuel s s' arg e).mpr h) with ⟨L, _, he⟩ | ⟨hs, x, hF, he⟩
    · cases he
    · cases he
      refine ⟨hs, ?_⟩
      rcases hF with h | ⟨s1, it, l, s2, hg, hl, h | ⟨s3, x, s4, _, hr, _⟩⟩
      · exact .inl h
      · exact .inr ⟨s1, it, l, s2, hg, hl, h⟩
      · simp [readerOf, element] at hr
  · rintro ⟨hs, hF⟩
    have hF' : Fails H (element H) s (arg.getD .undef) e s' := by
      rcases hF with h | ⟨s1, it, l, s2, hg, hl, h⟩
      · exact .inl h
      · exact .inr ⟨s1, it, l, s2, hg, hl, .inl h⟩
    obtain ⟨n, hn⟩ := construct_fails H (element H) (element H) (m := .dev) hs hF'
    exact ⟨n + 1, (set_dev_throws H _ s s' arg e).mp (hn _ (Nat.lt_succ_self n))⟩

/-- lib.reactivity.set.constructor-unvalidated: in production mode every falsy argument (`falsy_iff`) gives an empty
    set, and no user code runs. -/
theorem set_prod_falsy (fuel : Nat) (s : S) (v : Val) (hv : v.truthy = false) :
    ∃ st, newSet H .prod fuel s (some v) = some (s, .ok (.client st)) ∧ SMap.Inv st ∧ SSet.elems st = [] ∧
      ∀ r, (SMap.read st r).1 = SMap.builtin r [] := by
  obtain ⟨st, h1, h2, h3, h4⟩ := construct_falsy H (element H) (element H) fuel s v hv
  exact ⟨st, h1, h2, by simp [SSet.elems, h3], h4⟩

end Pkg20StdlibReactivity02
end SvelteStdlib
