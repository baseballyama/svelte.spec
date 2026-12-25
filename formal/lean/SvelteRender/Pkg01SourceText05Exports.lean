/-
  Annex D.6 (SvelteRender), package 01-source-text-05: the exports of a component module and of a Svelte
  module (sec-component-module-exports, sec-svelte-modules-runtime).

  `Exports P m x b` states, from the syntax of the scripts, that the exports that ECMA-262 gives to the
  statements of module `m` make `b` a binding of the name `x`. `nsBnd_iff`: the namespace object that the
  model uses has the property `x`, bound to `b`, if and only if `b` is the only such binding. So the
  bound `Program.depth` of `resolve` loses nothing (`via_depth`).
-/
import SvelteRender.Pkg01SourceText05Runs

namespace SvelteRender.Pkg01SourceText05

/-- The names that a statement exports by itself (all but `export *`). -/
def Item.names : Item → List String
  | .decl _ _ x _ true => [x]
  | .func f _ _ _ true => [f]
  | .exportList specs | .exportFrom _ specs => specs.map (·.2)
  | .exportStarAs _ n => [n]
  | .exportDefault _ => ["default"]
  | _ => []

/-- The names that a module exports by itself: those of the statements of its script (for a component,
    of its module script), and, for a component, `default`. -/
def ownNames (P : Program) (m : Nat) : List String :=
  (P.items m).flatMap Item.names ++ (match P.comp m with | some _ => ["default"] | none => [])

/-- No module exports a name twice: an early error (ECMA-262, 16.2.1.1), and an export named `default`
    in the module script of a component is one too (sec-script-exports-early-errors). -/
def Program.Unique (P : Program) : Prop := ∀ m, (ownNames P m).Nodup

/-- **The exports that the statements declare** (source.interface.named-exports, ECMA-262, 16.2.3): `b` is
    a binding that module `m` exports with the name `x`. -/
inductive Exports (P : Program) : Nat → String → Bnd → Prop
  | decl {m c r x v} : .decl c r x v true ∈ P.items m → Exports P m x (.var (.mod m) x)
  | func {m f ps b r} : .func f ps b r true ∈ P.items m → Exports P m f (.var (.mod m) f)
  | defaultValue {m v} : .exportDefault v ∈ P.items m → Exports P m "default" (.var (.mod m) "*default*")
  | local {m specs l n} : .exportList specs ∈ P.items m → (l, n) ∈ specs →
      importIn (P.allItems m) l = none → Exports P m n (.var (.mod m) l)
  | imported {m specs l n m' i b} : .exportList specs ∈ P.items m → (l, n) ∈ specs →
      importIn (P.allItems m) l = some (m', some i) → Exports P m' i b → Exports P m n b
  | importedNs {m specs l n m'} : .exportList specs ∈ P.items m → (l, n) ∈ specs →
      importIn (P.allItems m) l = some (m', none) → Exports P m n (.ns m')
  | from {m m' specs i n b} : .exportFrom m' specs ∈ P.items m → (i, n) ∈ specs →
      Exports P m' i b → Exports P m n b
  | starAs {m m' n} : .exportStarAs m' n ∈ P.items m → Exports P m n (.ns m')
  | star {m m' x b} : .exportStar m' ∈ P.items m → x ≠ "default" → x ∉ ownNames P m →
      Exports P m' x b → Exports P m x b
  | component {m C} : P.comp m = some C → Exports P m "default" (.comp m)

/-! ## The entries -/

/-- `Exports` on the export entries, with a bound on the length of the chain of modules. -/
inductive Via (P : Program) (b : Bnd) : Nat → Nat → String → Prop
  | bnd {n m x} : .bnd x b ∈ record P m → Via P b (n + 1) m x
  | ind {n m x m' i} : .ind x m' i ∈ record P m → Via P b n m' i → Via P b (n + 1) m x
  | star {n m x m'} : .star m' ∈ record P m → x ≠ "default" → x ∉ (record P m).filterMap Entry.name →
      Via P b n m' x → Via P b (n + 1) m x

variable {P : Program}

theorem localEntry_name (all : List Item) (m : Nat) (l n : String) : (localEntry all m l n).name = some n := by
  unfold localEntry
  split <;> rfl

theorem entries_names (all : List Item) (m : Nat) (it : Item) :
    (it.entries all m).filterMap Entry.name = it.names := by
  cases it with
  | decl c r x v e => cases e <;> rfl
  | func f ps b r e => cases e <;> rfl
  | exportList specs =>
    simp only [Item.entries, Item.names, List.filterMap_map]
    induction specs with
    | nil => rfl
    | cons s l ih => simp [localEntry_name, ih]
  | exportFrom m' specs =>
    simp only [Item.entries, Item.names, List.filterMap_map]
    induction specs with
    | nil => rfl
    | cons s l ih => simp only [List.filterMap_cons, Function.comp, Entry.name, List.map_cons]; rw [← ih]
  | _ => rfl

theorem record_names (m : Nat) : (record P m).filterMap Entry.name = ownNames P m := by
  unfold record ownNames
  rw [List.filterMap_append, List.filterMap_flatMap]
  congr 1
  · congr 1; funext it; exact entries_names _ _ it
  · cases P.comp m <;> rfl

theorem mem_record {m : Nat} {e : Entry} : e ∈ record P m ↔
    (∃ it ∈ P.items m, e ∈ it.entries (P.allItems m) m) ∨ (e = .bnd "default" (.comp m) ∧ (P.comp m).isSome) := by
  unfold record
  rw [List.mem_append, List.mem_flatMap]
  cases P.comp m <;> simp

theorem exports_of_via {b : Bnd} {n m : Nat} {x : String} (h : Via P b n m x) : Exports P m x b := by
  induction h with
  | @bnd n m x h =>
    rcases mem_record.mp h with ⟨it, hi, h⟩ | ⟨h, hc⟩
    · cases it with
      | decl c r y v e => cases e <;> simp [Item.entries] at h; obtain ⟨rfl, rfl⟩ := h; exact .decl hi
      | func f ps bd r e => cases e <;> simp [Item.entries] at h; obtain ⟨rfl, rfl⟩ := h; exact .func hi
      | exportList specs =>
        obtain ⟨⟨l, n'⟩, hs, h⟩ := List.mem_map.mp h
        unfold localEntry at h
        split at h
        · cases h
        · rename_i hl; cases h; exact .importedNs hi hs hl
        · rename_i hl; cases h; exact .local hi hs hl
      | exportFrom m' specs => obtain ⟨s, hs, h⟩ := List.mem_map.mp h; cases h
      | exportStar m' => simp [Item.entries] at h
      | exportStarAs m' n' => simp [Item.entries] at h; obtain ⟨rfl, rfl⟩ := h; exact .starAs hi
      | exportDefault v => simp [Item.entries] at h; obtain ⟨rfl, rfl⟩ := h; exact .defaultValue hi
      | _ => cases h
    · cases h
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hc
      exact .component hC
  | @ind n m x m' i h _ ih =>
    rcases mem_record.mp h with ⟨it, hi, h⟩ | ⟨h, _⟩
    · cases it with
      | decl c r y v e => cases e <;> simp [Item.entries] at h
      | func f ps bd r e => cases e <;> simp [Item.entries] at h
      | exportList specs =>
        obtain ⟨⟨l, n'⟩, hs, h⟩ := List.mem_map.mp h
        unfold localEntry at h
        split at h
        · rename_i hl; cases h; exact .imported hi hs hl ih
        · cases h
        · cases h
      | exportFrom m2 specs => obtain ⟨⟨i', n'⟩, hs, h⟩ := List.mem_map.mp h; cases h; exact .from hi hs ih
      | exportStar m' => simp [Item.entries] at h
      | exportStarAs m' n' => simp [Item.entries] at h
      | exportDefault v => simp [Item.entries] at h
      | _ => cases h
    · cases h
  | @star n m x m' h hd hn _ ih =>
    rw [record_names] at hn
    rcases mem_record.mp h with ⟨it, hi, h⟩ | ⟨h, _⟩
    · cases it with
      | decl c r y v e => cases e <;> simp [Item.entries] at h
      | func f ps bd r e => cases e <;> simp [Item.entries] at h
      | exportList specs =>
        obtain ⟨⟨l, n'⟩, hs, h⟩ := List.mem_map.mp h
        unfold localEntry at h
        split at h <;> cases h
      | exportFrom m2 specs => obtain ⟨⟨i', n'⟩, hs, h⟩ := List.mem_map.mp h; cases h
      | exportStar m2 => simp [Item.entries] at h; subst h; exact .star hi hd hn ih
      | exportStarAs m' n' => simp [Item.entries] at h
      | exportDefault v => simp [Item.entries] at h
      | _ => cases h
    · cases h

theorem via_of_exports {b : Bnd} {m : Nat} {x : String} (h : Exports P m x b) : ∃ n, Via P b n m x := by
  have mem : ∀ {m : Nat} {it : Item} {e : Entry}, it ∈ P.items m → e ∈ it.entries (P.allItems m) m →
      e ∈ record P m := fun h h' => mem_record.mpr (.inl ⟨_, h, h'⟩)
  induction h with
  | decl h => exact ⟨1, .bnd (mem h (by simp [Item.entries]))⟩
  | func h => exact ⟨1, .bnd (mem h (by simp [Item.entries]))⟩
  | defaultValue h => exact ⟨1, .bnd (mem h (by simp [Item.entries]))⟩
  | «local» h hs hl => exact ⟨1, .bnd (mem h (List.mem_map.mpr ⟨_, hs, by simp [localEntry, hl]⟩))⟩
  | imported h hs hl _ ih =>
    obtain ⟨n, ih⟩ := ih
    exact ⟨n + 1, .ind (mem h (List.mem_map.mpr ⟨_, hs, by simp only [localEntry, hl]⟩)) ih⟩
  | importedNs h hs hl => exact ⟨1, .bnd (mem h (List.mem_map.mpr ⟨_, hs, by simp [localEntry, hl]⟩))⟩
  | «from» h hs _ ih =>
    obtain ⟨n, ih⟩ := ih
    exact ⟨n + 1, .ind (mem h (List.mem_map.mpr ⟨_, hs, rfl⟩)) ih⟩
  | starAs h => exact ⟨1, .bnd (mem h (by simp [Item.entries]))⟩
  | star h hd hn _ ih =>
    obtain ⟨n, ih⟩ := ih
    exact ⟨n + 1, .star (mem h (by simp [Item.entries])) hd (by rw [record_names]; exact hn) ih⟩
  | component h => exact ⟨1, .bnd (mem_record.mpr (.inr ⟨rfl, by rw [h]; rfl⟩))⟩

/-! ## `direct` and `stars` -/

theorem mem_stars {m : Nat} : ∀ {es : List Entry}, m ∈ stars es ↔ .star m ∈ es
  | [] => by simp [stars]
  | .bnd _ _ :: es => by simp [stars, mem_stars (es := es)]
  | .ind _ _ _ :: es => by simp [stars, mem_stars (es := es)]
  | .star _ :: es => by simp [stars, mem_stars (es := es)]

theorem direct_none {x : String} : ∀ {es : List Entry}, direct x es = none ↔ x ∉ es.filterMap Entry.name
  | [] => by simp [direct]
  | .bnd n b :: es => by
    by_cases h : n = x
    · simp [direct, h, Entry.name]
    · simp [direct, h, Entry.name, direct_none (es := es), Ne.symm h]
  | .ind n m i :: es => by
    by_cases h : n = x
    · simp [direct, h, Entry.name]
    · simp [direct, h, Entry.name, direct_none (es := es), Ne.symm h]
  | .star m :: es => by simp [direct, Entry.name, direct_none (es := es)]

/-- The entry that `direct` finds. -/
def toEntry (x : String) : Bnd ⊕ (Nat × String) → Entry
  | .inl b => .bnd x b
  | .inr (m, i) => .ind x m i

theorem direct_mem {x : String} {r : Bnd ⊕ (Nat × String)} : ∀ {es : List Entry}, direct x es = some r →
    toEntry x r ∈ es
  | [], h => by cases h
  | .bnd n b :: es, h => by
    unfold direct at h
    split at h
    · rename_i hn; cases h; subst hn; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (direct_mem h)
  | .ind n m i :: es, h => by
    unfold direct at h
    split at h
    · rename_i hn; cases h; subst hn; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (direct_mem h)
  | .star m :: es, h => List.mem_cons_of_mem _ (direct_mem (es := es) h)

/-- An entry with a name, when no name occurs twice, is the only one with this name. -/
theorem entry_unique {x : String} : ∀ {es : List Entry}, (es.filterMap Entry.name).Nodup → ∀ {e e' : Entry},
    e ∈ es → e' ∈ es → e.name = some x → e'.name = some x → e = e'
  | [], _, _, _, h, _, _, _ => by cases h
  | a :: es, hn, e, e', h, h', hx, hx' => by
    have hn' : (es.filterMap Entry.name).Nodup ∧ ∀ y, a.name = some y → y ∉ es.filterMap Entry.name := by
      cases ha : a.name with
      | none => rw [List.filterMap_cons_none ha] at hn; exact ⟨hn, by simp⟩
      | some y =>
        rw [List.filterMap_cons_some ha] at hn
        obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
        exact ⟨h2, fun z hz => by cases hz; exact h1⟩
    rcases List.mem_cons.mp h with rfl | g <;> rcases List.mem_cons.mp h' with rfl | g'
    · rfl
    · exact absurd (List.mem_filterMap.mpr ⟨e', g', hx'⟩) (hn'.2 x hx)
    · exact absurd (List.mem_filterMap.mpr ⟨e, g, hx⟩) (hn'.2 x hx')
    · exact entry_unique hn'.1 g g' hx hx'

/-! ## The result of `resolve` -/

/-- The meaning of a result of ResolveExport for the set `S` of the bindings that chains of exports
    reach: one binding, none, or two different ones. -/
def Res.Means (r : Res) (S : Bnd → Prop) : Prop := match r with
  | .found b => ∀ b', S b' ↔ b' = b
  | .notFound => ∀ b', ¬ S b'
  | .ambiguous => ∃ a b, a ≠ b ∧ S a ∧ S b

theorem Res.Means.congr {r : Res} {S T : Bnd → Prop} (h : r.Means S) (hs : ∀ b, S b ↔ T b) : r.Means T := by
  have : S = T := funext fun b => propext (hs b)
  exact this ▸ h

theorem joinStar_means {r s : Res} {S T : Bnd → Prop} (h : r.Means S) (h' : s.Means T) :
    (joinStar r s).Means (fun b => S b ∨ T b) := by
  unfold joinStar
  split
  · obtain ⟨a, b, h1, h2, h3⟩ := h; exact ⟨a, b, h1, .inl h2, .inl h3⟩
  · exact h.congr (fun b => ⟨.inl, fun h => h.resolve_right (h' b)⟩)
  · exact h'.congr (fun b => ⟨.inr, fun hb => hb.resolve_left (h b)⟩)
  · obtain ⟨a, b, h1, h2, h3⟩ := h'; exact ⟨a, b, h1, .inr h2, .inr h3⟩
  · rename_i a b
    split
    · rename_i hab; subst hab
      exact fun c => ⟨fun hc => hc.elim (h c).mp (h' c).mp, fun hc => .inl ((h c).mpr hc)⟩
    · rename_i hab
      exact ⟨a, b, hab, .inl ((h a).mpr rfl), .inr ((h' b).mpr rfl)⟩

theorem foldl_means {α : Type} (f : α → Res) (S : α → Bnd → Prop) (hf : ∀ a, (f a).Means (S a)) :
    ∀ (l : List α) (r : Res) (T : Bnd → Prop), r.Means T →
      ((l.map f).foldl joinStar r).Means (fun b => T b ∨ ∃ a ∈ l, S a b)
  | [], r, T, h => h.congr (fun b => by simp)
  | a :: l, r, T, h => (foldl_means f S hf l _ _ (joinStar_means h (hf a))).congr (fun b => by
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc])

theorem resolve_means (hu : P.Unique) : ∀ (n m : Nat) (x : String),
    (resolve P n m x).Means (fun b => Via P b n m x)
  | 0, _, _ => fun _ h => by cases h
  | n + 1, m, x => by
    have hu' : ((record P m).filterMap Entry.name).Nodup := by rw [record_names]; exact hu m
    have own : ∀ {b : Bnd}, direct x (record P m) ≠ none → Via P b (n + 1) m x →
        .bnd x b ∈ record P m ∨ ∃ m' i, .ind x m' i ∈ record P m ∧ Via P b n m' i := by
      intro b hd h
      cases h with
      | bnd h => exact .inl h
      | ind h h' => exact .inr ⟨_, _, h, h'⟩
      | star _ _ h => exact absurd (direct_none.mpr h) hd
    unfold resolve
    split
    · rename_i b hd
      have hm := direct_mem hd
      intro b'
      constructor
      · intro h
        rcases own (by rw [hd]; simp) h with h | ⟨m', i, h, -⟩
        · have := entry_unique hu' h hm rfl rfl; injection this
        · have := entry_unique hu' h hm rfl rfl; cases this
      · rintro rfl; exact .bnd hm
    · rename_i m' i hd
      have hm := direct_mem hd
      refine (resolve_means hu n m' i).congr fun b => ⟨fun h => .ind hm h, fun h => ?_⟩
      rcases own (by rw [hd]; simp) h with h | ⟨m2, i2, h, h'⟩
      · have := entry_unique hu' h hm rfl rfl; cases this
      · have := entry_unique hu' h hm rfl rfl; cases this; exact h'
    · rename_i hd
      have hn := direct_none.mp hd
      have hown : ∀ {b : Bnd}, Via P b (n + 1) m x → x ≠ "default" ∧
          ∃ m', .star m' ∈ record P m ∧ Via P b n m' x := by
        intro b h
        cases h with
        | bnd h => exact absurd (List.mem_filterMap (f := Entry.name).mpr ⟨_, h, rfl⟩) hn
        | ind h _ => exact absurd (List.mem_filterMap (f := Entry.name).mpr ⟨_, h, rfl⟩) hn
        | star h h1 _ h2 => exact ⟨h1, _, h, h2⟩
      split
      · rename_i hx
        exact fun b h => (hown h).1 hx
      · rename_i hx
        refine (foldl_means (fun m' => resolve P n m' x) (fun m' b => Via P b n m' x)
          (fun m' => resolve_means hu n m' x) (stars (record P m)) .notFound (fun _ => False)
          (fun _ h => h)).congr fun b => ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨m', h1, h2⟩ := h.resolve_left id
          exact .star (mem_stars.mp h1) hx hn h2
        · obtain ⟨-, m', h1, h2⟩ := hown h
          exact .inr ⟨m', mem_stars.mpr h1, h2⟩

/-! ## The bound loses nothing -/

theorem Via.succ {b : Bnd} {n m : Nat} {x : String} (h : Via P b n m x) : Via P b (n + 1) m x := by
  induction h with
  | bnd h => exact .bnd h
  | ind h _ ih => exact .ind h ih
  | star h h1 h2 _ ih => exact .star h h1 h2 ih

theorem Via.le {b : Bnd} {n n' m : Nat} {x : String} (h : Via P b n m x) (hn : n ≤ n') : Via P b n' m x := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- The names that the re-exports of a module import. -/
def Module.imported (M : Module) : List String :=
  M.items.flatMap (fun it => match it with
    | .exportFrom _ specs => specs.map (·.1)
    | .exportList specs => specs.filterMap (fun s =>
        (importIn (M.items ++ (match M.comp with | some c => c.items | none => [])) s.1).bind (·.2))
    | _ => [])

/-- The number of names that the re-exports of a module can import. -/
def Module.specs (M : Module) : Nat := (M.items.map (fun it => match it with
  | .exportFrom _ specs | .exportList specs => specs.length
  | _ => 0)).sum

theorem flatMap_length_le {α β : Type} (f : α → List β) (g : α → Nat) (h : ∀ a, (f a).length ≤ g a) :
    ∀ l : List α, (l.flatMap f).length ≤ (l.map g).sum
  | [] => by simp
  | a :: l => by
    have := flatMap_length_le f g h l
    have := h a
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]; omega

theorem imported_le (M : Module) : M.imported.length ≤ M.specs := by
  refine flatMap_length_le _ _ (fun it => ?_) _
  split
  · simp
  · exact List.length_filterMap_le _ _
  · simp

/-- The places that a chain of exports from the name `x` can visit. -/
def places (P : Program) (x : String) : List (Nat × String) :=
  (List.range P.mods.length).flatMap (fun m => (x :: P.mods.flatMap Module.imported).map (fun n => (m, n)))

theorem places_length (x : String) : (places P x).length < P.depth := by
  have h1 : (P.mods.flatMap Module.imported).length ≤ (P.mods.map Module.specs).sum :=
    flatMap_length_le _ _ imported_le _
  have h2 : ∀ (l : List Nat), (l.flatMap (fun m =>
      (x :: P.mods.flatMap Module.imported).map (fun n => (m, n)))).length =
        l.length * (1 + (P.mods.flatMap Module.imported).length) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
      simp only [List.length_map, List.length_cons]; omega
  have h3 : P.depth = P.mods.length * (1 + (P.mods.map Module.specs).sum) + 1 := rfl
  rw [h3]
  unfold places
  rw [h2, List.length_range]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega))

theorem record_lt {m : Nat} {e : Entry} (h : e ∈ record P m) : ∃ M, P.mods[m]? = some M := by
  cases hM : P.mods[m]? with
  | some M => exact ⟨M, rfl⟩
  | none =>
    rcases mem_record.mp h with ⟨it, hi, -⟩ | ⟨-, hc⟩
    · simp [Program.items, hM] at hi
    · simp [Program.comp, hM] at hc

theorem mem_imported {m m' : Nat} {n i : String} (h : .ind n m' i ∈ record P m) :
    i ∈ P.mods.flatMap Module.imported := by
  obtain ⟨M, hM⟩ := record_lt h
  have hi : P.items m = M.items := by simp [Program.items, hM]
  have ha : P.allItems m = M.items ++ (match M.comp with | some c => c.items | none => []) := by
    unfold Program.allItems Program.instItems Program.comp
    rw [hi, hM]; rfl
  refine List.mem_flatMap.mpr ⟨M, List.mem_of_getElem? hM, ?_⟩
  rcases mem_record.mp h with ⟨it, hit, h⟩ | ⟨h, -⟩
  · rw [hi] at hit; rw [ha] at h
    refine List.mem_flatMap.mpr ⟨it, hit, ?_⟩
    cases it with
    | decl c r y v e => cases e <;> simp [Item.entries] at h
    | func f ps bd r e => cases e <;> simp [Item.entries] at h
    | exportList specs =>
      obtain ⟨⟨l, n'⟩, hs, h⟩ := List.mem_map.mp h
      unfold localEntry at h
      split at h
      · rename_i hl; cases h
        exact List.mem_filterMap.mpr ⟨_, hs, by rw [hl]; rfl⟩
      · cases h
      · cases h
    | exportFrom m2 specs =>
      obtain ⟨⟨i', n'⟩, hs, h⟩ := List.mem_map.mp h; cases h
      exact List.mem_map.mpr ⟨_, hs, rfl⟩
    | exportStar m' => simp [Item.entries] at h
    | exportStarAs m' n' => simp [Item.entries] at h
    | exportDefault v => simp [Item.entries] at h
    | _ => cases h
  · cases h

/-- A shortest chain of exports visits different places. -/
theorem shortest {b : Bnd} {x0 : String} : ∀ {n m : Nat} {x : String}, Via P b n m x → ¬ Via P b (n - 1) m x →
    x ∈ x0 :: P.mods.flatMap Module.imported →
    ∃ l : List (Nat × String), l.length = n ∧ l.Nodup ∧ (∀ p ∈ l, p ∈ places P x0) ∧
      ∀ p ∈ l, ∃ k, k ≤ n ∧ Via P b k p.1 p.2 ∧ ¬ Via P b (k - 1) p.1 p.2 := by
  intro n m x h
  have here : ∀ {m x} {e : Entry}, e ∈ record P m → x ∈ x0 :: P.mods.flatMap Module.imported →
      (m, x) ∈ places P x0 := fun h hx => by
    obtain ⟨M, hM⟩ := record_lt h
    exact List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hM).1,
      List.mem_map.mpr ⟨_, hx, rfl⟩⟩
  have more : ∀ {n m x m' x'}, Via P b (n + 1) m x → ¬ Via P b n m x → (m, x) ∈ places P x0 →
      (Via P b (n - 1) m' x' → Via P b (n - 1 + 1) m x) → Via P b n m' x' →
      (¬ Via P b (n - 1) m' x' → ∃ l : List (Nat × String), l.length = n ∧ l.Nodup ∧
        (∀ p ∈ l, p ∈ places P x0) ∧ ∀ p ∈ l, ∃ k, k ≤ n ∧ Via P b k p.1 p.2 ∧ ¬ Via P b (k - 1) p.1 p.2) →
      ∃ l : List (Nat × String), l.length = n + 1 ∧ l.Nodup ∧ (∀ p ∈ l, p ∈ places P x0) ∧
        ∀ p ∈ l, ∃ k, k ≤ n + 1 ∧ Via P b k p.1 p.2 ∧ ¬ Via P b (k - 1) p.1 p.2 := by
    intro n m x m' x' h hs hp hstep h' ih
    have hn : 0 < n := by
      cases n with
      | zero => cases h'
      | succ n => omega
    have hs' : ¬ Via P b (n - 1) m' x' := fun hv => hs (by
      have := hstep hv; rwa [show n - 1 + 1 = n by omega] at this)
    obtain ⟨l, h1, h2, h3, h4⟩ := ih hs'
    refine ⟨(m, x) :: l, by simp [h1], List.nodup_cons.mpr ⟨fun hm => ?_, h2⟩, fun p hq => ?_, fun p hq => ?_⟩
    · obtain ⟨k, k1, k2, -⟩ := h4 _ hm
      exact hs (k2.le k1)
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact h3 p hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨n + 1, Nat.le_refl _, h, hs⟩
      · obtain ⟨k, k1, k2⟩ := h4 p hq; exact ⟨k, by omega, k2⟩
  induction h with
  | @bnd n m x h =>
    intro hs hx
    cases n with
    | zero =>
      exact ⟨[(m, x)], rfl, by simp, fun p hp => by
        rw [List.mem_singleton] at hp; subst hp; exact here h hx, fun p hp => by
        rw [List.mem_singleton] at hp; subst hp; exact ⟨1, Nat.le_refl _, .bnd h, hs⟩⟩
    | succ n => exact absurd (.bnd h) hs
  | @ind n m x m' i h h' ih =>
    intro hs hx
    exact more (.ind h h') hs (here h hx) (fun hv => .ind h hv) h'
      (fun hs' => ih hs' (List.mem_cons_of_mem _ (mem_imported h)))
  | @star n m x m' h h1 h2 h' ih =>
    intro hs hx
    exact more (.star h h1 h2 h') hs (here h hx) (fun hv => .star h h1 h2 hv) h' (fun hs' => ih hs' hx)

/-- **The bound of `resolve` loses nothing**: what a chain of exports of any length reaches, a chain
    within the bound reaches. -/
theorem via_depth {b : Bnd} : ∀ {n m : Nat} {x : String}, Via P b n m x → Via P b P.depth m x
  | 0, _, _, h => by cases h
  | n + 1, m, x, h => by
    by_cases hs : Via P b n m x
    · exact via_depth hs
    · obtain ⟨l, h1, h2, h3, -⟩ := shortest (x0 := x) h hs List.mem_cons_self
      have := h2.length_le_of_subset h3
      exact h.le (by have := places_length (P := P) x; omega)

theorem exports_iff {b : Bnd} {m : Nat} {x : String} : Exports P m x b ↔ Via P b P.depth m x :=
  ⟨fun h => via_depth (via_of_exports h).choose_spec, exports_of_via⟩

/-- **The result of ResolveExport** (ECMA-262, 16.2.1.7.2.2): a binding if and only if it is the only one
    that the statements export with this name. -/
theorem resolve_found (hu : P.Unique) {m : Nat} {x : String} {b : Bnd} :
    resolve P P.depth m x = .found b ↔ ∀ b', Exports P m x b' ↔ b' = b := by
  have h := resolve_means hu P.depth m x
  simp only [exports_iff]
  generalize resolve P P.depth m x = r at h
  cases r with
  | found a =>
    refine ⟨fun e => by cases e; exact h, fun e => ?_⟩
    rw [(e a).mp ((h a).mpr rfl)]
  | notFound => exact ⟨fun e => (by cases e), fun e => absurd ((e b).mpr rfl) (h b)⟩
  | ambiguous =>
    obtain ⟨a, c, h1, h2, h3⟩ := h
    exact ⟨fun h => (nomatch h), fun h => absurd (((h a).mp h2).trans ((h c).mp h3).symm) h1⟩

theorem mem_addNames {x : String} : ∀ {ns l : List String},
    x ∈ l ∨ (x ≠ "default" ∧ x ∈ ns) → x ∈ addNames l ns
  | [], l, h => h.elim id (fun h => by cases h.2)
  | n :: ns, l, h => by
    show x ∈ addNames _ ns
    refine mem_addNames ?_
    dsimp only
    rcases h with h | ⟨h, h'⟩
    · left; split
      · exact h
      · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h' with rfl | h'
      · left; split
        · rename_i hc; exact hc.resolve_left h
        · simp
      · exact .inr ⟨h, h'⟩

theorem mem_foldl_addNames {x : String} : ∀ {ls : List (List String)} {l : List String},
    x ∈ l ∨ (x ≠ "default" ∧ ∃ ns ∈ ls, x ∈ ns) → x ∈ ls.foldl addNames l
  | [], l, h => h.elim id (fun ⟨_, _, h, _⟩ => by cases h)
  | ns :: ls, l, h => by
    refine mem_foldl_addNames (ls := ls) ?_
    rcases h with h | ⟨h, ns', h1, h2⟩
    · exact .inl (mem_addNames (.inl h))
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact .inl (mem_addNames (.inr ⟨h, h2⟩))
      · exact .inr ⟨h, ns', h1, h2⟩

theorem mem_exportedNames {b : Bnd} {n m : Nat} {x : String} (h : Via P b n m x) :
    x ∈ exportedNames P n m := by
  induction h with
  | bnd h => exact mem_foldl_addNames (.inl (List.mem_filterMap.mpr ⟨_, h, rfl⟩))
  | ind h _ _ => exact mem_foldl_addNames (.inl (List.mem_filterMap.mpr ⟨_, h, rfl⟩))
  | @star n m x m' h h1 _ _ ih =>
    exact mem_foldl_addNames (.inr ⟨h1, _, List.mem_map.mpr ⟨m', mem_stars.mpr h, rfl⟩, ih⟩)

/-- **The exports of the module are those of its script** (source.interface.named-exports,
    source.interface.default-export, source.module.evaluation): the namespace object of module `m` has the
    property `x` bound to `b` if and only if `b` is the one binding that the statements of the script
    export with the name `x`, or `x` is `default` and `b` is the component. -/
theorem nsBnd_iff (hu : P.Unique) {m : Nat} {x : String} {b : Bnd} :
    nsBnd P m x = some b ↔ ∀ b', Exports P m x b' ↔ b' = b := by
  rw [← resolve_found hu]
  unfold nsBnd
  constructor
  · intro h
    split at h
    · split at h
      · rename_i hr; cases h; exact hr
      · cases h
    · cases h
  · intro h
    have := exports_iff.mp (((resolve_found hu).mp h b).mpr rfl)
    rw [ite_eq_left (mem_exportedNames this), h]

theorem mem_nsKeys {m : Nat} {x : String} : x ∈ nsKeys P m ↔ ∃ b, nsBnd P m x = some b := by
  unfold nsKeys
  rw [List.mem_filter, Option.isSome_iff_exists]
  refine ⟨fun h => h.2, fun ⟨b, h⟩ => ⟨?_, b, h⟩⟩
  unfold nsBnd at h
  split at h
  · assumption
  · cases h

/-- What a module exports with a name is a variable of a module, a component or a namespace object: never
    a binding of an instance. -/
theorem exports_scope {m : Nat} {x : String} {b : Bnd} (h : Exports P m x b) :
    ∀ i y, b ≠ .var (.inst i) y := by
  induction h with
  | imported _ _ _ _ ih | «from» _ _ _ ih | star _ _ _ _ ih => exact ih
  | _ => intro i y h; cases h

end SvelteRender.Pkg01SourceText05
