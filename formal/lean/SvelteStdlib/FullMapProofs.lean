/-
  Annex D (SvelteStdlib, area "full"): the theorems on `getOrInsert`, `getOrInsertComputed` and the
  server variant of `SvelteMap`.
-/
import SvelteStdlib.FullMap

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace SMap

variable {K V : Type} [DecidableEq K]

theorem write_data (seq : V → V → Bool) (m : St K V) (w : Write K V) :
    (write seq m w).data = builtinWrite m.data w := by
  cases w with
  | set k v b => simp only [write, builtinWrite]; split <;> (try split) <;> rfl
  | delete k => rfl
  | clear => simp only [write, builtinWrite]; split <;> simp_all

theorem read_data (m : St K V) (r : Read K) : (read m r).2.2.data = m.data := by
  cases r with
  | get k => simp only [read]; have := (keySource_data m k).1; split <;> (rename_i heq; rw [heq] at this; exact this)
  | has k => simp only [read]; have := (keySource_data m k).1; split <;> (rename_i heq; rw [heq] at this; exact this)
  | keys | size => rfl
  | values => exact (ensureKeys_props m _).1

/-- lib.reactivity.variants.server-builtins with lib.reactivity.builtins.subclass: for any
    sequence of reads and writes, the reads of the client variant of a `SvelteMap` return what the
    server variant (the built-in `Map`) returns for the same sequence. -/
theorem client_server_agree (seq : V → V → Bool) (m : St K V) (hi : Inv m) (os : List (Op K V)) :
    clientRun seq m os = serverRun m.data os := by
  induction os generalizing m with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | read r =>
      simp only [clientRun, serverRun, read_builtin m hi r]
      rw [ih _ (read_inv m hi r), read_data]
    | write w =>
      simp only [clientRun, serverRun]
      rw [ih _ (write_inv seq m hi w), write_data]

/-- lib.reactivity.map.getorinsert: `getOrInsert(k, v)` returns the value of k after it; when k is
    a key it does not change [[MapData]]; otherwise it inserts v as `set` does. -/
theorem getOrInsert_spec (seq : V → V → Bool) (m : St K V) (hi : Inv m) (k : K) (v : V) (b : Bool) :
    (getOrInsert seq m k v b).1 = .opt (alookup (getOrInsert seq m k v b).2.2.data k) ∧
      (getOrInsert seq m k v b).2.2.data = (if k ∈ akeys m.data then m.data else aset m.data k v) := by
  unfold getOrInsert
  have hi' : Inv (if k ∈ akeys m.data then m else write seq m (.set k v b)) := by
    split
    · exact hi
    · exact write_inv seq m hi _
  refine ⟨?_, ?_⟩
  · rw [read_builtin _ hi', read_data]; rfl
  · rw [read_data]; split
    · rfl
    · rw [write_data]; rfl

/-- lib.reactivity.map.getorinsert-tracks (sec-sveltemap-getorinsert step 9, with the tracking of
    `get`, sec-sveltemap-get): a reaction that called `getOrInsert(k, v)` misses no change of the
    key. After any later sequence of reads and writes, if none of the dependencies that the call
    recorded has a new version (the reaction is not notified), then the built-in `get(k)` now
    returns the same result, up to IsStrictlyEqual on values. -/
theorem getOrInsert_no_lost_change {seq : V → V → Bool} (htr : ∀ a b c, seq a b → seq b c → seq a c)
    (m : St K V) (hi : Inv m) (k : K) (v : V) (b : Bool) (ops : List (Op K V))
    (hv : Valid (run seq (getOrInsert seq m k v b).2.2 ops).heap (getOrInsert seq m k v b).2.1) :
    ResRel seq (getOrInsert seq m k v b).1 (builtin (.get k) (run seq (getOrInsert seq m k v b).2.2 ops).data) := by
  have hi' : Inv (if k ∈ akeys m.data then m else write seq m (.set k v b)) := by
    split
    · exact hi
    · exact write_inv seq m hi _
  exact no_lost_change htr _ hi' (.get k) ops hv

/-- lib.reactivity.map.getorinsertcomputed (sec-sveltemap-getorinsertcomputed): the callback is
    called once when the key is absent and not at all when it is present; the result is the value
    the key had, or else the value the callback returned, which is then inserted as `set` does. -/
theorem getOrInsertComputed_spec (seq : V → V → Bool) (m : St K V) (hi : Inv m) (k : K) (f : K → V) (b : Bool) :
    (getOrInsertComputed seq m k f b).2 = (if k ∈ akeys m.data then 0 else 1) ∧
      (getOrInsertComputed seq m k f b).1.1 = .opt (some ((alookup m.data k).getD (f k))) ∧
      (getOrInsertComputed seq m k f b).1.2.2.data = (if k ∈ akeys m.data then m.data else aset m.data k (f k)) := by
  have he : (getOrInsertComputed seq m k f b).1 = getOrInsert seq m k (f k) b := by
    unfold getOrInsertComputed getOrInsert
    split <;> simp_all
  obtain ⟨h1, h2⟩ := getOrInsert_spec seq m hi k (f k) b
  refine ⟨by unfold getOrInsertComputed; split <;> simp_all, ?_, by rw [he, h2]⟩
  rw [he, h1, h2]
  by_cases hk : k ∈ akeys m.data
  · obtain ⟨x, hx⟩ := alookup_isSome.mpr hk
    simp [hk, hx]
  · simp [hk, alookup_aset_self, alookup_eq_none.mpr hk]

/-- lib.reactivity.map.getorinsertcomputed-callable: `getOrInsertComputed(k, f)` throws exactly when
    `f` is not callable, whether or not `k` is a key, and then leaves the map as it was. -/
theorem getOrInsertComputed_callable (seq : V → V → Bool) (m : St K V) (k : K) (f : Option (K → V)) (b : Bool) :
    ((getOrInsertComputedArg seq m k f b).1 = none ↔ f = none) ∧
      (f = none → (getOrInsertComputedArg seq m k f b).2.2 = m) := by
  cases f <;> simp [getOrInsertComputedArg]

theorem readAll_builtin (m : St K V) (hi : Inv m) (rs : List (Read K)) :
    (readAll m rs).1 = rs.map (fun r => builtin r m.data) ∧ (readAll m rs).2.2.data = m.data ∧
      Inv (readAll m rs).2.2 := by
  induction rs generalizing m with
  | nil => exact ⟨rfl, rfl, hi⟩
  | cons r rs ih =>
    obtain ⟨h1, h2, h3⟩ := ih (read m r).2.2 (read_inv m hi r)
    simp only [readAll, List.map_cons, h1, h2, read_builtin m hi r, read_data, h3, and_self]

/-- One call of a writing method: the callback runs at most once, exactly when a version that it
    recorded has changed, and then sees the map after the whole call. -/
theorem eagerWrite_one (seq : V → V → Bool) (rs : List (Read K)) (σ : Eager K V) (hi : Inv σ.map) (w : Write K V) :
    Inv (eagerWrite seq rs σ w).map ∧ (eagerWrite seq rs σ w).map.data = builtinWrite σ.map.data w ∧
      (Valid (write seq σ.map w).heap σ.deps → (eagerWrite seq rs σ w).calls = σ.calls) ∧
      (Notified (write seq σ.map w).heap σ.deps →
        (eagerWrite seq rs σ w).calls = σ.calls ++ [rs.map (fun r => builtin r (builtinWrite σ.map.data w))]) := by
  have hi' := write_inv seq σ.map hi w
  obtain ⟨h1, h2, h3⟩ := readAll_builtin _ hi' rs
  have hv : (σ.deps.all (fun d => decide ((write seq σ.map w).heap.ver d.src = d.ver))) = true ↔
      Valid (write seq σ.map w).heap σ.deps := by simp [Valid]
  by_cases h : Valid (write seq σ.map w).heap σ.deps
  · have e : eagerWrite seq rs σ w = { σ with map := write seq σ.map w } := by
      simp only [eagerWrite, hv.mpr h, ite_true]
    rw [e]
    exact ⟨hi', write_data .., fun _ => rfl, fun hn => absurd h hn⟩
  · have e : eagerWrite seq rs σ w = ⟨(readAll (write seq σ.map w) rs).2.2, (readAll (write seq σ.map w) rs).2.1,
        σ.calls ++ [(readAll (write seq σ.map w) rs).1]⟩ := by
      simp only [eagerWrite, mt hv.mp h, Bool.false_eq_true, ite_false]
    rw [e]
    refine ⟨h3, h2.trans (write_data ..), fun hv => absurd hv h, fun _ => ?_⟩
    simp only [h1, write_data]

/-- lib.reactivity.map.write-one-change: after any calls of `set`, `delete` and `clear`, the next
    call calls an `$inspect` callback that depends on any reads of the map at most once, and the
    callback then sees the results that the built-in `Map` gives after the whole call. -/
theorem write_one_change (seq : V → V → Bool) (m : St K V) (hi : Inv m) (rs : List (Read K))
    (ws : List (Write K V)) (w : Write K V) :
    let σ := eagerRun seq rs (eagerInit m rs) ws
    (eagerWrite seq rs σ w).calls = σ.calls ∨
      (eagerWrite seq rs σ w).calls = σ.calls ++ [rs.map (fun r => builtin r (builtinWrite σ.map.data w))] := by
  have h0 : Inv (eagerInit m rs).map := (readAll_builtin m hi rs).2.2
  have hr : ∀ (σ : Eager K V), Inv σ.map → Inv (eagerRun seq rs σ ws).map := by
    induction ws with
    | nil => exact fun σ h => h
    | cons w ws ih => exact fun σ h => ih _ (eagerWrite_one seq rs σ h w).1
  intro σ
  have := eagerWrite_one seq rs σ (hr _ h0) w
  by_cases h : Valid (write seq σ.map w).heap σ.deps
  · exact Or.inl (this.2.2.1 h)
  · exact Or.inr (this.2.2.2 h)

end SMap
end SvelteStdlib
