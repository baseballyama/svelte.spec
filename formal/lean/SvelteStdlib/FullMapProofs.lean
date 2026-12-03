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

end SMap
end SvelteStdlib
