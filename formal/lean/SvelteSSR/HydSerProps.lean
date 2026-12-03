/-
  Annex D.7 (SvelteSSR): properties of the serialization of hydratable values
  (sec-annex-d-ssr-hydser-theorems).

  For the model of `HydSer.lean`:

  * `ser_none_iff`: Serialize throws exactly for values that contain a symbol, a function or an
    instance of another class outside the fulfillment values of their promises
    (api.hydratable.server.unserializable, sec-hydratable-serialize step 1).
  * `deser_ser`: the reconstruction of the serialization of a value is the value with its promises
    settled (`settled`); for a value without promises it is the value itself
    (api.hydratable.client.transferred, api.hydratable.server.promise).
  * `ser_untime`, `ser_eq_iff`: two values serialize identically exactly when they are equal once
    their promises have settled, whenever these promises settle
    (api.hydratable.server.clobbering, api.hydratable.server.clobbering-equal).
  * `transfer_hser`, `transfer_render_ok`: with the model's text, the hydrating client receives for
    a key of the server's table the server's value with its promises settled; after a render whose
    SerializeHydratables succeeded, every promise in it is fulfilled with the reconstruction of
    its fulfillment value (api.hydratable.server.promise).
-/
import SvelteSSR.HydSer

namespace SvelteSSR.HSer

open SvelteSSR SvelteSSR.Hydratable

set_option linter.unusedSectionVars false

variable {N B : Type}

/-! ## Which values are serializable -/

mutual
/-- A value contains a symbol, a function or an instance of another class outside the fulfillment
    values of its promises (sec-hydratable-serialize step 1). -/
def bad : JV N B → Bool
  | .sym => true
  | .fn => true
  | .inst => true
  | .arr xs => badL xs
  | .obj ps => badP ps
  | .map es => badM es
  | .set xs => badL xs
  | _ => false

/-- `bad` of some element. -/
def badL : List (JV N B) → Bool
  | [] => false
  | x :: xs => bad x || badL xs

/-- `bad` of the value of some property. -/
def badP : List (Str × JV N B) → Bool
  | [] => false
  | (_, x) :: xs => bad x || badP xs

/-- `bad` of the key or the value of some entry. -/
def badM : List (JV N B × JV N B) → Bool
  | [] => false
  | (k, x) :: xs => bad k || bad x || badM xs
end

mutual
/-- **Which values Serialize rejects** (api.hydratable.server.unserializable,
    sec-hydratable-serialize step 1): `ser` fails exactly for a value that contains a symbol, a
    function or an instance of another class outside the fulfillment values of its promises. A
    promise is serializable whatever its fulfillment value. -/
theorem ser_none_iff : ∀ (v : JV N B), ser v = none ↔ bad v = true
  | .undef => by simp [ser, bad]
  | .null => by simp [ser, bad]
  | .bool _ => by simp [ser, bad]
  | .num _ => by simp [ser, bad]
  | .big _ => by simp [ser, bad]
  | .str _ => by simp [ser, bad]
  | .sym => by simp [ser, bad]
  | .fn => by simp [ser, bad]
  | .inst => by simp [ser, bad]
  | .arr xs => by simp [ser, bad, serL_none_iff xs]
  | .obj ps => by simp [ser, bad, serP_none_iff ps]
  | .map es => by simp [ser, bad, serM_none_iff es]
  | .set xs => by simp [ser, bad, serL_none_iff xs]
  | .date _ => by simp [ser, bad]
  | .regexp _ _ => by simp [ser, bad]
  | .url _ => by simp [ser, bad]
  | .promise _ _ => by simp [ser, bad]

theorem serL_none_iff : ∀ (xs : List (JV N B)), serL xs = none ↔ badL xs = true
  | [] => by simp [serL, badL]
  | x :: xs => by
    have h1 := ser_none_iff x
    have h2 := serL_none_iff xs
    simp only [serL, badL, Bool.or_eq_true]
    cases hx : ser x <;> cases hxs : serL xs <;> simp_all

theorem serP_none_iff : ∀ (ps : List (Str × JV N B)), serP ps = none ↔ badP ps = true
  | [] => by simp [serP, badP]
  | (_, x) :: ps => by
    have h1 := ser_none_iff x
    have h2 := serP_none_iff ps
    simp only [serP, badP, Bool.or_eq_true]
    cases hx : ser x <;> cases hxs : serP ps <;> simp_all

theorem serM_none_iff : ∀ (es : List (JV N B × JV N B)), serM es = none ↔ badM es = true
  | [] => by simp [serM, badM]
  | (k, x) :: es => by
    have h0 := ser_none_iff k
    have h1 := ser_none_iff x
    have h2 := serM_none_iff es
    simp only [serM, badM, Bool.or_eq_true]
    cases hk : ser k <;> cases hx : ser x <;> cases hxs : serM es <;> simp_all
end

/-! ## Reconstruction -/

mutual
/-- A value with its promises settled (sec-hydratable-client step 1.a,
    api.hydratable.server.promise): each promise is settled, fulfilled with its fulfillment value,
    itself settled, when that value is serializable, and rejected otherwise. -/
def settled : JV N B → JV N B
  | .arr xs => .arr (settledL xs)
  | .obj ps => .obj (settledP ps)
  | .map es => .map (settledM es)
  | .set xs => .set (settledL xs)
  | .promise _ out => .promise true (settledO out)
  | v => v

/-- The fulfillment value of a settled promise. -/
def settledO : Option (JV N B) → Option (JV N B)
  | none => none
  | some v => if (ser v).isSome then some (settled v) else none

/-- `settled` of each element. -/
def settledL : List (JV N B) → List (JV N B)
  | [] => []
  | x :: xs => settled x :: settledL xs

/-- `settled` of the values of the properties. -/
def settledP : List (Str × JV N B) → List (Str × JV N B)
  | [] => []
  | (k, x) :: xs => (k, settled x) :: settledP xs

/-- `settled` of the keys and values of the entries. -/
def settledM : List (JV N B × JV N B) → List (JV N B × JV N B)
  | [] => []
  | (k, x) :: xs => (settled k, settled x) :: settledM xs
end

mutual
/-- **The reconstruction is the value with its promises settled** (sec-hydratable-serialize:
    "equal serializations reconstruct equal values", sec-hydratable-client step 1.a,
    api.hydratable.server.promise): for a serializable value, `deser` of its serialization has the
    same primitive values (Numbers, -0𝔽, NaN and BigInts included, as values of the oracle), keys,
    entries and classes, and each promise is replaced by a settled one: fulfilled with the
    reconstruction of its fulfillment value, or rejected when that value is not serializable or
    the promise was rejected. -/
theorem deser_ser : ∀ (v : JV N B) (s : SV N B), ser v = some s → deser s = settled v
  | .undef, s, h => by simp [ser] at h; subst h; rfl
  | .null, s, h => by simp [ser] at h; subst h; rfl
  | .bool _, s, h => by simp [ser] at h; subst h; rfl
  | .num _, s, h => by simp [ser] at h; subst h; rfl
  | .big _, s, h => by simp [ser] at h; subst h; rfl
  | .str _, s, h => by simp [ser] at h; subst h; rfl
  | .sym, s, h => by simp [ser] at h
  | .fn, s, h => by simp [ser] at h
  | .inst, s, h => by simp [ser] at h
  | .arr xs, s, h => by
    simp only [ser, Option.map_eq_some_iff] at h
    obtain ⟨ys, hys, rfl⟩ := h
    simp [deser, settled, deser_serL xs ys hys]
  | .obj ps, s, h => by
    simp only [ser, Option.map_eq_some_iff] at h
    obtain ⟨ys, hys, rfl⟩ := h
    simp [deser, settled, deser_serP ps ys hys]
  | .map es, s, h => by
    simp only [ser, Option.map_eq_some_iff] at h
    obtain ⟨ys, hys, rfl⟩ := h
    simp [deser, settled, deser_serM es ys hys]
  | .set xs, s, h => by
    simp only [ser, Option.map_eq_some_iff] at h
    obtain ⟨ys, hys, rfl⟩ := h
    simp [deser, settled, deser_serL xs ys hys]
  | .date _, s, h => by simp [ser] at h; subst h; rfl
  | .regexp _ _, s, h => by simp [ser] at h; subst h; rfl
  | .url _, s, h => by simp [ser] at h; subst h; rfl
  | .promise _ out, s, h => by
    simp only [ser, Option.some.injEq] at h
    subst h
    simp [deser, settled, deser_serO out]

theorem deser_serO : ∀ (out : Option (JV N B)), deserO (serO out) = settledO out
  | none => rfl
  | some v => by
    cases hv : ser v with
    | none => simp [serO, deserO, settledO, hv]
    | some s => simp [serO, deserO, settledO, hv, deser_ser v s hv]

theorem deser_serL : ∀ (xs : List (JV N B)) (ys : List (SV N B)), serL xs = some ys →
    deserL ys = settledL xs
  | [], ys, h => by simp [serL] at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [serL] at h
    cases hx : ser x <;> cases hxs : serL xs <;> simp [hx, hxs] at h
    subst h
    simp [deserL, settledL, deser_ser x _ hx, deser_serL xs _ hxs]

theorem deser_serP : ∀ (ps : List (Str × JV N B)) (ys : List (Str × SV N B)), serP ps = some ys →
    deserP ys = settledP ps
  | [], ys, h => by simp [serP] at h; subst h; rfl
  | (k, x) :: ps, ys, h => by
    simp only [serP] at h
    cases hx : ser x <;> cases hxs : serP ps <;> simp [hx, hxs] at h
    subst h
    simp [deserP, settledP, deser_ser x _ hx, deser_serP ps _ hxs]

theorem deser_serM : ∀ (es : List (JV N B × JV N B)) (ys : List (SV N B × SV N B)), serM es = some ys →
    deserM ys = settledM es
  | [], ys, h => by simp [serM] at h; subst h; rfl
  | (k, x) :: es, ys, h => by
    simp only [serM] at h
    cases hk : ser k <;> cases hx : ser x <;> cases hxs : serM es <;> simp [hk, hx, hxs] at h
    subst h
    simp [deserM, settledM, deser_ser k _ hk, deser_ser x _ hx, deser_serM es _ hxs]
end

mutual
/-- A value without promises is its own settled value (sec-hydratable-client step 1.a). -/
theorem settled_noProm : ∀ (v : JV N B), proms v = [] → settled v = v
  | .undef, _ => rfl
  | .null, _ => rfl
  | .bool _, _ => rfl
  | .num _, _ => rfl
  | .big _, _ => rfl
  | .str _, _ => rfl
  | .sym, _ => rfl
  | .fn, _ => rfl
  | .inst, _ => rfl
  | .arr xs, h => by simp [settled, settledL_noProm xs (by simpa [proms] using h)]
  | .obj ps, h => by simp [settled, settledP_noProm ps (by simpa [proms] using h)]
  | .map es, h => by simp [settled, settledM_noProm es (by simpa [proms] using h)]
  | .set xs, h => by simp [settled, settledL_noProm xs (by simpa [proms] using h)]
  | .date _, _ => rfl
  | .regexp _ _, _ => rfl
  | .url _, _ => rfl
  | .promise _ _, h => by simp [proms] at h

theorem settledL_noProm : ∀ (xs : List (JV N B)), promsL xs = [] → settledL xs = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [promsL, List.append_eq_nil_iff] at h
    simp [settledL, settled_noProm x h.1, settledL_noProm xs h.2]

theorem settledP_noProm : ∀ (ps : List (Str × JV N B)), promsP ps = [] → settledP ps = ps
  | [], _ => rfl
  | (k, x) :: ps, h => by
    simp only [promsP, List.append_eq_nil_iff] at h
    simp [settledP, settled_noProm x h.1, settledP_noProm ps h.2]

theorem settledM_noProm : ∀ (es : List (JV N B × JV N B)), promsM es = [] → settledM es = es
  | [], _ => rfl
  | (k, x) :: es, h => by
    simp only [promsM, List.append_eq_nil_iff] at h
    simp [settledM, settled_noProm k h.1.1, settled_noProm x h.1.2, settledM_noProm es h.2]
end

/-- **A value without promises is reconstructed exactly** (api.hydratable.client.transferred,
    sec-hydratable-serialize): primitives (Numbers with -0𝔽 and NaN, BigInts), arrays, plain
    objects, `Map`, `Set`, `Date`, `RegExp` and `URL` objects are reconstructed as equal values. -/
theorem deser_ser_plain (v : JV N B) (s : SV N B) (h : ser v = some s) (hp : proms v = []) :
    deser s = v := by
  rw [deser_ser v s h, settled_noProm v hp]

/-! ## Serializing identically -/

mutual
/-- The value with every promise marked as settled late (sec-hydratable-serialize): it forgets
    when the promises settle. -/
def untime : JV N B → JV N B
  | .arr xs => .arr (untimeL xs)
  | .obj ps => .obj (untimeP ps)
  | .map es => .map (untimeM es)
  | .set xs => .set (untimeL xs)
  | .promise _ out => .promise false (untimeO out)
  | v => v

/-- `untime` of a fulfillment value. -/
def untimeO : Option (JV N B) → Option (JV N B)
  | none => none
  | some v => some (untime v)

/-- `untime` of each element. -/
def untimeL : List (JV N B) → List (JV N B)
  | [] => []
  | x :: xs => untime x :: untimeL xs

/-- `untime` of the values of the properties. -/
def untimeP : List (Str × JV N B) → List (Str × JV N B)
  | [] => []
  | (k, x) :: xs => (k, untime x) :: untimeP xs

/-- `untime` of the keys and values of the entries. -/
def untimeM : List (JV N B × JV N B) → List (JV N B × JV N B)
  | [] => []
  | (k, x) :: xs => (untime k, untime x) :: untimeM xs
end

mutual
theorem ser_untime : ∀ (v : JV N B), ser (untime v) = ser v
  | .undef => rfl
  | .null => rfl
  | .bool _ => rfl
  | .num _ => rfl
  | .big _ => rfl
  | .str _ => rfl
  | .sym => rfl
  | .fn => rfl
  | .inst => rfl
  | .arr xs => by simp [untime, ser, serL_untime xs]
  | .obj ps => by simp [untime, ser, serP_untime ps]
  | .map es => by simp [untime, ser, serM_untime es]
  | .set xs => by simp [untime, ser, serL_untime xs]
  | .date _ => rfl
  | .regexp _ _ => rfl
  | .url _ => rfl
  | .promise _ out => by simp [untime, ser, serO_untime out]

theorem serO_untime : ∀ (out : Option (JV N B)), serO (untimeO out) = serO out
  | none => rfl
  | some v => by simp [untimeO, serO, ser_untime v]

theorem serL_untime : ∀ (xs : List (JV N B)), serL (untimeL xs) = serL xs
  | [] => rfl
  | x :: xs => by simp [untimeL, serL, ser_untime x, serL_untime xs]

theorem serP_untime : ∀ (ps : List (Str × JV N B)), serP (untimeP ps) = serP ps
  | [] => rfl
  | (k, x) :: ps => by simp [untimeP, serP, ser_untime x, serP_untime ps]

theorem serM_untime : ∀ (es : List (JV N B × JV N B)), serM (untimeM es) = serM es
  | [] => rfl
  | (k, x) :: es => by simp [untimeM, serM, ser_untime k, ser_untime x, serM_untime es]
end

/-- **When promises settle does not matter** (api.hydratable.server.clobbering-equal): two values
    that differ only in when their promises settle serialize identically. -/
theorem ser_same_time (v w : JV N B) (h : untime v = untime w) : ser v = ser w := by
  rw [← ser_untime v, h, ser_untime]

/-- **Serializing identically is being equal once settled** (api.hydratable.server.clobbering,
    api.hydratable.server.clobbering-equal, sec-hydratable-serialize: "two values serialize
    identically when their serializations … are equal"): two serializable values serialize
    identically exactly when their settled values are equal. So values that differ in a primitive,
    a key, an entry, a class, or in the fulfillment value of a promise do not serialize
    identically. -/
theorem ser_eq_iff (v w : JV N B) (s s' : SV N B) (hv : ser v = some s) (hw : ser w = some s') :
    s = s' ↔ settled v = settled w := by
  constructor
  · rintro rfl
    rw [← deser_ser v s hv, ← deser_ser w s hw]
  · intro h
    have h1 := ser_deser s
    have h2 := ser_deser s'
    rw [deser_ser v s hv, h, ← deser_ser w s' hw, h2] at h1
    exact (Option.some.inj h1).symm

/-! ## Promises after SerializeHydratables -/

mutual
/-- A value without rejected promises (api.hydratable.server.promise). -/
def rejFree : JV N B → Bool
  | .arr xs => rejFreeL xs
  | .obj ps => rejFreeP ps
  | .map es => rejFreeM es
  | .set xs => rejFreeL xs
  | .promise _ none => false
  | .promise _ (some v) => rejFree v
  | _ => true

/-- `rejFree` of each element. -/
def rejFreeL : List (JV N B) → Bool
  | [] => true
  | x :: xs => rejFree x && rejFreeL xs

/-- `rejFree` of the values of the properties. -/
def rejFreeP : List (Str × JV N B) → Bool
  | [] => true
  | (_, x) :: xs => rejFree x && rejFreeP xs

/-- `rejFree` of the keys and values of the entries. -/
def rejFreeM : List (JV N B × JV N B) → Bool
  | [] => true
  | (k, x) :: xs => rejFree k && rejFree x && rejFreeM xs
end

mutual
/-- **Every promise of a value whose promises are all fulfilled is reconstructed as fulfilled**
    (api.hydratable.server.promise, sec-serializehydratables step 4): when every promise that a
    value contains is fulfilled with a serializable value, its settled value has no rejected
    promise. -/
theorem rejFree_settled : ∀ (v : JV N B), (∀ p ∈ proms v, p.settle = .fulfilled) →
    rejFree (settled v) = true
  | .undef, _ => rfl
  | .null, _ => rfl
  | .bool _, _ => rfl
  | .num _, _ => rfl
  | .big _, _ => rfl
  | .str _, _ => rfl
  | .sym, _ => rfl
  | .fn, _ => rfl
  | .inst, _ => rfl
  | .arr xs, h => by simp only [settled, rejFree]; exact rejFreeL_settled xs (by simpa [proms] using h)
  | .obj ps, h => by simp only [settled, rejFree]; exact rejFreeP_settled ps (by simpa [proms] using h)
  | .map es, h => by simp only [settled, rejFree]; exact rejFreeM_settled es (by simpa [proms] using h)
  | .set xs, h => by simp only [settled, rejFree]; exact rejFreeL_settled xs (by simpa [proms] using h)
  | .date _, _ => rfl
  | .regexp _ _, _ => rfl
  | .url _, _ => rfl
  | .promise e none, h => by
    have := h _ (List.mem_cons_self ..)
    simp [settleOf] at this
  | .promise e (some w), h => by
    have h0 := h _ (List.mem_cons_self ..)
    have hs : (ser w).isSome = true := by
      simp only [settleOf] at h0
      split at h0
      · assumption
      · cases h0
    have hw : ∀ p ∈ proms w, p.settle = .fulfilled := fun p hp =>
      h p (List.mem_cons_of_mem _ (by simpa [promsO] using hp))
    simp only [settled, settledO, hs, ite_true, rejFree]
    exact rejFree_settled w hw

theorem rejFreeL_settled : ∀ (xs : List (JV N B)), (∀ p ∈ promsL xs, p.settle = .fulfilled) →
    rejFreeL (settledL xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [settledL, rejFreeL, Bool.and_eq_true]
    exact ⟨rejFree_settled x (fun p hp => h p (by simp [promsL, hp])),
      rejFreeL_settled xs (fun p hp => h p (by simp [promsL, hp]))⟩

theorem rejFreeP_settled : ∀ (ps : List (Str × JV N B)), (∀ p ∈ promsP ps, p.settle = .fulfilled) →
    rejFreeP (settledP ps) = true
  | [], _ => rfl
  | (k, x) :: ps, h => by
    simp only [settledP, rejFreeP, Bool.and_eq_true]
    exact ⟨rejFree_settled x (fun p hp => h p (by simp [promsP, hp])),
      rejFreeP_settled ps (fun p hp => h p (by simp [promsP, hp]))⟩

theorem rejFreeM_settled : ∀ (es : List (JV N B × JV N B)), (∀ p ∈ promsM es, p.settle = .fulfilled) →
    rejFreeM (settledM es) = true
  | [], _ => rfl
  | (k, x) :: es, h => by
    simp only [settledM, rejFreeM, Bool.and_eq_true]
    exact ⟨⟨rejFree_settled k (fun p hp => h p (by simp [promsM, hp])),
      rejFree_settled x (fun p hp => h p (by simp [promsM, hp]))⟩,
      rejFreeM_settled es (fun p hp => h p (by simp [promsM, hp]))⟩
end

/-! ## From the server's table to the hydrating client, with the model's text -/

section transfer
variable [DecidableEq N] (O : NumO N) (BO : BigO B) {E : Type}

/-- **The hydrating client receives the settled server value** (api.hydratable.server.script,
    api.hydratable.client.transferred, api.hydratable.server.promise,
    sec-serializehydratables step 5): for a table whose entries hold the serialization of their
    value (as `hydratable` makes them, `srv_tableOK`), parsing the serialized `script` element of
    the model, executing its text and calling `hydratable` with a key of the table during
    hydration returns, without calling `fn` and without a warning, the server's value of the key
    with its promises settled; for a value without promises, the server's value itself
    (`deser_ser_plain`). -/
theorem transfer_hser (hO : O.Lawful) (hB : BO.Lawful) (dev : Bool) (nonce : Str) (hash : Bool)
    (t : Table (JV N B) (SV N B)) (hok : TableOK (hser O BO) t) (hn : ∀ c ∈ nonce, c ≠ '\x00')
    (key : String) (ent : Entry (JV N B) (SV N B)) (hf : Table.find t key = some ent)
    (fn : Except E (JV N B)) :
    hydratableCli (hser O BO) dev true
        ((hser O BO).run (scriptOfParsed (parseHtml (serList [scriptElem (L := Unit) (hser O BO) nonce hash t]) :
          List (DNode Unit)))) key fn = .ok (settled ent.value) false [] := by
  have hZ := hser_lawful O BO hO hB
  rw [script_parse (hser O BO) hZ nonce hash t hn]
  have htext : scriptOfParsed [scriptElem (L := Unit) (hser O BO) nonce hash t] = scriptText (hser O BO) t := by
    simp only [scriptElem]
    split <;> rfl
  rw [htext, scriptText, hZ.run_enc]
  rw [cli_transferred (hser O BO) dev _ key ent.ser (lookup_of_find t key ent hf) fn]
  obtain ⟨k, hk⟩ := find_mem t key ent hf
  have hs : ser ent.value = some ent.ser := hok (k, ent) hk
  simp only [hser]
  rw [deser_ser ent.value ent.ser hs]

/-- **After a successful SerializeHydratables, every transferred promise is fulfilled**
    (api.hydratable.server.promise, sec-serializehydratables steps 4 and 5): when
    SerializeHydratables adds the script element for a table, the hydrating client receives for
    each key of the table the server's settled value, and every promise in it is fulfilled with
    the reconstruction of its fulfillment value. -/
theorem transfer_render_ok (hO : O.Lawful) (hB : BO.Lawful) (dev : Bool) (nonce : Str) (hash : Bool)
    (t : Table (JV N B) (SV N B)) (hok : TableOK (hser O BO) t) (hn : ∀ c ∈ nonce, c ≠ '\x00')
    (el : DNode Unit) (hs : (serializeHydratables (L := Unit) (hser O BO) nonce hash t).2 = .ok (some el))
    (key : String) (ent : Entry (JV N B) (SV N B)) (hf : Table.find t key = some ent)
    (fn : Except E (JV N B)) :
    hydratableCli (hser O BO) dev true
        ((hser O BO).run (scriptOfParsed (parseHtml (serList [scriptElem (L := Unit) (hser O BO) nonce hash t]) :
          List (DNode Unit)))) key fn = .ok (settled ent.value) false [] ∧
      rejFree (settled ent.value) = true := by
  refine ⟨transfer_hser O BO hO hB dev nonce hash t hok hn key ent hf fn, ?_⟩
  apply rejFree_settled
  intro p hp
  obtain ⟨k, hk⟩ := find_mem t key ent hf
  have hall : (promisesOf (hser O BO) t).any (fun p => p.settle != .fulfilled) = false := by
    unfold serializeHydratables at hs
    split at hs
    · simp at hs
    · split at hs
      · simp at hs
      · rename_i h; simpa using h
  simp only [List.any_eq_false, bne_iff_ne, ne_eq, Decidable.not_not] at hall
  exact hall p (List.mem_flatMap.mpr ⟨(k, ent), hk, hp⟩)

end transfer

end SvelteSSR.HSer
