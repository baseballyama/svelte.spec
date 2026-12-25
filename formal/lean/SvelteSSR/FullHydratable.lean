/-
  Annex D.7 (SvelteSSR): hydratable values (sec-annex-d-ssr-full-hydratable).

  `hydratable(key, fn)` (sec-hydratable) on the server (sec-hydratable-server), the serialization
  of the table into the `head` (sec-serializehydratables), its Content Security Policy
  (sec-hydratable-csp) and `hydratable` on the client (sec-hydratable-client).

  Serialization is that of the `devalue` library and the execution of the `script` element is
  ECMAScript: both are external, so they are parameters (`Ser`): `ser`, `deser`, `enc` (the text
  of a classic script for the entries), `run` (what executing a script text makes available to
  `hydratable` on the client) and `promises` (the promises that a value contains, with how they
  settle in the render). `Ser.Lawful` states the laws that the model relies on: a deserialized
  copy serializes as the original (sec-hydratable-serialize: "equal serializations reconstruct
  equal values"), and executing the text that the model writes makes the entries available
  (sec-serializehydratables step 5). The text of the `script` element is a model choice: the
  encoded entries with every `<` written as the JavaScript escape `\u003C`, so that no key or value
  can end the element (api.hydratable.server.escape); `Ser.Lawful.run_enc` assumes that this
  escape preserves the meaning of the text, which holds when `enc` writes `<` only inside string
  literals, as `devalue` does. `script_parse` shows with the parser model of
  `SvelteSSR/Parse.lean` that the element is read back as one `script` element with that text,
  and `transfer` follows a value from the server's table to the hydrating client.
-/
import SvelteSSR.FullApi

namespace SvelteSSR.Hydratable

open SvelteSSR

set_option linter.unusedSectionVars false

/-! ## Serialization -/

/-- How a promise contained in a hydratable value settles (sec-serializehydratables): fulfilled
    with a serializable value, rejected, or fulfilled with a value that is not serializable. -/
inductive Settle where
  | fulfilled
  | rejected
  | unserializable
deriving Repr, DecidableEq

/-- A promise of a hydratable value (sec-serializehydratables): whether it had settled when the
    content of the render was produced, and how it settles. -/
structure Promise where
  settledEarly : Bool
  settle : Settle
deriving Repr

/-- The external components of hydratable values, as parameters (sec-hydratable-serialize,
    sec-serializehydratables, sec-hydratable-client): `ser v` is the serialization of a value,
    once its promises have settled, `none` when the value, ignoring the fulfillment values of its
    promises, is not serializable (step 1 of Serialize); `deser` reconstructs a value; `enc` writes
    the entries of a table as the text of a classic script; `run t` is the table of serialized
    entries that executing the script text `t` makes available to `hydratable` on the client;
    `promises v` are the promises that `v` contains, with how they settle in the render. -/
structure Ser (V S : Type) where
  ser : V → Option S
  deser : S → V
  enc : List (String × S) → Str
  run : Str → List (String × S)
  promises : V → List Promise

/-- The escape of `<` in the text of the script (sec-serializehydratables step 5, model choice):
    every `<` is written as the JavaScript escape `\u003C`, which denotes the same code point
    inside the string literals where `devalue` writes keys and strings
    (api.hydratable.server.escape). -/
def escLt : Str → Str
  | [] => []
  | '<' :: cs => '\\' :: 'u' :: '0' :: '0' :: '3' :: 'C' :: escLt cs
  | c :: cs => c :: escLt cs

/-- The laws of the parameters that the model relies on (sec-hydratable-serialize,
    sec-serializehydratables, sec-annex-d-ssr-full-hydratable): a reconstructed value serializes
    as the original (`ser_deser`, "equal serializations reconstruct equal values"); executing the
    text that the model writes for some entries makes exactly those entries available (`run_enc`,
    step 5; it includes that `escLt` preserves the meaning of the text); and that text contains
    no U+0000 and no U+000D, which `devalue` writes as escapes inside strings, and is not empty. -/
structure Ser.Lawful {V S : Type} (Z : Ser V S) : Prop where
  ser_deser : ∀ s, Z.ser (Z.deser s) = some s
  run_enc : ∀ es, Z.run (escLt (Z.enc es)) = es
  enc_ok : ∀ es, ∀ c ∈ Z.enc es, c ≠ '\x00' ∧ c ≠ '\r'
  enc_ne : ∀ es, Z.enc es ≠ []

/-! ## Server -/

/-- An entry of the hydratable table (sec-hydratable-server): the value returned by `fn` and its
    serialization. -/
structure Entry (V S : Type) where
  value : V
  ser : S

/-- The hydratable table of a render (sec-hydratable-server): an ordered map from keys. -/
abbrev Table (V S : Type) := List (String × Entry V S)

/-- The entry of a key (sec-hydratable-server). -/
def Table.find {V S : Type} (t : Table V S) (k : String) : Option (Entry V S) :=
  (t.find? (fun e => e.1 == k)).map (·.2)

/-- The outcome of a call of `hydratable` on the server (sec-hydratable-server): the value
    returned and the new table, and whether the render must fail with `hydratable_clobbering`
    (step 3.a); or an exception: `server_context_required`, the exception of `fn`, or that of a
    value that is not serializable (step 5). -/
inductive SOut (V S E : Type) where
  | ok (v : V) (t : Table V S) (clobber : Bool)
  | contextRequired
  | threw (e : E)
  | unserializable

/-- `hydratable(key, fn)` on the server (sec-hydratable-server): `t` is the table of the current
    render, `none` when the call has no current render; `fn` is the call of `fn` and `dev`
    development mode. -/
def hydratableSrv {V S E : Type} [DecidableEq S] (Z : Ser V S) (dev : Bool)
    (t : Option (Table V S)) (key : String) (fn : Except E V) : SOut V S E :=
  match t with
  | none => .contextRequired
  | some t =>
    match t.find key with
    | some ent =>
      if dev then
        match fn with
        | .error e => .threw e
        | .ok other =>
          match Z.ser other with
          | none => .unserializable
          | some so => .ok ent.value t (decide (so ≠ ent.ser))
      else .ok ent.value t false
    | none =>
      match fn with
      | .error e => .threw e
      | .ok v =>
        match Z.ser v with
        | none => .unserializable
        | some s => .ok v (t ++ [(key, ⟨v, s⟩)]) false

section server
variable {V S E : Type} [DecidableEq S] (Z : Ser V S) (dev : Bool)

/-- **The first call** (api.hydratable.server.value): the first call with a key calls `fn` and
    returns its value, and adds its entry to the table. -/
theorem srv_first (t : Table V S) (key : String) (v : V) (s : S) (hn : t.find key = none)
    (hs : Z.ser v = some s) :
    hydratableSrv (E := E) Z dev (some t) key (.ok v) = .ok v (t ++ [(key, ⟨v, s⟩)]) false := by
  simp [hydratableSrv, hn, hs]

/-- **The same key** (api.hydratable.server.same-key): a later call with the same key returns the
    value of the first call and leaves the table unchanged. (Whether `fn` is called again in
    production mode is implementation-defined, Annex E; the model, in which `fn` is a completion,
    does not express calls.) -/
theorem srv_same_key (t : Table V S) (key : String) (ent : Entry V S) (hf : t.find key = some ent)
    (fn : Except E V) (v : V) (t' : Table V S) (cl : Bool)
    (h : hydratableSrv Z dev (some t) key fn = .ok v t' cl) : v = ent.value ∧ t' = t := by
  simp only [hydratableSrv, hf] at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩

/-- **A failing later call** (api.hydratable.server.same-key-throws): in development mode, a call with
    a key that has an entry throws the exception of `fn`, or throws when the value of `fn` is not
    serializable; in production mode it returns the value of the entry. An exception
    carries no table: the entry is not changed. -/
theorem srv_same_key_throws (t : Table V S) (key : String) (ent : Entry V S) (hf : t.find key = some ent) :
    (∀ e, hydratableSrv Z true (some t) key (.error e : Except E V) = .threw e) ∧
      (∀ v, Z.ser v = none → hydratableSrv (E := E) Z true (some t) key (.ok v) = .unserializable) ∧
      ∀ fn : Except E V, hydratableSrv Z false (some t) key fn = .ok ent.value t false := by
  refine ⟨fun e => ?_, fun v hv => ?_, fun fn => ?_⟩ <;> simp_all [hydratableSrv]

/-- **Clobbering** (api.hydratable.server.clobbering, api.hydratable.server.clobbering-equal): in
    development mode, a later call with the same key makes the render fail with
    `hydratable_clobbering` exactly when its value does not serialize as the first one. -/
theorem srv_clobbering (t : Table V S) (key : String) (ent : Entry V S) (hf : t.find key = some ent)
    (other : V) (so : S) (hs : Z.ser other = some so) :
    hydratableSrv (E := E) Z true (some t) key (.ok other) = .ok ent.value t (decide (so ≠ ent.ser)) := by
  simp [hydratableSrv, hf, hs]

/-- **No current render** (api.hydratable.server.context): without a current render, the call
    throws `server_context_required`. -/
theorem srv_context (key : String) (fn : Except E V) :
    hydratableSrv Z dev none key fn = .contextRequired := rfl

/-- The entries of a table hold the serialization of their value (sec-hydratable-server step 5). -/
def TableOK {V S : Type} (Z : Ser V S) (t : Table V S) : Prop := ∀ e ∈ t, Z.ser e.2.value = some e.2.ser

/-- **Entries hold the serialization of their value** (sec-hydratable-server steps 5-6): a call of
    `hydratable` keeps this invariant of the table. -/
theorem srv_tableOK (t : Table V S) (ht : TableOK Z t) (key : String) (fn : Except E V) (v : V)
    (t' : Table V S) (cl : Bool) (h : hydratableSrv Z dev (some t) key fn = .ok v t' cl) :
    TableOK Z t' := by
  simp only [hydratableSrv] at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact ht
    · cases h; exact ht
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i v' s hs
        cases h
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact ht e he
        · simp at he; subst he; exact hs

/-- **Values that are not serializable** (api.hydratable.server.unserializable): the call throws
    and the value is not added to the table. -/
theorem srv_unserializable (t : Table V S) (key : String) (v : V) (hn : t.find key = none)
    (hs : Z.ser v = none) : hydratableSrv (E := E) Z dev (some t) key (.ok v) = .unserializable := by
  simp [hydratableSrv, hn, hs]

/-- Several renders, each with its table (api.hydratable.server.isolation,
    sec-annex-d-ssr-full-hydratable): a call in the render `r` uses and updates the table of `r`
    only. -/
def callIn (renders : List (Nat × Table V S)) (r : Nat) (key : String) (fn : Except E V) :
    SOut V S E × List (Nat × Table V S) :=
  match (renders.find? (·.1 == r)).map (·.2) with
  | none => (.contextRequired, renders)
  | some t =>
    match hydratableSrv Z dev (some t) key fn with
    | .ok v t' c => (.ok v t' c, renders.map (fun p => if p.1 = r then (r, t') else p))
    | o => (o, renders)

/-- **Isolation** (api.hydratable.server.isolation): a call in one render leaves the table of every
    other render unchanged. -/
theorem srv_isolation (renders : List (Nat × Table V S)) (r : Nat) (key : String) (fn : Except E V)
    (r' : Nat) (hr : r' ≠ r) (t : Table V S) (ht : (r', t) ∈ renders) :
    (r', t) ∈ (callIn Z dev renders r key fn).2 := by
  unfold callIn
  split
  · exact ht
  · split
    · exact List.mem_map.mpr ⟨(r', t), ht, by simp [hr]⟩
    · exact ht

end server

/-! ## SerializeHydratables -/

/-- The text of the `script` element for a table (sec-serializehydratables step 5): its entries,
    keys and serializations, encoded and escaped. -/
def scriptText {V S : Type} (Z : Ser V S) (t : Table V S) : Str :=
  escLt (Z.enc (t.map (fun e => (e.1, e.2.ser))))

/-- The script element of SerializeHydratables (sec-serializehydratables step 5,
    sec-hydratable-csp): its `nonce` attribute when the `csp` option has a non-empty nonce and no
    truthy hash (api.hydratable.csp.nonce, api.hydratable.csp.nonce-empty, api.hydratable.csp.hash),
    and its text. -/
def scriptElem {V S L : Type} (Z : Ser V S) (nonce : Str) (hash : Bool) (t : Table V S) : DNode L :=
  .element .html "script".toList
    (if nonce ≠ [] ∧ hash = false then [("nonce".toList, nonce)] else []) []
    [.text (scriptText Z t)]

/-- The promises contained in the values of a table (sec-serializehydratables step 2). -/
def promisesOf {V S : Type} (Z : Ser V S) (t : Table V S) : List Promise :=
  t.flatMap (fun e => Z.promises e.2.value)

/-- The outcome of SerializeHydratables (sec-serializehydratables): for an empty table, no
    warning and no script (step 1); otherwise the `unresolved_hydratable` warnings (step 2) and
    the script, or the error `hydratable_serialization_failed` (step 4). -/
def serializeHydratables {V S L : Type} (Z : Ser V S) (nonce : Str) (hash : Bool) (t : Table V S) :
    List String × Except String (Option (DNode L)) :=
  if t.isEmpty then ([], .ok none)
  else
    let ws := ((promisesOf Z t).filter (fun p => !p.settledEarly)).map (fun _ => "unresolved_hydratable")
    if (promisesOf Z t).any (fun p => p.settle != .fulfilled) then (ws, .error "hydratable_serialization_failed")
    else (ws, .ok (some (scriptElem Z nonce hash t)))

section script
variable {V S L : Type} (Z : Ser V S)

theorem escLt_no_lt : ∀ (s : Str), '<' ∉ escLt s
  | [] => by simp [escLt]
  | c :: cs => by
    by_cases h : c = '<'
    · subst h; simp [escLt, escLt_no_lt cs]
    · have h' : ¬'<' = c := fun e => h e.symm
      simp [escLt, h', escLt_no_lt cs]

theorem escLt_mem : ∀ (s : Str) (c : Char), c ∈ escLt s → c ∈ s ∨ c ∈ "\\u003C".toList
  | [], c, h => by simp [escLt] at h
  | d :: ds, c, h => by
    by_cases hd : d = '<'
    · subst hd
      simp only [escLt, List.mem_cons] at h
      rcases h with h | h | h | h | h | h | h
      all_goals first
        | (subst h; right; decide)
        | (rcases escLt_mem ds c h with h' | h'
           · exact Or.inl (List.mem_cons_of_mem _ h')
           · exact Or.inr h')
    · simp only [escLt, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl (List.mem_cons_self ..)
      · rcases escLt_mem ds c h with h' | h'
        · exact Or.inl (List.mem_cons_of_mem _ h')
        · exact Or.inr h'

/-- **The script cannot be ended by a key or a value** (api.hydratable.server.escape): whatever
    the keys and values, the text of the script contains no `<`, so neither `</script` (in any
    case) nor `<!--`. -/
theorem script_no_lt (es : List (String × S)) : '<' ∉ escLt (Z.enc es) := escLt_no_lt _

/-- `<!--` and `</script` contain `<` (api.hydratable.server.escape). -/
theorem script_no_end (es : List (String × S)) (pre post : Str) (w : Str)
    (hw : w = "<!--".toList ∨ (w.length = 8 ∧ w.head? = some '<')) :
    escLt (Z.enc es) ≠ pre ++ w ++ post := by
  intro h
  apply script_no_lt Z es
  rw [h]
  rcases hw with rfl | ⟨-, hw⟩
  · simp
  · cases w with
    | nil => simp at hw
    | cons c w => simp at hw; subst hw; simp

/-- **The script element is read back** (sec-serializehydratables step 5, api.hydratable.server.escape;
    sec-annex-d-ssr-full-hydratable): with a serialization that satisfies `Ser.Lawful` and a nonce
    without U+0000, the HTML parser model reads the serialized `script` element as exactly that
    element, with the escaped text as its content, whatever the keys and values. -/
theorem script_parse (hZ : Z.Lawful) (nonce : Str) (hash : Bool) (t : Table V S)
    (hn : ∀ c ∈ nonce, c ≠ '\x00') :
    (parseHtml (serList [scriptElem (L := Unit) Z nonce hash t]) : List (DNode Unit)) =
      [scriptElem (L := Unit) Z nonce hash t] := by
  apply parse_serialize
  have henc := hZ.enc_ok (t.map (fun e => (e.1, e.2.ser)))
  have hesc : ∀ c ∈ escLt (Z.enc (t.map (fun e => (e.1, e.2.ser)))), c ≠ '<' ∧ c ≠ '\x00' ∧ c ≠ '\r' := by
    intro c hc
    refine ⟨fun e => escLt_no_lt _ (e ▸ hc), ?_⟩
    rcases escLt_mem _ c hc with h | h
    · exact henc c h
    · simp at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hraw : rawOK (escLt (Z.enc (t.map (fun e => (e.1, e.2.ser))))) = true := by
    have hne : escLt (Z.enc (t.map (fun e => (e.1, e.2.ser)))) ≠ [] := by
      have := hZ.enc_ne (t.map (fun e => (e.1, e.2.ser)))
      revert this
      cases Z.enc (t.map (fun e => (e.1, e.2.ser))) with
      | nil => simp
      | cons c cs => intro _; by_cases h : c = '<' <;> simp [escLt, h]
    unfold rawOK
    rw [Bool.and_eq_true]
    constructor
    · simpa [List.isEmpty_iff] using hne
    · rw [List.all_eq_true]
      intro c hc
      have := hesc c hc
      simp [rawCharOK, this.1, this.2.1, this.2.2]
  have hnn : noNul nonce = true := by
    simp only [noNul]
    cases hc : nonce.contains '\x00'
    · rfl
    · have : '\x00' ∈ nonce := by simpa using hc
      exact absurd rfl (hn _ this)
  have hel : elemOK Ctx.html .html ['s', 'c', 'r', 'i', 'p', 't'] = true := by decide
  have hv : voidIn .html ['s', 'c', 'r', 'i', 'p', 't'] = false := by decide
  have hr : rawIn .html ['s', 'c', 'r', 'i', 'p', 't'] = true := by decide
  have ha : attrNameOK ['n', 'o', 'n', 'c', 'e'] = true := by decide
  simp only [scriptElem]
  split
  · simp [wfList, wfNode, hel, hv, hr, rawKids, scriptText, hraw, attrsOKIn, attrsOK, ha, hnn, nsAttrOK,
      DNode.isText]
  · simp [wfList, wfNode, hel, hv, hr, rawKids, scriptText, hraw, attrsOKIn, attrsOK, DNode.isText]

/-- **The nonce** (api.hydratable.csp.nonce, api.hydratable.csp.nonce-empty, api.hydratable.csp.hash,
    api.hydratable.csp.none): the script element has a `nonce` attribute, with the given value,
    exactly when the nonce is not empty and `csp.hash` is not truthy. -/
theorem script_nonce (nonce : Str) (hash : Bool) (t : Table V S) :
    ∃ as, scriptElem (L := L) Z nonce hash t =
      .element .html "script".toList as [] [.text (scriptText Z t)] ∧
      (as = [("nonce".toList, nonce)] ↔ nonce ≠ [] ∧ hash = false) ∧
      (¬(nonce ≠ [] ∧ hash = false) → as = []) := by
  by_cases h : nonce ≠ [] ∧ hash = false
  · exact ⟨_, rfl, by simp [h], fun h' => absurd h h'⟩
  · exact ⟨[], by simp [scriptElem, h], by simp [h], fun _ => rfl⟩

/-- **An empty table adds no script and no warning** (api.hydratable.server.script,
    sec-serializehydratables step 1). -/
theorem serialize_empty (nonce : Str) (hash : Bool) :
    serializeHydratables (L := L) Z nonce hash [] = ([], .ok none) := by
  simp [serializeHydratables]

/-- **A table adds one script** (api.hydratable.server.script, api.hydratable.server.promise): when
    the table is not empty and every promise of its values was fulfilled with a serializable
    value, the render adds the script element. -/
theorem serialize_script (nonce : Str) (hash : Bool) (t : Table V S) (ht : t ≠ [])
    (hp : ∀ p ∈ promisesOf Z t, p.settle = .fulfilled) :
    (serializeHydratables (L := L) Z nonce hash t).2 = .ok (some (scriptElem Z nonce hash t)) := by
  have h1 : t.isEmpty = false := by cases t <;> simp_all
  have h2 : (promisesOf Z t).any (fun p => p.settle != .fulfilled) = false := by
    simp only [List.any_eq_false, bne_iff_ne, ne_eq, Decidable.not_not]
    exact hp
  simp [serializeHydratables, h1, h2]

/-- **Rejected and unserializable promises** (api.hydratable.server.rejected,
    api.hydratable.server.unserializable-promise): a promise of the value of an entry that is
    rejected, or fulfilled with a value that is not serializable, makes SerializeHydratables fail
    with `hydratable_serialization_failed`. -/
theorem serialize_failed (nonce : Str) (hash : Bool) (t : Table V S) (e : String × Entry V S)
    (he : e ∈ t) (p : Promise) (hp : p ∈ Z.promises e.2.value) (hs : p.settle ≠ .fulfilled) :
    (serializeHydratables (L := L) Z nonce hash t).2 = .error "hydratable_serialization_failed" := by
  have h1 : t.isEmpty = false := by cases t <;> simp_all
  have h2 : (promisesOf Z t).any (fun p => p.settle != .fulfilled) = true := by
    simp only [List.any_eq_true, bne_iff_ne, ne_eq]
    exact ⟨p, List.mem_flatMap.mpr ⟨e, he, hp⟩, hs⟩
  simp [serializeHydratables, h1, h2]

/-- **Unresolved promises** (api.hydratable.server.unresolved): for a table that is not empty, one
    `unresolved_hydratable` warning for each promise of its values that had not settled when the
    content was produced, also when the render then succeeds. -/
theorem serialize_unresolved (nonce : Str) (hash : Bool) (t : Table V S) (ht : t ≠ []) :
    (serializeHydratables (L := L) Z nonce hash t).1 =
      ((promisesOf Z t).filter (fun p => !p.settledEarly)).map (fun _ => "unresolved_hydratable") := by
  have h1 : t.isEmpty = false := by cases t <;> simp_all
  simp only [serializeHydratables, h1, Bool.false_eq_true, ite_false]
  split <;> rfl

end script

/-! ## Client -/

/-- The outcome of a call of `hydratable` on the client (sec-hydratable-client): the value, whether
    `fn` was called, and the warnings; or an exception. -/
inductive COut (V E : Type) where
  | ok (v : V) (calledFn : Bool) (warnings : List String)
  | threw (e : E)
  | missingRequired

/-- `hydratable(key, fn)` on the client (sec-hydratable-client): `transferred` is the table that
    the script of the head made available. -/
def hydratableCli {V S E : Type} (Z : Ser V S) (dev hydrating : Bool)
    (transferred : List (String × S)) (key : String) (fn : Except E V) : COut V E :=
  let call (ws : List String) : COut V E :=
    match fn with
    | .ok v => .ok v true ws
    | .error e => .threw e
  if hydrating then
    match transferred.lookup key with
    | some s => .ok (Z.deser s) false []
    | none => if dev then .missingRequired else call ["hydratable_missing_but_expected"]
  else call []

section client
variable {V S E : Type} (Z : Ser V S) (dev : Bool)

/-- **Transferred values** (api.hydratable.client.transferred): during hydration, a key that the
    server transferred gives a deserialized copy without calling `fn`. -/
theorem cli_transferred (tr : List (String × S)) (key : String) (s : S) (h : tr.lookup key = some s)
    (fn : Except E V) : hydratableCli Z dev true tr key fn = .ok (Z.deser s) false [] := by
  simp [hydratableCli, h]

/-- **Not hydrating** (api.hydratable.client.not-hydrating): `fn` is called. -/
theorem cli_not_hydrating (tr : List (String × S)) (key : String) (v : V) :
    hydratableCli (E := E) Z dev false tr key (.ok v) = .ok v true [] := by
  simp [hydratableCli]

/-- **A missing key in development mode** (api.hydratable.client.missing-dev). -/
theorem cli_missing_dev (tr : List (String × S)) (key : String) (h : tr.lookup key = none)
    (fn : Except E V) : hydratableCli Z true true tr key fn = .missingRequired := by
  simp [hydratableCli, h]

/-- **A missing key in production mode** (api.hydratable.client.missing-prod): the warning
    `hydratable_missing_but_expected`, then `fn` is called. -/
theorem cli_missing_prod (tr : List (String × S)) (key : String) (h : tr.lookup key = none)
    (v : V) : hydratableCli (E := E) Z false true tr key (.ok v) =
      .ok v true ["hydratable_missing_but_expected"] := by
  simp [hydratableCli, h]

end client

/-! ## From the server's table to the hydrating client -/

section transfer
variable {V S E : Type} (Z : Ser V S) (dev : Bool)

/-- The text of a parsed `script` element: what the browser executes (sec-serializehydratables
    step 5). -/
def scriptOfParsed {L : Type} : List (DNode L) → Str
  | [.element _ _ _ _ [.text x]] => x
  | _ => []

theorem lookup_of_find : ∀ (t : Table V S) (key : String) (ent : Entry V S), Table.find t key = some ent →
    (t.map (fun e => (e.1, e.2.ser))).lookup key = some ent.ser
  | [], _, _, h => by simp [Table.find] at h
  | (k, x) :: t, key, ent, h => by
    by_cases hk : k = key
    · subst hk
      simp only [Table.find, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq] at h
      subst h
      simp
    · have hk' : (k == key) = false := by simpa using hk
      have h' : Table.find t key = some ent := by
        simp only [Table.find, List.find?_cons, hk'] at h ⊢
        exact h
      have hk'' : (key == k) = false := by
        simp only [beq_eq_false_iff_ne]; exact fun e => hk e.symm
      simp [List.lookup, hk'', lookup_of_find t key ent h']

theorem find_mem (t : Table V S) (key : String) (ent : Entry V S) (h : Table.find t key = some ent) :
    ∃ k, (k, ent) ∈ t := by
  simp only [Table.find, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e.1, List.mem_of_find?_eq_some he⟩

/-- **A hydratable value reaches the hydrating client** (api.hydratable.server.script,
    api.hydratable.client.transferred, sec-serializehydratables step 5;
    sec-annex-d-ssr-full-hydratable): for a table whose entries hold the serialization of their
    value (as `hydratable` makes them, `srv_tableOK`), parsing the serialized `script` element,
    executing its text and calling `hydratable` with a key of the table during hydration returns,
    without calling `fn` and without a warning, a value that serializes as the server's value of
    that key. -/
theorem transfer (hZ : Z.Lawful) (nonce : Str) (hash : Bool) (t : Table V S) (hok : TableOK Z t)
    (hn : ∀ c ∈ nonce, c ≠ '\x00') (key : String) (ent : Entry V S) (hf : Table.find t key = some ent)
    (fn : Except E V) :
    ∃ v, hydratableCli Z dev true
        (Z.run (scriptOfParsed (parseHtml (serList [scriptElem (L := Unit) Z nonce hash t]) :
          List (DNode Unit)))) key fn = .ok v false [] ∧ Z.ser v = Z.ser ent.value := by
  rw [script_parse Z hZ nonce hash t hn]
  have htext : scriptOfParsed [scriptElem (L := Unit) Z nonce hash t] = scriptText Z t := by
    simp only [scriptElem]
    split <;> rfl
  rw [htext, scriptText, hZ.run_enc]
  refine ⟨Z.deser ent.ser, cli_transferred Z dev _ key ent.ser (lookup_of_find t key ent hf) fn, ?_⟩
  obtain ⟨k, hk⟩ := find_mem t key ent hf
  rw [hZ.ser_deser, hok (k, ent) hk]

end transfer

/-! ## SerializeHydratables in RenderComponent -/

section render
variable {V S E : Type} (Z : Ser V S)

/-- SerializeHydratables as the parameter of RenderComponent (sec-rendercomponent step 7,
    sec-annex-d-ssr-full-api): the HTML of the script element and its text, with the nonce and
    the `csp.hash` of the render, and `sha` the hash of a text. -/
def hydrOf (nonce : Str) (hash : Bool) (sha : String → String) : Api.Hydr (Table V S) where
  serialize t := match (serializeHydratables (L := Unit) Z nonce hash t).2 with
    | .ok none => .ok none
    | .ok (some el) => .ok (some (String.ofList (serList [el]), String.ofList (scriptText Z t)))
    | .error code => .error code
  hash := sha

/-- **A rejected hydratable promise fails the render** (api.hydratable.server.rejected,
    api.hydratable.server.unserializable-promise, sec-rendercomponent step 7): when the awaited
    render produced its content with a hydratable table in which a promise of a value is rejected
    or fulfilled with a value that is not serializable, the awaited render fails with
    `hydratable_serialization_failed`, and every callback still runs before the abort. -/
theorem render_hydratable_rejected (nonce : Str) (hash : Bool) (sha : String → String)
    (c : Api.Component E (Table V S)) (o : Api.RenderOpts) (r : Api.RunOut (Table V S))
    (hp : (o.idPrefix.map Api.hasDashDash).getD false = false) (hr : c.run .async = .ok r)
    (e : String × Entry V S) (he : e ∈ r.hydratables) (p : Promise) (hpm : p ∈ Z.promises e.2.value)
    (hs : p.settle ≠ .fulfilled) :
    Api.renderComponent (hydrOf Z nonce hash sha) c o .async =
      (.error (.svelte "hydratable_serialization_failed"), Api.destroyEvents (c.callbacks .async)) := by
  apply Api.render_serialize_failed _ c o r _ hp hr
  simp [hydrOf, serialize_failed Z nonce hash r.hydratables e he p hpm hs]

/-- **The head starts with the script** (api.hydratable.server.script, ssr.output.order): an
    awaited render that succeeds with a table that is not empty has a `head` that starts with the
    serialized `script` element of the table. -/
theorem render_hydratable_script (nonce : Str) (hash : Bool) (sha : String → String)
    (c : Api.Component E (Table V S)) (o : Api.RenderOpts) (r : Api.RunOut (Table V S))
    (res : Api.RenderResult) (evs : List Api.Event)
    (h : Api.renderComponent (hydrOf Z nonce hash sha) c o .async = (.ok res, evs))
    (hr : c.run .async = .ok r) (ht : r.hydratables ≠ []) :
    ∃ rest, res.head = String.ofList (serList [scriptElem (L := Unit) Z nonce hash r.hydratables]) ++ rest := by
  obtain ⟨r', sc, hc, hh, -⟩ := Api.render_output _ c o .async res evs h
  simp only [Api.completion, reduceCtorEq, false_and, ite_false, hr, ite_true] at hc
  have h1 : r.hydratables.isEmpty = false := by cases hrh : r.hydratables <;> simp_all
  cases hs : (serializeHydratables (L := Unit) Z nonce hash r.hydratables).2 with
  | error code =>
    simp [hydrOf, hs] at hc
  | ok o' =>
    cases o' with
    | none =>
      exfalso
      simp only [serializeHydratables, h1, Bool.false_eq_true, ite_false] at hs
      split at hs <;> simp at hs
    | some el =>
      have hel : el = scriptElem Z nonce hash r.hydratables := by
        simp only [serializeHydratables, h1, Bool.false_eq_true, ite_false] at hs
        split at hs
        · simp at hs
        · simp at hs; exact hs.symm
      subst hel
      simp only [hydrOf, hs, Except.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨String.join r.head ++ r.title ++ String.join r.styles, by rw [hh]; simp [String.append_assoc]⟩

/-- **No script for an empty table** (api.hydratable.server.script, ssr.output.head-empty): an
    awaited render with an empty hydratable table adds no script and lists no hash. -/
theorem render_hydratable_none (nonce : Str) (hash : Bool) (sha : String → String)
    (c : Api.Component E (Table V S)) (o : Api.RenderOpts) (r : Api.RunOut (Table V S))
    (res : Api.RenderResult) (evs : List Api.Event)
    (h : Api.renderComponent (hydrOf Z nonce hash sha) c o .async = (.ok res, evs))
    (hr : c.run .async = .ok r) (ht : r.hydratables = []) :
    res.head = String.join r.head ++ r.title ++ String.join r.styles ∧ res.hashes = [] := by
  obtain ⟨⟨r', sc⟩, hc, -, rfl⟩ := Api.renderComponent_ok _ c o .async res evs h
  simp only [Api.completion, reduceCtorEq, false_and, ite_false, hr, ite_true] at hc
  rw [ht] at hc
  simp only [hydrOf, serialize_empty, Except.ok.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  simp [Api.resultOf]

end render

end SvelteSSR.Hydratable
