/-
  Annex D.6 (SvelteRender), package 21-stdlib-motion-14: `createAttachmentKey` of `svelte/attachments`
  (sec-createattachmentkey).

  * `Realm`: the Symbols that exist, with their descriptions, and the global Symbol registry of ECMA-262.
    `Op` are the calls of a program that give a Symbol: `createAttachmentKey()`, `Symbol(d)` and
    `Symbol.for(k)`; `runKeys` performs them.
  * `keyOf`: the runtime recognizes an attachment key by its description (Annex E), and the model of spread
    attributes of package 14-element-directives-08 numbers its attachment keys: the key with the number `i`
    is the Symbol `i`.
  * `keyWorld`: the page model of that package, for objects whose properties have the Symbols of a realm as keys.

  Theorems: `key_symbol`, `key_symbols_differ` (lib.attachments.key.symbol), `spread_key`,
  `spread_key_no_attribute` (lib.attachments.key.spread).
-/
import SvelteRender.Pkg14ElementDirectives08More

namespace SvelteRender.Pkg21StdlibMotion14

open SvelteCore
open SvelteStatic (Mode)
open SvelteRender.Integ (PKey getP)
open SvelteRender.Pkg14ElementDirectives08

/-! ## Symbols -/

/-- What a program can get from the calls of `Op`, and a property key that is a String. -/
inductive JV where
  | undef
  | str (s : String)
  | sym (i : Nat)
  deriving DecidableEq, Repr

/-- The `typeof` operator. -/
def JV.typeOf : JV → String
  | .undef => "undefined"
  | .str _ => "string"
  | .sym _ => "symbol"

/-- The Symbols that exist: the Symbol `i` has the [[Description]] `syms[i]`; and the global Symbol registry. -/
structure Realm where
  syms : List (Option String)
  reg : List (String × Nat)

/-- The registry holds Symbols that exist. -/
def Realm.WF (r : Realm) : Prop := ∀ p ∈ r.reg, p.2 < r.syms.length

/-- The description that the runtime gives to attachment keys, and by which it recognizes them (Annex E). -/
def attachDescription : String := "@attach"

/-- `Symbol(d)` of ECMA-262: a new Symbol. -/
def newSymbol (r : Realm) (d : Option String) : JV × Realm := (.sym r.syms.length, { r with syms := r.syms ++ [d] })

/-- `Symbol.for(k)` of ECMA-262: the Symbol registered under `k`, or a new one that is registered. -/
def symbolFor (r : Realm) (k : String) : JV × Realm :=
  match r.reg.lookup k with
  | some i => (.sym i, r)
  | none => (.sym r.syms.length, ⟨r.syms ++ [some k], (k, r.syms.length) :: r.reg⟩)

/-- `createAttachmentKey()` (sec-createattachmentkey). -/
def createAttachmentKey (r : Realm) : JV × Realm := newSymbol r (some attachDescription)

/-- A call that gives a Symbol. -/
inductive Op where
  | createKey
  | symbol (d : Option String)
  | symbolFor (k : String)

/-- Performs a call. -/
def Op.run (r : Realm) : Op → JV × Realm
  | .createKey => createAttachmentKey r
  | .symbol d => newSymbol r d
  | .symbolFor k => Pkg21StdlibMotion14.symbolFor r k

/-- Performs the calls of a program, and lists what they returned. -/
def runKeys (r : Realm) : List Op → List JV × Realm
  | [] => ([], r)
  | o :: os => ((o.run r).1 :: (runKeys (o.run r).2 os).1, (runKeys (o.run r).2 os).2)

theorem lookup_mem {k : String} {i : Nat} : ∀ {l : List (String × Nat)}, l.lookup k = some i → ∃ p ∈ l, p.2 = i
  | [], h => by cases h
  | (a, b) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · exact ⟨_, List.mem_cons_self, Option.some.inj h⟩
    · obtain ⟨p, hp, e⟩ := lookup_mem h
      exact ⟨p, List.mem_cons_of_mem _ hp, e⟩

/-- A call: what it returns is a Symbol that exists afterwards; the Symbols stay with their descriptions; a
  Symbol that existed and was not registered is not returned, and not registered by the call. -/
theorem op_run (o : Op) {r : Realm} (hr : r.WF) :
    (o.run r).2.WF ∧ (∃ l, (o.run r).2.syms = r.syms ++ l) ∧ (∃ j, (o.run r).1 = .sym j ∧ j < (o.run r).2.syms.length) ∧
      ∀ i, i < r.syms.length → (∀ p ∈ r.reg, p.2 ≠ i) → (o.run r).1 ≠ .sym i ∧ ∀ p ∈ (o.run r).2.reg, p.2 ≠ i := by
  have new : ∀ d, (newSymbol r d).2.WF ∧ (∃ l, (newSymbol r d).2.syms = r.syms ++ l) ∧
      (∃ j, (newSymbol r d).1 = .sym j ∧ j < (newSymbol r d).2.syms.length) ∧
      ∀ i, i < r.syms.length → (∀ p ∈ r.reg, p.2 ≠ i) → (newSymbol r d).1 ≠ .sym i ∧ ∀ p ∈ (newSymbol r d).2.reg, p.2 ≠ i := by
    intro d
    refine ⟨fun p hp => ?_, ⟨_, rfl⟩, ⟨_, rfl, by simp [newSymbol]⟩, fun i hi h => ⟨fun e => ?_, h⟩⟩
    · have := hr p hp
      simp only [newSymbol, List.length_append]; omega
    · cases e; exact absurd hi (Nat.lt_irrefl _)
  cases o with
  | createKey => exact new _
  | symbol d => exact new d
  | symbolFor k =>
    show (Pkg21StdlibMotion14.symbolFor r k).2.WF ∧ (∃ l, (Pkg21StdlibMotion14.symbolFor r k).2.syms = r.syms ++ l) ∧
      (∃ j, (Pkg21StdlibMotion14.symbolFor r k).1 = .sym j ∧ j < (Pkg21StdlibMotion14.symbolFor r k).2.syms.length) ∧
      ∀ i, i < r.syms.length → (∀ p ∈ r.reg, p.2 ≠ i) →
        (Pkg21StdlibMotion14.symbolFor r k).1 ≠ .sym i ∧ ∀ p ∈ (Pkg21StdlibMotion14.symbolFor r k).2.reg, p.2 ≠ i
    unfold Pkg21StdlibMotion14.symbolFor
    split
    · rename_i i hi
      obtain ⟨p, hp, rfl⟩ := lookup_mem hi
      exact ⟨hr, ⟨[], (List.append_nil _).symm⟩, ⟨_, rfl, hr p hp⟩, fun i hi h => ⟨fun e => by cases e; exact h p hp rfl, h⟩⟩
    · refine ⟨fun p hp => ?_, ⟨_, rfl⟩, ⟨_, rfl, by simp⟩, fun i hi h => ⟨fun e => ?_, fun p hp => ?_⟩⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · simp
        · have := hr p hp
          simp only [List.length_append]; omega
      · cases e; exact absurd hi (Nat.lt_irrefl _)
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact fun e => absurd hi (by rw [← e]; exact Nat.lt_irrefl _)
        · exact h p hp

theorem runKeys_ok : ∀ (os : List Op) {r : Realm}, r.WF → (runKeys r os).2.WF ∧ (∃ l, (runKeys r os).2.syms = r.syms ++ l) ∧
    (∀ v ∈ (runKeys r os).1, ∃ j, v = .sym j ∧ j < (runKeys r os).2.syms.length) ∧
    ∀ i, i < r.syms.length → (∀ p ∈ r.reg, p.2 ≠ i) → .sym i ∉ (runKeys r os).1
  | [], r, hr => ⟨hr, ⟨[], (List.append_nil _).symm⟩, fun v h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | o :: os, r, hr => by
    obtain ⟨h1, ⟨l1, h2⟩, ⟨j, h3, h4⟩, h5⟩ := op_run o hr
    obtain ⟨k1, ⟨l2, k2⟩, k3, k4⟩ := runKeys_ok os h1
    refine ⟨k1, ⟨l1 ++ l2, by rw [show (runKeys r (o :: os)).2 = (runKeys (o.run r).2 os).2 from rfl, k2, h2, List.append_assoc]⟩, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · refine ⟨j, h3, ?_⟩
        rw [show (runKeys r (o :: os)).2 = (runKeys (o.run r).2 os).2 from rfl, k2, List.length_append]; omega
      · exact k3 v hv
    · intro i hi hn hm
      obtain ⟨m1, m2⟩ := h5 i hi hn
      rcases List.mem_cons.mp hm with e | hm
      · exact m1 e.symm
      · exact k4 i (by rw [h2, List.length_append]; omega) m2 hm

theorem runKeys_append (r : Realm) : ∀ (a b : List Op),
    runKeys r (a ++ b) = ((runKeys r a).1 ++ (runKeys (runKeys r a).2 b).1, (runKeys (runKeys r a).2 b).2) := by
  intro a
  induction a generalizing r with
  | nil => intro b; rfl
  | cons o a ih => intro b; simp only [List.cons_append, runKeys, ih]

theorem runKeys_length (os : List Op) : ∀ r : Realm, (runKeys r os).1.length = os.length := by
  induction os with
  | nil => intro r; rfl
  | cons o os ih => intro r; simp [runKeys, ih]

/-- **lib.attachments.key.symbol.** In any program of calls of `createAttachmentKey`, `Symbol` and
  `Symbol.for`, with any Symbols that existed before: a call of `createAttachmentKey()` returns a Symbol,
  which did not exist before the program and which no call before or after it returns. It has the
  description by which the runtime recognizes it, also at the end of the program. -/
theorem key_symbol {r : Realm} (hr : r.WF) (pre post : List Op) :
    ∃ i, (runKeys r (pre ++ .createKey :: post)).1 = (runKeys r pre).1 ++ .sym i :: (runKeys r (pre ++ .createKey :: post)).1.drop (pre.length + 1) ∧
      (runKeys r pre).1.length = pre.length ∧ JV.typeOf (.sym i) = "symbol" ∧ r.syms.length ≤ i ∧
      .sym i ∉ (runKeys r pre).1 ∧ .sym i ∉ (runKeys r (pre ++ .createKey :: post)).1.drop (pre.length + 1) ∧
      (runKeys r (pre ++ .createKey :: post)).2.syms[i]? = some (some attachDescription) := by
  obtain ⟨a1, ⟨l1, a2⟩, a3, _⟩ := runKeys_ok pre hr
  have hl := runKeys_length pre r
  have h1 := op_run .createKey a1
  obtain ⟨_, ⟨l2, b2⟩, _, b4⟩ := runKeys_ok post h1.1
  have hd : (runKeys r (pre ++ .createKey :: post)).1.drop (pre.length + 1) =
      (runKeys (Op.run (runKeys r pre).2 .createKey).2 post).1 := by
    rw [runKeys_append, ← hl]
    simp [runKeys]
  have hs : (Op.run (runKeys r pre).2 .createKey).2.syms = (runKeys r pre).2.syms ++ [some attachDescription] := rfl
  refine ⟨(runKeys r pre).2.syms.length, ?_, hl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hd, runKeys_append]; rfl
  · rw [a2, List.length_append]; exact Nat.le_add_right _ _
  · intro h
    obtain ⟨j, e, hj⟩ := a3 _ h
    cases e; exact absurd hj (Nat.lt_irrefl _)
  · rw [hd]
    exact b4 _ (by rw [hs]; simp) (fun p hp => Nat.ne_of_lt (a1 p hp))
  · rw [runKeys_append]
    show (runKeys (Op.run (runKeys r pre).2 .createKey).2 post).2.syms[_]? = _
    rw [b2, hs, List.append_assoc]
    simp

/-- **lib.attachments.key.symbol**, for two calls: whatever the program does before, between and after. -/
theorem key_symbols_differ {r : Realm} (hr : r.WF) (pre mid post : List Op) :
    ∃ i j, i ≠ j ∧ (runKeys r (pre ++ .createKey :: (mid ++ .createKey :: post))).1[pre.length]? = some (.sym i) ∧
      (runKeys r (pre ++ .createKey :: (mid ++ .createKey :: post))).1[pre.length + 1 + mid.length]? = some (.sym j) := by
  obtain ⟨i, h1, h2, _, _, _, h6, _⟩ := key_symbol hr pre (mid ++ .createKey :: post)
  obtain ⟨j, k1, k2, _⟩ := key_symbol hr (pre ++ .createKey :: mid) post
  have e : pre ++ Op.createKey :: mid ++ .createKey :: post = pre ++ .createKey :: (mid ++ .createKey :: post) := by simp
  rw [e] at k1
  have hj : (runKeys r (pre ++ .createKey :: (mid ++ .createKey :: post))).1[pre.length + 1 + mid.length]? = some (.sym j) := by
    have hl : (pre ++ Op.createKey :: mid).length = pre.length + 1 + mid.length := by simp; omega
    rw [k1, ← hl, ← k2]; simp
  refine ⟨i, j, fun he => h6 ?_, by rw [h1, ← h2]; simp, hj⟩
  subst he
  exact List.mem_iff_getElem?.mpr ⟨mid.length, by rw [List.getElem?_drop]; exact hj⟩

/-! ## Spread attributes -/

/-- The property key of the page model for a String or a Symbol of a realm. -/
def keyOf (r : Realm) : JV → PKey
  | .sym i => if r.syms[i]? = some (some attachDescription) then .att i else .sym i
  | .str s => .str s
  | .undef => .str "undefined"

/-- The page model for objects whose own enumerable properties are `props`, with Symbols of the realm. -/
def keyWorld {V H : Type} (W : World V H) (r : Realm) (props : V → List (JV × V)) : World V H :=
  { W with own := fun v => (props v).map (fun p => (keyOf r p.1, p.2)) }

theorem keyOf_att {r : Realm} {k : JV} {i : Nat} (h : keyOf r k = .att i) : k = .sym i := by
  cases k with
  | sym j => unfold keyOf at h; dsimp only at h; split at h <;> cases h; rfl
  | str s => cases h
  | undef => cases h

section
variable {V H : Type} {W : World V H}

/-- **lib.attachments.key.spread**, the attachment. In any program one call is `createAttachmentKey()`, which
  returned the Symbol `i`. The value `v` of a spread attribute of the element `j` has an own property with
  that key and the value `u`, a truthy value (all functions are), and no spread attribute after it has the
  key. When the page has been mounted, `u` has been called exactly once under that key, with undefined
  as this value and the element, and what it returned is its cleanup if it is a function (`Called`). -/
theorem spread_key {r0 : Realm} (hr : r0.WF) (pre post : List Op) (props : V → List (JV × V)) {b : Bool} {p : Page V H} {T : Tmpl Js}
    (hp : Core p) :
    ∃ i, (runKeys r0 (pre ++ .createKey :: post)).1[pre.length]? = some (.sym i) ∧
      let W' := keyWorld W (runKeys r0 (pre ++ .createKey :: post)).2 props
      let q := (mountOn W' b p T).1
      ∀ {j : Nat} {g : Host Site} {before after : List (Part Site)} {s : Site}, (mountOn W' b p T).2 = none → q.phase = .shown →
        (number T).1.hosts[j]? = some g → g.parts = before ++ .obj s :: after →
        ∃ v, Value W' q.sc s.e v ∧ ∀ (u : V) (l l' : List (JV × V)), props v = l ++ (.sym i, u) :: l' → (∀ x ∈ l', x.1 ≠ .sym i) →
          (∀ x ∈ after, partValue W' q.vals (propsAt (propsOf W' q.vals q.base q.tmpl.comps) (some g.owner)) i x = none) →
          W.O.toBoolean u = true →
          Called W' q.sc (W.el (q.hb + j)) u (q.logAt (q.att j i)) (pend none (q.logAt (q.att j i))) := by
  obtain ⟨i, h1, h2, _, _, _, _, h7⟩ := key_symbol hr pre post
  refine ⟨i, by rw [h1, ← h2]; simp, ?_⟩
  intro W' q j g before after s hq hsh hg hs
  obtain ⟨v, hv, key⟩ := key_spread (W := W') hp hq hsh hg hs
  refine ⟨v, hv, fun u l l' he hl' haf ht => ?_⟩
  have hk : keyOf (runKeys r0 (pre ++ .createKey :: post)).2 (.sym i) = .att i := by unfold keyOf; dsimp only; rw [h7]; rfl
  have := key i u (l.map (fun p => (keyOf (runKeys r0 (pre ++ .createKey :: post)).2 p.1, p.2)))
    (l'.map (fun p => (keyOf (runKeys r0 (pre ++ .createKey :: post)).2 p.1, p.2)))
    (by show (props v).map _ = _; rw [he, List.map_append, List.map_cons]; simp only [hk])
    (fun x hx he => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hl' y hy (keyOf_att he)) haf
  unfold Does at this
  rwa [show W'.O.toBoolean u = true from ht] at this

/-- **lib.attachments.key.spread**, the attributes. Whatever Symbols the spread objects have as keys, on every
  page: the attributes of every element are those of its merged objects without the properties whose keys
  are Symbols, and every attribute has the name of a String key of such an object; a Symbol that
  `createAttachmentKey()` returned is none. -/
theorem spread_key_no_attribute (r : Realm) (props : V → List (JV × V)) (b : Bool) (m : Mode) (T : Tmpl Js) (sc : Scope V) (h : H) (k0 : Nat)
    (as : List (Act V)) {s : HostSt V} (hs : s ∈ (run (keyWorld W r props) b m T sc h k0 as).1.hosts) :
    (∃ os : List (Obj V), s.dom = Unify.Spread.runs W.so W.ek ((os.map dropSymbols).map strs) ∧
      ∀ name v, s.dom.1.attrs name = some v → ∃ k, W.ek.norm k = name ∧ ∃ o ∈ os, k ∈ objectKeys o) ∧
    ∀ (i : Nat) (u : PV V), objectKeys [(keyOf r (.sym i), u)] = [] := by
  obtain ⟨os, _, h2, h3⟩ := key_no_attribute (W := keyWorld W r props) b m T sc h k0 as hs
  refine ⟨⟨os, h2, h3⟩, fun i u => ?_⟩
  unfold keyOf
  dsimp only
  split <;> rfl

end

end SvelteRender.Pkg21StdlibMotion14
