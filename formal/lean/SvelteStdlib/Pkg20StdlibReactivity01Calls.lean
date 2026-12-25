/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-01: what the theorems of the other modules
  leave open. The exported names denote the classes that they name (`reactivity_classes`); the methods
  that `brand` is about exist (`overrides_own`), and a call through the prototype chain is a call of
  them (`own_through_chain`); a new instance has the contents of the built-in object
  (`new_contents`, `new_params_contents`); the overriding methods that are no writing methods leave the
  contents of every object (`reads_keep`), and `getOrInsert` and `getOrInsertComputed` write as the
  built-in ones do (`getOrInsert_contents`); the built-in `searchParams` of an instance of `SvelteURL`
  is that of its URL (`native_query`).
-/
import SvelteStdlib.Pkg20StdlibReactivity01Contents

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity01

open SSet.Ext (SD compact It)

variable {U : Type}

/-- lib.reactivity.exports, the five classes: the name `SvelteMap` denotes in the client variant the class
    that extends `Map`, in the server variant `Map`, and so on for the others; so no two names are
    exchanged. -/
theorem reactivity_classes (c : Cls) :
    alookup (moduleEnv .reactivity .client) c.exportName = some (.cls .svelte c) ∧
    alookup (moduleEnv .reactivity .server) c.exportName = some (.cls .builtin c) := by
  cases c <;> decide

/-! ### The overriding methods exist -/

/-- At any moment of any program of the client variant, the prototypes of the classes have the own methods
    and accessors that their clauses define (for the methods that the first construction installs, see
    `set_methods_installed` and `date_methods_installed`), and an accessor with a setter has one. The
    premise of `brand` therefore holds for each of these keys. -/
theorem overrides_own (H : Host U) (ops : List Op) :
    let w := after H .client ops
    (∀ m : MapM, ownProp H w (.proto .svelte .map) m.key =
      some (if m = .size then .acc (.ovr .map m.key) none else .fn (.ovr .map m.key))) ∧
    (∀ m ∈ SetM.body, ownProp H w (.proto .svelte .set) m.key =
      some (if m = .size then .acc (.ovr .set m.key) none else .fn (.ovr .set m.key))) ∧
    (∀ m : UrlM, ownProp H w (.proto .svelte .url) m.key =
      some (if m = .toString ∨ m = .toJSON then .fn (.ovr .url m.key)
        else .acc (.ovr .url m.key) (m.setter.map fun _ => .ovrSet .url m.key))) ∧
    ∀ m : ParM, ownProp H w (.proto .svelte .params) m.key =
      some (if m = .size then .acc (.ovr .params m.key) none else .fn (.ovr .params m.key)) := by
  intro w
  have hw := (after_ok H .client ops).2.2
  refine ⟨fun m => ?_, fun m hm => ?_, fun m => ?_, fun m => ?_⟩
  · simp only [ownProp, w, hw.1 .map (by decide) (by decide)]; cases m <;> rfl
  · simp only [ownProp, w, hw.2.1]
    split
    · rw [installSet_lookup]; cases m <;> first | rfl | (exfalso; revert hm; decide)
    · cases m <;> first | rfl | (exfalso; revert hm; decide)
  · simp only [ownProp, w, hw.1 .url (by decide) (by decide)]
    cases m with
    | comp c => cases c <;> rfl
    | _ => rfl
  · simp only [ownProp, w, hw.1 .params (by decide) (by decide)]; cases m <;> rfl

/-- An own method or accessor of the prototype of the class of an instance, called or read on the
    instance through the prototype chain, is the one of that prototype. -/
theorem own_through_chain (H : Host U) (w : World U) (hv : w.v = .client) (i : Nat) (c : Cls)
    (hi : Inst w i .svelte c) (k : PKey) :
    (∀ f, ownProp H w (.proto .svelte c) k = some (.fn f) →
      ∀ args, step H w (.method i k args) = step H w (.call .svelte c k i args)) ∧
    ∀ g s, ownProp H w (.proto .svelte c) k = some (.acc g s) →
      step H w (.get i k) = step H w (.call .svelte c k i []) ∧
      ∀ f, s = some f → ∀ v, step H w (.set i k v) = step H w (.callSet .svelte c k i v) := by
  obtain ⟨o, h1, h2, _⟩ := hi
  refine ⟨fun f hf args => ?_, fun g s hg => ⟨?_, fun f hf v => ?_⟩⟩
  all_goals
    have hl : lookup H w o.proto k = ownProp H w (.proto .svelte c) k := by
      rw [h2, lookup_svelte]; simp_all [ownProp]
  · simp only [step, sideOf_client hv, invokeW, h1, hl, hf]
  · simp only [step, sideOf_client hv, getW, h1, hl, hg]
  · subst hf; simp only [step, sideOf_client hv, h1, hl, hg]

/-! ### The contents of a new instance -/

theorem contents_install (H : Host U) (c : Cls) (w : World U) (i : Nat) :
    contents (install H c w) i = contents w i := by
  obtain ⟨h1, h2, _⟩ := install_frame H c w
  simp only [contents, h1, h2]

theorem contents_last (w : World U) (o : Obj) : contents (w.push o) w.objs.length =
    match o.body with
    | .map raw _ => some (.map raw) | .set raw _ => some (.set raw) | .date t _ => some (.date t)
    | .uref j => ucontents w.uh j | _ => none := by
  simp only [contents, World.push, getElem?_push]
  cases o with | mk p b => cases b <;> rfl

/-- lib.reactivity.builtins.subclass: a new instance of a class of `svelte/reactivity` has the contents
    that the built-in object made with the same arguments has: the same [[MapData]], [[SetData]],
    [[DateValue]] or list of pairs. (`new_url_contents` is about URLs.) -/
theorem new_contents (H : Host U) (ops : List Op) (init : Init) (hu : init.cls ≠ .url) :
    let w := after H .client ops
    let i := w.objs.length
    (step H w (.new .svelte init)).2 = .val (.ref i) ∧ (step H w (.new .builtin init)).2 = .val (.ref i) ∧
    ∃ d, d.cls = init.cls ∧ contents (step H w (.new .builtin init)).1 i = some d ∧
      contents (step H w (.new .svelte init)).1 i = some d := by
  intro w i
  have hw := after_ok H .client ops
  have hv : ∀ s c, sideOf w s c = s := sideOf_client hw.1
  have hc : w.uh.constructing = none := hw.2.1
  simp only [step, hv]
  cases init with
  | map l => exact ⟨rfl, rfl, .map (rawMap l), rfl, contents_last .., contents_last ..⟩
  | set l => exact ⟨rfl, rfl, .set (rawSetOf l), rfl, contents_last .., (contents_install H ..).trans (contents_last ..)⟩
  | date l => exact ⟨rfl, rfl, .date (H.dateOf l), rfl, contents_last .., (contents_install H ..).trans (contents_last ..)⟩
  | url => exact absurd rfl hu
  | params L =>
    refine ⟨rfl, rfl, .params L, rfl, ?_, ?_⟩
    · refine (contents_last { w with uh := _ } _).trans ?_
      simp [ucontents, ELIntURL.hstep]
    · refine (contents_last { w with uh := _ } _).trans ?_
      simp [ucontents, ELIntURL.hstep, ELIntURL.newParamsCore, hc, FullURL.createParams]

/-- lib.reactivity.builtins.subclass, a new `SvelteURL`. The constructor parses the URL and then the
    serialization of the result; the URL Standard gives a record that no getter tells from the first
    (`hr`). Both constructors throw for the same arguments; otherwise every built-in accessor
    and method, called on the `SvelteURL`, gives what it gives on the `URL`, and the list of its
    `searchParams` is that of the query. -/
theorem new_url_contents (H : Host U)
    (hr : ∀ u, ∃ u', H.parser.parse (H.url.href u) none = some u' ∧ ∀ m, hostUrl H m u' = hostUrl H m u)
    (ops : List Op) (str : String) :
    let w := after H .client ops
    let i := w.objs.length
    ((step H w (.new .svelte (.url str))).2 = .typeError ∧ (step H w (.new .builtin (.url str))).2 = .typeError) ∨
    ((step H w (.new .svelte (.url str))).2 = .val (.ref i) ∧ (step H w (.new .builtin (.url str))).2 = .val (.ref i) ∧
      ∃ u u', contents (step H w (.new .builtin (.url str))).1 i = some (.url u) ∧
        contents (step H w (.new .svelte (.url str))).1 i = some (.url u') ∧
        contents (step H w (.new .svelte (.url str))).1 (i + 1) = some (.params (H.url.params u)) ∧
        H.url.params u' = H.url.params u ∧ ∀ m, hostUrl H m u' = hostUrl H m u) := by
  intro w i
  have hw := after_ok H .client ops
  have hv : ∀ s c, sideOf w s c = s := sideOf_client hw.1
  simp only [step, hv, construct]
  cases hp : H.parser.parse str none with
  | none =>
    left
    constructor <;> simp [ELIntURL.hstep, ELIntURL.newURL, ELIntURL.argStr, hp]
  | some u =>
    right
    obtain ⟨u', h1, h2⟩ := hr u
    have h3 : H.url.params u' = H.url.params u := by
      have := h2 (.comp .search)
      simp only [hostUrl, NOut.out.injEq, Out.val.injEq, Val.str.injEq] at this
      simp only [FullURL.Oracle.params, this]
    have e1 : ELIntURL.hstep H.url H.parser H.u0 w.uh (.newBuiltin (.str str) none) =
        ({ w.uh with objs := w.uh.objs ++ [.url u] }, .ok) := by
      simp [ELIntURL.hstep, ELIntURL.argStr, hp]
    have e2 : ∃ σ, σ.url = u' ∧ σ.list = H.url.params u ∧
        ELIntURL.hstep H.url H.parser H.u0 w.uh (.newURL (.str str) none) =
          ({ objs := (w.uh.objs ++ [.surl σ]) ++ [.params w.uh.objs.length], constructing := none }, .ok) := by
      simp only [ELIntURL.hstep, ELIntURL.newURL, ELIntURL.argStr, hp, h1, ELIntURL.newParamsCore, ELIntURL.modify_last]
      exact ⟨_, rfl, rfl, rfl⟩
    obtain ⟨σ, s1, s2, e2⟩ := e2
    simp only [e1, e2, reduceCtorEq, ite_false, ite_true]
    refine ⟨rfl, rfl, u, u', ?_, ?_, ?_, h3, h2⟩
    · simp [i, contents, World.push, ucontents]
    · simp [i, contents, World.push, ucontents, s1]
    · simp [i, contents, World.push, ucontents, s2]

/-! ### The overriding methods and the contents -/

/-- An object keeps its data when only the slots of its class are written. -/
theorem contents_setBody_same (w : World U) (i j : Nat) (b0 b : Body) (h : bodyOf w i = some b0)
    (hs : (∃ raw s s', b0 = .map raw s ∧ b = .map raw s') ∨ (∃ raw s s', b0 = .set raw s ∧ b = .set raw s') ∨
      ∃ t s s', b0 = .date t s ∧ b = .date t s') : contents (setBody w i b) j = contents w j := by
  simp only [bodyOf, Option.map_eq_some_iff] at h
  obtain ⟨⟨p, b1⟩, ho, rfl⟩ := h
  by_cases e : i = j
  · subst e
    simp only [contents, setBody, List.getElem?_modify, ho, ite_true, Option.map_some]
    rcases hs with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ <;> rfl
  · simp [contents, setBody, List.getElem?_modify, e]

/-- `contents_finish` for either class of a new Set. -/
theorem contents_finish_any (H : Host U) (w : World U) (s : Side) (c : Cls) (i j : Nat) (o : NOut) (hj : j < w.objs.length) :
    contents (finish H w s c i o).1 j = contents w j := by
  cases o with
  | out => rfl
  | this => rfl
  | iter k => exact contents_push _ _ _ hj
  | newSet l =>
    cases s with
    | builtin => exact contents_push _ _ _ hj
    | svelte => exact (contents_install H ..).trans (contents_push _ _ _ hj)

/-- The keys of the overriding methods and accessors that write no contents: all but `set`, `delete`, `clear`,
    `getOrInsert` and `getOrInsertComputed` of a map, `add`, `delete` and `clear` of a set, the writing
    methods of a date, and `append`, `delete`, `set` and `sort` of search params. -/
def reads : Cls → PKey → Bool
  | .map, k => k ∈ [PKey.str "get", .str "has", .str "keys", .str "values", .str "entries", .iterator, .str "forEach", .str "size"]
  | .set, k => k ∈ [PKey.str "has", .str "keys", .str "values", .str "entries", .iterator, .str "size", .str "forEach",
      .str "isDisjointFrom", .str "isSubsetOf", .str "isSupersetOf", .str "difference", .str "intersection",
      .str "symmetricDifference", .str "union"]
  | .date, .str n => !isWriting n
  | .date, _ => true
  | .url, _ => true
  | .params, k => k ∈ [PKey.str "get", .str "getAll", .str "has", .str "keys", .str "values", .str "entries", .iterator,
      .str "forEach", .str "toString", .str "size"]

/-- The slots of an instance of `SvelteMap`. -/
theorem inst_map {w : World U} {i : Nat} (h : Inst w i .svelte .map) :
    ∃ raw s, bodyOf w i = some (.map raw (some s)) ∧ contents w i = some (.map raw) := by
  obtain ⟨⟨p, b⟩, h1, _, h3⟩ := h
  simp only at h3
  cases b with
  | map r s =>
    cases s with
    | none => simp [bodyTag] at h3
    | some s => exact ⟨r, s, by simp [bodyOf, h1], by simp [contents, h1]⟩
  | set r s => cases s <;> simp [bodyTag] at h3
  | date r s => cases s <;> simp [bodyTag] at h3
  | uref j => simp only [bodyTag, utag] at h3; split at h3 <;> simp_all; split at h3 <;> simp_all
  | iter => simp [bodyTag] at h3
  | plain => simp [bodyTag] at h3

/-- The slots of an instance of `SvelteSet`. -/
theorem inst_set {w : World U} {i : Nat} (h : Inst w i .svelte .set) :
    ∃ raw s, bodyOf w i = some (.set raw (some s)) ∧ contents w i = some (.set raw) := by
  obtain ⟨⟨p, b⟩, h1, _, h3⟩ := h
  simp only at h3
  cases b with
  | set r s =>
    cases s with
    | none => simp [bodyTag] at h3
    | some s => exact ⟨r, s, by simp [bodyOf, h1], by simp [contents, h1]⟩
  | map r s => cases s <;> simp [bodyTag] at h3
  | date r s => cases s <;> simp [bodyTag] at h3
  | uref j => simp only [bodyTag, utag] at h3; split at h3 <;> simp_all; split at h3 <;> simp_all
  | iter => simp [bodyTag] at h3
  | plain => simp [bodyTag] at h3

/-- The slots of an instance of `SvelteDate`. -/
theorem inst_date {w : World U} {i : Nat} (h : Inst w i .svelte .date) :
    ∃ t s, bodyOf w i = some (.date t (some s)) ∧ contents w i = some (.date t) := by
  obtain ⟨⟨p, b⟩, h1, _, h3⟩ := h
  simp only at h3
  cases b with
  | date r s =>
    cases s with
    | none => simp [bodyTag] at h3
    | some s => exact ⟨r, s, by simp [bodyOf, h1], by simp [contents, h1]⟩
  | map r s => cases s <;> simp [bodyTag] at h3
  | set r s => cases s <;> simp [bodyTag] at h3
  | uref j => simp only [bodyTag, utag] at h3; split at h3 <;> simp_all; split at h3 <;> simp_all
  | iter => simp [bodyTag] at h3
  | plain => simp [bodyTag] at h3

/-- lib.reactivity.builtins.subclass: at any moment of a program of the client variant, a call of an
    overriding method or getter that writes nothing (`reads`) on an instance leaves the contents of
    this instance and of every other object, so that a built-in method called later sees them. This
    covers the reading methods of all five classes, those of the sets with an argument included. -/
theorem reads_keep (H : Host U) (w : World U) (hv : w.v = .client) (hw : Installed H w) (c : Cls) (i : Nat)
    (hi : Inst w i .svelte c) (k : PKey) (args : List Val) (hr : reads c k = true) (j : Nat) (hj : j < w.objs.length) :
    contents (step H w (.call .svelte c k i args)).1 j = contents w j := by
  have gen : ∀ f, ownProp H w (.proto .svelte c) k = some (.fn f) ∨ (∃ s, ownProp H w (.proto .svelte c) k = some (.acc f s)) →
      contents (call H depth w f i args).1 j = contents w j →
      contents (step H w (.call .svelte c k i args)).1 j = contents w j := by
    intro f hf h
    rcases hf with hf | ⟨s, hf⟩ <;> simp only [step, sideOf_client hv, hf] <;> exact h
  cases hp : ownProp H w (.proto .svelte c) k with
  | none => simp only [step, sideOf_client hv, hp]
  | some p =>
  have done : contents (call H depth w (.ovr c k) i args).1 j = contents w j → 
      contents (step H w (.call .svelte c k i args)).1 j = contents w j := by
    intro h
    rcases sown_override H w hw c k p hp with ⟨_, rfl⟩ | rfl | ⟨s, rfl, _⟩
    · simp only [step, sideOf_client hv, hp, depth, call]
    · exact gen _ (Or.inl hp) h
    · exact gen _ (Or.inr ⟨s, hp⟩) h
  apply done
  cases c with
  | map =>
    obtain ⟨raw, s, hb, _⟩ := inst_map hi
    have direct : ∀ (m : MapM) (n : Nat) (args : List Val), m ≠ .iterator → m ≠ .getOrInsert → m ≠ .getOrInsertComputed →
        (ovrMap m raw s args).1 = raw → contents (call H (n + 1) w (.ovr .map m.key) i args).1 j = contents w j := by
      intro m n args a1 a2 a3 e
      simp only [call, show MapM.of m.key = some m by cases m <;> rfl]
      cases m <;> first | exact absurd rfl a1 | exact absurd rfl a2 | exact absurd rfl a3 | skip
      all_goals
        simp only [hb]
        rw [contents_finish_any _ _ _ _ _ _ _ (by rw [setBody_length]; exact hj), e]
        exact contents_setBody_same w i j _ _ hb (Or.inl ⟨_, _, _, rfl, rfl⟩)
    simp only [reads, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact direct .get _ _ (by decide) (by decide) (by decide) rfl
    · exact direct .has _ _ (by decide) (by decide) (by decide) rfl
    · exact direct .keys _ _ (by decide) (by decide) (by decide) rfl
    · exact direct .values _ _ (by decide) (by decide) (by decide) rfl
    · exact direct .entries _ _ (by decide) (by decide) (by decide) rfl
    · obtain ⟨o, h1, h2, _⟩ := hi
      have e : call H depth w (.ovr .map .iterator) i args = call H 4 w (.ovr .map (.str "entries")) i [] :=
        methodStep H w i _ [] o _ h1 (by rw [h2]; exact sown_iter H w hw .map _ (Or.inl rfl) (by simp [iterKeys])) 4
      rw [e]; exact direct .entries _ _ (by decide) (by decide) (by decide) rfl
    · exact direct .forEach _ _ (by decide) (by decide) (by decide) rfl
    · exact direct .size _ _ (by decide) (by decide) (by decide) rfl
  | set =>
    obtain ⟨raw, s, hb, _⟩ := inst_set hi
    have direct : ∀ (m : SetM) (n : Nat) (args : List Val), m ≠ .iterator → m ≠ .keys →
        (ovrSet H m raw s args (setRec w (arg args 0))).1 = raw → contents (call H (n + 1) w (.ovr .set m.key) i args).1 j = contents w j := by
      intro m n args a1 a2 e
      simp only [call, show SetM.of m.key = some m by cases m <;> rfl]
      cases m <;> first | exact absurd rfl a1 | exact absurd rfl a2 | skip
      all_goals
        simp only [hb]
        rw [contents_finish_any _ _ _ _ _ _ _ (by rw [setBody_length]; exact hj), e]
        exact contents_setBody_same w i j _ _ hb (Or.inr (Or.inl ⟨_, _, _, rfl, rfl⟩))
    have hkeys : ∀ n args, call H (n + 2) w (.ovr .set (.str "keys")) i args = call H (n + 1) w (.ovr .set (.str "values")) i [] := by
      intro n args
      obtain ⟨o, h1, h2, _⟩ := hi
      exact methodStep H w i _ [] o _ h1 (by rw [h2]; exact sown_iter H w hw .set _ (Or.inr rfl) (by simp [iterKeys])) (n + 1)
    simp only [reads, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact direct .has _ _ (by decide) (by decide) rfl
    · rw [show depth = 3 + 2 from rfl, hkeys]; exact direct .values _ _ (by decide) (by decide) rfl
    · exact direct .values _ _ (by decide) (by decide) rfl
    · exact direct .entries _ _ (by decide) (by decide) rfl
    · obtain ⟨o, h1, h2, _⟩ := id hi
      have e : call H depth w (.ovr .set .iterator) i args = call H 4 w (.ovr .set (.str "keys")) i [] :=
        methodStep H w i _ [] o _ h1 (by rw [h2]; exact sown_iter H w hw .set _ (Or.inr rfl) (by simp [iterKeys])) 4
      rw [e, show 4 = 2 + 2 from rfl, hkeys]; exact direct .values _ _ (by decide) (by decide) rfl
    · exact direct .size _ _ (by decide) (by decide) rfl
    · exact direct .forEach _ _ (by decide) (by decide) rfl
    · exact direct .isDisjointFrom _ _ (by decide) (by decide) rfl
    · exact direct .isSubsetOf _ _ (by decide) (by decide) rfl
    · exact direct .isSupersetOf _ _ (by decide) (by decide) rfl
    · exact direct .difference _ _ (by decide) (by decide) rfl
    · exact direct .intersection _ _ (by decide) (by decide) rfl
    · exact direct .symmetricDifference _ _ (by decide) (by decide) rfl
    · exact direct .union _ _ (by decide) (by decide) rfl
  | date =>
    obtain ⟨t, s, hb, _⟩ := inst_date hi
    cases k with
    | str n =>
      simp only [reads, Bool.not_eq_true'] at hr
      have e : (ovrDate H n t s args).1 = t := by
        simp only [ovrDate, hr]; repeat' split
        all_goals first | rfl | contradiction
      simp only [depth, call, hb]
      rw [contents_finish_any _ _ _ _ _ _ _ (by rw [setBody_length]; exact hj), e]
      exact contents_setBody_same w i j _ _ hb (Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩))
    | _ => rfl
  | url =>
    have acc : ∀ m : UrlM, m ≠ .toString → m ≠ .toJSON → ∀ n, (call H (n + 1) w (.ovr .url m.key) i []).1 = w ∧
        (call H (n + 1) w (.ovr .url m.key) i args).1 = w := by
      intro m a1 a2 n
      have ho : UrlM.of m.key = some m := by cases m with | comp c => cases c <;> rfl | _ => rfl
      constructor <;>
      · simp only [call, ho]
        cases m <;> first | exact absurd rfl a1 | exact absurd rfl a2 | (simp only []; split <;> rfl)
    cases hm : UrlM.of k with
    | none => simp only [depth, call, hm]
    | some m =>
      have hk : m.key = k := by
        simp only [UrlM.of, ofKey] at hm; simpa using List.find?_some hm
      subst hk
      by_cases a1 : m = .toString ∨ m = .toJSON
      · obtain ⟨o, h1, h2, _⟩ := hi
        have hl : lookup H w o.proto (.str "href") = some (.acc (.ovr .url (.str "href")) (some (.ovrSet .url (.str "href")))) := by
          rw [h2, lookup_svelte, hw.1 .url (by decide) (by decide)]; rfl
        have e : call H depth w (.ovr .url m.key) i args = call H 4 w (.ovr .url (.str "href")) i [] := by
          rcases a1 with rfl | rfl <;>
          · show getW H (call H 4) w i (.str "href") = _
            simp only [getW, h1, hl]
        rw [e]; exact congrArg (contents · j) (acc .href (by decide) (by decide) 3).1
      · exact congrArg (contents · j) (acc m (fun e => a1 (Or.inl e)) (fun e => a1 (Or.inr e)) 4).2
  | params =>
    have acc : ∀ m : ParM, m ≠ .iterator → ∀ n args, m.write args = none → (call H (n + 1) w (.ovr .params m.key) i args).1 = w := by
      intro m a1 n args hr
      simp only [call, show ParM.of m.key = some m by cases m <;> rfl]
      cases m <;> first
        | exact absurd rfl a1
        | (simp only [hr]; repeat' split
           all_goals rfl)
    simp only [reads, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show depth = 4 + 1 from rfl]; exact congrArg (contents · j) (acc .get (by decide) 4 args rfl)
    · exact congrArg (contents · j) (acc .getAll (by decide) 4 args rfl)
    · exact congrArg (contents · j) (acc .has (by decide) 4 args rfl)
    · exact congrArg (contents · j) (acc .keys (by decide) 4 args rfl)
    · exact congrArg (contents · j) (acc .values (by decide) 4 args rfl)
    · exact congrArg (contents · j) (acc .entries (by decide) 4 args rfl)
    · obtain ⟨o, h1, h2, _⟩ := hi
      have hl : lookup H w o.proto (.str "entries") = some (.fn (.ovr .params (.str "entries"))) := by
        rw [h2, lookup_svelte, hw.1 .params (by decide) (by decide)]; rfl
      have e : call H depth w (.ovr .params .iterator) i args = call H 4 w (.ovr .params (.str "entries")) i [] :=
        methodStep H w i _ [] o _ h1 hl 4
      rw [e]; exact congrArg (contents · j) (acc .entries (by decide) 3 [] rfl)
    · exact congrArg (contents · j) (acc .forEach (by decide) 4 args rfl)
    · exact congrArg (contents · j) (acc .toString (by decide) 4 args rfl)
    · exact congrArg (contents · j) (acc .size (by decide) 4 args rfl)

/-- lib.reactivity.builtins.subclass: `getOrInsert(k, v)`, and `getOrInsertComputed(k, f)` where f returns v,
    called on a `SvelteMap` leave the [[MapData]] that the built-in methods leave (`hostMap`). -/
theorem getOrInsert_contents (H : Host U) (w : World U) (hv : w.v = .client) (hw : Installed H w) (i : Nat)
    (hi : Inst w i .svelte .map) (m : MapM) (hm : m = .getOrInsert ∨ m = .getOrInsertComputed) (a b : Val) (rest : List Val) :
    ∃ raw, contents w i = some (.map raw) ∧
      contents (step H w (.call .svelte .map m.key i (a :: b :: rest))).1 i = some (.map (hostMap m raw (a :: b :: rest)).1) := by
  obtain ⟨raw, s, hb, hc⟩ := inst_map hi
  refine ⟨raw, hc, ?_⟩
  have hown : ∀ m : MapM, m ≠ .size → alookup (w.sown .map) m.key = some (.fn (.ovr .map m.key)) := by
    intro m hm; rw [hw.1 .map (by decide) (by decide)]; cases m <;> first | rfl | exact absurd rfl hm
  obtain ⟨o, h1, h2, h3⟩ := hi
  have hlt : i < w.objs.length := contents_lt hc
  -- Invoke(map, "get") and Invoke(map, "set") call the overriding methods, in every state with these slots
  have inv : ∀ (w1 : World U) (o1 : Obj), w1.objs[i]? = some o1 → o1.proto = .proto .svelte .map → w1.sown = w.sown →
      ∀ (m : MapM), m ≠ .size → ∀ n args, invokeW H (call H n) w1 i m.key args = call H n w1 (.ovr .map m.key) i args := by
    intro w1 o1 e1 e2 e3 m hm n args
    exact methodStep H w1 i _ args o1 _ e1 (by rw [e2, lookup_svelte, e3, hown m hm]; rfl) n
  have get : ∀ (w1 : World U) (o1 : Obj) raw1 s1, w1.objs[i]? = some o1 → o1.proto = .proto .svelte .map → w1.sown = w.sown →
      bodyOf w1 i = some (.map raw1 (some s1)) →
      contents (invokeW H (call H 4) w1 i (.str "get") [a]).1 i = some (.map raw1) := by
    intro w1 o1 raw1 s1 e1 e2 e3 e4
    have := inv w1 o1 e1 e2 e3 .get (by decide) 4 [a]
    rw [show PKey.str "get" = MapM.get.key from rfl, this]
    simp only [call, show MapM.of MapM.get.key = some .get from rfl, e4]
    rw [contents_finish_any _ _ _ _ _ _ _ (by
      rw [setBody_length]
      exact (List.getElem?_eq_some_iff.mp e1).1)]
    refine (contents_setBody_same w1 i i _ _ e4 (Or.inl ⟨raw1, some s1, _, rfl, rfl⟩)).trans ?_
    simp only [bodyOf, Option.map_eq_some_iff] at e4
    obtain ⟨⟨p, b⟩, e5, rfl⟩ := e4
    simp only [contents, e5]
  have hs := inv w o h1 h2 rfl .set (by decide) 4 [a, b]
  have set : (invokeW H (call H 4) w i (.str "set") [a, b]) =
      (setBody w i (.map (rawSet raw a b) (some (ovrMap .set raw s [a, b]).2.1)), .val (.ref i)) := by
    rw [show PKey.str "set" = MapM.set.key from rfl, hs]
    simp only [call, show MapM.of MapM.set.key = some .set from rfl, hb, finish]
    rfl
  have gs := get (setBody w i (.map (rawSet raw a b) (some (ovrMap .set raw s [a, b]).2.1)))
    { o with body := .map (rawSet raw a b) (some (ovrMap .set raw s [a, b]).2.1) } _ _
    (by simp [setBody, List.getElem?_modify, h1]) h2 rfl (by simp [bodyOf, setBody, List.getElem?_modify, h1]; exact ⟨rfl, rfl⟩)
  have g0 := get w o raw s h1 h2 rfl hb
  have a0 : arg (a :: b :: rest) 0 = a := rfl
  have a1 : arg (a :: b :: rest) 1 = b := rfl
  have st : ∀ m : MapM, m ≠ .size → step H w (.call .svelte .map m.key i (a :: b :: rest)) =
      call H (4 + 1) w (.ovr .map m.key) i (a :: b :: rest) := by
    intro m hm; simp only [step, sideOf_client hv, ownProp, hown m hm]; rfl
  have c1 : ∀ n, call H (n + 1) w (.ovr .map MapM.getOrInsert.key) i (a :: b :: rest) =
      if a ∈ akeys (compact raw) then invokeW H (call H n) w i (.str "get") [a]
      else
        let r := invokeW H (call H n) w i (.str "set") [a, b]
        if r.2 = .typeError then r else invokeW H (call H n) r.1 i (.str "get") [a] := by
    intro n
    simp only [call, show MapM.of MapM.getOrInsert.key = some .getOrInsert from rfl, hb, a0, a1]
  have c2 : ∀ n, call H (n + 1) w (.ovr .map MapM.getOrInsertComputed.key) i (a :: b :: rest) =
      if a ∈ akeys (compact raw) then invokeW H (call H n) w i (.str "get") [a]
      else
        let r := invokeW H (call H n) w i (.str "set") [a, b]
        if r.2 = .typeError then r else invokeW H (call H n) r.1 i (.str "get") [a] := by
    intro n
    simp only [call, show MapM.of MapM.getOrInsertComputed.key = some .getOrInsertComputed from rfl, hb, a0, a1,
      Option.isNone_some, show ¬ (a :: b :: rest).length < 2 by simp, ite_false, Bool.false_eq_true]
  rcases hm with rfl | rfl
  · rw [st _ (by decide), c1]
    simp only [hostMap, a0, a1]
    by_cases hk : a ∈ akeys (compact raw)
    · simp only [hk, ite_true]; exact g0
    · simp only [hk, ite_false, set, reduceCtorEq]; exact gs
  · rw [st _ (by decide), c2]
    simp only [hostMap, a0, a1]
    by_cases hk : a ∈ akeys (compact raw)
    · simp only [hk, ite_true]; exact g0
    · simp only [hk, ite_false, set, reduceCtorEq]; exact gs

/-! ### The built-in searchParams of a URL -/

/-- lib.reactivity.builtins.subclass, the built-in `searchParams` of a `SvelteURL`: let `i` be a `SvelteURL`
    and `u` its URL record. A method of the object that the getter of `URL.prototype` returns for `i`
    works on the query of `u`: a reading one gives the URL Standard's result for the list of the
    query, and a writing one leaves a URL whose query is the serialization of the new list, so that
    the list that is read next is the new one (`Laws.round`). It gives the same on every object with
    the same URL record, for example a built-in `URL`. -/
theorem native_query (H : Host U) (w : World U) (i : Nat) (hi : Inst w i .svelte .url) (m : ParM) (args : List Val)
    (hk : ∃ p, alookup (H.own .params) m.key = some p ∧ (p = .method m.key ∨ (∃ b, p = .accessor m.key b) ∨
      m = .iterator ∧ p = .method (.str "entries"))) :
    ∃ u, contents w i = some (.url u) ∧
      (m.write args = none → (step H w (.query i m.key args)).2 = parRead H m (H.url.params u) args ∧
        contents (step H w (.query i m.key args)).1 i = some (.url u)) ∧
      (∀ p, m.write args = some p → (step H w (.query i m.key args)).2 = .val .undef ∧
        ∃ u', contents (step H w (.query i m.key args)).1 i = some (.url u') ∧
          u' = H.url.set u (.comp .search) (FullURL.searchStr (H.url.ser (hostParWrite H (H.url.params u) p))) ∧
          (FullURL.Laws H.url → H.url.params u' = hostParWrite H (H.url.params u) p)) ∧
      ∀ j, contents w j = some (.url u) → (step H w (.query j m.key args)).2 = (step H w (.query i m.key args)).2 ∧
        contents (step H w (.query j m.key args)).1 j = contents (step H w (.query i m.key args)).1 i := by
  obtain ⟨d, hd, hc⟩ := contents_of_inst hi
  cases d with
  | url u =>
    have key : ∀ j, contents w j = some (.url u) →
        (step H w (.query j m.key args)).2 = (queryCall H u m.key args).2 ∧
        contents (step H w (.query j m.key args)).1 j = some (.url (queryCall H u m.key args).1) := by
      intro j hj
      simp only [step, hj]
      exact ⟨trivial, contents_setContents w j _ _ hj rfl⟩
    have hq : queryCall H u m.key args = match m.write args with
        | some p => (H.url.set u (.comp .search) (FullURL.searchStr (H.url.ser (hostParWrite H (H.url.params u) p))), .val .undef)
        | none => (u, parRead H m (H.url.params u) args) := by
      obtain ⟨p, h1, h2⟩ := hk
      have ho : ParM.of m.key = some m := by cases m <;> rfl
      rcases h2 with rfl | ⟨b, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [queryCall, h1, ho]; cases m.write args <;> rfl
      · simp only [queryCall, h1, ho]; cases m.write args <;> rfl
      · simp only [queryCall, h1]; rfl
    obtain ⟨k1, k2⟩ := key i hd
    refine ⟨u, hd, fun hm => ?_, fun p hm => ?_, fun j hj => ?_⟩
    · rw [k1, k2, hq, hm]; exact ⟨rfl, rfl⟩
    · rw [k1, k2, hq, hm]; exact ⟨rfl, _, rfl, rfl, fun hl => hl.round _ _⟩
    · rw [k1, k2, (key j hj).1, (key j hj).2]; exact ⟨rfl, rfl⟩
  | _ => simp [Data.cls] at hc

end Pkg20StdlibReactivity01
end SvelteStdlib
