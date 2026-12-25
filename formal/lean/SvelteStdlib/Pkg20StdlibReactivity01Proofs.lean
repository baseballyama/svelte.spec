/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-01: the theorems about the exports of
  the modules, the prototype chains, the methods installed by the first constructions, the brand
  checks, the iterators and the server variant. They are stated on `step` and `after`, the functions
  that the command `reactive-objects` runs, for every host and every program.
-/
import SvelteStdlib.Pkg20StdlibReactivity01Frame

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity01

variable {U : Type}

/-! ### Exports -/

/-- lib.reactivity.exports: in both variants and at any moment, the export names of
    `svelte/reactivity` are the seven names of sec-svelte-reactivity, without repetition, and a name
    denotes a function (a class or `createSubscriber`) exactly when it is one of them. -/
theorem reactivity_exports (H : Host U) (v : Variant) (ops : List Op) :
    (∃ l, (step H (after H v ops) (.names .reactivity)).2 = .names l ∧ l.Nodup ∧
      ∀ n, n ∈ l ↔ n ∈ ["SvelteMap", "SvelteSet", "SvelteDate", "SvelteURL", "SvelteURLSearchParams", "MediaQuery", "createSubscriber"]) ∧
    ∀ n, (step H (after H v ops) (.typeof .reactivity n)).2 =
      .val (.str (if n ∈ ["SvelteMap", "SvelteSet", "SvelteDate", "SvelteURL", "SvelteURLSearchParams", "MediaQuery", "createSubscriber"]
        then "function" else "undefined")) := by
  refine ⟨⟨_, rfl, ?_, ?_⟩, fun n => ?_⟩
  · simp [moduleEnv, akeys]
  · intro n; simp only [moduleEnv, akeys, List.map, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with h | h | h | h | h | h | h <;> simp [h])
  · simp only [step]
    by_cases h : n ∈ ["SvelteMap", "SvelteSet", "SvelteDate", "SvelteURL", "SvelteURLSearchParams", "MediaQuery", "createSubscriber"]
    · simp only [h, ite_true]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h <;> subst h <;> simp [moduleEnv, alookup]
    · simp only [h, ite_false]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      simp [moduleEnv, alookup, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7]

/-- The ten names of the table of sec-svelte-reactivity-window-exports. -/
def windowNames : List String :=
  ["scrollX", "scrollY", "innerWidth", "innerHeight", "outerWidth", "outerHeight", "screenLeft", "screenTop", "online",
   "devicePixelRatio"]

/-- lib.window.exports: in both environments and at any moment, the export names of
    `svelte/reactivity/window` are exactly the ten of the table, without repetition; a name denotes an
    object with a property `current` exactly when it is one of them, and otherwise there is no
    binding. -/
theorem window_exports (H : Host U) (v : Variant) (ops : List Op) :
    (∃ l, (step H (after H v ops) (.names .window)).2 = .names l ∧ l.Nodup ∧ ∀ n, n ∈ l ↔ n ∈ windowNames) ∧
    ∀ n, (step H (after H v ops) (.current .window n)).2 = .val (.bool (decide (n ∈ windowNames))) ∧
      (step H (after H v ops) (.typeof .window n)).2 = .val (.str (if n ∈ windowNames then "object" else "undefined")) := by
  refine ⟨⟨_, rfl, ?_, fun n => Iff.rfl⟩, fun n => ?_⟩
  · simp [moduleEnv, akeys]
  · simp only [step]
    by_cases h : n ∈ windowNames
    · simp only [h, ite_true, decide_true]
      simp only [windowNames, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [moduleEnv, alookup]
    · simp only [h, ite_false, decide_false]
      simp only [windowNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
      simp [moduleEnv, alookup, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7,
        Ne.symm h8, Ne.symm h9, Ne.symm h10]

/-- lib.store.exports: in both variants and at any moment, the export names of `svelte/store` are the
    seven names of sec-svelte-store, without repetition, and a name denotes a function exactly when it
    is one of them. -/
theorem store_exports (H : Host U) (v : Variant) (ops : List Op) :
    (∃ l, (step H (after H v ops) (.names .store)).2 = .names l ∧ l.Nodup ∧
      ∀ n, n ∈ l ↔ n ∈ ["writable", "readable", "derived", "readonly", "get", "toStore", "fromStore"]) ∧
    ∀ n, (step H (after H v ops) (.typeof .store n)).2 =
      .val (.str (if n ∈ ["writable", "readable", "derived", "readonly", "get", "toStore", "fromStore"]
        then "function" else "undefined")) := by
  refine ⟨⟨_, rfl, ?_, ?_⟩, fun n => ?_⟩
  · simp [moduleEnv, akeys]
  · intro n; simp only [moduleEnv, akeys, List.map, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with h | h | h | h | h | h | h <;> simp [h])
  · simp only [step]
    by_cases h : n ∈ ["writable", "readable", "derived", "readonly", "get", "toStore", "fromStore"]
    · simp only [h, ite_true]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h <;> subst h <;> simp [moduleEnv, alookup]
    · simp only [h, ite_false]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      simp [moduleEnv, alookup, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7]

theorem sideOf_client {w : World U} (h : w.v = .client) (s : Side) (c : Cls) : sideOf w s c = s := by
  cases s <;> cases c <;> simp [sideOf, h, moduleEnv, alookup, Cls.exportName]

theorem sideOf_server {w : World U} (h : w.v = .server) (s : Side) (c : Cls) : sideOf w s c = .builtin := by
  cases s <;> cases c <;> simp [sideOf, h, moduleEnv, alookup, Cls.exportName]

/-! ### Prototype chains -/

/-- The bound of `P.chain` cuts no chain: the last object of a chain has no prototype, and the
    prototype of every other one is its successor. -/
theorem chain_complete (p : P) :
    (∃ q, p.chain.getLast? = some q ∧ q.link = none) ∧
    ∀ (n : Nat) q r, p.chain[n]? = some q → p.chain[n + 1]? = some r → q.link = some r := by
  constructor
  · cases p with
    | proto s c => cases s <;> exact ⟨.object, rfl, rfl⟩
    | _ => exact ⟨.object, rfl, rfl⟩
  · intro n q r
    cases p with
    | proto s c =>
      cases s <;> rcases n with _ | _ | _ | n <;> simp [P.chain, P.chainN, P.link] <;>
        (intro h1 h2; subst h1; subst h2; rfl)
    | _ =>
      rcases n with _ | _ | _ | n <;> simp [P.chain, P.chainN, P.link] <;> (intro h1 h2; subst h1; subst h2; rfl)

/-- The prototypes on the chain of an instance of the class (s, c): that of the class, that of the
    built-in class, and %Object.prototype%. -/
theorem mem_chain (s s' : Side) (c c' : Cls) :
    P.proto s' c' ∈ (P.proto s c).chain ↔ c' = c ∧ (s' = .svelte → s = .svelte) := by
  cases s <;> cases s' <;> simp [P.chain, P.chainN, P.link]

theorem lookup_builtin (H : Host U) (w : World U) (c : Cls) (k : PKey) :
    lookup H w (.proto .builtin c) k = (alookup (H.own c) k).map (HPrp.toPrp c) := by
  simp only [lookup, P.chain, P.chainN, P.link, List.findSome?]
  simp only [ownProp]
  cases (alookup (H.own c) k).map (HPrp.toPrp c) <;> rfl

theorem lookup_svelte (H : Host U) (w : World U) (c : Cls) (k : PKey) :
    lookup H w (.proto .svelte c) k =
      (alookup (w.sown c) k).or ((alookup (H.own c) k).map (HPrp.toPrp c)) := by
  simp only [lookup, P.chain, P.chainN, P.link, List.findSome?]
  simp only [ownProp]
  cases alookup (w.sown c) k with
  | some p => rfl
  | none => cases (alookup (H.own c) k).map (HPrp.toPrp c) <;> rfl

/-! ### Construction -/

theorem getElem?_push {α : Type} (l : List α) (x : α) : (l ++ [x])[l.length]? = some x := by simp

/-- `new C(init)` gives an object with the prototype and the internal slots of C, or throws a
    TypeError (only for a URL that cannot be parsed). The `searchParams` object of a new `SvelteURL` is
    an instance of `SvelteURLSearchParams`. -/
theorem construct_inst (H : Host U) (w : World U) (hc : w.uh.constructing = none) (s : Side) (init : Init) :
    ((construct H w s init).2 = .typeError ∧ (construct H w s init).1 = w ∧ ∃ str, init = .url str) ∨
    ((construct H w s init).2 = .val (.ref w.objs.length) ∧ Inst (construct H w s init).1 w.objs.length s init.cls ∧
      (s = .svelte → init.cls = .url → Inst (construct H w s init).1 (w.objs.length + 1) .svelte .params)) := by
  have inst_of : ∀ (w' : World U) (o : Obj) (c : Cls), w'.objs[w.objs.length]? = some o → o.proto = .proto s c →
      bodyTag w'.uh o.body = some (s, c) → Inst w' w.objs.length s c := fun w' o c a b d => ⟨o, a, b, d⟩
  cases init with
  | map l =>
    right
    refine ⟨rfl, inst_of _ _ _ (getElem?_push _ _) rfl ?_, fun _ h => by simp [Init.cls] at h⟩
    cases s <;> rfl
  | set l =>
    right
    refine ⟨rfl, ?_, fun _ h => by simp [Init.cls] at h⟩
    cases s with
    | builtin => exact inst_of _ _ _ (getElem?_push _ _) rfl rfl
    | svelte => exact Inst.prim (H := H) (.install _ .set) (inst_of (w.push _) _ _ (getElem?_push _ _) rfl rfl)
  | date l =>
    right
    refine ⟨rfl, ?_, fun _ h => by simp [Init.cls] at h⟩
    cases s with
    | builtin => exact inst_of _ _ _ (getElem?_push _ _) rfl rfl
    | svelte => exact Inst.prim (H := H) (.install _ .date) (inst_of (w.push _) _ _ (getElem?_push _ _) rfl rfl)
  | params L =>
    right
    refine ⟨rfl, ?_, fun _ h => by simp [Init.cls] at h⟩
    cases s with
    | builtin =>
      refine inst_of _ _ _ (getElem?_push _ _) rfl ?_
      simp [construct, World.push, bodyTag, utag, ELIntURL.hstep, Init.cls]
    | svelte =>
      refine inst_of _ _ _ (getElem?_push _ _) rfl ?_
      simp [construct, World.push, bodyTag, utag, ELIntURL.hstep, ELIntURL.newParamsCore, hc, Init.cls]
  | url str =>
    cases s with
    | builtin =>
      have e : ELIntURL.hstep H.url H.parser H.u0 w.uh (.newBuiltin (.str str) none) = (w.uh, .typeError) ∨
          ∃ u, ELIntURL.hstep H.url H.parser H.u0 w.uh (.newBuiltin (.str str) none) =
            ({ w.uh with objs := w.uh.objs ++ [.url u] }, .ok) := by
        simp only [ELIntURL.hstep]
        split
        · exact Or.inl rfl
        · exact Or.inr ⟨_, rfl⟩
      rcases e with e | ⟨u, e⟩
      · left; simp [construct, e]
      · right
        simp only [construct, e]
        refine ⟨by simp, ?_, fun h => by simp at h⟩
        refine inst_of _ ⟨.proto .builtin .url, .uref w.uh.objs.length⟩ _ ?_ rfl ?_
        · simp [World.push, Init.cls]
        · simp [World.push, bodyTag, utag, Init.cls]
    | svelte =>
      have e : ELIntURL.hstep H.url H.parser H.u0 w.uh (.newURL (.str str) none) = (w.uh, .typeError) ∨
          ∃ σ, ELIntURL.hstep H.url H.parser H.u0 w.uh (.newURL (.str str) none) =
            ({ objs := (w.uh.objs ++ [.surl σ]) ++ [.params w.uh.objs.length], constructing := none }, .ok) := by
        simp only [ELIntURL.hstep, ELIntURL.newURL]
        split
        · exact Or.inl rfl
        · split
          · exact Or.inl rfl
          · right
            simp only [ELIntURL.newParamsCore, ELIntURL.modify_last]
            exact ⟨_, rfl⟩
      rcases e with e | ⟨σ, e⟩
      · left; simp [construct, e]
      · right
        simp only [construct, e]
        refine ⟨by simp, ?_, fun _ _ => ?_⟩
        · refine inst_of _ ⟨.proto .svelte .url, .uref w.uh.objs.length⟩ _ ?_ rfl ?_
          · simp [World.push, Init.cls]
          · simp [World.push, bodyTag, utag, Init.cls]
        · refine ⟨⟨.proto .svelte .params, .uref (w.uh.objs.length + 1)⟩, ?_, rfl, ?_⟩
          · simp [World.push]
          · simp [World.push, bodyTag, utag]

/-- The state after a program that creates an object and goes on. -/
theorem after_new (H : Host U) (v : Variant) (ops ops' : List Op) (s : Side) (init : Init) :
    Prim H (construct H (after H v ops) (sideOf (after H v ops) s init.cls) init).1
      (after H v (ops ++ .new s init :: ops')) := by
  unfold after
  rw [run_append]
  exact run_prim H ops' _

/-- An object that a program creates is an instance of its class at every later moment. -/
theorem new_inst (H : Host U) (v : Variant) (ops ops' : List Op) (s : Side) (init : Init) (i : Nat)
    (h : (step H (after H v ops) (.new s init)).2 = .val (.ref i)) :
    Inst (after H v (ops ++ .new s init :: ops')) i (sideOf (after H v ops) s init.cls) init.cls := by
  have hw := after_ok H v ops
  rcases construct_inst H (after H v ops) hw.2.1 (sideOf (after H v ops) s init.cls) init with ⟨e, _⟩ | ⟨e, hi, _⟩
  · simp only [step] at h; rw [e] at h; cases h
  · simp only [step] at h; rw [e] at h; cases h
    exact hi.prim (after_new H v ops ops' s init)

/-! ### instanceof -/

theorem Inst.instanceOf {w : World U} {i : Nat} {s : Side} {c : Cls} (h : Inst w i s c) (s' : Side) (c' : Cls) :
    instanceOf w i s' c' = decide (c' = c ∧ (s' = .svelte → s = .svelte)) := by
  obtain ⟨o, h1, h2, _⟩ := h
  simp only [Pkg20StdlibReactivity01.instanceOf, h1, h2, mem_chain]

/-- lib.reactivity.builtins.subclass (`instanceof`): an object that a program of the client variant
    creates with a class of `svelte/reactivity` is, at every later moment, `instanceof` exactly the
    corresponding built-in constructor and the class itself, among the five built-in ones and the five
    of the module. -/
theorem subclass_instanceof (H : Host U) (ops ops' : List Op) (init : Init) (i : Nat)
    (h : (step H (after H .client ops) (.new .svelte init)).2 = .val (.ref i)) (s : Side) (c : Cls) :
    (step H (after H .client (ops ++ .new .svelte init :: ops')) (.instanceof i s c)).2 =
      .val (.bool (decide (c = init.cls))) := by
  have hi := new_inst H .client ops ops' .svelte init i h
  rw [sideOf_client (after_ok H .client ops).1] at hi
  simp only [step, hi.instanceOf]
  simp

/-- lib.reactivity.builtins.subclass, for the `searchParams` object of a `SvelteURL`
    (lib.reactivity.url.search-params-identity): it is `instanceof URLSearchParams` and
    `SvelteURLSearchParams`. -/
theorem subclass_instanceof_searchParams (H : Host U) (ops ops' : List Op) (str : String) (i : Nat)
    (h : (step H (after H .client ops) (.new .svelte (.url str))).2 = .val (.ref i)) :
    let w := after H .client (ops ++ .new .svelte (.url str) :: ops')
    (step H w (.get i (.str "searchParams"))).2 = .val (.ref (i + 1)) ∧
      ∀ s c, (step H w (.instanceof (i + 1) s c)).2 = .val (.bool (decide (c = .params))) := by
  intro w
  have hw := after_ok H .client ops
  have hv := sideOf_client hw.1 .svelte .url
  have hi := new_inst H .client ops ops' .svelte (.url str) i h
  have hw' := after_ok H .client (ops ++ .new .svelte (.url str) :: ops')
  rcases construct_inst H (after H .client ops) hw.2.1 (sideOf (after H .client ops) .svelte .url) (.url str) with
    ⟨e, _⟩ | ⟨e, _, h2⟩
  · simp only [step, Init.cls] at h; rw [e] at h; cases h
  · simp only [step, Init.cls] at h; rw [e] at h; cases h
    have h2 := (h2 hv rfl).prim (after_new H .client ops ops' .svelte (.url str))
    refine ⟨?_, fun s c => ?_⟩
    · obtain ⟨o, h1, h3, h4⟩ := hi
      rw [show (Init.url str).cls = .url from rfl, hv] at h3 h4
      have hl : lookup H w o.proto (.str "searchParams") = some (.acc (.ovr .url (.str "searchParams")) none) := by
        rw [h3, lookup_svelte, hw'.2.2.1 .url (by decide) (by decide)]; rfl
      have hu : ∃ σ, (urefOf w (after H .client ops).objs.length).bind (w.uh.objs[·]?) = some (.surl σ) := by
        simp only [urefOf, bodyOf, w, h1, Option.map_some]
        revert h4
        cases o.body with
        | uref j =>
          simp only [bodyTag, utag, Option.bind_some]
          split <;> simp_all
          split <;> simp_all
        | map r s => cases s <;> simp [bodyTag]
        | set r s => cases s <;> simp [bodyTag]
        | date r s => cases s <;> simp [bodyTag]
        | iter => simp [bodyTag]
        | plain => simp [bodyTag]
      obtain ⟨σ, hu⟩ := hu
      have h1' : w.objs[(after H .client ops).objs.length]? = some o := h1
      simp only [step, getW, h1', hl]
      simp only [depth, call, show UrlM.of (.str "searchParams") = some .searchParams from rfl, hu]
    · have h2' := h2.instanceOf (sideOf w s c) c
      simp only [step]; exact congrArg _ (congrArg _ (h2'.trans (by simp)))

/-! ### The installed methods -/

/-- lib.reactivity.set.methods-installed: whatever the own properties of the host's
    `Set.prototype` are, after a `SvelteSet` has been constructed in the client variant and at every
    later moment, `SvelteSet.prototype` has the eight own properties, and their values are functions
    that are no property of `Set.prototype`; `own` is what a program observes. -/
theorem set_methods_installed (H : Host U) (ops ops' : List Op) (l : List Val) (n : String)
    (hn : n ∈ ["forEach", "isDisjointFrom", "isSubsetOf", "isSupersetOf", "difference", "intersection",
      "symmetricDifference", "union"]) :
    let w := after H .client (ops ++ .new .svelte (.set l) :: ops')
    (∃ f, ownProp H w (.proto .svelte .set) (.str n) = some (.fn f) ∧
      ∀ k p, ownProp H w (.proto .builtin .set) k = some p → p ≠ .fn f) ∧
    (step H w (.own .set (.str n))).2 = .own true false := by
  intro w
  have hw : (after H .client ops).v = .client := (after_ok H .client ops).1
  have hw' := after_ok H .client (ops ++ .new .svelte (.set l) :: ops')
  have hin : w.inited .set = true := by
    refine (after_new H .client ops ops' .svelte (.set l)).installed.2 _ ?_
    rw [sideOf_client hw]
    exact install_inited H .set _ (Or.inl rfl)
  have hs : w.sown .set = installSet (classBody .set) := by
    have := hw'.2.2.2.1
    rw [show (after H Variant.client (ops ++ Op.new Side.svelte (Init.set l) :: ops')) = w from rfl, hin] at this
    exact this
  have hp : ownProp H w (.proto .svelte .set) (.str n) = some (.fn (.ovr .set (.str n))) := by
    simp only [ownProp, hs, installSet_lookup]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h | h | h | h | h | h | h | h <;> subst h <;> rfl
  have hne : ∀ k p, ownProp H w (.proto .builtin .set) k = some p → p ≠ .fn (.ovr .set (.str n)) := by
    intro k p hk
    simp only [ownProp, Option.map_eq_some_iff] at hk
    obtain ⟨q, _, rfl⟩ := hk
    cases q <;> simp [HPrp.toPrp]
  refine ⟨⟨_, hp, hne⟩, ?_⟩
  simp only [step, sideOf_client hw'.1, w] at hp hne ⊢
  rw [hp]
  simp only [Option.isSome_some]
  congr 1
  rw [beq_eq_false_iff_ne]
  exact fun e => hne _ _ e.symm rfl

/-- The own property names of the host's `Date.prototype` that the first construction overrides
    (sec-sveltedate-reading). -/
def IsDateMethod (n : String) : Prop := isReading n = true ∨ isWriting n = true

/-- lib.reactivity.date.methods-installed: whatever the own properties of the host's
    `Date.prototype` are, after a `SvelteDate` has been constructed in the client variant and at every
    later moment, `SvelteDate.prototype` has an own property for each of them whose name starts with
    "get", "to" or "set" or is "valueOf"; its value is a function that is no property of
    `Date.prototype`. -/
theorem date_methods_installed (H : Host U) (ops ops' : List Op) (args : List Val) (n : String) (p0 : HPrp)
    (hp0 : alookup (H.own .date) (.str n) = some p0)
    (hn : n.startsWith "get" ∨ n.startsWith "to" ∨ n = "valueOf" ∨ n.startsWith "set") :
    let w := after H .client (ops ++ .new .svelte (.date args) :: ops')
    (∃ f, ownProp H w (.proto .svelte .date) (.str n) = some (.fn f) ∧
      ∀ k p, ownProp H w (.proto .builtin .date) k = some p → p ≠ .fn f) ∧
    (step H w (.own .date (.str n))).2 = .own true false := by
  intro w
  have hw : (after H .client ops).v = .client := (after_ok H .client ops).1
  have hw' := after_ok H .client (ops ++ .new .svelte (.date args) :: ops')
  have hin : w.inited .date = true := by
    refine (after_new H .client ops ops' .svelte (.date args)).installed.2 _ ?_
    rw [sideOf_client hw]
    exact install_inited H .date _ (Or.inr rfl)
  have hs : w.sown .date = (akeys (H.own .date)).foldl installDate1 (classBody .date) := by
    have := hw'.2.2.2.2
    rw [show (after H Variant.client (ops ++ Op.new Side.svelte (Init.date args) :: ops')) = w from rfl, hin] at this
    exact this
  have hm : (isReading n || isWriting n) = true := by
    simp only [isReading, isWriting, Bool.or_eq_true, beq_iff_eq]
    rcases hn with h | h | h | h <;> simp [h]
  have hp : ownProp H w (.proto .svelte .date) (.str n) = some (.fn (.ovr .date (.str n))) := by
    simp only [ownProp, hs, installDate_lookup, mem_akeys_of_alookup hp0, hm, and_self, ite_true]
  have hne : ∀ k p, ownProp H w (.proto .builtin .date) k = some p → p ≠ .fn (.ovr .date (.str n)) := by
    intro k p hk
    simp only [ownProp, Option.map_eq_some_iff] at hk
    obtain ⟨q, _, rfl⟩ := hk
    cases q <;> simp [HPrp.toPrp]
  refine ⟨⟨_, hp, hne⟩, ?_⟩
  simp only [step, sideOf_client hw'.1, w] at hp hne ⊢
  rw [hp]
  simp only [Option.isSome_some]
  congr 1
  rw [beq_eq_false_iff_ne]
  exact fun e => hne _ _ e.symm rfl

theorem constructor_not_method : (isReading "constructor" || isWriting "constructor") = false := by
  simp [isReading, isWriting]

/-- `SvelteDate.prototype` has no own `@@toPrimitive`, and its `constructor` is `SvelteDate`, in every
    state. -/
theorem date_sown (H : Host U) (w : World U) (h : Installed H w) :
    alookup (w.sown .date) (.str "constructor") = some (.fn (.ctor .svelte .date)) ∧
    alookup (w.sown .date) .toPrimitive = none := by
  rw [h.2.2]
  split
  · rw [installDate_lookup, installDate_lookup]
    simp [constructor_not_method]
    simp [classBody, alookup]
  · simp [classBody, alookup]

/-- lib.reactivity.date.other-properties, client variant: at any moment of any program,
    `SvelteDate.prototype.constructor` is `SvelteDate`; for an instance, `date.constructor` is
    `SvelteDate`; and `date[@@toPrimitive]` (as `SvelteDate.prototype[@@toPrimitive]`) is the property
    of the host's `Date.prototype`, whatever the other properties of the host's `Date.prototype` are. -/
theorem date_other_properties (H : Host U) (ops ops' : List Op) (args : List Val) (i : Nat)
    (h : (step H (after H .client ops) (.new .svelte (.date args))).2 = .val (.ref i)) (n : PKey)
    (hp : alookup (H.own .date) .toPrimitive = some (.method n)) :
    let w := after H .client (ops ++ .new .svelte (.date args) :: ops')
    ownProp H w (.proto .svelte .date) (.str "constructor") = some (.fn (.ctor .svelte .date)) ∧
    (step H w (.get i (.str "constructor"))).2 = .func (.ctor .svelte .date) ∧
    lookup H w (.proto .svelte .date) .toPrimitive = lookup H w (.proto .builtin .date) .toPrimitive ∧
    (step H w (.get i .toPrimitive)).2 = .func (.host .date n) := by
  intro w
  have hw := after_ok H .client (ops ++ .new .svelte (.date args) :: ops')
  obtain ⟨h1, h2⟩ := date_sown H w hw.2.2
  obtain ⟨o, e1, e2, _⟩ := new_inst H .client ops ops' .svelte (.date args) i h
  rw [sideOf_client (after_ok H .client ops).1] at e2
  have e1' : w.objs[i]? = some o := e1
  have l1 : lookup H w (.proto .svelte .date) (.str "constructor") = some (.fn (.ctor .svelte .date)) := by
    rw [lookup_svelte, h1]; rfl
  have l2 : lookup H w (.proto .svelte .date) .toPrimitive = some (.fn (.host .date n)) := by
    rw [lookup_svelte, h2, hp]; rfl
  refine ⟨h1, ?_, ?_, ?_⟩
  · simp only [step, getW, e1', e2, Init.cls, l1]
  · rw [l2, lookup_builtin, hp]; rfl
  · simp only [step, getW, e1', e2, Init.cls, l2]

/-- lib.reactivity.date.other-properties, server variant: on a host whose `Date.prototype.constructor` is
    `Date`, the `constructor` of an instance is the class that the module exports, and its
    `@@toPrimitive` is that of `Date.prototype`. -/
theorem date_other_properties_server (H : Host U) (ops ops' : List Op) (args : List Val) (i : Nat)
    (h : (step H (after H .server ops) (.new .svelte (.date args))).2 = .val (.ref i)) (n : PKey)
    (hc : alookup (H.own .date) (.str "constructor") = some .constructor)
    (hp : alookup (H.own .date) .toPrimitive = some (.method n)) :
    let w := after H .server (ops ++ .new .svelte (.date args) :: ops')
    (step H w (.get i (.str "constructor"))).2 = .func (.ctor (sideOf w .svelte .date) .date) ∧
    (step H w (.get i .toPrimitive)).2 = .func (.host .date n) := by
  intro w
  have hw := after_ok H .server (ops ++ .new .svelte (.date args) :: ops')
  obtain ⟨o, e1, e2, _⟩ := new_inst H .server ops ops' .svelte (.date args) i h
  rw [sideOf_server (after_ok H .server ops).1] at e2
  have e1' : w.objs[i]? = some o := e1
  constructor
  · simp only [step, getW, e1', e2, Init.cls, lookup_builtin, hc, sideOf_server hw.1, w]; rfl
  · simp only [step, getW, e1', e2, Init.cls, lookup_builtin, hp]; rfl

/-! ### Brand checks -/

/-- The functions of a class of `svelte/reactivity` whose first step after the this value is
    RequireInternalSlot (sec-reactive-builtins-brand): all but those that only invoke other methods of
    the this value. `getOrInsertComputed` performs it when the key is absent (`brand_computed`). -/
def checks : Cls → PKey → Bool
  | .map, k => match MapM.of k with
    | some .iterator | some .getOrInsert | some .getOrInsertComputed | none => false
    | _ => true
  | .set, k => match SetM.of k with
    | some .iterator | some .keys | none => false
    | _ => true
  | .date, _ => true
  | .url, k => match UrlM.of k with
    | some .toString | some .toJSON | none => false
    | _ => true
  | .params, k => match ParM.of k with
    | some .iterator | none => false
    | _ => true

/-- The object `i` has the internal slots of the class `c` of `svelte/reactivity`. -/
def HasSlots (w : World U) (i : Nat) (c : Cls) : Prop := ∃ b, bodyOf w i = some b ∧ bodyTag w.uh b = some (.svelte, c)

/-- lib.reactivity.builtins.brand, for one call: an overriding method or accessor that refers to an
    internal slot of its class, called with an object without that slot, throws a TypeError and
    changes nothing. -/
theorem brand_call (H : Host U) (n : Nat) (w : World U) (c : Cls) (k : PKey) (i : Nat) (args : List Val)
    (hk : checks c k = true) (hi : ¬ HasSlots w i c) : call H (n + 1) w (.ovr c k) i args = (w, .typeError) := by
  have hb : ∀ b, bodyOf w i = some b → bodyTag w.uh b ≠ some (.svelte, c) := fun b h1 h2 => hi ⟨b, h1, h2⟩
  cases c with
  | map =>
    simp only [checks] at hk
    simp only [call]
    split <;> simp_all
    split
    · rename_i e; exact absurd rfl (hb _ e)
    · rfl
  | set =>
    simp only [checks] at hk
    simp only [call]
    split <;> simp_all
    split
    · rename_i e; exact absurd rfl (hb _ e)
    · rfl
  | date =>
    simp only [call]
    split
    · rename_i e; exact absurd rfl (hb _ e)
    · rfl
  | url =>
    simp only [checks] at hk
    simp only [call]
    split <;> simp_all
    split
    · rename_i e
      exfalso
      cases hu : urefOf w i with
      | none => simp [hu] at e
      | some j =>
        have hbo : bodyOf w i = some (.uref j) := by
          unfold urefOf at hu; split at hu <;> simp_all
        rw [hu] at e
        refine hb _ hbo ?_
        simp only [Option.bind_some] at e
        simp [bodyTag, utag, e]
    · rfl
  | params =>
    simp only [checks] at hk
    simp only [call]
    split <;> simp_all
    split
    · rfl
    · rename_i j hu
      have hbo : bodyOf w i = some (.uref j) := by
        unfold urefOf at hu; split at hu <;> simp_all
      split
      · rfl
      · rename_i hx hc
        exfalso
        refine hb _ hbo ?_
        simp only [bodyOf, Option.map_eq_some_iff] at hbo
        obtain ⟨⟨pr, b⟩, ho, hbe⟩ := hbo
        subst hbe
        simp only [contents, ho, ucontents] at hx
        simp only [bodyTag, utag]
        split at hx <;> simp_all
        split at hx <;> simp_all
      · rfl

/-- The same for the setters (sec-svelteurl-setters). -/
theorem brand_setter (H : Host U) (n : Nat) (w : World U) (k : PKey) (i : Nat) (args : List Val)
    (hi : ¬ HasSlots w i .url) : call H (n + 1) w (.ovrSet .url k) i args = (w, .typeError) := by
  simp only [call]
  split
  · rename_i j s hu _
    have hbo : bodyOf w i = some (.uref j) := by
      unfold urefOf at hu; split at hu <;> simp_all
    have : (ELIntURL.hstep H.url H.parser H.u0 w.uh (.set j s (arg args 0).toStr)).2 = .typeError := by
      simp only [ELIntURL.hstep]
      split
      · rename_i e
        exact absurd ⟨_, hbo, by simp [bodyTag, utag, e]⟩ hi
      · rfl
    simp [this]
  · rfl

/-- `getOrInsertComputed` on a map without [[KeySources]] whose key is absent throws a TypeError
    (sec-sveltemap-getorinsertcomputed step 3.a), and changes nothing. -/
theorem brand_computed (H : Host U) (n : Nat) (w : World U) (i : Nat) (args : List Val) (raw : SSet.Ext.SD (Val × Val))
    (hb : bodyOf w i = some (.map raw none)) (hk : arg args 0 ∉ akeys (SSet.Ext.compact raw)) :
    call H (n + 1) w (.ovr .map (.str "getOrInsertComputed")) i args = (w, .typeError) := by
  simp only [call, show MapM.of (.str "getOrInsertComputed") = some .getOrInsertComputed from rfl, hb, hk]
  split <;> simp

theorem Inst.not_slots {w : World U} {i : Nat} {c c' : Cls} (h : Inst w i .builtin c) : ¬ HasSlots w i c' := by
  rintro ⟨b, h1, h2⟩
  obtain ⟨o, e1, _, e3⟩ := h
  simp only [bodyOf, e1, Option.map_some, Option.some.injEq] at h1
  subst h1
  rw [e3] at h2; simp at h2

/-- Every own property of the prototypes of the classes of `svelte/reactivity` but `constructor` is an
    override with that key: a function, or an accessor with this getter (and this setter). -/
theorem sown_override (H : Host U) (w : World U) (h : Installed H w) (c : Cls) (k : PKey) (p : Prp)
    (hp : alookup (w.sown c) k = some p) :
    (k = .str "constructor" ∧ p = .fn (.ctor .svelte c)) ∨ p = .fn (.ovr c k) ∨
      ∃ s, p = .acc (.ovr c k) s ∧ (s = none ∨ s = some (.ovrSet c k)) := by
  have body : ∀ c k p, alookup (classBody c) k = some p →
      (k = .str "constructor" ∧ p = .fn (.ctor .svelte c)) ∨ p = .fn (.ovr c k) ∨
      ∃ s, p = .acc (.ovr c k) s ∧ (s = none ∨ s = some (.ovrSet c k)) := by
    intro c k p hp
    have hm := alookup_mem hp
    cases c with
    | date => simp only [classBody, List.mem_singleton, Prod.mk.injEq] at hm; exact Or.inl hm
    | url =>
      simp only [classBody, List.mem_cons, Prod.mk.injEq, List.mem_map] at hm
      rcases hm with hm | ⟨m, _, rfl, rfl⟩
      · exact Or.inl hm
      · split
        · exact Or.inr (Or.inl rfl)
        · refine Or.inr (Or.inr ⟨_, rfl, ?_⟩)
          cases m.setter <;> simp
    | _ =>
      simp only [classBody, List.mem_cons, Prod.mk.injEq, List.mem_map] at hm
      rcases hm with hm | ⟨m, _, rfl, rfl⟩
      · exact Or.inl hm
      · split
        · exact Or.inr (Or.inr ⟨_, rfl, Or.inl rfl⟩)
        · exact Or.inr (Or.inl rfl)
  by_cases h1 : c = .set
  · subst h1
    rw [h.2.1] at hp
    split at hp
    · rw [installSet_lookup] at hp
      split at hp
      · rename_i m hf
        have := List.find?_some hf
        simp only [decide_eq_true_eq] at this
        subst this
        cases hp; exact Or.inr (Or.inl rfl)
      · exact body _ _ _ hp
    · exact body _ _ _ hp
  · by_cases h2 : c = .date
    · subst h2
      rw [h.2.2] at hp
      split at hp
      · rw [installDate_lookup] at hp
        split at hp
        · split at hp
          · cases hp; exact Or.inr (Or.inl rfl)
          · exact body _ _ _ hp
        · exact body _ _ _ hp
      · exact body _ _ _ hp
    · rw [h.1 c h1 h2] at hp
      exact body _ _ _ hp

/-- lib.reactivity.builtins.brand: at any moment of any program of the client variant, let `i` be an
    object created with a built-in constructor (or any object without the slots of the class,
    `brand_call`) and `k` an own property of the prototype of a class of `svelte/reactivity` whose
    algorithm refers to an internal slot of the class. Calling it with `i` as the this value (for an
    accessor, its getter) throws a TypeError and changes nothing, and so does its setter. -/
theorem brand (H : Host U) (ops ops' : List Op) (init : Init) (i : Nat)
    (h : (step H (after H .client ops) (.new .builtin init)).2 = .val (.ref i)) (c : Cls) (k : PKey) (args : List Val)
    (hk : checks c k = true) (hne : k ≠ .str "constructor") :
    let w := after H .client (ops ++ .new .builtin init :: ops')
    (ownProp H w (.proto .svelte c) k).isSome →
      step H w (.call .svelte c k i args) = (w, .typeError) ∧ ∀ v, step H w (.callSet .svelte c k i v) = (w, .typeError) := by
  intro w hs
  have hw := after_ok H .client (ops ++ .new .builtin init :: ops')
  have hi := new_inst H .client ops ops' .builtin init i h
  rw [sideOf_client (after_ok H .client ops).1] at hi
  have hv : ∀ s c, sideOf w s c = s := sideOf_client hw.1
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hs
  have hb := fun n args => brand_call H n w c k i args hk hi.not_slots
  simp only [step, hv, hp]
  rcases sown_override H w hw.2.2 c k p hp with ⟨e, _⟩ | rfl | ⟨s, rfl, hs⟩
  · exact absurd e hne
  · exact ⟨hb _ _, fun _ => rfl⟩
  · refine ⟨hb _ _, fun v => ?_⟩
    rcases hs with rfl | rfl
    · rfl
    · by_cases e : c = .url
      · subst e; exact brand_setter H _ w k i _ hi.not_slots
      · exfalso
        -- only SvelteURL has setters
        have hm : (alookup (w.sown c) k) = some (.acc (.ovr c k) (some (.ovrSet c k))) := hp
        have h2 := hw.2.2
        have key : ∀ c, c ≠ Cls.url → ∀ g s, (k, Prp.acc g (some s)) ∉ classBody c := by
          intro c hc g s hmem
          cases c with
          | url => exact hc rfl
          | date => simp [classBody] at hmem
          | _ =>
            simp only [classBody, List.mem_cons, Prod.mk.injEq, List.mem_map, reduceCtorEq, and_false, false_or] at hmem
            obtain ⟨m, _, _, hm⟩ := hmem
            split at hm <;> simp at hm
        by_cases h3 : c = .set
        · subst h3
          rw [h2.2.1] at hm
          split at hm
          · rw [installSet_lookup] at hm
            split at hm
            · simp at hm
            · exact key _ e _ _ (alookup_mem hm)
          · exact key _ e _ _ (alookup_mem hm)
        · by_cases h4 : c = .date
          · subst h4
            rw [h2.2.2] at hm
            split at hm
            · rw [installDate_lookup] at hm
              split at hm
              · split at hm
                · simp at hm
                · exact key _ e _ _ (alookup_mem hm)
              · exact key _ e _ _ (alookup_mem hm)
            · exact key _ e _ _ (alookup_mem hm)
          · rw [h2.1 c h3 h4] at hm
            exact key _ e _ _ (alookup_mem hm)

/-! ### Iterators -/

/-- The kind of the iterator that a method returns (ECMA-262: `Map.prototype[@@iterator]` is `entries`,
    `Set.prototype.keys` and `Set.prototype[@@iterator]` are `values`). -/
def iterKind : Cls → PKey → IKind
  | .map, .str "keys" => .keys
  | .map, .str "values" => .values
  | .map, _ => .entries
  | _, .str "entries" => .entries
  | _, _ => .values

/-- The keys of the four methods of lib.reactivity.builtins.iterators. -/
def iterKeys : List PKey := [.str "keys", .str "values", .str "entries", .iterator]

/-- The function names of ECMA-262 for the iterator methods of `Map.prototype` and `Set.prototype`. -/
def iterName : Cls → PKey → PKey
  | .map, .iterator => .str "entries"
  | .set, .str "keys" => .str "values"
  | .set, .iterator => .str "values"
  | _, k => k

/-- The iterator methods of the built-in prototypes are those of ECMA-262. -/
def IterStd (H : Host U) : Prop :=
  ∀ c, c = .map ∨ c = .set → ∀ k ∈ iterKeys, alookup (H.own c) k = some (.method (iterName c k))

/-- The object that `%Map.prototype.keys%` and the others create (ECMA-262 CreateMapIterator,
    CreateSetIterator) for the this value `i`. -/
def newIter (c : Cls) (i : Nat) (k : PKey) : Obj := ⟨.iter c, .iter c i (iterKind c k) SSet.Ext.It.new⟩

/-- The result of a method that returns a new iterator, as a state and a value. -/
def IterOut (w : World U) (c : Cls) (i : Nat) (k : PKey) (r : World U × Out) : Prop :=
  ∃ w1 : World U, w1.objs.length = w.objs.length ∧ r = (w1.push (newIter c i k), .val (.ref w.objs.length))

theorem setContents_length (w : World U) (i : Nat) (d : Data U) : (setContents w i d).objs.length = w.objs.length := by
  unfold setContents; split <;> simp

theorem callHost_iter (H : Host U) (w : World U) (c : Cls) (i : Nat) (k : PKey) (hc : c = .map ∨ c = .set)
    (hk : k ∈ iterKeys) (d : Data U) (hd : contents w i = some d) (hdc : d.cls = c) (args : List Val) :
    IterOut w c i k (callHost H w c (iterName c k) i args) := by
  refine ⟨setContents w i d, setContents_length .., ?_⟩
  unfold callHost
  simp only [hd]
  have hl := setContents_length w i d
  simp only [iterKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hc with rfl | rfl <;> cases d <;> simp [Data.cls] at hdc <;>
    rcases hk with rfl | rfl | rfl | rfl <;>
    simp [hostData, iterName, MapM.of, SetM.of, ofKey, MapM.all, MapM.key, SetM.body, SetM.lazy, SetM.key, hostMap, hostSet, finish,
      newIter, iterKind, hl]

theorem setBody_length (w : World U) (i : Nat) (b : Body) : (setBody w i b).objs.length = w.objs.length := by
  simp [setBody]

theorem contents_of_inst {w : World U} {i : Nat} {s : Side} {c : Cls} (h : Inst w i s c) :
    ∃ d, contents w i = some d ∧ d.cls = c := by
  obtain ⟨⟨p, b⟩, h1, _, h3⟩ := h
  simp only [contents, h1]
  simp only at h3
  cases b with
  | map r s => cases s <;> simp [bodyTag] at h3 <;> exact ⟨_, rfl, by simp [Data.cls, h3]⟩
  | set r s => cases s <;> simp [bodyTag] at h3 <;> exact ⟨_, rfl, by simp [Data.cls, h3]⟩
  | date r s => cases s <;> simp [bodyTag] at h3 <;> exact ⟨_, rfl, by simp [Data.cls, h3]⟩
  | uref j =>
    simp only [bodyTag, utag] at h3
    simp only [ucontents]
    split at h3 <;> simp_all
    · exact h3.2
    · exact h3.2
    · exact h3.2
    · exact h3.2
    · split at h3 <;> simp_all
      exact h3.2
  | iter => simp [bodyTag] at h3
  | plain => simp [bodyTag] at h3

/-- The own property of the prototype of `SvelteMap` or `SvelteSet` for an iterator method. -/
theorem sown_iter (H : Host U) (w : World U) (h : Installed H w) (c : Cls) (k : PKey) (hc : c = .map ∨ c = .set)
    (hk : k ∈ iterKeys) : lookup H w (.proto .svelte c) k = some (.fn (.ovr c k)) := by
  rw [lookup_svelte]
  simp only [iterKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hc with rfl | rfl
  · rw [h.1 .map (by decide) (by decide)]
    rcases hk with rfl | rfl | rfl | rfl <;> rfl
  · rw [h.2.1]
    split
    · rw [installSet_lookup]
      rcases hk with rfl | rfl | rfl | rfl <;> rfl
    · rcases hk with rfl | rfl | rfl | rfl <;> rfl

theorem methodStep (H : Host U) (w : World U) (i : Nat) (k : PKey) (args : List Val) (o : Obj) (f : Fn)
    (ho : w.objs[i]? = some o) (hl : lookup H w o.proto k = some (.fn f)) (n : Nat) :
    invokeW H (call H n) w i k args = call H n w f i args := by
  simp only [invokeW, ho, hl]

theorem iter_call_client (H : Host U) (w : World U) (hw : Installed H w) (c : Cls) (i : Nat) (k : PKey)
    (hc : c = .map ∨ c = .set) (hk : k ∈ iterKeys) (h : Inst w i .svelte c) (args : List Val) (n : Nat) :
    IterOut w c i k (call H (n + 3) w (.ovr c k) i args) := by
  obtain ⟨o, h1, h2, h3⟩ := h
  have hb : bodyOf w i = some o.body := by simp [bodyOf, h1]
  have hm : ∀ k ∈ iterKeys, ∀ n args, invokeW H (call H n) w i k args = call H n w (.ovr c k) i args := fun k hk n args =>
    methodStep H w i k args o _ h1 (by rw [h2]; exact sown_iter H w hw c k hc hk) n
  simp only [iterKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hc with rfl | rfl
  · have hbo : ∃ raw s, bodyOf w i = some (.map raw (some s)) := by
      rw [hb]; revert h3
      cases o.body with
      | map r s => cases s <;> simp [bodyTag]
      | set r s => cases s <;> simp [bodyTag]
      | date r s => cases s <;> simp [bodyTag]
      | uref j => simp only [bodyTag, utag]; split <;> simp_all; split <;> simp_all
      | iter => simp [bodyTag]
      | plain => simp [bodyTag]
    obtain ⟨raw, s, hbo⟩ := hbo
    have direct : ∀ (m : MapM) (k' : IKind) (n : Nat) (args : List Val), m ≠ .iterator → m ≠ .getOrInsert →
        m ≠ .getOrInsertComputed → (ovrMap m raw s args).2.2 = .iter k' → MapM.of m.key = some m →
        call H (n + 1) w (.ovr .map m.key) i args =
          ((setBody w i (.map (ovrMap m raw s args).1 (some (ovrMap m raw s args).2.1))).push
            ⟨.iter .map, .iter .map i k' SSet.Ext.It.new⟩, .val (.ref w.objs.length)) := by
      intro m k' n args a1 a2 a3 e ho
      simp only [call, ho]
      cases m <;> first | exact absurd rfl a1 | exact absurd rfl a2 | exact absurd rfl a3 | (simp only [hbo, e, finish, setBody_length])
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨_, setBody_length .., direct .keys .keys _ args (by decide) (by decide) (by decide) rfl rfl⟩
    · exact ⟨_, setBody_length .., direct .values .values _ args (by decide) (by decide) (by decide) rfl rfl⟩
    · exact ⟨_, setBody_length .., direct .entries .entries _ args (by decide) (by decide) (by decide) rfl rfl⟩
    · have e : call H (n + 3) w (.ovr .map .iterator) i args = invokeW H (call H (n + 2)) w i (.str "entries") [] := by
        simp only [call, show MapM.of .iterator = some .iterator from rfl]
      rw [e, hm _ (by simp [iterKeys])]
      exact ⟨_, setBody_length .., direct .entries .entries _ [] (by decide) (by decide) (by decide) rfl rfl⟩
  · have hbo : ∃ raw s, bodyOf w i = some (.set raw (some s)) := by
      rw [hb]; revert h3
      cases o.body with
      | map r s => cases s <;> simp [bodyTag]
      | set r s => cases s <;> simp [bodyTag]
      | date r s => cases s <;> simp [bodyTag]
      | uref j => simp only [bodyTag, utag]; split <;> simp_all; split <;> simp_all
      | iter => simp [bodyTag]
      | plain => simp [bodyTag]
    obtain ⟨raw, s, hbo⟩ := hbo
    have direct : ∀ (m : SetM) (k' : IKind) (n : Nat) (args : List Val), m ≠ .iterator → m ≠ .keys →
        (ovrSet H m raw s args (setRec w (arg args 0))).2.2 = .iter k' → SetM.of m.key = some m →
        call H (n + 1) w (.ovr .set m.key) i args =
          ((setBody w i (.set (ovrSet H m raw s args (setRec w (arg args 0))).1
              (some (ovrSet H m raw s args (setRec w (arg args 0))).2.1))).push
            ⟨.iter .set, .iter .set i k' SSet.Ext.It.new⟩, .val (.ref w.objs.length)) := by
      intro m k' n args a1 a2 e ho
      simp only [call, ho]
      cases m <;> first | exact absurd rfl a1 | exact absurd rfl a2 | (simp only [hbo, e, finish, setBody_length])
    have hv := fun n args => direct .values .values n args (by decide) (by decide) rfl rfl
    have hkeys : ∀ n args, call H (n + 2) w (.ovr .set (.str "keys")) i args = call H (n + 1) w (.ovr .set (.str "values")) i [] := by
      intro n args
      exact hm (.str "values") (by simp [iterKeys]) (n + 1) []
    have hit : call H (n + 3) w (.ovr .set .iterator) i args = call H (n + 2) w (.ovr .set (.str "keys")) i [] := by
      exact hm (.str "keys") (by simp [iterKeys]) (n + 2) []
    rcases hk with rfl | rfl | rfl | rfl
    · rw [hkeys]; exact ⟨_, setBody_length .., hv _ _⟩
    · exact ⟨_, setBody_length .., hv _ _⟩
    · exact ⟨_, setBody_length .., direct .entries .entries _ args (by decide) (by decide) rfl rfl⟩
    · rw [hit, hkeys]; exact ⟨_, setBody_length .., hv _ _⟩

theorem iterTag (H : Host U) (c : Cls) (hc : c = .map ∨ c = .set) (w : World U) (i : Nat) (k : PKey) :
    tagOf H w (newIter c i k) = (if c = .map then "[object Map Iterator]" else "[object Set Iterator]") := by
  rcases hc with rfl | rfl <;> rfl

/-- lib.reactivity.builtins.iterators: in both variants, let `i` be a map or a set that a program
    creates with `SvelteMap` or `SvelteSet` (or with the built-in constructor, `s`). At any later
    moment, `keys()`, `values()`, `entries()` and `[@@iterator]()` return a new object `j` that is
    the iterator that the method of `Map.prototype` or `Set.prototype` creates when it is called with
    `i` at that moment: its prototype is %MapIteratorPrototype% or %SetIteratorPrototype%, it iterates `i` with
    the same kind, and it converts to `[object Map Iterator]` or `[object Set Iterator]`. The host's
    iterator methods are those of ECMA-262 (`IterStd`). -/
theorem iterators (H : Host U) (hs : IterStd H) (v : Variant) (ops ops' : List Op) (s : Side) (init : Init) (i : Nat)
    (hc : init.cls = .map ∨ init.cls = .set)
    (h : (step H (after H v ops) (.new s init)).2 = .val (.ref i)) (k : PKey) (hk : k ∈ iterKeys) (args : List Val) :
    let w := after H v (ops ++ .new s init :: ops')
    let r := step H w (.method i k args)
    let r' := step H w (.call .builtin init.cls k i args)
    let j := w.objs.length
    r.2 = .val (.ref j) ∧ r'.2 = .val (.ref j) ∧
    r.1.objs[j]? = some (newIter init.cls i k) ∧ r'.1.objs[j]? = r.1.objs[j]? ∧
    (step H r.1 (.protoOf j)).2 = .proto (.iter init.cls) ∧
    (step H r.1 (.tag j)).2 =
      .val (.str (if init.cls = .map then "[object Map Iterator]" else "[object Set Iterator]")) := by
  intro w r r' j
  have hw := after_ok H v (ops ++ .new s init :: ops')
  have hi : Inst w i (sideOf (after H v ops) s init.cls) init.cls := new_inst H v ops ops' s init i h
  obtain ⟨d, hd, hdc⟩ := contents_of_inst hi
  have hown := hs init.cls hc k hk
  have host : ∀ n args, call H (n + 1) w (.host init.cls (iterName init.cls k)) i args =
      callHost H w init.cls (iterName init.cls k) i args := by
    intro n args
    rcases hc with e | e <;> rw [e] <;> rfl
  have native : IterOut w init.cls i k r' := by
    have : r' = callHost H w init.cls (iterName init.cls k) i args := by
      simp only [r', step, sideOf, ownProp, hown, Option.map_some, HPrp.toPrp]
      exact host 4 args
    rw [this]
    exact callHost_iter H w init.cls i k hc hk d hd hdc args
  have own : IterOut w init.cls i k r := by
    obtain ⟨o, h1, h2, _⟩ := id hi
    cases hsd : sideOf (after H v ops) s init.cls with
    | svelte =>
      rw [hsd] at hi h2
      have : r = call H depth w (.ovr init.cls k) i args :=
        methodStep H w i k args o _ h1 (by rw [h2]; exact sown_iter H w hw.2.2 _ k hc hk) _
      rw [this]
      exact iter_call_client H w hw.2.2 init.cls i k hc hk hi args 2
    | builtin =>
      rw [hsd] at h2
      have : r = callHost H w init.cls (iterName init.cls k) i args := by
        rw [← host 4 args]
        exact methodStep H w i k args o _ h1 (by rw [h2, lookup_builtin, hown]; rfl) _
      rw [this]
      exact callHost_iter H w init.cls i k hc hk d hd hdc args
  obtain ⟨w1, l1, e1⟩ := own
  obtain ⟨w2, l2, e2⟩ := native
  have o1 : r.1.objs[j]? = some (newIter init.cls i k) := by
    rw [e1]; simp only [World.push, j, ← l1]; simp
  have o2 : r'.1.objs[j]? = some (newIter init.cls i k) := by
    rw [e2]; simp only [World.push, j, ← l2]; simp
  refine ⟨by rw [e1], by rw [e2], o1, by rw [o1, o2], ?_, ?_⟩
  · simp only [step, o1]; rfl
  · simp only [step, o1, iterTag H _ hc]

/-! ### The server variant -/

/-- The program that uses the built-in classes instead of those of `svelte/reactivity`. -/
def Op.builtin : Op → Op
  | .new _ init => .new .builtin init
  | .call _ c k i args => .call .builtin c k i args
  | .callSet _ c k i v => .callSet .builtin c k i v
  | .instanceof i _ c => .instanceof i .builtin c
  | o => o

/-- lib.reactivity.variants.server-builtins, for whole programs: in the server variant, a program
    gives the same results and reaches the same state as the program that uses `Map`, `Set`, `Date`,
    `URL` and `URLSearchParams` instead of the classes that the module exports. -/
theorem server_program (H : Host U) (ops : List Op) :
    run H (World.init .server) ops = run H (World.init .server) (ops.map Op.builtin) := by
  have gen : ∀ (ops : List Op) (w : World U), w.v = .server → run H w ops = run H w (ops.map Op.builtin) := by
    intro ops
    induction ops with
    | nil => intros; rfl
    | cons o os ih =>
      intro w hv
      have hs := fun s c => sideOf_server hv s c
      have e : step H w o = step H w o.builtin := by cases o <;> simp only [Op.builtin, step, hs]
      simp only [List.map_cons, run, ← e]
      rw [ih _ ((step_prim H w o).frame.1.trans hv)]
  exact gen ops _ rfl

/-- lib.reactivity.variants.server-builtins, for one object: in the server variant, let `i` be an
    object that a program creates with a class that `svelte/reactivity` exports. At any later moment
    it is `instanceof` exactly the built-in constructor of its class, among the five; its methods and
    accessors are the own properties of the built-in prototype: `o[k](...args)` is the call of the
    built-in method with `o`, `o[k]` of an accessor is the call of its getter, `o[k] = v` that of its
    setter, and a key that is no own property of the built-in prototype has no value (the properties of
    `Object.prototype` are not modelled). -/
theorem server_builtins (H : Host U) (ops ops' : List Op) (init : Init) (i : Nat)
    (h : (step H (after H .server ops) (.new .svelte init)).2 = .val (.ref i)) :
    let w := after H .server (ops ++ .new .svelte init :: ops')
    (∀ c, (step H w (.instanceof i .builtin c)).2 = .val (.bool (decide (c = init.cls)))) ∧
    ∀ k,
      (∀ n, alookup (H.own init.cls) k = some (.method n) →
        ∀ args, step H w (.method i k args) = step H w (.call .builtin init.cls k i args)) ∧
      (∀ n b, alookup (H.own init.cls) k = some (.accessor n b) →
        step H w (.get i k) = step H w (.call .builtin init.cls k i []) ∧
        (b = true → ∀ v, step H w (.set i k v) = step H w (.callSet .builtin init.cls k i v))) ∧
      (alookup (H.own init.cls) k = none → step H w (.get i k) = (w, .val .undef)) := by
  intro w
  have hi : Inst w i (sideOf (after H .server ops) .svelte init.cls) init.cls := new_inst H .server ops ops' .svelte init i h
  rw [sideOf_server (after_ok H .server ops).1] at hi
  have hw : w.v = .server := (after_ok H .server _).1
  refine ⟨fun c => ?_, fun k => ?_⟩
  · simp only [step, sideOf_server hw, hi.instanceOf]; simp
  · obtain ⟨o, h1, h2, _⟩ := hi
    refine ⟨fun n hn args => ?_, fun n b hn => ⟨?_, fun hb v => ?_⟩, fun hn => ?_⟩
    · simp only [step, sideOf, ownProp, hn, invokeW, h1, h2, lookup_builtin, Option.map_some, HPrp.toPrp]
    · simp only [step, sideOf, ownProp, hn, getW, h1, h2, lookup_builtin, Option.map_some, HPrp.toPrp]
    · subst hb
      simp only [step, sideOf, ownProp, hn, h1, h2, lookup_builtin, Option.map_some, HPrp.toPrp, ite_true]
    · simp only [step, getW, h1, h2, lookup_builtin, hn, Option.map_none]

end Pkg20StdlibReactivity01
end SvelteStdlib
