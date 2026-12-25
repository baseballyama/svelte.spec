/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-01: the built-in methods called on an
  instance of a class of `svelte/reactivity` operate on its contents
  (lib.reactivity.builtins.subclass).

  `native_same_as_builtin` is about one call of any built-in method of the five classes: on a
  client instance and on a built-in object with the same contents, it gives the same result and
  leaves the same contents. `subclass_program` is about whole programs over maps, sets and dates: a
  program that uses `SvelteMap`, `SvelteSet` and `SvelteDate` and calls their overriding methods and
  the built-in methods in any order sees, at every call of a built-in method, what the program sees
  that uses `Map`, `Set` and `Date` instead. `url_contents` and `params_contents` say that the
  overriding setters and writing methods of `SvelteURL` and `SvelteURLSearchParams` write the contents
  as the built-in ones do.
-/
import SvelteStdlib.Pkg20StdlibReactivity01Proofs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity01

open SSet.Ext (SD compact It)

variable {U : Type}

/-! ### The contents after a change -/

theorem hostData_cls (H : Host U) (c : Cls) (k : PKey) (args : List Val) (r : Option SetRec) (d : Data U) :
    (d.cls = c → ∃ x, hostData H c k args r d = some x ∧ x.1.cls = d.cls) ∧
    (d.cls ≠ c → hostData H c k args r d = none) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · subst e
    cases d <;> refine ⟨_, by simp only [hostData, Data.cls, ite_true]; rfl, ?_⟩ <;> (try split) <;> rfl
  · cases d <;> simp only [Data.cls] at e <;> simp [hostData, Ne.symm e]

theorem contents_setContents (w : World U) (i : Nat) (d d' : Data U) (h : contents w i = some d) (hc : d'.cls = d.cls) :
    contents (setContents w i d') i = some d' := by
  unfold contents at h
  split at h
  · rename_i p raw s e
    cases h; cases d' <;> simp [Data.cls] at hc
    simp [setContents, e, contents, Body.withData]
  · rename_i p raw s e
    cases h; cases d' <;> simp [Data.cls] at hc
    simp [setContents, e, contents, Body.withData]
  · rename_i p t s e
    cases h; cases d' <;> simp [Data.cls] at hc
    simp [setContents, e, contents, Body.withData]
  · rename_i p j e
    simp only [setContents, e, contents]
    unfold ucontents at h
    split at h
    · rename_i u e2
      cases h; cases d' <;> simp [Data.cls] at hc
      simp [holder, ucontents, e2, HObj.withData]
    · rename_i σ e2
      cases h; cases d' <;> simp [Data.cls] at hc
      simp [holder, ucontents, e2, HObj.withData]
    · rename_i σ e2
      cases h; cases d' <;> simp [Data.cls] at hc
      simp [holder, ucontents, e2, HObj.withData]
    · rename_i L e2
      cases h; cases d' <;> simp [Data.cls] at hc
      simp [holder, ucontents, e2, HObj.withData]
    · rename_i j' e2
      split at h
      · rename_i σ e3
        cases h; cases d' <;> simp [Data.cls] at hc
        have hne : j' ≠ j := by intro e; subst e; rw [e2] at e3; cases e3
        simp [holder, ucontents, e2, e3, HObj.withData, List.getElem?_modify, hne]
      · cases h
    · cases h
  · cases h

theorem contents_push (w : World U) (o : Obj) (i : Nat) (h : i < w.objs.length) : contents (w.push o) i = contents w i := by
  simp only [contents, World.push, List.getElem?_append_left h]

theorem contents_lt {w : World U} {i : Nat} {d : Data U} (h : contents w i = some d) : i < w.objs.length := by
  unfold contents at h
  cases e : w.objs[i]? with
  | none => simp [e] at h
  | some o => exact ELIntURL.getElem?_lt e

/-- The allocations of `finish` do not change the contents of older objects. -/
theorem contents_finish (H : Host U) (w : World U) (c : Cls) (i j : Nat) (o : NOut) (hj : j < w.objs.length) :
    contents (finish H w .builtin c i o).1 j = contents w j := by
  cases o with
  | out => rfl
  | this => rfl
  | iter k => exact contents_push _ _ _ hj
  | newSet l => simp only [finish, construct]; exact contents_push _ _ _ hj

/-- What a call of a built-in method does, for an object with contents of its class: the method is a
    function of the contents (`hostData`), which are then those that it gives. -/
theorem callHost_eq (H : Host U) (w : World U) (c : Cls) (k : PKey) (i : Nat) (args : List Val) (d : Data U)
    (hd : contents w i = some d) (hc : d.cls = c) :
    ∃ x, hostData H c k args (setRec w (arg args 0)) d = some x ∧
      callHost H w c k i args = finish H (setContents w i x.1) .builtin c i x.2 ∧
      contents (callHost H w c k i args).1 i = some x.1 := by
  obtain ⟨x, hx, hxc⟩ := (hostData_cls H c k args (setRec w (arg args 0)) d).1 hc
  have e : callHost H w c k i args = finish H (setContents w i x.1) .builtin c i x.2 := by
    simp only [callHost, hd, hx]
  refine ⟨x, hx, e, ?_⟩
  rw [e, contents_finish]
  · exact contents_setContents w i d x.1 hd hxc
  · rw [setContents_length]; exact contents_lt hd

theorem ownProp_builtin (H : Host U) (w : World U) (c : Cls) (k : PKey) (p : Prp)
    (h : ownProp H w (.proto .builtin c) k = some p) :
    (∃ n, p = .fn (.host c n)) ∨ (∃ n s, p = .acc (.host c n) s) ∨ p = .fn (.ctor .builtin c) ∨ ∃ s, p = .tag s := by
  simp only [ownProp, Option.map_eq_some_iff] at h
  obtain ⟨q, _, rfl⟩ := h
  cases q <;> simp [HPrp.toPrp]

/-- Two results that differ only in that each is the this value of its call. -/
def SameOut (i j : Nat) (a b : Out) : Prop := a = b ∨ (a = .val (.ref i) ∧ b = .val (.ref j))

/-- lib.reactivity.builtins.subclass (the built-in methods called with `Function.prototype.call`), for
    each of the five classes: at any moment of a program of the client variant, let `i` be an instance
    of a class of `svelte/reactivity` and `j` an object with the same contents ([[MapData]],
    [[SetData]], [[DateValue]], the URL record, the list of pairs), for example a built-in one. A built-in method, or the getter of
    an accessor, called on `i` gives the result that it gives on `j` (the same value, or the this value,
    or a new object with the same number: `callHost_eq` gives its slots), and leaves the same contents
    in `i` as in `j`. `Date.prototype[@@toPrimitive]` is excluded: it calls methods of the this
    value by name (lib.reactivity.date.coercion). -/
theorem native_same_as_builtin (H : Host U) (w : World U) (c : Cls) (i j : Nat) (hi : Inst w i .svelte c)
    (hd : contents w i = contents w j) (k : PKey) (args : List Val)
    (hk : ∀ p, ownProp H w (.proto .builtin c) k = some p → p ≠ .fn (.host .date .toPrimitive) ∧ ∀ s, p ≠ .acc (.host .date .toPrimitive) s) :
    let a := step H w (.call .builtin c k i args)
    let b := step H w (.call .builtin c k j args)
    SameOut i j a.2 b.2 ∧ contents a.1 i = contents b.1 j := by
  obtain ⟨d, h1, h2⟩ := contents_of_inst hi
  have h1' := hd ▸ h1
  intro a b
  have main : ∀ n, (Fn.host c n) ≠ .host .date .toPrimitive →
      SameOut i j (call H depth w (.host c n) i args).2 (call H depth w (.host c n) j args).2 ∧
      contents (call H depth w (.host c n) i args).1 i = contents (call H depth w (.host c n) j args).1 j := by
    intro n hn
    have e : ∀ i, call H depth w (.host c n) i args = callHost H w c n i args := by
      intro i
      simp only [depth, call]
      split <;> simp_all
    rw [e, e]
    obtain ⟨x, hx, e1, c1⟩ := callHost_eq H w c n i args d h1 h2
    obtain ⟨y, hy, e2, c2⟩ := callHost_eq H w c n j args d h1' h2
    rw [hx] at hy; cases hy
    refine ⟨?_, by rw [c1, c2]⟩
    rw [e1, e2]
    cases x.2 with
    | out o => exact Or.inl rfl
    | this => exact Or.inr ⟨rfl, rfl⟩
    | iter k => left; simp [finish, setContents_length]
    | newSet l => left; simp [finish, construct, setContents_length]
  simp only [a, b, step, sideOf]
  cases hp : ownProp H w (.proto .builtin c) k with
  | none => exact ⟨Or.inl rfl, hd⟩
  | some p =>
    have hk' := hk p hp
    rcases ownProp_builtin H w c k p hp with ⟨n, rfl⟩ | ⟨n, s, rfl⟩ | rfl | ⟨s, rfl⟩
    · exact main n (fun e => hk'.1 (by rw [e]))
    · exact main n (fun e => hk'.2 s (by rw [e]))
    · exact ⟨Or.inl rfl, hd⟩
    · exact ⟨Or.inl rfl, hd⟩

/-! ### URLs and search params: the overriding methods write the contents as the built-in ones -/

theorem inst_uref {w : World U} {i : Nat} {c : Cls} (h : Inst w i .svelte c) (hc : c = .url ∨ c = .params) :
    ∃ j, urefOf w i = some j ∧ utag w.uh j = some (.svelte, c) ∧ ∃ p, w.objs[i]? = some ⟨p, .uref j⟩ := by
  obtain ⟨⟨p, b⟩, h1, _, h3⟩ := h
  simp only at h3
  have : ∃ j, b = .uref j := by
    revert h3
    cases b with
    | uref j => exact fun _ => ⟨j, rfl⟩
    | map r s => cases s <;> rcases hc with rfl | rfl <;> simp [bodyTag]
    | set r s => cases s <;> rcases hc with rfl | rfl <;> simp [bodyTag]
    | date r s => cases s <;> rcases hc with rfl | rfl <;> simp [bodyTag]
    | iter => simp [bodyTag]
    | plain => simp [bodyTag]
  obtain ⟨j, rfl⟩ := this
  exact ⟨j, by simp [urefOf, bodyOf, h1], h3, p, h1⟩

theorem urlSet_url (O : FullURL.Oracle U) (σ : FullURL.St U) (s : FullURL.Setter) (v : String) :
    (FullURL.urlSet O σ s v).url = O.set σ.url s v := by
  simp only [FullURL.urlSet]
  split
  · rw [FullURL.replaceParams_url]
  · rfl

/-- lib.reactivity.builtins.subclass, `SvelteURL`: an overriding setter leaves the URL record that the
    built-in setter leaves in a built-in `URL` with the same record, so the built-in getters
    called later see it (`native_same_as_builtin`). -/
theorem url_contents (H : Host U) (w : World U) (hv : w.v = .client) (hw : Installed H w) (i : Nat)
    (hi : Inst w i .svelte .url) (m : UrlM) (s : FullURL.Setter) (hm : m.setter = some s) (v : Val) :
    ∃ u, contents w i = some (.url u) ∧
      (step H w (.callSet .svelte .url m.key i v)).2 = .val .undef ∧
      contents (step H w (.callSet .svelte .url m.key i v)).1 i = some (.url (H.url.set u s v.toStr)) ∧
      ∀ j b, contents w j = some (.url u) → alookup (H.own .url) m.key = some (.accessor m.key b) → b = true →
        contents (step H w (.callSet .builtin .url m.key j v)).1 j = some (.url (H.url.set u s v.toStr)) := by
  obtain ⟨j0, h1, h2, p, h3⟩ := inst_uref hi (Or.inl rfl)
  have hσ : ∃ σ, w.uh.objs[j0]? = some (.surl σ) := by
    unfold utag at h2; split at h2 <;> simp_all
    split at h2 <;> simp_all
  obtain ⟨σ, hσ⟩ := hσ
  have hof : (UrlM.of m.key).bind UrlM.setter = some s := by
    cases m with
    | comp c => cases c <;> exact hm
    | _ => first | exact hm | (simp [UrlM.setter] at hm)
  have hown : alookup (w.sown .url) m.key = some (.acc (.ovr .url m.key) (some (.ovrSet .url m.key))) := by
    rw [hw.1 .url (by decide) (by decide)]
    cases m with
    | comp c => cases c <;> rfl
    | _ => first | rfl | (simp [UrlM.setter] at hm)
  refine ⟨σ.url, by simp [contents, h3, ucontents, hσ], ?_, ?_, ?_⟩
  · simp only [step, sideOf_client hv, ownProp, hown, depth, call, h1, hof, ELIntURL.hstep, hσ]
    simp
  · simp only [step, sideOf_client hv, ownProp, hown, depth, call, h1, hof, ELIntURL.hstep, hσ]
    simp [contents, h3, ucontents, ELIntURL.getElem?_lt hσ, urlSet_url, arg]
  · intro j b hj hb e
    subst e
    simp only [step, sideOf, ownProp, hb, Option.map_some, HPrp.toPrp, ite_true, depth, call, hj, hof]
    exact contents_setContents w j _ _ hj rfl

theorem updateURL_list (O : FullURL.Oracle U) (σ : FullURL.St U) : (FullURL.bump O σ).list = σ.list := by
  simp only [FullURL.bump]; exact (FullURL.updateURL_pv_list O σ).2

theorem pStep_list (H : Host U) (σ : FullURL.St U) (p : FullURL.POp) :
    (FullURL.pStep H.url σ p).list = hostParWrite H σ.list p := by
  cases p <;> simp only [FullURL.pStep, hostParWrite]
  · rw [updateURL_list]
  · split
    · rw [updateURL_list]
    · rfl
  · split
    · rw [updateURL_list]
    · rfl
  · rw [updateURL_list]

theorem utag_params {uh : ELIntURL.Heap U} {j : Nat} (h : utag uh j = some (.svelte, .params)) :
    (∃ σ, uh.objs[j]? = some (.sparams σ)) ∨ ∃ j' σ, uh.objs[j]? = some (.params j') ∧ uh.objs[j']? = some (.surl σ) := by
  unfold utag at h
  split at h
  · simp at h
  · simp at h
  · rename_i σ e; exact Or.inl ⟨σ, e⟩
  · simp at h
  · rename_i j' e
    split at h
    · rename_i σ e2; exact Or.inr ⟨j', σ, e, e2⟩
    · simp at h
  · simp at h

/-- lib.reactivity.builtins.subclass, `SvelteURLSearchParams` (standalone, or the `searchParams` of
    a `SvelteURL`): an overriding writing method leaves the list that the built-in method leaves in a
    built-in object with the same list. -/
theorem params_contents (H : Host U) (w : World U) (hw : Installed H w) (i : Nat)
    (hi : Inst w i .svelte .params) (m : ParM) (args : List Val) (p : FullURL.POp) (hm : m.write args = some p) :
    ∃ L, contents w i = some (.params L) ∧
      (step H w (.method i m.key args)).2 = .val .undef ∧
      contents (step H w (.method i m.key args)).1 i = some (.params (hostParWrite H L p)) ∧
      ∀ j, contents w j = some (.params L) → alookup (H.own .params) m.key = some (.method m.key) →
        contents (step H w (.call .builtin .params m.key j args)).1 j = some (.params (hostParWrite H L p)) := by
  obtain ⟨j0, h1, h2, pr, h3⟩ := inst_uref hi (Or.inr rfl)
  have hpr : pr = .proto .svelte .params := by
    obtain ⟨o, e1, e2, _⟩ := hi; rw [h3] at e1; cases e1; exact e2
  have hof : ParM.of m.key = some m := by cases m <;> rfl
  have hown : alookup (w.sown .params) m.key = some (.fn (.ovr .params m.key)) := by
    rw [hw.1 .params (by decide) (by decide)]
    cases m <;> first | rfl | (simp [ParM.write] at hm)
  have hlk : lookup H w pr m.key = some (.fn (.ovr .params m.key)) := by rw [hpr, lookup_svelte, hown]; rfl
  have hni : m ≠ .iterator := by intro e; subst e; simp [ParM.write] at hm
  have key : ∀ L, contents w i = some (.params L) → (∀ L', w.uh.objs[j0]? ≠ some (.bparams L')) →
      step H w (.method i m.key args) =
        (let r := ELIntURL.hstep H.url H.parser H.u0 w.uh (.pmethod j0 p)
         if r.2 = .typeError then (w, .typeError) else ({ w with uh := r.1 }, .val .undef)) := by
    intro L hL hnb
    simp only [step, invokeW, h3, hlk, depth, call, hof]
    cases m <;> first
      | exact absurd rfl hni
      | (exfalso; simp [ParM.write] at hm; done)
      | simp only [h1, hL, hm]
  have nat : ∀ L j, contents w j = some (.params L) → alookup (H.own .params) m.key = some (.method m.key) →
      contents (step H w (.call .builtin .params m.key j args)).1 j = some (.params (hostParWrite H L p)) := by
    intro L j hj hb
    simp only [step, sideOf, ownProp, hb, Option.map_some, HPrp.toPrp]
    have e : call H depth w (.host .params m.key) j args = callHost H w .params m.key j args := rfl
    rw [e]
    obtain ⟨x, hx, _, c1⟩ := callHost_eq H w .params m.key j args _ hj rfl
    rw [c1]
    simp only [hostData, ite_true, hof, Option.some.injEq] at hx
    subst hx
    simp only [hostPar, hm]
  rcases utag_params h2 with ⟨σ, hσ⟩ | ⟨j', σ, hj', hσ⟩
  · have hL : contents w i = some (.params σ.list) := by simp only [contents, h3, ucontents, hσ]
    have hs := key σ.list hL (by intro L'; rw [hσ]; simp)
    have e : ELIntURL.hstep H.url H.parser H.u0 w.uh (.pmethod j0 p) =
        ({ w.uh with objs := w.uh.objs.set j0 (.sparams (FullURL.pStep H.url σ p)) }, .ok) := by
      simp only [ELIntURL.hstep, hσ]
    simp only [e] at hs
    refine ⟨σ.list, hL, by rw [hs]; rfl, ?_, fun j => nat _ j⟩
    have g : (w.uh.objs.set j0 (.sparams (FullURL.pStep H.url σ p)))[j0]? = some (.sparams (FullURL.pStep H.url σ p)) := by
      simp [ELIntURL.getElem?_lt hσ]
    rw [hs]
    simp only [reduceCtorEq, ite_false, contents, h3, ucontents, g, pStep_list]
  · have hL : contents w i = some (.params σ.list) := by simp only [contents, h3, ucontents, hj', hσ]
    have hs := key σ.list hL (by intro L'; rw [hj']; simp)
    have hne : j' ≠ j0 := by intro e; subst e; rw [hj'] at hσ; cases hσ
    have e : ELIntURL.hstep H.url H.parser H.u0 w.uh (.pmethod j0 p) =
        ({ w.uh with objs := w.uh.objs.set j' (.surl (FullURL.pStep H.url σ p)) }, .ok) := by
      simp only [ELIntURL.hstep, hj', hσ]
    simp only [e] at hs
    refine ⟨σ.list, hL, by rw [hs]; rfl, ?_, fun j => nat _ j⟩
    have g : (w.uh.objs.set j' (.surl (FullURL.pStep H.url σ p)))[j']? = some (.surl (FullURL.pStep H.url σ p)) := by
      simp [ELIntURL.getElem?_lt hσ]
    have g' : (w.uh.objs.set j' (.surl (FullURL.pStep H.url σ p)))[j0]? = some (.params j') := by
      rw [List.getElem?_set_ne hne]; exact hj'
    rw [hs]
    simp only [reduceCtorEq, ite_false, contents, h3, ucontents, g, g', pStep_list]

end Pkg20StdlibReactivity01
end SvelteStdlib
