/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-01: what every operation of
  `Pkg20StdlibReactivity01.lean` preserves. An operation is a sequence of primitive changes
  (`Prim`): a new object, new internal slots of the same kind for an object, a new state of the heap
  of URLs, and the installation of the methods of a class. So an instance stays an instance of its
  class with its slots (`Inst.prim`), and the prototypes of the classes of `svelte/reactivity`
  change only by the installations (`Installed`).
-/
import SvelteStdlib.Pkg20StdlibReactivity01

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity01

variable {U : Type}

/-! ### Kinds of objects -/

/-- The kind of an object of the heap of URLs, with the index that a `searchParams` object holds. -/
def ukind : ELIntURL.HObj U → Nat × Nat
  | .url _ => (0, 0) | .surl _ => (1, 0) | .params j => (2, j) | .sparams _ => (3, 0) | .bparams _ => (4, 0)
  | .other _ => (5, 0)

/-- The class whose constructor created an object of the heap of URLs. -/
def utag (uh : ELIntURL.Heap U) (j : Nat) : Option (Side × Cls) :=
  match uh.objs[j]? with
  | some (.url _) => some (.builtin, .url)
  | some (.surl _) => some (.svelte, .url)
  | some (.sparams _) => some (.svelte, .params)
  | some (.bparams _) => some (.builtin, .params)
  | some (.params j') => match uh.objs[j']? with
    | some (.surl _) => some (.svelte, .params)
    | _ => none
  | _ => none

/-- The class whose constructor gives these internal slots: the slots of the class of
    `svelte/reactivity` are there or not. -/
def bodyTag (uh : ELIntURL.Heap U) : Body → Option (Side × Cls)
  | .map _ (some _) => some (.svelte, .map)
  | .map _ none => some (.builtin, .map)
  | .set _ (some _) => some (.svelte, .set)
  | .set _ none => some (.builtin, .set)
  | .date _ (some _) => some (.svelte, .date)
  | .date _ none => some (.builtin, .date)
  | .uref j => utag uh j
  | _ => none

/-- The object `i` is an instance created by the class `c` of the side `s` (OrdinaryCreateFromConstructor):
    its prototype is that of the class and it has the internal slots of the class. -/
def Inst (w : World U) (i : Nat) (s : Side) (c : Cls) : Prop :=
  ∃ o, w.objs[i]? = some o ∧ o.proto = .proto s c ∧ bodyTag w.uh o.body = some (s, c)

/-! ### Changes of the heap of URLs -/

/-- A later state of the heap of URLs: every object keeps its kind. -/
def UExt (a b : ELIntURL.Heap U) : Prop :=
  (a.constructing = none → b.constructing = none) ∧
  ∀ (j : Nat) o, a.objs[j]? = some o → ∃ o', b.objs[j]? = some o' ∧ ukind o' = ukind o

theorem UExt.refl (a : ELIntURL.Heap U) : UExt a a := ⟨id, fun _ o h => ⟨o, h, rfl⟩⟩

theorem UExt.trans {a b c : ELIntURL.Heap U} (h : UExt a b) (k : UExt b c) : UExt a c :=
  ⟨fun e => k.1 (h.1 e), fun j o ho => by
    obtain ⟨o1, h1, e1⟩ := h.2 j o ho
    obtain ⟨o2, h2, e2⟩ := k.2 j o1 h1
    exact ⟨o2, h2, e2.trans e1⟩⟩

theorem ukind_surl {o : ELIntURL.HObj U} (h : ukind o = (1, 0)) : ∃ σ, o = .surl σ := by
  cases o <;> simp [ukind] at h
  exact ⟨_, rfl⟩

theorem utag_ext {a b : ELIntURL.Heap U} (h : UExt a b) {j : Nat} {t : Side × Cls} (ht : utag a j = some t) :
    utag b j = some t := by
  unfold utag at ht
  cases e : a.objs[j]? with
  | none => simp [e] at ht
  | some o =>
    obtain ⟨o', e', k'⟩ := h.2 j o e
    rw [e] at ht
    cases o with
    | params j' =>
      simp only at ht
      have k2 : o' = .params j' := by
        cases o' <;> simp [ukind] at k'
        rw [k']
      subst k2
      cases f : a.objs[j']? with
      | none => simp [f] at ht
      | some p =>
        rw [f] at ht
        cases p with
        | surl σ =>
          obtain ⟨p', f', kp⟩ := h.2 j' _ f
          obtain ⟨σ', rfl⟩ := ukind_surl kp
          simpa [utag, e', f'] using ht
        | _ => simp at ht
    | _ => cases o' <;> simp [ukind] at k' <;> simp_all [utag]

theorem uext_append (a : ELIntURL.Heap U) (l : List (ELIntURL.HObj U)) :
    UExt a { a with objs := a.objs ++ l } :=
  ⟨id, fun j o h => ⟨o, by
    have := ELIntURL.getElem?_lt h
    simp only; rw [List.getElem?_append_left this]; exact h, rfl⟩⟩

theorem uext_modify (a : ELIntURL.Heap U) (j : Nat) (f : ELIntURL.HObj U → ELIntURL.HObj U)
    (hf : ∀ o, ukind (f o) = ukind o) : UExt a { a with objs := a.objs.modify j f } :=
  ⟨id, fun k o h => by
    simp only [List.getElem?_modify, h]
    by_cases e : j = k
    · exact ⟨f o, by simp [e], hf o⟩
    · exact ⟨o, by simp [e], rfl⟩⟩

theorem uext_set (a : ELIntURL.Heap U) (j : Nat) (o o' : ELIntURL.HObj U) (h : a.objs[j]? = some o)
    (hk : ukind o' = ukind o) : UExt a { a with objs := a.objs.set j o' } :=
  ⟨id, fun k p hp => by
    by_cases e : j = k
    · subst e
      rw [h] at hp; cases hp
      exact ⟨o', by simp [ELIntURL.getElem?_lt h], hk⟩
    · exact ⟨p, by simp [List.getElem?_set_ne e, hp], rfl⟩⟩

theorem ukind_withData (o : ELIntURL.HObj U) (d : Data U) : ukind (HObj.withData o d) = ukind o := by
  cases o <;> cases d <;> rfl

theorem newParamsCore_ext (O : FullURL.Oracle U) (u0 : U) (a : ELIntURL.Heap U) (L : FullURL.PList) :
    UExt a (ELIntURL.newParamsCore O u0 a L) := by
  unfold ELIntURL.newParamsCore
  split
  · refine UExt.trans (uext_modify a _ _ ?_) (uext_append _ _)
    intro o; cases o <;> rfl
  · exact uext_append _ _

/-- An operation on the heap of URLs keeps the kinds of the objects. -/
theorem hstep_ext (O : FullURL.Oracle U) (Pr : ELIntURL.Parser U) (u0 : U) (a : ELIntURL.Heap U) (o : ELIntURL.HOp) :
    UExt a (ELIntURL.hstep O Pr u0 a o).1 := by
  cases o with
  | newURL x base =>
    simp only [ELIntURL.hstep, ELIntURL.newURL]
    split
    · exact UExt.refl a
    · split
      · exact UExt.refl a
      · rename_i u _
        refine ⟨fun _ => rfl, fun j p hp => ?_⟩
        obtain ⟨p1, e1, k1⟩ :=
          (uext_append a [ELIntURL.HObj.surl { FullURL.create O u with list := [], linked := false }]).2 j p hp
        obtain ⟨p2, e2, k2⟩ := (newParamsCore_ext O u0
          { objs := a.objs ++ [ELIntURL.HObj.surl { FullURL.create O u with list := [], linked := false }],
            constructing := some a.objs.length } _).2 j p1 e1
        exact ⟨p2, e2, k2.trans k1⟩
  | callURL => exact UExt.refl a
  | callParams => exact UExt.refl a
  | newBuiltin x base =>
    simp only [ELIntURL.hstep]
    split
    · exact UExt.refl a
    · exact uext_append _ _
  | newParams L => exact newParamsCore_ext O u0 a L
  | newBParams L => exact uext_append _ _
  | newOther s => exact uext_append _ _
  | get i c => simp only [ELIntURL.hstep]; split <;> exact UExt.refl a
  | pread i m => simp only [ELIntURL.hstep]; split <;> (try split) <;> exact UExt.refl a
  | set i s v =>
    simp only [ELIntURL.hstep]
    split
    · rename_i e; exact uext_set a _ _ _ e rfl
    · exact UExt.refl a
  | pmethod i p =>
    simp only [ELIntURL.hstep]
    split
    · split
      · rename_i e; exact uext_set a _ _ _ e rfl
      · exact UExt.refl a
    · rename_i e; exact uext_set a _ _ _ e rfl
    · exact UExt.refl a

/-! ### Primitive changes of the state -/

/-- The changes that the operations make. -/
inductive Prim (H : Host U) : World U → World U → Prop where
  | refl (w) : Prim H w w
  | trans {a b c} : Prim H a b → Prim H b c → Prim H a c
  | push (w o) : Prim H w (w.push o)
  | body (w i b) (h : ∀ b0, bodyOf w i = some b0 → bodyTag w.uh b = bodyTag w.uh b0) : Prim H w (setBody w i b)
  | uh (w uh') (h : UExt w.uh uh') : Prim H w { w with uh := uh' }
  | install (w c) : Prim H w (install H c w)

theorem bodyTag_ext {a b : ELIntURL.Heap U} (h : UExt a b) {x : Body} {t : Side × Cls}
    (ht : bodyTag a x = some t) : bodyTag b x = some t := by
  cases x with
  | uref j => exact utag_ext h ht
  | map r s => cases s <;> exact ht
  | set r s => cases s <;> exact ht
  | date r s => cases s <;> exact ht
  | iter => exact ht
  | plain => exact ht

theorem install_frame (H : Host U) (c : Cls) (w : World U) :
    (install H c w).objs = w.objs ∧ (install H c w).uh = w.uh ∧ (install H c w).v = w.v := by
  unfold install
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

/-- An instance stays an instance of its class, whatever happens later. -/
theorem Inst.prim {H : Host U} {a b : World U} (h : Prim H a b) : ∀ {i s c}, Inst a i s c → Inst b i s c := by
  induction h with
  | refl => exact id
  | trans _ _ ih1 ih2 => exact fun x => ih2 (ih1 x)
  | push w o =>
    rintro i s c ⟨p, h1, h2, h3⟩
    exact ⟨p, by simp only [World.push]; rw [List.getElem?_append_left (ELIntURL.getElem?_lt h1)]; exact h1, h2, h3⟩
  | body w k b hb =>
    rintro i s c ⟨p, h1, h2, h3⟩
    by_cases e : k = i
    · subst e
      refine ⟨{ p with body := b }, by simp [setBody, h1], h2, ?_⟩
      have := hb p.body (by simp [bodyOf, h1])
      exact this.trans h3
    · exact ⟨p, by simp [setBody, e, h1], h2, h3⟩
  | uh w uh' hu =>
    rintro i s c ⟨p, h1, h2, h3⟩
    exact ⟨p, h1, h2, bodyTag_ext hu h3⟩
  | install w c0 =>
    rintro i s c ⟨p, h1, h2, h3⟩
    obtain ⟨e1, e2, _⟩ := install_frame H c0 w
    exact ⟨p, by rw [e1]; exact h1, h2, by rw [e2]; exact h3⟩

/-- The variant does not change, and neither does "no `SvelteURL` is being constructed". -/
theorem Prim.frame {H : Host U} {a b : World U} (h : Prim H a b) :
    b.v = a.v ∧ (a.uh.constructing = none → b.uh.constructing = none) := by
  induction h with
  | refl => exact ⟨rfl, id⟩
  | trans _ _ ih1 ih2 => exact ⟨ih2.1.trans ih1.1, fun h => ih2.2 (ih1.2 h)⟩
  | push => exact ⟨rfl, id⟩
  | body => exact ⟨rfl, id⟩
  | uh w uh' hu => exact ⟨rfl, hu.1⟩
  | install w c =>
    obtain ⟨_, e2, e3⟩ := install_frame H c w
    exact ⟨e3, by rw [e2]; exact id⟩

/-! ### The prototypes of the classes of svelte/reactivity -/

theorem alookup_aset {K β : Type} [DecidableEq K] (l : List (K × β)) (k j : K) (v : β) :
    alookup (aset l k v) j = if j = k then some v else alookup l j := by
  by_cases e : j = k
  · subst e; simp [alookup_aset_self]
  · simp [e, alookup_aset_other l v e]

theorem installDate1_lookup (own : List (PKey × Prp)) (k j : PKey) :
    alookup (installDate1 own k) j =
      match k with
      | .str n => if j = .str n ∧ (isReading n || isWriting n) = true then some (.fn (.ovr .date (.str n)))
          else alookup own j
      | _ => alookup own j := by
  cases k with
  | str n =>
    simp only [installDate1]
    by_cases hr : isReading n = true <;> by_cases hw : isWriting n = true <;> by_cases e : j = .str n <;>
      simp [hr, hw, e, alookup_aset]
  | _ => rfl

theorem installDate_lookup (ks : List PKey) : ∀ (own : List (PKey × Prp)) (j : PKey),
    alookup (ks.foldl installDate1 own) j =
      match j with
      | .str n => if .str n ∈ ks ∧ (isReading n || isWriting n) = true then some (.fn (.ovr .date (.str n)))
          else alookup own (.str n)
      | j => alookup own j := by
  induction ks with
  | nil => intro own j; cases j <;> simp
  | cons k ks ih =>
    intro own j
    rw [List.foldl_cons, ih, ]
    cases j with
    | str n =>
      simp only [installDate1_lookup]
      by_cases hm : PKey.str n ∈ ks
      · by_cases hb : (isReading n || isWriting n) = true
        · simp [hm, hb]
        · cases k with
          | str n' =>
            simp only [hb]
            by_cases e : n = n'
            · subst e; simp [hb]
            · simp [e]
          | _ => simp [hb]
      · cases k with
        | str n' =>
          by_cases e : n = n'
          · subst e; simp [hm]
          · simp [hm, e]
        | _ => simp [hm]
    | _ => simp only [installDate1_lookup]; cases k <;> simp

theorem setKey_inj : ∀ a b : SetM, a.key = b.key → a = b := by
  intro a b; cases a <;> cases b <;> first | (intro; rfl) | (intro h; simp [SetM.key] at h)

theorem installSet_lookup (own : List (PKey × Prp)) (j : PKey) :
    alookup (installSet own) j =
      match SetM.lazy.find? (fun m => m.key = j) with
      | some m => some (.fn (.ovr .set m.key))
      | none => alookup own j := by
  have gen : ∀ (l : List SetM) (own : List (PKey × Prp)),
      alookup (l.foldl (fun own m => aset own m.key (.fn (.ovr .set m.key))) own) j =
        match l.find? (fun m => m.key = j) with
        | some m => some (.fn (.ovr .set m.key))
        | none => alookup own j := by
    intro l
    induction l with
    | nil => intro own; rfl
    | cons m l ih =>
      intro own
      rw [List.foldl_cons, ih]
      by_cases e : m.key = j
      · subst e
        simp only [List.find?_cons, decide_true]
        cases f : l.find? (fun m' => m'.key = m.key) with
        | none => simp [alookup_aset]
        | some m' =>
          have := List.find?_some f
          simp only [decide_eq_true_eq] at this
          simp [this]
      · simp only [List.find?_cons, e, decide_false]
        cases l.find? (fun m' => m'.key = j) with
        | none => simp [alookup_aset, Ne.symm e]
        | some m' => rfl
  exact gen SetM.lazy own

/-- The prototypes of the classes of `svelte/reactivity`: before the first construction of the class
    they hold the properties of the class body, and after it also the installed methods. -/
def Installed (H : Host U) (w : World U) : Prop :=
  (∀ c, c ≠ .set → c ≠ .date → w.sown c = classBody c) ∧
  w.sown .set = (if w.inited .set then installSet (classBody .set) else classBody .set) ∧
  w.sown .date = (if w.inited .date then (akeys (H.own .date)).foldl installDate1 (classBody .date) else classBody .date)

theorem installed_init (H : Host U) (v : Variant) : Installed H (World.init v) :=
  ⟨fun _ _ _ => rfl, rfl, rfl⟩

theorem installed_install (H : Host U) (c : Cls) (w : World U) (h : Installed H w) : Installed H (install H c w) := by
  unfold install
  by_cases hi : w.inited c = true
  · simpa [hi] using h
  · simp only [hi]
    obtain ⟨h1, h2, h3⟩ := h
    cases c with
    | set =>
      refine ⟨fun c a b => by simp [a, h1 c a b], ?_, by simpa using h3⟩
      simp only [hi] at h2
      simp only [ite_true, decide_true, Bool.true_or]
      rw [h2]; rfl
    | date =>
      refine ⟨fun c a b => by simp [b, h1 c a b], by simpa using h2, ?_⟩
      simp only [hi] at h3
      simp only [ite_true, decide_true, Bool.true_or]
      rw [h3]; rfl
    | _ => exact ⟨h1, h2, h3⟩

theorem install_inited (H : Host U) (c : Cls) (w : World U) (hc : c = .set ∨ c = .date) :
    (install H c w).inited c = true := by
  unfold install
  by_cases hi : w.inited c = true
  · simp [hi]
  · rcases hc with rfl | rfl <;> simp [hi]

theorem Prim.installed {H : Host U} {a b : World U} (h : Prim H a b) :
    (Installed H a → Installed H b) ∧ ∀ c, a.inited c = true → b.inited c = true := by
  induction h with
  | refl => exact ⟨id, fun _ => id⟩
  | trans _ _ ih1 ih2 => exact ⟨fun h => ih2.1 (ih1.1 h), fun c h => ih2.2 c (ih1.2 c h)⟩
  | push => exact ⟨id, fun _ => id⟩
  | body => exact ⟨id, fun _ => id⟩
  | uh => exact ⟨id, fun _ => id⟩
  | install w c =>
    refine ⟨installed_install H c w, fun c' h => ?_⟩
    unfold Pkg20StdlibReactivity01.install
    split
    · exact h
    · split <;> simp [h]

/-! ### Every operation is a sequence of primitive changes -/

theorem setBody_eq (w : World U) (i : Nat) (b : Body) : setBody w i b = setBody w i b := rfl

/-- A new object with these slots after the installation, or before it. -/
theorem construct_prim (H : Host U) (w : World U) (s : Side) (init : Init) : Prim H w (construct H w s init).1 := by
  cases init with
  | map l => exact .push _ _
  | set l =>
    simp only [construct]
    split
    · exact .trans (.push _ _) (.install _ _)
    · exact .push _ _
  | date l =>
    simp only [construct]
    split
    · exact .trans (.push _ _) (.install _ _)
    · exact .push _ _
  | url str =>
    have h1 : ∀ o, Prim H w { w with uh := (ELIntURL.hstep H.url H.parser H.u0 w.uh o).1 } :=
      fun o => .uh _ _ (hstep_ext H.url H.parser H.u0 w.uh o)
    cases s
    · simp only [construct]
      split
      · exact .refl _
      · exact .trans (h1 _) (.push _ _)
    · simp only [construct]
      split
      · exact .refl _
      · exact .trans (h1 _) (.trans (.push _ _) (.push _ _))
  | params L =>
    simp only [construct]
    exact .trans (.uh _ _ (hstep_ext H.url H.parser H.u0 w.uh _)) (.push _ _)

theorem finish_prim (H : Host U) (w : World U) (s : Side) (c : Cls) (i : Nat) (o : NOut) :
    Prim H w (finish H w s c i o).1 := by
  cases o with
  | out => exact .refl _
  | this => exact .refl _
  | iter => exact .push _ _
  | newSet => exact construct_prim H w s _

theorem bodyTag_withData (uh : ELIntURL.Heap U) (b : Body) (d : Data U) : bodyTag uh (b.withData d) = bodyTag uh b := by
  cases b <;> cases d <;> (try rfl) <;> (rename_i s _; cases s <;> rfl)

theorem setContents_prim (H : Host U) (w : World U) (i : Nat) (d : Data U) : Prim H w (setContents w i d) := by
  unfold setContents
  split
  · exact .uh _ _ (uext_modify _ _ _ fun o => ukind_withData o d)
  · cases e : w.objs[i]? with
    | none =>
      have : w.objs.modify i (fun o => { o with body := o.body.withData d }) = w.objs := by
        apply List.ext_getElem?
        intro n
        rw [List.getElem?_modify]
        by_cases h : i = n
        · subst h; simp [e]
        · simp [h]
      rw [this]; exact .refl _
    | some o =>
      have : { w with objs := w.objs.modify i (fun o => { o with body := o.body.withData d }) } =
          setBody w i (o.body.withData d) := by
        unfold setBody
        congr 1
        apply List.ext_getElem?
        intro n
        rw [List.getElem?_modify, List.getElem?_modify]
        by_cases h : i = n
        · subst h; simp [e]
        · simp [h]
      rw [this]
      refine .body _ _ _ fun b0 h => ?_
      simp only [bodyOf, e, Option.map_some, Option.some.injEq] at h
      rw [← h]; exact bodyTag_withData _ _ _

theorem callHost_prim (H : Host U) (w : World U) (c : Cls) (k : PKey) (i : Nat) (args : List Val) :
    Prim H w (callHost H w c k i args).1 := by
  unfold callHost
  split
  · exact .refl _
  · split
    · exact .refl _
    · exact .trans (setContents_prim H w i _) (finish_prim ..)

theorem getW_prim {H : Host U} {cl} (hc : ∀ w f i args, Prim H w (cl w f i args).1) (w : World U) (i : Nat) (k : PKey) :
    Prim H w (getW H cl w i k).1 := by
  unfold getW
  repeat' split
  all_goals first | exact .refl _ | exact hc ..

theorem invokeW_prim {H : Host U} {cl} (hc : ∀ w f i args, Prim H w (cl w f i args).1) (w : World U) (i : Nat) (k : PKey)
    (args : List Val) : Prim H w (invokeW H cl w i k args).1 := by
  unfold invokeW
  repeat' split
  all_goals first | exact .refl _ | exact hc ..

theorem call_prim (H : Host U) : ∀ n (w : World U) f i args, Prim H w (call H n w f i args).1 := by
  intro n
  induction n with
  | zero => intros; exact .refl _
  | succ n ih =>
    intro w f i args
    have hi := @invokeW_prim U H (call H n) ih
    have hg := @getW_prim U H (call H n) ih
    unfold call
    split
    · exact .refl _
    · exact hi ..
    · exact callHost_prim ..
    · split
      · exact setContents_prim ..
      · exact .refl _
    · split
      · simp only; split
        · exact .refl _
        · exact .uh _ _ (hstep_ext ..)
      · exact .refl _
    · split
      · exact .refl _
      · exact hi ..
      · split
        · split
          · exact hi ..
          · simp only; split
            · exact hi ..
            · exact .trans (hi ..) (hi ..)
        · exact .refl _
      · split
        · split
          · exact .refl _
          · split
            · exact hi ..
            · split
              · exact .refl _
              · simp only; split
                · exact hi ..
                · exact .trans (hi ..) (hi ..)
        · exact .refl _
      · split
        · rename_i e
          exact .trans (.body _ _ _ (fun b0 h => by rw [e] at h; cases h; rfl)) (finish_prim ..)
        · exact .refl _
    · split
      · exact .refl _
      · exact hi ..
      · exact hi ..
      · split
        · rename_i e
          exact .trans (.body _ _ _ (fun b0 h => by rw [e] at h; cases h; rfl)) (finish_prim ..)
        · exact .refl _
    · split
      · rename_i e
        exact .trans (.body _ _ _ (fun b0 h => by rw [e] at h; cases h; rfl)) (finish_prim ..)
      · exact .refl _
    · split
      · exact .refl _
      · exact hg ..
      · exact hg ..
      · split <;> exact .refl _
    · split
      · exact .refl _
      · exact hi ..
      · split
        · exact .refl _
        · split
          · exact .refl _
          · split
            · simp only; split
              · exact .refl _
              · exact .uh _ _ (hstep_ext ..)
            · exact .refl _
          · exact .refl _

theorem step_prim (H : Host U) (w : World U) (o : Op) : Prim H w (step H w o).1 := by
  cases o with
  | new s init => exact construct_prim ..
  | method => exact invokeW_prim (call_prim H _) ..
  | get => exact getW_prim (call_prim H _) ..
  | set =>
    simp only [step]
    repeat' split
    all_goals first | exact .refl _ | exact call_prim ..
  | call =>
    simp only [step]
    repeat' split
    all_goals first | exact .refl _ | exact call_prim ..
  | callSet =>
    simp only [step]
    repeat' split
    all_goals first | exact .refl _ | exact call_prim ..
  | query =>
    simp only [step]
    split
    · exact setContents_prim ..
    · exact .refl _
  | next i =>
    simp only [step, nextOp]
    split
    · rename_i e
      split
      · exact .body _ _ _ (fun b0 h => by rw [e] at h; cases h; rfl)
      · exact .body _ _ _ (fun b0 h => by rw [e] at h; cases h; rfl)
      · exact .refl _
    · exact .refl _
  | _ => exact .refl _

theorem run_prim (H : Host U) : ∀ (ops : List Op) (w : World U), Prim H w (run H w ops).1
  | [], w => .refl w
  | o :: os, w => .trans (step_prim H w o) (run_prim H os _)

theorem run_append (H : Host U) (a b : List Op) (w : World U) :
    run H w (a ++ b) = ((run H (run H w a).1 b).1, (run H w a).2 ++ (run H (run H w a).1 b).2) := by
  induction a generalizing w with
  | nil => rfl
  | cons o os ih => simp only [List.cons_append, run, ih]

/-- What holds in every state that a program reaches. -/
theorem after_ok (H : Host U) (v : Variant) (ops : List Op) :
    (after H v ops).v = v ∧ (after H v ops).uh.constructing = none ∧ Installed H (after H v ops) := by
  have h := run_prim H ops (World.init v)
  exact ⟨h.frame.1, h.frame.2 rfl, h.installed.1 (installed_init H v)⟩

end Pkg20StdlibReactivity01
end SvelteStdlib
