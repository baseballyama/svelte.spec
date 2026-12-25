/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-01: whole programs over `SvelteMap`,
  `SvelteSet` and `SvelteDate` that mix the overriding methods with the built-in methods called with
  `Function.prototype.call` (lib.reactivity.builtins.subclass). The main theorem, `subclass_program`,
  compares such a program with the one that uses `Map`, `Set` and `Date`.
-/
import SvelteStdlib.Pkg20StdlibReactivity01Contents

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity01

open SSet.Ext (SD compact It)

variable {U : Type}

/-! ### The host's methods have the names of ECMA-262 -/

/-- The keys of the programs of `subclass_program`: all but those of the set methods with an argument
    (they read the `size` of another set, see `native_same_as_builtin`), `getOrInsert` and
    `getOrInsertComputed` (which a host can lack) and `@@toPrimitive` (which calls methods by name). -/
def coreKey (k : PKey) : Bool :=
  k ∉ [PKey.toPrimitive, .str "getOrInsert", .str "getOrInsertComputed", .str "isDisjointFrom", .str "isSubsetOf",
    .str "isSupersetOf", .str "difference", .str "intersection", .str "symmetricDifference", .str "union"]

/-- The methods of a set that take no set as argument. -/
def SetM.core : List SetM := SetM.body ++ [.forEach]

/-- The property of `Map.prototype` that ECMA-262 defines for a method. -/
def stdMap (m : MapM) : HPrp :=
  if m = .size then .accessor m.key false else .method (if m = .iterator then .str "entries" else m.key)

/-- The property of `Set.prototype` that ECMA-262 defines for a method. -/
def stdSet (m : SetM) : HPrp :=
  if m = .size then .accessor m.key false
  else .method (if m = .iterator ∨ m = .keys then .str "values" else m.key)

/-- The built-in prototypes have the constructor and the methods of ECMA-262: `Map.prototype` and
    `Set.prototype` those of `MapM` and `SetM` but `getOrInsert`, `getOrInsertComputed` and the set
    methods; the function of a core key has a core name; each reading or writing name of
    `Date.prototype` is a method, whose function is of the same sort. It is decided for a list of
    own properties by `stdB`. -/
structure Std (H : Host U) : Prop where
  ctor : ∀ c, alookup (H.own c) (.str "constructor") = some .constructor
  map : ∀ m ∈ MapM.all, coreKey m.key = true → alookup (H.own .map) m.key = some (stdMap m)
  set : ∀ m ∈ SetM.core, alookup (H.own .set) m.key = some (stdSet m)
  core : ∀ c k p, alookup (H.own c) k = some p → coreKey k = true →
    match p with | .method n => coreKey n = true | .accessor n _ => coreKey n = true | _ => True
  date : ∀ n p, alookup (H.own .date) (.str n) = some p → (isReading n || isWriting n) = true →
    ∃ n', p = .method (.str n') ∧ isWriting n' = isWriting n

/-- `Std` as the executable checks it. -/
def stdB (own : Cls → List (PKey × HPrp)) : Bool :=
  [Cls.map, .set, .date, .url, .params].all (fun c => alookup (own c) (.str "constructor") == some .constructor &&
    (own c).all fun e => !coreKey e.1 || match e.2 with
      | .method n => coreKey n | .accessor n _ => coreKey n | _ => true) &&
  MapM.all.all (fun m => !coreKey m.key || alookup (own .map) m.key == some (stdMap m)) &&
  SetM.core.all (fun m => alookup (own .set) m.key == some (stdSet m)) &&
  (own .date).all fun e => match e.1 with
    | .str n => !(isReading n || isWriting n) || match e.2 with
      | .method (.str n') => isWriting n' == isWriting n
      | _ => false
    | _ => true

theorem stdB_sound (H : Host U) (h : stdB H.own = true) : Std H := by
  simp only [stdB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hc : ∀ c : Cls, c ∈ [Cls.map, .set, .date, .url, .params] := by intro c; cases c <;> simp
  refine ⟨fun c => (h1 c (hc c)).1, fun m hm hk => ?_, h3, fun c k p hp hk => ?_, fun n p hp hn => ?_⟩
  · rcases h2 m hm with h | h
    · rw [hk] at h; cases h
    · exact h
  · rcases (h1 c (hc c)).2 _ (alookup_mem hp) with h | h
    · simp only at h; rw [hk] at h; cases h
    · simp only at h
      cases p <;> first | trivial | exact h
  · have := h4 _ (alookup_mem hp)
    simp only [hn, Bool.true_eq_false, false_or] at this
    cases p with
    | method q => cases q with
      | str n' => exact ⟨n', rfl, by simpa using this⟩
      | _ => simp at this
    | _ => simp at this

/-- The hypothesis `Std` includes the one of `iterators`. -/
theorem Std.iter {H : Host U} (h : Std H) : IterStd H := by
  intro c hc k hk
  simp only [iterKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hc with rfl | rfl
  · rcases hk with rfl | rfl | rfl | rfl
    · exact h.map .keys (by decide) (by decide)
    · exact h.map .values (by decide) (by decide)
    · exact h.map .entries (by decide) (by decide)
    · exact h.map .iterator (by decide) (by decide)
  · rcases hk with rfl | rfl | rfl | rfl
    · exact h.set .keys (by decide)
    · exact h.set .values (by decide)
    · exact h.set .entries (by decide)
    · exact h.set .iterator (by decide)

/-! ### The corresponding built-in state -/

/-- The slots without those of the class of `svelte/reactivity`. -/
def Body.strip : Body → Body
  | .map raw _ => .map raw none
  | .set raw _ => .set raw none
  | .date t _ => .date t none
  | b => b

/-- The object that the built-in constructor gives with the same contents. -/
def plainObj (o : Obj) : Obj :=
  { proto := match o.proto with | .proto _ c => .proto .builtin c | p => p, body := o.body.strip }

def sideOfSrc {α : Type} : Option α → Side
  | none => .builtin
  | some _ => .svelte

/-- The objects of the programs of `subclass_program`. -/
inductive Core : Obj → Prop where
  | map (raw) (s : Option Src) : Core ⟨.proto (sideOfSrc s) .map, .map raw s⟩
  | set (raw) (s : Option Src) : Core ⟨.proto (sideOfSrc s) .set, .set raw s⟩
  | date (t) (s : Option DSrc) : Core ⟨.proto (sideOfSrc s) .date, .date t s⟩
  | iter (c i k it) : Core ⟨.iter c, .iter c i k it⟩

/-- The state `w'` of the program with the built-in classes corresponds to the state `w`. -/
structure Sim (H : Host U) (w w' : World U) : Prop where
  v : w.v = .client
  inst : Installed H w
  objs : w'.objs = w.objs.map plainObj
  core : ∀ (i : Nat) o, w.objs[i]? = some o → Core o

theorem Sim.get {H : Host U} {w w' : World U} (h : Sim H w w') (i : Nat) :
    w'.objs[i]? = (w.objs[i]?).map plainObj := by rw [h.objs]; simp

theorem Sim.length {H : Host U} {w w' : World U} (h : Sim H w w') : w'.objs.length = w.objs.length := by
  rw [h.objs]; simp

theorem Sim.contents {H : Host U} {w w' : World U} (h : Sim H w w') (i : Nat) :
    Pkg20StdlibReactivity01.contents w' i = Pkg20StdlibReactivity01.contents w i := by
  have hg := h.get i
  unfold Pkg20StdlibReactivity01.contents
  cases e : w.objs[i]? with
  | none => rw [e] at hg; simp [hg]
  | some o =>
    rw [e] at hg
    have := h.core i o e
    cases this <;> simp [hg, plainObj, Body.strip]

theorem Sim.push {H : Host U} {w w' : World U} (h : Sim H w w') (o : Obj) (hc : Core o) :
    Sim H (w.push o) (w'.push (plainObj o)) :=
  ⟨h.v, h.inst, by simp [World.push, h.objs], fun i p hp => by
    simp only [World.push] at hp
    rcases ELIntURL.getElem?_append_cases _ _ i _ hp with ⟨_, e⟩ | ⟨_, e⟩
    · exact h.core i p e
    · rw [e]; exact hc⟩

theorem Sim.setBody {H : Host U} {w w' : World U} (h : Sim H w w') (i : Nat) (o : Obj) (b : Body)
    (ho : w.objs[i]? = some o) (hc : Core { o with body := b }) :
    Sim H (setBody w i b) (Pkg20StdlibReactivity01.setBody w' i b.strip) := by
  refine ⟨h.v, h.inst, ?_, fun j p hp => ?_⟩
  · apply List.ext_getElem?
    intro j
    simp only [Pkg20StdlibReactivity01.setBody, List.getElem?_modify, List.getElem?_map, h.objs]
    cases w.objs[j]? with
    | none => rfl
    | some p => by_cases e : i = j <;> simp [e, plainObj]
  · simp only [Pkg20StdlibReactivity01.setBody, List.getElem?_modify] at hp
    by_cases e : i = j
    · subst e
      rw [ho] at hp; simp at hp; subst hp; exact hc
    · simp only [e, ite_false] at hp
      cases e2 : w.objs[j]? with
      | none => rw [e2] at hp; simp at hp
      | some q => rw [e2] at hp; simp at hp; subst hp; exact h.core j _ e2

/-- The installation of the methods does not concern the built-in classes. -/
theorem Sim.install {H : Host U} {w w' : World U} (h : Sim H w w') (c : Cls) : Sim H (install H c w) w' := by
  obtain ⟨e1, _, e3⟩ := install_frame H c w
  exact ⟨e3.trans h.v, installed_install H c w h.inst, by rw [e1]; exact h.objs, by rw [e1]; exact h.core⟩

/-- Two results that allocate the same object: the same iterator, or no object. -/
def SameAlloc : NOut → NOut → Prop
  | .iter k, .iter k' => k = k'
  | .out _, .out _ => True
  | .out _, .this => True
  | .this, .out _ => True
  | .this, .this => True
  | _, _ => False

theorem Sim.finish {H : Host U} {w w' : World U} (h : Sim H w w') (s s' : Side) (c : Cls) (i : Nat) (a b : NOut)
    (hab : SameAlloc a b) : Sim H (finish H w s c i a).1 (finish H w' s' c i b).1 := by
  cases a <;> cases b <;> simp only [SameAlloc] at hab <;> first | contradiction | exact h | skip
  subst hab
  exact h.push _ (.iter ..)

/-! ### The overriding methods write the contents as the built-in ones -/

theorem map_none_of_compact {α : Type} (l : SD α) (h : compact l = []) : (l.map fun _ => none) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp_all [compact]

/-- The overriding methods of `SvelteMap` that check their slot leave the [[MapData]] that the built-in
    method leaves. -/
theorem ovrMap_host (m : MapM) (raw : SD (Val × Val)) (s : Src) (args : List Val)
    (hm : m ≠ .iterator ∧ m ≠ .getOrInsert ∧ m ≠ .getOrInsertComputed) :
    (ovrMap m raw s args).1 = (hostMap m raw args).1 ∧ SameAlloc (ovrMap m raw s args).2.2 (hostMap m raw args).2 := by
  cases m <;> first
    | exact ⟨rfl, trivial⟩
    | exact ⟨rfl, rfl⟩
    | exact absurd rfl hm.1
    | exact absurd rfl hm.2.1
    | exact absurd rfl hm.2.2
    | skip
  simp only [ovrMap, hostMap]
  split
  · rename_i h; exact ⟨(map_none_of_compact raw h).symm, trivial⟩
  · exact ⟨rfl, trivial⟩

/-- The overriding methods of `SvelteSet` that check their slot leave the [[SetData]] that the built-in
    method leaves. -/
theorem ovrSet_host (H : Host U) (m : SetM) (raw : SD Val) (s : Src) (args : List Val) (r r' : Option SetRec)
    (hf : m = .forEach → alookup (H.own .set) m.key = some (stdSet m))
    (hm : m ∈ SetM.core) (hi : m ≠ .iterator) (hk : m ≠ .keys) :
    (ovrSet H m raw s args r).1 = (hostSet m raw args r').1 ∧
      SameAlloc (ovrSet H m raw s args r).2.2 (hostSet m raw args r').2 := by
  cases m <;> first
    | exact ⟨rfl, trivial⟩
    | exact ⟨rfl, rfl⟩
    | exact absurd rfl hi
    | exact absurd rfl hk
    | (exfalso; revert hm; decide)
    | skip
  · -- add
    simp only [ovrSet, hostSet, SSet.Ext.sdWrite]
    split
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
  · -- clear
    simp only [ovrSet, hostSet, SSet.Ext.sdWrite]
    split
    · rename_i h; exact ⟨(map_none_of_compact raw h).symm, trivial⟩
    · exact ⟨rfl, trivial⟩
  · -- forEach
    have := hf rfl
    simp only [ovrSet, this, stdSet]
    exact ⟨rfl, trivial⟩

/-! ### One operation -/

/-- An operation of the programs of `subclass_program`: the construction of a map, a set or a date with
    either class; the call of a method, through the prototype chain or taken from a built-in
    prototype; the read of an accessor; `next`; `instanceof` a built-in class; the class name. -/
def coreOp : Op → Prop
  | .new _ init => init.cls = .map ∨ init.cls = .set ∨ init.cls = .date
  | .method _ k _ => coreKey k = true
  | .get _ k => coreKey k = true
  | .call .builtin _ k _ _ => coreKey k = true
  | .next _ => True
  | .instanceof _ .builtin _ => True
  | .tag _ => True
  | _ => False

/-- The operations that call no overriding method. -/
def nativeOp : Op → Prop
  | .method _ _ _ => False
  | .get _ _ => False
  | _ => True

/-- A built-in function called in both states. -/
theorem sim_host {H : Host U} {w w' : World U} (h : Sim H w w') (c : Cls) (n : PKey) (hn : coreKey n = true) (i : Nat)
    (args : List Val) :
    Sim H (callHost H w c n i args).1 (callHost H w' c n i args).1 ∧
      (callHost H w c n i args).2 = (callHost H w' c n i args).2 := by
  -- the set record of the argument matters only to the set methods
  have hr : ∀ r r' (d : Data U), hostData H c n args r d = hostData H c n args r' d := by
    intro r r' d
    cases d <;> try rfl
    simp only [hostData]
    split
    · congr 1
      cases e : SetM.of n with
      | none => rfl
      | some m =>
        have hk : m.key = n := by
          have := List.find?_some e; simpa using this
        subst hk
        cases m <;> first | rfl | (exfalso; revert hn; decide)
    · rfl
  unfold callHost
  rw [h.contents i]
  cases hd : contents w i with
  | none => exact ⟨h, rfl⟩
  | some d =>
    simp only
    rw [hr _ none, hr (setRec w' (arg args 0)) none]
    cases hx : hostData H c n args none d with
    | none => exact ⟨h, rfl⟩
    | some x =>
      simp only
      -- the object is a map, a set or a date
      unfold contents at hd
      cases e : w.objs[i]? with
      | none => simp [e] at hd
      | some o =>
        have hc := h.core i o e
        have hg := h.get i
        rw [e] at hg
        have hcls := (hostData_cls H c n args none d)
        have hsame : x.1.cls = d.cls := by
          by_cases hh : d.cls = c
          · obtain ⟨y, hy, hy2⟩ := hcls.1 hh
            rw [hy] at hx; cases hx; exact hy2
          · rw [hcls.2 hh] at hx; cases hx
        have key : ∀ b, o.body.withData x.1 = b → Core { o with body := b } → (∀ j, o.body ≠ .uref j) →
            Sim H (setContents w i x.1) (setContents w' i x.1) := by
          intro b hb hcb hu
          have e1 : setContents w i x.1 = setBody w i b := by
            unfold setContents
            split
            · rename_i j ej; rw [e] at ej; cases ej; exact absurd rfl (hu j)
            · unfold setBody
              congr 1
              apply List.ext_getElem?
              intro n
              rw [List.getElem?_modify, List.getElem?_modify]
              by_cases hin : i = n
              · subst hin; simp [e, hb]
              · simp [hin]
          have e2 : setContents w' i x.1 = setBody w' i b.strip := by
            unfold setContents
            split
            · rename_i j ej
              rw [hg] at ej
              simp only [Option.map_some, Option.some.injEq, plainObj, Obj.mk.injEq] at ej
              cases ho : o.body <;> rw [ho] at ej <;> simp [Body.strip] at ej
              exact absurd ho (hu _)
            · unfold setBody
              congr 1
              apply List.ext_getElem?
              intro n
              rw [List.getElem?_modify, List.getElem?_modify]
              by_cases hin : i = n
              · subst hin
                simp only [hg, Option.map_some, ite_true, plainObj]
                subst hb
                cases o.body <;> cases x.1 <;> rfl
              · simp [hin]
          rw [e1, e2]
          exact h.setBody i o b e hcb
        have halloc : ∀ l, x.2 ≠ .newSet l := by
          intro l hl
          rw [← Option.some.injEq] at hl
          cases d <;> simp only [hostData] at hx <;> split at hx <;> simp only [Option.some.injEq, reduceCtorEq] at hx
          all_goals subst hx
          · split at hl
            · rename_i m _; cases m <;> simp only [hostMap, Option.some.injEq, reduceCtorEq] at hl
              all_goals (split at hl <;> simp at hl)
            · simp at hl
          · split at hl
            · rename_i m e
              have hk : m.key = n := by have := List.find?_some e; simpa using this
              subst hk
              cases m <;> first | (simp [hostSet] at hl; done) | (exfalso; revert hn; decide)
            · simp at hl
          · split at hl
            · simp only [hostDate] at hl; split at hl <;> simp at hl
            · simp at hl
          · split at hl
            · rename_i m _; cases m <;> simp [hostUrl] at hl
            · simp at hl
          · split at hl
            · simp only [hostPar] at hl; split at hl <;> simp at hl
            · simp at hl
        have fin : Sim H (setContents w i x.1) (setContents w' i x.1) →
            Sim H (finish H (setContents w i x.1) .builtin c i x.2).1 (finish H (setContents w' i x.1) .builtin c i x.2).1 ∧
            (finish H (setContents w i x.1) .builtin c i x.2).2 = (finish H (setContents w' i x.1) .builtin c i x.2).2 := by
          intro hs
          have hl := hs.length
          cases hx2 : x.2 with
          | out o => exact ⟨hs, rfl⟩
          | this => exact ⟨hs, rfl⟩
          | iter k => exact ⟨hs.finish .builtin .builtin c i _ _ rfl, by simp [finish, hl]⟩
          | newSet l => exact absurd hx2 (halloc l)
        rw [e] at hd
        cases hc with
        | map raw s =>
          simp only [Option.some.injEq] at hd; subst hd
          cases hx1 : x.1 <;> rw [hx1] at hsame <;> simp only [Data.cls, reduceCtorEq] at hsame
          rw [← hx1]
          exact fin (key _ (by rw [hx1]; rfl) (.map ..) (by simp))
        | set raw s =>
          simp only [Option.some.injEq] at hd; subst hd
          cases hx1 : x.1 <;> rw [hx1] at hsame <;> simp only [Data.cls, reduceCtorEq] at hsame
          rw [← hx1]
          exact fin (key _ (by rw [hx1]; rfl) (.set ..) (by simp))
        | date t s =>
          simp only [Option.some.injEq] at hd; subst hd
          cases hx1 : x.1 <;> rw [hx1] at hsame <;> simp only [Data.cls, reduceCtorEq] at hsame
          rw [← hx1]
          exact fin (key _ (by rw [hx1]; rfl) (.date ..) (by simp))
        | iter => simp at hd

theorem call_host_eq (H : Host U) (n : Nat) (w : World U) (c : Cls) (k : PKey) (i : Nat) (args : List Val)
    (h : coreKey k = true) : call H (n + 1) w (.host c k) i args = callHost H w c k i args := by
  have : k ≠ .toPrimitive := by intro e; subst e; simp [coreKey] at h
  cases k <;> cases c <;> first | rfl | exact absurd rfl this

theorem sim_host_call {H : Host U} {w w' : World U} (h : Sim H w w') (c : Cls) (k : PKey) (hk : coreKey k = true) (n m : Nat)
    (i : Nat) (args : List Val) :
    Sim H (call H (n + 1) w (.host c k) i args).1 (call H (m + 1) w' (.host c k) i args).1 ∧
      (call H (n + 1) w (.host c k) i args).2 = (call H (m + 1) w' (.host c k) i args).2 := by
  rw [call_host_eq H n w c k i args hk, call_host_eq H m w' c k i args hk]
  exact sim_host h c k hk i args

/-- A call of a built-in method of the object's class in the state of the built-in classes. -/
theorem host_body {H : Host U} {w w' : World U} (h : Sim H w w') (i : Nat) (o : Obj) (ho : w.objs[i]? = some o)
    (c : Cls) (k : PKey) (args : List Val) (d : Data U) (hd : contents w i = some d) (x : Data U × NOut)
    (hu : ∀ j, o.body ≠ .uref j) (hx : hostData H c k args (setRec w' (arg args 0)) d = some x) :
    callHost H w' c k i args = finish H (setBody w' i (o.body.strip.withData x.1)) .builtin c i x.2 := by
  have hg := h.get i
  rw [ho] at hg
  unfold callHost
  rw [h.contents i, hd]
  simp only [hx]
  congr 1
  unfold setContents
  split
  · rename_i j ej
    rw [hg] at ej
    simp only [Option.map_some, Option.some.injEq, plainObj, Obj.mk.injEq] at ej
    cases hb : o.body <;> rw [hb] at ej <;> simp [Body.strip] at ej
    exact absurd hb (hu _)
  · unfold setBody
    congr 1
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_modify, List.getElem?_modify]
    by_cases hin : i = n
    · subst hin; simp [hg, plainObj]
    · simp [hin]

theorem bodyOf_eq {w : World U} {i : Nat} {o : Obj} (h : w.objs[i]? = some o) : bodyOf w i = some o.body := by
  simp [bodyOf, h]

/-- An overriding method of `SvelteMap` that checks its slot, and the built-in one. -/
theorem sim_map {H : Host U} {w w' : World U} (h : Sim H w w') (i : Nat) (raw : SD (Val × Val)) (s : Src)
    (ho : w.objs[i]? = some ⟨.proto .svelte .map, .map raw (some s)⟩) (m : MapM)
    (hm : m ≠ .iterator ∧ m ≠ .getOrInsert ∧ m ≠ .getOrInsertComputed) (n : Nat) (args : List Val) :
    Sim H (call H (n + 1) w (.ovr .map m.key) i args).1 (callHost H w' .map m.key i args).1 := by
  have hof : MapM.of m.key = some m := by cases m <;> rfl
  obtain ⟨h1, h2⟩ := ovrMap_host m raw s args hm
  have e1 : call H (n + 1) w (.ovr .map m.key) i args =
      finish H (setBody w i (.map (ovrMap m raw s args).1 (some (ovrMap m raw s args).2.1))) .svelte .map i (ovrMap m raw s args).2.2 := by
    simp only [call, hof]
    cases m <;> first
      | exact absurd rfl hm.1
      | exact absurd rfl hm.2.1
      | exact absurd rfl hm.2.2
      | simp only [bodyOf_eq ho]
  have e2 := host_body h i _ ho .map m.key args (.map raw) (by simp only [contents, ho])
    (.map (hostMap m raw args).1, (hostMap m raw args).2) (by simp) (by simp only [hostData, ite_true, hof])
  rw [e1, e2]
  refine Sim.finish ?_ _ _ _ _ _ _ h2
  have := h.setBody i _ (.map (ovrMap m raw s args).1 (some (ovrMap m raw s args).2.1)) ho (.map _ (some _))
  rw [h1] at this
  simpa [Body.strip, Body.withData, h1] using this

/-- An overriding method of `SvelteSet` that checks its slot, and the built-in one. -/
theorem sim_set {H : Host U} (hs : Std H) {w w' : World U} (h : Sim H w w') (i : Nat) (raw : SD Val) (s : Src)
    (ho : w.objs[i]? = some ⟨.proto .svelte .set, .set raw (some s)⟩) (m : SetM)
    (hm : m ∈ SetM.core) (hi : m ≠ .iterator) (hk : m ≠ .keys) (n : Nat) (args : List Val) :
    Sim H (call H (n + 1) w (.ovr .set m.key) i args).1 (callHost H w' .set m.key i args).1 := by
  have hof : SetM.of m.key = some m := by cases m <;> rfl
  obtain ⟨h1, h2⟩ := ovrSet_host H m raw s args (setRec w (arg args 0)) (setRec w' (arg args 0)) (fun _ => hs.set m hm) hm hi hk
  have e1 : call H (n + 1) w (.ovr .set m.key) i args =
      finish H (setBody w i (.set (ovrSet H m raw s args (setRec w (arg args 0))).1
        (some (ovrSet H m raw s args (setRec w (arg args 0))).2.1))) .svelte .set i (ovrSet H m raw s args (setRec w (arg args 0))).2.2 := by
    simp only [call, hof]
    cases m <;> first
      | exact absurd rfl hi
      | exact absurd rfl hk
      | simp only [bodyOf_eq ho]
  have e2 := host_body h i _ ho .set m.key args (.set raw) (by simp only [contents, ho])
    (.set (hostSet m raw args (setRec w' (arg args 0))).1, (hostSet m raw args (setRec w' (arg args 0))).2) (by simp)
    (by simp only [hostData, ite_true, hof])
  rw [e1, e2]
  refine Sim.finish ?_ _ _ _ _ _ _ h2
  have := h.setBody i _ (.set (ovrSet H m raw s args (setRec w (arg args 0))).1
    (some (ovrSet H m raw s args (setRec w (arg args 0))).2.1)) ho (.set _ (some _))
  rw [h1] at this
  simpa [Body.strip, Body.withData, h1] using this

/-- A method installed on `SvelteDate.prototype`, and the built-in one. -/
theorem sim_date {H : Host U} {w w' : World U} (h : Sim H w w') (i : Nat) (t : T) (s : DSrc)
    (ho : w.objs[i]? = some ⟨.proto .svelte .date, .date t (some s)⟩) (m m' : String)
    (hp : alookup (H.own .date) (.str m) = some (.method (.str m'))) (hw : isWriting m' = isWriting m) (n : Nat) (args : List Val) :
    Sim H (call H (n + 1) w (.ovr .date (.str m)) i args).1 (callHost H w' .date (.str m') i args).1 := by
  have e1 : call H (n + 1) w (.ovr .date (.str m)) i args =
      finish H (setBody w i (.date (ovrDate H m t s args).1 (some (ovrDate H m t s args).2.1))) .svelte .date i (ovrDate H m t s args).2.2 := by
    simp only [call, bodyOf_eq ho]
  have h12 : (ovrDate H m t s args).1 = (hostDate H m' t args).1 ∧ SameAlloc (ovrDate H m t s args).2.2 (hostDate H m' t args).2 := by
    simp only [ovrDate, hostDate, hw, hp]
    split
    · exact ⟨rfl, trivial⟩
    · split <;> exact ⟨rfl, trivial⟩
  obtain ⟨h1, h2⟩ := h12
  have e2 := host_body h i _ ho .date (.str m') args (.date t) (by simp only [contents, ho])
    (.date (hostDate H m' t args).1, (hostDate H m' t args).2) (by simp) (by simp only [hostData, ite_true])
  rw [e1, e2]
  refine Sim.finish ?_ _ _ _ _ _ _ h2
  have := h.setBody i _ (.date (ovrDate H m t s args).1 (some (ovrDate H m t s args).2.1)) ho (.date _ (some _))
  rw [h1] at this
  simpa [Body.strip, Body.withData, h1] using this

/-- The result of a method call or of the read of an accessor through the prototype chain, by the property found
    (Get and Invoke of ECMA-262 differ in what they do with a function and an accessor). -/
theorem invoke_none (H : Host U) (cl) (w : World U) (i : Nat) (k : PKey) (args : List Val) (h : w.objs[i]? = none) :
    invokeW H cl w i k args = (w, .typeError) ∧ getW H cl w i k = (w, .typeError) := by
  simp [invokeW, getW, h]

/-- The property that a key of an instance of a class of `svelte/reactivity` has in the state of the
    built-in classes, when the class overrides it. -/
theorem override_host {H : Host U} (hs : Std H) (w : World U) (hi : Installed H w) (c : Cls)
    (hc : c = .map ∨ c = .set ∨ c = .date) (k : PKey) (hk : coreKey k = true) (p : Prp)
    (hp : alookup (w.sown c) k = some p) :
    (p = .fn (.ctor .svelte c) ∧ k = .str "constructor") ∨
    (c = .map ∧ ∃ m : MapM, m.key = k ∧ m ≠ .getOrInsert ∧ m ≠ .getOrInsertComputed ∧
      p = (if m = .size then .acc (.ovr .map k) none else .fn (.ovr .map k)) ∧ alookup (H.own .map) k = some (stdMap m)) ∨
    (c = .set ∧ ∃ m : SetM, m.key = k ∧ m ∈ SetM.core ∧
      p = (if m = .size then .acc (.ovr .set k) none else .fn (.ovr .set k)) ∧ alookup (H.own .set) k = some (stdSet m)) ∨
    (c = .date ∧ ∃ n n' : String, k = .str n ∧ p = .fn (.ovr .date k) ∧
      alookup (H.own .date) k = some (.method (.str n')) ∧ isWriting n' = isWriting n) := by
  have setCase : ∀ m : SetM, m.key = k → m ∈ SetM.core := by
    intro m e; subst e; cases m <;> first | decide | (exfalso; revert hk; decide)
  rcases hc with rfl | rfl | rfl
  · rw [hi.1 .map (by decide) (by decide)] at hp
    have hm := alookup_mem hp
    simp only [classBody, List.mem_cons, Prod.mk.injEq, List.mem_map] at hm
    rcases hm with ⟨e1, e2⟩ | ⟨m, hm, e1, e2⟩
    · exact Or.inl ⟨e2, e1⟩
    · refine Or.inr (Or.inl ⟨rfl, m, e1, ?_, ?_, by rw [← e2, ← e1], ?_⟩)
      · intro e; subst e; subst e1; revert hk; decide
      · intro e; subst e; subst e1; revert hk; decide
      · subst e1; exact hs.map m hm hk
  · have body : alookup (classBody .set) k = some p → ((p = .fn (.ctor .svelte .set) ∧ k = .str "constructor") ∨
        ∃ m : SetM, m.key = k ∧ p = (if m = .size then .acc (.ovr .set k) none else .fn (.ovr .set k))) := fun hp => by
      have hm := alookup_mem hp
      simp only [classBody, List.mem_cons, Prod.mk.injEq, List.mem_map] at hm
      rcases hm with ⟨e1, e2⟩ | ⟨m, hm, e1, e2⟩
      · exact Or.inl ⟨e2, e1⟩
      · exact Or.inr ⟨m, e1, by rw [← e2, ← e1]⟩
    have all : (p = .fn (.ctor .svelte .set) ∧ k = .str "constructor") ∨ ∃ m : SetM, m.key = k ∧
          p = (if m = .size then .acc (.ovr .set k) none else .fn (.ovr .set k)) := by
      rw [hi.2.1] at hp
      split at hp
      · rw [installSet_lookup] at hp
        split at hp
        · rename_i m e
          have e1 := List.find?_some e
          have e2 := List.mem_of_find?_eq_some e
          simp only [decide_eq_true_eq] at e1
          cases hp
          refine Or.inr ⟨m, e1, ?_⟩
          have : m ≠ .size := by intro e; subst e; revert e2; decide
          rw [ite_eq_right this, e1]
        · exact body hp
      · exact body hp
    rcases all with h | ⟨m, e1, e2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, m, e1, setCase m e1, e2, e1 ▸ hs.set m (setCase m e1)⟩))
  · have body : alookup (classBody .date) k = some p → p = .fn (.ctor .svelte .date) ∧ k = .str "constructor" := fun hp => by
      have hm := alookup_mem hp
      simp only [classBody, List.mem_singleton, Prod.mk.injEq] at hm
      exact ⟨hm.2, hm.1⟩
    rw [hi.2.2] at hp
    split at hp
    · rw [installDate_lookup] at hp
      split at hp
      · rename_i n
        split at hp
        · rename_i hn
          cases hp
          obtain ⟨q, hq⟩ := alookup_isSome.mpr hn.1
          obtain ⟨n', e, hw⟩ := hs.date n q hq hn.2
          subst e
          exact Or.inr (Or.inr (Or.inr ⟨rfl, n, n', rfl, rfl, hq, hw⟩))
        · exact Or.inl (body hp)
      · exact Or.inl (body hp)
    · exact Or.inl (body hp)

/-- A property found on a built-in prototype, called or read, in both states. -/
theorem sim_hostProp {H : Host U} (hs : Std H) {w w' : World U} (h : Sim H w w') (c : Cls) (k : PKey)
    (hk : coreKey k = true) (p : HPrp) (hp : alookup (H.own c) k = some p) (i : Nat) (args : List Val) (n : Nat) :
    (∀ g, p.toPrp c = .fn g → Sim H (call H (n + 1) w g i args).1 (call H (n + 1) w' g i args).1 ∧
      (call H (n + 1) w g i args).2 = (call H (n + 1) w' g i args).2) ∧
    (∀ g s, p.toPrp c = .acc g s → Sim H (call H (n + 1) w g i args).1 (call H (n + 1) w' g i args).1 ∧
      (call H (n + 1) w g i args).2 = (call H (n + 1) w' g i args).2) := by
  have hc := hs.core c k p hp hk
  cases p with
  | method m => simp only at hc; exact ⟨fun g e => by cases e; exact sim_host_call h c m hc _ _ i args, fun g s e => by cases e⟩
  | accessor m b => simp only at hc; exact ⟨fun g e => (by cases e), fun g s e => by cases e; exact sim_host_call h c m hc _ _ i args⟩
  | constructor => exact ⟨fun g e => by cases e; exact ⟨h, rfl⟩, fun g s e => by cases e⟩
  | tag => exact ⟨fun g e => (by cases e), fun g s e => by cases e⟩

theorem core_proto {o : Obj} (h : Core o) : (∃ s c, o.proto = .proto s c ∧ (c = .map ∨ c = .set ∨ c = .date)) ∨ ∃ c, o.proto = .iter c := by
  cases h with
  | map => exact Or.inl ⟨_, _, rfl, Or.inl rfl⟩
  | set => exact Or.inl ⟨_, _, rfl, Or.inr (Or.inl rfl)⟩
  | date => exact Or.inl ⟨_, _, rfl, Or.inr (Or.inr rfl)⟩
  | iter => exact Or.inr ⟨_, rfl⟩

theorem lookup_iter (H : Host U) (w w' : World U) (c : Cls) (k : PKey) :
    lookup H w (.iter c) k = lookup H w' (.iter c) k ∧ ∀ f, lookup H w (.iter c) k ≠ some (.fn f) ∧
      ∀ s, lookup H w (.iter c) k ≠ some (.acc f s) := by
  simp only [lookup, P.chain, P.chainN, P.link, List.findSome?, ownProp]
  cases c <;> cases k <;> simp

/-- An operation on an object through its prototype chain, in both states. -/
theorem sim_method {H : Host U} (hs : Std H) {w w' : World U} (h : Sim H w w') (i : Nat) (k : PKey) (hk : coreKey k = true)
    (args : List Val) :
    Sim H (invokeW H (call H depth) w i k args).1 (invokeW H (call H depth) w' i k args).1 ∧
    Sim H (getW H (call H depth) w i k).1 (getW H (call H depth) w' i k).1 := by
  have hg := h.get i
  cases ho : w.objs[i]? with
  | none =>
    rw [ho] at hg
    obtain ⟨a, b⟩ := invoke_none H (call H depth) w i k args ho
    obtain ⟨a', b'⟩ := invoke_none H (call H depth) w' i k args hg
    rw [a, b, a', b']; exact ⟨h, h⟩
  | some o =>
    rw [ho] at hg
    simp only [Option.map_some] at hg
    have hco := h.core i o ho
    -- the property found on the built-in prototype, in both states
    have builtinCase : ∀ c, lookup H w o.proto k = (alookup (H.own c) k).map (HPrp.toPrp c) →
        lookup H w' (plainObj o).proto k = (alookup (H.own c) k).map (HPrp.toPrp c) →
        Sim H (invokeW H (call H depth) w i k args).1 (invokeW H (call H depth) w' i k args).1 ∧
        Sim H (getW H (call H depth) w i k).1 (getW H (call H depth) w' i k).1 := by
      intro c l1 l2
      simp only [invokeW, getW, ho, hg, l1, l2]
      cases hp : alookup (H.own c) k with
      | none => exact ⟨h, h⟩
      | some p =>
        have a := sim_hostProp hs h c k hk p hp i args 4
        have b := sim_hostProp hs h c k hk p hp i [] 4
        simp only [Option.map_some]
        cases hq : p.toPrp c with
        | fn g => exact ⟨(a.1 g hq).1, h⟩
        | acc g s => exact ⟨h, (b.2 g s hq).1⟩
        | tag => exact ⟨h, h⟩
    rcases core_proto hco with ⟨s, c, hpr, hc⟩ | ⟨c, hpr⟩
    · have hpr' : (plainObj o).proto = .proto .builtin c := by simp [plainObj, hpr]
      have l2 : lookup H w' (plainObj o).proto k = (alookup (H.own c) k).map (HPrp.toPrp c) := by rw [hpr', lookup_builtin]
      cases s with
      | builtin => exact builtinCase c (by rw [hpr, lookup_builtin]) l2
      | svelte =>
        cases hso : alookup (w.sown c) k with
        | none => exact builtinCase c (by rw [hpr, lookup_svelte, hso]; rfl) l2
        | some p =>
          have l1 : lookup H w o.proto k = some p := by rw [hpr, lookup_svelte, hso]; rfl
          rcases override_host hs w h.inst c hc k hk p hso with ⟨rfl, rfl⟩ | ⟨rfl, m, e1, e2, e3, e4, e5⟩ | ⟨rfl, m, e1, e2, e4, e5⟩ |
              ⟨rfl, n, n', e1, e2, e3, e4⟩
          · rw [hs.ctor c] at l2
            simp only [invokeW, getW, ho, hg, l1, l2]
            exact ⟨h, h⟩
          · -- SvelteMap
            obtain ⟨raw, sr, hbo⟩ : ∃ raw sr, o = ⟨.proto .svelte .map, .map raw (some sr)⟩ := by
              cases hco with
              | map raw s => cases s with
                | none => simp [sideOfSrc] at hpr
                | some s => exact ⟨raw, s, rfl⟩
              | set => simp at hpr
              | date => simp at hpr
              | iter => simp at hpr
            subst hbo
            subst e1
            rw [e5] at l2
            by_cases hsz : m = .size
            · subst hsz
              simp only [ite_true] at e4; subst e4
              simp only [stdMap, ite_true, Option.map_some, HPrp.toPrp] at l2
              simp only [invokeW, getW, ho, hg, l1, l2]
              refine ⟨h, ?_⟩
              rw [show depth = 4 + 1 from rfl, call_host_eq H 4 w' .map _ i [] (by decide)]
              exact sim_map h i raw sr ho .size (by decide) 4 []
            · simp only [hsz, ite_false] at e4; subst e4
              by_cases hit : m = .iterator
              · subst hit
                simp only [stdMap, reduceCtorEq, ite_false, ite_true, Option.map_some, HPrp.toPrp] at l2
                simp only [invokeW, getW, ho, hg, l1, l2]
                refine ⟨?_, h⟩
                have hl : lookup H w (.proto .svelte .map) (.str "entries") = some (.fn (.ovr .map (.str "entries"))) :=
                  sown_iter H w h.inst .map _ (Or.inl rfl) (by simp [iterKeys])
                have e : call H depth w (.ovr .map MapM.iterator.key) i args = call H 4 w (.ovr .map (.str "entries")) i [] :=
                  methodStep H w i (.str "entries") [] _ _ ho hl 4
                rw [e, show depth = 4 + 1 from rfl, call_host_eq H 4 w' .map _ i args (by decide)]
                have a := sim_map h i raw sr ho .entries (by decide) 3 []
                exact a
              · simp only [stdMap, hsz, hit, ite_false, Option.map_some, HPrp.toPrp] at l2
                simp only [invokeW, getW, ho, hg, l1, l2]
                refine ⟨?_, h⟩
                rw [show depth = 4 + 1 from rfl, call_host_eq H 4 w' .map _ i args hk]
                exact sim_map h i raw sr ho m ⟨hit, e2, e3⟩ 4 args
          · -- SvelteSet
            obtain ⟨raw, sr, hbo⟩ : ∃ raw sr, o = ⟨.proto .svelte .set, .set raw (some sr)⟩ := by
              cases hco with
              | set raw s => cases s with
                | none => simp [sideOfSrc] at hpr
                | some s => exact ⟨raw, s, rfl⟩
              | map => simp at hpr
              | date => simp at hpr
              | iter => simp at hpr
            subst hbo
            subst e1
            rw [e5] at l2
            by_cases hsz : m = .size
            · subst hsz
              simp only [ite_true] at e4; subst e4
              simp only [stdSet, ite_true, Option.map_some, HPrp.toPrp] at l2
              simp only [invokeW, getW, ho, hg, l1, l2]
              refine ⟨h, ?_⟩
              rw [show depth = 4 + 1 from rfl, call_host_eq H 4 w' .set _ i [] (by decide)]
              exact sim_set hs h i raw sr ho .size (by decide) (by decide) (by decide) 4 []
            · simp only [hsz, ite_false] at e4; subst e4
              have hv : ∀ args n args', Sim H (call H (n + 1) w (.ovr .set (.str "values")) i args).1
                  (callHost H w' .set (.str "values") i args').1 := by
                intro args n args'
                exact sim_set hs h i raw sr ho .values (by decide) (by decide) (by decide) n args
              have hl : ∀ k ∈ iterKeys, lookup H w (.proto .svelte .set) k = some (.fn (.ovr .set k)) :=
                fun k hk => sown_iter H w h.inst .set _ (Or.inr rfl) hk
              have ek : ∀ n args, call H (n + 1) w (.ovr .set (.str "keys")) i args = call H n w (.ovr .set (.str "values")) i [] :=
                fun n args => methodStep H w i (.str "values") [] _ _ ho (hl _ (by simp [iterKeys])) n
              by_cases hit : m = .iterator ∨ m = .keys
              · simp only [stdSet, hsz, hit, ite_false, ite_true, Option.map_some, HPrp.toPrp] at l2
                simp only [invokeW, getW, ho, hg, l1, l2]
                refine ⟨?_, h⟩
                rw [show depth = 4 + 1 from rfl, call_host_eq H 4 w' .set _ i args (by decide)]
                rcases hit with rfl | rfl
                · have e : call H (4 + 1) w (.ovr .set SetM.iterator.key) i args = call H 4 w (.ovr .set (.str "keys")) i [] :=
                    methodStep H w i (.str "keys") [] _ _ ho (hl _ (by simp [iterKeys])) 4
                  rw [e, ek 3]
                  exact hv [] 2 args
                · have e := ek 4 args
                  simp only [SetM.key]
                  rw [e]
                  exact hv [] 3 args
              · simp only [stdSet, hsz, hit, ite_false, Option.map_some, HPrp.toPrp] at l2
                simp only [invokeW, getW, ho, hg, l1, l2]
                refine ⟨?_, h⟩
                rw [show depth = 4 + 1 from rfl, call_host_eq H 4 w' .set _ i args hk]
                exact sim_set hs h i raw sr ho m e2 (fun e => hit (Or.inl e)) (fun e => hit (Or.inr e)) 4 args
          · -- SvelteDate
            obtain ⟨t, sr, hbo⟩ : ∃ t sr, o = ⟨.proto .svelte .date, .date t (some sr)⟩ := by
              cases hco with
              | date t s => cases s with
                | none => simp [sideOfSrc] at hpr
                | some s => exact ⟨t, s, rfl⟩
              | map => simp at hpr
              | set => simp at hpr
              | iter => simp at hpr
            subst hbo
            have hcn : coreKey (.str n') = true := hs.core .date k _ e3 hk
            subst e1
            rw [e3] at l2
            subst e2
            simp only [Option.map_some, HPrp.toPrp] at l2
            simp only [invokeW, getW, ho, hg, l1, l2]
            refine ⟨?_, h⟩
            rw [show depth = 4 + 1 from rfl, call_host_eq H 4 w' .date _ i args hcn]
            exact sim_date h i t sr ho n n' e3 e4 4 args
    · have hpr' : (plainObj o).proto = .iter c := by simp [plainObj, hpr]
      obtain ⟨a, b⟩ := lookup_iter H w w' c k
      simp only [invokeW, getW, ho, hg, hpr, hpr', ← a]
      cases hl : lookup H w (.iter c) k with
      | none => exact ⟨h, h⟩
      | some p => cases p with
        | fn f => exact absurd hl (b f).1
        | acc f s => exact absurd hl ((b f).2 s)
        | tag => exact ⟨h, h⟩

theorem tag_sown {H : Host U} {w : World U} (hi : Installed H w) (c : Cls) (hc : c = .map ∨ c = .set ∨ c = .date) :
    alookup (w.sown c) .toStringTag = none := by
  rcases hc with rfl | rfl | rfl
  · rw [hi.1 .map (by decide) (by decide)]; rfl
  · rw [hi.2.1]
    split
    · rw [installSet_lookup]; rfl
    · rfl
  · rw [hi.2.2]
    split
    · rw [installDate_lookup]; rfl
    · rfl

/-- One operation in both states. -/
theorem sim_step {H : Host U} (hs : Std H) {w w' : World U} (h : Sim H w w') (o : Op) (hc : coreOp o) :
    Sim H (step H w o).1 (step H w' o.builtin).1 ∧ (nativeOp o → (step H w o).2 = (step H w' o.builtin).2) := by
  have hl := h.length
  cases o with
  | new s init =>
    simp only [coreOp] at hc
    simp only [step, Op.builtin, sideOf_client h.v]
    cases init with
    | map l =>
      refine ⟨?_, fun _ => by simp [construct, hl]⟩
      cases s
      · exact h.push _ (.map _ none)
      · exact h.push _ (.map _ (some _))
    | set l =>
      refine ⟨?_, fun _ => by simp [construct, hl]⟩
      cases s
      · exact h.push _ (.set _ none)
      · exact (h.push _ (.set _ (some _))).install .set
    | date l =>
      refine ⟨?_, fun _ => by simp [construct, hl]⟩
      cases s
      · exact h.push _ (.date _ none)
      · exact (h.push _ (.date _ (some _))).install .date
    | url => simp [Init.cls] at hc
    | params => simp [Init.cls] at hc
  | method i k args => exact ⟨(sim_method hs h i k hc args).1, fun h => absurd h id⟩
  | get i k => exact ⟨(sim_method hs h i k hc []).2, fun h => absurd h id⟩
  | set => exact absurd hc id
  | callSet => exact absurd hc id
  | query => exact absurd hc id
  | own => exact absurd hc id
  | names => exact absurd hc id
  | typeof => exact absurd hc id
  | current => exact absurd hc id
  | protoOf => exact absurd hc id
  | call s c k i args =>
    cases s with
    | svelte => exact absurd hc id
    | builtin =>
      simp only [coreOp] at hc
      simp only [step, Op.builtin, sideOf, ownProp]
      cases hp : alookup (H.own c) k with
      | none => exact ⟨h, fun _ => rfl⟩
      | some p =>
        have a := sim_hostProp hs h c k hc p hp i args 4
        simp only [Option.map_some]
        cases hq : p.toPrp c with
        | fn g => exact ⟨(a.1 g hq).1, fun _ => (a.1 g hq).2⟩
        | acc g s => exact ⟨(a.2 g s hq).1, fun _ => (a.2 g s hq).2⟩
        | tag => exact ⟨h, fun _ => rfl⟩
  | instanceof i s c =>
    cases s with
    | svelte => exact absurd hc id
    | builtin =>
      refine ⟨h, fun _ => ?_⟩
      simp only [step, Op.builtin, sideOf, instanceOf, h.get i]
      cases ho : w.objs[i]? with
      | none => rfl
      | some o =>
        simp only [Option.map_some]
        rcases core_proto (h.core i o ho) with ⟨s, c', e, _⟩ | ⟨c', e⟩
        · simp [plainObj, e, mem_chain]
        · simp [plainObj, e]
  | tag i =>
    refine ⟨h, fun _ => ?_⟩
    simp only [step, Op.builtin, h.get i]
    cases ho : w.objs[i]? with
    | none => rfl
    | some o =>
      simp only [Option.map_some, tagOf]
      have hco := h.core i o ho
      rcases core_proto hco with ⟨s, c', e, hc'⟩ | ⟨c', e⟩
      · have e2 : lookup H w o.proto .toStringTag = lookup H w' (plainObj o).proto .toStringTag := by
          rw [show (plainObj o).proto = .proto .builtin c' by simp [plainObj, e], e, lookup_builtin]
          cases s with
          | builtin => rw [lookup_builtin]
          | svelte => rw [lookup_svelte, tag_sown h.inst c' hc']; rfl
        rw [e2]
        cases hco <;> rfl
      · rw [show (plainObj o).proto = .iter c' by simp [plainObj, e], e, (lookup_iter H w w' c' _).1]
        cases hco <;> rfl
  | next i =>
    simp only [step, Op.builtin, nextOp, bodyOf, h.get i]
    cases ho : w.objs[i]? with
    | none => exact ⟨h, fun _ => rfl⟩
    | some o =>
      have hco := h.core i o ho
      cases hco with
      | map => exact ⟨h, fun _ => rfl⟩
      | set => exact ⟨h, fun _ => rfl⟩
      | date => exact ⟨h, fun _ => rfl⟩
      | iter c j k it =>
        simp only [Option.map_some, plainObj, Body.strip, h.contents j]
        cases contents w j with
        | none => exact ⟨h, fun _ => rfl⟩
        | some d =>
          cases d with
          | map raw => exact ⟨h.setBody i _ _ ho (.iter ..), fun _ => rfl⟩
          | set raw => exact ⟨h.setBody i _ _ ho (.iter ..), fun _ => rfl⟩
          | _ => exact ⟨h, fun _ => rfl⟩

/-! ### Whole programs -/

theorem sim_run {H : Host U} (hs : Std H) : ∀ (ops : List Op) (w w' : World U), Sim H w w' → (∀ o ∈ ops, coreOp o) →
    ∀ (n : Nat) o, ops[n]? = some o → nativeOp o → (run H w ops).2[n]? = (run H w' (ops.map Op.builtin)).2[n]?
  | [], _, _, _, _ => fun n o h => by simp at h
  | o :: os, w, w', h, hc => fun n p hp hn => by
    obtain ⟨h1, h2⟩ := sim_step hs h o (hc o (by simp))
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      simp only [run, List.map_cons, List.getElem?_cons_zero, h2 hn]
    | succ n =>
      simp only [List.getElem?_cons_succ] at hp
      simp only [run, List.map_cons, List.getElem?_cons_succ]
      exact sim_run hs os _ _ h1 (fun q hq => hc q (by simp [hq])) n p hp hn

/-- lib.reactivity.builtins.subclass (the built-in methods called with `Function.prototype.call`), for
    whole programs over `SvelteMap`, `SvelteSet` and `SvelteDate` in the client variant. A program
    creates such objects and built-in ones, calls their methods and reads their accessors, the
    overriding ones through the prototype chain and the built-in ones with any object as the this
    value, and calls `next` of iterators, in any order. At every operation that calls no overriding
    method, it sees exactly what the program sees that uses `Map`, `Set` and `Date`: the built-in
    methods operate on the contents that the built-in object would have after the same calls. The
    results of the overriding methods can differ after a write by a built-in method, which writes no
    source. `Std` (the host has the methods of ECMA-262) is decided by `stdB`. -/
theorem subclass_program (H : Host U) (hs : Std H) (ops : List Op) (hc : ∀ o ∈ ops, coreOp o) (n : Nat) (o : Op)
    (ho : ops[n]? = some o) (hn : nativeOp o) :
    (run H (World.init .client) ops).2[n]? = (run H (World.init .client) (ops.map Op.builtin)).2[n]? :=
  sim_run hs ops _ _ ⟨rfl, installed_init H .client, rfl, fun i o h => by simp [World.init] at h⟩ hc n o ho hn

end Pkg20StdlibReactivity01
end SvelteStdlib
