/-
  Annex D (SvelteRender), package 05-derived-effects-01: the value of a component export that is a
  derived (derived.export.instance-specifier, the second sentence; sec-component-instance-exports).

  The instance exports object of a component has, for each export specifier of the instance script
  whose exported name is not `default`, a property whose read is a read of the signal of the
  exported binding (source.interface.instance-export-value): `readExport` performs `Get`
  (sec-get) of the extended machine (`SvelteReactivity.XM.get`). The specifiers are read from the
  abstract syntax of the script (`SvelteCore.TopLevelItem`).
-/
import SvelteCore.Script
import SvelteReactivity.MachineBase

namespace SvelteRender.Pkg05DerivedEffects01

open SvelteCore SvelteReactivity SvelteReactivity.XM

/-- The pairs (exported name, signal) of the export specifiers of a script
    (InstanceExports step 2.d, sec-instanceexports), where `env` gives the signal of each state or
    derived variable of the instance scope. A type-only specifier exports nothing, and a specifier
    with the exported name `default` is an early error (source.export.default-specifier). -/
def exportsObject (body : List TopLevelItem) (env : String → Option Sig) : List (String × Sig) :=
  body.flatMap fun
    | .exportNamed specs none _ => specs.filterMap (fun x =>
        if x.typeOnly || x.exported == "default" then none
        else (env x.localName).map (fun s => (x.exported, s)))
    | _ => []

variable {V X R : Type} [Inhabited V] [DecidableEq V]

/-- A read of the property `n` of the instance exports object (sec-component-instance-exports): a
    getter that performs `Get` of the signal of the binding, in the state of the time of the read.
    Absent if the object has no property `n`. -/
def readExport (g : XGraph V X R) (obj : List (String × Sig)) (n : String) (st : DS V X R) :
    Option (DS V X R × Except X V) :=
  (obj.find? (fun e => e.1 == n)).map (fun e => XM.get g e.2 st)

/-- The script has the specifier `export { l as n }`, which is not type-only
    (sec-instanceexports). -/
def HasSpecifier (body : List TopLevelItem) (l n : String) : Prop :=
  ∃ specs code, .exportNamed specs none code ∈ body ∧
    ∃ x ∈ specs, x.localName = l ∧ x.exported = n ∧ x.typeOnly = false

theorem find_unique {l : List (String × Sig)} {n : String} {s : Sig} (hn : (l.map (·.1)).Nodup)
    (h : (n, s) ∈ l) : l.find? (fun e => e.1 == n) = some (n, s) := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have : (a.1 == n) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun he => hn.1 _ h he.symm
      rw [List.find?_cons, this]
      exact ih hn.2 h

/-- The property of an export specifier reads the signal of its local name: reading it is `Get` of
    the derived (derived.export.instance-specifier: "as by `Get`"). Exported names are distinct in
    every module (ECMA-262, early errors of ModuleItemList). -/
theorem read_is_get {body : List TopLevelItem} {env : String → Option Sig} {l n : String} {s : Sig}
    (h : HasSpecifier body l n) (hd : n ≠ "default") (he : env l = some s)
    (hu : ((exportsObject body env).map (·.1)).Nodup) (g : XGraph V X R) (st : DS V X R) :
    readExport g (exportsObject body env) n st = some (XM.get g s st) := by
  obtain ⟨specs, code, hb, x, hx, rfl, rfl, ht⟩ := h
  have hm : (x.exported, s) ∈ exportsObject body env :=
    List.mem_flatMap.mpr ⟨_, hb, List.mem_filterMap.mpr ⟨x, hx, by simp [ht, hd, he]⟩⟩
  simp only [readExport, find_unique hu hm, Option.map_some]

/-- **[derived.export.instance-specifier]**, the value: in every state that the machine reaches by
    writes of sources, assignments to deriveds and reads (`DReach`), with no flush in between, a
    read of the property of an export specifier whose local name is the derived `j`
    * returns what `Get` of `j` returns, and leaves the sources as they are;
    * after it `j` is up to date, and, when `j` is not assigned, the value is the result of its
      function on the current values of the signals that it reads. -/
theorem export_value {body : List TopLevelItem} {env : String → Option Sig} {l n : String} {j : Nat}
    (h : HasSpecifier body l n) (hd : n ≠ "default") (he : env l = some (.der j))
    (hu : ((exportsObject body env).map (·.1)).Nodup) {g : XGraph V X R} (hg : g.Acyclic)
    {st : DS V X R} (hr : DReach g st) :
    ∃ st' v, readExport g (exportsObject body env) n st = some (st', v) ∧
      XM.get g (.der j) st = (st', v) ∧ st'.sval = st.sval ∧ fresh st' (.der j) ∧
      (st'.asg j = false → v = (g.fn j).eval st'.cur (oracleR (st'.ureads j))) := by
  have hi := (dreach_inv g hg hr).1
  have hok := upd_ok g hg j st hi
  refine ⟨_, _, read_is_get h hd he hu g st, rfl, hok.mono.frame.sval, hok.fresh, fun ha => ?_⟩
  have hc := (consistency g hok.mono.inv hok.fresh ha).1
  simp only [DS.cur, hc, Option.getD_some]

/-- **[derived.export.instance-specifier]**, each read is current: for deriveds whose functions only
    read signals and are not assigned, a read of the property after any writes returns the meaning
    of the derived for the values that the sources have at that time (`trueVal`), whatever was
    read before. -/
theorem export_current {body : List TopLevelItem} {env : String → Option Sig} {l n : String}
    {j : Nat} (h : HasSpecifier body l n) (hd : n ≠ "default") (he : env l = some (.der j))
    (hu : ((exportsObject body env).map (·.1)).Nodup) {bg : Graph V} (hbg : bg.Acyclic)
    {se : V → V → Bool} {stale : R} {ie : R → Bool} {st : DS V X R}
    (hr : DReach (ofBase bg se stale ie) st) (hna : ∀ k, st.asg k = false) :
    (readExport (ofBase bg se stale ie) (exportsObject body env) n st).map (·.2) =
      some (.ok (trueVal bg st.src (.der j))) := by
  rw [read_is_get h hd he hu]
  simp only [Option.map_some]
  rw [get_agree hbg (dreach_inv _ (ofBase_acyclic hbg se stale ie) hr).1 hna]

end SvelteRender.Pkg05DerivedEffects01
