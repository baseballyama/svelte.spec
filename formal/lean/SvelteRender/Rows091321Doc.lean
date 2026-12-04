/-
  Annex D.6 (SvelteRender), area rows-09-13-21: the shown content of the machine of removable
  units (`MotionUnits.lean`) is a function of the current values of the variables.

  The machine updates its tree incrementally: UpdateBranchSlot (sec-updatebranchslot) resumes,
  creates and pauses the units of `#if`, `#key` and `<svelte:element>` blocks, the update of a
  keyed each block (sec-createeachblock step 3) resumes, keeps, pauses and creates items, the sweep
  (sec-outros) destroys finished units, and the frames and the resolution of promises run
  transitions. `DocL σ ns is` says that the *shown* units of the tree `is` (those not being
  removed, `onU`) are exactly those that the template `ns` selects for the values `σ`: one unit
  with key `[1]` for a truthy `#if` condition and none for a falsy one (if.select), one unit with
  the current key for a `#key` block (key.initial), a unit with the current tag for a truthy tag
  of `<svelte:element>` and none for a falsy one (svelte-element.create, svelte-element.falsy),
  and for a keyed each block one shown item per element of the list, with that element as its key
  (each.render), recursively in the content of every shown unit. Units being
  removed may be anywhere; they are the outros of sec-outros.

  `kreach_doc` proves that `DocL` holds, for the current values, on every state that `mount`,
  flushes, animation frames (`frameF`) and the resolution of promises reach, as long as the lists of
  the each blocks have no duplicate keys (`KReach`; a duplicate key is a runtime error,
  each.key.duplicate) and the template has no `later` content and no block inside the body of an
  each block (`DocT`). The last condition is needed: the update of a keyed each block resumes an
  item without updating its content (`eachUpd`, step 3.d.v.2 of sec-createeachblock), while
  ResumeEffect (sec-resumeeffect, reactivity.effect.resume) schedules the resumed effects that are
  dirty, so that a block inside a resumed item whose condition changed while it was paused is
  updated in the same flush; the machine leaves it stale until the next flush. This is a defect of
  the model, not of the specification (the reference implementation follows
  reactivity.effect.resume); see sec-annex-d-render-rows-091321-doc.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-091321-doc.
-/
import SvelteRender.Rows091321DocEnv

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender
namespace MotionU
namespace Doc

open Lean.Grind
open Rows091321 Live Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## The shown content of a tree -/

/-- The shown units of a block: those that are not being removed (sec-outros, the units whose
    [[Outroing]] is false in sec-updatebranchslot). -/
def onU (us : List IUnit) : List IUnit := us.filter (fun u => u.st == .on)

/-- **The shown content is the content that the template selects for the values `σ`**
    (sec-instantiatefragment; if.select, if.truthiness, key.initial, svelte-element.create,
    svelte-element.falsy, each.render): see the header of this file. A `later`
    node is outside this relation (`DocT` excludes it). -/
def DocL (σ : Nat → Val) : List UNode → List INode → Prop
  | [], is => is = []
  | .el _ _ _ _ kT :: rT, .el _ _ kids :: rest => DocL σ kT kids ∧ DocL σ rT rest
  | .ifb _ v kT :: rT, .slot _ us :: rest =>
    (onU us).map IUnit.key = (if truthy (σ v) then [[1]] else []) ∧
      (∀ u ∈ onU us, DocL σ kT u.kids) ∧ DocL σ rT rest
  | .keyb _ v kT :: rT, .slot _ us :: rest =>
    (onU us).map IUnit.key = [σ v] ∧ (∀ u ∈ onU us, DocL σ kT u.kids) ∧ DocL σ rT rest
  | .each _ v body :: rT, .slot _ us :: rest =>
    List.Perm ((onU us).map IUnit.key) ((σ v).map (fun k => [k])) ∧ (∀ u ∈ onU us, DocL σ body u.kids) ∧ DocL σ rT rest
  | .dyn _ v _ _ kT :: rT, .slot _ us :: rest =>
    (onU us).map IUnit.key = (if truthy (σ v) then [σ v] else []) ∧
      (∀ u ∈ onU us, ∃ iid ms kids, u.kids = [.el iid ms kids] ∧ DocL σ kT kids) ∧ DocL σ rT rest
  | .nested :: rT, .slot _ us :: rest => us = [] ∧ DocL σ rT rest
  | _, _ => False

/-- **The units of every block have distinct keys** (sec-updatebranchslot step 1: a branch slot
    has at most one branch per key; sec-createeachblock step 3.d.v: at most one item per key), at
    every depth, also inside units that are being removed. -/
def KDL : List UNode → List INode → Prop
  | .el _ _ _ _ kT :: rT, .el _ _ kids :: rest => KDL kT kids ∧ KDL rT rest
  | .ifb _ _ kT :: rT, .slot _ us :: rest =>
    (us.map IUnit.key).Nodup ∧ (∀ u ∈ us, KDL kT u.kids) ∧ KDL rT rest
  | .keyb _ _ kT :: rT, .slot _ us :: rest =>
    (us.map IUnit.key).Nodup ∧ (∀ u ∈ us, KDL kT u.kids) ∧ KDL rT rest
  | .each _ _ body :: rT, .slot _ us :: rest =>
    (us.map IUnit.key).Nodup ∧ (∀ u ∈ us, KDL body u.kids) ∧ KDL rT rest
  | .dyn _ _ _ _ kT :: rT, .slot _ us :: rest =>
    (us.map IUnit.key).Nodup ∧ (∀ u ∈ us, ∀ iid ms kids, u.kids = [.el iid ms kids] → KDL kT kids) ∧ KDL rT rest
  | .nested :: rT, .slot _ _ :: rest => KDL rT rest
  | _, _ => True

/-- Content of elements only (no block, sec-instantiatefragment): the content that `DocL`
    constrains by its shape alone. -/
def FlatL : List UNode → Bool
  | [] => true
  | .el _ _ _ _ kids :: rest => FlatL kids && FlatL rest
  | _ :: _ => false

/-- The templates of the theorems of this file: no `later` content (transition.intro.async), and
    the body of every each block is made of elements only (see the header). -/
def DocT : List UNode → Bool
  | [] => true
  | .el _ _ _ _ kids :: rest => DocT kids && DocT rest
  | .ifb _ _ kids :: rest => DocT kids && DocT rest
  | .keyb _ _ kids :: rest => DocT kids && DocT rest
  | .each _ _ body :: rest => FlatL body && DocT rest
  | .dyn _ _ _ _ kids :: rest => DocT kids && DocT rest
  | .later _ :: _ => false
  | .nested :: rest => DocT rest

/-- The variables of the each blocks of a template (sec-createeachblock). -/
def eachVarsL : List UNode → List Nat
  | [] => []
  | .el _ _ _ _ kids :: rest => eachVarsL kids ++ eachVarsL rest
  | .ifb _ _ kids :: rest => eachVarsL kids ++ eachVarsL rest
  | .keyb _ _ kids :: rest => eachVarsL kids ++ eachVarsL rest
  | .each _ v _ :: rest => v :: eachVarsL rest
  | .dyn _ _ _ _ kids :: rest => eachVarsL kids ++ eachVarsL rest
  | .later kids :: rest => eachVarsL kids ++ eachVarsL rest
  | .nested :: rest => eachVarsL rest

/-- The lists of the each blocks have no duplicate keys (each.key.duplicate: a duplicate is a
    runtime error, after which the reference implementation's content is implementation-defined,
    sec-createeachblock). -/
def KeysND (σ : Nat → Val) (ns : List UNode) : Prop := ∀ v ∈ eachVarsL ns, (σ v).Nodup

@[simp] theorem st_mk (k : Val) (s : USt) (g : Option Nat) (ks : List INode) : (IUnit.mk k s g ks).st = s := rfl
@[simp] theorem key_mk (k : Val) (s : USt) (g : Option Nat) (ks : List INode) : (IUnit.mk k s g ks).key = k := rfl
@[simp] theorem kids_mk (k : Val) (s : USt) (g : Option Nat) (ks : List INode) : (IUnit.mk k s g ks).kids = ks := rfl
@[simp] theorem grp_mk (k : Val) (s : USt) (g : Option Nat) (ks : List INode) : (IUnit.mk k s g ks).grp = g := rfl

theorem var_eq {S S' : UState F} (h : S'.env = S.env) : S'.var = S.var := by
  funext v; simp [UState.var, h]

/-! ## Content of elements only -/

theorem flat_doc (σ : Nat → Val) : ∀ (ns : List UNode) (is : List INode), FlatL ns = true → ConfL ns is →
    DocL σ ns is ∧ KDL ns is
  | [], is, _, hc => by simp only [ConfL] at hc; subst hc; exact ⟨by simp [DocL], by simp [KDL]⟩
  | .el _ _ _ _ kT :: rT, [], _, hc => by simp [ConfL] at hc
  | .el _ _ _ _ kT :: rT, .el _ _ kids :: rest, hf, hc => by
    simp only [FlatL, Bool.and_eq_true] at hf
    simp only [ConfL] at hc
    obtain ⟨a1, a2⟩ := flat_doc σ kT kids hf.1 hc.1
    obtain ⟨b1, b2⟩ := flat_doc σ rT rest hf.2 hc.2
    simp only [DocL, KDL]
    exact ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩
  | .el _ _ _ _ kT :: rT, .slot _ _ :: rest, _, hc => by simp [ConfL] at hc
  | .ifb _ _ _ :: _, _, hf, _ => by simp [FlatL] at hf
  | .keyb _ _ _ :: _, _, hf, _ => by simp [FlatL] at hf
  | .each _ _ _ :: _, _, hf, _ => by simp [FlatL] at hf
  | .dyn _ _ _ _ _ :: _, _, hf, _ => by simp [FlatL] at hf
  | .later _ :: _, _, hf, _ => by simp [FlatL] at hf
  | .nested :: _, _, hf, _ => by simp [FlatL] at hf

variable (C : UCtx F)

theorem nodup_single {l : List Nat} (h : l.Nodup) : (l.map (fun k => [k])).Nodup :=
  List.pairwise_map.mpr (h.imp (fun hne e => hne (by simpa using e)))

theorem keysND_sub {σ : Nat → Val} {a b : List UNode} (h : KeysND σ b) (hs : ∀ v ∈ eachVarsL a, v ∈ eachVarsL b) :
    KeysND σ a := fun v hv => h v (hs v hv)

/-- The items that the instantiation of an each block creates (sec-createeachblock step 3.d.vi):
    one shown item per key, in the order of the list, each with content of the shape of the
    body. -/
theorem instEach_facts (body : List UNode) (path : List Nat) (σ : Nat → Val) :
    ∀ (ks : List Nat) (P : UState F × List IUnit × List Nat), P.1.var = σ →
      let R := ks.foldl (fun (acc : UState F × List IUnit × List Nat) k =>
          ((instL C acc.fst (some false) (path ++ [k]) body).fst,
            acc.2.fst ++ [IUnit.mk [k] USt.on none (instL C acc.fst (some false) (path ++ [k]) body).2.fst],
            acc.2.snd ++ (instL C acc.fst (some false) (path ++ [k]) body).2.snd)) P
      R.1.var = σ ∧ R.2.1.map IUnit.key = P.2.1.map IUnit.key ++ ks.map (fun k => [k]) ∧
        ∀ u ∈ R.2.1, u ∈ P.2.1 ∨ (u.st = .on ∧ ConfL body u.kids)
  | [], P, h => ⟨h, by simp, fun u hu => Or.inl hu⟩
  | k :: ks, P, h => by
    simp only [List.foldl_cons]
    have h1 : (instL C P.1 (some false) (path ++ [k]) body).1.var = σ := by
      rw [var_eq (instL_env C body _ _ _), h]
    obtain ⟨r1, r2, r3⟩ := instEach_facts body path σ ks ((instL C P.1 (some false) (path ++ [k]) body).1,
      P.2.1 ++ [IUnit.mk [k] .on none (instL C P.1 (some false) (path ++ [k]) body).2.1],
      P.2.2 ++ (instL C P.1 (some false) (path ++ [k]) body).2.2) h1
    refine ⟨r1, ?_, ?_⟩
    · rw [r2]; simp [List.map_append, List.append_assoc]
    · intro u hu
      rcases r3 u hu with hu | hu
      · simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | hu
        · exact Or.inl hu
        · subst hu; exact Or.inr ⟨rfl, conf_instL (C := C) body _ _ _⟩
      · exact Or.inr hu

/-- **Instantiation shows the content that the template selects** (sec-instantiatefragment,
    sec-createifblock, sec-createkeyblock, sec-createsvelteelement, sec-createeachblock):
    the content that `instL` creates satisfies `DocL` and `KDL` for the values of the state. -/
theorem instL_doc (σ : Nat → Val) : ∀ (ns : List UNode) (S : UState F) (inn : Option Bool) (path : List Nat),
    S.var = σ → DocT ns = true → KeysND σ ns →
    DocL σ ns (instL C S inn path ns).2.1 ∧ KDL ns (instL C S inn path ns).2.1
  | [], S, inn, path, _, _, _ => by simp [instL, DocL, KDL]
  | .el id dirs an td kids :: rest, S, inn, path, hS, hT, hK => by
    simp only [DocT, Bool.and_eq_true] at hT
    simp only [instL, DocL, KDL]
    have e1 : (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs inn).1.var = σ := hS
    obtain ⟨a1, a2⟩ := instL_doc σ kids _ inn path e1 hT.1
      (keysND_sub hK (fun v hv => by simp [eachVarsL, hv]))
    obtain ⟨b1, b2⟩ := instL_doc σ rest _ inn path (by rw [var_eq (instL_env C kids _ inn path)]; exact e1) hT.2
      (keysND_sub hK (fun v hv => by simp [eachVarsL, hv]))
    exact ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩
  | .ifb id v kids :: rest, S, inn, path, hS, hT, hK => by
    simp only [DocT, Bool.and_eq_true] at hT
    have hK1 : KeysND σ kids := keysND_sub hK (fun w hw => by simp [eachVarsL, hw])
    have hK2 : KeysND σ rest := keysND_sub hK (fun w hw => by simp [eachVarsL, hw])
    by_cases hv : truthy (S.var v) = true
    · simp only [instL, hv, ite_true, DocL, KDL]
      obtain ⟨a1, a2⟩ := instL_doc σ kids S (some false) path hS hT.1 hK1
      obtain ⟨b1, b2⟩ := instL_doc σ rest _ inn path
        (by rw [var_eq (instL_env C kids S (some false) path)]; exact hS) hT.2 hK2
      rw [hS] at hv
      refine ⟨⟨by simp [onU, hv], ?_, b1⟩, ⟨by simp, ?_, b2⟩⟩
      · intro u hu; simp [onU] at hu; subst hu; exact a1
      · intro u hu; simp at hu; subst hu; exact a2
    · simp only [instL, hv, Bool.false_eq_true, ite_false, DocL, KDL]
      obtain ⟨b1, b2⟩ := instL_doc σ rest S inn path hS hT.2 hK2
      rw [hS] at hv
      exact ⟨⟨by simp [onU, hv], by simp [onU], b1⟩, ⟨by simp, by simp, b2⟩⟩
  | .keyb id v kids :: rest, S, inn, path, hS, hT, hK => by
    simp only [DocT, Bool.and_eq_true] at hT
    have hK1 : KeysND σ kids := keysND_sub hK (fun w hw => by simp [eachVarsL, hw])
    have hK2 : KeysND σ rest := keysND_sub hK (fun w hw => by simp [eachVarsL, hw])
    simp only [instL, DocL, KDL]
    obtain ⟨a1, a2⟩ := instL_doc σ kids S (some false) (path ++ [(S.var v).headD 0]) hS hT.1 hK1
    obtain ⟨b1, b2⟩ := instL_doc σ rest _ inn path
      (by rw [var_eq (instL_env C kids S (some false) (path ++ [(S.var v).headD 0]))]; exact hS) hT.2 hK2
    refine ⟨⟨by simp [onU, hS], ?_, b1⟩, ⟨by simp, ?_, b2⟩⟩
    · intro u hu; simp only [onU, List.mem_filter, List.mem_singleton] at hu; obtain ⟨rfl, -⟩ := hu; exact a1
    · intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact a2
  | .each id v body :: rest, S, inn, path, hS, hT, hK => by
    simp only [DocT, Bool.and_eq_true] at hT
    have hK2 : KeysND σ rest := keysND_sub hK (fun w hw => by simp [eachVarsL, hw])
    have hnd : (σ v).Nodup := hK v (by simp [eachVarsL])
    simp only [instL, DocL, KDL]
    obtain ⟨r1, r2, r3⟩ := instEach_facts C body path σ (S.var v) (S, [], []) hS
    obtain ⟨b1, b2⟩ := instL_doc σ rest _ inn path r1 hT.2 hK2
    simp only [List.map_nil, List.nil_append] at r2
    have hall : ∀ u ∈ (List.foldl (fun (acc : UState F × List IUnit × List Nat) k =>
          ((instL C acc.fst (some false) (path ++ [k]) body).fst,
            acc.2.fst ++ [IUnit.mk [k] USt.on none (instL C acc.fst (some false) (path ++ [k]) body).2.fst],
            acc.2.snd ++ (instL C acc.fst (some false) (path ++ [k]) body).2.snd)) (S, [], []) (S.var v)).2.1,
        u.st = .on ∧ ConfL body u.kids := by
      intro u hu
      rcases r3 u hu with h | h
      · simp at h
      · exact h
    have hon : onU (List.foldl (fun (acc : UState F × List IUnit × List Nat) k =>
          ((instL C acc.fst (some false) (path ++ [k]) body).fst,
            acc.2.fst ++ [IUnit.mk [k] USt.on none (instL C acc.fst (some false) (path ++ [k]) body).2.fst],
            acc.2.snd ++ (instL C acc.fst (some false) (path ++ [k]) body).2.snd)) (S, [], []) (S.var v)).2.1 =
        (List.foldl (fun (acc : UState F × List IUnit × List Nat) k =>
          ((instL C acc.fst (some false) (path ++ [k]) body).fst,
            acc.2.fst ++ [IUnit.mk [k] USt.on none (instL C acc.fst (some false) (path ++ [k]) body).2.fst],
            acc.2.snd ++ (instL C acc.fst (some false) (path ++ [k]) body).2.snd)) (S, [], []) (S.var v)).2.1 := by
      unfold onU
      exact List.filter_eq_self.mpr (fun u hu => by simp [(hall u hu).1])
    refine ⟨⟨?_, ?_, b1⟩, ⟨?_, ?_, b2⟩⟩
    · rw [hon, r2, hS]
    · intro u hu
      rw [hon] at hu
      exact (flat_doc σ body u.kids hT.1 (hall u hu).2).1
    · rw [r2, hS]
      exact nodup_single hnd
    · intro u hu
      exact (flat_doc σ body u.kids hT.1 (hall u hu).2).2
  | .dyn id v dirs td kids :: rest, S, inn, path, hS, hT, hK => by
    simp only [DocT, Bool.and_eq_true] at hT
    have hK1 : KeysND σ kids := keysND_sub hK (fun w hw => by simp [eachVarsL, hw])
    have hK2 : KeysND σ rest := keysND_sub hK (fun w hw => by simp [eachVarsL, hw])
    by_cases hv : truthy (S.var v) = true
    · simp only [instL, hv, ite_true, DocL, KDL]
      have e1 : (newMgrs (newEl S id (path ++ [(S.var v).headD 0]) td).1
          (newEl S id (path ++ [(S.var v).headD 0]) td).2 dirs inn).1.var = σ := hS
      obtain ⟨a1, a2⟩ := instL_doc σ kids _ inn (path ++ [(S.var v).headD 0]) e1 hT.1 hK1
      obtain ⟨b1, b2⟩ := instL_doc σ rest _ inn path
        (by rw [var_eq (instL_env C kids _ inn (path ++ [(S.var v).headD 0]))]; exact e1) hT.2 hK2
      have hv' := hv
      rw [hS] at hv'
      refine ⟨⟨by simp [onU, hv', hS], ?_, b1⟩, ⟨by simp, ?_, b2⟩⟩
      · intro u hu; simp only [onU, List.mem_filter, List.mem_singleton] at hu; obtain ⟨rfl, -⟩ := hu
        exact ⟨_, _, _, rfl, a1⟩
      · intro u hu iid ms ks e; simp only [List.mem_singleton] at hu; subst hu
        simp only [kids_mk, List.cons.injEq, INode.el.injEq, and_true] at e; rw [← e.2.2]; exact a2
    · simp only [instL, hv, Bool.false_eq_true, ite_false, DocL, KDL]
      obtain ⟨b1, b2⟩ := instL_doc σ rest S inn path hS hT.2 hK2
      rw [hS] at hv
      exact ⟨⟨by simp [onU, hv], by simp [onU], b1⟩, ⟨by simp, by simp, b2⟩⟩
  | .later kids :: rest, S, inn, path, hS, hT, hK => by simp [DocT] at hT
  | .nested :: rest, S, inn, path, hS, hT, hK => by
    simp only [DocT] at hT
    simp only [instL, DocL, KDL]
    obtain ⟨b1, b2⟩ := instL_doc σ rest { S with ie := if C.restoreAfterNested then S.ie else true } inn path hS hT
      (keysND_sub hK (fun v hv => by simp [eachVarsL, hv]))
    exact ⟨⟨by simp, b1⟩, b2⟩

/-! ## The sweep keeps the shown content (sec-outros) -/

/-- A unit that the sweep destroys is being removed: a shown unit is never finished
    (sec-pausetransitions: `done` is called only for a pending removal). -/
theorem removable_leaving {S : UState F} {all : List IUnit} {u : IUnit} (h : removable S all u = true) :
    u.st ≠ .on := by
  obtain ⟨k, st, g, kids⟩ := u
  cases st with
  | on => simp [removable, unitDone] at h
  | leaving p => simp

theorem sweepU_keys (all : List IUnit) : ∀ (us : List IUnit) (S : UState F),
    (onU (sweepU S all us).2).map IUnit.key = (onU us).map IUnit.key ∧
      List.Sublist ((sweepU S all us).2.map IUnit.key) (us.map IUnit.key)
  | [], S => by simp [sweepU, onU]
  | .mk k st g kids :: rest, S => by
    simp only [sweepU]
    split
    · rename_i hr
      have hne := removable_leaving hr
      obtain ⟨a, b⟩ := sweepU_keys all rest (destroyL S (viewOf S (.mk k st g kids)) kids)
      refine ⟨?_, ?_⟩
      · rw [a]; simp only [onU, List.filter_cons]
        simp only [st_mk] at hne
        simp [hne]
      · exact (b.trans (List.sublist_cons_self _ _))
    · obtain ⟨a, b⟩ := sweepU_keys all rest (sweepL S kids).1
      refine ⟨?_, ?_⟩
      · simp only [onU, List.filter_cons, st_mk] at a ⊢
        by_cases hs : (st == USt.on) = true
        · simp only [hs, ite_true, List.map_cons, key_mk, a]
        · simp only [hs, Bool.false_eq_true, ite_false, a]
      · simp only [List.map_cons, key_mk]
        exact b.cons_cons _

theorem sweepL_nil (S : UState F) : ∀ (l : List INode), (sweepL S l).2 = [] → l = []
  | [], _ => rfl
  | .el _ _ _ :: _, h => by simp [sweepL] at h
  | .slot _ _ :: _, h => by simp [sweepL] at h

theorem sweepL_el1 (S : UState F) {iid : Nat} {ms : List Nat} {k' : List INode} :
    ∀ (ks : List INode), (sweepL S ks).2 = [.el iid ms k'] →
      ∃ k, ∃ S' : UState F, ks = [.el iid ms k] ∧ k' = (sweepL S' k).2
  | [], h => by simp [sweepL] at h
  | .el i m kids :: rest, h => by
    simp only [sweepL, List.cons.injEq, INode.el.injEq] at h
    obtain ⟨⟨rfl, rfl, e⟩, h2⟩ := h
    have := sweepL_nil _ rest h2
    subst this
    exact ⟨kids, S, rfl, e.symm⟩
  | .slot _ _ :: _, h => by simp [sweepL] at h

theorem sweepL_el1' (S : UState F) (iid : Nat) (ms : List Nat) (k : List INode) :
    ∃ S' : UState F, (sweepL S [.el iid ms k]).2 = [.el iid ms (sweepL S' k).2] :=
  ⟨S, by simp [sweepL]⟩

/-- **The sweep keeps the shown content** (sec-outros): it destroys finished units, which are
    being removed, so the shown units and their keys stay, with their content swept. -/
theorem sweepL_doc (σ : Nat → Val) : ∀ (ns : List UNode) (is : List INode) (S : UState F),
    DocL σ ns is → DocL σ ns (sweepL S is).2
  | [], is, S, h => by simp only [DocL] at h; subst h; simp [sweepL, DocL]
  | n :: ns, [], S, h => by cases n <;> simp [DocL] at h
  | .el _ _ _ _ kT :: rT, .el iid ms kids :: rest, S, h => by
    simp only [DocL] at h
    simp only [sweepL, DocL]
    exact ⟨sweepL_doc σ kT kids S h.1, sweepL_doc σ rT rest _ h.2⟩
  | .ifb _ _ kT :: rT, .slot sc us :: rest, S, h => by
    simp only [DocL] at h
    simp only [sweepL, DocL]
    refine ⟨by rw [(sweepU_keys us us S).1]; exact h.1, fun u hu => ?_, sweepL_doc σ rT rest _ h.2.2⟩
    obtain ⟨hu, hon⟩ := List.mem_filter.mp hu
    obtain ⟨v, hv, S', rfl⟩ := sweepU_mem us us S u hu
    simp only [st_mk] at hon
    exact sweepL_doc σ kT v.kids S' (h.2.1 v (List.mem_filter.mpr ⟨hv, hon⟩))
  | .keyb _ _ kT :: rT, .slot sc us :: rest, S, h => by
    simp only [DocL] at h
    simp only [sweepL, DocL]
    refine ⟨by rw [(sweepU_keys us us S).1]; exact h.1, fun u hu => ?_, sweepL_doc σ rT rest _ h.2.2⟩
    obtain ⟨hu, hon⟩ := List.mem_filter.mp hu
    obtain ⟨v, hv, S', rfl⟩ := sweepU_mem us us S u hu
    simp only [st_mk] at hon
    exact sweepL_doc σ kT v.kids S' (h.2.1 v (List.mem_filter.mpr ⟨hv, hon⟩))
  | .each _ _ kT :: rT, .slot sc us :: rest, S, h => by
    simp only [DocL] at h
    simp only [sweepL, DocL]
    refine ⟨by rw [(sweepU_keys us us S).1]; exact h.1, fun u hu => ?_, sweepL_doc σ rT rest _ h.2.2⟩
    obtain ⟨hu, hon⟩ := List.mem_filter.mp hu
    obtain ⟨v, hv, S', rfl⟩ := sweepU_mem us us S u hu
    simp only [st_mk] at hon
    exact sweepL_doc σ kT v.kids S' (h.2.1 v (List.mem_filter.mpr ⟨hv, hon⟩))
  | .dyn _ _ _ _ kT :: rT, .slot sc us :: rest, S, h => by
    simp only [DocL] at h
    simp only [sweepL, DocL]
    refine ⟨by rw [(sweepU_keys us us S).1]; exact h.1, fun u hu => ?_, sweepL_doc σ rT rest _ h.2.2⟩
    obtain ⟨hu, hon⟩ := List.mem_filter.mp hu
    obtain ⟨v, hv, S', rfl⟩ := sweepU_mem us us S u hu
    simp only [st_mk] at hon
    obtain ⟨iid, ms, kids, e, hk⟩ := h.2.1 v (List.mem_filter.mpr ⟨hv, hon⟩)
    refine ⟨iid, ms, (sweepL S' kids).2, ?_, sweepL_doc σ kT kids S' hk⟩
    simp only [kids_mk, e, sweepL]
  | .nested :: rT, .slot sc us :: rest, S, h => by
    simp only [DocL] at h
    obtain ⟨rfl, h2⟩ := h
    simp only [sweepL, sweepU, DocL]
    exact ⟨trivial, sweepL_doc σ rT rest _ h2⟩
  | .later _ :: _, _ :: _, S, h => by simp [DocL] at h
  | .el _ _ _ _ _ :: _, .slot _ _ :: _, S, h => by simp [DocL] at h
  | .ifb _ _ _ :: _, .el _ _ _ :: _, S, h => by simp [DocL] at h
  | .keyb _ _ _ :: _, .el _ _ _ :: _, S, h => by simp [DocL] at h
  | .each _ _ _ :: _, .el _ _ _ :: _, S, h => by simp [DocL] at h
  | .dyn _ _ _ _ _ :: _, .el _ _ _ :: _, S, h => by simp [DocL] at h
  | .nested :: _, .el _ _ _ :: _, S, h => by simp [DocL] at h

/-- The sweep keeps the keys of every block distinct (sec-outros). -/
theorem sweepL_kd : ∀ (ns : List UNode) (is : List INode) (S : UState F),
    KDL ns is → KDL ns (sweepL S is).2
  | [], is, S, h => by simp [KDL]
  | n :: ns, [], S, h => by cases n <;> simp [sweepL, KDL]
  | .el _ _ _ _ kT :: rT, .el iid ms kids :: rest, S, h => by
    simp only [KDL] at h
    simp only [sweepL, KDL]
    exact ⟨sweepL_kd kT kids S h.1, sweepL_kd rT rest _ h.2⟩
  | .ifb _ _ kT :: rT, .slot sc us :: rest, S, h => by
    simp only [KDL] at h
    simp only [sweepL, KDL]
    refine ⟨(sweepU_keys us us S).2.nodup h.1, fun u hu => ?_, sweepL_kd rT rest _ h.2.2⟩
    obtain ⟨v, hv, S', rfl⟩ := sweepU_mem us us S u hu
    exact sweepL_kd kT v.kids S' (h.2.1 v hv)
  | .keyb _ _ kT :: rT, .slot sc us :: rest, S, h => by
    simp only [KDL] at h
    simp only [sweepL, KDL]
    refine ⟨(sweepU_keys us us S).2.nodup h.1, fun u hu => ?_, sweepL_kd rT rest _ h.2.2⟩
    obtain ⟨v, hv, S', rfl⟩ := sweepU_mem us us S u hu
    exact sweepL_kd kT v.kids S' (h.2.1 v hv)
  | .each _ _ kT :: rT, .slot sc us :: rest, S, h => by
    simp only [KDL] at h
    simp only [sweepL, KDL]
    refine ⟨(sweepU_keys us us S).2.nodup h.1, fun u hu => ?_, sweepL_kd rT rest _ h.2.2⟩
    obtain ⟨v, hv, S', rfl⟩ := sweepU_mem us us S u hu
    exact sweepL_kd kT v.kids S' (h.2.1 v hv)
  | .dyn _ _ _ _ kT :: rT, .slot sc us :: rest, S, h => by
    simp only [KDL] at h
    simp only [sweepL, KDL]
    refine ⟨(sweepU_keys us us S).2.nodup h.1, fun u hu iid ms kids e => ?_, sweepL_kd rT rest _ h.2.2⟩
    obtain ⟨v, hv, S', rfl⟩ := sweepU_mem us us S u hu
    obtain ⟨k, S'', e1, e2⟩ := sweepL_el1 S' v.kids e
    subst e2
    exact sweepL_kd kT k S'' (h.2.1 v hv iid ms k e1)
  | .nested :: rT, .slot sc us :: rest, S, h => by
    simp only [KDL] at h
    simp only [sweepL, KDL]
    exact sweepL_kd rT rest _ h
  | .later _ :: _, _ :: _, S, h => by cases ‹INode› <;> simp [sweepL, KDL]
  | .el _ _ _ _ _ :: _, .slot _ _ :: _, S, h => by simp [sweepL, KDL]
  | .ifb _ _ _ :: _, .el _ _ _ :: _, S, h => by simp [sweepL, KDL]
  | .keyb _ _ _ :: _, .el _ _ _ :: _, S, h => by simp [sweepL, KDL]
  | .each _ _ _ :: _, .el _ _ _ :: _, S, h => by simp [sweepL, KDL]
  | .dyn _ _ _ _ _ :: _, .el _ _ _ :: _, S, h => by simp [sweepL, KDL]
  | .nested :: _, .el _ _ _ :: _, S, h => by simp [sweepL, KDL]

/-! ## UpdateBranchSlot (sec-updatebranchslot) -/

/-- Two lists of units related element by element (the units before and after the update of a
    block, sec-updatebranchslot, sec-createeachblock step 3.d.v). -/
inductive F2 (R : IUnit → IUnit → Prop) : List IUnit → List IUnit → Prop where
  | nil : F2 R [] []
  | cons {a b : IUnit} {l l' : List IUnit} : R a b → F2 R l l' → F2 R (a :: l) (b :: l')

theorem forall2_exists {R : IUnit → IUnit → Prop} :
    ∀ {l l' : List IUnit}, F2 R l l' → ∀ u ∈ l, ∃ u' ∈ l', R u u'
  | _, _, .nil, _, h => by simp at h
  | u :: l, u' :: l', .cons h t, v, hv => by
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨u', by simp, h⟩
    · obtain ⟨w, hw, r⟩ := forall2_exists t v hv
      exact ⟨w, by simp [hw], r⟩

/-- The units of a block processed one after the other, each step appending one unit. -/
theorem fold_out {β : Type} (f : β → IUnit → β) (o : β → List IUnit) (I : β → Prop)
    (Qu : IUnit → Prop) (R : IUnit → IUnit → Prop)
    (hf : ∀ b u, Qu u → I b → ∃ u', o (f b u) = o b ++ [u'] ∧ I (f b u) ∧ R u u') :
    ∀ (us : List IUnit) (b : β), (∀ u ∈ us, Qu u) → I b →
      ∃ outs, o (us.foldl f b) = o b ++ outs ∧ I (us.foldl f b) ∧ F2 R us outs
  | [], b, _, hb => ⟨[], by simp, hb, .nil⟩
  | u :: us, b, hq, hb => by
    obtain ⟨u', e1, i1, r1⟩ := hf b u (hq u (by simp)) hb
    obtain ⟨outs, e2, i2, r2⟩ := fold_out f o I Qu R hf us (f b u) (fun v hv => hq v (by simp [hv])) i1
    refine ⟨u' :: outs, ?_, i2, .cons r1 r2⟩
    simp only [List.foldl_cons]
    rw [e2, e1, List.append_assoc]; rfl

theorem forall2_keys {R : IUnit → IUnit → Prop} (hR : ∀ u u', R u u' → u'.key = u.key) :
    ∀ {l l' : List IUnit}, F2 R l l' → l'.map IUnit.key = l.map IUnit.key
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp [hR _ _ h, forall2_keys hR t]

theorem forall2_onU {R : IUnit → IUnit → Prop} (p : IUnit → Bool)
    (hR : ∀ u u', R u u' → u'.key = u.key ∧ (u'.st = .on ↔ p u = true)) :
    ∀ {l l' : List IUnit}, F2 R l l' → (onU l').map IUnit.key = (l.filter p).map IUnit.key
  | _, _, .nil => rfl
  | u :: l, u' :: l', .cons h t => by
    obtain ⟨hk, hs⟩ := hR u u' h
    have ih := forall2_onU p hR t
    simp only [onU] at ih ⊢
    simp only [List.filter_cons]
    by_cases hp : p u = true
    · have : (u'.st == USt.on) = true := by simpa using hs.mpr hp
      simp [this, hp, hk, ih]
    · have : (u'.st == USt.on) = false := by
        cases h' : (u'.st == USt.on)
        · rfl
        · exact absurd (hs.mp (by simpa using h')) hp
      simp [this, hp, ih]

theorem forall2_mem {R : IUnit → IUnit → Prop} :
    ∀ {l l' : List IUnit}, F2 R l l' → ∀ u' ∈ l', ∃ u ∈ l, R u u'
  | _, _, .nil, _, h => by simp at h
  | u :: l, u' :: l', .cons h t, v, hv => by
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨u, by simp, h⟩
    · obtain ⟨w, hw, r⟩ := forall2_mem t v hv
      exact ⟨w, by simp [hw], r⟩

theorem filter_key_single {l : List IUnit} (hnd : (l.map IUnit.key).Nodup) (k : Val)
    (hex : ∃ u ∈ l, u.key = k) : (l.filter (fun u => u.key == k)).map IUnit.key = [k] := by
  induction l with
  | nil => obtain ⟨u, hu, _⟩ := hex; simp at hu
  | cons u l ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases hk : u.key = k
    · have hnone : l.filter (fun u => u.key == k) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro v hv e
        exact hnd.1 (by rw [hk]; exact List.mem_map.mpr ⟨v, hv, by simpa using e⟩)
      simp [hk, hnone]
    · have : (u.key == k) = false := by simpa using hk
      simp only [this, Bool.false_eq_true, ite_false]
      obtain ⟨v, hv, e⟩ := hex
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact absurd e hk
      · exact ih hnd.2 ⟨v, hv, e⟩

theorem pauseUnit_snd (S : UState F) (grp : Option Nat) (u : IUnit) :
    ∃ p, (pauseUnit C S grp u).2 = .mk u.key (.leaving p) grp u.kids := by
  obtain ⟨k, st, g, kids⟩ := u
  exact ⟨_, rfl⟩

theorem resumeUnit_snd (S : UState F) (k : Val) (p : Nat) (g : Option Nat) (kids : List INode) :
    (resumeUnit C S (.mk k (.leaving p) g kids)).2 = .mk k .on none kids := rfl

/-- Steps 2 and 3 of UpdateBranchSlot as the model performs them (sec-updatebranchslot). -/
def st23 (S : UState F) (want : Option Val) (create : UState F → Val → UState F × List INode)
    (us : List IUnit) : UState F × List IUnit :=
  match want with
  | none => (S, us)
  | some k =>
    if us.any (fun u => u.key == k) then
      us.foldl (fun (acc : UState F × List IUnit) (u : IUnit) =>
        let (S, out) := acc
        if u.key == k then
          match u.st with
          | .leaving _ =>
            let (S, u) := resumeUnit C S u
            (S, out ++ [u])
          | .on => (S, out ++ [u])
        else (S, out ++ [u])) (S, [])
    else
      let (S, a) := create S k
      (S, us ++ [IUnit.mk k .on none a])

/-- The step of step 4 of UpdateBranchSlot as the model performs it (sec-updatebranchslot). -/
def st4 (want : Option Val) (upd : UState F → List INode → UState F × List INode) :
    UState F × List IUnit → IUnit → UState F × List IUnit :=
  fun (acc : UState F × List IUnit) (u : IUnit) =>
    let (S, out) := acc
    if some u.key == want then
      match u.st with
      | .on =>
        let (S, a) := upd S u.kids
        (S, out ++ [u.withKids a])
      | .leaving _ => (S, out ++ [u])
    else
      match u.st with
      | .on =>
        let (S, u) := pauseUnit C S none u
        (S, out ++ [u])
      | .leaving _ => (S, out ++ [u])

theorem slotUpd_split (S : UState F) (want : Option Val) (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode) (us : List IUnit) :
    slotUpd C S want create upd us =
      (st23 C S want create us).2.foldl (st4 C want upd) ((st23 C S want create us).1, []) := rfl

/-- **UpdateBranchSlot shows the unit of the wanted key and only it** (sec-updatebranchslot steps
    2 to 4, if.select, key.initial, svelte-element.create, svelte-element.falsy): for a block whose
    units have distinct keys, after UpdateBranchSlot for the key `want` the shown units are one
    unit with that key (`none`: no unit), whose content the update `upd` produced, the keys stay
    distinct, and every unit keeps the property `Q` of its content that creation and `upd` give. -/
theorem slotUpd_doc (e : List (Nat × Val)) (want : Option Val)
    (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode) (P Q : List INode → Prop)
    (hc : ∀ S k, S.env = e → (create S k).1.env = e ∧ Q (create S k).2)
    (hu : ∀ S ks, S.env = e → Q ks → (upd S ks).1.env = e ∧ P (upd S ks).2 ∧ Q (upd S ks).2)
    (us : List IUnit) (hQ : ∀ u ∈ us, Q u.kids) (hnd : (us.map IUnit.key).Nodup) (S : UState F)
    (hS : S.env = e) :
    (slotUpd C S want create upd us).1.env = e ∧
    (onU (slotUpd C S want create upd us).2).map IUnit.key = want.toList ∧
    ((slotUpd C S want create upd us).2.map IUnit.key).Nodup ∧
    (∀ u ∈ onU (slotUpd C S want create upd us).2, P u.kids) ∧
    ∀ u ∈ (slotUpd C S want create upd us).2, Q u.kids := by
  rw [slotUpd_split]
  generalize hA : st23 C S want create us = A
  -- the facts of steps 2 and 3
  have hA1 : A.1.env = e ∧ (A.2.map IUnit.key).Nodup ∧ (∀ u ∈ A.2, Q u.kids) ∧
      (∀ k, want = some k → (∃ u ∈ A.2, u.key = k) ∧ ∀ u ∈ A.2, u.key = k → u.st = .on) := by
    subst hA
    cases want with
    | none => exact ⟨hS, hnd, hQ, fun k h => by simp at h⟩
    | some k =>
      simp only [st23]
      split
      · rename_i hany
        obtain ⟨outs, e1, i1, r1⟩ := fold_out (fun (acc : UState F × List IUnit) (u : IUnit) =>
            let (S, out) := acc
            if u.key == k then
              match u.st with
              | .leaving _ =>
                let (S, u) := resumeUnit C S u
                (S, out ++ [u])
              | .on => (S, out ++ [u])
            else (S, out ++ [u])) Prod.snd (fun acc => acc.1.env = e) (fun _ => True)
            (fun u u' => u'.key = u.key ∧ u'.kids = u.kids ∧ (u.key = k → u'.st = .on))
            (by
              intro acc u _ hacc
              obtain ⟨S1, out⟩ := acc
              obtain ⟨k', st, g, kids⟩ := u
              simp only at hacc ⊢
              by_cases hk : k' = k
              · subst hk
                cases st with
                | leaving p =>
                  refine ⟨.mk k' .on none kids, ?_, ?_, by simp⟩
                  · simp [resumeUnit_snd]
                  · simp only [beq_self_eq_true, ite_true, key_mk, st_mk]; rw [resumeUnit_env]; exact hacc
                | on => exact ⟨.mk k' .on g kids, by simp, by simpa using hacc, by simp⟩
              · have : (k' == k) = false := by simpa using hk
                refine ⟨.mk k' st g kids, by simp [this], by simpa [this] using hacc, by simp [hk]⟩)
            us (S, []) (fun _ _ => trivial) hS
        simp only [List.nil_append] at e1
        rw [e1]
        refine ⟨i1, ?_, ?_, ?_⟩
        · rw [forall2_keys (fun u u' h => h.1) r1]; exact hnd
        · intro u' hu'
          obtain ⟨u, hu, r⟩ := forall2_mem r1 u' hu'
          rw [r.2.1]; exact hQ u hu
        · intro k0 hk0
          simp only [Option.some.injEq] at hk0
          subst hk0
          refine ⟨?_, fun u' hu' hk' => ?_⟩
          · obtain ⟨u, hu, hk⟩ := List.any_eq_true.mp hany
            obtain ⟨u', hu', r⟩ := forall2_exists r1 u hu
            exact ⟨u', hu', by rw [r.1]; simpa using hk⟩
          · obtain ⟨u, hu, r⟩ := forall2_mem r1 u' hu'
            exact r.2.2 (by rw [← r.1]; exact hk')
      · rename_i hany
        refine ⟨(hc S k hS).1, ?_, ?_, ?_⟩
        · simp only [List.map_append, List.map_cons, key_mk, List.map_nil]
          refine List.nodup_append.mpr ⟨hnd, by simp, ?_⟩
          intro a ha b hb e'
          simp only [List.mem_singleton] at hb
          subst hb; subst e'
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
          exact hany (List.any_eq_true.mpr ⟨u, hu, by simp⟩)
        · intro u hu
          simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · exact hQ u hu
          · exact (hc S k hS).2
        · intro k0 hk0
          simp only [Option.some.injEq] at hk0
          subst hk0
          refine ⟨⟨IUnit.mk k .on none (create S k).2, by simp, rfl⟩, fun u hu hk => ?_⟩
          simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · exact absurd (List.any_eq_true.mpr ⟨u, hu, by simp [hk]⟩) hany
          · rfl
  obtain ⟨eA, ndA, qA, wA⟩ := hA1
  -- step 4
  obtain ⟨outs, e1, i1, r1⟩ := fold_out (st4 C want upd) Prod.snd (fun acc => acc.1.env = e) (fun u => Q u.kids)
      (fun u u' => u'.key = u.key ∧ Q u'.kids ∧ (u'.st = .on ↔ (u.st == .on && some u.key == want) = true) ∧
        (u'.st = .on → P u'.kids))
      (by
        intro acc u hq hacc
        obtain ⟨S1, out⟩ := acc
        obtain ⟨k', st, g, kids⟩ := u
        simp only [st4] at hacc hq ⊢
        by_cases hw : (some k' == want) = true
        · cases st with
          | on =>
            obtain ⟨u1, u2, u3⟩ := hu S1 kids hacc hq
            refine ⟨.mk k' .on g (upd S1 kids).2, ?_, ?_, ?_⟩
            · simp [hw, IUnit.withKids]
            · simp only [key_mk, st_mk, kids_mk, hw, ite_true]; exact u1
            · exact ⟨rfl, u3, by simp [hw], fun _ => u2⟩
          | leaving p =>
            exact ⟨.mk k' (.leaving p) g kids, by simp [hw], by simpa [hw] using hacc, rfl, hq, by simp, by simp⟩
        · have hw' : (some k' == want) = false := by simpa using hw
          cases st with
          | on =>
            obtain ⟨p, hp⟩ := pauseUnit_snd C S1 none (.mk k' .on g kids)
            refine ⟨(pauseUnit C S1 none (.mk k' .on g kids)).2, ?_, ?_, ?_⟩
            · simp [hw']
            · simp only [key_mk, st_mk, hw', Bool.false_eq_true, ite_false]; rw [pauseUnit_env]; exact hacc
            · rw [hp]; exact ⟨rfl, hq, by simp [hw'], by simp⟩
          | leaving p =>
            exact ⟨.mk k' (.leaving p) g kids, by simp [hw'], by simpa [hw'] using hacc, rfl, hq, by simp, by simp⟩)
      A.2 (A.1, []) qA eA
  simp only [List.nil_append] at e1
  rw [e1]
  refine ⟨i1, ?_, ?_, ?_, ?_⟩
  · rw [forall2_onU (fun u => u.st == .on && some u.key == want) (fun u u' h => ⟨h.1, h.2.2.1⟩) r1]
    cases want with
    | none => simp
    | some k =>
      obtain ⟨hex, hall⟩ := wA k rfl
      have : A.2.filter (fun u => u.st == .on && some u.key == some k) = A.2.filter (fun u => u.key == k) := by
        apply List.filter_congr
        intro u hu
        by_cases hk : u.key = k
        · simp [hk, hall u hu hk]
        · simp [hk]
      rw [this, filter_key_single ndA k hex]; rfl
  · rw [forall2_keys (fun u u' h => h.1) r1]; exact ndA
  · intro u' hu'
    have hon : u'.st = .on := by simpa [onU] using (List.mem_filter.mp hu').2
    obtain ⟨u, hu, r⟩ := forall2_mem r1 u' (List.mem_filter.mp hu').1
    exact r.2.2.2 hon
  · intro u' hu'
    obtain ⟨u, hu, r⟩ := forall2_mem r1 u' hu'
    exact r.2.1

/-! ## The update of a keyed each block (sec-createeachblock step 3) -/

/-- The state before the items are processed: the outro group is counted and, for an animated
    block, the removed items are fixed (AnimateEachUpdate step 5, animate.fix). -/
def eS1 (S : UState F) (anim : Option Nat) (ks : List Nat) (us : List IUnit) : UState F :=
  let removed := us.filter (fun u => u.st == .on && !selected ks u)
  let S := if removed.isEmpty then S else { S with ngroups := S.ngroups + 1 }
  match anim with
    | some _ => removed.foldl (fun S u => match itemEl u.kids with
      | some iid => if hasAnimation S iid then { S with unfixed := S.unfixed ++ [iid] }
        else { S with fixed := S.fixed ++ [iid] }
      | none => S) S
    | none => S

/-- The step of an item (sec-createeachblock steps 3.d.v and 3.f). -/
def eStep (ks : List Nat) (g : Nat) (upd : UState F → Nat → List INode → UState F × List INode) :
    UState F × List IUnit × List Val → IUnit → UState F × List IUnit × List Val :=
  fun (acc : UState F × List IUnit × List Val) (u : IUnit) =>
    let (S, out, res) := acc
    if selected ks u then
      match u.st with
      | .leaving _ =>
        let S := match itemEl u.kids with
          | some iid => { S with fixed := S.fixed.filter (· != iid) }
          | none => S
        let (S, u') := resumeUnit C S u
        (S, out ++ [u'], res ++ [u.key])
      | .on =>
        let (S, a) := upd S (u.key.headD 0) u.kids
        (S, out ++ [u.withKids a], res)
    else
      match u.st with
      | .on =>
        let (S, u') := pauseUnit C S (some g) u
        (S, out ++ [u'], res)
      | .leaving _ => (S, out ++ [u], res)

/-- The creation of the items of new keys (sec-createeachblock step 3.d.vi). -/
def cStep (create : UState F → Nat → UState F × List INode) :
    UState F × List IUnit → Nat → UState F × List IUnit :=
  fun (acc : UState F × List IUnit) k =>
    let (S, out) := acc
    if out.any (fun u => u.key == [k]) then (S, out)
    else
      let (S, a) := create S k
      (S, out ++ [IUnit.mk [k] .on none a])

/-- AnimateEachUpdate after the update (sec-animateeachupdate step 7). -/
def eAn (anim : Option Nat) (oldOn : List Nat) (resumed : List Val) (ks : List Nat) (out : List IUnit)
    (S : UState F) : UState F :=
  match anim with
    | some a => ks.foldl (fun S k => match out.find? (fun u => u.key == [k]) with
      | some u => match itemEl u.kids with
        | some iid =>
          if oldOn.contains k && !resumed.contains [k] then
            applyAnimation C S iid a (rowTop oldOn k) (rowTop ks k)
          else S
        | none => S
      | none => S) S
    | none => S

theorem eachUpd_split (S : UState F) (anim : Option Nat) (oldKs ks : List Nat)
    (create : UState F → Nat → UState F × List INode)
    (upd : UState F → Nat → List INode → UState F × List INode) (us : List IUnit) :
    eachUpd C S anim oldKs ks create upd us =
      (eAn C anim (oldKs.filter (fun k => us.any (fun u => u.st == .on && u.key == [k])))
          (us.foldl (eStep C ks S.ngroups upd) (eS1 S anim ks us, [], [])).2.2 ks
          (ks.foldl (cStep create) ((us.foldl (eStep C ks S.ngroups upd) (eS1 S anim ks us, [], [])).1,
            (us.foldl (eStep C ks S.ngroups upd) (eS1 S anim ks us, [], [])).2.1)).2
          (ks.foldl (cStep create) ((us.foldl (eStep C ks S.ngroups upd) (eS1 S anim ks us, [], [])).1,
            (us.foldl (eStep C ks S.ngroups upd) (eS1 S anim ks us, [], [])).2.1)).1,
       (ks.foldl (cStep create) ((us.foldl (eStep C ks S.ngroups upd) (eS1 S anim ks us, [], [])).1,
            (us.foldl (eStep C ks S.ngroups upd) (eS1 S anim ks us, [], [])).2.1)).2) := rfl

theorem eS1_env (S : UState F) (anim : Option Nat) (ks : List Nat) (us : List IUnit) :
    (eS1 S anim ks us).env = S.env := by
  unfold eS1
  simp only
  split
  · refine (foldl_env _ ?_ _ _).trans ?_
    · intro S u; try dsimp only
      split
      · split <;> rfl
      · rfl
    · split <;> rfl
  · split <;> rfl

theorem eAn_env (anim : Option Nat) (oldOn : List Nat) (resumed : List Val) (ks : List Nat) (out : List IUnit)
    (S : UState F) : (eAn C anim oldOn resumed ks out S).env = S.env := by
  unfold eAn
  split
  · refine foldl_env _ ?_ _ _
    intro S k; try dsimp only
    split <;> (try split) <;> (try split) <;> simp [applyAnimation_env]
  · rfl

/-- The creation step keeps the facts of the items, and every key processed has an item. -/
theorem cStep_facts (e : List (Nat × Val)) (ks : List Nat) (P Q : List INode → Prop)
    (create : UState F → Nat → UState F × List INode)
    (hc : ∀ S k, S.env = e → (create S k).1.env = e ∧ P (create S k).2 ∧ Q (create S k).2) :
    ∀ (l : List Nat) (acc : UState F × List IUnit), (∀ k ∈ l, k ∈ ks) →
      acc.1.env = e → (acc.2.map IUnit.key).Nodup →
      (∀ u ∈ acc.2, Q u.kids ∧ (u.st = .on → P u.kids) ∧ (u.st = .on ↔ selected ks u = true)) →
      let R := l.foldl (cStep create) acc
      R.1.env = e ∧ (R.2.map IUnit.key).Nodup ∧
        (∀ u ∈ R.2, Q u.kids ∧ (u.st = .on → P u.kids) ∧ (u.st = .on ↔ selected ks u = true)) ∧
        (∀ u ∈ acc.2, u ∈ R.2) ∧ (∀ k ∈ l, ∃ u ∈ R.2, u.key = [k])
  | [], acc, _, h1, h2, h3 => ⟨h1, h2, h3, fun u hu => hu, fun k hk => by simp at hk⟩
  | k :: l, acc, hl, h1, h2, h3 => by
    obtain ⟨S1, out⟩ := acc
    simp only [List.foldl_cons]
    have hk : k ∈ ks := hl k (by simp)
    by_cases hany : (out.any fun u => u.key == [k]) = true
    · have e0 : cStep create (S1, out) k = (S1, out) := by simp [cStep, hany]
      rw [e0]
      obtain ⟨r1, r2, r3, r4, r5⟩ := cStep_facts e ks P Q create hc l (S1, out)
        (fun k hk => hl k (by simp [hk])) h1 h2 h3
      refine ⟨r1, r2, r3, r4, ?_⟩
      intro k' hk'
      simp only [List.mem_cons] at hk'
      rcases hk' with rfl | hk'
      · obtain ⟨u, hu, e⟩ := List.any_eq_true.mp hany
        exact ⟨u, r4 u hu, by simpa using e⟩
      · exact r5 k' hk'
    · have e0 : cStep create (S1, out) k = ((create S1 k).1, out ++ [IUnit.mk [k] .on none (create S1 k).2]) := by
        simp [cStep, hany]
      rw [e0]
      simp only at h1 h2 h3
      obtain ⟨c1, c2, c3⟩ := hc S1 k h1
      obtain ⟨r1, r2, r3, r4, r5⟩ := cStep_facts e ks P Q create hc l
        ((create S1 k).1, out ++ [IUnit.mk [k] .on none (create S1 k).2])
        (fun k hk => hl k (by simp [hk])) c1
        (by
          simp only [List.map_append, List.map_cons, key_mk, List.map_nil]
          refine List.nodup_append.mpr ⟨h2, by simp, ?_⟩
          intro a ha b hb e'
          simp only [List.mem_singleton] at hb
          subst hb; subst e'
          obtain ⟨u, hu, e2⟩ := List.mem_map.mp ha
          exact hany (List.any_eq_true.mpr ⟨u, hu, by simp [e2]⟩))
        (by
          intro u hu
          simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · exact h3 u hu
          · refine ⟨c3, fun _ => c2, ⟨fun _ => ?_, fun _ => rfl⟩⟩
            exact List.any_eq_true.mpr ⟨k, hk, by simp⟩)
      refine ⟨r1, r2, r3, fun u hu => r4 u (by simp [hu]), ?_⟩
      intro k' hk'
      simp only [List.mem_cons] at hk'
      rcases hk' with rfl | hk'
      · exact ⟨IUnit.mk [k'] .on none (create S1 k').2, r4 _ (by simp), rfl⟩
      · exact r5 k' hk'

/-- **The update of a keyed each block shows one item per key of the list** (sec-createeachblock
    step 3, each.render, transition.outro.each-group-resume): for a block whose
    items have distinct keys and a list without duplicates, the keys of the shown items after the
    update are a permutation of the list, the keys stay distinct, and every item keeps the property
    `Q` of its content; the content of a shown item has the property `P`, which the update `upd`
    gives and which `Q` implies (`hQP`: the content of a resumed item is not updated). -/
theorem eachUpd_doc (e : List (Nat × Val)) (anim : Option Nat) (oldKs ks : List Nat)
    (create : UState F → Nat → UState F × List INode)
    (upd : UState F → Nat → List INode → UState F × List INode) (P Q : List INode → Prop)
    (hc : ∀ S k, S.env = e → (create S k).1.env = e ∧ P (create S k).2 ∧ Q (create S k).2)
    (hu : ∀ S k ks, S.env = e → Q ks → (upd S k ks).1.env = e ∧ P (upd S k ks).2 ∧ Q (upd S k ks).2)
    (hQP : ∀ ks, Q ks → P ks)
    (us : List IUnit) (hQ : ∀ u ∈ us, Q u.kids) (hnd : (us.map IUnit.key).Nodup) (hks : ks.Nodup)
    (S : UState F) (hS : S.env = e) :
    (eachUpd C S anim oldKs ks create upd us).1.env = e ∧
    List.Perm ((onU (eachUpd C S anim oldKs ks create upd us).2).map IUnit.key) (ks.map (fun k => [k])) ∧
    ((eachUpd C S anim oldKs ks create upd us).2.map IUnit.key).Nodup ∧
    (∀ u ∈ onU (eachUpd C S anim oldKs ks create upd us).2, P u.kids) ∧
    ∀ u ∈ (eachUpd C S anim oldKs ks create upd us).2, Q u.kids := by
  rw [eachUpd_split]
  simp only [eAn_env]
  obtain ⟨outs, e1, i1, r1⟩ := fold_out (eStep C ks S.ngroups upd) (fun acc => acc.2.1)
      (fun acc => acc.1.env = e) (fun u => Q u.kids)
      (fun u u' => u'.key = u.key ∧ Q u'.kids ∧ (u'.st = .on ↔ selected ks u = true) ∧ (u'.st = .on → P u'.kids))
      (by
        intro acc u hq hacc
        obtain ⟨S1, out, res⟩ := acc
        obtain ⟨k', st, g, kids⟩ := u
        simp only [eStep] at hacc hq ⊢
        by_cases hsel : selected ks (.mk k' st g kids) = true
        · cases st with
          | leaving p =>
            refine ⟨.mk k' .on none kids, ?_, ?_, ?_⟩
            · simp [hsel, resumeUnit_snd]
            · simp only [hsel, ite_true, st_mk]; rw [resumeUnit_env]; split <;> exact hacc
            · exact ⟨rfl, hq, by simp [hsel], fun _ => hQP _ hq⟩
          | on =>
            obtain ⟨u1, u2, u3⟩ := hu S1 (k'.headD 0) kids hacc hq
            refine ⟨.mk k' .on g (upd S1 (k'.headD 0) kids).2, ?_, ?_, ?_⟩
            · simp [hsel, IUnit.withKids]
            · simp only [hsel, ite_true, st_mk, key_mk, kids_mk]; exact u1
            · exact ⟨rfl, u3, by simp [hsel], fun _ => u2⟩
        · have hsel' : selected ks (.mk k' st g kids) = false := by simpa using hsel
          cases st with
          | on =>
            obtain ⟨p, hp⟩ := pauseUnit_snd C S1 (some S.ngroups) (.mk k' .on g kids)
            refine ⟨(pauseUnit C S1 (some S.ngroups) (.mk k' .on g kids)).2, ?_, ?_, ?_⟩
            · simp [hsel']
            · simp only [hsel', Bool.false_eq_true, ite_false, st_mk]; rw [pauseUnit_env]; exact hacc
            · rw [hp]; exact ⟨rfl, hq, by simp [hsel'], by simp⟩
          | leaving p =>
            exact ⟨.mk k' (.leaving p) g kids, by simp [hsel'], by simpa [hsel'] using hacc, rfl, hq,
              by simp [hsel'], by simp⟩)
      us (eS1 S anim ks us, [], []) hQ (by rw [eS1_env]; exact hS)
  simp only [List.nil_append] at e1
  generalize hA : us.foldl (eStep C ks S.ngroups upd) (eS1 S anim ks us, [], []) = A at e1 i1
  have hkeys : (outs.map IUnit.key).Nodup := by rw [forall2_keys (fun u u' h => h.1) r1]; exact hnd
  obtain ⟨c1, c2, c3, -, c5⟩ := cStep_facts e ks P Q create hc ks (A.1, A.2.1) (fun k hk => hk) i1
    (by rw [e1]; exact hkeys)
    (by
      rw [e1]
      intro u' hu'
      obtain ⟨u, hu, r⟩ := forall2_mem r1 u' hu'
      refine ⟨r.2.1, r.2.2.2, ?_⟩
      rw [r.2.2.1]
      simp only [selected, r.1])
  refine ⟨c1, ?_, c2, ?_, ?_⟩
  · apply (List.perm_ext_iff_of_nodup (c2.sublist (List.Sublist.map _ (List.filter_sublist))) (nodup_single hks)).mpr
    intro x
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hu, hon⟩ := List.mem_filter.mp hu
      have hsel := ((c3 u hu).2.2).mp (by simpa using hon)
      obtain ⟨k, hk, ek⟩ := List.any_eq_true.mp hsel
      exact List.mem_map.mpr ⟨k, hk, by simp at ek; exact ek.symm⟩
    · intro hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      obtain ⟨u, hu, ek⟩ := c5 k hk
      have hon : u.st = .on := ((c3 u hu).2.2).mpr (List.any_eq_true.mpr ⟨k, hk, by simp [ek]⟩)
      exact List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, by simp [hon]⟩, ek⟩
  · intro u hu
    obtain ⟨hu, hon⟩ := List.mem_filter.mp hu
    exact (c3 u hu).2.1 (by simpa using hon)
  · intro u hu
    exact (c3 u hu).1

/-! ## The update of the content in a flush (sec-flush) -/

/-- The result of the update of content (sec-flush): the values are unchanged, the shown content is the one
    that the template selects, the content has the shape of the template, and the keys of every
    block are distinct. -/
def Res (σ : Nat → Val) (S : UState F) (ns : List UNode) (R : UState F × List INode) : Prop :=
  R.1.env = S.env ∧ DocL σ ns R.2 ∧ ConfL ns R.2 ∧ KDL ns R.2

theorem el_case {σ : Nat → Val} {S : UState F} {id : Nat} {dirs : List UDir} {an td : Option Nat}
    {kT rT : List UNode} {iid : Nat} {ms : List Nat} {kids rest : List INode}
    (f g : UState F → List INode → UState F × List INode)
    (h1 : Res σ S kT (f S kids)) (h2 : Res σ (f S kids).1 rT (g (f S kids).1 rest)) :
    Res σ S (.el id dirs an td kT :: rT) ((g (f S kids).1 rest).1, .el iid ms (f S kids).2 :: (g (f S kids).1 rest).2) := by
  refine ⟨h2.1.trans h1.1, ?_, ?_, ?_⟩ <;> simp only [DocL, ConfL, KDL]
  · exact ⟨h1.2.1, h2.2.1⟩
  · exact ⟨h1.2.2.1, h2.2.2.1⟩
  · exact ⟨h1.2.2.2, h2.2.2.2⟩

/-- The case of a block whose units are updated (sec-updatebranchslot, sec-createeachblock):
    the result for the node from the facts about its units `R` and the rest. -/
theorem slot_case {σ : Nat → Val} {S : UState F} {n : UNode} {rT : List UNode} {sc : Bool} {rest : List INode}
    (R : UState F × List IUnit) (g : UState F → List INode → UState F × List INode)
    (X : List IUnit → Prop) (Y : List IUnit → Prop) (Z : List IUnit → Prop)
    (hD : ∀ us is, DocL σ (n :: rT) (.slot sc us :: is) ↔ X us ∧ DocL σ rT is)
    (hC : ∀ us is, ConfL (n :: rT) (.slot sc us :: is) ↔ Y us ∧ ConfL rT is)
    (hK : ∀ us is, KDL (n :: rT) (.slot sc us :: is) ↔ Z us ∧ KDL rT is)
    (h1 : R.1.env = S.env) (hx : X R.2) (hy : Y R.2) (hz : Z R.2) (h6 : Res σ R.1 rT (g R.1 rest)) :
    Res σ S (n :: rT) ((g R.1 rest).1, .slot sc R.2 :: (g R.1 rest).2) :=
  ⟨h6.1.trans h1, (hD _ _).mpr ⟨hx, h6.2.1⟩, (hC _ _).mpr ⟨hy, h6.2.2.1⟩, (hK _ _).mpr ⟨hz, h6.2.2.2⟩⟩

/-- `ConfL` and `KDL` of the content of the unit of a `<svelte:element>` (sec-createsvelteelement). -/
def DynQ (kT : List UNode) (ks : List INode) : Prop :=
  (∃ iid ms kids, ks = [INode.el iid ms kids] ∧ ConfL kT kids) ∧
    ∀ iid ms kids, ks = [INode.el iid ms kids] → KDL kT kids


/-- The equations of `updL` for blocks, with the update of the units written out. -/
theorem updL_ifb (S : UState F) (path : List Nat) (id v : Nat) (kT rT : List UNode) (sc : Bool) (us : List IUnit)
    (rest : List INode) :
    updL C S path (.ifb id v kT :: rT) (.slot sc us :: rest) =
      ((updL C (slotUpd C S (if truthy (S.var v) then some [1] else none)
          (fun S _ => let (S, a, ms) := instL C S (some true) path kT; (intros C S ms, a))
          (fun S ks => updL C S path kT ks) us).1 path rT rest).1,
       .slot sc (slotUpd C S (if truthy (S.var v) then some [1] else none)
          (fun S _ => let (S, a, ms) := instL C S (some true) path kT; (intros C S ms, a))
          (fun S ks => updL C S path kT ks) us).2 ::
       (updL C (slotUpd C S (if truthy (S.var v) then some [1] else none)
          (fun S _ => let (S, a, ms) := instL C S (some true) path kT; (intros C S ms, a))
          (fun S ks => updL C S path kT ks) us).1 path rT rest).2) := by
  rw [updL.eq_3]

theorem updL_keyb (S : UState F) (path : List Nat) (id v : Nat) (kT rT : List UNode) (sc : Bool) (us : List IUnit)
    (rest : List INode) :
    updL C S path (.keyb id v kT :: rT) (.slot sc us :: rest) =
      ((updL C (slotUpd C S (some (S.var v))
          (fun S k => let (S, a, ms) := instL C S (some true) (path ++ [k.headD 0]) kT; (intros C S ms, a))
          (fun S' ks => updL C S' (path ++ [(S.var v).headD 0]) kT ks) us).1 path rT rest).1,
       .slot sc (slotUpd C S (some (S.var v))
          (fun S k => let (S, a, ms) := instL C S (some true) (path ++ [k.headD 0]) kT; (intros C S ms, a))
          (fun S' ks => updL C S' (path ++ [(S.var v).headD 0]) kT ks) us).2 ::
       (updL C (slotUpd C S (some (S.var v))
          (fun S k => let (S, a, ms) := instL C S (some true) (path ++ [k.headD 0]) kT; (intros C S ms, a))
          (fun S' ks => updL C S' (path ++ [(S.var v).headD 0]) kT ks) us).1 path rT rest).2) := by
  rw [updL.eq_4]

theorem updL_each (S : UState F) (path : List Nat) (id v : Nat) (body rT : List UNode) (sc : Bool)
    (us : List IUnit) (rest : List INode) :
    updL C S path (.each id v body :: rT) (.slot sc us :: rest) =
      ((updL C (eachUpd C S (match body with | [.el _ _ (some a) _ _] => some a | _ => none)
          ((S.view.lookup v).getD (S.var v)) (S.var v)
          (fun S k => let (S, a, ms) := instL C S (some true) (path ++ [k]) body; (intros C S ms, a))
          (fun S k ks => updL C S (path ++ [k]) body ks) us).1 path rT rest).1,
       .slot sc (eachUpd C S (match body with | [.el _ _ (some a) _ _] => some a | _ => none)
          ((S.view.lookup v).getD (S.var v)) (S.var v)
          (fun S k => let (S, a, ms) := instL C S (some true) (path ++ [k]) body; (intros C S ms, a))
          (fun S k ks => updL C S (path ++ [k]) body ks) us).2 ::
       (updL C (eachUpd C S (match body with | [.el _ _ (some a) _ _] => some a | _ => none)
          ((S.view.lookup v).getD (S.var v)) (S.var v)
          (fun S k => let (S, a, ms) := instL C S (some true) (path ++ [k]) body; (intros C S ms, a))
          (fun S k ks => updL C S (path ++ [k]) body ks) us).1 path rT rest).2) := by
  rw [updL.eq_def]; rfl

theorem flat_docT : ∀ ns : List UNode, FlatL ns = true → DocT ns = true
  | [], _ => by simp [DocT]
  | .el _ _ _ _ kids :: rest, h => by
    simp only [FlatL, Bool.and_eq_true] at h
    simp only [DocT, flat_docT kids h.1, flat_docT rest h.2, Bool.and_self]
  | .ifb _ _ _ :: _, h | .keyb _ _ _ :: _, h | .each _ _ _ :: _, h | .dyn _ _ _ _ _ :: _, h
  | .later _ :: _, h | .nested :: _, h => by simp [FlatL] at h

theorem flat_keys (σ : Nat → Val) : ∀ ns : List UNode, FlatL ns = true → KeysND σ ns
  | [], _ => fun v hv => by simp [eachVarsL] at hv
  | .el _ _ _ _ kids :: rest, h => by
    simp only [FlatL, Bool.and_eq_true] at h
    intro v hv
    simp only [eachVarsL, List.mem_append] at hv
    rcases hv with hv | hv
    · exact flat_keys σ kids h.1 v hv
    · exact flat_keys σ rest h.2 v hv
  | .ifb _ _ _ :: _, h | .keyb _ _ _ :: _, h | .each _ _ _ :: _, h | .dyn _ _ _ _ _ :: _, h
  | .later _ :: _, h | .nested :: _, h => by simp [FlatL] at h

/-- The creation of the unit of a `<svelte:element>` (sec-createsvelteelement step 3), as in `updL`. -/
def dynCreate (S : UState F) (id : Nat) (path : List Nat) (dirs : List UDir) (td : Option Nat)
    (kT : List UNode) (k : Val) : UState F × List INode :=
  let (S, iid) := newEl S id (path ++ [k.headD 0]) td
  let (S, ms, mine) := newMgrs S iid dirs (some true)
  let (S, a, xs) := instL C S (some true) (path ++ [k.headD 0]) kT
  (intros C S (mine ++ xs), [INode.el iid ms a])

/-- The update of the content of the unit of a `<svelte:element>`, as in `updL`
    (sec-createsvelteelement step 4). -/
def dynUpdF (path : List Nat) (tag : Val) (kT : List UNode) (S : UState F) (ks : List INode) :
    UState F × List INode :=
  match firstEl ks with
  | some (iid, ms, kids) =>
    let (S, a) := updL C S (path ++ [tag.headD 0]) kT kids
    (S, [INode.el iid ms a])
  | none => (S, ks)

/-- The tag that a `<svelte:element>` wants: its value when truthy, none otherwise
    (svelte-element.create, svelte-element.falsy). -/
def dynWant (S : UState F) (v : Nat) : Option Val := if truthy (S.var v) then some (S.var v) else none

/-- Whether a shown unit has a truthy tag other than the wanted one (transition.svelte-element.replace). -/
def dynReplace (S : UState F) (v : Nat) (us : List IUnit) : Bool :=
  us.any (fun u => u.st == .on && truthy u.key && (dynWant S v).isSome && some u.key != dynWant S v)

/-- The update of the units of a `<svelte:element>` (sec-createsvelteelement,
    transition.svelte-element.replace), as in `updL`. -/
def dynUpd (S : UState F) (path : List Nat) (id v : Nat) (dirs : List UDir) (td : Option Nat)
    (kT : List UNode) (us : List IUnit) : UState F × List IUnit :=
  let tag := S.var v
  let want := dynWant S v
  if dynReplace S v us then
    let S1 := us.foldl (fun S u => if u.st == .on then destroyL S S.view u.kids else S) S
    let us1 := us.filter (fun u => u.st != .on)
    let R := slotUpd C { S1 with ie := false } want (dynCreate C · id path dirs td kT)
      (dynUpdF C path tag kT) us1
    ({ R.1 with ie := S1.ie }, R.2)
  else slotUpd C S want (dynCreate C · id path dirs td kT) (dynUpdF C path tag kT) us

/-- The update of the units of a `<svelte:element>` shows one unit with the current tag for a
    truthy tag and none for a falsy one (svelte-element.create, svelte-element.falsy,
    transition.svelte-element.replace), each holding one element whose content the template
    selects, given the same of the update of the content (`hrec`). -/
theorem dynUpd_doc (σ : Nat → Val) (S : UState F) (path : List Nat) (id v : Nat) (dirs : List UDir)
    (td : Option Nat) (kT : List UNode) (us : List IUnit) (hS : S.var = σ) (hT : DocT kT = true)
    (hK : KeysND σ kT)
    (hrec : ∀ path ks (S' : UState F), S'.var = σ → ConfL kT ks → KDL kT ks → Res σ S' kT (updL C S' path kT ks))
    (hc : ∀ u ∈ us, ∃ iid ms kids, u.kids = [.el iid ms kids] ∧ ConfL kT kids)
    (hnd : (us.map IUnit.key).Nodup) (hk : ∀ u ∈ us, ∀ iid ms kids, u.kids = [.el iid ms kids] → KDL kT kids) :
    (dynUpd C S path id v dirs td kT us).1.env = S.env ∧
    (onU (dynUpd C S path id v dirs td kT us).2).map IUnit.key = (if truthy (σ v) then [σ v] else []) ∧
    (∀ u ∈ onU (dynUpd C S path id v dirs td kT us).2, ∃ iid ms kids, u.kids = [.el iid ms kids] ∧ DocL σ kT kids) ∧
    (∀ u ∈ (dynUpd C S path id v dirs td kT us).2, ∃ iid ms kids, u.kids = [.el iid ms kids] ∧ ConfL kT kids) ∧
    ((dynUpd C S path id v dirs td kT us).2.map IUnit.key).Nodup ∧
    (∀ u ∈ (dynUpd C S path id v dirs td kT us).2, ∀ iid ms kids, u.kids = [.el iid ms kids] → KDL kT kids) := by
  have hcr : ∀ (S' : UState F) k, S'.env = S.env →
      (dynCreate C S' id path dirs td kT k).1.env = S.env ∧ DynQ kT (dynCreate C S' id path dirs td kT k).2 := by
    intro S' k he
    simp only [dynCreate]
    refine ⟨by rw [intros_env, instL_env]; exact he, ⟨_, _, _, rfl, conf_instL (C := C) _ _ _ _⟩, ?_⟩
    intro iid ms kids h
    simp only [List.cons.injEq, INode.el.injEq] at h
    obtain ⟨⟨-, -, rfl⟩, -⟩ := h
    have he' : (newMgrs (newEl S' id (path ++ [k.headD 0]) td).1 (newEl S' id (path ++ [k.headD 0]) td).2 dirs
      (some true)).1.env = S.env := he
    exact (instL_doc C σ kT _ (some true) (path ++ [k.headD 0]) ((var_eq he').trans hS) hT hK).2
  have hup : ∀ (S' : UState F) ks, S'.env = S.env → DynQ kT ks →
      (dynUpdF C path (S.var v) kT S' ks).1.env = S.env ∧
      (fun ks => ∃ iid ms kids, ks = [INode.el iid ms kids] ∧ DocL σ kT kids) (dynUpdF C path (S.var v) kT S' ks).2 ∧
      DynQ kT (dynUpdF C path (S.var v) kT S' ks).2 := by
    intro S' ks he hq
    obtain ⟨⟨iid, ms, kids, rfl, hck⟩, hkk⟩ := hq
    simp only [dynUpdF, firstEl]
    obtain ⟨r1, r2, r3, r4⟩ := hrec (path ++ [(S.var v).headD 0]) kids S' ((var_eq (S := S) he).trans hS) hck
      (hkk iid ms kids rfl)
    refine ⟨r1.trans he, ⟨iid, ms, _, rfl, r2⟩, ⟨iid, ms, _, rfl, r3⟩, ?_⟩
    intro iid' ms' kids' h
    simp only [List.cons.injEq, INode.el.injEq] at h
    obtain ⟨⟨-, -, rfl⟩, -⟩ := h
    exact r4
  have hw : (dynWant S v).toList = if truthy (σ v) then [σ v] else [] := by
    rw [← hS]; unfold dynWant; split <;> rfl
  have fin : ∀ (R : UState F × List IUnit), R.1.env = S.env →
      (onU R.2).map IUnit.key = (dynWant S v).toList →
      (R.2.map IUnit.key).Nodup →
      (∀ u ∈ onU R.2, (fun ks => ∃ iid ms kids, ks = [INode.el iid ms kids] ∧ DocL σ kT kids) u.kids) →
      (∀ u ∈ R.2, DynQ kT u.kids) →
      R.1.env = S.env ∧ (onU R.2).map IUnit.key = (if truthy (σ v) then [σ v] else []) ∧
      (∀ u ∈ onU R.2, ∃ iid ms kids, u.kids = [.el iid ms kids] ∧ DocL σ kT kids) ∧
      (∀ u ∈ R.2, ∃ iid ms kids, u.kids = [.el iid ms kids] ∧ ConfL kT kids) ∧
      (R.2.map IUnit.key).Nodup ∧ (∀ u ∈ R.2, ∀ iid ms kids, u.kids = [.el iid ms kids] → KDL kT kids) :=
    fun R h1 h2 h3 h4 h5 => ⟨h1, h2.trans hw, h4, fun u hu => (h5 u hu).1, h3, fun u hu => (h5 u hu).2⟩
  have hQ : ∀ u ∈ us, DynQ kT u.kids := fun u hu => ⟨hc u hu, hk u hu⟩
  unfold dynUpd
  cases hr : dynReplace S v us
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨s1, s2, s3, s4, s5⟩ := slotUpd_doc C S.env (dynWant S v) (dynCreate C · id path dirs td kT)
      (dynUpdF C path (S.var v) kT)
      (fun ks => ∃ iid ms kids, ks = [INode.el iid ms kids] ∧ DocL σ kT kids) (DynQ kT) hcr hup us hQ hnd S rfl
    exact fin _ s1 s2 s3 s4 s5
  · simp only [ite_true]
    have e1 : (us.foldl (fun S u => if (u.st == USt.on) = true then destroyL S S.view u.kids else S) S).env = S.env := by
      refine foldl_env _ ?_ us S
      intro S' u
      split
      · exact destroyL_env _ _ _
      · rfl
    obtain ⟨s1, s2, s3, s4, s5⟩ := slotUpd_doc C S.env (dynWant S v) (dynCreate C · id path dirs td kT)
      (dynUpdF C path (S.var v) kT)
      (fun ks => ∃ iid ms kids, ks = [INode.el iid ms kids] ∧ DocL σ kT kids) (DynQ kT) hcr hup (us.filter (fun u => u.st != .on))
      (fun u hu => hQ u (List.mem_filter.mp hu).1)
      (hnd.sublist (List.filter_sublist.map _))
      { us.foldl (fun S u => if (u.st == USt.on) = true then destroyL S S.view u.kids else S) S with ie := false } e1
    exact fin _ s1 s2 s3 s4 s5

theorem updL_dyn (S : UState F) (path : List Nat) (id v : Nat) (dirs : List UDir) (td : Option Nat)
    (kT rT : List UNode) (sc : Bool) (us : List IUnit) (rest : List INode) :
    updL C S path (.dyn id v dirs td kT :: rT) (.slot sc us :: rest) =
      ((updL C (dynUpd C S path id v dirs td kT us).1 path rT rest).1,
       .slot sc (dynUpd C S path id v dirs td kT us).2 ::
       (updL C (dynUpd C S path id v dirs td kT us).1 path rT rest).2) := by
  rw [updL.eq_5]
  rfl

theorem updL_nested (S : UState F) (path : List Nat) (rT : List UNode) (sc : Bool) (us : List IUnit)
    (rest : List INode) :
    updL C S path (.nested :: rT) (.slot sc us :: rest) =
      ((updL C S path rT rest).1, .slot sc us :: (updL C S path rT rest).2) := by
  rw [updL.eq_9 _ _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)
    (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)]

/-- **The update of the blocks in a flush shows the content that the template selects for the
    current values** (sec-flush, sec-updatebranchslot, sec-createeachblock, sec-createifblock,
    sec-createkeyblock, sec-createsvelteelement): from content of the shape of the template whose
    blocks have distinct keys, `updL` gives content whose shown units are those that `DocL`
    requires for the values of the state, of the same shape and with distinct keys, without
    changing the values. -/
theorem updL_doc (σ : Nat → Val) : ∀ (ns : List UNode) (path : List Nat) (is : List INode) (S : UState F),
    S.var = σ → DocT ns = true → KeysND σ ns → ConfL ns is → KDL ns is →
    Res σ S ns (updL C S path ns is)
  | [], path, is, S, hS, hT, hK, hc, hk => by
    rw [updL.eq_1]
    simp only [ConfL] at hc; subst hc
    exact ⟨rfl, by simp [DocL], by simp [ConfL], by simp [KDL]⟩
  | n :: ns, path, [], S, hS, hT, hK, hc, hk => by cases n <;> simp [ConfL] at hc
  | .el id dirs an td kidsT :: restT, path, .el iid ms kids :: rest, S, hS, hT, hK, hc, hk => by
    rw [updL.eq_2]
    simp only [ConfL, KDL, DocT, Bool.and_eq_true] at hc hk hT
    have h1 := updL_doc σ kidsT path kids S hS hT.1 (keysND_sub hK (fun w hw => by simp [eachVarsL, hw])) hc.1 hk.1
    exact el_case (fun S is => updL C S path kidsT is) (fun S is => updL C S path restT is) h1
      (updL_doc σ restT path rest _ (by rw [var_eq h1.1]; exact hS) hT.2
        (keysND_sub hK (fun w hw => by simp [eachVarsL, hw])) hc.2 hk.2)
  | .ifb id v kidsT :: restT, path, .slot sc us :: rest, S, hS, hT, hK, hc, hk => by
    rw [updL_ifb]
    simp only [ConfL, KDL, DocT, Bool.and_eq_true] at hc hk hT
    have hK1 : KeysND σ kidsT := keysND_sub hK (fun w hw => by simp [eachVarsL, hw])
    have hK2 : KeysND σ restT := keysND_sub hK (fun w hw => by simp [eachVarsL, hw])
    obtain ⟨s1, s2, s3, s4, s5⟩ := slotUpd_doc C S.env (if truthy (S.var v) then some [1] else none)
      (fun S _ => let (S, a, ms) := instL C S (some true) path kidsT; (intros C S ms, a))
      (fun S ks => updL C S path kidsT ks) (DocL σ kidsT) (fun ks => ConfL kidsT ks ∧ KDL kidsT ks)
      (fun S' k he => by
        refine ⟨by simp only; rw [intros_env, instL_env]; exact he, conf_instL (C := C) _ _ _ _, ?_⟩
        exact (instL_doc C σ kidsT S' _ _ (by rw [var_eq he]; exact hS) hT.1 hK1).2)
      (fun S' ks he hq => by
        obtain ⟨r1, r2, r3, r4⟩ := updL_doc σ kidsT path ks S' (by rw [var_eq he]; exact hS) hT.1 hK1 hq.1 hq.2
        exact ⟨r1.trans he, r2, r3, r4⟩)
      us (fun u hu => ⟨hc.1 u hu, hk.2.1 u hu⟩) hk.1 S rfl
    have e2 := updL_doc σ restT path rest _ (by rw [var_eq s1]; exact hS) hT.2 hK2 hc.2 hk.2.2
    refine slot_case _ (fun S' rest => updL C S' path restT rest)
      (fun us => (onU us).map IUnit.key = (if truthy (σ v) then [[1]] else []) ∧ ∀ u ∈ onU us, DocL σ kidsT u.kids)
      (fun us => ∀ u ∈ us, ConfL kidsT u.kids) (fun us => (us.map IUnit.key).Nodup ∧ ∀ u ∈ us, KDL kidsT u.kids)
      (fun us is => by simp only [DocL, and_assoc]) (fun us is => by simp only [ConfL])
      (fun us is => by simp only [KDL, and_assoc]) s1 ⟨s2.trans (by rw [← hS]; split <;> simp_all), s4⟩
      (fun u hu => (s5 u hu).1) ⟨s3, fun u hu => (s5 u hu).2⟩ e2
  | .keyb id v kidsT :: restT, path, .slot sc us :: rest, S, hS, hT, hK, hc, hk => by
    rw [updL_keyb]
    simp only [ConfL, KDL, DocT, Bool.and_eq_true] at hc hk hT
    have hK1 : KeysND σ kidsT := keysND_sub hK (fun w hw => by simp [eachVarsL, hw])
    have hK2 : KeysND σ restT := keysND_sub hK (fun w hw => by simp [eachVarsL, hw])
    obtain ⟨s1, s2, s3, s4, s5⟩ := slotUpd_doc C S.env (some (S.var v))
      (fun S k => let (S, a, ms) := instL C S (some true) (path ++ [k.headD 0]) kidsT; (intros C S ms, a))
      (fun S' ks => updL C S' (path ++ [(S.var v).headD 0]) kidsT ks) (DocL σ kidsT)
      (fun ks => ConfL kidsT ks ∧ KDL kidsT ks)
      (fun S' k he => by
        refine ⟨by simp only; rw [intros_env, instL_env]; exact he, conf_instL (C := C) _ _ _ _, ?_⟩
        exact (instL_doc C σ kidsT S' _ _ (by rw [var_eq he]; exact hS) hT.1 hK1).2)
      (fun S' ks he hq => by
        obtain ⟨r1, r2, r3, r4⟩ := updL_doc σ kidsT _ ks S' (by rw [var_eq he]; exact hS) hT.1 hK1 hq.1 hq.2
        exact ⟨r1.trans he, r2, r3, r4⟩)
      us (fun u hu => ⟨hc.1 u hu, hk.2.1 u hu⟩) hk.1 S rfl
    have e2 := updL_doc σ restT path rest _ (by rw [var_eq s1]; exact hS) hT.2 hK2 hc.2 hk.2.2
    refine slot_case _ (fun S' rest => updL C S' path restT rest)
      (fun us => (onU us).map IUnit.key = [σ v] ∧ ∀ u ∈ onU us, DocL σ kidsT u.kids)
      (fun us => ∀ u ∈ us, ConfL kidsT u.kids) (fun us => (us.map IUnit.key).Nodup ∧ ∀ u ∈ us, KDL kidsT u.kids)
      (fun us is => by simp only [DocL, and_assoc]) (fun us is => by simp only [ConfL])
      (fun us is => by simp only [KDL, and_assoc]) s1 ⟨s2.trans (by rw [← hS]; rfl), s4⟩
      (fun u hu => (s5 u hu).1) ⟨s3, fun u hu => (s5 u hu).2⟩ e2
  | .dyn id v dirs td kidsT :: restT, path, .slot sc us :: rest, S, hS, hT, hK, hc, hk => by
    rw [updL_dyn]
    simp only [ConfL, KDL, DocT, Bool.and_eq_true] at hc hk hT
    have hK1 : KeysND σ kidsT := keysND_sub hK (fun w hw => by simp [eachVarsL, hw])
    have hK2 : KeysND σ restT := keysND_sub hK (fun w hw => by simp [eachVarsL, hw])
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := dynUpd_doc C σ S path id v dirs td kidsT us hS hT.1 hK1
      (fun path ks S' h1 h2 h3 => updL_doc σ kidsT path ks S' h1 hT.1 hK1 h2 h3) hc.1 hk.1 hk.2.1
    have e2 := updL_doc σ restT path rest _ (by rw [var_eq s1]; exact hS) hT.2 hK2 hc.2 hk.2.2
    refine slot_case _ (fun S' rest => updL C S' path restT rest)
      (fun us => (onU us).map IUnit.key = (if truthy (σ v) then [σ v] else []) ∧
        ∀ u ∈ onU us, ∃ iid ms kids, u.kids = [.el iid ms kids] ∧ DocL σ kidsT kids)
      (fun us => ∀ u ∈ us, ∃ iid ms kids, u.kids = [.el iid ms kids] ∧ ConfL kidsT kids)
      (fun us => (us.map IUnit.key).Nodup ∧ ∀ u ∈ us, ∀ iid ms kids, u.kids = [.el iid ms kids] → KDL kidsT kids)
      (fun us is => by simp only [DocL, and_assoc]) (fun us is => by simp only [ConfL])
      (fun us is => by simp only [KDL, and_assoc]) s1 ⟨s2, s3⟩ s4 ⟨s5, s6⟩ e2
  | .each id v body :: restT, path, .slot sc us :: rest, S, hS, hT, hK, hc, hk => by
    rw [updL_each]
    simp only [ConfL, KDL, DocT, Bool.and_eq_true] at hc hk hT
    have hK2 : KeysND σ restT := keysND_sub hK (fun w hw => by simp [eachVarsL, hw])
    have hnd : (S.var v).Nodup := by rw [hS]; exact hK v (by simp [eachVarsL])
    have E := fun anim => eachUpd_doc C S.env anim
      ((S.view.lookup v).getD (S.var v)) (S.var v)
      (fun S k => let (S, a, ms) := instL C S (some true) (path ++ [k]) body; (intros C S ms, a))
      (fun S k ks => updL C S (path ++ [k]) body ks) (DocL σ body)
      (fun ks => ConfL body ks ∧ KDL body ks)
      (fun S' k he => by
        have hc' := conf_instL (C := C) body (some true) (path ++ [k]) S'
        refine ⟨by simp only; rw [intros_env, instL_env]; exact he, (flat_doc σ body _ hT.1 hc').1, hc',
          (flat_doc σ body _ hT.1 hc').2⟩)
      (fun S' k ks he hq => by
        obtain ⟨r1, r2, r3, r4⟩ := updL_doc σ body (path ++ [k]) ks S' (by rw [var_eq he]; exact hS)
          (flat_docT body hT.1) (flat_keys σ body hT.1) hq.1 hq.2
        exact ⟨r1.trans he, r2, r3, r4⟩)
      (fun ks hq => (flat_doc σ body ks hT.1 hq.1).1)
      us (fun u hu => ⟨hc.1 u hu, hk.2.1 u hu⟩) hk.1 hnd S rfl
    refine slot_case _ (fun S' rest => updL C S' path restT rest)
      (fun us => List.Perm ((onU us).map IUnit.key) ((σ v).map (fun k => [k])) ∧ ∀ u ∈ onU us, DocL σ body u.kids)
      (fun us => ∀ u ∈ us, ConfL body u.kids) (fun us => (us.map IUnit.key).Nodup ∧ ∀ u ∈ us, KDL body u.kids)
      (fun us is => by simp only [DocL, and_assoc]) (fun us is => by simp only [ConfL])
      (fun us is => by simp only [KDL, and_assoc]) (E _).1 ⟨by rw [← hS]; exact (E _).2.1, (E _).2.2.2.1⟩
      (fun u hu => ((E _).2.2.2.2 u hu).1) ⟨(E _).2.2.1, fun u hu => ((E _).2.2.2.2 u hu).2⟩ ?_
    exact updL_doc σ restT path rest _ (by rw [var_eq ((E _).1)]; exact hS) hT.2 hK2 hc.2 hk.2.2
  | .later kidsT :: restT, path, _ :: rest, S, hS, hT, hK, hc, hk => by simp [DocT] at hT
  | .el id dirs an td kidsT :: restT, path, .slot sc us :: rest, S, hS, hT, hK, hc, hk => by simp [ConfL] at hc
  | .ifb id v kidsT :: restT, path, .el iid ms kids :: rest, S, hS, hT, hK, hc, hk => by simp [ConfL] at hc
  | .keyb id v kidsT :: restT, path, .el iid ms kids :: rest, S, hS, hT, hK, hc, hk => by simp [ConfL] at hc
  | .dyn id v dirs td kidsT :: restT, path, .el iid ms kids :: rest, S, hS, hT, hK, hc, hk => by simp [ConfL] at hc
  | .each id v body :: restT, path, .el iid ms kids :: rest, S, hS, hT, hK, hc, hk => by simp [ConfL] at hc
  | .nested :: restT, path, i :: rest, S, hS, hT, hK, hc, hk => by
    cases i with
    | el iid ms kids => simp [ConfL] at hc
    | slot sc us =>
      rw [updL_nested]
      simp only [ConfL, KDL, DocT] at hc hk hT
      obtain ⟨rfl, hc2⟩ := hc
      have e2 := updL_doc σ restT path rest S hS hT (keysND_sub hK (fun w hw => by simp [eachVarsL, hw])) hc2 hk
      refine ⟨e2.1, ?_, ?_, ?_⟩ <;> simp only [DocL, ConfL, KDL]
      · exact ⟨trivial, e2.2.1⟩
      · exact ⟨trivial, e2.2.2.1⟩
      · exact e2.2.2.2

/-! ## The steps of the client keep the shown content (sec-flush, sec-outros, transition.intro.async) -/

/-- The shown content of the tree of a state (sec-outros, sec-instantiatefragment) is the one that the
    template selects for the current
    values, and the keys of every block are distinct. -/
def Good (S : UState F) : Prop := DocL S.var C.prog S.tree ∧ KDL C.prog S.tree

/-- The sweep keeps `Good` (sec-outros). -/
theorem good_sweep {S : UState F} (h : Good C S) : Good C (sweep S) := by
  have e : (sweep S).var = S.var := var_eq (sweep_env S)
  unfold Good
  rw [e]
  exact ⟨sweepL_doc _ _ _ S h.1, sweepL_kd _ _ S h.2⟩

/-- A state that differs only outside the tree and the values keeps `Good`. -/
theorem good_of_eq {S S' : UState F} (h : Good C S) (he : S'.env = S.env) (ht : S'.tree = S.tree) : Good C S' := by
  unfold Good; rw [var_eq he, ht]; exact h

/-- Processing the due runs keeps `Good`: StartRun and FinishRun leave the tree, and the sweep
    keeps the shown content (sec-startrun, sec-finishrun, sec-outros). -/
theorem good_settle (T : F) : ∀ (fuel : Nat) (S : UState F), Good C S → Good C (settle C S T fuel)
  | 0, S, h => by simp only [settle]; exact h
  | fuel + 1, S, h => by
    simp only [settle]
    split
    · exact h
    · rename_i r d hn
      refine good_settle T fuel _ (good_sweep C (good_of_eq C h ?_ ?_))
      · split
        · split
          · rw [startRun_env]
          · rw [finishRun_env]
        · rfl
      · split
        · split
          · rw [startRun_tree]
          · rw [finishRun_tree]
        · rfl

/-- The end of a step keeps `Good` while the boundary has not failed (sec-flush). -/
theorem good_finish {S : UState F} (hf : S.failed = false) (h : Good C S) : Good C (finish C S) := by
  unfold MotionU.finish
  simp only
  have e : failCheck S = S := by unfold MotionU.failCheck; simp [hf]
  rw [e]
  exact good_settle C _ _ _ (good_sweep C h)

theorem good_settleF (T : F) : ∀ (fuel : Nat) (S : UState F), Good C S → Good C (settleF C S T fuel)
  | 0, S, h => by simp only [settleF]; exact h
  | fuel + 1, S, h => by
    simp only [settleF]
    split
    · exact h
    · refine good_settleF T fuel _ (good_sweep C (good_of_eq C h ?_ ?_))
      · exact stepAt_env C _ _
      · unfold stepAt
        split
        · split
          · rw [startRun_tree]
          · rw [finishRun_tree]
        · rfl

/-- An animation frame keeps `Good` (transition.run.tick, sec-startrun, sec-finishrun, sec-outros). -/
theorem good_frameF {S : UState F} (h : Good C S) (T : F) : Good C (frameF C S T) := by
  have h1 := good_settleF C T (fuelOf S) S h
  exact good_of_eq C h1 ((frameF_env C S T).trans (settleF_env C T (fuelOf S) S).symm)
    (frameF_tail C S T).2.2.2.2.2.1

/-- Content without `later` nodes is left as it is by the resolution of promises
    (transition.intro.async). -/
theorem resolveL_id : ∀ (ns : List UNode) (is : List INode) (S : UState F), DocT ns = true →
    resolveL C S ns is = (S, is)
  | [], is, S, _ => by rw [resolveL.eq_1]
  | n :: ns, [], S, _ => by cases n <;> rw [resolveL.eq_def]
  | .el id dirs an td kidsT :: restT, .el iid ms kids :: rest, S, h => by
    simp only [DocT, Bool.and_eq_true] at h
    rw [resolveL.eq_2, resolveL_id kidsT kids S h.1]
    dsimp only
    rw [resolveL_id restT rest S h.2]
  | .later kidsT :: restT, _ :: rest, S, h => by simp [DocT] at h
  | .el id dirs an td kidsT :: restT, .slot sc us :: rest, S, h => by
    simp only [DocT, Bool.and_eq_true] at h
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all), resolveL_id restT rest S h.2]
  | .ifb id v kidsT :: restT, i :: rest, S, h => by
    simp only [DocT, Bool.and_eq_true] at h
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all), resolveL_id restT rest S h.2]
  | .keyb id v kidsT :: restT, i :: rest, S, h => by
    simp only [DocT, Bool.and_eq_true] at h
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all), resolveL_id restT rest S h.2]
  | .each id v kidsT :: restT, i :: rest, S, h => by
    simp only [DocT, Bool.and_eq_true] at h
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all), resolveL_id restT rest S h.2]
  | .dyn id v dirs td kidsT :: restT, i :: rest, S, h => by
    simp only [DocT, Bool.and_eq_true] at h
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all), resolveL_id restT rest S h.2]
  | .nested :: restT, i :: rest, S, h => by
    simp only [DocT] at h
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all), resolveL_id restT rest S h]

/-- The value of a variable in a list of values (`UState.var`; the values that a flush writes,
    sec-flush). -/
def envVal (e : List (Nat × Val)) (v : Nat) : Val := (e.lookup v).getD []

/-- **The states of the client whose each blocks never see duplicate keys**: `mount` with initial
    values and flushes whose values give the lists of the each blocks no duplicate keys
    (each.key.duplicate), animation frames (`frameF`) and the settlement of `later` content. -/
inductive KReach (C : UCtx F) : UState F → Prop where
  | mount (env0 : List (Nat × Val)) (intro : Bool) (hk : KeysND (envVal env0) C.prog) :
      KReach C (mount C env0 intro)
  | flush {S : UState F} (writes : List (Nat × Val)) (h : KReach C S)
      (hk : KeysND (envVal (writes.reverse ++ S.env)) C.prog) : KReach C (flush C S writes)
  | frame {S : UState F} (T : F) (h : KReach C S) : KReach C (frameF C S T)
  | resolve {S : UState F} (h : KReach C S) : KReach C (resolve C S)

theorem kreach_freach {S : UState F} (h : KReach C S) : FReach C S := by
  induction h with
  | mount env0 intro _ => exact .mount env0 intro
  | flush writes _ _ ih => exact .flush writes ih
  | frame T _ ih => exact .frame T ih
  | resolve _ ih => exact .resolve ih

/-- **The shown content of every reachable state is the content that the template selects for
    the current values** (sec-flush, sec-updatebranchslot, sec-createeachblock,
    sec-createifblock, sec-createkeyblock, sec-createsvelteelement, sec-outros; if.select,
    key.initial, svelte-element.create, svelte-element.falsy, each.render):
    after `mount` and any sequence of flushes, animation frames and settlements of `later`
    content, while the boundary has not failed, the units of the tree that are not being removed
    are exactly those that `DocL` selects for the current values, recursively, and the keys of
    every block are distinct. The units being removed (outros) are anywhere else. The template
    has no `later` node and each bodies of elements only (`DocT`, see the header). -/
theorem kreach_doc (hT : DocT C.prog = true) {S : UState F} (h : KReach C S) :
    S.failed = false → DocL S.var C.prog S.tree ∧ KDL C.prog S.tree := by
  induction h with
  | mount env0 intro hk =>
    intro hf
    unfold MotionU.mount at hf ⊢
    simp only at hf ⊢
    rw [finish_fl] at hf
    refine good_finish C hf ?_
    have key : ∀ (S0 : UState F), S0.var = envVal env0 →
        Good C (intros C { (instL C S0 none [] C.prog).1 with tree := (instL C S0 none [] C.prog).2.1, ie := true }
          (instL C S0 none [] C.prog).2.2) := by
      intro S0 hv
      have e : (intros C { (instL C S0 none [] C.prog).1 with tree := (instL C S0 none [] C.prog).2.1, ie := true }
          (instL C S0 none [] C.prog).2.2).var = S0.var :=
        var_eq ((intros_env C _ _).trans (instL_env C C.prog S0 none []))
      unfold Good
      rw [e, intros_tree, hv]
      exact instL_doc C (envVal env0) C.prog S0 none [] hv hT hk
    exact key _ rfl
  | flush writes h0 hk ih =>
    rename_i S
    intro hf
    unfold MotionU.flush at hf ⊢
    simp only at hf ⊢
    cases hS : S.failed
    · simp only [hS, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      rw [finish_fl] at hf
      refine good_finish C hf ?_
      have hs : ConfL C.prog S.tree := (freach_all (kreach_freach C h0)).2.1 hS
      have key : ∀ (S' : UState F), S'.var = envVal (writes.reverse ++ S.env) →
          Good C { (updL C S' [] C.prog S.tree).1 with tree := (updL C S' [] C.prog S.tree).2 } := by
        intro S' hv
        obtain ⟨r1, r2, r3, r4⟩ := updL_doc C (envVal (writes.reverse ++ S.env)) C.prog []
          S.tree S' hv hT hk hs (ih hS).2
        have e : ({ (updL C S' [] C.prog S.tree).1 with tree := (updL C S' [] C.prog S.tree).2 } : UState F).var
            = S'.var := var_eq r1
        unfold Good
        rw [e, hv]
        exact ⟨r2, r4⟩
      exact key _ rfl
    · simp only [hS, ↓reduceIte] at hf; cases hf
  | frame T h0 ih =>
    rename_i S
    intro hf
    have hf0 : S.failed = false := by
      rw [(frameF_tail C S T).2.2.2.1, settleF_fl] at hf; exact hf
    exact good_frameF C (ih hf0) T
  | resolve h0 ih =>
    rename_i S
    intro hf
    unfold MotionU.resolve at hf ⊢
    cases hS : S.failed
    · simp only [hS, Bool.false_eq_true, ↓reduceIte, resolveL_id C _ _ _ hT] at hf ⊢
      exact good_finish C (by first | rfl | simp [hS]) (good_of_eq C (ih hS) rfl rfl)
    · simp only [hS, ↓reduceIte] at hf; cases hf

end Doc
end MotionU
end SvelteRender
