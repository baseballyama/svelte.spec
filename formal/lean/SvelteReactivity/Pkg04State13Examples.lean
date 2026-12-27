/-
  Annex D.1, package 04-state-13: the hypotheses of the theorems hold for the executable and can hold together (sec-state-dev-diagnostics).
-/
import SvelteReactivity.Pkg04State13Own
import SvelteReactivity.Pkg04State13Command

namespace SvelteReactivity.Pkg04State13.Examples

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06 SvelteReactivity.Pkg04State13 SvelteReactivity.Pkg04State13.Cmd
open SvelteReactivity.Pkg04State05.Cmd (PV O)
open SvelteReactivity.StateExt.Rows46 (Search aLen)

/-! ### `Quiet` holds for every context of the executable -/

theorem fns (dev : Bool) : EnvKeepW (E dev) := fun _ _ _ => .pure _
theorem fns0 : EnvKeepW E0 := fun _ _ _ => .pure _
theorem keepW_len0 (a : XJ PV) : KeepW (aLen E0 a) := .bind (KeepW.vGet fns0 _ _) (fun _ => .pure _)
theorem keepW_joinParts (v : XJ PV) : ∀ l, KeepW (joinParts v l)
  | [] => .pure _
  | _ :: l => .bind (KeepW.vGet fns0 _ _) (fun _ => .bind (keepW_joinParts v l) (fun _ => .pure _))
theorem prims (dev : Bool) : KeepW.Prims (E dev) := fun v => by
  show KeepW (toPrim v)
  unfold toPrim
  refine .bind .getH (fun h => ?_)
  split
  · exact .bind (keepW_len0 v) (fun _ => .bind (keepW_joinParts v _) (fun _ => .pure _))
  · exact .pure _
theorem keepW_bin (op : String) (x y : XJ PV) : KeepW (Pkg04State05.Cmd.bin op x y) := by
  unfold Pkg04State05.Cmd.bin
  split
  · exact fun _ => rfl
  · exact .pure _
  · exact .pure _
  · split <;> exact .pure _
  · exact .pure _
theorem keepW_phas (i : Nat) (k : PKey) : KeepW (phas E0 i k) := by
  intro h
  unfold phas
  split
  · exact KeepW.pure _ h
  · rename_i r hr
    refine KeepW.bind ?_ (fun has h => ?_) h
    · split
      · exact .bind (.peekS _) (fun _ => .pure _)
      · exact .pure _
    · split
      · refine KeepW.bind ?_ (fun s => .bind (.getS s) (fun _ => .pure _)) h
        split
        · exact .pure _
        · refine .bind ?_ (fun _ => .createProp _ _ _)
          unfold initial
          split
          · exact .bind (.tGet fns0 _ _ _) (fun x => .bind (.of_mem (F := fun h => proxifyO E0 (ownAs h _) x) (fun h => .proxifyO E0 _ x)) (fun _ => .pure _))
          · exact .pure _
      · exact KeepW.pure _ h
theorem keepW_vHas (v : XJ PV) (k : PKey) : KeepW (vHas E0 v k) := by
  intro h; unfold vHas; split
  · exact keepW_phas _ _ h
  · exact KeepW.pure _ h
theorem keepW_firstIndex (m : Search) (a item : XJ PV) : ∀ l, KeepW (firstIndex m a item l)
  | [] => .pure _
  | i :: l => by
    unfold firstIndex
    refine .bind ?_ (fun has => ?_)
    · split
      · exact .pure _
      · exact keepW_vHas _ _
    · split
      · refine .bind (KeepW.vGet fns0 _ _) (fun x => ?_)
        have ih := keepW_firstIndex m a item l
        repeat' split
        all_goals first
          | exact KeepW.pure _
          | exact ih
      · exact keepW_firstIndex m a item l
theorem keepW_search (m : Search) (a item : XJ PV) (fi : Option (XJ PV)) : KeepW (search m a item fi) := .bind (keepW_len0 a) (fun _ => keepW_firstIndex _ _ _ _)

/-- Every context of the executable whose attributes are quiet is `Quiet`, in particular code outside components. -/
theorem quiet (C : Ctx PV) (dev : Bool) (hE : C.E = E dev) (hJ : C.J = J) (ha : ∀ k, KeepW (propGet C.args k)) : Quiet C := by
  refine ⟨by rw [hE]; exact fns dev, by rw [hE]; exact prims dev, ?_, ?_, ?_, ?_, ha⟩ <;> rw [hJ]
  · exact keepW_bin
  · exact fun _ _ _ => rfl
  · exact keepW_search
  · exact fun _ _ => .bind (keepW_bin _ _ _) (fun _ => .bind (keepW_bin _ _ _) (fun _ => .pure _))
theorem quiet_base (dev svelte : Bool) : Quiet (base dev svelte) := quiet _ dev rfl rfl (fun _ => .pure _)

/-- The hypothesis on the mode of `production_none`. -/
example : (base false true).E.dev = false ∨ (base false true).client = false := .inl rfl

/-! ### A memory -/

/-- `0` is the object `{ n: 1 }`, `1` the array of its state proxy, and the state proxy `0` has the target `0`. -/
def h : H PV := ⟨[⟨.ho 0, [], 1, false, 0⟩], [.ord false [(.str "n", .prim (.num 1))] 0, .ord true [(.idx 0, .prx 0)] 1], 2, none, 0, false, [], [], [], []⟩
def σ : Nat → SV PV := fun _ => .unset
def eq : Nat → SV PV → SV PV → Bool := fun _ => svEq O
/-- Compiled code with the state proxy `p`, its target `o` and the array `l`. -/
def C : Ctx PV := { base true true with scope := [("p", .const (.prx 0)), ("o", .const (.ho 0)), ("l", .const (.ho 1))] }

theorem wf : WF C.E h := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro j r hr
  match j with
  | 0 => cases hr; rfl
  | j + 1 => cases hr

/-- `strict_equality_target`, with no hypothesis left: `p === o` is false and warns, and `p !== o` is true and warns. -/
example (neg : Bool) (used : Bool) : ∃ h4 σ4, Runs eq (eval C used (.eq ⟨false, neg⟩ (.ident "p") (.ident "o"))) h σ (.prim (.bool neg)) h4 σ4 ∧ h4.warns = ["state_proxy_equality_mismatch"] := by
  have ha : Runs eq (eval C true (.ident "p")) h σ (.prx 0) h σ := by rw [eval]; exact ⟨rfl, rfl⟩
  have hb : Runs eq (eval C true (.ident "o")) h σ (⟨.ho 0, [], 1, false, 0⟩ : PR PV).target h σ := by rw [eval]; exact ⟨rfl, rfl⟩
  exact strict_equality_target (quiet_base true true |>.scope _ _) rfl rfl rfl ⟨false, neg⟩ rfl _ _ used ha hb wf rfl rfl
/-- `UnwrappedDiffers` holds of the loose operator too. -/
example : UnwrappedDiffers C eq ⟨true, false⟩ (.prx 0) (.ho 0) false h σ := ⟨true, h, σ, ⟨rfl, rfl⟩, by decide⟩

/-- `SearchWarns`, through `Elements` of an ordinary array: `l` contains the state proxy, and the item is its target. -/
theorem elements : Elements C eq (.ho 1) 1 (fun _ => .prx 0) h σ :=
  elements_ordinary (ps := [(.idx 0, .prx 0)]) rfl rfl (fun j hj => by cases j with | zero => rfl | succ j => omega) σ
example : SearchWarns C eq .includes (.ho 1) (.ho 0) none none h σ := (array_method_elements elements none).mpr ⟨rfl, rfl, rfl, rfl, 0, by decide, trivial, rfl⟩
example : ¬ SearchWarns C eq .lastIndexOf (.ho 1) (.ho 0) (some (.prim (.num (-1)))) none h σ := fun hs => by
  obtain ⟨_, _, _, _, i, _, h2, _⟩ := (array_method_elements elements none).mp hs
  have h2 : (i : Int) ≤ -1 := h2
  omega
/-- The method that the theorem is about finds nothing. -/
example : Runs eq (C.J.search .includes (.ho 1) (.ho 0) none) h σ none h σ := ⟨rfl, rfl⟩

/-- `CallRuns` and `ConsoleCallee`: `console.log(p)`. -/
example : ConsoleCallee C (.ident "console") (.name "log") := ⟨rfl, rfl, "log", by decide, .inl rfl⟩
example : ¬ ConsoleCallee C (.ident "console") (.literal (.str "log")) := by rintro ⟨_, _, n, _, h | h⟩ <;> cases h
example : ∃ f, C.J.native f = some (.console "log") ∧ CallRuns C eq (.ident "console") (.name "log") (.cons false (.ident "p") .nil) h σ (.ext 10) f [.prx 0] h σ :=
  ⟨.ext 106, rfl, .str "log", h, σ, h, σ, h, σ, by rw [eval]; exact ⟨rfl, rfl⟩, by rw [evalKey]; exact ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    by simp only [evalArgs, eval]; exact ⟨rfl, rfl⟩⟩

/-- The source of the property `x` of the state proxy holds a state proxy; `Stale` holds when the value of the assignment was its target. -/
def h1 : H PV := { h with prx := [⟨.ho 0, [(.str "x", 2)], 1, false, 0⟩], nsrc := 3, inits := [(2, .js (.prx 0))] }
example : Stale C eq true .nullish (.prx 0) (.str "x") (.ho 0) h1 σ := ⟨⟨rfl, rfl, rfl⟩, rfl, .inr (.inr (.inr rfl)), .prx 0, h1, σ, ⟨rfl, rfl⟩, rfl, rfl⟩

/-! ### Ownership -/

/-- The local binding `renamed` of the prop `object`. -/
def d : Field PV := ⟨.str "object", .str "renamed", false, none, none⟩
/-- An instance with a parent, which passes the state proxy as `object` without `bind:`. -/
def own : Ctx PV := { base true true with args := [(.str "object", .value (.prx 0))], hasParent := true, scope := [("renamed", .prop d), ("object", .prop { d with name := .str "object" }), ("rest", .rest [])] }
theorem quiet_own : Quiet own := quiet _ true rfl rfl (keepW_args (.value _) (.pure _))
where
  keepW_args (a : Arg PV) (ha : KeepW a.read) (k : PKey) : KeepW (propGet [(.str "object", a)] k) := by
    unfold propGet argOf argOf; split
    · rename_i h; split at h
      · cases h; exact ha
      · cases h
    · exact .pure _
/-- `Owns` holds together: `renamed.x.n = ...`, where `x` is a state proxy. -/
example : Owns own eq (.member (.ident "renamed") (.name "x")) (.name "n") h1 σ where
  compiled := ⟨rfl, rfl, rfl⟩
  notIgnored := by decide
  parent := rfl
  prop := by
    refine ⟨"renamed", [.name "x"], d, rfl, rfl, by simp, ⟨_, rfl, by simp⟩, [.str "x"], h1, σ, .prx 0, h1, σ, ?_, ⟨rfl, rfl⟩, ?_⟩
    · exact .cons (by rw [evalKey]; exact ⟨rfl, rfl⟩) .nil
    · exact .step (w := .prx 0) (h1 := h1) (σ1 := σ) (A := [.get 2]) rfl rfl (.last rfl)
/-- `ownership_mutation` with the hypotheses discharged, for an update expression: `object.n++` in the child adds one warning, and has the old value. -/
example : ∃ h2 σ2, Runs eq (eval own false (.update false false (.ident "object") (.name "x"))) h1 σ (.prim .nan) h2 σ2 ∧ h2.warns = ["ownership_invalid_mutation"] := by
  obtain ⟨h2, σ2, r1, r2⟩ := ownership_mutation (eq := eq) quiet_own (.update false false) false (k := .name "x") (o := .ident "object") (h := h1) (σ := σ) (by
    simp only [unchecked, eval, evalKey]; exact ⟨rfl, rfl⟩)
  exact ⟨h2, σ2, r1, r2.1 ⟨⟨rfl, rfl, rfl⟩, by decide, rfl, "object", [], _, rfl, rfl, by simp, ⟨_, rfl, by simp⟩, [], _, _, .prx 0, _, _, .nil, ⟨rfl, rfl⟩, .last rfl⟩⟩
/-- `ownership_rest` and `ownership_bound_or_unset`: the forms of their hypotheses. -/
example : chainOf (.member (.member (.ident "rest") (.name "object")) (.name "x") : Ex PV) = some ("rest", [.name "object", .name "x"]) ∧ own.binding "rest" = some (.rest []) := ⟨rfl, rfl⟩
/-- `Binds` holds together: `bind:v={object}`. -/
example : Binds own eq (.ident "object") h1 σ where
  compiled := ⟨rfl, rfl, rfl⟩
  notIgnored := by decide
  parent := rfl
  prop := ⟨"object", [], _, rfl, rfl, rfl, _, rfl, by simp⟩
  value := ⟨.prx 0, h1, σ, by rw [eval]; exact ⟨rfl, rfl⟩, rfl⟩

/-! ### Comments -/

/-- `ignored_statement`, with no hypothesis left but the state: a comment that lists the code. -/
example (e : Ex PV) (h : H PV) : ∃ l, ((exec own [.expr [" svelte-ignore state_referenced_locally, ownership_invalid_mutation"] e] h).exec eq σ).1.mem.warns = h.warns ++ l ∧ "ownership_invalid_mutation" ∉ l := by
  have hm : "ownership_invalid_mutation" ∈ SvelteStatic.Ctx.ignoreCodes true " svelte-ignore state_referenced_locally, ownership_invalid_mutation" := by decide
  obtain ⟨text, ht⟩ := (SvelteStatic.Pkg02Markup05.isIgnoreComment_iff " svelte-ignore state_referenced_locally, ownership_invalid_mutation").mp (by decide)
  exact ignored_statement quiet_own List.mem_cons_self ht ((SvelteStatic.Pkg02Markup05.mem_ignoreCodes_runes ht _).mp hm) e eq σ h
#guard ignoredBy [" svelte-ignore a ownership_invalid_mutation"] = ["a"] ∧ ignoredBy [" see svelte-ignore ownership_invalid_mutation"] = [] ∧ ignoredBy ["svelte-ignore a, b", " svelte-ignore c"] = ["a", "b", "c"]

/-! ### The global variables -/

/-- `rune_outside_iff`: a program with a load and without an assignment to `$state`, from an empty global object. -/
example : (World.after ([] : World Nat) [.assign "$derived" (some 1), .load true, .read "$state"]).read "$state" = .runtimeError "rune_outside_svelte" :=
  (rune_outside_iff (by decide) rfl (by simp)).mpr (.inl (by simp))
#guard World.reads ([] : World Nat) [.read "$state", .load true, .read "$state", .assign "$state" (some 1), .load true, .read "$state", .read "$x",
    .assign "$state" none, .read "$state", .assign "$x" none, .read "$x"] =
  [.referenceError, .runtimeError "rune_outside_svelte", .value (some 1), .referenceError, .runtimeError "rune_outside_svelte", .value none]

end SvelteReactivity.Pkg04State13.Examples
