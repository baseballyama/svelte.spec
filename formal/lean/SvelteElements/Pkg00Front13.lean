/-
  Annex D.12 (SvelteElements), work package 00-front-13: **the compile warnings of a compiler**
  (conformance.compiler.warnings, conformance.compiler.no-other-warnings), for components and Svelte modules, with
  the warnings about compile options, the `warningFilter` option, the style sheet, and a compiler instance that
  compiles one source after another. The subcommand `pkg-00-front-13` runs `session`.

  * `run` compiles one source: it is rejected when the checks of the compiler (`Pkg01SourceText11.compile`,
    `compileModule`, `sheetErrors`) report an error, and its warnings are given otherwise.
  * `required` is the specification: how often a warning with a given code at a given place is required.
  * `session_warnings` is the theorem of the two requirements.
-/
import SvelteStatic.Pkg00Front13Main
import SvelteElements.Pkg01SourceText11Command
import SvelteElements.Pkg00Front13Template
import SvelteStyle.Pkg17Styling05
import SvelteStyle.Pkg17Styling05Ignore

namespace SvelteElements.Pkg00Front13

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Pkg00Front13
open SvelteStatic.Pkg02Markup05 (JsFacts JsIgnored jsB jsB_iff srcOf)
open SvelteElements.Pkg01SourceText11 (PVal restInput)
open SvelteElements.Pkg01SourceText09 (effectiveOption)
open SvelteStyle.Pkg17Styling05 (Distinct Visits CommentBefore)

/-! ## Compile options -/

/-- The options that cause a warning, with its code (options.compile.deprecated-warning,
    options.compile.removed-warning, sec-compile-options-warnings). A module compilation ignores the options that
    only a component compilation has, and the removed ones. -/
def optionRules (isModule : Bool) : List (String × String) :=
  (if isModule then [] else
    [("accessors", "options_deprecated_accessors"), ("immutable", "options_deprecated_immutable"),
     ("loopGuardTimeout", "options_removed_loop_guard_timeout"),
     ("enableSourcemap", "options_removed_enable_sourcemap"), ("hydratable", "options_removed_hydratable")]) ++
  [("generate", "options_renamed_ssr_dom")]

/-- The test of the executable: whether the value `v` of the option `n` causes the warning. -/
def warnsB (n : String) (v : OptValue) : Bool :=
  if n = "generate" then match v with
    | .string s => decide (s = "dom" ∨ s = "ssr")
    | _ => false
  else match v with
    | .undefined => false
    | _ => true

/-- **The condition of a warning about a compile option**: `generate` has one of the old values, and any other
    option of `optionRules` has a value other than undefined. -/
def Warns (n : String) (v : OptValue) : Prop :=
  (n = "generate" ∧ (v = .string "dom" ∨ v = .string "ssr")) ∨ (n ≠ "generate" ∧ v ≠ .undefined)

theorem warnsB_iff (n : String) (v : OptValue) : warnsB n v = true ↔ Warns n v := by
  unfold warnsB Warns
  by_cases h : n = "generate"
  · cases v <;> simp [h]
  · cases v <;> simp [h]

/-- The warnings about the options object `o`. They have no position. -/
def optionHits (isModule : Bool) (o : OptValue) : List Warning :=
  ((optionRules isModule).filter fun r => warnsB r.1 (o.get r.1)).map fun r => (r.2, noSpan)

/-- The occurrences of the condition of the code `k` among the compile options. -/
noncomputable def optionOcc (isModule : Bool) (o : OptValue) (k : String) : List Span :=
  occ (optionRules isModule) (fun _ => noSpan) fun r => r.2 = k ∧ Warns r.1 (o.get r.1)

theorem optionHits_times (isModule : Bool) (o : OptValue) (k : String) (s : Span) :
    times (k, s) (optionHits isModule o) = times s (optionOcc isModule o k) := by
  unfold optionHits optionOcc
  rw [← hits_eq (test := fun r => decide (r.2 = k) && warnsB r.1 (o.get r.1))
    (fun r _ => by rw [Bool.and_eq_true, decide_eq_true_eq, warnsB_iff])]
  unfold hits
  generalize optionRules isModule = l
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.filter_cons, List.filter_cons]
    unfold times at ih ⊢
    by_cases hk : r.2 = k <;> cases hw : warnsB r.1 (o.get r.1) <;>
      simp [hk, ih, List.countP_cons]

/-! ## The filter -/

/-- The implementation-defined properties of the object that `warningFilter` gets for a warning. -/
abbrev Extra := Warning → List OptProp

/-- Whether `warningFilter` lets a warning pass. -/
def passesB (o : PVal) (extra : Extra) (w : Warning) : Bool :=
  match (o.get "warningFilter").asFn with
  | some f => (f (.object (⟨"code", .string w.1⟩ :: extra w))).truthy
  | none => true

/-- **options.compile.warning-filter**: if `warningFilter` is a function, it does not return a falsy value for the
    object of the warning. -/
def Passes (o : PVal) (extra : Extra) (w : Warning) : Prop :=
  ∀ f, (o.get "warningFilter").asFn = some f → (f (.object (⟨"code", .string w.1⟩ :: extra w))).truthy = true

theorem passesB_iff (o : PVal) (extra : Extra) (w : Warning) : passesB o extra w = true ↔ Passes o extra w := by
  unfold passesB Passes
  cases (o.get "warningFilter").asFn <;> simp

/-! ## A component -/

/-- A component compilation: the input of `Pkg01SourceText11.compile`, the comments and literals of its JavaScript,
    and the forms of the expressions in its attributes, which the analysis of the style sheet reads
    (sec-possibleattributevalues). -/
structure Comp where
  input : Pkg01SourceText11.Input
  js : JsFacts
  component : Component
  forms : Forms := []
  extra : Extra := fun _ => []

/-- The rules of the style sheet of a component (at most one, source.styles.single), if it has one. -/
def sheetOf (c : Component) : List SvelteStyle.Item :=
  c.styles.head?.toList.flatMap fun s => SvelteStyle.Pkg17Styling01.ofSheet s.sheet

/-- The span that stands for the complex selector at the position `i`. -/
def selectorSpan (i : Nat) : Span := ⟨i, i⟩

section
variable (fs : Forms) (u : UInput) (js : JsFacts) (c : Component)

/-- The complex selectors of the style sheet, each once. -/
def selectors : List Nat :=
  (SvelteStyle.Pkg17Styling05.occItems (SvelteStyle.envOf (sheetOf c) false) [] (sheetOf c)).map (·.c.id)

/-- The complex selectors that PruneStyleSheet marks as used for the analyzed template of the component
    (sec-prunestylesheet, sec-css-analysis-template). -/
def used : List Nat := match c.styles with
  | [] => []
  | _ => usedSelectors (sheetOf c) (template u c fs)

/-- **css.unused.warning**: the complex selector at `i` is visited and not used, and it is not the argument of a
    selector that is not used. -/
def Unused (i : Nat) : Prop := ∃ q o, Visits (sheetOf c) q o ∧ o.c.id = i ∧
  o.c.id ∉ used fs u c ∧ ∀ o', q = some o' → o'.c.id ∈ used fs u c

/-- The complex selectors that the executable reports. -/
def unused : List Nat := SvelteStyle.Pkg17Styling05.wItems (used fs u c) (sheetOf c)

/-- options.element.missing-custom-element, as the executable decides it. -/
def missing : List Span := hits (c.options.flatMap XCtx.plainAttrs) (·.span) fun a =>
  decide (a.name = "customElement") && decide (effectiveOption u.compileOptions = some false) &&
    match (Pkg00Front07.rulesCtx u c).readCustomElement a with | .ok _ => true | .error _ => false

/-- The occurrences of options.element.missing-custom-element: an attribute `customElement` of `<svelte:options>`
    with a valid value, when the effective option is `false`. -/
noncomputable def missingOcc : List Span := occ (c.options.flatMap XCtx.plainAttrs) (·.span) fun a =>
  (a.name = "customElement" ∧ effectiveOption u.compileOptions = some false) ∧
    Pkg00Front07.ValidValue (uSyn u.groups u.syntax) a.value

theorem missing_eq : missing u c = missingOcc u c :=
  hits_eq fun a _ => by
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    refine and_congr_right fun _ => Iff.trans ?_ (Pkg00Front07.readCustomElement_iff (Pkg00Front07.rulesCtx u c) a)
    cases (Pkg00Front07.rulesCtx u c).readCustomElement a <;> simp

/-- All warnings of the rules, before suppression. -/
def rawAll : List Warning :=
  raw u js c ++ (missing u c).map (Prod.mk "options_missing_custom_element") ++
    ((unused fs u c).map selectorSpan).map (Prod.mk "css_unused_selector")

/-- **The occurrences of the conditions of the code `k` in a component** (conformance.compiler.warnings): those of
    `clauses` and of the accessibility clauses, options.element.missing-custom-element and css.unused.warning. -/
noncomputable def conditions (k : String) : List Span :=
  occurrences u js c k ++ (if "options_missing_custom_element" = k then missingOcc u c else []) ++
    (if "css_unused_selector" = k then occ (selectors c) selectorSpan (Unused fs u c) else [])

theorem nodup_ext_times {l m : List Span} (hl : l.Nodup) (hm : m.Nodup) (h : ∀ x, x ∈ l ↔ x ∈ m) (s : Span) :
    times s l = times s m := by
  rw [times_nodup hl, times_nodup hm]
  by_cases hs : s ∈ l
  · rw [ite_eq_left hs, ite_eq_left ((h s).mp hs)]
  · rw [ite_eq_right hs, ite_eq_right (fun h' => hs ((h s).mpr h'))]

theorem selectorSpan_inj {i j : Nat} (h : selectorSpan i = selectorSpan j) : i = j := congrArg Span.start h

/-- Each unused complex selector is reported once. -/
theorem css_times (hd : Distinct (sheetOf c)) (s : Span) :
    times s ((unused fs u c).map selectorSpan) =
      times s (occ (selectors c) selectorSpan (Unused fs u c)) := by
  have hsub : (unused fs u c).Sublist (selectors c) := SvelteStyle.Pkg17Styling05.wItems_sub _ (used fs u c) (sheetOf c) []
  have hn : (unused fs u c).Nodup := hd.sublist hsub
  have key : ∀ i, i ∈ unused fs u c ↔ Unused fs u c i := SvelteStyle.Pkg17Styling05.reported_iff (used fs u c) (sheetOf c)
  refine nodup_ext_times (nodup_map_on hn fun a _ b _ h => selectorSpan_inj h)
    (occ_nodup (nodup_map_on hd fun a _ b _ h => selectorSpan_inj h)) (fun x => ?_) s
  rw [mem_occ, List.mem_map]
  refine exists_congr fun i => ?_
  rw [key]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨hsub.subset ((key i).mpr h), h, rfl⟩
  · rintro ⟨_, h, rfl⟩; exact ⟨h, rfl⟩

theorem rawAll_times (hw : wellFormed u c = true) (hd : Distinct (sheetOf c)) (k : String) (s : Span) :
    times (k, s) (rawAll fs u js c) = times s (conditions fs u js c k) := by
  unfold rawAll conditions
  rw [times_append, times_append, times_append, times_append, raw_times u js c hw, times_label, times_label,
    missing_eq]
  congr 1
  · congr 1; split <;> rfl
  · split
    · exact css_times fs u c hd s
    · rfl

/-- **A warning that the document requires**, given an occurrence of its condition: for `css_unused_selector`, the
    comment before the style element does not name the code (css.unused.ignore); for every other code, `Kept`. -/
def Required (k : String) (s : Span) : Prop :=
  if k = "css_unused_selector" then
    ¬ ∃ e ∈ c.styles.head?, ∃ cm, CommentBefore c e cm ∧ isIgnoreComment cm.data = true ∧
      "css_unused_selector" ∈ Ctx.ignoreCodes (u.ctx c).runes cm.data
  else Kept u js c k s

/-- The test of the executable for `Required`. -/
def requiredB (w : Warning) : Bool :=
  if w.1 = "css_unused_selector" then
    !(c.styles.head?.toList.any fun e =>
      (SvelteStyle.Pkg17Styling05.styleIgnores (u.ctx c).runes c e).contains "css_unused_selector")
  else kept u js c w

theorem styleIgnores_iff (runes : Bool) (e : Style) :
    (SvelteStyle.Pkg17Styling05.styleIgnores runes c e).contains "css_unused_selector" = true ↔
      ∃ cm, CommentBefore c e cm ∧ isIgnoreComment cm.data = true ∧
        "css_unused_selector" ∈ Ctx.ignoreCodes runes cm.data := by
  obtain ⟨h1, h2⟩ := SvelteStyle.Pkg17Styling05.ignore_iff runes c e [0]
  unfold SvelteStyle.Pkg17Styling05.reported at h1 h2
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have := h2 hn
    rw [ite_eq_left h] at this; cases this
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have := h1 h
    rw [ite_eq_right hn] at this; cases this

theorem requiredB_iff {k : String} (hk : k ∈ warningCodes) (s : Span) :
    requiredB u js c (k, s) = true ↔ Required u js c k s := by
  unfold requiredB Required
  dsimp only
  split
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true]
    refine not_congr (exists_congr fun e => ?_)
    simp only [Option.mem_toList, styleIgnores_iff, Option.mem_def]
  · exact kept_iff u js c hk s

/-- The codes of `conditions` are compile warning codes of the document (Annex C). -/
theorem conditions_code {k : String} {s : Span} (h : s ∈ conditions fs u js c k) :
    k ∈ Pkg00Front08.compileWarnings := by
  unfold conditions at h
  rw [List.mem_append, List.mem_append] at h
  rcases h with (h | h) | h
  · exact occurrences_code h
  · split at h
    · rename_i hk; subst hk; decide +kernel
    · cases h
  · split at h
    · rename_i hk; subst hk; decide +kernel
    · cases h

end

/-! ## A compilation -/

/-- A module compilation: the input of `Pkg01SourceText11.compileModule`, the source text and the comments. -/
structure Mod where
  input : Pkg01SourceText11.ModInput
  source : String
  js : JsFacts
  extra : Extra := fun _ => []

/-- A source to compile, with its compile options (conformance.compiler.accept). -/
inductive Job where
  | component (x : Comp)
  | module (x : Mod)

/-- The result of a compilation. `malformed` is no result of a compiler: the parts of the input are not those
    of one source text (`wellFormed`). -/
inductive Result where
  | rejected
  | malformed
  | accepted (ws : List Warning)
deriving DecidableEq

/-- The options object of a compilation, as the validation reads it. -/
def Job.object : Job → OptValue
  | .component x => x.input.object
  | .module x => x.input.object

def Job.options : Job → PVal
  | .component x => x.input.options
  | .module x => x.input.options

def Job.extra : Job → Extra
  | .component x => x.extra
  | .module x => x.extra

def Job.isModule : Job → Bool
  | .component _ => false
  | .module _ => true

/-- The warnings of an accepted component, with its resolved options `e`. -/
def compWarnings (x : Comp) (e : Pkg01SourceText11.Effective) : List Warning :=
  (rawAll x.forms (restInput x.input e) x.js x.component).filter
    (requiredB (restInput x.input e) x.js x.component)

/-- The warnings of an accepted module. The `svelte-ignore` comments of a module are those of a script. -/
def modWarnings (x : Mod) : List Warning :=
  (unfoldTable (tableM x.input.side x.input.m.roots x.source.toList.toArray x.js)).filter fun w =>
    !jsB true x.source.toList.toArray x.js w.1 w.2

/-- The warnings of an accepted compilation: those of the options that the compiler instance has not reported yet
    (`seen`), and `ws`, that `warningFilter` lets pass. -/
def finish (seen : List String) (j : Job) (ws : List Warning) : List Warning :=
  ((optionHits j.isModule j.object).filter (fun w => !seen.contains w.1) ++ ws).filter (passesB j.options j.extra)

/-- **One compilation** (conformance.compiler.accept, conformance.compiler.warnings). -/
def run (seen : List String) (j : Job) : Result :=
  match j with
  | .component x =>
    let o := Pkg01SourceText11.compile x.input x.component
    match o.effective with
    | none => .rejected
    | some e =>
      if o.diagnostics.any (fun d => d.severity == .error) ||
          !(SvelteStyle.sheetErrors (sheetOf x.component)).isEmpty then .rejected
      else if !(wellFormed (restInput x.input e) x.component && decide (Distinct (sheetOf x.component))) then .malformed
      else .accepted (finish seen j (compWarnings x e))
  | .module x =>
    if (Pkg01SourceText11.compileModule x.input).any (fun d => d.severity == .error) then .rejected
    else if !(sourceM x.input.m.roots).ok then .malformed
    else .accepted (finish seen j (modWarnings x))

/-- What sec-compile-options-warnings leaves to the implementation. `once`: the compiler instance emits each warning
    about compile options at most once. `counts j k`: with `once`, whether an occurrence of the warning `k` in the
    compilation `j` that is not reported, because `j` is rejected or `warningFilter` rejects the warning, counts as
    the one that is emitted. (By the note of the clause, it does in the reference.) -/
structure Policy where
  once : Bool
  counts : Job → String → Bool := fun _ _ => false

/-- Whether a compilation is accepted. That does not depend on `seen` (`accepts_iff`). -/
def Job.accepts (j : Job) : Bool :=
  match run [] j with
  | .accepted _ => true
  | _ => false

/-- The codes of the warnings about compile options that a compilation uses up for an instance with `once`. -/
def Job.marks (p : Policy) (j : Job) : List String :=
  ((optionHits j.isModule j.object).filter fun w => passesB j.options j.extra w && j.accepts || p.counts j w.1).map
    (·.1)

/-- **A compiler instance** that compiles the sources `jobs` one after another (sec-compile-options-warnings). With
    `once`, it emits each warning about compile options at most once; otherwise in every compilation. `seen` has the
    codes that it has used up before. -/
def session (p : Policy) (seen : List String) : List Job → List Result
  | [] => []
  | j :: jobs => run (if p.once then seen else []) j :: session p (seen ++ j.marks p) jobs

/-! ## The specification -/

/-- The compilation `j` uses up the warning `k` about compile options for an instance with `once`: an option has the
    condition of the warning, and the warning is reported (`j` is accepted and `warningFilter` lets it pass), or the
    implementation counts the occurrence nevertheless. -/
def Used (p : Policy) (j : Job) (k : String) : Prop :=
  noSpan ∈ optionOcc j.isModule j.object k ∧
    ((∃ ws, run [] j = .accepted ws) ∧ Passes j.options j.extra (k, noSpan) ∨ p.counts j k = true)

/-- The occurrences of the condition of the code `k` in the source of a compilation, but for its compile options,
    each of which is required (`conditions` and `Required`, or `occurrencesM` and a `svelte-ignore` comment of the
    module). -/
noncomputable def sourceOcc (j : Job) (k : String) (s : Span) : Nat :=
  open Classical in
  match j with
  | .component x =>
    match (Pkg01SourceText11.compile x.input x.component).effective with
    | none => 0
    | some e =>
      let u := restInput x.input e
      if Required u x.js x.component k s then times s (conditions x.forms u x.js x.component k) else 0
  | .module x =>
    let src := x.source.toList.toArray
    if JsIgnored src x.js true k s then 0
    else times s (occurrencesM x.input.side x.input.m.roots src x.js k)

open Classical in
/-- **How often a compiler reports the warning `k` at `s`** for the source `j`, after the compilations `before`
    (conformance.compiler.warnings): not at all if `warningFilter` rejects it; otherwise once for each occurrence
    of its condition in the source that is required, and once for each compile option with the condition, except that
    an instance that emits these warnings once does not report one that it has used up before. -/
noncomputable def required (p : Policy) (before : List Job) (j : Job) (k : String) (s : Span) : Nat :=
  if Passes j.options j.extra (k, s) then
    (if p.once = true ∧ ∃ b ∈ before, Used p b k then 0 else times s (optionOcc j.isModule j.object k)) +
      sourceOcc j k s
  else 0

/-! ## The theorems -/

theorem finish_times (seen : List String) (j : Job) (ws : List Warning) (k : String) (s : Span) [Decidable (k ∈ seen)]
    [Decidable (Passes j.options j.extra (k, s))] :
    times (k, s) (finish seen j ws) = if Passes j.options j.extra (k, s) then
      (if k ∈ seen then 0 else times s (optionOcc j.isModule j.object k)) + times (k, s) ws else 0 := by
  unfold finish
  rw [times_filter, times_append, times_filter, optionHits_times]
  have h1 : (!seen.contains k) = true ↔ ¬ k ∈ seen := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  by_cases hp : Passes j.options j.extra (k, s)
  · rw [ite_eq_left ((passesB_iff _ _ _).mpr hp), ite_eq_left hp]
    by_cases hk : k ∈ seen
    · rw [ite_eq_left hk, ite_eq_right (fun h => h1.mp h hk)]
    · rw [ite_eq_right hk, ite_eq_left (h1.mpr hk)]
  · rw [ite_eq_right (fun h => hp ((passesB_iff _ _ _).mp h)), ite_eq_right hp]

/-- **The warnings of a component, whatever decides whether it is accepted**: if its options can be resolved and its
    trees are those of one source text, the computed warnings are the required occurrences. No check for errors is
    mentioned, so this also holds for a component that `run` rejects. -/
theorem compWarnings_times {x : Comp} {e : Pkg01SourceText11.Effective}
    (he : (Pkg01SourceText11.compile x.input x.component).effective = some e)
    (hw : wellFormed (restInput x.input e) x.component = true) (hd : Distinct (sheetOf x.component)) (k : String)
    (s : Span) : times (k, s) (compWarnings x e) = sourceOcc (.component x) k s := by
  unfold sourceOcc compWarnings
  dsimp only
  rw [he, times_filter, rawAll_times _ _ _ _ hw hd]
  dsimp only
  by_cases hs : s ∈ conditions x.forms (restInput x.input e) x.js x.component k
  · have hb := requiredB_iff (restInput x.input e) x.js x.component
      (known_code k (conditions_code _ _ _ _ hs)) s
    by_cases hr : Required (restInput x.input e) x.js x.component k s
    · rw [ite_eq_left hr, ite_eq_left (hb.mpr hr)]
    · rw [ite_eq_right hr, ite_eq_right (fun h => hr (hb.mp h))]
  · have h0 := Nat.eq_zero_of_not_pos fun hp => hs (times_pos.mp hp)
    rw [h0]; split <;> split <;> rfl

/-- As `compWarnings_times`, for a Svelte module. -/
theorem modWarnings_times {x : Mod} (hw : (sourceM x.input.m.roots).ok = true) (k : String) (s : Span) :
    times (k, s) (modWarnings x) = sourceOcc (.module x) k s := by
  unfold sourceOcc modWarnings
  dsimp only
  rw [times_filter, rawM_times _ _ _ _ hw]
  by_cases hs : s ∈ occurrencesM x.input.side x.input.m.roots x.source.toList.toArray x.js k
  · have := jsB_iff true x.source.toList.toArray x.js (known_code k (occurrencesM_code hs)) s
    by_cases hi : JsIgnored x.source.toList.toArray x.js true k s
    · rw [ite_eq_left hi, ite_eq_right]; rw [this.mpr hi]; decide
    · rw [ite_eq_right hi, ite_eq_left]
      rw [Bool.not_eq_true', ← Bool.not_eq_true, this]; exact hi
  · have h0 := Nat.eq_zero_of_not_pos fun hp => hs (times_pos.mp hp)
    rw [h0]; split <;> split <;> rfl

/-- The warnings of an accepted compilation are those of `sourceOcc`. -/
theorem run_accepted {seen : List String} {j : Job} {ws : List Warning} (h : run seen j = .accepted ws) :
    ∃ l, ws = finish seen j l ∧ ∀ k s, times (k, s) l = sourceOcc j k s := by
  unfold run at h
  cases j with
  | component x =>
    dsimp only at h
    split at h
    · cases h
    · rename_i e he
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hw
          rw [Bool.not_eq_true', ← Bool.not_eq_true, Classical.not_not, Bool.and_eq_true, decide_eq_true_eq] at hw
          cases h
          exact ⟨_, rfl, compWarnings_times he hw.1 hw.2⟩
  | module x =>
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hw
        rw [Bool.not_eq_true', ← Bool.not_eq_true, Classical.not_not] at hw
        cases h
        exact ⟨_, rfl, modWarnings_times hw⟩

/-- What an instance has reported before does not decide whether it accepts a source. -/
theorem accepts_iff (seen : List String) (j : Job) :
    (∃ ws, run seen j = .accepted ws) ↔ ∃ ws, run [] j = .accepted ws := by
  unfold run
  cases j <;> dsimp only
  · split
    · simp
    · split
      · simp
      · split <;> simp
  · split
    · simp
    · split <;> simp

theorem accepts_eq (j : Job) : j.accepts = true ↔ ∃ ws, run [] j = .accepted ws := by
  unfold Job.accepts
  cases run [] j <;> simp

theorem mem_marks (p : Policy) (j : Job) (k : String) : k ∈ j.marks p ↔ Used p j k := by
  unfold Job.marks Used
  rw [List.mem_map]
  have hm : (k, noSpan) ∈ optionHits j.isModule j.object ↔ noSpan ∈ optionOcc j.isModule j.object k := by
    rw [← times_pos, optionHits_times, times_pos]
  have ht : (passesB j.options j.extra (k, noSpan) && j.accepts || p.counts j k) = true ↔
      ((∃ ws, run [] j = .accepted ws) ∧ Passes j.options j.extra (k, noSpan) ∨ p.counts j k = true) := by
    rw [Bool.or_eq_true, Bool.and_eq_true, passesB_iff, accepts_eq, and_comm]
  constructor
  · rintro ⟨⟨k', s⟩, h, rfl⟩
    rw [List.mem_filter] at h
    have : s = noSpan := by
      have h := h.1
      unfold optionHits at h
      obtain ⟨_, _, h⟩ := List.mem_map.mp h
      cases h; rfl
    subst this
    exact ⟨hm.mp h.1, ht.mp h.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(k, noSpan), List.mem_filter.mpr ⟨hm.mpr h1, ht.mpr h2⟩, rfl⟩

theorem session_get (p : Policy) (jobs : List Job) : ∀ (seen : List String) (n : Nat),
    (session p seen jobs)[n]? = (jobs[n]?).map fun j =>
      run (if p.once then seen ++ (jobs.take n).flatMap (Job.marks p) else []) j := by
  induction jobs with
  | nil => intro seen n; simp [session]
  | cons j jobs ih =>
    intro seen n
    cases n with
    | zero => simp [session]
    | succ n =>
      rw [session, List.getElem?_cons_succ, ih, List.getElem?_cons_succ, List.take_succ_cons, List.flatMap_cons,
        List.append_assoc]

/-- **conformance.compiler.warnings, conformance.compiler.no-other-warnings.** Whatever a compiler instance has
    compiled before, when it accepts the source `j`, the warnings that it reports are exactly those that the
    document requires: for every code `k` and every place `s`, it reports `k` at `s` as often as `required` says,
    so once for each occurrence of the condition of the clause of `k`, and not at all where there is none. -/
theorem session_warnings (p : Policy) (jobs : List Job) (n : Nat) (j : Job) (ws : List Warning)
    (hj : jobs[n]? = some j) (h : (session p [] jobs)[n]? = some (.accepted ws)) (k : String) (s : Span) :
    times (k, s) ws = required p (jobs.take n) j k s := by
  rw [session_get, hj, Option.map_some, Option.some.injEq, List.nil_append] at h
  obtain ⟨l, rfl, hl⟩ := run_accepted h
  classical
  rw [finish_times, hl]
  unfold required
  have hs : k ∈ (if p.once = true then (jobs.take n).flatMap (Job.marks p) else []) ↔
      p.once = true ∧ ∃ b ∈ jobs.take n, Used p b k := by
    cases p.once <;> simp [mem_marks]
  simp only [hs]

/-- **conformance.compiler.no-other-warnings**, as membership: a reported warning passes `warningFilter`, and it is
    about a compile option with the condition of its code, or a required occurrence in the source. -/
theorem no_other (p : Policy) (jobs : List Job) (n : Nat) (j : Job) (ws : List Warning)
    (hj : jobs[n]? = some j) (h : (session p [] jobs)[n]? = some (.accepted ws)) {k : String} {s : Span}
    (hm : (k, s) ∈ ws) : Passes j.options j.extra (k, s) ∧
      (s ∈ optionOcc j.isModule j.object k ∨ 0 < sourceOcc j k s) := by
  have hp := times_pos.mpr hm
  rw [session_warnings p jobs n j ws hj h] at hp
  unfold required at hp
  split at hp
  · rename_i hf
    refine ⟨hf, ?_⟩
    split at hp
    · exact .inr (by omega)
    · rcases Nat.eq_zero_or_pos (sourceOcc j k s) with h0 | h0
      · exact .inl (times_pos.mp (by omega))
      · exact .inr h0
  · omega

/-- **No warning code of the document is left out**: each code of the table of Annex C has a condition in
    `clauses`, in the accessibility clauses, among the compile options, or in `conditions` itself; no
    other code has a condition (`conditions_code`, `occurrencesM_code`). -/
theorem codes_covered : (∀ k ∈ Pkg00Front08.compileWarnings, k ∈ clauseCodes ∨ (a11yNamed k).isSome = true ∨
      k ∈ (optionRules false).map (·.2) ∨ k ∈ ["options_missing_custom_element", "css_unused_selector"]) ∧
    ∀ r ∈ optionRules false, r.2 ∈ Pkg00Front08.compileWarnings := by
  constructor <;> decide +kernel

/-- What `required` counts in a component: the occurrences of the condition of the clause, if the warning is not
    suppressed. -/
theorem sourceOcc_component (x : Comp) (e : Pkg01SourceText11.Effective)
    (he : (Pkg01SourceText11.compile x.input x.component).effective = some e) (k : String) (s : Span) :
    (Required (restInput x.input e) x.js x.component k s → sourceOcc (.component x) k s =
      times s (conditions x.forms (restInput x.input e) x.js x.component k)) ∧
    (¬ Required (restInput x.input e) x.js x.component k s → sourceOcc (.component x) k s = 0) := by
  unfold sourceOcc
  dsimp only
  rw [he]
  exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

/-- An instance that emits a warning about compile options once does not report it after a compilation that has used
    it up; by `reported_used`, a compilation that has reported it has. -/
theorem options_once (p : Policy) (ho : p.once = true) (jobs : List Job) (n m : Nat) (j b : Job) (ws : List Warning)
    (hj : jobs[n]? = some j) (hb : jobs[m]? = some b) (hm : m < n) (h : (session p [] jobs)[n]? = some (.accepted ws))
    {k : String} (he : Used p b k) (h0 : sourceOcc j k noSpan = 0) : (k, noSpan) ∉ ws := by
  intro hw
  have hp := times_pos.mpr hw
  rw [session_warnings p jobs n j ws hj h] at hp
  have hbe : ∃ b ∈ jobs.take n, Used p b k := by
    refine ⟨b, List.mem_of_getElem? (i := m) ?_, he⟩
    rw [List.getElem?_take_of_lt hm, hb]
  unfold required at hp
  split at hp
  · rw [ite_eq_left ⟨ho, hbe⟩, h0] at hp; omega
  · omega

/-- **The exception of conformance.compiler.warnings is no other than the permitted one**: a warning about a compile
    option that has its condition and passes `warningFilter` is reported, unless an instance with `once` has used it up
    in an earlier compilation. -/
theorem options_reported (p : Policy) (jobs : List Job) (n : Nat) (j : Job) (ws : List Warning)
    (hj : jobs[n]? = some j) (h : (session p [] jobs)[n]? = some (.accepted ws)) {k : String}
    (hc : noSpan ∈ optionOcc j.isModule j.object k) (hf : Passes j.options j.extra (k, noSpan)) :
    (k, noSpan) ∈ ws ∨ (p.once = true ∧ ∃ b ∈ jobs.take n, Used p b k) := by
  refine Classical.or_iff_not_imp_right.mpr fun hn => ?_
  rw [← times_pos, session_warnings p jobs n j ws hj h]
  unfold required
  rw [ite_eq_left hf, ite_eq_right hn]
  exact Nat.add_pos_left (times_pos.mpr hc) _

/-- A compilation that has reported a warning about a compile option has used it up. -/
theorem reported_used (p : Policy) (seen : List String) (b : Job) (ws : List Warning) {k : String}
    (h : run seen b = .accepted ws) (hc : noSpan ∈ optionOcc b.isModule b.object k) (hw : (k, noSpan) ∈ ws) :
    Used p b k := by
  refine ⟨hc, .inl ⟨(accepts_iff seen b).mp ⟨ws, h⟩, ?_⟩⟩
  obtain ⟨l, rfl, -⟩ := run_accepted h
  exact (passesB_iff _ _ _).mp (List.mem_filter.mp hw).2

/-- A compilation is rejected exactly when the checks report an error (conformance.compiler.warnings asks for
    warnings only "when it accepts"). -/
theorem rejected_module (seen : List String) (x : Mod) : run seen (.module x) = .rejected ↔
    ∃ d ∈ Pkg01SourceText11.compileModule x.input, d.severity = .error := by
  have hs : ∀ d : UDiag, (d.severity == .error) = true ↔ d.severity = .error := fun d => by
    cases d.severity <;> decide
  unfold run
  dsimp only
  constructor
  · intro h
    split at h
    · rename_i ha
      obtain ⟨d, hd, he⟩ := List.any_eq_true.mp ha
      exact ⟨d, hd, (hs d).mp he⟩
    · split at h <;> cases h
  · rintro ⟨d, hd, he⟩
    rw [ite_eq_left (List.any_eq_true.mpr ⟨d, hd, (hs d).mpr he⟩)]

/-- As `rejected_module`, for a component: an error of the options, of the static semantics or of the style
    sheet. -/
theorem rejected_component (seen : List String) (x : Comp) : run seen (.component x) = .rejected ↔
    (Pkg01SourceText11.compile x.input x.component).effective = none ∨
      (∃ d ∈ (Pkg01SourceText11.compile x.input x.component).diagnostics, d.severity = .error) ∨
      SvelteStyle.sheetErrors (sheetOf x.component) ≠ [] := by
  have hs : ∀ d : UDiag, (d.severity == .error) = true ↔ d.severity = .error := fun d => by
    cases d.severity <;> decide
  unfold run
  dsimp only
  cases (Pkg01SourceText11.compile x.input x.component).effective with
  | none => simp
  | some e =>
    dsimp only
    rw [← Classical.not_not (a := (some e = none ∨ _))]
    constructor
    · intro h hn
      rw [ite_eq_right] at h
      · split at h <;> cases h
      · intro hb
        rw [Bool.or_eq_true, List.any_eq_true] at hb
        refine hn (.inr (hb.imp (fun ⟨d, hd, he⟩ => ⟨d, hd, (hs d).mp he⟩) fun h' hl => ?_))
        rw [hl] at h'; cases h'
    · intro h
      rw [ite_eq_left]
      rw [Bool.or_eq_true, List.any_eq_true]
      rcases Classical.not_not.mp h with h | h
      · cases h
      · refine h.imp (fun ⟨d, hd, he⟩ => ⟨d, hd, (hs d).mpr he⟩) fun h' => ?_
        cases hl : SvelteStyle.sheetErrors (sheetOf x.component) with
        | nil => exact absurd hl h'
        | cons => rfl

end SvelteElements.Pkg00Front13
