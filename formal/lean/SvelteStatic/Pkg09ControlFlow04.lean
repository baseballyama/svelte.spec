/-
  Annex D.3 (SvelteStatic), package 09-control-flow-04: the early errors and warnings of the blocks
  that depend on one block tag or one clause fragment, for `checkUnifiedFull` as a whole, the function
  that `svelte-model check-unified` and `check-blocks` run.

  * `Opened`, `SpaceRejected`: white space between `{` and `#` or `:` (if.opening-whitespace,
    each.opening-whitespace, key.opening-whitespace, await.opening-whitespace).
  * `ClauseFragment`, `Ignored`: block.empty.
  * `Keyed`: each.key-without-as.
  * `NamesContext`: each.context-rune-name.

  Every theorem speaks of a node at any depth of the template (`Occurs`, `Place`, defined on the
  structure of the template in Pkg09ControlFlow04Walk.lean) and states both directions.
-/
import SvelteStatic.Pkg09ControlFlow04Clean
import SvelteStatic.Pkg09ControlFlow04CleanP
import SvelteStatic.Pkg09ControlFlow04Walk
import SvelteStatic.Pkg11Bindings02Rules

namespace SvelteStatic.Pkg09ControlFlow04

open SvelteCore SvelteStatic.Unified
open SvelteStatic.Pkg11Bindings02 (Bare bare_iff)
open SvelteStatic.Pkg91AnnexBLegacy02 (Step IgnoreData own_ignores)
open SvelteStatic.Pkg03Scoping01 (Opens)

/-! ## White space after `{` -/

/-- White space follows the first code point of the span (block_unexpected_character). -/
def SpaceAt (src : String) (sp : Span) : Prop :=
  ∃ ch, src.toList[sp.start + 1]? = some ch ∧ isJsWhitespace ch = true

/-- In the source text, the tag at `sp` starts with `{`, the white space `ws` (which may be empty)
    and the character `sigil`: `#` for the opening tag of a block, `:` for `{:else if}`, `{:then}`
    and `{:catch}` (sec-blocks-syntax). -/
def Opened (src : String) (sp : Span) (sigil : Char) (ws : List Char) : Prop :=
  ∃ pre rest, src.toList = pre ++ '{' :: (ws ++ sigil :: rest) ∧ pre.length = sp.start ∧
    ∀ ch ∈ ws, isJsWhitespace ch = true

/-- White space follows `{` exactly when it occurs between `{` and `#` or `:`. -/
theorem spaceAt_iff {src : String} {sp : Span} {sigil : Char} {ws : List Char}
    (h : Opened src sp sigil ws) (hs : isJsWhitespace sigil = false) : SpaceAt src sp ↔ ws ≠ [] := by
  obtain ⟨pre, rest, he, hl, hw⟩ := h
  have hg : src.toList[sp.start + 1]? = (ws ++ sigil :: rest)[0]? := by
    rw [he, ← hl, List.getElem?_append_right (by omega)]
    simp
  unfold SpaceAt
  rw [hg]
  cases ws with
  | nil => simp [hs]
  | cons ch l => simpa using hw ch List.mem_cons_self

/-- **The nodes whose tags have white space after `{` in a place where it is an error**, for a
    component in runes mode or not (if.opening-whitespace, each.opening-whitespace,
    key.opening-whitespace, await.opening-whitespace, and the rules of the same code for the snippet
    block and the special tags). The tags that are not named here never count: `{:else}`, a clause
    without a pattern, and the closing tags. A clause that is written in the opening tag
    (`{#await e then v}`) has no `{` of its own. -/
inductive SpaceRejected (src : String) (runes : Prop) : Node → Prop
  | ifBlock {b : IfBlock} {br : IfBranch} : runes → br ∈ b.branches → SpaceAt src br.span →
      SpaceRejected src runes (.ifBlock b)
  | each {b : EachBlock} : SpaceAt src b.span → SpaceRejected src runes (.eachBlock b)
  | key {b : KeyBlock} : runes → SpaceAt src b.span → SpaceRejected src runes (.keyBlock b)
  | await {b : AwaitBlock} : runes → SpaceAt src b.span → SpaceRejected src runes (.awaitBlock b)
  | awaitClause {b : AwaitBlock} {cl : AwaitClause} : runes →
      b.thenClause = some cl ∨ b.catchClause = some cl → cl.pattern.isSome = true →
      cl.inOpeningTag = false → SpaceAt src cl.span → SpaceRejected src runes (.awaitBlock b)
  | snippet {b : SnippetBlock} : runes → SpaceAt src b.span → SpaceRejected src runes (.snippetBlock b)
  | render {t : RenderTag} : SpaceAt src t.span → SpaceRejected src runes (.renderTag t)
  | html {t : HtmlTag} : runes → SpaceAt src t.span → SpaceRejected src runes (.htmlTag t)
  | const {t : ConstTag} : runes → SpaceAt src t.span → SpaceRejected src runes (.constTag t)
  | debug {t : DebugTag} : runes → SpaceAt src t.span → SpaceRejected src runes (.debugTag t)

theorem spaceAfterBrace_iff (x : Ctx) (sp : Span) :
    x.spaceAfterBrace sp = true ↔ SpaceAt x.c.source sp := by
  unfold Ctx.spaceAfterBrace charAt SpaceAt
  rw [Option.any_eq_true]

theorem mem_zipIdx {α : Type} {l : List α} {a : α} : a ∈ l ↔ ∃ i, (a, i) ∈ l.zipIdx := by
  constructor
  · intro h
    obtain ⟨i, hi, hg⟩ := List.mem_iff_getElem.mp h
    exact ⟨i, by rw [List.mem_zipIdx_iff_getElem?]; simp only [List.getElem?_eq_getElem hi, hg]⟩
  · rintro ⟨i, h⟩
    exact (List.mem_zipIdx' h).2 ▸ List.getElem_mem _

/-- The rules of the nodes of one fragment (`Ctx.fragmentDiags`) report the code exactly for these
    nodes. -/
theorem mem_fragmentDiags (x : Ctx) (v : FragVisit) (s : Span) :
    diag .block_unexpected_character s ∈ x.fragmentDiags v ↔
      ∃ n ∈ v.nodes, nodeSpan n = s ∧ SpaceRejected x.c.source (x.runes = true) n := by
  have no : ∀ {l : List Diagnostic}, Clean l → diag .block_unexpected_character s ∈ l → False :=
    fun h hd => by have := h _ hd; cases this
  have one : ∀ sp, diag .block_unexpected_character s ∈ [diag .block_unexpected_character sp] ↔
      sp = s := by
    intro sp; simp [diag, eq_comm]
  unfold Ctx.fragmentDiags
  dsimp only
  rw [List.mem_append, or_iff_left (fun h => by
    split at h
    · split at h
      · unfold Ctx.warn at h
        split at h
        · cases h
        · simp only [List.mem_singleton] at h; cases h
      · cases h
    · cases h), List.mem_flatMap]
  constructor
  · rintro ⟨⟨n, i⟩, hn, h⟩
    have hn' : n ∈ v.nodes := (List.mem_zipIdx' hn).2 ▸ List.getElem_mem _
    refine ⟨n, hn', ?_⟩
    cases n with
    | element e => exact (no (clean_elementDiags x v _ e) h).elim
    | ifBlock b =>
      dsimp only at h
      split at h
      · rename_i hc
        rw [Bool.and_eq_true, List.any_eq_true] at hc
        obtain ⟨hr, br, hb, hs⟩ := hc
        exact ⟨(one _).mp h, .ifBlock hr hb ((spaceAfterBrace_iff x _).mp hs)⟩
      · cases h
    | eachBlock b =>
      dsimp only at h
      rcases List.mem_append.mp h with h | h
      · split at h
        · rename_i hc; exact ⟨(one _).mp h, .each ((spaceAfterBrace_iff x _).mp hc)⟩
        · cases h
      · split at h
        · simp only [List.mem_singleton] at h; cases h
        · cases h
    | awaitBlock b =>
      dsimp only at h
      split at h
      · rename_i hc
        refine ⟨(one _).mp h, ?_⟩
        rw [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at hc
        obtain ⟨hr, hs | ⟨o, ho, hs⟩⟩ := hc
        · exact .await hr ((spaceAfterBrace_iff x _).mp hs)
        · split at hs
          · rename_i cl
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
            exact .awaitClause hr (ho.imp Eq.symm Eq.symm) hs.1.1 hs.1.2
              ((spaceAfterBrace_iff x _).mp hs.2)
          · cases hs
      · cases h
    | keyBlock b =>
      dsimp only at h
      split at h
      · rename_i hc; rw [Bool.and_eq_true] at hc
        exact ⟨(one _).mp h, .key hc.1 ((spaceAfterBrace_iff x _).mp hc.2)⟩
      · cases h
    | snippetBlock b =>
      dsimp only at h
      split at h
      · rename_i hc; rw [Bool.and_eq_true] at hc
        exact ⟨(one _).mp h, .snippet hc.1 ((spaceAfterBrace_iff x _).mp hc.2)⟩
      · cases h
    | renderTag t =>
      dsimp only at h
      split at h
      · rename_i hc; exact ⟨(one _).mp h, .render ((spaceAfterBrace_iff x _).mp hc)⟩
      · cases h
    | htmlTag t =>
      dsimp only at h
      split at h
      · rename_i hc; rw [Bool.and_eq_true] at hc
        exact ⟨(one _).mp h, .html hc.1 ((spaceAfterBrace_iff x _).mp hc.2)⟩
      · cases h
    | debugTag t =>
      dsimp only at h
      split at h
      · rename_i hc; rw [Bool.and_eq_true] at hc
        exact ⟨(one _).mp h, .debug hc.1 ((spaceAfterBrace_iff x _).mp hc.2)⟩
      · cases h
    | constTag t =>
      dsimp only at h
      rcases List.mem_append.mp h with h | h
      · split at h
        · rename_i hc; rw [Bool.and_eq_true] at hc
          exact ⟨(one _).mp h, .const hc.1 ((spaceAfterBrace_iff x _).mp hc.2)⟩
        · cases h
      · split at h
        · cases h
        · simp only [List.mem_singleton] at h; cases h
    | _ => cases h
  · rintro ⟨n, hn, rfl, h⟩
    obtain ⟨i, hi, hg⟩ := List.mem_iff_getElem.mp hn
    refine ⟨(n, i), by rw [List.mem_zipIdx_iff_getElem?]; simp only [List.getElem?_eq_getElem hi, hg], ?_⟩
    cases h with
    | render h => dsimp only; rw [ite_eq_left ((spaceAfterBrace_iff x _).mpr h)]; exact (one _).mpr rfl
    | html hr h | debug hr h | snippet hr h | key hr h =>
      dsimp only
      rw [ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨hr, (spaceAfterBrace_iff x _).mpr h⟩)]
      exact (one _).mpr rfl
    | const hr h =>
      dsimp only
      rw [ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨hr, (spaceAfterBrace_iff x _).mpr h⟩)]
      exact List.mem_append.mpr (.inl ((one _).mpr rfl))
    | each h =>
      dsimp only
      rw [ite_eq_left ((spaceAfterBrace_iff x _).mpr h)]
      exact List.mem_append.mpr (.inl ((one _).mpr rfl))
    | ifBlock hr hb h =>
      dsimp only
      rw [ite_eq_left (by
        rw [Bool.and_eq_true, List.any_eq_true]
        exact ⟨hr, _, hb, (spaceAfterBrace_iff x _).mpr h⟩)]
      exact (one _).mpr rfl
    | await hr h =>
      dsimp only
      rw [ite_eq_left (by
        rw [Bool.and_eq_true, Bool.or_eq_true]
        exact ⟨hr, .inl ((spaceAfterBrace_iff x _).mpr h)⟩)]
      exact (one _).mpr rfl
    | @awaitClause b cl hr hc hp ho h =>
      dsimp only
      rw [ite_eq_left (by
        rw [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true]
        refine ⟨hr, .inr ⟨some cl, ?_, ?_⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact hc.imp Eq.symm Eq.symm
        · simp only [Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨⟨hp, ho⟩, (spaceAfterBrace_iff x _).mpr h⟩)]
      exact (one _).mpr rfl

/-- `Ctx.fragmentDiags` reports `each_key_without_as` exactly for the keyed each blocks without a
    context. -/
theorem mem_fragmentDiags_key (x : Ctx) (v : FragVisit) (s : Span) :
    diag .each_key_without_as s ∈ x.fragmentDiags v ↔
      ∃ b, Node.eachBlock b ∈ v.nodes ∧ b.span = s ∧ isKeyedEachBlock x.syn b.key b.index = true ∧
        b.context = none := by
  unfold Ctx.fragmentDiags
  dsimp only
  rw [List.mem_append, or_iff_left (fun h => by
    split at h
    · split at h
      · unfold Ctx.warn at h
        split at h
        · cases h
        · simp only [List.mem_singleton] at h; cases h
      · cases h
    · cases h), List.mem_flatMap]
  constructor
  · rintro ⟨⟨n, i⟩, hn, h⟩
    have hn' : n ∈ v.nodes := mem_zipIdx.mpr ⟨i, hn⟩
    cases n with
    | element e => have := clean_elementDiags x v _ e _ h; cases this
    | eachBlock b =>
      dsimp only at h
      rcases List.mem_append.mp h with h | h
      · split at h
        · simp only [List.mem_singleton] at h; cases h
        · cases h
      · split at h
        · rename_i hc
          rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
          simp only [List.mem_singleton] at h; cases h
          exact ⟨b, hn', rfl, hc.1, hc.2⟩
        · cases h
    | constTag t =>
      dsimp only at h
      rcases List.mem_append.mp h with h | h <;> split at h <;>
        first | (cases h; done) | (simp only [List.mem_singleton] at h; cases h; done)
    | _ =>
      dsimp only at h
      first | (cases h; done)
            | (split at h <;>
                first | (cases h; done) | (simp only [List.mem_singleton] at h; cases h; done))
  · rintro ⟨b, hn, rfl, hk, hc⟩
    obtain ⟨i, hi⟩ := mem_zipIdx.mp hn
    refine ⟨_, hi, ?_⟩
    dsimp only
    refine List.mem_append_right _ ?_
    rw [ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨hk, by rw [hc]; rfl⟩)]
    exact List.mem_singleton.mpr rfl

/-- `Ctx.fragmentDiags` reports `block_empty` exactly for a clause fragment whose only node is a text
    node that consists of white space, when the comments around it do not ignore the code. -/
theorem mem_fragmentDiags_empty (x : Ctx) (v : FragVisit) (s : Span) :
    diag .block_empty s ∈ x.fragmentDiags v ↔
      v.kind.isClause = true ∧ ∃ t, v.nodes = [.text t] ∧ t.span = s ∧
        (∀ ch ∈ t.raw.toList, isJsWhitespace ch = true) ∧
        ¬ ∃ d ∈ v.ignores, Code.block_empty.name ∈ Ctx.ignoreCodes x.runes d := by
  have hi : ∀ (l : List String), l.contains Code.block_empty.name = true ↔ Code.block_empty.name ∈ l :=
    fun l => List.contains_iff_mem
  unfold Ctx.fragmentDiags
  dsimp only
  rw [List.mem_append, or_iff_right (fun h => by
    obtain ⟨⟨n, i⟩, hn, h⟩ := List.mem_flatMap.mp h
    cases n with
    | element e => have := clean_elementDiags x v _ e _ h; cases this
    | eachBlock b | constTag t =>
      dsimp only at h
      rcases List.mem_append.mp h with h | h <;> split at h <;>
        first | (cases h; done) | (simp only [List.mem_singleton] at h; cases h; done)
    | _ =>
      dsimp only at h
      first | (cases h; done)
            | (split at h <;>
                first | (cases h; done) | (simp only [List.mem_singleton] at h; cases h; done)))]
  constructor
  · intro h
    split at h
    · rename_i t hc hn
      split at h
      · rename_i hw
        unfold Ctx.warn at h
        split at h
        · cases h
        · rename_i hg
          simp only [List.mem_singleton] at h; cases h
          refine ⟨hc, t, hn, rfl, List.all_eq_true.mp hw, fun ⟨d, hd, hm⟩ => hg ?_⟩
          exact (hi _).mpr (List.mem_flatMap.mpr ⟨d, hd, hm⟩)
      · cases h
    · cases h
  · rintro ⟨hc, t, hn, rfl, hw, hg⟩
    rw [hc, hn]
    dsimp only
    rw [ite_eq_left (List.all_eq_true.mpr hw)]
    unfold Ctx.warn
    rw [ite_eq_right (fun h => hg (List.mem_flatMap.mp ((hi _).mp h)))]
    exact List.mem_singleton.mpr rfl

section
variable (u : UInput) (c : Component)

/-- No name of a class expression that starts with `$` and does not resolve is at `sp`
    (scope.dollar.class-expression). In a component constructed from a source text this holds for the
    span of a block: a class name is a proper part of a tag. The subcommand `check-blocks` evaluates
    it for every block. -/
def NoClassNameAt (sp : Span) : Prop :=
  ∀ r ∈ classRefOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c, r.ref.span ≠ sp

/-- The node `n` occurs in the template of the component at any depth (sec-fragments). -/
abbrev InTree (n : Node) : Prop := Occurs (uSt u.groups u.syntax u.static) c n

theorem runes_iff : (u.ctx c).runes = true ↔ (u.ctx c).mode = .runes := by
  show ((u.ctx c).mode == .runes) = true ↔ _
  cases (u.ctx c).mode <;> decide

/-- A watched error of `checkUnifiedFull` comes from the nodes of the template. -/
theorem unified_error {k : Code} (hw : watched k = true) (hs : k.severity = .error) {s : Span}
    (hcls : NoClassNameAt u c s) :
    (⟨.base k, s⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      ∃ v ∈ fragVisits (uSt u.groups u.syntax u.static) c, diag k s ∈ (u.ctx c).fragmentDiags v := by
  rw [Pkg11Bindings02.mem_unified_iff u c k s hs (by rintro rfl; cases hw)]
  exact mem_check_error _ _ _ _ _ hw hs hcls

/-- **White space after `{`, for the component as a whole**: `block_unexpected_character` is reported
    at `s` if and only if a node of the template with the span `s`, at any depth, is one of
    `SpaceRejected`. -/
theorem opening_whitespace_iff {s : Span} (hcls : NoClassNameAt u c s) :
    (⟨.base .block_unexpected_character, s⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      ∃ n, InTree u c n ∧ nodeSpan n = s ∧ SpaceRejected c.source ((u.ctx c).mode = .runes) n := by
  rw [unified_error u c rfl rfl hcls]
  simp only [mem_fragmentDiags, runes_iff]
  constructor
  · rintro ⟨v, hv, n, hn, hs, h⟩
    exact ⟨n, occurs_iff.mp ⟨v, hv, hn⟩, hs, h⟩
  · rintro ⟨n, hn, hs, h⟩
    obtain ⟨v, hv, hn⟩ := occurs_iff.mpr hn
    exact ⟨v, hv, n, hn, hs, h⟩

/-- The node `n` occurs in the template, no other node of the template has its span, and no class
    expression has its name there. This holds for a component constructed from a source text; the
    subcommand `check-blocks` evaluates it for every block. -/
structure Alone (n : Node) : Prop where
  occurs : InTree u c n
  only : ∀ m, InTree u c m → nodeSpan m = nodeSpan n → m = n
  noClass : NoClassNameAt u c (nodeSpan n)

theorem alone_iff {n : Node} (h : Alone u c n) :
    (⟨.base .block_unexpected_character, nodeSpan n⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      SpaceRejected c.source ((u.ctx c).mode = .runes) n := by
  rw [opening_whitespace_iff u c h.noClass]
  constructor
  · rintro ⟨m, hm, hs, hr⟩; rw [h.only m hm hs] at hr; exact hr
  · exact fun hr => ⟨n, h.occurs, rfl, hr⟩

theorem hash_not_space : isJsWhitespace '#' = false := by decide
theorem colon_not_space : isJsWhitespace ':' = false := by decide

/-- **if.opening-whitespace**: an if block, whose opening tag starts with `{`, white space and `#` and
    whose `{:else if}` tags start with `{`, white space and `:` (`ws br` is the white space of the
    tag of the branch `br`), is rejected with `block_unexpected_character` if and only if the
    component is in runes mode and the white space of one of these tags is not empty. The
    condition does not depend on the `{:else}` tag and on the closing tag, and in legacy mode white
    space is allowed in all of them. -/
theorem if_opening_whitespace {b : IfBlock} (h : Alone u c (.ifBlock b)) {ws : IfBranch → List Char}
    (ho : ∀ br ∈ b.branches, Opened c.source br.span '#' (ws br) ∨ Opened c.source br.span ':' (ws br)) :
    (⟨.base .block_unexpected_character, b.span⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      (u.ctx c).mode = .runes ∧ ∃ br ∈ b.branches, ws br ≠ [] := by
  have key : ∀ br ∈ b.branches, SpaceAt c.source br.span ↔ ws br ≠ [] := fun br hb =>
    (ho br hb).elim (fun h => spaceAt_iff h hash_not_space) (fun h => spaceAt_iff h colon_not_space)
  rw [show b.span = nodeSpan (.ifBlock b) from rfl, alone_iff u c h]
  constructor
  · intro hr
    cases hr with
    | ifBlock hr hb hs => exact ⟨hr, _, hb, (key _ hb).mp hs⟩
  · rintro ⟨hr, br, hb, hs⟩; exact .ifBlock hr hb ((key _ hb).mpr hs)

/-- **each.opening-whitespace**: an each block whose opening tag starts with `{`, the white space `ws`
    and `#` is rejected with `block_unexpected_character` if and only if `ws` is not empty, in runes
    mode and in legacy mode. The condition does not depend on `{:else}` and `{/each}`. -/
theorem each_opening_whitespace {b : EachBlock} (h : Alone u c (.eachBlock b)) {ws : List Char}
    (ho : Opened c.source b.span '#' ws) :
    (⟨.base .block_unexpected_character, b.span⟩ : UDiag) ∈ checkUnifiedFull u c ↔ ws ≠ [] := by
  rw [← spaceAt_iff ho hash_not_space, show b.span = nodeSpan (.eachBlock b) from rfl, alone_iff u c h]
  exact ⟨fun hr => by cases hr; assumption, .each⟩

/-- **key.opening-whitespace**: a key block whose opening tag starts with `{`, the white space `ws` and
    `#` is rejected with `block_unexpected_character` if and only if the component is in runes mode
    and `ws` is not empty. The condition does not depend on the closing tag, and in legacy mode the
    white space is allowed. -/
theorem key_opening_whitespace {b : KeyBlock} (h : Alone u c (.keyBlock b)) {ws : List Char}
    (ho : Opened c.source b.span '#' ws) :
    (⟨.base .block_unexpected_character, b.span⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      (u.ctx c).mode = .runes ∧ ws ≠ [] := by
  rw [← spaceAt_iff ho hash_not_space, show b.span = nodeSpan (.keyBlock b) from rfl, alone_iff u c h]
  exact ⟨fun hr => by cases hr; exact ⟨by assumption, by assumption⟩, fun h => .key h.1 h.2⟩

/-- A clause of an await block that has a tag of its own with a pattern: `{:then value}` or
    `{:catch error}` (await.opening-whitespace, sec-await-block-syntax). -/
def PatternTag (b : AwaitBlock) (cl : AwaitClause) : Prop :=
  (b.thenClause = some cl ∨ b.catchClause = some cl) ∧ cl.pattern.isSome = true ∧
    cl.inOpeningTag = false

/-- **await.opening-whitespace**: an await block whose opening tag starts with `{`, the white space
    `ws` and `#`, and whose `{:then}` and `{:catch}` tags with a pattern start with `{`, the white
    space `cs cl` and `:`, is rejected with `block_unexpected_character` if and only if the component
    is in runes mode and `ws` or the white space of one of these tags is not empty. The condition does
    not depend on a `{:then}` or `{:catch}` tag without a pattern and on the closing tag, and in
    legacy mode white space is allowed in all tags. -/
theorem await_opening_whitespace {b : AwaitBlock} (h : Alone u c (.awaitBlock b)) {ws : List Char}
    {cs : AwaitClause → List Char} (ho : Opened c.source b.span '#' ws)
    (hc : ∀ cl, PatternTag b cl → Opened c.source cl.span ':' (cs cl)) :
    (⟨.base .block_unexpected_character, b.span⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      (u.ctx c).mode = .runes ∧ (ws ≠ [] ∨ ∃ cl, PatternTag b cl ∧ cs cl ≠ []) := by
  rw [show b.span = nodeSpan (.awaitBlock b) from rfl, alone_iff u c h]
  constructor
  · intro hr
    cases hr with
    | await hr hs => exact ⟨hr, .inl ((spaceAt_iff ho hash_not_space).mp hs)⟩
    | @awaitClause _ cl hr hcl hp ht hs =>
      have hcl : PatternTag b cl := ⟨hcl, hp, ht⟩
      exact ⟨hr, .inr ⟨cl, hcl, (spaceAt_iff (hc cl hcl) colon_not_space).mp hs⟩⟩
  · rintro ⟨hr, hs | ⟨cl, hcl, hs⟩⟩
    · exact .await hr ((spaceAt_iff ho hash_not_space).mpr hs)
    · exact .awaitClause hr hcl.1 hcl.2.1 hcl.2.2 ((spaceAt_iff (hc cl hcl) colon_not_space).mpr hs)

/-! ## block.empty -/

/-- `ClauseFragment n ns`: `ns` is a clause fragment of the block `n` (sec-blocks-warnings): of an if
    block, the fragment of the opening tag, of an `{:else if}` or of the `{:else}`; of an each block, the
    body or the `{:else}`; of an await block, the pending, then or catch fragment; the body of a
    key block or of a snippet block. -/
inductive ClauseFragment : Node → List Node → Prop
  | ifBranch {b : IfBlock} {br : IfBranch} : br ∈ b.branches → ClauseFragment (.ifBlock b) br.body
  | ifElse {b : IfBlock} {ns : List Node} : b.alternate = some ns → ClauseFragment (.ifBlock b) ns
  | eachBody {b : EachBlock} : ClauseFragment (.eachBlock b) b.body
  | eachElse {b : EachBlock} {ns : List Node} : b.fallback = some ns → ClauseFragment (.eachBlock b) ns
  | awaitPending {b : AwaitBlock} {ns : List Node} : b.pending = some ns →
      ClauseFragment (.awaitBlock b) ns
  | awaitThen {b : AwaitBlock} {cl : AwaitClause} : b.thenClause = some cl →
      ClauseFragment (.awaitBlock b) cl.body
  | awaitCatch {b : AwaitBlock} {cl : AwaitClause} : b.catchClause = some cl →
      ClauseFragment (.awaitBlock b) cl.body
  | keyBody {b : KeyBlock} : ClauseFragment (.keyBlock b) b.body
  | snippetBody {b : SnippetBlock} : ClauseFragment (.snippetBlock b) b.body

theorem clauseFragment_iff {st : JsStatic} {n : Node} {ns : List Node} :
    ClauseFragment n ns ↔ (∀ e, n ≠ .element e) ∧ ∃ fr, Opens st n fr ns := by
  constructor
  · intro h
    cases h with
    | ifBranch h => exact ⟨by simp, _, .ifBranch _ _ h⟩
    | ifElse h => exact ⟨by simp, _, .ifElse _ _ h⟩
    | eachBody => exact ⟨by simp, _, .eachBody _⟩
    | eachElse h => exact ⟨by simp, _, .eachElse _ _ h⟩
    | awaitPending h => exact ⟨by simp, _, .awaitPending _ _ h⟩
    | awaitThen h => exact ⟨by simp, _, .awaitThen _ _ h⟩
    | awaitCatch h => exact ⟨by simp, _, .awaitCatch _ _ h⟩
    | keyBody => exact ⟨by simp, _, .key _⟩
    | snippetBody => exact ⟨by simp, _, .snippet _⟩
  · rintro ⟨hn, fr, h⟩
    cases h with
    | ifBranch _ _ h => exact .ifBranch h
    | ifElse _ _ h => exact .ifElse h
    | eachBody => exact .eachBody
    | eachElse _ _ h => exact .eachElse h
    | awaitPending _ _ h => exact .awaitPending h
    | awaitThen _ _ h => exact .awaitThen h
    | awaitCatch _ _ h => exact .awaitCatch h
    | key => exact .keyBody
    | snippet => exact .snippetBody
    | _ => exact absurd rfl (hn _)

/-- A `svelte-ignore` comment that applies to one of the nodes `up` names the code: only comments
    and text stand between the comment and the node, in the fragment of the node
    (sec-svelte-ignore-scope, sec-svelteignorecodes). -/
def Ignored (runes : Bool) (up : List Step) (code : String) : Prop :=
  ∃ s ∈ up, ∃ d, IgnoreData s.before d ∧ code ∈ Ctx.ignoreCodes runes d

/-- **block.empty**: `block_empty` is reported at `s` if and only if a block `n` of the template, at
    any depth, has a clause fragment whose nodes are exactly one text node `t`, at `s`, whose raw
    source text consists only of ECMAScript white space, and no `svelte-ignore` comment of the block or
    of a node around it names the code (block.empty, NOTE), no `svelte-ignore` comment of
    JavaScript covers it and `warningFilter` does not remove it. In particular there is none for a
    fragment without nodes, for one with a comment, and for a text with a character reference: the raw
    source text of `&#32;` is not white space. -/
theorem block_empty (s : Span) :
    (⟨.base .block_empty, s⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      (∃ up env l n r t, Place (uSt u.groups u.syntax u.static) c up env (l ++ n :: r) ∧
        ClauseFragment n [.text t] ∧ t.span = s ∧
        (∀ ch ∈ t.raw.toList, isJsWhitespace ch = true) ∧
        ¬ Ignored (u.ctx c).runes (⟨l, n⟩ :: up) Code.block_empty.name) ∧
      Code.block_empty.name ∉ (u.ctx c).scriptIgnoreCodes s ∧ Code.block_empty.name ∉ u.filtered := by
  rw [mem_unified_empty, mem_check_empty, and_assoc]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨hk, t, hn, hs, hw, hi⟩ := (mem_fragmentDiags_empty _ _ _).mp h
    obtain ⟨up, hp, hkn⟩ := visit_place hv
    obtain ⟨⟨l, n⟩, rest, rfl, hne⟩ := hkn.clause.mp hk
    rw [hn] at hp
    generalize v.env = ev at hp
    cases hp with
    | @nested _ env _ r _ _ fr hp ho =>
      refine ⟨rest, env, l, n, r, t, hp, (clauseFragment_iff (st := uSt u.groups u.syntax u.static)).mpr
        ⟨hne, _, ho⟩, hs, hw, ?_⟩
      rintro ⟨s', hs', d, hd, hc⟩
      exact hi ⟨d, (hkn.ignores d).mpr ⟨s', hs', hd⟩, hc⟩
  · rintro ⟨up, env, l, n, r, t, hp, hc, hs, hw, hi⟩
    obtain ⟨hne, fr, ho⟩ := (clauseFragment_iff (st := uSt u.groups u.syntax u.static)).mp hc
    obtain ⟨v, hv, _, hn, hkn⟩ := place_visit (hp.nested ho)
    refine ⟨v, hv, (mem_fragmentDiags_empty _ _ _).mpr
      ⟨hkn.clause.mpr ⟨_, _, rfl, hne⟩, t, hn, hs, hw, ?_⟩⟩
    rintro ⟨d, hd, hc⟩
    obtain ⟨s', hs', hd⟩ := (hkn.ignores d).mp hd
    exact hi ⟨s', hs', d, hd, hc⟩

/-- The white space of block.empty is that of ECMAScript: *WhiteSpace* (with `U+00A0`, `U+FEFF` and
    the space separators of Unicode) and *LineTerminator*, and no other code point. -/
theorem white_space_iff (ch : Char) : isJsWhitespace ch = true ↔
    ch.toNat ∈ [0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x20, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003,
      0x2004, 0x2005, 0x2006, 0x2007, 0x2008, 0x2009, 0x200A, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000,
      0xFEFF] := by
  have h : ∀ d : Char, ch = d ↔ ch.toNat = d.toNat := fun d =>
    ⟨fun h => h ▸ rfl, fun h => Char.toNat_inj.mp h⟩
  unfold isJsWhitespace
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, h,
    show ' '.toNat = 32 from rfl, show '\t'.toNat = 9 from rfl, show '\n'.toNat = 10 from rfl,
    show '\r'.toNat = 13 from rfl, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-! ## each.key-without-as -/

theorem referenceName_iff (syn : JsSyntax) (k : Js) (n : String) :
    referenceName syn k = some n ↔ ∃ f, Bare syn k f ∧ syn.shape f = .identifier n := by
  constructor
  · induction k using (measure (fun e : Js => e.text.length)).wf.induction with
    | h e ih =>
      intro h
      unfold referenceName at h
      split at h
      · rename_i hs; cases h; exact ⟨e, .here (by simp [hs]) (by simp [hs]), hs⟩
      · rename_i hs
        split at h
        · rename_i hl; obtain ⟨f, hb, hf⟩ := ih _ hl h; exact ⟨f, .paren hs hl hb, hf⟩
        · cases h
      · rename_i hs
        split at h
        · rename_i hl; obtain ⟨f, hb, hf⟩ := ih _ hl h; exact ⟨f, .wrapper hs hl hb, hf⟩
        · cases h
      · cases h
  · rintro ⟨f, hb, hf⟩
    induction hb with
    | here => unfold referenceName; rw [hf]
    | paren hs hl _ ih | wrapper hs hl _ ih =>
      unfold referenceName; rw [hs]; simp only [hl, ite_true]; exact ih hf

/-- **An each block is keyed** (sec-iskeyedeachblock): it has a key expression `k`, and `k` is not an
    identifier reference (in parentheses or not) with the name of its index. -/
def Keyed (syn : JsSyntax) (b : EachBlock) : Prop :=
  ∃ k, b.key = some k ∧
    ¬ ∃ i f, b.index = some i ∧ Bare syn k f ∧ syn.shape f = .identifier i.name

theorem keyed_iff (syn : JsSyntax) (b : EachBlock) :
    isKeyedEachBlock syn b.key b.index = true ↔ Keyed syn b := by
  unfold isKeyedEachBlock Keyed
  cases b.key with
  | none => simp
  | some k =>
    simp only [Bool.not_eq_true', Option.some.injEq, exists_eq_left']
    rw [← Bool.not_eq_true, Option.any_eq_true]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨i, hi, h⟩
      obtain ⟨f, hb, hf⟩ := (referenceName_iff syn k i.name).mp (by simpa using h)
      exact ⟨i, f, hi, hb, hf⟩
    · rintro ⟨i, f, hi, hb, hf⟩
      exact ⟨i, hi, by simpa using (referenceName_iff syn k i.name).mpr ⟨f, hb, hf⟩⟩

/-- **each.key-without-as**: `each_key_without_as` is reported at `s` if and only if an each block of
    the template, at any depth and with the span `s`, is keyed and has no context. In particular a
    block without a context whose key is exactly its index is accepted. -/
theorem key_without_as {s : Span} (hcls : NoClassNameAt u c s) :
    (⟨.base .each_key_without_as, s⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      ∃ b, InTree u c (.eachBlock b) ∧ b.span = s ∧ Keyed (uSyn u.groups u.syntax) b ∧
        b.context = none := by
  rw [unified_error u c rfl rfl hcls]
  simp only [mem_fragmentDiags_key, show (u.ctx c).syn = uSyn u.groups u.syntax from rfl, keyed_iff]
  constructor
  · rintro ⟨v, hv, b, hb, h⟩; exact ⟨b, occurs_iff.mp ⟨v, hv, hb⟩, h⟩
  · rintro ⟨b, hb, h⟩
    obtain ⟨v, hv, hb⟩ := occurs_iff.mpr hb
    exact ⟨v, hv, b, hb, h⟩

/-! ## each.context-rune-name -/

/-- The pattern `p` is an identifier, with or without a type annotation, and not a destructuring
    pattern: its first character that is not white space is neither `{` nor `[`
    (sec-each-block-syntax). -/
def IdentifierPattern (p : Js) : Prop :=
  ¬ ∃ ws ch rest, p.text.toList = ws ++ ch :: rest ∧ (∀ x ∈ ws, isJsWhitespace x = true) ∧
    (ch = '{' ∨ ch = '[')

theorem identifierPattern_iff (p : Js) : Ctx.identifierPattern p = true ↔ IdentifierPattern p := by
  have key : ∀ (l ws rest : List Char) (ch : Char), l = ws ++ ch :: rest →
      (∀ x ∈ ws, isJsWhitespace x = true) → isJsWhitespace ch = false →
      l.dropWhile isJsWhitespace = ch :: rest := by
    intro l ws rest ch h hw hc
    subst h
    induction ws with
    | nil => rw [List.nil_append, List.dropWhile_cons_of_neg (by simp [hc])]
    | cons w ws ih =>
      rw [List.cons_append, List.dropWhile_cons_of_pos (hw w List.mem_cons_self)]
      exact ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
  unfold Ctx.identifierPattern IdentifierPattern
  constructor
  · rintro h ⟨ws, ch, rest, he, hw, hc⟩
    rw [key _ _ _ _ he hw (by rcases hc with rfl | rfl <;> decide)] at h
    rcases hc with rfl | rfl <;> cases h
  · intro h
    have he := List.takeWhile_append_dropWhile (p := isJsWhitespace) (l := p.text.toList)
    have hw : ∀ x ∈ p.text.toList.takeWhile isJsWhitespace, isJsWhitespace x = true :=
      List.all_eq_true.mp List.all_takeWhile
    split
    · rename_i r hr; rw [hr] at he; exact absurd ⟨_, _, _, he.symm, hw, .inl rfl⟩ h
    · rename_i r hr; rw [hr] at he; exact absurd ⟨_, _, _, he.symm, hw, .inr rfl⟩ h
    · rfl

/-- The context of the each block `b` is an identifier named `$state` or `$derived`, at `s`
    (each.context-rune-name). -/
def NamesContext (st : JsStatic) (b : EachBlock) (s : Span) : Prop :=
  ∃ p i, b.context = some p ∧ st.boundNames p = [i] ∧ IdentifierPattern p ∧
    (i.name = "$state" ∨ i.name = "$derived") ∧ p.span = s

/-- No reference and no class name is at the span: the position of a declaration is not that of a
    reference (sec-annex-d-core). The subcommand `check-blocks` evaluates it for every context. -/
def NoNameAt (sp : Span) : Prop :=
  (∀ r ∈ refOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c, r.ref.span ≠ sp) ∧
    NoClassNameAt u c sp

/-- **each.context-rune-name**: `state_invalid_placement` is reported at `s`, where no reference is,
    if and only if the context of an each block of the template, at any depth, is an identifier at
    `s` named `$state` or `$derived`. The condition does not depend on the mode, and a pattern that
    contains such an identifier (`{ $state }`) does not count. -/
theorem context_rune_name {s : Span} (h : NoNameAt u c s) :
    (⟨.base .state_invalid_placement, s⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      ∃ b, InTree u c (.eachBlock b) ∧ NamesContext (uSt u.groups u.syntax u.static) b s := by
  rw [Pkg11Bindings02.mem_unified_iff u c _ s rfl (by simp),
    Placement.mem_check_context _ _ _ _ _ h.1 h.2]
  constructor
  · rintro ⟨v, hv, b, hb, p, i, h1, h2, h3, h4, h5⟩
    exact ⟨b, occurs_iff.mp ⟨v, hv, hb⟩, p, i, h1, h2, (identifierPattern_iff p).mp h4, h3, h5⟩
  · rintro ⟨b, hb, p, i, h1, h2, h3, h4, h5⟩
    obtain ⟨v, hv, hb⟩ := occurs_iff.mpr hb
    exact ⟨v, hv, b, hb, p, i, h1, h2, h4, (identifierPattern_iff p).mpr h3, h5⟩

end

end SvelteStatic.Pkg09ControlFlow04
