/-
  Annex D.4 (SvelteSyntax), work package 02-markup-04: the items of a start tag (sec-attributes-syntax).

  `ItemText` says which text is which item of a start tag, in the words of the clause, and `TagItems`
  which items the text of a start tag has. `item_iff` and `startTag_iff` prove that the grammar and the
  construction of the abstract syntax give exactly these items: attr.syntax.separator,
  attr.syntax.comments, attr.syntax.name, attr.syntax.equals-whitespace,
  attr.syntax.directive-precedence, attr.syntax.shorthand and attr.syntax.spread. See
  spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg02Markup04Value
import SvelteSyntax.Pkg11Bindings01
import SvelteSyntax.Pkg13Transitions02
import SvelteSyntax.Pkg14ElementDirectives02

namespace SvelteSyntax.Pkg02Markup04

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg00Front01 (WhiteSpace WsRun WsAt)
open SvelteSyntax.Pkg02Markup02 (inv_lit inv_cls inv_ref inv_seq inv_choice inv_plus inv_and inv_not
  inv_seq_some lit_some lit1_some ref_some litAt_get star_cls)
open SvelteSyntax.Pkg02Markup03 (ref_total ref_vis star_total star_until)
open SvelteSyntax.Pkg91AnnexBLegacy01 (Run NameChar nameRanges nameRanges_iff mt_ref mt_ws mt_lit_some mt_lit_none
  litAt_one litAt_head ws_run_exists mt_name name_run_exists name_rule ItemAt quoteCls mt_not_quote exprOf)
open SvelteSyntax.Pkg00Front03 (attributeOf itemOf attrItem_eq picks_val)
open SvelteSyntax.Pkg14ElementDirectives02 (AttachText PartChar Mods mt_attach attach_shape)
open SvelteSyntax.Pkg15Components01 (Letters)

variable {S : Array Nat} {X : Ext} {C : Ctx}

/-! ## The description of the items -/

/-- A comment between attributes (attr.syntax.comments), from `i` to `j`: `//` up to a line feed or the end
    of the source text, or a block comment up to the first `*/` or the end of the source text. -/
inductive CommentText (S : Array Nat) (i j : Nat) : Prop
  | line : S[i]? = some 47 → S[i + 1]? = some 47 → Run (· ≠ 10) S (i + 2) j → CommentText S i j
  | block {t} : S[i]? = some 47 → S[i + 1]? = some 42 → i + 2 ≤ t → litAt S false [42, 47] t = true →
      (∀ k, i + 2 ≤ k → k < t → litAt S false [42, 47] k = false) → j = t + 2 → CommentText S i j
  | unterminated : S[i]? = some 47 → S[i + 1]? = some 42 →
      (∀ k, i + 2 ≤ k → litAt S false [42, 47] k = false) → i + 2 ≤ j → S[j]? = none → j ≤ S.size → CommentText S i j

/-- The directive prefixes of the table of sec-attributes-syntax, with their colon, and the kinds of their
    directives (attr.syntax.directive-precedence). -/
def dirTable : List (List Nat × DirectiveKind) :=
  [([98, 105, 110, 100, 58], .bind), ([111, 110, 58], .on), ([99, 108, 97, 115, 115, 58], .class_),
   ([115, 116, 121, 108, 101, 58], .style), ([117, 115, 101, 58], .use),
   ([116, 114, 97, 110, 115, 105, 116, 105, 111, 110, 58], .transition), ([105, 110, 58], .in_),
   ([111, 117, 116, 58], .out), ([97, 110, 105, 109, 97, 116, 101, 58], .animate), ([108, 101, 116, 58], .let_)]

theorem dirTable_text : dirTable.map (·.1) = ["bind:", "on:", "class:", "style:", "use:", "transition:", "in:", "out:",
    "animate:", "let:"].map stringToCps := by decide +kernel

/-- A directive prefix is at `i`. -/
def DirectiveAt (S : Array Nat) (i : Nat) : Prop := ∃ p ∈ dirTable, litAt S false p.1 i = true

/-- What follows the name of an attribute (attr.syntax.equals-whitespace), from the position `w` after the
    name and the white space after it: `=`, any white space and a value; or nothing, where no quote and no
    `=` with a value follows. -/
inductive TailAt (C : Ctx) (X : Ext) (w j : Nat) : AttrValue → Prop
  | value {u v} : C.S[w]? = some 61 → WsRun C.S (w + 1) u → ValueAt C X u j v → TailAt C X w j v
  | none : j = w → C.S[w]? ≠ some 34 → C.S[w]? ≠ some 39 →
      (C.S[w]? = some 61 → ∀ u k v, WsRun C.S (w + 1) u → ¬ ValueAt C X u k v) → TailAt C X w j .boolean

/-- The value of a matched `AttributeValue` is not the value of a boolean attribute. -/
theorem attrValue_not_boolean {k u j : Nat} {cs : Forest} (hk : Ok (.node k u j cs)) :
    attrValue C (.node k u j cs) hk ≠ .boolean := by
  unfold attrValue
  dsimp only
  repeat' split
  all_goals simp

/-- An `Identifier` from `a` to `b` (sec-names). -/
def IdentAt (S : Array Nat) (X : Ext) (a b : Nat) : Prop :=
  Match grammar S X (.ref NT.Identifier) a [] (some (b, []))

/-- Where an attribute ends whose name ends at `n` and whose match ends at `j` (sec-attributes-syntax): the
    white space after a name without a value is not part of the attribute. -/
def attrStop (n j : Nat) : AttrValue → Nat
  | .boolean => n
  | _ => j

theorem attrStop_value {n j : Nat} {v : AttrValue} (h : v ≠ .boolean) : attrStop n j v = j := by
  cases v <;> first | rfl | exact absurd rfl h

/-- The attribute of the text `name` from `i` to `n` with the value `v` (sec-attributes-syntax). -/
def attributeFor (C : Ctx) (i n j : Nat) (v : AttrValue) : Attribute :=
  { name := C.str i n, nameSpan := ⟨i, n⟩, value := v, span := ⟨i, attrStop n j v⟩ }

/-- The attribute of `{name}`, with the name from `a` to `b` (attr.syntax.shorthand). -/
def shorthandFor (C : Ctx) (i a b j : Nat) : Attribute :=
  { name := C.str a b, nameSpan := ⟨a, b⟩, value := .expression (exprOf C a b) true ⟨i, j⟩, span := ⟨i, j⟩ }

/-- The value of a directive (sec-directives), from the end `n` of its name and modifiers: white space, `=`,
    white space and a value, which is one of sec-attribute-values as for an attribute; or none, where no
    quote and no `=` with a value follows. Without a value, the directive ends at `n`, or after the white
    space (`bind:`, `on:` and `let:`, by their productions). -/
inductive DirValue (C : Ctx) (X : Ext) (n j : Nat) : Option AttrValue → Prop
  | value {w u v} : WsRun C.S n w → C.S[w]? = some 61 → WsRun C.S (w + 1) u → ValueAt C X u j v → DirValue C X n j (some v)
  | none {w} : WsRun C.S n w → j = n ∨ j = w → C.S[w]? ≠ some 34 → C.S[w]? ≠ some 39 →
      (C.S[w]? = some 61 → ∀ u k v, WsRun C.S (w + 1) u → ¬ ValueAt C X u k v) → DirValue C X n j none

/-- The name and the modifiers of a directive are those of the text after the prefix (sec-directives), from
    `a` to `n`: the text up to the first `|`, and the texts between and after the `|`. -/
def DirName (C : Ctx) (a n : Nat) (d : Directive) : Prop :=
  (d.name = ((C.str a n).splitOn "|").headD "" ∧ d.modifiers = ((C.str a n).splitOn "|").drop 1) ∨
    ∃ k ms, Run PartChar C.S a k ∧ Mods C.S k n ms ∧ d.name = C.str a k ∧ d.modifiers = ms.map fun p => C.str p.1 p.2

/-- The text of the directive `d` on `S[i, j)`, whose prefix has `l` code points (sec-directives): its name
    ends like that of an attribute (attr.syntax.name), and its value is one of sec-attribute-values. Without
    a value, the white space after the name is not part of the directive. -/
structure DirText (C : Ctx) (X : Ext) (l i n j : Nat) (d : Directive) : Prop where
  text : Run NameChar C.S i n
  name : DirName C (i + l) n d
  value : DirValue C X n j d.value
  span : d.span = ⟨i, if d.value.isSome then j else n⟩

/-- **The item `d` of a start tag on `S[i, j)`** (sec-attributes-syntax). -/
inductive ItemText (C : Ctx) (X : Ext) (i j : Nat) : AttrItem → Prop
  /-- `{@attach expression}` (sec-attach-tag-syntax) -/
  | attach {a b} : AttachText C.S X i a b j → ItemText C X i j (.attach (exprOf C a b) ⟨i, j⟩)
  /-- attr.syntax.spread: `{...expression}`, with white space after `{` and before `}` -/
  | spread {a b e} : C.S[i]? = some 123 → WsRun C.S (i + 1) a → litAt C.S false [46, 46, 46] a = true →
      X .expression (a + 3) = some b → WsRun C.S b e → C.S[e]? = some 125 → j = e + 1 →
      ItemText C X i j (.spread (exprOf C (a + 3) b) ⟨i, j⟩)
  /-- attr.syntax.shorthand: `{name}`, with white space after `{` and before `}` -/
  | shorthand {a b e} : C.S[i]? = some 123 → WsRun C.S (i + 1) a → IdentAt C.S X a b → WsRun C.S b e →
      C.S[e]? = some 125 → j = e + 1 → ItemText C X i j (.attribute (shorthandFor C i a b j))
  /-- attr.syntax.directive-precedence: an item that begins with a directive prefix, of the kind of the
      prefix, with the name and the value of its text -/
  | directive {p d n} : p ∈ dirTable → litAt C.S false p.1 i = true → d.kind = p.2 → DirText C X p.1.length i n j d →
      ItemAt C X i j (.directive d) →
      ItemText C X i j (.directive d)
  /-- attr.syntax.name: any other name, up to the first code point that is not one of a name -/
  | plain {n w v} : ¬ DirectiveAt C.S i → C.S[i]? ≠ some 123 → i < n → Run NameChar C.S i n → WsRun C.S n w →
      TailAt C X w j v → ItemText C X i j (.attribute (attributeFor C i n j v))

/-! ## The code points of names -/

theorem prefix_chars : dirTable.all (fun p => p.1.all fun c => !inRanges c nameRanges) = true := by decide +kernel

theorem prefix_run {p : List Nat × DirectiveKind} (hp : p ∈ dirTable) {i : Nat} (h : litAt S false p.1 i = true) :
    ∀ k, i ≤ k → k < i + p.1.length → ∃ c, S[k]? = some c ∧ NameChar c := by
  intro k h1 h2
  have h3 := litAt_get.mp h (k - i) (by omega)
  rw [show i + (k - i) = k by omega, List.getElem?_eq_getElem (by omega)] at h3
  refine ⟨_, h3, (nameRanges_iff _).mp ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp prefix_chars p hp) _ (List.getElem_mem (l := p.1) (n := k - i) (by omega))
  simpa using this

/-- A run without a first part. -/
theorem Run.drop {P : Nat → Prop} {i a n : Nat} (h : Run P S i n) (h1 : i ≤ a)
    (h2 : ∀ k, i ≤ k → k < a → ∃ c, S[k]? = some c ∧ P c) : Run P S a n := by
  have : a ≤ n := by
    apply Classical.byContradiction
    intro hn
    exact h.2.2 (h2 n h.1 (by omega))
  exact ⟨this, fun k h3 h4 => h.2.1 k (by omega) h4, h.2.2⟩

/-- A run with a first part. -/
theorem Run.extend {P : Nat → Prop} {i a n : Nat} (h : Run P S a n) (h1 : i ≤ a)
    (h2 : ∀ k, i ≤ k → k < a → ∃ c, S[k]? = some c ∧ P c) : Run P S i n :=
  ⟨by have := h.1; omega, fun k h3 h4 => by
    by_cases hk : k < a
    · exact h2 k h3 hk
    · exact h.2.1 k (by omega) h4, h.2.2⟩

theorem bar_name : NameChar 124 := (nameRanges_iff 124).mp (by decide +kernel)

/-- The name parts of a directive and the `|` between them are one longest run of name code points. -/
theorem mods_run {n m : Nat} {ms : List (Nat × Nat)} (h : Mods S n m ms) :
    ∀ a, Run PartChar S a n → Run NameChar S a m := by
  induction h with
  | nil h =>
    intro a hr
    exact ⟨hr.1, fun k h1 h2 => let ⟨c, hc, hn⟩ := hr.2.1 k h1 h2; ⟨c, hc, hn.1⟩, fun ⟨c, hc, hn⟩ =>
      hr.2.2 ⟨c, hc, hn, by rintro rfl; exact h hc⟩⟩
  | @cons n k m ms h h1 _ ih =>
    intro a hr
    refine Run.extend (ih _ h1) (by have := hr.1; omega) fun x h2 h3 => ?_
    by_cases hx : x = n
    · subst hx; exact ⟨_, h, bar_name⟩
    · obtain ⟨c, hc, hn⟩ := hr.2.1 x h2 (by omega); exact ⟨c, hc, hn.1⟩

theorem char_iff (c : Nat) : Pkg13Transitions02.NameChar c ↔ PartChar c := by
  unfold Pkg13Transitions02.NameChar PartChar NameChar
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem run_parts {a n : Nat} (h : Run Pkg13Transitions02.NameChar S a n) : Run PartChar S a n :=
  ⟨h.1, fun k h1 h2 => let ⟨c, hc, hn⟩ := h.2.1 k h1 h2; ⟨c, hc, (char_iff c).mp hn⟩,
    fun ⟨c, hc, hn⟩ => h.2.2 ⟨c, hc, (char_iff c).mpr hn⟩⟩

theorem bars_mods {n m : Nat} {ms : List (Nat × Nat)} (h : Pkg13Transitions02.Bars S n ms m) : Mods S n m ms := by
  induction h with
  | done h => exact .nil h
  | bar h h1 _ ih => exact .cons h (run_parts h1) ih

/-! ## Directives -/

theorem lt_size {i c : Nat} (h : S[i]? = some c) : i < S.size := (Array.getElem?_eq_some_iff.mp h).1

/-- `Directive` matches where one of its alternatives does. -/
theorem directive_of (hX : ExtSound External.mayBeEmpty S X) {n i : Nat} (hi : i ≤ S.size) {Γ : Env} {j ts}
    (hn : n ∈ [95, 180, 111, 114, 107, 96, 102, 181]) (h : MatchT grammar S X (.ref n) i Γ (some (j, Γ, ts))) :
    ∃ k us, MatchT grammar S X (.ref NT.Directive) i Γ (some (k, Γ, us)) := by
  obtain ⟨r, hr⟩ := ref_total hX (n := NT.Directive) (b := rule94) (by decide +kernel) hi Γ
  cases r with
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    obtain ⟨rfl, -⟩ := ref_vis (n := NT.Directive) (b := rule94) (by decide +kernel) (by decide +kernel) hr
    exact ⟨_, _, hr⟩
  | none =>
    exfalso
    obtain ⟨b, r, hb, hm, hr'⟩ := inv_ref hr
    rw [show grammar.rules[NT.Directive]? = some rule94 by decide +kernel] at hb
    cases hb
    cases r with
    | some _ => cases hr'
    | none =>
      have next : ∀ {a b : Expr}, MatchT grammar S X (.choice a b) i Γ none →
          MatchT grammar S X a i Γ none ∧ MatchT grammar S X b i Γ none := by
        intro a b h
        rcases inv_choice h with ⟨_, _, h⟩ | h
        · cases h
        · exact h
      obtain ⟨h1, hm⟩ := next hm
      obtain ⟨h2, hm⟩ := next hm
      obtain ⟨h3, hm⟩ := next hm
      obtain ⟨h4, hm⟩ := next hm
      obtain ⟨h5, hm⟩ := next hm
      obtain ⟨h6, hm⟩ := next hm
      obtain ⟨h7, h8⟩ := next hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · cases h1.det h
      · cases h2.det h
      · cases h3.det h
      · cases h4.det h
      · cases h5.det h
      · cases h6.det h
      · cases h7.det h
      · cases h8.det h

/-- **A directive prefix is enough** (attr.syntax.directive-precedence): where a name begins with one of the
    prefixes and no quote follows the name, `Directive` matches, whatever the rest of the name and what
    follows is. -/
theorem directive_total (hX : ExtSound External.mayBeEmpty S X) {p : List Nat × DirectiveKind} (hp : p ∈ dirTable)
    {i n w : Nat} (h : litAt S false p.1 i = true) (hn : Run NameChar S i n) (hw : WsRun S n w)
    (h1 : S[w]? ≠ some 34) (h2 : S[w]? ≠ some 39) (Γ : Env) :
    ∃ j ts, MatchT grammar S X (.ref NT.Directive) i Γ (some (j, Γ, ts)) := by
  have hr := Run.drop hn (Nat.le_add_right i p.1.length) (prefix_run hp h)
  have hi : i ≤ S.size := by
    rcases Nat.lt_or_ge i n with h' | h'
    · obtain ⟨c, hc, -⟩ := hn.2.1 i (Nat.le_refl _) h'; exact Nat.le_of_lt (lt_size hc)
    · have := hr.1
      have h0 : 0 < p.1.length := by
        have : dirTable.all (fun p => 0 < p.1.length) = true := by decide +kernel
        simpa using List.all_eq_true.mp this p hp
      omega
  have done := fun {k : Nat} hk {j ts} => directive_of (X := X) hX hi (n := k) (Γ := Γ) (j := j) (ts := ts) hk
  -- `on:` and `let:`
  have old : ∀ D : Pkg91AnnexBLegacy01.Dir, litAt S false D.cps i = true → Run NameChar S (i + D.len) n →
      ∃ j ts, MatchT grammar S X (.ref D.nt) i Γ (some (j, Γ, ts)) := by
    intro D h hr
    rcases Pkg91AnnexBLegacy01.valuePart_exists w hX Γ with ⟨j, vs, hv⟩ | hq | hq
    · exact ⟨_, _, Pkg91AnnexBLegacy01.mt_dir ⟨h, hr, hw, hv⟩⟩
    · exact absurd hq h1
    · exact absurd hq h2
  -- `use:`, `class:` and `style:`
  have parts : ∀ D : Pkg14ElementDirectives02.Dir, litAt S false D.cps i = true → Run NameChar S (i + D.len) n →
      ∃ j ts, MatchT grammar S X (.ref D.nt) i Γ (some (j, Γ, ts)) := by
    intro D h hr
    obtain ⟨a, ha, -⟩ := Pkg14ElementDirectives02.part_star (S := S) (X := X) (i + D.len) Γ
    obtain ⟨m, ms, hm, -⟩ := Pkg14ElementDirectives02.mods_exist (S := S) (X := X) (D := D) a Γ
    obtain rfl := (mods_run hm _ ha).unique hr
    rcases Pkg14ElementDirectives02.valuePart_exists m hX Γ with ⟨j, vs, hv⟩ | ⟨w', hw', hq⟩
    · exact ⟨_, _, Pkg14ElementDirectives02.mt_dir ⟨h, ha, hm⟩ hv⟩
    · obtain rfl := hw'.unique hw
      rcases hq with hq | hq
      · exact absurd hq h1
      · exact absurd hq h2
  -- `transition:`, `in:`, `out:` and `animate:`
  have named : ∀ D : Pkg13Transitions02.Dir, litAt S false D.cps i = true → Run NameChar S (i + D.len) n →
      ∃ j ts, MatchT grammar S X (.ref D.nt) i Γ (some (j, Γ, ts)) := by
    intro D h hr
    obtain ⟨a, ha⟩ := Pkg13Transitions02.name_run_exists S (i + D.len)
    obtain ⟨ms, m, hm⟩ := Pkg13Transitions02.bars_exist S a
    obtain rfl := (mods_run (bars_mods hm) _ (run_parts ha)).unique hr
    rcases Pkg13Transitions02.valuePart_exists m hX Γ with ⟨j, vs, hv⟩ | ⟨w', hw', hq⟩
    · exact ⟨_, _, Pkg13Transitions02.mt_dir ⟨h, ha, hm, hv⟩⟩
    · obtain rfl := hw'.unique hw
      rcases hq with hq | hq
      · exact absurd hq h1
      · exact absurd hq h2
  simp only [dirTable, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases Pkg11Bindings01.valuePart_exists w hX Γ with ⟨j, vs, hv⟩ | hq | hq
    · exact done (by decide) (Pkg11Bindings01.mt_bind ⟨h, hr, hw, hv⟩)
    · exact absurd hq h1
    · exact absurd hq h2
  · obtain ⟨_, _, h⟩ := old .on h hr; exact done (by decide) h
  · obtain ⟨_, _, h⟩ := parts .class_ h hr; exact done (by decide) h
  · obtain ⟨_, _, h⟩ := parts .style h hr; exact done (by decide) h
  · obtain ⟨_, _, h⟩ := parts .use h hr; exact done (by decide) h
  · obtain ⟨_, _, h⟩ := named .transition h hr; exact done (by decide) h
  · obtain ⟨_, _, h⟩ := named .in_ h hr; exact done (by decide) h
  · obtain ⟨_, _, h⟩ := named .out h hr; exact done (by decide) h
  · obtain ⟨_, _, h⟩ := named .animate h hr; exact done (by decide) h
  · obtain ⟨_, _, h⟩ := old .let_ h hr; exact done (by decide) h

theorem matchT_strip {e : Expr} {i j : Nat} {Γ Γ' : Env} {ts} (h : MatchT grammar S X e i Γ (some (j, Γ', ts))) :
    Match grammar S X e i Γ (some (j, Γ')) := by
  have := h.toMatch; simpa [strip] using this

/-- An item that is matched in one environment is matched in every one. -/
theorem itemAt_of {i j : Nat} {Γ : Env} {t : PNode} {d : AttrItem}
    (h : MatchT grammar C.S X (.ref NT.StartTagItem) i Γ (some (j, Γ, [t]))) (hk : Ok t) (hd : attrItem C t hk = some d) :
    ItemAt C X i j d :=
  ⟨t, fun Δ => by simpa using Pkg02Markup03.ref_env (by decide) h Δ, hk, hd⟩

theorem at_row (n : Nat) {p : List Nat × DirectiveKind} (h : dirTable[n]? = some p) : p ∈ dirTable :=
  List.mem_of_getElem? h

/-- A matched `AttributeValue` is a value of the clause, for the value of a directive. -/
theorem dir_some (hX : ExtSound External.mayBeEmpty C.S X) {n w u j : Nat} {Γ : Env} {cs : Forest} (h1 : WsRun C.S n w)
    (h2 : C.S[w]? = some 61) (h3 : WsRun C.S (w + 1) u)
    (h : MatchT grammar C.S X (.ref NT.AttributeValue) u Γ (some (j, Γ, [.node NT.AttributeValue u j cs])))
    (hk : Ok (.node NT.AttributeValue u j cs)) : DirValue C X n j (some (attrValue C (.node NT.AttributeValue u j cs) hk)) := by
  obtain ⟨cs', he, -, g⟩ := value_some hX h
  cases he
  exact .value h1 h2 h3 (g hk)

/-- Where `AttributeValue` does not match, there is no value of the clause. -/
theorem dir_none (hX : ExtSound External.mayBeEmpty C.S X) {n w j : Nat} {Γ : Env} (h1 : WsRun C.S n w) (h2 : j = n ∨ j = w)
    (h3 : C.S[w]? ≠ some 34) (h4 : C.S[w]? ≠ some 39)
    (h : C.S[w]? = some 61 → ∀ v, WsRun C.S (w + 1) v → MatchT grammar C.S X (.ref NT.AttributeValue) v Γ none) :
    DirValue C X n j none := by
  refine .none h1 h2 h3 h4 fun g u k v g1 g2 => ?_
  obtain ⟨cs, h5, -⟩ := value_ok hX g2
  cases (h g u g1).det (h5 Γ)

/-- **A directive begins with its prefix, and has the kind of the prefix**
    (attr.syntax.directive-precedence), and the name, the modifiers and the value of its text. -/
theorem directive_item (hX : ExtSound External.mayBeEmpty C.S X) {i j : Nat} {Γ Γ' : Env} {ts}
    (h : MatchT grammar C.S X (.ref NT.Directive) i Γ (some (j, Γ', ts))) :
    ∃ p ∈ dirTable, litAt C.S false p.1 i = true ∧ ∃ d : Directive, d.kind = p.2 ∧ (∃ n, DirText C X p.1.length i n j d) ∧
        ItemAt C X i j (.directive d) := by
  obtain ⟨-, Δ, us, -, hm⟩ := ref_vis (n := NT.Directive) (b := rule94) (by decide +kernel) (by decide +kernel) h
  -- the name of the item, with the prefix
  have whole : ∀ {p : List Nat × DirectiveKind} {n}, p ∈ dirTable → litAt C.S false p.1 i = true →
      Run NameChar C.S (i + p.1.length) n → Run NameChar C.S i n := fun hp hl h =>
    Run.extend h (Nat.le_add_right i _) (prefix_run hp hl)
  have old : ∀ D : Pkg91AnnexBLegacy01.Dir, (D.cps, D.kind) ∈ dirTable → MatchT grammar C.S X (.ref D.nt) i Γ (some (j, Δ, us)) →
      ∃ p ∈ dirTable, litAt C.S false p.1 i = true ∧ ∃ d : Directive, d.kind = p.2 ∧ (∃ n, DirText C X p.1.length i n j d) ∧
        ItemAt C X i j (.directive d) := by
    intro D hD h
    obtain ⟨n, w, vs, hb, t, h1, h2, hv, h3⟩ := Pkg91AnnexBLegacy01.dir_accepted D C X hX (matchT_strip h)
    have hl : D.cps.length = D.len := by cases D <;> rfl
    refine ⟨_, hD, hb.prefixed, _, by rfl, ⟨n, whole hD hb.prefixed (hl ▸ hb.text), .inl (hl ▸ ⟨rfl, rfl⟩), ?_, rfl⟩, itemAt_of h1 h2 h3⟩
    cases hb.value with
    | value g1 g2 g3 => exact dir_some hX hb.space g1 g2 g3 _
    | none g1 g2 g3 g4 => exact dir_none hX hb.space (.inr g1) g2 g3 g4
  have parts : ∀ D : Pkg14ElementDirectives02.Dir, (D.cps, D.kind) ∈ dirTable → MatchT grammar C.S X (.ref D.nt) i Γ (some (j, Δ, us)) →
      ∃ p ∈ dirTable, litAt C.S false p.1 i = true ∧ ∃ d : Directive, d.kind = p.2 ∧ (∃ n, DirText C X p.1.length i n j d) ∧
        ItemAt C X i j (.directive d) := by
    intro D hD h
    obtain ⟨n, m, ms, vs, hb, hw, t, h1, h2, hv, h3⟩ := Pkg14ElementDirectives02.dir_accepted D C X hX (matchT_strip h)
    have hl : D.cps.length = D.len := by cases D <;> rfl
    refine ⟨_, hD, hb.prefixed, _, by rfl, ⟨m, whole hD hb.prefixed (hl ▸ mods_run hb.mods _ hb.name),
      .inr ⟨n, ms, hl ▸ hb.name, hb.mods, hl ▸ rfl, rfl⟩, ?_, ?_⟩, itemAt_of h1 h2 h3⟩
    · cases hw with
      | value g0 g1 g2 g3 => exact dir_some hX g0 g1 g2 g3 _
      | none g1 g0 g2 g3 g4 => exact dir_none hX g0 (.inl g1) g2 g3 g4
    · cases hw with
      | value g0 g1 g2 g3 => rfl
      | none g1 g0 g2 g3 g4 => subst g1; rfl
  have named : ∀ k, k = NT.TransitionDirective ∨ k = NT.AnimateDirective → MatchT grammar C.S X (.ref k) i Γ (some (j, Δ, us)) →
      ∃ p ∈ dirTable, litAt C.S false p.1 i = true ∧ ∃ d : Directive, d.kind = p.2 ∧ (∃ n, DirText C X p.1.length i n j d) ∧
        ItemAt C X i j (.directive d) := by
    intro k hk h
    obtain ⟨D, n, ms, m, vs, -, hb, t, h1, h2, hv, h3⟩ := Pkg13Transitions02.dir_accepted C X hX hk (matchT_strip h)
    have hD : (D.cps, D.kind) ∈ dirTable := by
      cases D
      · exact at_row 5 rfl
      · exact at_row 6 rfl
      · exact at_row 7 rfl
      · exact at_row 8 rfl
    have hl : D.cps.length = D.len := by cases D <;> rfl
    have hm := bars_mods hb.modifiers
    refine ⟨_, hD, hb.prefixed, _, by rfl, ⟨m, whole hD hb.prefixed (hl ▸ mods_run hm _ (run_parts hb.name)),
      .inr ⟨n, ms, hl ▸ run_parts hb.name, hm, hl ▸ rfl, rfl⟩, ?_, ?_⟩, itemAt_of h1 h2 h3⟩
    · cases hb.value with
      | value g0 g1 g2 g3 => exact dir_some hX g0 g1 g2 g3 _
      | none g1 g0 g2 g3 g4 => exact dir_none hX g0 (.inl g1) g2 g3 g4
    · cases hb.value with
      | value g0 g1 g2 g3 => rfl
      | none g1 g0 g2 g3 g4 => subst g1; rfl
  rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨-, hm⟩
  · cases hq
    obtain ⟨n, w, vs, hb, t, h1, h2, hv, h3⟩ := Pkg11Bindings01.bind_accepted C X hX (matchT_strip h1)
    refine ⟨(Pkg11Bindings01.bindCps, .bind), at_row 0 rfl, hb.prefixed, _, by rfl,
      ⟨n, whole (at_row 0 rfl) hb.prefixed hb.text, .inl ⟨rfl, rfl⟩, ?_, rfl⟩, itemAt_of h1 h2 h3⟩
    cases hb.value with
    | value g1 g2 g3 => exact dir_some hX hb.space g1 g2 g3 _
    | none g1 g2 g3 g4 => exact dir_none hX hb.space (.inr g1) g2 g3 g4
  rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨-, hm⟩
  · cases hq; exact old .on (at_row 1 rfl) h1
  rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨-, hm⟩
  · cases hq; exact parts .class_ (at_row 2 rfl) h1
  rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨-, hm⟩
  · cases hq; exact parts .style (at_row 3 rfl) h1
  rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨-, hm⟩
  · cases hq; exact parts .use (at_row 4 rfl) h1
  rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨-, hm⟩
  · cases hq; exact named _ (.inl rfl) h1
  rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨-, hm⟩
  · cases hq; exact named _ (.inr rfl) h1
  · exact old .let_ (at_row 9 rfl) hm

/-! ## Comments -/

theorem run_ten {i j : Nat} {Γ Γ' : Env} {ts} (h : MatchT grammar S X (.star (.cls true [(10, 10)])) i Γ (some (j, Γ', ts))) :
    ts = [] ∧ Run (· ≠ 10) S i j := by
  obtain ⟨h1, h2, h3, h4⟩ := star_cls h
  have key : ∀ c, inRanges c [(10, 10)] = true ↔ c = 10 := by
    intro c
    simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]
    omega
  refine ⟨h1, h2, fun k h5 h6 => ?_, ?_⟩
  · obtain ⟨c, hc, hn⟩ := h3 k h5 h6
    exact ⟨c, hc, fun h => by rw [(key c).mpr h] at hn; cases hn⟩
  · rintro ⟨c, hc, hn⟩
    exact hn ((key c).mp (h4 c hc))

theorem inv_opt {e : Expr} {i : Nat} {Γ : Env} {r} (h : MatchT grammar S X (.opt e) i Γ r) :
    (∃ p, MatchT grammar S X e i Γ (some p) ∧ r = some p) ∨ (MatchT grammar S X e i Γ none ∧ r = some (i, Γ, [])) := by
  generalize he : Expr.opt e = e' at h
  cases h with
  | optOk h => cases he; exact .inl ⟨_, h, rfl⟩
  | optNone h => cases he; exact .inr ⟨h, rfl⟩
  | _ => cases he

/-- Where a repetition of `!P any` stops, `P` matches or the source text ends. -/
theorem until_stop {P : Expr} {a : Nat} {Γ : Env} {r} (h : MatchT grammar S X (.star (.seq (.not P) .any)) a Γ r) :
    ∀ {b Γ' ts}, r = some (b, Γ', ts) → S[b]? = none ∨ ∃ p, MatchT grammar S X P b Γ' (some p) := by
  generalize he : Expr.star (.seq (.not P) .any) = e at h
  induction h with
  | starDone h =>
    cases he
    intro b Γ' ts hr; cases hr
    rcases inv_seq h with ⟨h, -⟩ | ⟨_, _, _, r', h1, h2, hr⟩
    · obtain ⟨r, h1, h2⟩ := inv_not h
      cases r with
      | none => cases h2
      | some p => exact .inr ⟨p, h1⟩
    · cases r' with
      | some _ => cases hr
      | none =>
        obtain ⟨rfl, -⟩ := Pkg02Markup02.not_some h1
        have := Pkg02Markup02.inv_any h2
        left
        cases hs : S[‹Nat›]? with
        | none => rfl
        | some c => simp [anyStep, lt_size hs] at this
  | @starStep _ i _ _ _ _ r' h _ _ ih =>
    cases he
    intro b Γ' ts hr
    cases r' with
    | none => cases hr
    | some p => obtain ⟨p1, p2, p3⟩ := p; cases hr; exact ih rfl rfl
  | _ => cases he

theorem until_size {P : Expr} {a : Nat} {Γ : Env} {r} (h : MatchT grammar S X (.star (.seq (.not P) .any)) a Γ r) :
    ∀ {b Γ' ts}, r = some (b, Γ', ts) → a ≤ S.size → b ≤ S.size := by
  generalize he : Expr.star (.seq (.not P) .any) = e at h
  induction h with
  | starDone => intro b Γ' ts hr; cases hr; exact id
  | @starStep _ i _ k _ _ r' h _ _ ih =>
    cases he
    intro b Γ' ts hr _
    obtain ⟨_, _, _, _, -, h2, -⟩ := inv_seq_some h
    have h3 := Pkg02Markup02.inv_any h2
    cases r' with
    | none => cases hr
    | some p =>
      obtain ⟨p1, p2, p3⟩ := p; cases hr
      refine ih rfl rfl ?_
      unfold anyStep at h3
      split at h3
      · cases h3; omega
      · cases h3
  | _ => cases he

/-- **`StartTagComment` matches the comments of the clause** (attr.syntax.comments). -/
theorem comment_inv {i j : Nat} {Γ Γ' : Env} {ts} (h : MatchT grammar S X (.ref NT.StartTagComment) i Γ (some (j, Γ', ts))) :
    Γ' = Γ ∧ CommentText S i j ∧ ∃ us, ts = [.node NT.StartTagComment i j us] := by
  obtain ⟨rfl, _, us, rfl, hm⟩ := ref_vis (n := NT.StartTagComment) (b := rule57) (by decide +kernel) (by decide +kernel) h
  refine ⟨rfl, ?_, us, rfl⟩
  rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨-, h1⟩
  · cases hq
    obtain ⟨_, _, _, _, h2, h3, -⟩ := inv_seq_some h1
    obtain ⟨g1, rfl, -, -⟩ := lit_some h2
    obtain ⟨g1, g2⟩ := Pkg09ControlFlow01.litAt_cons.mp g1
    exact .line g1 (litAt_one.mp g2) (run_ten h3).2
  · obtain ⟨_, _, _, _, h2, h3, -⟩ := inv_seq_some h1
    obtain ⟨g1, rfl, -, -⟩ := lit_some h2
    obtain ⟨g1, g2⟩ := Pkg09ControlFlow01.litAt_cons.mp g1
    have g2 := litAt_one.mp g2
    obtain ⟨t, _, _, _, h4, h5, -⟩ := inv_seq_some h3
    obtain ⟨h6, rfl, -, h7⟩ := star_until h4 rfl
    have h7 : ∀ k, i + 2 ≤ k → k < t → litAt S false [42, 47] k = false := by
      intro k g3 g4
      cases hl : litAt S false [42, 47] k with
      | false => rfl
      | true => cases (h7 k g3 g4).det (mt_lit_some _ hl)
    rcases inv_opt h5 with ⟨p, h8, hq⟩ | ⟨h8, hq⟩
    · cases hq
      obtain ⟨g8, rfl, -, -⟩ := lit_some h8
      exact .block g1 g2 h6 g8 h7 rfl
    · simp only [Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, -, -⟩ := hq
      have h9 : S[j]? = none := by
        rcases until_stop h4 rfl with h | ⟨p, h⟩
        · exact h
        · cases h8.det h
      have hs : j ≤ S.size := until_size h4 rfl (lt_size g2)
      refine .unterminated g1 g2 (fun k g3 => ?_) h6 h9 hs
      rcases Nat.lt_or_ge k j with h | h
      · exact h7 k g3 h
      · refine litAt_head ?_
        have : S.size ≤ j := Array.getElem?_eq_none_iff.mp h9
        rw [Array.getElem?_eq_none (by omega)]; simp

theorem CommentText.unique {i j j' : Nat} (h : CommentText S i j) (h' : CommentText S i j') : j = j' := by
  cases h with
  | line h1 h2 h3 =>
    cases h' with
    | line _ _ g3 => exact h3.unique g3
    | block _ g2 => rw [h2] at g2; cases g2
    | unterminated _ g2 => rw [h2] at g2; cases g2
  | @block t h1 h2 h3 h4 h5 h6 =>
    cases h' with
    | line _ g2 => rw [h2] at g2; cases g2
    | @block t' _ g2 g3 g4 g5 g6 =>
      rcases Nat.lt_trichotomy t t' with h | h | h
      · rw [g5 t h3 h] at h4; cases h4
      · omega
      · rw [h5 t' g3 h] at g4; cases g4
    | unterminated _ g2 g3 => rw [g3 t h3] at h4; cases h4
  | unterminated h1 h2 h3 h4 h5 h6 =>
    cases h' with
    | line _ g2 => rw [h2] at g2; cases g2
    | block _ g2 g3 g4 => rw [h3 _ g3] at g4; cases g4
    | unterminated _ _ _ g4 g5 g6 =>
      have a := Array.getElem?_eq_none_iff.mp h5
      have b := Array.getElem?_eq_none_iff.mp g5
      omega

theorem CommentText.first {i j : Nat} (h : CommentText S i j) : S[i]? = some 47 := by cases h <;> assumption

/-- Every comment of the clause is matched (attr.syntax.comments). -/
theorem comment_ok (hX : ExtSound External.mayBeEmpty S X) {i j : Nat} (h : CommentText S i j) :
    ∃ us, ∀ Γ, MatchT grammar S X (.ref NT.StartTagComment) i Γ (some (j, Γ, [.node NT.StartTagComment i j us])) := by
  obtain ⟨r, hr⟩ := ref_total hX (n := NT.StartTagComment) (b := rule57) (by decide +kernel) (Nat.le_of_lt (lt_size h.first)) []
  cases r with
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    obtain ⟨rfl, h1, us, rfl⟩ := comment_inv hr
    obtain rfl := h1.unique h
    exact ⟨us, fun Δ => by simpa using Pkg02Markup03.ref_env (by decide) hr Δ⟩
  | none =>
    exfalso
    obtain ⟨b, r, hb, hm, hr'⟩ := inv_ref hr
    rw [show grammar.rules[NT.StartTagComment]? = some rule57 by decide +kernel] at hb
    cases hb
    cases r with
    | some _ => cases hr'
    | none =>
      rcases inv_choice hm with ⟨_, _, h⟩ | ⟨h1, h2⟩
      · cases h
      · have two : ∀ {c}, S[i + 1]? = some c → litAt S false [47, c] i = true := fun hc =>
          Pkg09ControlFlow01.litAt_cons.mpr ⟨h.first, litAt_one.mpr hc⟩
        have line : S[i + 1]? = some 47 → False := by
          intro hc
          rcases inv_seq h1 with ⟨h, -⟩ | ⟨_, _, _, r, -, h, hr⟩
          · cases h.det (mt_lit_some _ (two hc))
          · cases r with
            | none => exact star_total h
            | some _ => cases hr
        have block : S[i + 1]? = some 42 → False := by
          intro hc
          rcases inv_seq h2 with ⟨h, -⟩ | ⟨_, _, _, r, -, h, hr⟩
          · cases h.det (mt_lit_some _ (two hc))
          · cases r with
            | some _ => cases hr
            | none =>
              rcases inv_seq h with ⟨h, -⟩ | ⟨_, _, _, r, -, h, hr⟩
              · exact star_total h
              · cases r with
                | some _ => cases hr
                | none => rcases inv_opt h with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
        cases h with
        | line _ h => exact line h
        | block _ h => exact block h
        | unterminated _ h => exact block h

/-! ## Attributes -/

/-- What follows the name in `Attribute`: `= value`, or no quote. -/
def tailExpr : Expr := .choice (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62))) (.not quoteCls)

theorem tail_inv (hX : ExtSound External.mayBeEmpty C.S X) {w j : Nat} {Γ Γ' : Env} {ts}
    (h : MatchT grammar C.S X tailExpr w Γ (some (j, Γ', ts))) :
    (∃ u cs, ts = [.node NT.AttributeValue u j cs] ∧ ∀ hk, TailAt C X w j (attrValue C (.node NT.AttributeValue u j cs) hk)) ∨
      (ts = [] ∧ TailAt C X w j .boolean) := by
  rcases inv_choice h with ⟨q, h1, hq⟩ | ⟨h1, h2⟩
  · cases hq
    obtain ⟨_, _, _, _, h2, h3, rfl⟩ := inv_seq_some h1
    obtain ⟨g1, rfl, -, rfl⟩ := lit_some h2
    obtain ⟨u, _, _, _, h4, h5, rfl⟩ := inv_seq_some h3
    obtain ⟨g2, rfl, rfl⟩ := ws_inv h4
    obtain ⟨cs, rfl, -, g3⟩ := value_some hX h5
    exact .inl ⟨u, cs, rfl, fun hk => .value (litAt_one.mp g1) g2 (g3 hk)⟩
  · obtain ⟨rfl, rfl⟩ := Pkg02Markup02.not_some h2
    have h3 := h2.det (mt_not_quote Γ)
    have hq : ¬ (C.S[j]? = some 34 ∨ C.S[j]? = some 39) := by
      intro hq; rw [ite_eq_left hq] at h3; cases h3
    refine .inr ⟨rfl, .none rfl (fun h => hq (.inl h)) (fun h => hq (.inr h)) fun h4 u k v h5 h6 => ?_⟩
    obtain ⟨cs, h7, -⟩ := value_ok hX h6
    cases h1.det (.seqOk (mt_lit_some Γ (litAt_one.mpr h4)) (.seqOk (mt_ws Γ h5) (h7 Γ)))

theorem tail_ok (hX : ExtSound External.mayBeEmpty C.S X) {w j : Nat} {v : AttrValue} (h : TailAt C X w j v) (hs : w ≤ C.S.size) :
    (∃ u cs, (∀ Γ, MatchT grammar C.S X tailExpr w Γ (some (j, Γ, [.node NT.AttributeValue u j cs]))) ∧
      ∀ hk, attrValue C (.node NT.AttributeValue u j cs) hk = v) ∨
    ((∀ Γ, MatchT grammar C.S X tailExpr w Γ (some (j, Γ, []))) ∧ v = .boolean) := by
  cases h with
  | @value u v h1 h2 h3 =>
    obtain ⟨cs, h4, h5⟩ := value_ok hX h3
    refine .inl ⟨u, cs, fun Γ => ?_, h5⟩
    exact .choiceOk (by simpa using MatchT.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr h1)) (.seqOk (mt_ws Γ h2) (h4 Γ)))
  | none hj h1 h2 h3 =>
    subst hj
    refine .inr ⟨fun Γ => ?_, rfl⟩
    have hq := mt_not_quote (S := C.S) (X := X) (w := j) Γ
    rw [ite_eq_right (by rintro (h | h); exact h1 h; exact h2 h)] at hq
    refine .choiceNext ?_ hq
    by_cases h4 : C.S[j]? = some 61
    · obtain ⟨u, hu⟩ := ws_run_exists C.S (j + 1)
      have hus : u ≤ C.S.size := Pkg13Transitions02.ws_le hu h4
      obtain ⟨r, hr⟩ := ref_total hX (n := NT.AttributeValue) (b := rule62) (by decide +kernel) hus Γ
      have hn : r = none := by
        cases r with
        | none => rfl
        | some p =>
          exfalso
          obtain ⟨p1, p2, p3⟩ := p
          obtain ⟨cs, rfl, rfl, g⟩ := value_some hX hr
          exact h3 h4 u p1 _ hu (g (completeL_mem (MatchT.complete reqs_sound hr rfl) _ (List.mem_singleton.mpr rfl)))
      subst hn
      simpa using MatchT.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr h4)) (.seqOk (mt_ws Γ hu) hr)
    · exact .seqFail (mt_lit_none Γ (litAt_head h4))

theorem name_inv {i n : Nat} {Γ Γ' : Env} {ts} (h : MatchT grammar S X (.ref NT.AttributeName) i Γ (some (n, Γ', ts))) :
    i < n ∧ Run NameChar S i n ∧ Γ' = Γ ∧ ts = [.node NT.AttributeName i n []] := by
  obtain ⟨m, hm⟩ := name_run_exists S i
  have := (mt_name (X := X) Γ hm).det h
  split at this
  · rename_i hlt; cases this; exact ⟨hlt, hm, rfl, rfl⟩
  · cases this

theorem ident_inv {a b : Nat} {Γ Γ' : Env} {ts} (h : MatchT grammar S X (.ref NT.Identifier) a Γ (some (b, Γ', ts))) :
    IdentAt S X a b ∧ Γ' = Γ ∧ ∃ us, ts = [.node NT.Identifier a b us] := by
  obtain ⟨rfl, _, us, rfl, -⟩ := ref_vis (n := NT.Identifier) (b := rule2) (by decide +kernel) (by decide +kernel) h
  have := Pkg02Markup03.ref_env (by decide) h []
  exact ⟨matchT_strip (ts := [.node NT.Identifier a b us]) (by simpa using this), rfl, us, rfl⟩

theorem ident_ok {a b : Nat} (h : IdentAt S X a b) :
    ∃ us, ∀ Γ, MatchT grammar S X (.ref NT.Identifier) a Γ (some (b, Γ, [.node NT.Identifier a b us])) := by
  obtain ⟨r, h1, h2⟩ := h.toMatchT
  cases r with
  | none => cases h2
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    cases h2
    obtain ⟨-, -, us, rfl⟩ := ident_inv h1
    exact ⟨us, fun Δ => by simpa using Pkg02Markup03.ref_env (by decide) h1 Δ⟩

/-- An identifier begins with a letter, `$` or `_`, never with `@` or `.` (sec-names). -/
theorem ident_first (hU : Letters S X) {a b : Nat} (h : IdentAt S X a b) : S[a]? ≠ some 64 ∧ S[a]? ≠ some 46 := by
  obtain ⟨us, h⟩ := ident_ok h
  obtain ⟨-, _, _, -, h⟩ := ref_vis (n := NT.Identifier) (b := rule2) (by decide +kernel) (by decide +kernel) (h [])
  obtain ⟨_, _, _, _, h1, h2, -⟩ := inv_seq_some h
  obtain ⟨rfl, -⟩ := Pkg02Markup02.not_some h1
  obtain ⟨_, _, _, _, h3, -, -⟩ := inv_seq_some h2
  obtain ⟨b, r, hb, hm, hr⟩ := inv_ref h3
  rw [show grammar.rules[3]? = some rule3 by decide +kernel] at hb
  cases hb
  cases r with
  | none => cases hr
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨-, h1⟩
    · cases hq
      obtain ⟨-, c, hc, -, h2⟩ := hU.start _ _ (ext_inv h1).1
      constructor <;> intro h <;> rw [hc] at h <;> cases h
      · exact absurd (h2 (by decide)) (by decide)
      · exact absurd (h2 (by decide)) (by decide)
    · rcases inv_choice h1 with ⟨q, h1, hq⟩ | ⟨-, h1⟩
      · cases hq; have := (lit1_some h1).1; simp [this]
      · have := (lit1_some h1).1; simp [this]

/-! ## The items -/

theorem item_ok_label {i j : Nat} {Γ Γ' : Env} {ts} (h : MatchT grammar S X (.ref NT.StartTagItem) i Γ (some (j, Γ', ts))) :
    Γ' = Γ ∧ ∃ us, ts = [.node NT.StartTagItem i j us] := by
  obtain ⟨rfl, _, us, rfl, -⟩ := ref_vis (n := NT.StartTagItem) (b := rule56) (by decide +kernel) (by decide +kernel) h
  exact ⟨rfl, us, rfl⟩

/-- **What an item of a start tag is** (attr.syntax.comments, attr.syntax.name,
    attr.syntax.equals-whitespace, attr.syntax.directive-precedence, attr.syntax.shorthand,
    attr.syntax.spread): every text that `StartTagItem` matches is a comment, which is no item of the
    abstract syntax, or a text of `ItemText`, and the construction gives the item of `ItemText` for it. For
    every source text and all answers of the external nonterminals. -/
theorem item_inv (hX : ExtSound External.mayBeEmpty C.S X) {i j : Nat} {Γ Γ' : Env} {t : PNode}
    (h : MatchT grammar C.S X (.ref NT.StartTagItem) i Γ (some (j, Γ', [t]))) (hk : Ok t) :
    (CommentText C.S i j ∧ attrItem C t hk = none) ∨ ∃ d, ItemText C X i j d ∧ attrItem C t hk = some d := by
  obtain ⟨rfl, _, us, ht, hm⟩ := ref_vis (n := NT.StartTagItem) (b := rule56) (by decide +kernel) (by decide +kernel) h
  cases ht
  rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨-, hm⟩
  · cases hq
    obtain ⟨-, k1, us, rfl⟩ := comment_inv h1
    exact .inl ⟨k1, by rw [attrItem_eq]; rfl⟩
  right
  rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨-, hm⟩
  · cases hq
    obtain ⟨a, b, h2⟩ := attach_shape h1
    have := (mt_attach Γ' h2).det h1
    cases this
    exact ⟨_, .attach h2, by rw [attrItem_eq]; rfl⟩
  rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨-, hm⟩
  · cases hq
    obtain ⟨-, _, _, rfl, k1⟩ := ref_vis (n := NT.SpreadAttribute) (b := rule61) (by decide +kernel) (by decide +kernel) h1
    obtain ⟨_, _, _, _, h2, h3, rfl⟩ := inv_seq_some k1
    obtain ⟨g1, rfl, -, rfl⟩ := lit_some h2
    obtain ⟨_, _, _, _, h4, h5, rfl⟩ := inv_seq_some h3
    obtain ⟨g2, rfl, rfl⟩ := ws_inv h4
    obtain ⟨_, _, _, _, h6, h7, rfl⟩ := inv_seq_some h5
    obtain ⟨g3, rfl, -, rfl⟩ := lit_some h6
    obtain ⟨_, _, _, _, h8, h9, rfl⟩ := inv_seq_some h7
    obtain ⟨g4, rfl, rfl⟩ := ext_inv h8
    obtain ⟨_, _, _, _, h10, h11, rfl⟩ := inv_seq_some h9
    obtain ⟨g5, rfl, rfl⟩ := ws_inv h10
    obtain ⟨g6, rfl, -, rfl⟩ := lit_some h11
    exact ⟨_, .spread (litAt_one.mp g1) g2 g3 g4 g5 (litAt_one.mp g6) rfl, by rw [attrItem_eq]; rfl⟩
  rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨h94, hm⟩
  · cases hq
    obtain ⟨p, hp, h2, d, h3, ⟨n, hn⟩, h4⟩ := directive_item hX h1
    refine ⟨.directive d, .directive hp h2 h3 hn h4, ?_⟩
    obtain ⟨t', h5, h6, h7⟩ := h4
    cases (h5 Γ').det h
    exact h7
  · obtain ⟨-, _, _, rfl, h1⟩ := ref_vis (n := NT.Attribute) (b := rule58) (by decide +kernel) (by decide +kernel) hm
    rcases inv_choice h1 with ⟨q, h1, hq⟩ | ⟨-, h1⟩
    · cases hq
      obtain ⟨-, _, _, rfl, k1⟩ := ref_vis (n := NT.AttributeShorthand) (b := rule59) (by decide +kernel) (by decide +kernel) h1
      obtain ⟨_, _, _, _, h2, h3, rfl⟩ := inv_seq_some k1
      obtain ⟨g1, rfl, -, rfl⟩ := lit_some h2
      obtain ⟨_, _, _, _, h4, h5, rfl⟩ := inv_seq_some h3
      obtain ⟨g2, rfl, rfl⟩ := ws_inv h4
      obtain ⟨_, _, _, _, h6, h7, rfl⟩ := inv_seq_some h5
      obtain ⟨g3, rfl, us, rfl⟩ := ident_inv h6
      obtain ⟨_, _, _, _, h8, h9, rfl⟩ := inv_seq_some h7
      obtain ⟨g4, rfl, rfl⟩ := ws_inv h8
      obtain ⟨g5, rfl, -, rfl⟩ := lit_some h9
      exact ⟨_, .shorthand (litAt_one.mp g1) g2 g3 g4 (litAt_one.mp g5) rfl, by rw [attrItem_eq]; rfl⟩
    · obtain ⟨_, _, _, _, h2, h3, rfl⟩ := inv_seq_some h1
      obtain ⟨hi, rfl⟩ := Pkg02Markup02.not_some h2
      have hi := hi.symm
      subst hi
      obtain ⟨r, h4, h5⟩ := inv_not h2
      have hb : C.S[i]? ≠ some 123 := by
        intro hb
        cases h4.det (mt_lit_some _ (litAt_one.mpr hb))
        cases h5
      obtain ⟨n, _, _, _, h6, h7, rfl⟩ := inv_seq_some h3
      obtain ⟨g1, g2, rfl, rfl⟩ := name_inv h6
      obtain ⟨w, _, _, _, h8, h9, rfl⟩ := inv_seq_some h7
      obtain ⟨g3, rfl, rfl⟩ := ws_inv h8
      have hd : ∀ {v}, TailAt C X w j v → ¬ DirectiveAt C.S i := by
        rintro v hv ⟨p, hp, hl⟩
        have hq : C.S[w]? ≠ some 34 ∧ C.S[w]? ≠ some 39 := by
          cases hv with
          | value h => simp [h]
          | none _ h1 h2 => exact ⟨h1, h2⟩
        obtain ⟨_, _, h⟩ := directive_total hX hp hl g2 g3 hq.1 hq.2 Γ'
        cases h94.det (by first | exact h | exact h)
      rcases tail_inv hX h9 with ⟨u, cs, rfl, hv⟩ | ⟨rfl, hv⟩
      · have hkv := child_ok (child_ok hk (List.mem_singleton.mpr rfl))
          (c := .node NT.AttributeValue u j cs) (by simp)
        refine ⟨_, .plain (hd (hv hkv)) hb g1 g2 g3 (hv hkv), ?_⟩
        rw [attrItem_eq]
        show some _ = some _
        rw [attributeFor, attrStop_value (attrValue_not_boolean hkv)]; rfl
      · exact ⟨_, .plain (hd hv) hb g1 g2 g3 hv, by rw [attrItem_eq]; rfl⟩

theorem name_first {i n : Nat} (h : i < n) (hr : Run NameChar S i n) : ∃ c, S[i]? = some c ∧ NameChar c :=
  hr.2.1 i (Nat.le_refl _) h

/-- **Every text of `ItemText` is an item of its start tag** (attr.syntax.name,
    attr.syntax.equals-whitespace, attr.syntax.directive-precedence, attr.syntax.shorthand,
    attr.syntax.spread): `StartTagItem` matches it, and the construction gives the item. -/
theorem item_ok (hX : ExtSound External.mayBeEmpty C.S X) (hU : Letters C.S X) {i j : Nat} {d : AttrItem}
    (h : ItemText C X i j d) : ItemAt C X i j d := by
  have no57 : C.S[i]? ≠ some 47 → ∀ Γ, MatchT grammar C.S X (.ref 57) i Γ none := fun h Γ =>
    mt_ref (n := 57) (b := rule57) (r := none) (by decide +kernel) (by decide +kernel)
      (.choiceNext (.seqFail (mt_lit_none Γ (litAt_head h))) (.seqFail (mt_lit_none Γ (litAt_head h))))
  have no94 : ¬ DirectiveAt C.S i → i ≤ C.S.size → ∀ Γ, MatchT grammar C.S X (.ref 94) i Γ none := by
    intro h hs Γ
    obtain ⟨r, hr⟩ := ref_total hX (n := 94) (b := rule94) (by decide +kernel) hs Γ
    cases r with
    | none => exact hr
    | some p =>
      obtain ⟨p1, p2, p3⟩ := p
      obtain ⟨p, hp, hl, -⟩ := directive_item hX hr
      exact absurd ⟨p, hp, hl⟩ h
  have item : ∀ {us} (hm : ∀ Γ, MatchT grammar C.S X rule56 i Γ (some (j, Γ, us))) (d : AttrItem)
      (_ : ∀ hk, attrItem C (.node NT.StartTagItem i j us) hk = some d), ItemAt C X i j d := by
    intro us hm d hd
    have h1 : ∀ Γ, MatchT grammar C.S X (.ref NT.StartTagItem) i Γ (some (j, Γ, [.node NT.StartTagItem i j us])) := fun Γ =>
      mt_ref (n := NT.StartTagItem) (b := rule56) (by decide +kernel) (by decide +kernel) (hm Γ)
    have hk : Ok (.node NT.StartTagItem i j us) := completeL_mem (MatchT.complete reqs_sound (h1 []) rfl) _ (List.mem_singleton.mpr rfl)
    exact ⟨_, h1, hk, hd hk⟩
  have nodir : ∀ {c}, C.S[i]? = some c → (∀ p ∈ dirTable, p.1.head? ≠ some c) → ¬ DirectiveAt C.S i := by
    rintro c hc h ⟨p, hp, hl⟩
    refine h p hp ?_
    cases hp1 : p.1 with
    | nil =>
      have : dirTable.all (fun p => 0 < p.1.length) = true := by decide +kernel
      have := List.all_eq_true.mp this p hp
      simp [hp1] at this
    | cons d ds =>
      rw [hp1] at hl
      have := (Pkg09ControlFlow01.litAt_cons.mp hl).1
      rw [hc] at this; cases this; rfl
  have nobrace : C.S[i]? ≠ some 123 → ∀ Γ, MatchT grammar C.S X (.ref 110) i Γ none ∧ MatchT grammar C.S X (.ref 61) i Γ none ∧
      MatchT grammar C.S X (.ref 59) i Γ none := fun h Γ =>
    ⟨mt_ref (n := 110) (b := rule110) (r := none) (by decide +kernel) (by decide +kernel) (.seqFail (mt_lit_none Γ (litAt_head h))),
     mt_ref (n := 61) (b := rule61) (r := none) (by decide +kernel) (by decide +kernel) (.seqFail (mt_lit_none Γ (litAt_head h))),
     mt_ref (n := 59) (b := rule59) (r := none) (by decide +kernel) (by decide +kernel) (.seqFail (mt_lit_none Γ (litAt_head h)))⟩
  have no110 : ∀ {a}, C.S[i]? = some 123 → WsRun C.S (i + 1) a → C.S[a]? ≠ some 64 →
      ∀ Γ, MatchT grammar C.S X (.ref 110) i Γ none := by
    intro a h1 h2 h3 Γ
    refine mt_ref (n := 110) (b := rule110) (r := none) (by decide +kernel) (by decide +kernel) ?_
    have h := MatchT.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr h1)) (.seqOk (mt_ws Γ h2)
      (.seqFail (e₁ := .lit [64, 97, 116, 116, 97, 99, 104] false) (e₂ := .seq (.ref 1) (.seq (.ext .expression) (.seq (.ref 0) (.lit [125] false)))) (mt_lit_none Γ (litAt_head h3))))
    exact h
  cases h with
  | attach h =>
    have h0 : C.S[i]? ≠ some 47 := by simp [h.opened]
    exact item (fun Γ => .choiceNext (no57 h0 Γ) (.choiceOk (mt_attach Γ h))) _ fun hk => by rw [attrItem_eq]; rfl
  | @spread a b e h1 h2 h3 h4 h5 h6 hj =>
    subst hj
    have h0 : C.S[i]? ≠ some 47 := by simp [h1]
    have ha : C.S[a]? ≠ some 64 := by simp [(Pkg09ControlFlow01.litAt_cons.mp h3).1]
    have hx : ∀ Γ, MatchT grammar C.S X (.ext .expression) (a + 3) Γ (some (b, Γ, [.ext .expression (a + 3) b])) := fun Γ => by
      simpa [h4] using MatchT.ext (g := grammar) (S := C.S) (X := X) (x := .expression) (i := a + 3) (Γ := Γ)
    have h61 : ∀ Γ, MatchT grammar C.S X (.ref 61) i Γ (some (e + 1, Γ, [.node 61 i (e + 1) [.ext .expression (a + 3) b]])) := fun Γ => by
      have := mt_ref (n := 61) (b := rule61) (by decide +kernel) (by decide +kernel)
        (.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr h1)) (.seqOk (mt_ws Γ h2) (.seqOk (mt_lit_some Γ h3)
          (.seqOk (hx Γ) (.seqOk (mt_ws Γ h5) (mt_lit_some Γ (litAt_one.mpr h6)))))))
      simpa using this
    exact item (fun Γ => .choiceNext (no57 h0 Γ) (.choiceNext (no110 h1 h2 ha Γ) (.choiceOk (h61 Γ)))) _
      fun hk => by rw [attrItem_eq]; rfl
  | @shorthand a b e h1 h2 h3 h4 h5 hj =>
    subst hj
    have h0 : C.S[i]? ≠ some 47 := by simp [h1]
    obtain ⟨f1, f2⟩ := ident_first hU h3
    obtain ⟨us, h3⟩ := ident_ok h3
    have h61 : ∀ Γ, MatchT grammar C.S X (.ref 61) i Γ none := fun Γ => by
      refine mt_ref (n := 61) (b := rule61) (r := none) (by decide +kernel) (by decide +kernel) ?_
      have h := MatchT.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr h1)) (.seqOk (mt_ws Γ h2)
        (.seqFail (e₁ := .lit [46, 46, 46] false) (e₂ := .seq (.ext .expression) (.seq (.ref 0) (.lit [125] false))) (mt_lit_none Γ (litAt_head f2))))
      exact h
    have h59 : ∀ Γ, MatchT grammar C.S X (.ref 58) i Γ (some (e + 1, Γ, [.node 58 i (e + 1) [.node 59 i (e + 1) [.node 2 a b us]]])) := fun Γ => by
      have h := mt_ref (n := 59) (b := rule59) (by decide +kernel) (by decide +kernel)
        (.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr h1)) (.seqOk (mt_ws Γ h2) (.seqOk (h3 Γ)
          (.seqOk (mt_ws Γ h4) (mt_lit_some Γ (litAt_one.mpr h5))))))
      have := mt_ref (n := 58) (b := rule58) (by decide +kernel) (by decide +kernel) (.choiceOk h)
      simpa using this
    have hd := nodir h1 (by decide)
    exact item (fun Γ => .choiceNext (no57 h0 Γ) (.choiceNext (no110 h1 h2 f1 Γ) (.choiceNext (h61 Γ)
      (.choiceNext (no94 hd (Nat.le_of_lt (lt_size h1)) Γ) (h59 Γ))))) _ fun hk => by rw [attrItem_eq]; rfl
  | directive _ _ _ _ h => exact h
  | @plain n w v h1 h2 h3 h4 h5 h6 =>
    obtain ⟨c, hc, hn⟩ := name_first h3 h4
    have h0 : C.S[i]? ≠ some 47 := by rw [hc]; intro h; cases h; exact hn.2.1 rfl
    have hs := Nat.le_of_lt (lt_size hc)
    have hws : w ≤ C.S.size := by
      have hns : n ≤ C.S.size := by
        obtain ⟨d, hd, -⟩ := h4.2.1 (n - 1) (by omega) (by omega)
        have := lt_size hd; omega
      rcases Nat.lt_or_ge n w with h | h
      · obtain ⟨d, hd, -⟩ := h5.2.1 (w - 1) (by omega) (by omega)
        have := lt_size hd; omega
      · omega
    have attr : ∀ {vs}, (∀ Γ, MatchT grammar C.S X tailExpr w Γ (some (j, Γ, vs))) →
        ∀ Γ, MatchT grammar C.S X rule56 i Γ (some (j, Γ, [.node 58 i j (.node 60 i n [] :: vs)])) := by
      intro vs hv Γ
      obtain ⟨n1, n2, n3⟩ := nobrace h2 Γ
      have hname := mt_name (X := X) Γ h4
      rw [ite_eq_left h3] at hname
      have hnot : MatchT grammar C.S X (.not (.lit [123] false)) i Γ (some (i, Γ, [])) := by
        simpa using MatchT.not (mt_lit_none (X := X) Γ (litAt_head h2))
      have := mt_ref (n := 58) (b := rule58) (by decide +kernel) (by decide +kernel)
        (.choiceNext n3 (.seqOk hnot (.seqOk hname (.seqOk (mt_ws Γ h5) (hv Γ)))))
      exact .choiceNext (no57 h0 Γ) (.choiceNext n1 (.choiceNext n2 (.choiceNext (no94 h1 hs Γ) (by simpa using this))))
    rcases tail_ok hX h6 hws with ⟨u, cs, h7, h8⟩ | ⟨h7, rfl⟩
    · refine item (attr h7) _ fun hk => ?_
      rw [attrItem_eq]
      have hkv := child_ok (child_ok hk (List.mem_singleton.mpr rfl))
        (c := .node NT.AttributeValue u j cs) (by simp)
      rw [← h8 hkv, attributeFor, attrStop_value (attrValue_not_boolean hkv)]; rfl
    · exact item (attr h7) _ fun hk => by rw [attrItem_eq]; rfl

/-- **The items of a start tag, by their text** (sec-attributes-syntax): `item_inv` and `item_ok` together. -/
theorem item_iff (hX : ExtSound External.mayBeEmpty C.S X) (hU : Letters C.S X) {i j : Nat} {d : AttrItem} :
    ItemAt C X i j d ↔ ItemText C X i j d := by
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    rcases item_inv hX (h1 []) h2 with ⟨-, h⟩ | ⟨d', h, h'⟩
    · rw [h3] at h; cases h
    · rw [h3] at h'; cases h'; exact h
  · exact item_ok hX hU

/-- A position begins at most one item (sec-attributes-syntax). -/
theorem ItemText.unique (hX : ExtSound External.mayBeEmpty C.S X) (hU : Letters C.S X) {i j j' : Nat} {d d' : AttrItem}
    (h : ItemText C X i j d) (h' : ItemText C X i j' d') : j = j' ∧ d = d' :=
  (item_ok hX hU h).unique (item_ok hX hU h')

/-- An item does not begin with white space, `/` or `>`. -/
theorem ItemText.first {i j : Nat} {d : AttrItem} (h : ItemText C X i j d) :
    ∃ c, C.S[i]? = some c ∧ (c = 123 ∨ NameChar c) := by
  cases h with
  | attach h => exact ⟨_, h.opened, .inl rfl⟩
  | spread h => exact ⟨_, h, .inl rfl⟩
  | shorthand h => exact ⟨_, h, .inl rfl⟩
  | @directive p d _ hp h =>
    have h0 : 0 < p.1.length := by
      have : dirTable.all (fun p => 0 < p.1.length) = true := by decide +kernel
      simpa using List.all_eq_true.mp this p hp
    obtain ⟨c, hc, hn⟩ := prefix_run hp h i (Nat.le_refl _) (by omega)
    exact ⟨c, hc, .inr hn⟩
  | plain _ _ h3 h4 => obtain ⟨c, hc, hn⟩ := name_first h3 h4; exact ⟨c, hc, .inr hn⟩

/-! ## Start tags -/

/-- The `>` or `/>` that ends a start tag is at `m` (sec-elements-syntax). -/
def TagEnd (S : Array Nat) (m : Nat) : Prop := S[m]? = some 62 ∨ (S[m]? = some 47 ∧ S[m + 1]? = some 62)

/-- **The items `ds` of the start tag whose name ends at `p`, up to the `>` or `/>` at `m`**
    (sec-attributes-syntax): comments and items, one after the other, with any white space, also none,
    between them. A comment is not an item (attr.syntax.comments). -/
inductive TagItems (C : Ctx) (X : Ext) (m : Nat) : Nat → List AttrItem → Prop
  | done {p} : WsRun C.S p m → TagEnd C.S m → TagItems C X m p []
  | comment {p i j ds} : WsRun C.S p i → CommentText C.S i j → TagItems C X m j ds → TagItems C X m p ds
  | item {p i j d ds} : WsRun C.S p i → ItemText C X i j d → TagItems C X m j ds → TagItems C X m p (d :: ds)

/-- What the construction gives for a node, with the proof that it is complete decided. -/
def itemD (C : Ctx) (t : PNode) : Option AttrItem := if h : Ok t then attrItem C t h else none

theorem startTag_eq {its : Forest} {p m : Nat} (hl : ∀ t ∈ its, ([.nt NT.StartTagItem] : List Label).contains t.label = true)
    (ho : Ok (.node NT.StartTag p m its)) : startTag C (.node NT.StartTag p m its) ho = its.filterMap (itemD C) := by
  have h1 : startTag C (.node NT.StartTag p m its) ho =
      ((picks [.nt NT.StartTagItem] its).map (·.1)).filterMap (itemD C) := by
    rw [List.filterMap_map]
    unfold startTag
    refine congrArg (fun f => List.filterMap f _) (funext fun c => ?_)
    exact (dite_eq_left (child_ok ho c.2.1)).symm
  rw [h1, picks_val, List.filter_eq_self.mpr hl]

theorem no_item (hX : ExtSound External.mayBeEmpty C.S X) {m : Nat} (h : TagEnd C.S m) (Γ : Env) :
    MatchT grammar C.S X (.ref NT.StartTagItem) m Γ none := by
  have hs : m ≤ C.S.size := by rcases h with h | h; exact Nat.le_of_lt (lt_size h); exact Nat.le_of_lt (lt_size h.1)
  obtain ⟨r, hr⟩ := ref_total hX (n := NT.StartTagItem) (b := rule56) (by decide +kernel) hs Γ
  cases r with
  | none => exact hr
  | some p =>
    exfalso
    obtain ⟨p1, p2, p3⟩ := p
    obtain ⟨rfl, us, rfl⟩ := item_ok_label hr
    rcases item_inv hX hr (completeL_mem (MatchT.complete reqs_sound hr rfl) _ (List.mem_singleton.mpr rfl)) with ⟨h1, -⟩ | ⟨d, h1, -⟩
    · rcases h with h | ⟨h, h'⟩
      · rw [h1.first] at h; cases h
      · cases h1 with
        | line _ h => rw [h'] at h; cases h
        | block _ h => rw [h'] at h; cases h
        | unterminated _ h => rw [h'] at h; cases h
    · obtain ⟨c, hc, hn⟩ := h1.first
      rcases h with h | ⟨h, -⟩ <;> rw [h] at hc <;> cases hc
      · rcases hn with h | h
        · cases h
        · exact h.2.2.1 rfl
      · rcases hn with h | h
        · cases h
        · exact h.2.1 rfl

/-- **The attributes of every start tag are the items of its text** (sec-attributes-syntax). -/
theorem startTag_inv (hX : ExtSound External.mayBeEmpty C.S X) {p m : Nat} {Γ Γ' : Env} {its : Forest}
    (h : MatchT grammar C.S X (.ref NT.StartTag) p Γ (some (m, Γ', [.node NT.StartTag p m its]))) (he : TagEnd C.S m)
    (hk : Ok (.node NT.StartTag p m its)) : TagItems C X m p (startTag C (.node NT.StartTag p m its) hk) := by
  obtain ⟨-, _, _, ht, h⟩ := ref_vis (n := NT.StartTag) (b := rule55) (by decide +kernel) (by decide +kernel) h
  cases ht
  obtain ⟨q, Γ₁, _, _, h1, h2, ht⟩ := inv_seq_some h
  obtain ⟨hw, rfl, rfl⟩ := ws_inv h2
  rw [List.append_nil] at ht; subst ht
  have key : ∀ {e p Γ r}, MatchT grammar C.S X e p Γ r → e = .star (.seq (.ref 0) (.ref 56)) → ∀ {Δ its}, r = some (q, Δ, its) →
      (∀ t ∈ its, Ok t) → (∀ t ∈ its, ([.nt NT.StartTagItem] : List Label).contains t.label = true) ∧
        TagItems C X m p (its.filterMap (itemD C)) := by
    intro e p Γ r h
    induction h with
    | starDone => intro _ Δ its hr _; cases hr; exact ⟨by simp, .done hw he⟩
    | @starStep _ i Γ k Γ₂ us r' h _ _ ih =>
      intro he Δ its hr hk
      cases he
      cases r' with
      | none => cases hr
      | some z =>
        obtain ⟨z1, z2, z3⟩ := z
        cases hr
        obtain ⟨_, _, _, _, h3, h4, rfl⟩ := inv_seq_some h
        obtain ⟨g1, rfl, rfl⟩ := ws_inv h3
        obtain ⟨rfl, us, rfl⟩ := item_ok_label h4
        obtain ⟨g2, g3⟩ := ih rfl rfl fun t ht => hk t (by simp [ht])
        refine ⟨?_, ?_⟩
        · intro t ht
          simp only [List.nil_append, List.cons_append, List.mem_cons] at ht
          rcases ht with rfl | ht
          · rfl
          · exact g2 t ht
        · have hk1 := hk _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
          have hd : itemD C (.node NT.StartTagItem _ k us) = attrItem C _ hk1 := dite_eq_left hk1
          simp only [List.nil_append, List.cons_append, List.filterMap_cons]
          rcases item_inv hX h4 hk1 with ⟨g4, g5⟩ | ⟨d, g4, g5⟩
          · rw [hd, g5]; exact .comment g1 g4 g3
          · rw [hd, g5]; exact .item g1 g4 g3
    | _ => intro he; cases he
  obtain ⟨h3, h4⟩ := key h1 rfl rfl fun t ht => child_ok hk ht
  rw [startTag_eq h3]; exact h4

/-- The repetition of items reads a text of `TagItems`, and gives its items. -/
theorem tagItems_match (hX : ExtSound External.mayBeEmpty C.S X) (hU : Letters C.S X) {p m : Nat} {ds : List AttrItem}
    (h : TagItems C X m p ds) : ∃ q its, (∀ Γ, MatchT grammar C.S X (.star (.seq (.ref 0) (.ref 56))) p Γ (some (q, Γ, its))) ∧ WsRun C.S q m ∧
      (∀ t ∈ its, ([.nt NT.StartTagItem] : List Label).contains t.label = true) ∧ its.filterMap (itemD C) = ds := by
    induction h with
    | @done p hw he =>
      exact ⟨p, [], fun Γ => .starDone (by simpa using MatchT.seqOk (mt_ws Γ hw) (no_item hX he Γ)), hw, by simp, rfl⟩
    | @comment p i j ds hw hc _ ih =>
      obtain ⟨q, its, h1, h2, h3, h4⟩ := ih
      obtain ⟨us, hc'⟩ := comment_ok hX hc
      have h5 : ∀ Γ, MatchT grammar C.S X (.ref 56) i Γ (some (j, Γ, [.node 56 i j [.node 57 i j us]])) := fun Γ => by
        have := mt_ref (n := 56) (b := rule56) (by decide +kernel) (by decide +kernel) (.choiceOk (hc' Γ))
        simpa using this
      refine ⟨q, .node 56 i j [.node 57 i j us] :: its, fun Γ => ?_, h2, ?_, ?_⟩
      · simpa using MatchT.starStep (.seqOk (mt_ws Γ hw) (h5 Γ)) (h1 Γ)
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · rfl
        · exact h3 t ht
      · have hk : Ok (.node 56 i j [.node 57 i j us]) := completeL_mem (MatchT.complete reqs_sound (h5 []) rfl) _ (List.mem_singleton.mpr rfl)
        have : itemD C (.node 56 i j [.node 57 i j us]) = none := by
          unfold itemD; rw [dite_eq_left hk]
          exact (attrItem_eq C hk).trans rfl
        rw [List.filterMap_cons_none this, h4]
    | @item p i j d ds hw hi _ ih =>
      obtain ⟨q, its, h1, h2, h3, h4⟩ := ih
      obtain ⟨t, h5, hk, h6⟩ := item_ok hX hU hi
      obtain ⟨-, us, ht⟩ := item_ok_label (h5 [])
      refine ⟨q, t :: its, fun Γ => ?_, h2, ?_, ?_⟩
      · simpa using MatchT.starStep (.seqOk (mt_ws Γ hw) (h5 Γ)) (h1 Γ)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · cases ht; rfl
        · exact h3 x hx
      · have : itemD C t = some d := by unfold itemD; rw [dite_eq_left hk]; exact h6
        rw [List.filterMap_cons_some this, h4]

/-- **Every text of `TagItems` is the text of a start tag with these attributes**
    (attr.syntax.separator, attr.syntax.comments). -/
theorem startTag_ok (hX : ExtSound External.mayBeEmpty C.S X) (hU : Letters C.S X) {p m : Nat} {ds : List AttrItem}
    (h : TagItems C X m p ds) : ∃ its, (∀ Γ, MatchT grammar C.S X (.ref NT.StartTag) p Γ (some (m, Γ, [.node NT.StartTag p m its]))) ∧
      ∀ hk, startTag C (.node NT.StartTag p m its) hk = ds := by
  obtain ⟨q, its, h1, h2, h3, h4⟩ := tagItems_match hX hU h
  refine ⟨its, fun Γ => ?_, fun hk => (startTag_eq h3 hk).trans h4⟩
  have := mt_ref (n := NT.StartTag) (b := rule55) (by decide +kernel) (by decide +kernel) (.seqOk (h1 Γ) (mt_ws Γ h2))
  simpa using this

end SvelteSyntax.Pkg02Markup04
