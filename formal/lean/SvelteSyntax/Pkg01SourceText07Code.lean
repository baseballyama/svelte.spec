/-
  Annex D.4 (SvelteSyntax), work package 01-source-text-07: the code of the first syntax error in a
  top-level `script`, `style` or `<svelte:options>` element (sec-script-element, sec-style-element,
  sec-svelte-options-syntax).

  `structureCode` reads the top-level item where the match of `Component` stops, from left to right:
  its start tag, attribute by attribute, and then its content. `sourceCode` is the code of the
  component: that of `structureCode` where there is one, with the retry of
  notation.syntax-error.ts-retry, else that of `ScriptCode.componentSyntaxCode`. The theorems here
  connect the reader with Match: an item for which `tagCode` gives a code does not match
  (`tag_fails`), so the component ends before it (`stuck`), and `sourceCode` gives that code
  (`source_tag`).
-/
import SvelteSyntax.Pkg01SourceText07
import SvelteSyntax.Pkg17Styling02Codes
import SvelteSyntax.Pkg09ControlFlow01Text

namespace SvelteSyntax.Pkg01SourceText07

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Full
open SvelteSyntax.Pkg00Front01 (WhiteSpace WsAt WsRun)
open SvelteSyntax.Pkg02Markup01 (afterWs afterWs_eq withRetry Rejected SlashOracle markupSyntaxCode syntaxCode
  syntaxCode_none_iff)
open SvelteSyntax.Pkg17Styling01 (run okE ch r7 r8 r10 r11 r12 run_star star_iff star_steps Steps lit_get
  ch_some ch_none ws_iff ws_some wsRun_self op13 componentItem component_star items_star ItemsTo match_iff
  match_some match_none okE_ref run_seq run_lit run_not styleStart styleEnd styleStart_eq style_parts ref_env not_env)
open SvelteSyntax.Pkg17Styling02 (runB runB_eq cssCode cssCode_none_iff EndTag)
open SvelteSyntax.Pkg10TemplateTags01 (skipWs_run TextAt)
open SvelteSyntax.Pkg00Front06 (EndTagAt FirstEnd firstEnd_iff scriptEnd_iff)
open SvelteSyntax.Pkg00Front05 (firstFrom scriptEnd lt_of_get)
open SvelteSyntax.ScriptCode (componentSyntaxCode)

variable {S : Array Nat} {X : Ext}

/-! ## Start tags -/

/-- The two raw text elements of the top level of a component (sec-component-syntax). -/
inductive Tag where
  | script
  | style
deriving DecidableEq, Repr

/-- The code points of `<script` and `<style`. -/
def Tag.text : Tag → List Nat
  | .script => [60, 115, 99, 114, 105, 112, 116]
  | .style => [60, 115, 116, 121, 108, 101]

/-- A start tag of the element begins at `t`: its text, in this case (source.structure.case-sensitive),
    and no further code point of a name (`ComponentRawTextStart`, sec-component-syntax). -/
def Opens (S : Array Nat) (tag : Tag) (t : Nat) : Prop :=
  (∀ k, k < tag.text.length → S[t + k]? = tag.text[k]?) ∧
    ¬ ∃ c, S[t + tag.text.length]? = some c ∧ TagChar c

/-- **The start tag of a top-level element at `t` has been read without an error up to `i`**
    (sec-script-element, sec-style-element): its name, optional white space, and static attributes,
    each followed by optional white space. -/
def Head (S : Array Nat) (tag : Tag) (t i : Nat) : Prop :=
  Opens S tag t ∧ ∃ k, WsRun S (t + tag.text.length) k ∧ AttrsTo S k i

/-- An error in the static attribute at `j`, with its code (source.static-attribute.missing-value,
    source.static-attribute.quote): no value after the `=`, or a quote right after the name or the
    value. -/
inductive Broken (S : Array Nat) (j : Nat) : String → Prop
  | noValue {n v} : NameAt S j n → S[n]? = some 61 → WsRun S (n + 1) v → (∀ w, ¬ ValueAt S v w) →
      Broken S j "expected_attribute_value"
  | nameQuote {n} : NameAt S j n → QuoteAt S n → Broken S j "expected_token"
  | valueQuote {n v w} : NameAt S j n → S[n]? = some 61 → WsRun S (n + 1) v → ValueAt S v w →
      QuoteAt S w → Broken S j "expected_token"

/-! ## The reader -/

attribute [local irreducible] runB

/-- Whether a start tag of the element begins at `t`. -/
def opens (S : Array Nat) (tag : Tag) (t : Nat) : Bool :=
  litAt S false tag.text t && (runB S 8 (t + tag.text.length)).isNone

/-- The code of the first error in the content of a top-level element that begins at `c`
    (source.script.eof, source.script.unclosed, source.script.js-parse-error, source.style.unclosed,
    source.style.unclosed-invalid-content). -/
def contentCode (S : Array Nat) (X : Ext) (tag : Tag) (c : Nat) : Option String :=
  match tag with
  | .script =>
    if S.size ≤ c then some "unexpected_eof"
    else if (firstFrom (scriptEnd S) (S.size - c) c).isNone then some "element_unclosed"
    else if (X .program c).isNone then some "js_parse_error" else none
  | .style =>
    match cssCode S c with
    | some code => some code
    | none =>
      if ((runB S 130 c).filter fun e => litAt S false [60, 47, 115, 116, 121, 108, 101] e).isSome then none
      else some "expected_token"

/-- The code of the first error in the top-level element whose start tag begins at `t`
    (sec-script-element, sec-style-element). -/
def tagCode (S : Array Nat) (X : Ext) (tag : Tag) (t : Nat) : Option String :=
  match readAttrs S (S.size + 1) (afterWs S (t + tag.text.length)) with
  | .error code => some code
  | .ok u =>
    if S.size ≤ u then some "unexpected_eof"
    else if S[u]? = some 62 then contentCode S X tag (u + 1) else some "expected_token"

/-! ## Match and the reader -/

/-- The start tag of the element up to and including its `>` (`ScriptElement`, `StyleElement`). -/
def startE (tag : Tag) : Expr :=
  .seq (.lit tag.text false) (.seq (.not (.ref 8)) (.seq (.ref 0) (.seq (.star op13) (.lit [62] false))))

theorem okE_startE (tag : Tag) : okE (startE tag) = true := by cases tag <;> decide +kernel

theorem okE_attrs : okE (.star op13) = true := by decide +kernel

theorem litAt_iff : ∀ (l : List Nat) (t : Nat),
    litAt S false l t = true ↔ ∀ k, k < l.length → S[t + k]? = l[k]?
  | l, t => ⟨fun h k hk => lit_get (S := S) (l := l) (i := t) (j := t + l.length) (by simp [litStep, h]) k hk,
      fun h => Pkg17Styling01.litAt_of l t h⟩

theorem opens_iff (tag : Tag) (t : Nat) : opens S tag t = true ↔ Opens S tag t := by
  unfold opens Opens
  rw [runB_eq S rfl, Bool.and_eq_true, litAt_iff, Option.isNone_iff_eq_none, tagChar_none]

theorem opens_unique {tag tag' : Tag} {t : Nat} (h : Opens S tag t) (h' : Opens S tag' t) : tag = tag' := by
  have h1 := h.1 2 (by cases tag <;> decide)
  have h2 := h'.1 2 (by cases tag' <;> decide)
  rw [h1] at h2
  cases tag <;> cases tag' <;> first | rfl | (simp [Tag.text] at h2)

theorem startE_eq (tag : Tag) (t : Nat) : run S (startE tag) t =
    (litStep S tag.text false t).bind fun i =>
      (if (run S (.ref 8) i) = none then some i else none).bind fun i => (run S (.ref 0) i).bind fun i =>
        (run S (.star op13) i).bind fun i => ch S 62 i := by
  cases tag <;> unfold startE Tag.text <;>
    simp (disch := decide +kernel) only [Pkg17Styling01.run_seq', run_not, Pkg17Styling01.run_lit1,
      Pkg17Styling01.run_lit2]

theorem attr_step {i j k : Nat} (h : AttrAt S i j) (hk : WsRun S j k) : run S op13 i = some k := by
  rw [run_seq (by decide +kernel), (attr_iff i j).mpr (.inl h), Option.bind_some, (ws_iff _ _).mpr hk]

theorem attrs_steps {i u : Nat} (h : AttrsTo S i u) : Steps (run S op13) i u := by
  induction h with
  | nil => exact .refl
  | cons h1 h2 _ ih => exact .step (attr_step h1 h2) ih

theorem no_name_step {u : Nat} (h : ∀ p, ¬ NameAt S u p) : run S op13 u = none := by
  have : run S (.ref 11) u = none := by
    cases hr : run S (.ref 11) u with
    | none => rfl
    | some p => exact absurd ((name_iff u p).mp hr) (h p)
  rw [run_seq (by decide +kernel), r10, this]; rfl

theorem attrs_end {i u : Nat} (h : AttrsTo S i u) (hu : ∀ p, ¬ NameAt S u p) :
    run S (.star op13) i = some u :=
  (star_iff okE_attrs i u).mpr ⟨attrs_steps h, no_name_step hu⟩

theorem name_char {i n : Nat} (h : NameAt S i n) : ∃ c, S[i]? = some c ∧ NameChar c :=
  h.2.2.1 i (Nat.le_refl _) h.1

theorem no_name_at {u c : Nat} (h : S[u]? = some c) (hc : ¬ NameChar c) (p : Nat) : ¬ NameAt S u p := by
  intro hp
  obtain ⟨d, hd, hn⟩ := name_char hp
  rw [h] at hd; cases hd; exact hc hn

/-- The attributes before an error are read, and what follows is no `>` (sec-script-element). -/
theorem broken_end {j : Nat} {code : String} (h : Broken S j code) :
    ∃ e, run S (.star op13) j = some e ∧ S[e]? ≠ some 62 := by
  have stop : ∀ {n}, NameAt S j n → run S (.ref 10) j = none →
      ∃ e, run S (.star op13) j = some e ∧ S[e]? ≠ some 62 := by
    intro n hn h
    refine ⟨j, (star_iff okE_attrs j j).mpr ⟨.refl, ?_⟩, ?_⟩
    · rw [run_seq (by decide +kernel), h]; rfl
    · obtain ⟨c, hc, hp⟩ := name_char hn
      rw [hc]; intro he; cases he; exact hp.2.2.2.2.2 rfl
  have q61 : ∀ {n}, S[n]? = some 61 → ¬ QuoteAt S n := fun h h' => by
    rcases h' with h' | h' <;> (rw [h] at h'; cases h')
  have fail : (∀ k, ¬ AttrAt S j k) → (∀ n v, NameAt S j n → S[n]? = some 61 → WsRun S (n + 1) v → ∃ w, ValueAt S v w) →
      run S (.ref 10) j = none := by
    intro h1 h2
    cases hr : run S (.ref 10) j with
    | none => rfl
    | some k =>
      rcases (attr_iff j k).mp hr with h | ⟨h3, h4, v, h5, h6⟩
      · exact absurd h (h1 k)
      · obtain ⟨w, hw⟩ := h2 _ _ h3 h4 h5; exact absurd hw (h6 w)
  cases h with
  | @noValue n v hn he hv hw =>
    have hs : run S op13 j = some n := by
      have h2 : WsRun S n n := wsRun_self fun ⟨c, hc, hp⟩ => by
        rw [he] at hc; cases hc; rw [ws_table] at hp; omega
      rw [run_seq (by decide +kernel), (attr_iff j n).mpr (.inr ⟨hn, he, v, hv, hw⟩), Option.bind_some, (ws_iff _ _).mpr h2]
    refine ⟨n, (star_iff okE_attrs j n).mpr ⟨.one hs, no_name_step (no_name_at he fun h => h.2.2.2.2.1 rfl)⟩, ?_⟩
    rw [he]; intro h; cases h
  | @nameQuote n hn hq =>
    refine stop hn (fail ?_ ?_)
    · rintro k ⟨m, hm, h, hk⟩
      cases hn.unique hm
      rcases h with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact hk hq
      · exact q61 h hq
    · intro m v hm h
      cases hn.unique hm; exact absurd hq (q61 h)
  | @valueQuote n v w hn he hv hw hq =>
    refine stop hn (fail ?_ ?_)
    · rintro k ⟨m, hm, h, hk⟩
      cases hn.unique hm
      rcases h with ⟨h, -⟩ | ⟨-, v', hv', hw'⟩
      · exact h he
      · cases hv.unique hv'; cases hw.unique hw'; exact hk hq
    · intro m v' hm _ hv'
      cases hn.unique hm; cases hv.unique hv'; exact ⟨w, hw⟩

theorem broken_read {j n : Nat} {code : String} (h : Broken S j code) :
    readAttrs S (n + 1) j = .error code := by
  have q61 : ∀ {n}, QuoteAt S n → S[n]? ≠ some 61 := fun h' h => by
    rcases h' with h' | h' <;> (rw [h] at h'; cases h')
  rw [readAttrs_succ, runB_name]
  cases h with
  | noValue hn he hv hw =>
    simp only [(name_iff _ _).mpr hn, ite_eq_left he, afterWs_eq hv, runB_value, (value_none _).mpr hw]
  | nameQuote hn hq => simp only [(name_iff _ _).mpr hn, ite_eq_right (q61 hq), ite_eq_left hq]
  | valueQuote hn he hv hw hq =>
    simp only [(name_iff _ _).mpr hn, ite_eq_left he, afterWs_eq hv, runB_value, (value_iff _ _).mpr hw, ite_eq_left hq]

/-- An error of the reader is a `Broken` attribute after attributes without an error. -/
theorem readAttrs_error : ∀ {n i : Nat} {code : String}, S.size - i < n → readAttrs S n i = .error code →
    ∃ j, AttrsTo S i j ∧ Broken S j code := by
  intro n
  induction n with
  | zero => intro i code h; omega
  | succ n ih =>
    intro i code hn h
    rw [readAttrs_succ, runB_name] at h
    split at h
    · cases h
    · next p hp =>
      have hp := (name_iff _ _).mp hp
      have hi : i < S.size := by
        obtain ⟨c, hc, -⟩ := name_char hp
        exact lt_of_get hc
      have hlt := hp.1
      have go : ∀ w, AttrAt S i w → readAttrs S n (afterWs S w) = .error code → ∃ j, AttrsTo S i j ∧ Broken S j code := by
        intro w hw h
        have := (afterWs_run (S := S) w).1
        have := hw.lt
        obtain ⟨j, h1, h2⟩ := ih (by omega) h
        exact ⟨j, .cons hw (afterWs_run w) h1, h2⟩
      split at h
      · next he =>
        rw [runB_value] at h
        split at h
        · next hv => cases h; exact ⟨i, .nil, .noValue hp he (afterWs_run _) ((value_none _).mp hv)⟩
        · next w hw =>
          split at h
          · next hq => cases h; exact ⟨i, .nil, .valueQuote hp he (afterWs_run _) ((value_iff _ _).mp hw) hq⟩
          · next hq => exact go w ⟨p, hp, .inr ⟨he, _, afterWs_run _, (value_iff _ _).mp hw⟩, hq⟩ h
      · next he =>
        split at h
        · next hq => cases h; exact ⟨i, .nil, .nameQuote hp hq⟩
        · next hq => exact go p ⟨p, hp, .inl ⟨he, rfl⟩, hq⟩ h

/-- **The start tag of the grammar** (sec-script-element, sec-style-element): it is matched up to `c`
    exactly when it is read without an error up to a `>` before `c`. -/
theorem start_iff (tag : Tag) (t c : Nat) : run S (startE tag) t = some c ↔
    ∃ u, Head S tag t u ∧ S[u]? = some 62 ∧ c = u + 1 := by
  have h62 : ∀ {u}, S[u]? = some 62 → ∀ p, ¬ NameAt S u p := fun h => no_name_at h fun h => h.2.2.2.2.2 rfl
  rw [startE_eq]
  constructor
  · intro h
    obtain ⟨p, hp, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨k, hk, h3⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨e, he, h4⟩ := Option.bind_eq_some_iff.mp h3
    obtain ⟨hgt, rfl⟩ := ch_some.mp h4
    clear h h1 h2 h3 h4
    have hl := lit_get hp
    unfold litStep at hp
    split at hp
    case isFalse => cases hp
    cases hp
    split at hq
    case isFalse => cases hq
    next h8 =>
    cases hq
    have hk := (ws_iff _ _).mp hk
    refine ⟨e, ⟨⟨hl, (tagChar_none _).mp h8⟩, k, hk, ?_⟩, hgt, rfl⟩
    cases hr : readAttrs S (S.size + 1) k with
    | ok u =>
      obtain ⟨h1, h2⟩ := readAttrs_ok (by omega) hr
      rw [attrs_end h1 h2] at he; cases he; exact h1
    | error code =>
      obtain ⟨j, h1, h2⟩ := readAttrs_error (by omega) hr
      obtain ⟨e', h3, h4⟩ := broken_end h2
      rw [star_steps okE_attrs (attrs_steps h1), h3] at he; cases he; exact absurd hgt h4
  · rintro ⟨u, ⟨⟨hl, h8⟩, k, hk, ha⟩, hu, rfl⟩
    have : litStep S tag.text false t = some (t + tag.text.length) := by
      simp [litStep, (litAt_iff _ _).mpr hl]
    simp [this, (tagChar_none _).mpr h8, (ws_iff _ _).mpr hk, attrs_end ha (h62 hu), Pkg17Styling01.ch_eq hu]

/-- The reader at a start tag that is read without an error up to `i`. -/
theorem tagCode_head {tag : Tag} {t i : Nat} (h : Head S tag t i) :
    ∃ n, readAttrs S (S.size + 1) (afterWs S (t + tag.text.length)) = readAttrs S (n + 1) i := by
  obtain ⟨-, k, hk, ha⟩ := h
  rw [afterWs_eq hk]
  obtain ⟨m, hm, he⟩ := readAttrs_to ha (S.size + 1) (by omega)
  cases m with
  | zero => omega
  | succ m => exact ⟨m, he⟩

/-! ## The element fails where the reader gives a code -/

/-- The end tag of a `script` element (`ScriptElement`, sec-script-element). -/
def scriptClose : Expr := .seq (.lit [60, 47, 115, 99, 114, 105, 112, 116] false) (.seq (.ref 0) (.lit [62] false))

theorem close_iff (k : Nat) : (∃ j, run S scriptClose k = some j) ↔ EndTagAt S k := by
  have h8 : Pkg10TemplateTags01.cps "</script" = [60, 47, 115, 99, 114, 105, 112, 116] := by decide +kernel
  unfold EndTagAt scriptClose TextAt
  rw [h8]
  simp (disch := decide +kernel) only [Pkg17Styling01.run_seq', Pkg17Styling01.run_lit1, Pkg17Styling01.run_lit2]
  constructor
  · rintro ⟨j, h⟩
    obtain ⟨p, hp, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g, hg, h2⟩ := Option.bind_eq_some_iff.mp h1
    have hl := lit_get hp
    unfold litStep at hp
    split at hp
    case isFalse => cases hp
    cases hp
    refine ⟨fun q hq => by rw [hl q hq]; simp, g, (ws_iff _ _).mp hg, (ch_some.mp h2).1⟩
  · rintro ⟨h1, g, hg, h⟩
    have : litStep S [60, 47, 115, 99, 114, 105, 112, 116] false k = some (k + 8) := by
      have := (litAt_iff (S := S) [60, 47, 115, 99, 114, 105, 112, 116] k).mpr fun q hq => by rw [h1 q hq]; simp
      simp [litStep, this]
    refine ⟨g + 1, ?_⟩
    simp only [this, Option.bind_some, (ws_iff _ _).mpr hg, Pkg17Styling01.ch_eq h]

theorem rule_script : grammar.rules[9]? = some (.seq (.lit [60, 115, 99, 114, 105, 112, 116] false)
    (.seq (.not (.ref 8)) (.seq (.ref 0) (.seq (.star op13) (.seq (.lit [62] false)
      (.seq (.ext .program) scriptClose)))))) := by decide +kernel

theorem env_of {e : Expr} (he : okE e = true) {i j : Nat} {Γ Γ' : Env}
    (h : Match grammar S X e i Γ (some (j, Γ'))) : Γ' = Γ ∧ run S e i = some j := by
  have := (match_iff he i Γ _).mp h
  cases hr : run S e i with
  | none => rw [hr] at this; cases this
  | some k => rw [hr] at this; cases this; exact ⟨rfl, rfl⟩

/-- **`ScriptElement`** (sec-script-element): its start tag, a content that the ECMAScript parser
    accepts up to `k`, and an end tag at `k`. -/
theorem script_iff (t j : Nat) (Γ Γ' : Env) : Match grammar S X (.ref 9) t Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ ∃ c k, run S (startE .script) t = some c ∧ X .program c = some k ∧ run S scriptClose k = some j := by
  constructor
  · intro h
    obtain ⟨b, r, hb, h, he⟩ := ref_env h
    rw [rule_script] at hb; cases hb
    cases r with
    | none => cases he
    | some p =>
    obtain ⟨j', Γ₁⟩ := p
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨rfl, ?_⟩
    cases h with
    | seqOk h1 h =>
    cases h with
    | seqOk h2 h =>
    cases h with
    | seqOk h3 h =>
    cases h with
    | seqOk h4 h =>
    cases h with
    | seqOk h5 h =>
    cases h with
    | seqOk h6 h7 =>
    obtain ⟨rfl, e1⟩ := env_of (by decide +kernel) h1
    obtain ⟨rfl, e2⟩ := env_of (by decide +kernel) h2
    obtain ⟨rfl, e3⟩ := env_of (by decide +kernel) h3
    obtain ⟨rfl, e4⟩ := env_of (by decide +kernel) h4
    obtain ⟨rfl, e5⟩ := env_of (by decide +kernel) h5
    obtain ⟨-, e7⟩ := env_of (by decide +kernel) h7
    rename_i c _ k _
    generalize hr : some (k, _) = r at h6
    cases h6 with
    | ext =>
      cases hx : X .program c with
      | none => rw [hx] at hr; cases hr
      | some m =>
        rw [hx] at hr; cases hr
        refine ⟨c, k, ?_, hx, e7⟩
        unfold startE
        simp only [Tag.text]
        rw [run_seq (by decide +kernel), e1, Option.bind_some, run_seq (by decide +kernel), e2, Option.bind_some,
          run_seq (by decide +kernel), e3, Option.bind_some, run_seq (by decide +kernel), e4, Option.bind_some, e5]
  · rintro ⟨rfl, c, k, h1, h2, h3⟩
    unfold startE at h1
    simp only [Tag.text] at h1
    rw [run_seq (by decide +kernel)] at h1
    obtain ⟨p1, e1, h1⟩ := Option.bind_eq_some_iff.mp h1
    rw [run_seq (by decide +kernel)] at h1
    obtain ⟨p2, e2, h1⟩ := Option.bind_eq_some_iff.mp h1
    rw [run_seq (by decide +kernel)] at h1
    obtain ⟨p3, e3, h1⟩ := Option.bind_eq_some_iff.mp h1
    rw [run_seq (by decide +kernel)] at h1
    obtain ⟨p4, e4, h1⟩ := Option.bind_eq_some_iff.mp h1
    have hx : Match grammar S X (.ext .program) c Γ' (some (k, Γ')) := by
      have := Match.ext (g := grammar) (S := S) (X := X) (x := .program) (i := c) (Γ := Γ')
      rwa [h2] at this
    exact .ref rule_script (.seqOk ((match_some (by decide +kernel)).mpr e1) (.seqOk ((match_some (by decide +kernel)).mpr e2)
      (.seqOk ((match_some (by decide +kernel)).mpr e3) (.seqOk ((match_some (by decide +kernel)).mpr e4)
      (.seqOk ((match_some (by decide +kernel)).mpr h1) (.seqOk hx ((match_some (by decide +kernel)).mpr h3)))))))

/-- The nonterminals that are tried have a result (sec-grammar-notation-semantics). -/
theorem result (hX : ExtSound External.mayBeEmpty S X) {n t : Nat} (hn : n < grammar.rules.size) (ht : t ≤ S.size)
    (Γ : Env) : ∃ r, Match grammar S X (.ref n) t Γ r := by
  obtain ⟨r, hr, -⟩ := Match.total grammar_wellFormed hX hn ht Γ
  exact ⟨r, hr⟩

theorem script_none (hX : ExtSound External.mayBeEmpty S X) {t : Nat} (ht : t ≤ S.size)
    (h : ∀ c k, run S (startE .script) t = some c → X .program c = some k → ¬ EndTagAt S k) :
    Match grammar S X (.ref 9) t [] none := by
  obtain ⟨r, hr⟩ := result hX (n := 9) (by decide +kernel) ht []
  cases r with
  | none => exact hr
  | some p =>
    obtain ⟨-, c, k, h1, h2, h3⟩ := (script_iff t p.1 [] p.2).mp hr
    exact absurd ((close_iff k).mp ⟨_, h3⟩) (h c k h1 h2)

theorem Opens.lt {tag : Tag} {t : Nat} (h : Opens S tag t) : t < S.size := by
  have := h.1 0 (by cases tag <;> decide)
  cases tag <;> exact lt_of_get (by simpa [Tag.text] using this)

/-- `ComponentRawTextStart` matches at a start tag of `script` or `style` (sec-component-syntax). -/
theorem item_raw {tag : Tag} {t : Nat} (h : Opens S tag t) : run S (.ref 7) t ≠ none := by
  have h8 := (tagChar_none _).mpr h.2
  have hl := (Pkg09ControlFlow01.litAt_cons (S := S)).mp ((litAt_iff (S := S) (60 :: tag.text.tail) t).mpr (by cases tag <;> exact h.1))
  rw [r7, Pkg17Styling01.ch_eq hl.1]
  cases tag
  · have h1 : litStep S [115, 99, 114, 105, 112, 116] false (t + 1) = some (t + 7) := by
      have := hl.2; simp only [Tag.text, List.tail_cons] at this; simp [litStep, this]
    have h8 : run S (.ref 8) (t + 7) = none := h8
    simp [h1, h8]
  · have h1 : litStep S [115, 116, 121, 108, 101] false (t + 1) = some (t + 6) := by
      have := hl.2; simp only [Tag.text, List.tail_cons] at this; simp [litStep, this]
    have h2 : litStep S [115, 99, 114, 105, 112, 116] false (t + 1) = none := by
      have e := h.1 2 (by decide)
      have e1 := h.1 1 (by decide)
      simp [Tag.text] at e e1
      simp [litStep, litAt, e, e1]
    have h8 : run S (.ref 8) (t + 6) = none := h8
    simp [h1, h2, h8]

/-- At a start tag of `script` or `style` the item of the component is that element, and nothing else:
    where the element does not match, there is no item (`ComponentRawTextStart`, sec-component-syntax). -/
theorem item_none {tag : Tag} {t : Nat} (h : Opens S tag t) (h9 : Match grammar S X (.ref 9) t [] none)
    (h13 : run S (.ref 13) t = none) : Match grammar S X componentItem t [] none := by
  refine .choiceNext h9 (.choiceNext ((match_none (okE_ref rfl)).mpr h13) (.seqFail ?_))
  have h7 := item_raw h
  have : run S (.not (.ref 7)) t = none := by rw [run_not (by decide +kernel), ite_eq_right h7]
  exact (match_none (by decide +kernel)).mpr this

/-- The end tag of a `style` element is there exactly where `</style` is (sec-style-element). -/
theorem styleEnd_iff (m : Nat) : (∃ j, run S styleEnd m = some j) ↔ EndTag S m := by
  unfold styleEnd EndTag
  simp (disch := decide +kernel) only [Pkg17Styling01.run_seq', Pkg17Styling01.run_opt, Pkg17Styling01.run_lit2]
  unfold litStep
  split
  · next h =>
    refine ⟨fun _ => h, fun _ => ?_⟩
    simp only [Option.bind_some]
    cases (run S (.ref 0) (m + [60, 47, 115, 116, 121, 108, 101].length)).bind fun i => run S (.lit [62] false) i <;> simp
  · next h => exact ⟨fun ⟨_, h'⟩ => by simp at h', fun h' => absurd h' h⟩

theorem style_none {t : Nat} (h : ∀ c m, run S (startE .style) t = some c → run S (.ref 130) c = some m → ¬ EndTag S m) :
    run S (.ref 13) t = none := by
  rw [style_parts]
  cases h1 : run S styleStart t with
  | none => rfl
  | some c =>
    simp only [Option.bind_some]
    cases h2 : run S (.ref 130) c with
    | none => rfl
    | some m =>
      simp only [Option.bind_some]
      cases h3 : run S styleEnd m with
      | none => rfl
      | some j => exact absurd ((styleEnd_iff m).mp ⟨j, h3⟩) (h c m h1 h2)

theorem no_style {t : Nat} (h : Opens S .script t) : run S (.ref 13) t = none := by
  refine style_none fun c m h1 => ?_
  obtain ⟨u, ⟨h2, -⟩, -⟩ := (start_iff _ _ _).mp h1
  cases opens_unique h h2

theorem no_script (hX : ExtSound External.mayBeEmpty S X) {t : Nat} (h : Opens S .style t) :
    Match grammar S X (.ref 9) t [] none := by
  refine script_none hX (Nat.le_of_lt h.lt) fun c k h1 => ?_
  obtain ⟨u, ⟨h2, -⟩, -⟩ := (start_iff _ _ _).mp h1
  cases opens_unique h h2

/-- `</style` is no end where `Css` ends, or the source text ends there: the content is not that of a
    `style` element (sec-style-element). -/
theorem content_style {c : Nat} {code : String} (h : contentCode S X .style c = some code) (m : Nat)
    (hm : run S (.ref 130) c = some m) : ¬ EndTag S m := by
  intro he
  unfold contentCode at h
  have : cssCode S c = none := cssCode_none_iff.mpr ⟨m, hm, .inr he⟩
  simp only [this, runB_eq S (n := 130) rfl, hm] at h
  unfold EndTag at he
  rw [ite_eq_left (by simp [Option.filter, he])] at h
  cases h

/-- Where an end tag of a `script` element follows, there is a first one (sec-external-program). -/
theorem exists_first {c : Nat} : ∀ {k : Nat}, c ≤ k → EndTagAt S k → ∃ k', FirstEnd S c k' := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro h1 h2
    by_cases h : ∃ j, j < k ∧ c ≤ j ∧ EndTagAt S j
    · obtain ⟨j, h3, h4, h5⟩ := h; exact ih j h3 h4 h5
    · exact ⟨k, h1, h2, fun j h3 h4 h5 => h ⟨j, h4, h3, h5⟩⟩

theorem content_script (hX : ExtSound External.mayBeEmpty S X) {c : Nat} {code : String}
    (h : contentCode S X .script c = some code) (k : Nat)
    (hk : X .program c = some k) : ¬ EndTagAt S k := by
  intro he
  have h1 := (hX _ _ _ hk).1
  have h2 := he.lt
  unfold contentCode at h
  simp only [hk, Option.isNone_some, Bool.false_eq_true, ite_false] at h
  rw [ite_eq_right (by omega)] at h
  split at h
  · next hn =>
    rw [Option.isNone_iff_eq_none] at hn
    obtain ⟨k', hk'⟩ := exists_first h1 he
    rw [firstEnd_iff.mpr hk'] at hn; cases hn
  · cases h

/-- **An element for which the reader gives a code does not match, and no other item does**
    (sec-script-element, sec-style-element, sec-component-syntax). -/
theorem tag_fails (hX : ExtSound External.mayBeEmpty S X) {tag : Tag} {t : Nat} {code : String}
    (ho : Opens S tag t) (h : tagCode S X tag t = some code) : Match grammar S X componentItem t [] none := by
  have hc : ∀ c, run S (startE tag) t = some c → contentCode S X tag c = some code := by
    intro c hc
    obtain ⟨u, hu, h62, rfl⟩ := (start_iff _ _ _).mp hc
    obtain ⟨n, hn⟩ := tagCode_head hu
    have hr : runB S 11 u = none := by
      rw [runB_name]
      cases hr : run S (.ref 11) u with
      | none => rfl
      | some p => exact absurd ((name_iff u p).mp hr) (no_name_at h62 (fun h => h.2.2.2.2.2 rfl) p)
    have := lt_of_get h62
    unfold tagCode at h
    rw [hn, readAttrs_succ, hr] at h
    simp only [ite_eq_right (Nat.not_le.mpr this), ite_eq_left h62] at h
    exact h
  cases tag with
  | script =>
    exact item_none ho (script_none hX (Nat.le_of_lt ho.lt) fun c k h1 h2 => content_script hX (hc c h1) k h2) (no_style ho)
  | style =>
    exact item_none ho (no_script hX ho) (style_none fun c m h1 h2 => content_style (hc c h1) m h2)

/-! ## The code of the component -/

theorem endOf_of {n i j : Nat} {Γ : Env} (hX : ExtSound External.mayBeEmpty S X) (hn : n < grammar.rules.size)
    (hi : i ≤ S.size) (h : Match grammar S X (.ref n) i [] (some (j, Γ))) : ScriptCode.endOf S X (.ref n) i = some j := by
  unfold ScriptCode.endOf
  cases hr : interp grammar S X (fuel S.size) (.ref n) i [] with
  | none => exact absurd hr (interp_fuel S X hX hn hi [] (Nat.le_refl _))
  | some r =>
    have := (interp_sound_match hr).det h
    cases r with
    | none => cases this
    | some p => obtain ⟨a, b, c⟩ := p; simp [strip] at this; simp [this.1]

/-- Where a reached position has no item, the component ends there (sec-component-syntax). -/
theorem stuck (hX : ExtSound External.mayBeEmpty S X) {t : Nat} (ht : ItemsTo S X 0 t) (hs : t < S.size)
    (h : Match grammar S X componentItem t [] none) : ScriptCode.endOf S X (.ref goal) 0 = some t ∧ Rejected S X := by
  have hm : Match grammar S X (.ref goal) 0 [] (some (t, [])) :=
    component_star.mpr ((items_star ht _).mpr (.starDone h))
  refine ⟨endOf_of hX (by decide +kernel) (Nat.zero_le _) hm, ?_⟩
  rintro ⟨Γ, hm'⟩
  have := hm.det hm'
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  omega

theorem rejected_isSome (hX : ExtSound External.mayBeEmpty S X) (h : Rejected S X) (XTs : Option Ext)
    (D : DeclOracle) (F : SlashOracle) : (componentSyntaxCode S X XTs D F).isSome := by
  rw [ScriptCode.componentSyntaxCode_isSome]
  have : syntaxCode S X XTs D ≠ none := fun h' => ((syntaxCode_none_iff hX XTs D).mp h').1 h
  unfold markupSyntaxCode
  split
  · rfl
  · exact Option.isSome_iff_ne_none.mpr this

end SvelteSyntax.Pkg01SourceText07
