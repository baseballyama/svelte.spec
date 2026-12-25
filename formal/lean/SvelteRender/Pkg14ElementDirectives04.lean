/-
  Annex D.6 (SvelteRender), work package 14-element-directives-04: the inline style of an element
  with `style:` directives, as a CSS declaration block that the client runtime writes and changes.

  * `declarations` is StyleDeclarations (sec-styledeclarations) for the base and the List of (CSS
    name, value, important) triples of the directives. The declarations of the base are those that
    `Integ.declsOf` reads from the tokens of the CSS tokenizer, a parameter. `declarations_styleDecls`
    relates it to `Integ.styleDecls`.
  * `blockOf` is the result of parsing the declarations as a CSS declaration block (as by setting
    `cssText`): a name has one declaration, the last one, except that a declaration without
    `!important` does not replace one with it; a declaration that CSS does not accept is dropped.
    What CSS accepts is a parameter too (`Css.known`, `Css.fits`).
  * `StyleEl` is what the runtime keeps of an element: its inline style, and the base and the values
    of the directives at the last run. `setStyle` is one run of its effect: when the base changed (or
    on the first run) the inline style is written again; otherwise only the properties of the
    directives whose value changed are set or removed (`setProperty`, `removeProperty`).
  * `setStyle_good`: after any sequence of runs the inline style is that of the declarations for the
    current values (style.set, style.absent, style.important, style.precedence, style.update).
    `mount_attribute`: whether there is an attribute after the first run (style.no-attribute).
  * `cssName_eq`, `cssName_custom`, `cssName_case`: the CSS name of a property name
    (style.custom-property, style.name.case).

  `Pkg14ElementDirectives04Tree.lean` runs `setStyle` on the elements of a template, and
  `Pkg14ElementDirectives04Reqs.lean` states the requirements for them.
-/
import SvelteRender.IntegStyle

namespace SvelteRender.Pkg14ElementDirectives04

open SvelteRender.Integ (CTok declsOf styleDecls)

/-! ## CSS names -/

/-- A String without ASCII white space, such as the name of a directive
    (sec-style-directive-syntax: a name part ends at white space). -/
def NoWs (cs : List Char) : Prop := ∀ c ∈ cs, isAsciiWs c = false

theorem isWhitespace_of {c : Char} (h : isAsciiWs c = false) : c.isWhitespace = false := by
  simp only [isAsciiWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  simp only [Char.isWhitespace, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.2⟩, h.1.1.2⟩

theorem trim_eq {n : String} (h : NoWs n.toList) : n.trimAscii.toString = n := by
  have h1 : n.toSlice.dropWhile Char.isWhitespace = n.toSlice := by
    rw [String.Slice.dropWhile_eq_self_iff, String.Slice.startsWith_bool_eq_head?]
    simp only [String.copy_toSlice]
    cases hl : n.toList with
    | nil => rfl
    | cons c cs => simpa using isWhitespace_of (h c (by simp [hl]))
  have h2 : n.toSlice.dropEndWhile Char.isWhitespace = n.toSlice := by
    rw [String.Slice.dropEndWhile_eq_self_iff, String.Slice.endsWith_bool_eq_getLast?]
    simp only [String.copy_toSlice]
    cases hl : n.toList.getLast? with
    | none => rfl
    | some c => simpa using isWhitespace_of (h c (List.mem_of_getLast? hl))
  show (n.toSlice.trimAscii).copy = n
  unfold String.Slice.trimAscii String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  rw [h1, h2]
  simp

/-- The CSS name of a property name without white space (sec-style-directive-syntax): the name itself
    if it starts with `--`, otherwise the name in ASCII lower case. -/
theorem cssName_eq {n : String} (h : NoWs n.toList) :
    cssName n = if n.startsWith "--" then n else n.toLower := by
  unfold cssName; rw [trim_eq h]

/-- The CSS name of a custom property is its exact name (style.custom-property). -/
theorem cssName_custom {n : String} (h : NoWs n.toList) (hc : n.startsWith "--" = true) :
    cssName n = n := by
  rw [cssName_eq h, hc]; rfl

/-- Two names that are not custom properties and differ only in ASCII case have the same CSS name
    (style.name.case). -/
theorem cssName_case {n m : String} (hn : NoWs n.toList) (hm : NoWs m.toList)
    (h1 : n.startsWith "--" = false) (h2 : m.startsWith "--" = false) (h : n.toLower = m.toLower) :
    cssName n = cssName m := by
  rw [cssName_eq hn, cssName_eq hm, h1, h2]; simpa using h

theorem toLower_dash {c : Char} (h : c.toLower = '-') : c = '-' := by
  unfold Char.toLower at h
  split at h
  · rename_i hc
    exfalso
    have hv := congrArg (fun c : Char => c.toNat) h
    simp only [Char.toNat] at hv
    have h1 := UInt32.le_iff_toNat_le.mp hc.1
    have h2 := UInt32.le_iff_toNat_le.mp hc.2
    simp only [UInt32.toNat_add] at hv
    simp at h1 h2 hv
    omega
  · exact h

/-- The CSS name of a name that is not a custom property is not one either: a directive for an
    ordinary property never names a custom property (style.custom-property). -/
theorem cssName_ordinary {n : String} (h : NoWs n.toList) (hc : n.startsWith "--" = false) :
    (cssName n).startsWith "--" = false := by
  rw [cssName_eq h, hc]
  simp only [Bool.false_eq_true, ite_false]
  rw [String.startsWith_string_eq_false_iff] at hc ⊢
  intro hp
  apply hc
  have hl : n.toLower.toList = n.toList.map Char.toLower := by
    show (String.map Char.toLower n).toList = _
    exact String.toList_map
  rw [hl] at hp
  obtain ⟨t, ht⟩ := hp
  have hd : "--".toList = ['-', '-'] := by decide
  rw [hd] at ht ⊢
  match hn : n.toList, ht with
  | [], ht => simp at ht
  | [a], ht => simp at ht
  | a :: b :: cs, ht =>
    simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at ht
    rw [toLower_dash ht.1.symm, toLower_dash ht.2.1.symm]
    exact ⟨cs, rfl⟩

/-! ## Declarations and declaration blocks -/

/-- What the model takes from CSS, an external standard (sec-styledeclarations): the tokens of a
    declaration list with the comments removed (CSS Syntax §4), the names of the properties that
    exist, custom properties included, and whether a String is a value of a property
    (sec-style-directive-invalid). -/
structure Css where
  tok : String → List CTok
  known : String → Bool
  fits : String → String → Bool

/-- A declaration: the property, the value and whether it has the priority `!important`. -/
abbrev Decl := String × String × Bool

/-- A `style:` directive in StyleDeclarations (sec-styledeclarations): its CSS name, the String of its
    value or none when the value is absent, and whether it has the modifier `important`. -/
abbrev Dir := String × Option String × Bool

/-- Whether the parser of a declaration block keeps a declaration (CSS Syntax §5.4.6, CSSOM
    `cssText`). -/
def Css.keeps (css : Css) (d : Decl) : Bool := css.known d.1 && css.fits d.1 d.2.1

/-- The declarations of the base (sec-styledeclarations step 3), with the property names converted
    (step 3.a). -/
def baseDecls (css : Css) : Option String → List Decl
  | some s => if s = "" then [] else declsOf (css.tok s)
  | none => []

/-- The declarations of the directives with (step 5) or without (step 4) `important`. -/
def dirDecls (ds : List Dir) (imp : Bool) : List Decl :=
  ds.filterMap fun (n, v, i) => if i == imp then v.map (fun v => (n, v, imp)) else none

/-- StyleDeclarations(base, directives) (sec-styledeclarations). -/
def declarations (css : Css) (base : Option String) (ds : List Dir) : List Decl :=
  (baseDecls css base).filter (fun d => !(ds.map (·.1)).contains d.1) ++ dirDecls ds false ++ dirDecls ds true

/-- `Integ.styleDecls` is the same List, for the directives with their CSS names. -/
theorem declarations_styleDecls (css : Css) (base : Option String) (dirs : List (String × Option String × Bool)) :
    styleDecls css.tok base dirs = declarations css base (dirs.map (fun d => (cssName d.1, d.2))) := by
  have h : ∀ imp, dirs.filterMap (fun (n, v, i) =>
      if i == imp then v.map (fun v => (cssName n, v, imp)) else none) =
        dirDecls (dirs.map (fun d => (cssName d.1, d.2))) imp := by
    intro imp
    unfold dirDecls
    rw [List.filterMap_map]
    rfl
  unfold styleDecls declarations baseDecls
  dsimp only
  rw [h, h, List.map_map]
  cases base with
  | none => rfl
  | some s => dsimp only; split <;> rfl

/-- The declaration of a name after one more declaration of it (CSS Cascade: within a block the last
    declaration wins, but an important one wins against one that is not). -/
def beats : Option (String × Bool) → String × Bool → String × Bool
  | some (o, true), (_, false) => (o, true)
  | _, v => v

/-- The value and the priority that a list of declarations gives the property `n`, if the block has
    `w` for it before. -/
def winner (n : String) (w : Option (String × Bool)) (ds : List Decl) : Option (String × Bool) :=
  ds.foldl (fun w d => if d.1 = n then some (beats w d.2) else w) w

/-- The inline style of an element: a declaration block with one declaration for each name (CSSOM
    §6.6.1). -/
abbrev Block := List Decl

/-- Set the declaration of a property (CSSOM `setProperty`). -/
def put (b : Block) (n : String) (v : String × Bool) : Block := b.filter (fun d => !(d.1 == n)) ++ [(n, v)]

/-- Remove the declaration of a property (CSSOM `removeProperty`). -/
def del (b : Block) (n : String) : Block := b.filter (fun d => !(d.1 == n))

/-- The result of parsing a list of declarations as a declaration block (sec-styledeclarations, as by
    setting `cssText`). -/
def blockOf (css : Css) (ds : List Decl) : Block :=
  (ds.filter css.keeps).foldl (fun b d => put b d.1 (beats (b.lookup d.1) d.2)) []

theorem lookup_filter_ne (b : Block) (n m : String) :
    (b.filter (fun d => !(d.1 == n))).lookup m = if m = n then none else b.lookup m := by
  induction b with
  | nil => simp
  | cons d b ih =>
    obtain ⟨k, v⟩ := d
    by_cases h : k = n
    · subst h
      rw [List.filter_cons_of_neg (by simp), ih, List.lookup_cons]
      by_cases h2 : m = k
      · simp [h2]
      · have : (m == k) = false := by simpa using h2
        simp [h2, this]
    · rw [List.filter_cons_of_pos (by simpa using h), List.lookup_cons, List.lookup_cons, ih]
      by_cases h2 : m = k
      · subst h2; simp [h]
      · have : (m == k) = false := by simpa using h2
        simp [this]

theorem lookup_del (b : Block) (n m : String) : (del b n).lookup m = if m = n then none else b.lookup m :=
  lookup_filter_ne b n m

theorem lookup_put (b : Block) (n m : String) (v : String × Bool) :
    (put b n v).lookup m = if m = n then some v else b.lookup m := by
  unfold put
  rw [List.lookup_append, lookup_filter_ne]
  by_cases h : m = n
  · subst h; simp
  · have h' : (m == n) = false := by simpa using h
    simp [h, h', List.lookup_cons]

theorem lookup_blockOf (css : Css) (ds : List Decl) (n : String) :
    (blockOf css ds).lookup n = winner n none (ds.filter css.keeps) := by
  unfold blockOf winner
  generalize ds.filter css.keeps = l
  have : ∀ (l : List Decl) (b : Block),
      (l.foldl (fun b d => put b d.1 (beats (b.lookup d.1) d.2)) b).lookup n =
        l.foldl (fun w d => if d.1 = n then some (beats w d.2) else w) (b.lookup n) := by
    intro l
    induction l with
    | nil => intro b; rfl
    | cons d l ih =>
      intro b
      rw [List.foldl_cons, List.foldl_cons, ih, lookup_put]
      congr 1
      by_cases h : d.1 = n
      · simp [h]
      · simp [h, Ne.symm h]
  simpa using this l []

theorem winner_skip {n : String} {w : Option (String × Bool)} : ∀ {l : List Decl}, (∀ d ∈ l, d.1 ≠ n) →
    winner n w l = w
  | [], _ => rfl
  | d :: l, h => by
    unfold winner
    rw [List.foldl_cons, ite_eq_right (h d List.mem_cons_self)]
    exact winner_skip (fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem beats_self (x : String × Bool) : beats (some x) x = x := by
  obtain ⟨s, b⟩ := x; cases b <;> rfl

theorem winner_only {n : String} {x : String × Bool} : ∀ {l : List Decl} {w : Option (String × Bool)},
    (∀ d ∈ l, d.1 = n → d.2 = x) → (w = some x ∨ w = none ∧ ∃ d ∈ l, d.1 = n) → winner n w l = some x
  | [], w, _, h => by
    rcases h with h | ⟨-, d, hd, -⟩
    · exact h
    · cases hd
  | d :: l, w, hu, h => by
    unfold winner
    rw [List.foldl_cons]
    have hr := fun w => winner_only (n := n) (x := x) (l := l) (w := w) (fun d hd => hu d (List.mem_cons_of_mem _ hd))
    by_cases hd : d.1 = n
    · rw [ite_eq_left hd, hu d List.mem_cons_self hd]
      refine hr _ (.inl ?_)
      rcases h with rfl | ⟨rfl, -⟩
      · rw [beats_self]
      · obtain ⟨s, b⟩ := x; cases b <;> rfl
    · rw [ite_eq_right hd]
      refine hr _ (h.imp id fun ⟨h1, d', h2, h3⟩ => ⟨h1, d', ?_, h3⟩)
      rcases List.mem_cons.mp h2 with rfl | h2
      · exact absurd h3 hd
      · exact h2

theorem winner_filter {n : String} (p : Decl → Bool) (hp : ∀ d : Decl, d.1 = n → p d = true) :
    ∀ (l : List Decl) (w : Option (String × Bool)), winner n w (l.filter p) = winner n w l
  | [], _ => rfl
  | d :: l, w => by
    by_cases h : p d = true
    · rw [List.filter_cons_of_pos h]
      exact winner_filter p hp l _
    · rw [List.filter_cons_of_neg h, winner_filter p hp l]
      unfold winner
      rw [List.foldl_cons, ite_eq_right (fun hd => h (hp d hd))]

/-! ## What the declarations give each property -/

/-- The value of a directive is a value of its property, if there is such a property
    (sec-style-directive-invalid: otherwise the result is implementation-defined). -/
def fitAll (css : Css) (ds : List Dir) : Bool :=
  ds.all fun d => match d.2.1 with
    | some v => !css.known d.1 || css.fits d.1 v
    | none => true

theorem fitAll_mem {css : Css} {ds : List Dir} (h : fitAll css ds = true) {n v : String} {i : Bool}
    (hm : (n, some v, i) ∈ ds) (hk : css.known n = true) : css.fits n v = true := by
  have := List.all_eq_true.mp h _ hm
  simpa [hk] using this

theorem mem_dirDecls {ds : List Dir} {imp : Bool} {d : Decl} :
    d ∈ dirDecls ds imp ↔ (d.1, some d.2.1, imp) ∈ ds ∧ d.2.2 = imp := by
  unfold dirDecls
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨n, v, i⟩, hm, he⟩
    dsimp only at he
    split at he
    · rename_i hi
      obtain rfl : i = imp := by simpa using hi
      cases v with
      | none => cases he
      | some v => cases he; exact ⟨hm, rfl⟩
    · cases he
  · rintro ⟨hm, hi⟩
    exact ⟨_, hm, by simp [← hi]⟩

theorem nodup_unique {ds : List Dir} (h : (ds.map (·.1)).Nodup) {n : String} {x y : Option String × Bool}
    (hx : (n, x) ∈ ds) (hy : (n, y) ∈ ds) : x = y := by
  induction ds with
  | nil => cases hx
  | cons d ds ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
    · rw [← h2] at h1; exact (Prod.mk.inj h1).2
    · subst h1; exact (h.1 (List.mem_map.mpr ⟨(n, y), h2, rfl⟩)).elim
    · subst h2; exact (h.1 (List.mem_map.mpr ⟨(n, x), h1, rfl⟩)).elim
    · exact ih h.2 h1 h2

/-- **The declaration of a directive** (style.set, style.absent, style.important, style.precedence):
    the property of a directive has the value and the priority of the directive, or no declaration
    when the value is absent, whatever the base is. -/
theorem winner_dir {css : Css} {base : Option String} {ds : List Dir} (hn : (ds.map (·.1)).Nodup)
    (hf : fitAll css ds = true) {n : String} {v : Option String} {i : Bool} (hm : (n, v, i) ∈ ds) :
    winner n none ((declarations css base ds).filter css.keeps) =
      if css.known n then v.map (fun v => (v, i)) else none := by
  have hin : n ∈ ds.map (·.1) := List.mem_map.mpr ⟨_, hm, rfl⟩
  have hu : ∀ d ∈ (declarations css base ds).filter css.keeps, d.1 = n →
      css.known n = true ∧ v = some d.2.1 ∧ i = d.2.2 := by
    intro d hd he
    obtain ⟨hd, hk⟩ := List.mem_filter.mp hd
    unfold Css.keeps at hk
    rw [Bool.and_eq_true, he] at hk
    refine ⟨hk.1, ?_⟩
    unfold declarations at hd
    rw [List.mem_append, List.mem_append] at hd
    have key : ∀ imp, d ∈ dirDecls ds imp → v = some d.2.1 ∧ i = d.2.2 := by
      intro imp hd
      obtain ⟨h1, h2⟩ := mem_dirDecls.mp hd
      rw [he] at h1
      have := nodup_unique hn hm h1
      exact ⟨congrArg Prod.fst this, (congrArg Prod.snd this).trans h2.symm⟩
    rcases hd with (hd | hd) | hd
    · have := (List.mem_filter.mp hd).2
      rw [he] at this
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
      exact absurd hin this
    · exact key _ hd
    · exact key _ hd
  by_cases hk : css.known n = true
  · rw [ite_eq_left hk]
    cases v with
    | none => exact winner_skip fun d hd he => by cases (hu d hd he).2.1
    | some s =>
      refine winner_only (fun d hd he => ?_) (.inr ⟨rfl, (n, s, i), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩)
      · obtain ⟨-, h1, h2⟩ := hu d hd he
        cases h1; rw [h2]
      · unfold declarations
        rw [List.append_assoc, List.mem_append, List.mem_append]
        refine .inr ?_
        cases i with
        | false => exact .inl (mem_dirDecls.mpr ⟨hm, rfl⟩)
        | true => exact .inr (mem_dirDecls.mpr ⟨hm, rfl⟩)
      · unfold Css.keeps
        rw [hk]; exact fitAll_mem hf hm hk
  · rw [ite_eq_right hk]
    exact winner_skip fun d hd he => hk (hu d hd he).1

/-- **The other declarations are kept** (style.precedence): a property that no directive names has the
    value and the priority that the base gives it. -/
theorem winner_other {css : Css} {base : Option String} {ds : List Dir} {n : String}
    (hn : n ∉ ds.map (·.1)) :
    winner n none ((declarations css base ds).filter css.keeps) =
      winner n none ((baseDecls css base).filter css.keeps) := by
  unfold declarations
  rw [List.append_assoc, List.filter_append]
  have h1 : ∀ w, winner n w ((dirDecls ds false ++ dirDecls ds true).filter css.keeps) = w := by
    intro w
    refine winner_skip fun d hd he => hn ?_
    have hd := (List.mem_filter.mp hd).1
    rw [List.mem_append] at hd
    rcases hd with hd | hd <;> exact List.mem_map.mpr ⟨_, (mem_dirDecls.mp hd).1, he⟩
  have h2 : winner n none (((baseDecls css base).filter (fun d => !(ds.map (·.1)).contains d.1)).filter css.keeps) =
      winner n none ((baseDecls css base).filter css.keeps) := by
    rw [List.filter_filter, show (fun a => css.keeps a && !(ds.map (·.1)).contains a.1) =
      (fun a => (!(ds.map (·.1)).contains a.1) && css.keeps a) from funext fun a => Bool.and_comm _ _,
      ← List.filter_filter]
    refine winner_filter _ (fun d hd => ?_) _ _
    rw [hd]
    simpa using hn
  unfold winner at *
  rw [List.foldl_append, h1, h2]

/-! ## The runs of the effect of an element -/

/-- The inline style of an element and what the runtime remembers of the last run
    (sec-style-directive-runtime): `attr` is none when there is no `style` attribute, and `cache` is
    the base and the directives of the last run, none before the first. -/
structure StyleEl where
  attr : Option Block := none
  cache : Option (Option String × List Dir) := none

/-- The value and the priority of a property in the inline style of an element, none if it is not set
    (CSSOM `getPropertyValue`, `getPropertyPriority`). -/
def StyleEl.get (st : StyleEl) (n : String) : Option (String × Bool) := (st.attr.getD []).lookup n

/-- One directive on an update (style.update): nothing when its value is that of the last run;
    otherwise its property is removed if the value is absent, and set if not. A name that is not a
    property has no effect. -/
def applyDir (css : Css) (prev : List Dir) (b : Block) (d : Dir) : Block :=
  if prev.lookup d.1 = some d.2 then b
  else if css.known d.1 then
    match d.2.1 with
    | none => del b d.1
    | some v => put b d.1 (v, d.2.2)
  else b

/-- The inline style that is written as a whole (sec-styledeclarations): with directives there is no
    `style` attribute when there is no declaration (style.no-attribute); without directives, the
    attribute is there when it has a value (attr.style.nullish). -/
def rewrite (css : Css) (base : Option String) (ds : List Dir) : Option Block :=
  if (declarations css base ds).isEmpty && (!ds.isEmpty || base.isNone) then none
  else some (blockOf css (declarations css base ds))

/-- One run of the effect that writes the style of an element (sec-style-directive-runtime): the base
    is compared with that of the last run (style.update). -/
def setStyle (css : Css) (st : StyleEl) (base : Option String) (ds : List Dir) : StyleEl :=
  match st.cache with
  | some (old, prev) =>
    if old = base then
      let b := (ds.filter (fun d => !d.2.2) ++ ds.filter (fun d => d.2.2)).foldl (applyDir css prev) (st.attr.getD [])
      { attr := if b.isEmpty && st.attr.isNone then none else some b, cache := some (base, ds) }
    else { attr := rewrite css base ds, cache := some (base, ds) }
  | none => { attr := rewrite css base ds, cache := some (base, ds) }

/-- The inline style is that of StyleDeclarations for the values `base` and `ds`, which are those of
    the last run. -/
structure Good (css : Css) (st : StyleEl) (base : Option String) (ds : List Dir) : Prop where
  cache : st.cache = some (base, ds)
  fits : fitAll css ds = true
  props : ∀ n, st.get n = winner n none ((declarations css base ds).filter css.keeps)

theorem lookup_mem {ds : List Dir} {n : String} {x : Option String × Bool} (h : ds.lookup n = some x) :
    (n, x) ∈ ds := by
  induction ds with
  | nil => cases h
  | cons d ds ih =>
    obtain ⟨m, y⟩ := d
    rw [List.lookup_cons] at h
    by_cases hm : n = m
    · subst hm; simp only [beq_self_eq_true] at h; cases h; exact List.mem_cons_self
    · have : (n == m) = false := by simpa using hm
      rw [this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem applyDir_other {css : Css} {prev : List Dir} {b : Block} {d : Dir} {n : String} (h : d.1 ≠ n) :
    (applyDir css prev b d).lookup n = b.lookup n := by
  unfold applyDir
  split
  · rfl
  · split
    · split
      · rw [lookup_del, ite_eq_right (Ne.symm h)]
      · rw [lookup_put, ite_eq_right (Ne.symm h)]
    · rfl

theorem applyDir_self {css : Css} {prev : List Dir} {b : Block} {d : Dir} :
    (applyDir css prev b d).lookup d.1 =
      if prev.lookup d.1 = some d.2 ∨ css.known d.1 = false then b.lookup d.1
      else d.2.1.map (fun v => (v, d.2.2)) := by
  unfold applyDir
  by_cases h1 : prev.lookup d.1 = some d.2
  · rw [ite_eq_left h1, ite_eq_left (.inl h1)]
  · rw [ite_eq_right h1]
    by_cases h2 : css.known d.1 = true
    · rw [ite_eq_left h2, ite_eq_right (by simp [h1, h2])]
      cases h3 : d.2.1 with
      | none => dsimp only; rw [lookup_del, ite_eq_left rfl]; rfl
      | some v => dsimp only; rw [lookup_put, ite_eq_left rfl]; rfl
    · rw [ite_eq_right h2, ite_eq_left (.inr (by simpa using h2))]

theorem apply_other {css : Css} {prev : List Dir} {n : String} : ∀ {l : List Dir} {b : Block},
    (∀ d ∈ l, d.1 ≠ n) → (l.foldl (applyDir css prev) b).lookup n = b.lookup n
  | [], _, _ => rfl
  | d :: l, b, h => by
    rw [List.foldl_cons, apply_other (fun d hd => h d (List.mem_cons_of_mem _ hd)),
      applyDir_other (h d List.mem_cons_self)]

theorem apply_self {css : Css} {prev : List Dir} {n : String} {x : Option String × Bool} :
    ∀ {l : List Dir} {b : Block}, (∀ d ∈ l, d.1 = n → d.2 = x) → (n, x) ∈ l →
      (l.foldl (applyDir css prev) b).lookup n =
        if prev.lookup n = some x ∨ css.known n = false then b.lookup n else x.1.map (fun v => (v, x.2))
  | [], _, _, h => by cases h
  | d :: l, b, hu, hm => by
    have hu' : ∀ d ∈ l, d.1 = n → d.2 = x := fun d hd => hu d (List.mem_cons_of_mem _ hd)
    rw [List.foldl_cons]
    by_cases hd : d.1 = n
    · have hx := hu d List.mem_cons_self hd
      have hs := applyDir_self (css := css) (prev := prev) (b := b) (d := d)
      rw [hd, hx] at hs
      by_cases hl : (n, x) ∈ l
      · rw [apply_self hu' hl, hs]
        split <;> rfl
      · rw [apply_other (fun d' hd' he => hl ?_), hs]
        have := hu' d' hd' he
        rw [← he, ← this]; exact hd'
    · have hl : (n, x) ∈ l := (List.mem_cons.mp hm).resolve_left fun h => hd (by rw [← h])
      rw [apply_self hu' hl, applyDir_other hd]

/-- The names of the directives with their priorities: what a start tag fixes. -/
def keys (ds : List Dir) : List (String × Bool) := ds.map fun d => (d.1, d.2.2)

theorem keys_names (ds : List Dir) : (keys ds).map (·.1) = ds.map (·.1) := by
  unfold keys; rw [List.map_map]; rfl

/-- **One run brings the inline style to the declarations of its values** (style.update): on a new
    element, or on one with the inline style of any earlier values of the same directives. -/
theorem setStyle_good {css : Css} {st : StyleEl} {base : Option String} {ds : List Dir}
    (hn : (ds.map (·.1)).Nodup) (hf : fitAll css ds = true)
    (hw : st.cache = none ∨ ∃ b0 ds0, Good css st b0 ds0 ∧ keys ds0 = keys ds) :
    Good css (setStyle css st base ds) base ds := by
  have hre : ∀ n, ((rewrite css base ds).getD []).lookup n =
      winner n none ((declarations css base ds).filter css.keeps) := by
    intro n
    unfold rewrite
    split
    · rename_i h
      rw [Bool.and_eq_true, List.isEmpty_iff] at h
      rw [h.1]; rfl
    · exact lookup_blockOf css _ n
  rcases hw with hw | ⟨b0, ds0, hg, hk⟩
  · unfold setStyle
    rw [hw]
    exact ⟨rfl, hf, hre⟩
  · unfold setStyle
    rw [hg.cache]
    dsimp only
    split
    · rename_i hb
      subst hb
      refine ⟨rfl, hf, fun n => ?_⟩
      have hnames : ds0.map (·.1) = ds.map (·.1) := by rw [← keys_names, ← keys_names, hk]
      have hold := hg.props n
      unfold StyleEl.get at hold ⊢
      dsimp only
      have hget : ∀ b : Block, ((if b.isEmpty && st.attr.isNone then none else some b).getD []).lookup n = b.lookup n := by
        intro b
        split
        · rename_i h
          rw [Bool.and_eq_true, List.isEmpty_iff] at h
          rw [h.1]; rfl
        · rfl
      rw [hget]
      have hmem : ∀ d, d ∈ ds.filter (fun d => !d.2.2) ++ ds.filter (fun d => d.2.2) ↔ d ∈ ds := by
        intro d
        rw [List.mem_append, List.mem_filter, List.mem_filter]
        cases d.2.2 <;> simp
      by_cases hin : n ∈ ds.map (·.1)
      · obtain ⟨⟨n', v, i⟩, hm, rfl⟩ := List.mem_map.mp hin
        rw [winner_dir hn hf hm, apply_self (x := (v, i))
          (fun d hd he => nodup_unique hn (n := n') (by rw [← he]; exact (hmem d).mp hd) hm) ((hmem _).mpr hm)]
        split
        · rename_i hc
          have hkn : css.known n' = false → (st.attr.getD []).lookup n' = if css.known n' then v.map (fun v => (v, i)) else none := by
            intro hu
            obtain ⟨⟨n0, v0, i0⟩, hm0, he0⟩ := List.mem_map.mp (hnames ▸ hin)
            dsimp only at he0
            subst he0
            rw [hold, winner_dir (by rw [hnames]; exact hn) hg.fits hm0, hu]
            rfl
          rcases hc with hc | hc
          · rw [hold, winner_dir (by rw [hnames]; exact hn) hg.fits (lookup_mem hc)]
          · exact hkn hc
        · rename_i hc
          rw [ite_eq_left (by simpa using fun h => hc (.inr h))]
      · rw [winner_other hin, ← winner_other (ds := ds0) (by rw [hnames]; exact hin), ← hold]
        refine apply_other fun d hd he => hin ?_
        exact List.mem_map.mpr ⟨d, (hmem d).mp hd, he⟩
    · exact ⟨rfl, hf, hre⟩

/-- **style.no-attribute** for one element: after the first run an element with directives has no
    `style` attribute exactly when StyleDeclarations(base, directives) is empty. -/
theorem mount_attribute (css : Css) (base : Option String) {ds : List Dir} (hd : ds ≠ []) :
    (setStyle css {} base ds).attr = none ↔ declarations css base ds = [] := by
  show rewrite css base ds = none ↔ _
  unfold rewrite
  have : ds.isEmpty = false := by simpa using hd
  rw [this]
  cases h : declarations css base ds <;> simp

end SvelteRender.Pkg14ElementDirectives04
