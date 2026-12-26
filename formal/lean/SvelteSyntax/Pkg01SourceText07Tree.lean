/-
  Annex D.4 (SvelteSyntax), work package 01-source-text-07: the top-level `script` elements of an
  accepted component, from the source text to the abstract syntax (sec-script-element).

  `script_source`: each script of `Build.construct` has a start tag that is read without an error, the
  attributes that `AttrsRead` gives for its text, and the content from the `>` of the start tag to an
  end tag. `script_here`: where the items of the component reach a start tag `<script`, one of the
  scripts of the component begins.
-/
import SvelteSyntax.Pkg01SourceText07Code
import SvelteSyntax.Pkg02Markup04Items
import SvelteSyntax.Pkg02Markup03Syntax

namespace SvelteSyntax.Pkg01SourceText07

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg00Front01 (WhiteSpace WsAt WsRun)
open SvelteSyntax.Pkg17Styling01 (run wsRun_self componentItem ItemsTo styleEnd op13 okE match_some match_none okE_ref)
open SvelteSyntax.Pkg02Markup02 (inv_lit inv_cls inv_ref inv_seq_some inv_choice inv_not)
open SvelteSyntax.Pkg02Markup03 (ref_vis hidden_nil Source Good Part picks_map nodeD)
open SvelteSyntax.Pkg02Markup04 (inv_opt)
open SvelteSyntax.Pkg00Front06 (EndTagAt FirstEnd)
open SvelteSyntax.Pkg00Front05 (lt_of_get)

variable {S : Array Nat} {X : Ext} {C : Ctx} {c : Component}

/-- **A static attribute of the tree, by its text from `i` to `j`** (sec-script-element,
    source.static-attribute.value-quotes): its name is the text of the name; without an `=` after the
    name it has no value; otherwise its value is the text of the value, without its first and its last
    code point where the first is a quote, whether the last is a quote or not, with the character
    references decoded. Nothing in the text is evaluated (source.script.static-attributes). -/
inductive AttrText (C : Ctx) (i j : Nat) (a : StaticAttribute) : Prop
  | boolean : NameAt C.S i j → C.S[j]? ≠ some 61 → a = ⟨C.str i j, none, ⟨i, j⟩⟩ → AttrText C i j a
  | quoted {n v} : NameAt C.S i n → C.S[n]? = some 61 → WsRun C.S (n + 1) v → ValueAt C.S v j → QuoteAt C.S v →
      a = ⟨C.str i n, some (C.decoded true (v + 1) (j - 1)), ⟨i, j⟩⟩ → AttrText C i j a
  | bare {n v} : NameAt C.S i n → C.S[n]? = some 61 → WsRun C.S (n + 1) v → ValueAt C.S v j → ¬ QuoteAt C.S v →
      a = ⟨C.str i n, some (C.decoded true v j), ⟨i, j⟩⟩ → AttrText C i j a

/-- The static attributes of the text from `i` to `u`, each followed by optional white space. -/
inductive AttrsRead (C : Ctx) : Nat → Nat → List StaticAttribute → Prop
  | nil {i} : AttrsRead C i i []
  | cons {i j k u a as} : AttrText C i j a → ¬ QuoteAt C.S j → WsRun C.S j k → AttrsRead C k u as →
      AttrsRead C i u (a :: as)

/-! ## The nodes of a static attribute -/

/-- `staticAttr` for any tree. -/
def attrD (C : Ctx) (t : PNode) : Option StaticAttribute := if h : Ok t then staticAttr C t h else none

theorem toRun {e : Expr} (he : okE e = true) {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : MatchT grammar S X e i Γ (some (j, Γ', ts))) : Γ' = Γ ∧ run S e i = some j :=
  env_of (X := X) he h.toMatch

theorem toRunNone {e : Expr} (he : okE e = true) {i : Nat} {Γ : Env}
    (h : MatchT grammar S X e i Γ none) : run S e i = none :=
  (match_none (X := X) he).mp h.toMatch

theorem str_empty (C : Ctx) {a b : Nat} (h : b ≤ a) : C.decoded true a b = "" := by
  have : C.cps a b = [] := by simp [Ctx.cps]; omega
  simp only [Ctx.decoded, this, decodeCharRefs]; rfl

/-- The value of `staticAttr` from the text of the value. -/
theorem value_text (C : Ctx) {a b : Nat} (h : ValueAt C.S a b) :
    (if (C.at? a == some 34 || C.at? a == some 39) = true then
      if b ≥ a + 2 then C.decoded true (a + 1) (b - 1) else "" else C.decoded true a b) =
    if QuoteAt C.S a then C.decoded true (a + 1) (b - 1) else C.decoded true a b := by
  have hq : (C.at? a == some 34 || C.at? a == some 39) = true ↔ QuoteAt C.S a := by
    simp [Ctx.at?, QuoteAt]
  by_cases h1 : QuoteAt C.S a
  · rw [ite_eq_left (hq.mpr h1), ite_eq_left h1]
    split
    · rfl
    · have := h.lt; rw [str_empty C (by omega)]
  · rw [ite_eq_right (fun h => h1 (hq.mp h)), ite_eq_right h1]

theorem staticAttr_one {i j n : Nat} {u1 : Forest} (h : Ok (.node 10 i j ([PNode.node 11 i n u1] ++ ([] ++ [])))) :
    staticAttr C (.node 10 i j ([PNode.node 11 i n u1] ++ ([] ++ []))) h = some ⟨C.str i n, none, ⟨i, j⟩⟩ := by
  rfl

theorem staticAttr_two {i j n v w : Nat} {u1 u2 : Forest}
    (h : Ok (.node 10 i j ([PNode.node 11 i n u1] ++ ([] ++ ([] ++ [PNode.node 12 v w u2]) ++ [])))) :
    staticAttr C (.node 10 i j ([PNode.node 11 i n u1] ++ ([] ++ ([] ++ [PNode.node 12 v w u2]) ++ []))) h =
      some ⟨C.str i n, some (if (C.at? v == some 34 || C.at? v == some 39) = true then
        if w ≥ v + 2 then C.decoded true (v + 1) (w - 1) else "" else C.decoded true v w), ⟨i, j⟩⟩ := by
  rfl

theorem attr_tree {i j : Nat} {Γ Γ' : Env} {ts : Forest} (h : MatchT grammar C.S X (.ref 10) i Γ (some (j, Γ', ts)))
    (hj : ¬ (NameAt C.S i j ∧ C.S[j]? = some 61)) :
    Γ' = Γ ∧ ∃ us, ts = [.node 10 i j us] ∧ ∃ a, AttrText C i j a ∧ (Ok (.node 10 i j us) → attrD C (.node 10 i j us) = some a) := by
  obtain ⟨rfl, Γ₁, us, rfl, h0⟩ := ref_vis (b := rule10) (by decide +kernel) (by decide +kernel) h
  refine ⟨rfl, us, rfl, ?_⟩
  obtain ⟨n, Γ₂, t1, t2, h1, h2, rfl⟩ := inv_seq_some h0
  obtain ⟨m, Γ₃, t3, t4, h3, h4, rfl⟩ := inv_seq_some h2
  obtain ⟨rfl, Γ₄, u1, rfl, -⟩ := ref_vis (b := rule11) (by decide +kernel) (by decide +kernel) h1
  have hn := (name_iff i n).mp (toRun (by decide +kernel) h1).2
  have h4' : t4 = [] ∧ m = j := by
    obtain ⟨r', -, hr⟩ := inv_not h4
    split at hr <;> cases hr
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := h4'
  rcases inv_opt h3 with ⟨p, h5, hp⟩ | ⟨h5, hp⟩
  · cases hp
    obtain ⟨p1, Γ₅, t5, t6, h6, h7, rfl⟩ := inv_seq_some h5
    obtain ⟨p2, Γ₆, t7, t8, h8, h9, rfl⟩ := inv_seq_some h7
    obtain ⟨rfl, e6⟩ := toRun (by decide +kernel) h6
    obtain ⟨rfl, e8⟩ := toRun (by decide +kernel) h8
    rw [Pkg17Styling01.run_lit1] at e6
    obtain ⟨he, rfl⟩ := Pkg17Styling01.ch_some.mp e6
    have hw := (Pkg17Styling01.ws_iff _ _).mp e8
    have hv := (value_iff _ _).mp (toRun (by decide +kernel) h9).2
    obtain ⟨-, Γ₇, u2, rfl, -⟩ := ref_vis (b := rule12) (by decide +kernel) (by decide +kernel) h9
    have ht5 : t5 = [] := by have := inv_lit h6; cases hl : litStep C.S [61] false n <;> rw [hl] at this <;> cases this; rfl
    have ht7 := hidden_nil (.inl rfl) h8
    subst ht5 ht7
    refine ⟨⟨C.str i n, some (if QuoteAt C.S p2 then C.decoded true (p2 + 1) (m - 1) else C.decoded true p2 m), ⟨i, m⟩⟩, ?_, ?_⟩
    · by_cases hq : QuoteAt C.S p2
      · exact .quoted hn he hw hv hq (by rw [ite_eq_left hq])
      · exact .bare hn he hw hv hq (by rw [ite_eq_right hq])
    · intro hk
      unfold attrD
      rw [dite_eq_left hk]
      refine Eq.trans (staticAttr_two hk) ?_
      rw [value_text C hv]
  · cases hp
    have he : C.S[n]? ≠ some 61 := fun h => hj ⟨hn, h⟩
    refine ⟨⟨C.str i n, none, ⟨i, n⟩⟩, .boolean hn he rfl, ?_⟩
    intro hk
    unfold attrD
    rw [dite_eq_left hk]
    exact staticAttr_one hk

/-! ## The nodes of the start tag and of the script -/

theorem AttrText.attr {i j : Nat} {a : StaticAttribute} (h : AttrText C i j a) (hq : ¬ QuoteAt C.S j) : AttrAt C.S i j := by
  cases h with
  | boolean h1 h2 => exact ⟨j, h1, .inl ⟨h2, rfl⟩, hq⟩
  | quoted h1 h2 h3 h4 => exact ⟨_, h1, .inr ⟨h2, _, h3, h4⟩, hq⟩
  | bare h1 h2 h3 h4 => exact ⟨_, h1, .inr ⟨h2, _, h3, h4⟩, hq⟩

theorem AttrsRead.attrs {i u : Nat} {as : List StaticAttribute} (h : AttrsRead C i u as) : AttrsTo C.S i u := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 h3 _ ih => exact .cons (h1.attr h2) h3 ih

/-- The attributes of the start tag, where a `>` follows them. -/
theorem attrs_tree {i u : Nat} {Γ : Env} {r} (h : MatchT grammar C.S X (.star op13) i Γ r) :
    ∀ {Γ' cs}, r = some (u, Γ', cs) → C.S[u]? = some 62 → Γ' = Γ ∧ (∀ t ∈ cs, t.label = .nt 10) ∧
      ((∀ t ∈ cs, Ok t) → AttrsRead C i u (cs.filterMap (attrD C))) := by
  generalize he : Expr.star op13 = e at h
  induction h with
  | starDone => intro Γ' cs hr _; cases hr; exact ⟨rfl, by simp, fun _ => .nil⟩
  | @starStep _ i Γ j Γ₁ ts r h1 h2 _ ih =>
    intro Γ' cs hr hu
    cases he
    obtain ⟨p, hp, hr⟩ := Option.map_eq_some_iff.mp hr.symm.symm
    obtain ⟨p1, p2, p3⟩ := p
    cases hr
    obtain ⟨m, Γ₂, t1, t2, h3, h4, rfl⟩ := inv_seq_some h1
    obtain ⟨rfl, e4⟩ := toRun (by decide +kernel) h4
    have hw := (Pkg17Styling01.ws_iff _ _).mp e4
    have hrun := (toRun (by decide +kernel) h3).2
    have hj : ¬ (NameAt C.S i m ∧ C.S[m]? = some 61) := by
      rintro ⟨-, h61⟩
      have hjj : WsRun C.S m m := wsRun_self fun ⟨d, hd, hp⟩ => by
        rw [h61] at hd; cases hd; rw [ws_table] at hp; omega
      have e2 := (toRun okE_attrs (hp ▸ h2)).2
      rw [hw.unique hjj] at e2
      have := (Pkg17Styling01.star_iff okE_attrs m m).mpr ⟨.refl, no_name_step (no_name_at h61 fun h => h.2.2.2.2.1 rfl)⟩
      rw [this] at e2; cases e2
      rw [h61] at hu; cases hu
    obtain ⟨rfl, us, rfl, a, ha, hD⟩ := attr_tree h3 hj
    have ht2 := hidden_nil (.inl rfl) h4
    subst ht2
    obtain ⟨rfl, h5, h6⟩ := ih rfl hp hu
    refine ⟨rfl, ?_, fun hok => ?_⟩
    · intro t ht
      simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rfl
      · exact h5 t ht
    · simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons] at hok ⊢
      rw [List.filterMap_cons_some (hD (hok _ (.inl rfl)))]
      refine .cons ha ?_ hw (h6 fun t ht => hok t (.inr ht))
      rcases (attr_iff i m).mp hrun with ⟨_, _, _, hq⟩ | ⟨h7, h8, -⟩
      · exact hq
      · exact absurd ⟨h7, h8⟩ hj
  | _ => cases he

theorem picks_filterMap {α : Type} (ls : List Label) (f : PNode → Option α) (cs : Forest) :
    (picks ls cs).filterMap (fun c => f c.1) = (cs.filter fun c => ls.contains c.label).filterMap f := by
  have h := congrArg (List.filterMap id) (picks_map ls f cs)
  rw [List.filterMap_map, List.filterMap_map] at h
  exact h

theorem script_eq {i j : Nat} {us : Forest} (h : Ok (.node 9 i j us)) : script C (.node 9 i j us) h =
    { span := ⟨i, j⟩, attributes := (picks [.nt NT.ComponentStaticAttribute] us).filterMap fun c => staticAttr C c.1 (child_ok h c.2.1),
      content := C.jsOf .program (need h [.ext .program] (by decide)).1,
      body := C.topLevel (C.jsOf .program (need h [.ext .program] (by decide)).1) } := rfl

/-- **The script of a parse tree** (sec-script-element): the node of `ScriptElement` from `i` to `j`. -/
theorem script_tree {i j : Nat} {us : Forest} (hm : Pkg02Markup03.Matched C.S X 9 i j us) (hk : Ok (.node 9 i j us)) :
    ∃ u k i₀, Opens C.S .script i ∧ WsRun C.S (i + 7) i₀ ∧ C.S[u]? = some 62 ∧
      AttrsRead C i₀ u (script C (.node 9 i j us) hk).attributes ∧ X .program (u + 1) = some k ∧
      run C.S scriptClose k = some j ∧ (script C (.node 9 i j us) hk).content = C.js .program (u + 1) k ∧
      (script C (.node 9 i j us) hk).span = ⟨i, j⟩ := by
  obtain ⟨b, Γ, Γ', hb, h⟩ := hm
  rw [rule_script] at hb; cases hb
  obtain ⟨p1, Γ1, t1, r1, h1, g1, rfl⟩ := inv_seq_some h
  obtain ⟨p2, Γ2, t2, r2, h2, g2, rfl⟩ := inv_seq_some g1
  obtain ⟨p3, Γ3, t3, r3, h3, g3, rfl⟩ := inv_seq_some g2
  obtain ⟨p4, Γ4, t4, r4, h4, g4, rfl⟩ := inv_seq_some g3
  obtain ⟨p5, Γ5, t5, r5, h5, g5, rfl⟩ := inv_seq_some g4
  obtain ⟨p6, Γ6, t6, t7, h6, h7, rfl⟩ := inv_seq_some g5
  have lit0 : ∀ {l : List Nat} {a b : Nat} {Γ Γ' : Env} {ts}, MatchT grammar C.S X (.lit l false) a Γ (some (b, Γ', ts)) → ts = [] := by
    intro l a b Γ Γ' ts h
    have := inv_lit h
    cases hl : litStep C.S l false a <;> rw [hl] at this <;> cases this; rfl
  obtain rfl := lit0 h1
  obtain rfl := lit0 h5
  obtain rfl := hidden_nil (.inl rfl) h3
  have ht2 : t2 = [] := by
    obtain ⟨r', -, hr⟩ := inv_not h2
    split at hr <;> cases hr; rfl
  subst ht2
  have ht7 : t7 = [] := by
    obtain ⟨_, _, a1, a2, h8, h9, rfl⟩ := inv_seq_some h7
    obtain ⟨_, _, a3, a4, h10, h11, rfl⟩ := inv_seq_some h9
    obtain rfl := lit0 h8
    obtain rfl := lit0 h11
    obtain rfl := hidden_nil (.inl rfl) h10
    rfl
  subst ht7
  obtain ⟨rfl, e1⟩ := toRun (by decide +kernel) h1
  obtain ⟨rfl, e2⟩ := toRun (by decide +kernel) h2
  obtain ⟨rfl, e3⟩ := toRun (by decide +kernel) h3
  obtain ⟨rfl, e4⟩ := toRun (by decide +kernel) h4
  obtain ⟨rfl, e5⟩ := toRun (by decide +kernel) h5
  have e7 := (toRun (by decide +kernel) h7).2
  rw [Pkg17Styling01.run_lit1] at e5
  obtain ⟨hgt, rfl⟩ := Pkg17Styling01.ch_some.mp e5
  have hx : X .program (p4 + 1) = some p6 ∧ t6 = [.ext .program (p4 + 1) p6] := by
    generalize hr : some (p6, Γ6, t6) = r at h6
    cases h6 with
    | ext =>
      cases hx : X .program (p4 + 1) with
      | none => rw [hx] at hr; cases hr
      | some m => rw [hx] at hr; cases hr; exact ⟨rfl, rfl⟩
  obtain ⟨hx, rfl⟩ := hx
  have hstart : run C.S (startE .script) i = some (p4 + 1) := by
    unfold startE
    simp only [Tag.text]
    rw [Pkg17Styling01.run_seq (by decide +kernel), e1, Option.bind_some, Pkg17Styling01.run_seq (by decide +kernel), e2,
      Option.bind_some, Pkg17Styling01.run_seq (by decide +kernel), e3, Option.bind_some, Pkg17Styling01.run_seq (by decide +kernel), e4,
      Option.bind_some, Pkg17Styling01.run_lit1, e5]
  obtain ⟨u, ⟨ho, -⟩, -, hu⟩ := (start_iff _ _ _).mp hstart
  obtain ⟨-, h8, h9⟩ := attrs_tree h4 rfl hgt
  have h10 := h9 fun t ht => child_ok hk (by simp [ht])
  have hp1 : p1 = i + 7 := by
    rw [Pkg17Styling01.run_lit] at e1
    unfold litStep at e1; split at e1 <;> cases e1; rfl
  have hp2 : p2 = p1 := by
    rw [Pkg17Styling01.run_not (by decide +kernel)] at e2
    split at e2 <;> cases e2; rfl
  refine ⟨p4, p6, p3, ho, ?_, hgt, ?_, hx, e7, ?_, ?_⟩
  · rw [← hp1, ← hp2]; exact (Pkg17Styling01.ws_iff _ _).mp e3
  · have : (script C (.node 9 i j ([] ++ ([] ++ ([] ++ (t4 ++ ([] ++ ([.ext .program (p4 + 1) p6] ++ []))))))) hk).attributes =
        t4.filterMap (attrD C) := by
      rw [script_eq]
      have hs : ∀ (x : {c : PNode // c ∈ ([] ++ ([] ++ ([] ++ (t4 ++ ([] ++ ([PNode.ext .program (p4 + 1) p6] ++ []))))) : Forest) ∧ [Label.nt NT.ComponentStaticAttribute].contains c.label = true}),
          staticAttr C x.1 (child_ok hk x.2.1) = attrD C x.1 := fun x => by
        unfold attrD; rw [dite_eq_left (child_ok hk x.2.1)]
      simp only [hs]
      rw [picks_filterMap]
      congr 1
      simp only [List.nil_append, List.append_nil, List.filter_append]
      rw [List.filter_eq_self.mpr fun t ht => by rw [h8 t ht]; rfl]
      simp [PNode.label]
    rw [this]; exact h10
  · rw [script_eq]
    have hn : ∀ (x : {c : PNode // c ∈ ([] ++ ([] ++ ([] ++ (t4 ++ ([] ++ ([PNode.ext .program (p4 + 1) p6] ++ []))))) : Forest) ∧ [Label.ext .program].contains c.label = true}),
        x.1 = .ext .program (p4 + 1) p6 := by
      rintro ⟨x, hx, hl⟩
      simp only [List.nil_append, List.append_nil, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [h8 x hx] at hl; simp at hl
      · exact hx
    rw [hn]; rfl
  · rw [script_eq]

/-! ## The items of a component -/

theorem mem_picks {ls : List Label} : ∀ {cs : Forest} {t : PNode} (h1 : t ∈ cs) (h2 : ls.contains t.label = true),
    ⟨t, h1, h2⟩ ∈ picks ls cs := by
  intro cs
  induction cs with
  | nil => intro t h1; cases h1
  | cons d ds ih =>
    intro t h1 h2
    unfold picks
    simp only
    by_cases hd : t = d
    · subst hd; rw [dite_eq_left h2]; exact List.mem_cons_self
    · have h3 : t ∈ ds := by simpa [hd] using h1
      split
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, ih h3 h2, rfl⟩)
      · exact List.mem_map.mpr ⟨_, ih h3 h2, rfl⟩

/-- **The items of an accepted component** (sec-component-syntax): the source text is one repetition of
    items with the nodes `cs`; the scripts and the styles of the component are the nodes `ScriptElement`
    and `StyleElement` among them. -/
theorem component_items (h : construct C X = some c) : ∃ root cs Γ', Source C X c root cs ∧
    MatchT grammar C.S X (.star componentItem) 0 [] (some (C.S.size, Γ', cs)) ∧
    (∀ s, s ∈ c.scripts ↔ ∃ i j us, ∃ hk : Ok (.node 9 i j us), PNode.node 9 i j us ∈ cs ∧ s = script C (.node 9 i j us) hk) ∧
    (∀ s, s ∈ c.styles ↔ ∃ i j us, ∃ hk : Ok (.node 13 i j us), PNode.node 13 i j us ∈ cs ∧ s = style C (.node 13 i j us) hk) := by
  obtain ⟨ts, hts, hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨Γ, hI⟩ := forestOf_some (len := C.S.size) hts
  have hm := interp_sound hI
  obtain ⟨-, Γ₁, us, rfl, hstar⟩ := ref_vis Pkg17Styling01.component_rule goal_visible hm
  have ht := Pkg02Markup03.matched_tree hm _ (List.mem_singleton.mpr rfl)
  unfold build at hb
  simp only at hb
  split at hb
  · rename_i hk
    refine ⟨.node goal 0 C.S.size us, us, Γ₁, ⟨?_, hk, fun t ht => .child .root ht, ?_, ?_, ?_⟩, hstar, ?_, ?_⟩
    · exact fun t hp => Pkg02Markup03.part_ok ht (by simp [PNode.label, Pkg02Markup03.tails]; decide) hp
    · obtain ⟨-, _, ks, he, hm⟩ := ref_vis (show grammar.rules[goal]? = some rule6 from Pkg09ControlFlow01.r6) goal_visible hm
      cases he
      exact Pkg02Markup03.items_of hm rfl
    · rw [← Option.some.inj hb, component]
      simp only
      rw [Pkg02Markup03.root_nodes hk]
    · intro e he
      rw [← Option.some.inj hb, component] at he
      simp only at he
      rw [Pkg02Markup03.root_nodes hk] at he
      obtain ⟨n, hn, he⟩ := List.mem_filterMap.mp he
      split at he
      · split at he
        · cases he; exact hn
        · cases he
      · cases he
    · intro s
      rw [← Option.some.inj hb, component]
      simp only [List.mem_filterMap]
      constructor
      · rintro ⟨⟨t, hmem, _⟩, _, hs⟩
        split at hs
        · rename_i hl
          cases hs
          cases t with
          | ext => cases hl
          | node n i j vs =>
            have : n = 9 := by simpa [PNode.label] using hl
            subst this
            exact ⟨i, j, vs, _, by simpa using hmem, rfl⟩
        · cases hs
      · rintro ⟨i, j, vs, hk', hmem, rfl⟩
        have hl : [Label.nt NT.ScriptElement, .nt NT.StyleElement, .nt NT.Node].contains (PNode.node 9 i j vs).label = true := by
          simp [PNode.label]
        exact ⟨⟨_, hmem, hl⟩, mem_picks hmem hl, ite_eq_left rfl⟩
    · intro s
      rw [← Option.some.inj hb, component]
      simp only [List.mem_filterMap]
      constructor
      · rintro ⟨⟨t, hmem, _⟩, _, hs⟩
        split at hs
        · rename_i hl
          cases hs
          cases t with
          | ext => cases hl
          | node n i j vs =>
            have : n = 13 := by simpa [PNode.label] using hl
            subst this
            exact ⟨i, j, vs, _, by simpa using hmem, rfl⟩
        · cases hs
      · rintro ⟨i, j, vs, hk', hmem, rfl⟩
        have hl : [Label.nt NT.ScriptElement, .nt NT.StyleElement, .nt NT.Node].contains (PNode.node 13 i j vs).label = true := by
          simp [PNode.label]
        exact ⟨⟨_, hmem, hl⟩, mem_picks hmem hl, ite_eq_left rfl⟩
  · cases hb

/-- Where the items of the component reach `t` before its end, an item of the tree begins there. -/
theorem item_at {a t : Nat} (ht : ItemsTo S X a t) (hs : t < S.size) : ∀ {Γ' cs},
    MatchT grammar S X (.star componentItem) a [] (some (S.size, Γ', cs)) →
    ∃ cs1 cs2 j us Γ₁ Γ₂, cs = cs1 ++ us ++ cs2 ∧ MatchT grammar S X componentItem t [] (some (j, Γ₁, us)) ∧
      MatchT grammar S X (.star componentItem) j Γ₁ (some (S.size, Γ₂, cs2)) := by
  induction ht with
  | @refl i =>
    intro Γ' cs h
    generalize hr : some (S.size, Γ', cs) = r at h
    cases h with
    | starDone => cases hr; omega
    | @starStep _ _ _ j Γ₁ ts r h1 h2 =>
      obtain ⟨p, hp, hr⟩ := Option.map_eq_some_iff.mp hr.symm
      obtain ⟨p1, p2, p3⟩ := p
      cases hr
      subst hp
      exact ⟨[], _, _, _, _, _, rfl, h1, h2⟩
  | @step i j k h1 _ ih =>
    intro Γ' cs h
    generalize hr : some (S.size, Γ', cs) = r at h
    cases h with
    | starDone h2 => cases h1.det h2.toMatch
    | @starStep _ _ _ j Γ₁ ts r h2 h3 =>
      obtain ⟨p, hp, hr⟩ := Option.map_eq_some_iff.mp hr.symm
      obtain ⟨p1, p2, p3⟩ := p
      cases hr
      subst hp
      have h4 := h1.det h2.toMatch
      simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      obtain ⟨cs1, cs2, j', us, Γ₂, Γ₃, rfl, h5, h6⟩ := ih hs h3
      exact ⟨ts ++ cs1, cs2, j', us, Γ₂, Γ₃, by simp, h5, h6⟩

end SvelteSyntax.Pkg01SourceText07
