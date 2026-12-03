/-
  Annex D.8 (SvelteStyle): typed literals in the template of the corrected analysis
  (sec-possibleattributevalues step 1 and step 3.a, css.analysis.attribute-values-falsy). The
  model's `GExpr` has String literals; a table `lits` gives the JavaScript value of the literals
  that are not strings (`0`, `false`, `0n`, ...), so that the corrected Gather of the executable
  (`pruneFixWith`, `css-full`) and the soundness theorems see `{0 && 'x'}` as the specification
  does. With the empty table it is `pruneFix` (`pruneFixWith_nil`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.FullSiblings

namespace SvelteStyle

/-- The model's expressions with the values of their literals taken from `lits` (the String
    itself when a literal is not in the table) (sec-possibleattributevalues step 1). -/
def GExpr.toJWith (lits : List (String × JsPrim)) : GExpr → GExprJ
  | .lit s => .lit ((lits.lookup s).getD (.str s))
  | .cond a b => .cond (a.toJWith lits) (b.toJWith lits)
  | .and_ a b => .and_ (a.toJWith lits) (b.toJWith lits)
  | .or_ a b => .or_ (a.toJWith lits) (b.toJWith lits)
  | .arr xs => .arr (xs.attach.map fun ⟨x, _⟩ => x.toJWith lits)
  | .obj k => .obj k
  | .other => .other

theorem toJWith_nil : ∀ g : GExpr, g.toJWith [] = g.toJ
  | .lit s => by simp [GExpr.toJWith, GExpr.toJ]
  | .cond a b => by simp [GExpr.toJWith, GExpr.toJ, toJWith_nil a, toJWith_nil b]
  | .and_ a b => by simp [GExpr.toJWith, GExpr.toJ, toJWith_nil a, toJWith_nil b]
  | .or_ a b => by simp [GExpr.toJWith, GExpr.toJ, toJWith_nil a, toJWith_nil b]
  | .arr xs => by
    simp only [GExpr.toJWith, GExpr.toJ, GExprJ.arr.injEq]
    apply List.map_congr_left
    intro ⟨x, hx⟩ _
    exact toJWith_nil x
  | .obj k => by simp [GExpr.toJWith, GExpr.toJ]
  | .other => by simp [GExpr.toJWith, GExpr.toJ]

/-- The corrected Gather with typed literals (sec-possibleattributevalues). -/
def gatherFixWith (lits : List (String × JsPrim)) (isClass nested : Bool) (g : GExpr) :
    Option (List String) :=
  gatherStr isClass nested (g.toJWith lits)

/-- The possible values of a chunk with typed literals (sec-possibleattributevalues). -/
def chunkValuesFixWith (lits : List (String × JsPrim)) (isClass : Bool) : Chunk → Option (List String)
  | .text s => some [s]
  | .expr g _ => (gatherFixWith lits isClass false g).map List.eraseDups

/-- PossibleAttributeValues(a) (sec-possibleattributevalues) with typed literals. -/
def possibleValuesFixWith (lits : List (String × JsPrim)) (isClass : Bool) (cs : List Chunk) :
    Option (List String) :=
  let r := cs.foldl (fun (acc : Option (List String × List String)) k =>
    match acc, chunkValuesFixWith lits isClass k with
    | some (possible, prev), some cur => pavStep possible prev cur
    | _, _ => none) (some ([], []))
  r.map fun (possible, prev) => possible ++ prev

/-- The corrected analysis with typed literals (sec-css-selector-analysis). -/
def AParams.fixWith (lits : List (String × JsPrim)) : AParams :=
  ⟨possibleSiblingsFix, possibleValuesFixWith lits⟩

/-- PruneStyleSheet as the specification now states it, with typed literals
    (sec-prunestylesheet). -/
def pruneFixWith (lits : List (String × JsPrim)) (sheet : List Item) (t : List Node)
    (fuel : Nat := defaultFuel) (sx : Bool := true) : Marks :=
  pruneP (AParams.fixWith lits) sheet t fuel sx

theorem possibleValuesFixWith_nil : possibleValuesFixWith [] = possibleValuesFix := by
  funext isClass cs
  have hc : chunkValuesFixWith [] isClass = chunkValuesFix isClass := by
    funext k
    cases k <;> simp [chunkValuesFixWith, chunkValuesFix, gatherFixWith, gatherFix, toJWith_nil]
  simp only [possibleValuesFixWith, possibleValuesFix, hc]
  rfl

/-- With no typed literal, the analysis is `pruneFix`. -/
theorem pruneFixWith_nil (sheet : List Item) (t : List Node) (fuel : Nat) (sx : Bool) :
    pruneFixWith [] sheet t fuel sx = pruneFix sheet t fuel sx := by
  simp only [pruneFixWith, pruneFix, AParams.fixWith, AParams.fix, possibleValuesFixWith_nil]

/-! ## Soundness under ECMAScript -/

/-- The oracle is faithful to ECMAScript for the expressions Gather inspects, the literals having
    the values of `lits` (sec-attribute-runtime-client, ECMA-262 sec-binary-logical-operators,
    sec-conditional-operator). -/
def JsFaithfulWith (lits : List (String × JsPrim)) (O : AttrOracle) : Prop :=
  ∀ g w, O.val g w → ∃ v, EvalJ (g.toJWith lits) v ∧ v.nullish = false ∧ v.toStr = w

/-- **Theorem (`PAVSoundG` for the corrected PossibleAttributeValues with typed literals,
    sec-possibleattributevalues).** Under an oracle faithful to ECMAScript, every attribute other
    than `class` whose value is a single expression is over-approximated; in particular
    `title={0 && 'x'}`, whose value is `"0"` (css.analysis.attribute-values-falsy). -/
theorem pavSoundFixWith_single (lits : List (String × JsPrim)) (O : AttrOracle)
    (hJ : JsFaithfulWith lits O) (as : List Attr)
    (h : ∀ n cs, Attr.attr n (.chunks cs) ∈ as → ciEq n "class" = false ∧ ∃ g rt, cs = [.expr g rt]) :
    PAVSoundG (possibleValuesFixWith lits) O as := by
  intro n cs hm w hw m e ci ht
  obtain ⟨hcl, g, rt, rfl⟩ := h n cs hm
  rw [hcl]
  cases hw with
  | expr hv hw' =>
    cases hw'
    rename_i v
    simp only [String.append_empty] at ht
    rcases hpv : possibleValuesFixWith lits false [.expr g rt] with _ | ws
    · trivial
    · simp only [List.any_eq_true]
      refine ⟨v, ?_, ht⟩
      cases hga : gatherFixWith lits false false g with
      | none => simp [possibleValuesFixWith, chunkValuesFixWith, hga] at hpv
      | some vs =>
        have hvs : v ∈ vs.eraseDups := by
          refine List.mem_eraseDups.mpr ?_
          obtain ⟨x, hev, hn, rfl⟩ := hJ g v hv
          exact gatherStr_sound false hev hn vs hga
        simp only [possibleValuesFixWith, List.foldl_cons, List.foldl_nil, chunkValuesFixWith, hga,
          Option.map_some, pavStep, List.isEmpty_nil, Bool.not_true, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, List.nil_append] at hpv
        split at hpv
        all_goals
          simp at hpv
          obtain ⟨a, b, ⟨_, rfl, rfl⟩, rfl⟩ := hpv
          cases hend : endsWs v <;> simp [hvs, hend]

/-- **Theorem (pruning is sound under ECMAScript, sec-prunestylesheet).** For a template made of
    elements and text whose attribute expressions, outside `class`, are single expressions, an
    oracle faithful to ECMAScript with the literals of `lits`, any complex selector of the extended
    fragment (sibling combinators included) that matches an element of a document made of a
    possible render is kept by the corrected analysis with typed literals: no hypothesis on the
    analysis remains. -/
theorem prune_sound_flat_js (lits : List (String × JsPrim)) (O : AttrOracle)
    (hJ : JsFaithfulWith lits O) (o : Opq TRef) (t : List Node) (hflat : flatList t = true)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hA : ∀ x ∈ elements t, attrsCore x.node.attrs = true ∧ ∀ n cs, Attr.attr n (.chunks cs) ∈ x.node.attrs →
      ciEq n "class" = false ∧ ∃ g rt, cs = [.expr g rt])
    (F : List (Tree TRef)) (hF : RendersC O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneFixWith lits sheet t fuel sx).used :=
  prune_sound_ext (AParams.fixWith lits) O o t sheet sel block hrule c hc hne hok hab
    (fun x hx => ⟨(hA x hx).1, pavSoundFixWith_single lits O hJ _ (hA x hx).2⟩) F hF top htop htopb
    req hreq (fun _ => sibHypDoc_flat O t hflat F hF top htop) p hp hm fuel sx

end SvelteStyle
