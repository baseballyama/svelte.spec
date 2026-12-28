/-
  Annex D.6 (SvelteRender), package 00-front-21: the compilation keeps the names that ECMA-262 reads from a tree, and
  its output has no rune: what the static functions of `Pkg00Front21Info` give for the output of `comp`.
-/
import SvelteRender.Pkg00Front21Eval
import SvelteRender.Pkg00Front21Compile

namespace SvelteRender.Pkg00Front21

open SvelteCore (Span JsLiteral Ident VarKind Rune)
open SvelteStatic.Es (Key FnKind MethodKind)

/-! ## With `Info.js`, nothing is a rune -/

@[simp] theorem js_kind (x : String) (sp : Span) : Info.js.kind x sp = .plain := rfl
@[simp] theorem js_priv (sp : Span) : Info.js.priv sp = .plain := rfl
@[simp] theorem js_suspends (sp : Span) : Info.js.suspends sp = false := rfl
@[simp] theorem js_tracks (sp : Span) : Info.js.tracks sp = false := rfl
@[simp] theorem js_used (sp : Span) : Info.js.used sp = false := rfl
@[simp] theorem js_checksEq (o : String) : Info.js.checksEq o = false := rfl

@[simp] theorem js_runeOf (f : J) : runeOf .js f = none := by
  unfold runeOf; split <;> simp [Info.js]

@[simp] theorem js_initRune (i : List J) : initRune .js i = none := by
  unfold initRune; split <;> simp [signalRune]

@[simp] theorem js_loggedOf (f : J) : loggedOf .js f = none := by
  unfold loggedOf; split <;> simp [Info.js, Info.devClient]

@[simp] theorem js_ctorField (o : AsgOp) (t v : J) : ctorField .js o t v = none := by
  unfold ctorField; split <;> simp [signalRune]

@[simp] theorem js_ctorStmts (b : List J) : ctorStmts .js b = [] := by
  induction b with
  | nil => rfl
  | cons s ss ih => unfold ctorStmts; split <;> simp [ih]

@[simp] theorem js_ctorFields (m : J) : ctorFields .js m = [] := by
  unfold ctorFields; split <;> simp

@[simp] theorem js_ctorNames (ms : List J) : ctorNames .js ms = [] := by
  induction ms with
  | nil => rfl
  | cons s ss ih => simp [ctorNames, ih]

@[simp] theorem js_alwaysPut (t : J) : alwaysPut .js t = false := by
  unfold alwaysPut; split <;> simp

@[simp] theorem repeats_nil (st : Bool) (k : Key) (ke v : List J) : repeats [] st k ke v = false := by
  unfold repeats; split <;> simp

/-! ## The shape of the output -/

@[simp] theorem compL_isEmpty (κ : Info) (m : CM) (es : List J) : (compL κ m es).isEmpty = es.isEmpty := by
  cases es <;> simp [compL]

@[simp] theorem compL_length (κ : Info) (m : CM) (es : List J) : (compL κ m es).length = es.length := by
  induction es <;> simp [compL, *]

/-- A node that is none of the forms that the static functions look at. -/
def neutral (e : J) : Prop :=
  isSpread e = false ∧ isHole e = false ∧ isRest e = false ∧ hoisted e = false ∧ isDefault e = false ∧
    lexOf e = [] ∧ varOf e = [] ∧ boundOf e = [] ∧ declOf e = [] ∧ privOf .js e = []

theorem compRune_neutral (κ : Info) (r : Rune) (sp : Span) (as : List J) (i : J) : neutral (compRune κ r sp as i) := by
  cases r <;> simp only [compRune] <;> repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem compAssign_neutral (κ : Info) (m : CM) (o : AsgOp) (ck : Bool) (t v : J) (sp : Span) :
    neutral (comp κ m (.assign o ck t v sp)) := by
  simp only [comp]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem compCall_neutral (κ : Info) (m : CM) (f : J) (as : List J) (o : Bool) (sp : Span) :
    neutral (comp κ m (.call f as o sp)) := by
  simp only [comp]
  repeat' split
  all_goals first | exact compRune_neutral .. | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem compMember_neutral (κ : Info) (m : CM) (o : J) (k : Key) (ke : List J) (opt : Bool) (sp : Span) :
    neutral (comp κ m (.member o k ke opt sp)) := by
  simp only [comp]
  repeat' split
  case isTrue h =>
    cases o <;> first | exact compCall_neutral .. | exact absurd h (by simp [isCall])
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[simp] theorem isSpread_comp (κ : Info) (m : CM) (e : J) : isSpread (comp κ m e) = isSpread e := by
  cases e
  case assign => exact (compAssign_neutral ..).1
  case call => exact (compCall_neutral ..).1
  case member => exact (compMember_neutral ..).1
  all_goals simp only [comp] <;> (repeat' split) <;> rfl

@[simp] theorem isHole_comp (κ : Info) (m : CM) (e : J) : isHole (comp κ m e) = isHole e := by
  cases e
  case assign => exact (compAssign_neutral ..).2.1
  case call => exact (compCall_neutral ..).2.1
  case member => exact (compMember_neutral ..).2.1
  all_goals simp only [comp] <;> (repeat' split) <;> rfl

@[simp] theorem isRest_comp (κ : Info) (m : CM) (e : J) : isRest (comp κ m e) = isRest e := by
  cases e
  case assign => exact (compAssign_neutral ..).2.2.1
  case call => exact (compCall_neutral ..).2.2.1
  case member => exact (compMember_neutral ..).2.2.1
  all_goals simp only [comp] <;> (repeat' split) <;> rfl

@[simp] theorem hoisted_comp (κ : Info) (m : CM) (e : J) : hoisted (comp κ m e) = hoisted e := by
  cases e
  case assign => exact (compAssign_neutral ..).2.2.2.1
  case call => exact (compCall_neutral ..).2.2.2.1
  case member => exact (compMember_neutral ..).2.2.2.1
  all_goals simp only [comp] <;> (repeat' split) <;> rfl

@[simp] theorem isDefault_comp (κ : Info) (m : CM) (e : J) : isDefault (comp κ m e) = isDefault e := by
  cases e
  case assign => exact (compAssign_neutral ..).2.2.2.2.1
  case call => exact (compCall_neutral ..).2.2.2.2.1
  case member => exact (compMember_neutral ..).2.2.2.2.1
  case case => simp [comp, isDefault]
  all_goals simp only [comp] <;> (repeat' split) <;> rfl

theorem findIdx_comp (κ : Info) (m : CM) (es : List J) :
    (compL κ m es).findIdx isDefault = es.findIdx isDefault := by
  induction es <;> simp [compL, List.findIdx_cons, *]

mutual

theorem boundOf_comp (κ : Info) (e : J) : boundOf (comp κ .decl e) = boundOf e := by
  cases e
  case objPat ps _ => simp only [comp, boundOf, boundL_comp κ ps]
  case arrPat ps _ => simp only [comp, boundOf, boundL_comp κ ps]
  case patProp _ _ t _ => simp only [comp, boundOf, boundOf_comp κ t]
  case defVal t _ _ => simp only [comp, boundOf, boundOf_comp κ t]
  case rest t _ => simp only [comp, boundOf, boundOf_comp κ t]
  case assign => exact (compAssign_neutral ..).2.2.2.2.2.2.2.1
  case call => exact (compCall_neutral ..).2.2.2.2.2.2.2.1
  case member => exact (compMember_neutral ..).2.2.2.2.2.2.2.1
  all_goals simp only [comp] <;> (repeat' split) <;> rfl

theorem boundL_comp (κ : Info) : (es : List J) → boundL (compL κ .decl es) = boundL es
  | [] => rfl
  | e :: es => by simp only [compL, boundL, boundOf_comp κ e, boundL_comp κ es]

end

theorem declOf_comp (κ : Info) (m : CM) (e : J) : declOf (comp κ m e) = declOf e := by
  cases e
  case assign => exact (compAssign_neutral ..).2.2.2.2.2.2.2.2.1
  case call => exact (compCall_neutral ..).2.2.2.2.2.2.2.2.1
  case member => exact (compMember_neutral ..).2.2.2.2.2.2.2.2.1
  case declarator =>
    simp only [comp]
    split <;> simp [declOf, boundOf_comp]
  all_goals simp only [comp] <;> (repeat' split) <;> rfl

@[simp] theorem declL_comp (κ : Info) (m : CM) (es : List J) : declL (compL κ m es) = declL es := by
  induction es <;> simp [compL, declL, declOf_comp, *]

theorem headVars_comp (κ : Info) (h : Option HeadDecl) (l : J) :
    headVars h (comp κ (if h.isSome then .decl else .norm) l) = headVars h l := by
  cases h <;> simp [headVars, boundOf_comp]

theorem headLex_comp (κ : Info) (h : Option HeadDecl) (l : J) :
    headLex h (comp κ (if h.isSome then .decl else .norm) l) = headLex h l := by
  cases h <;> simp [headLex, boundOf_comp]

mutual

theorem varOf_comp (κ : Info) (m : CM) (e : J) : varOf (comp κ m e) = varOf e := by
  cases e
  case varDecl _ _ _ => simp only [comp, varOf, declL_comp]
  case block b _ => simp only [comp, varOf, varL_comp κ .norm b]
  case ifS _ a b _ => simp only [comp, varOf, varOf_comp κ .norm a, varL_comp κ .norm b]
  case forS i _ _ b _ => simp only [comp, varOf, varL_comp κ .norm i, varOf_comp κ .norm b]
  case forIn h l _ b _ => simp only [comp, varOf, headVars_comp, varOf_comp κ .norm b]
  case forOf _ h l _ b _ => simp only [comp, varOf, headVars_comp, varOf_comp κ .norm b]
  case whileS _ b _ => simp only [comp, varOf, varOf_comp κ .norm b]
  case doWhile b _ _ => simp only [comp, varOf, varOf_comp κ .norm b]
  case tryS b _ _ _ h _ _ f _ _ =>
    simp only [comp, varOf, varL_comp κ .norm b, varL_comp κ .norm h, varL_comp κ .norm f]
  case switch _ cs _ => simp only [comp, varOf, varL_comp κ .norm cs]
  case case _ b _ => simp only [comp, varOf, varL_comp κ .norm b]
  case labeled _ b _ => simp only [comp, varOf, varOf_comp κ .norm b]
  case assign => exact (compAssign_neutral ..).2.2.2.2.2.2.1
  case call => exact (compCall_neutral ..).2.2.2.2.2.2.1
  case member => exact (compMember_neutral ..).2.2.2.2.2.2.1
  all_goals simp only [comp] <;> (repeat' split) <;> rfl

theorem varL_comp (κ : Info) (m : CM) : (es : List J) → varL (compL κ m es) = varL es
  | [] => rfl
  | e :: es => by simp only [compL, varL, varOf_comp κ m e, varL_comp κ m es]

end

mutual

theorem lexOf_comp (κ : Info) (m : CM) (e : J) : lexOf (comp κ m e) = lexOf e := by
  cases e
  case varDecl _ _ _ => simp only [comp, lexOf, declL_comp]
  case case _ b _ => simp only [comp, lexOf, lexL_comp κ .norm b]
  case assign => exact (compAssign_neutral ..).2.2.2.2.2.1
  case call => exact (compCall_neutral ..).2.2.2.2.2.1
  case member => exact (compMember_neutral ..).2.2.2.2.2.1
  all_goals simp only [comp] <;> (repeat' split) <;> rfl

theorem lexL_comp (κ : Info) (m : CM) : (es : List J) → lexL (compL κ m es) = lexL es
  | [] => rfl
  | e :: es => by simp only [compL, lexL, lexOf_comp κ m e, lexL_comp κ m es]

end

/-! ## Private names -/

theorem privL_append (κ : Info) (a b : List J) : privL κ (a ++ b) = privL κ a ++ privL κ b := by
  induction a <;> simp [privL, *]

theorem privL_slots (ks : List (Key × Rune)) :
    privL .js (slotsJ ks) = ks.filterMap fun p => (publicOf p.1).map slot := by
  induction ks with
  | nil => rfl
  | cons p ks ih =>
    obtain ⟨k, r⟩ := p
    simp only [slotsJ, privL_append, ih, List.filterMap_cons]
    cases h : publicOf k <;> simp [accessorJ, privL, privOf]

mutual

/-- The private names that a class declares are those of its output: the signals of public state fields have names. -/
theorem privOf_comp (κ : Info) (m : CM) (e : J) : privOf .js (comp κ m e) = privOf κ e := by
  cases e
  case field st k ke v anon sp =>
    simp only [comp]
    cases hr : repeats m.pre st k ke v with
    | true =>
      have hv : v = [] := by simp [repeats] at hr; exact hr.1.2
      subst hv
      cases k <;> simp_all [repeats, publicOf, privOf, privL, initRune]
    | false =>
      cases st
      · cases h : initRune κ v with
        | none => simp [privOf, h]
        | some r => cases k <;> simp [privOf, h, publicOf, accessorJ, privL, storeOf]
      · simp [privOf]
  case method kind st k ke f sp =>
    have h : ctorFields κ (.method kind st k ke f noSpan) = ctorFields κ (.method kind st k ke f sp) := by
      cases kind <;> cases f <;> rfl
    simp only [comp, privOf, privL_append, privL_slots, privL, js_ctorFields, h]
    cases k <;> simp
  case group ms => simp only [comp, privOf, privL_comp κ m ms]
  case assign => exact (compAssign_neutral ..).2.2.2.2.2.2.2.2.2
  case call => exact (compCall_neutral ..).2.2.2.2.2.2.2.2.2
  case member => exact (compMember_neutral ..).2.2.2.2.2.2.2.2.2
  all_goals simp only [comp] <;> (repeat' split) <;> rfl

theorem privL_comp (κ : Info) (m : CM) : (es : List J) → privL .js (compL κ m es) = privL κ es
  | [] => rfl
  | e :: es => by simp only [compL, privL, privOf_comp κ m e, privL_comp κ m es]

end

end SvelteRender.Pkg00Front21
