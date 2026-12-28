/-
  Annex D.6 (SvelteRender), package 00-front-21: the output of the compilation has the meaning of the source text
  (conformance.compiler.module).

  `ev_comp`: for every node, every bound of the loops, every environment and every answer `κ` of the static semantics, the
  evaluation of `comp κ m e` as plain ECMAScript with calls of the runtime (`Info.js`) is the evaluation of `e` by the
  rules of this document. The two sides are equal trees: the same operations in the same order with the same values, for
  every type of values and every result of every operation, also inside each function that is created.
-/
import SvelteRender.Pkg00Front21Lemmas

namespace SvelteRender.Pkg00Front21

open SvelteCore (Span JsLiteral Ident VarKind Rune)
open SvelteStatic.Es (Key FnKind MethodKind)

variable {V : Type} [Dom V]

set_option hygiene false in
/-- The induction hypothesis for `e` in the mode `m`. -/
local macro "ih% " e:ident m:term:max m1:term:max m2:term:max : term =>
  `(@id (∀ ρ : Env V, ev .js n $m1 (comp κ $m2 $e) ρ = ev κ n $m $e ρ) (ev_comp κ n $e $m rfl))
set_option hygiene false in
local macro "nn% " e:ident : term => `(ih% $e .norm .norm .norm)
set_option hygiene false in
local macro "dd% " e:ident : term => `(ih% $e .decl .decl .decl)

mutual

theorem ev_comp (κ : Info) (n : Nat) (e : J) : ∀ (m : Mode V), m.simple = true → ∀ ρ : Env V,
    ev .js n m.js (comp κ m.cm e) ρ = ev κ n m e ρ := by
  cases e
  case ident x sp =>
    intro m hm ρ
    have hv : ∀ m : Mode V, (match m with | .decl | .derivedD | .stateD _ => False | _ => True) → ev .js n m (match κ.kind x sp with
        | .plain => J.ident x sp
        | k => .tgt false [] (getJ (.ident x sp)) (writeJ k (.ident x sp) (.arg 0))) ρ = pure (varRef (κ.kind x sp) x ρ) := by
      intro m hm
      cases h : κ.kind x sp <;> simp only
      case plain => cases m <;> first | (simp only [ev, js_kind]; done) | exact hm.elim
      all_goals exact varTgt _ _ _ (by simp) ..
    cases m
    case derivedD | derivedEl => simp [Mode.simple] at hm
    case decl => simp only [Mode.js, Mode.cm, comp, ev]
    case stateD raw => simp only [Mode.js, Mode.cm, comp, ev, stateTgt]
    all_goals
      simp only [Mode.js, Mode.cm, comp]
      refine (hv _ trivial).trans ?_
      simp only [ev]
  case lit | this | newTarget | hole | importMeta | brk | cont | empty | debugger | undef | arg =>
    intro m hm ρ; simp only [comp, ev]
  case template qs es sp => intro m hm ρ; simp only [comp, ev, evStrs_comp κ n es]
  case tagged t qs es tsp sp => intro m hm ρ; simp only [comp, ev, nn% t, evArgs_comp κ n _ es]
  case array es sp => intro m hm ρ; simp only [comp, ev, evArgs_comp κ n _ es]
  case spread e sp => intro m hm ρ; simp only [comp, ev, nn% e]
  case object ps sp => intro m hm ρ; simp only [comp, ev, evProps_comp κ n _ ps]
  case prop kind k ke v anon sp =>
    intro m hm ρ
    cases m <;> simp only [Mode.js, comp, ev]
    case into o =>
      have h1 := nn% v
      have h2 := ih% v .meth .meth .norm
      split <;> simp only [evVs_comp κ n ke, h1, h2]
  case func fi ps b sp =>
    intro m hm ρ
    cases m <;> simp only [Mode.js, comp, ev, boundL_comp, varL_comp, lexL_comp, evVs_comp κ n b, hoist_comp κ n b,
      evL_comp κ n b, @id (∀ (it : V) ρ, evElems .js n .decl it (compL κ .decl ps) ρ = evElems κ n .decl it ps ρ)
        fun it => evElems_comp κ n .decl rfl it ps]
  case cls d i inf s ms sp =>
    intro m hm ρ
    simp only [comp, ev, evVs_comp κ n s, privL_comp, js_ctorNames, evMembers_comp κ n _ _ ms]
  case field st k ke v anon sp =>
    intro m hm ρ
    cases m <;> simp only [Mode.js, Mode.cm, ev]
    case member F pre =>
      simp only [comp]
      have he : ev .js n (.member F []) (J.group []) ρ = pure unit := by simp only [ev, evMembers]; rfl
      cases hr : repeats pre st k ke v with
      | true => simp only [CM.pre, hr, ite_true, he]
      | false =>
        simp only [CM.pre, hr, Bool.false_eq_true, ite_false]
        cases hi : (if st then none else initRune κ v) with
        | none => simp only [ev, repeats_nil, Bool.false_eq_true, ite_false, js_initRune, ite_self, evVs_comp κ n ke,
            evVs_comp κ n v, compL_isEmpty]
        | some r =>
          have hs : ∀ ρ : Env V, (do let x ← ev .js n .norm (signalJ r (.seq (compL κ .norm v) noSpan)) ρ; x.get) = (do
              signalOf r (lastV (← evVs κ n v ρ))) := fun ρ => by
            show out n (signalJ r (.seq (compL κ .norm v) noSpan)) ρ = _
            simp only [out_signalJ, out_seq, evVs_comp κ n v, bind_assoc, pure_bind]
          have h1 : ∀ ρ : Env V, evMembers .js n F [] [.field false (.privateName (storeOf k)) []
              [signalJ r (.seq (compL κ .norm v) noSpan)] false noSpan] ρ = (do
                let h ← op .protoOf [F]
                let f ← initFn [] [] (fun ρ => do signalOf r (lastV (← evVs κ n v ρ))) { ρ with home := h }
                let _ ← op (.field false false) [F, ρ.priv (storeOf k), f]
                pure ()) := fun ρ => by
            simp only [evMembers, ev, repeats_nil, Bool.false_eq_true, ite_false, js_initRune, evVs, hs,
              List.isEmpty_cons, bind_assoc, pure_bind, lastV_one, keyOf, bind_pure]
          cases hp : publicOf k <;>
            simp only [ev, evMembers_accessorJ, h1, List.nil_append, bind_assoc, pure_bind]
    all_goals
      obtain ⟨ms, h⟩ | h := comp_field κ _ st k ke v anon sp
      · refine (congrArg (ev .js n _ · ρ) h).trans ?_
        simp only [ev]
      · refine (congrArg (ev .js n _ · ρ) h).trans ?_
        simp only [ev]
  case method kind st k ke f sp =>
    intro m hm ρ
    cases m <;> simp only [Mode.js, comp, ev]
    case member F pre =>
      have h1 := ih% f .ctor .ctor .norm
      have h2 := ih% f .meth .meth .norm
      simp only [evMembers_slotsJ, evMembers, ev, js_ctorFields, ctorSlots, h1, h2, evVs_comp κ n ke, bind_assoc, pure_bind]
      cases st <;> split <;> simp only [bind_assoc, pure_bind, noSpan, ite_true, ite_false, Bool.false_eq_true] <;> rfl
  case staticBlock b sp =>
    intro m hm ρ
    cases m <;> simp only [Mode.js, comp, ev, varL_comp, lexL_comp, hoist_comp κ n b, evL_comp κ n b]
  case unary o e sp => intro m hm ρ; simp only [comp, ev, nn% e]
  case update inc pre t sp => intro m hm ρ; simp only [comp, ev, nn% t]
  case binary o a b sp =>
    intro m hm ρ
    simp only [comp]
    split <;> rename_i h <;> simp only [ev, evVs, h, js_checksEq, nn% a, nn% b, bind_assoc, pure_bind, ite_true, ite_false,
      Bool.false_eq_true]
  case logical o a b sp => intro m hm ρ; simp only [comp, ev, nn% a, nn% b]
  case privIn x e nsp sp => intro m hm ρ; simp only [comp, ev, nn% e]
  case assign o ck t v sp =>
    intro m hm ρ
    simp only [comp, ev]
    cases hc : ctorField κ o t v with
    | some p =>
      obtain ⟨k, r⟩ := p
      have hs : ∀ ρ : Env V, (do let x ← ev .js n .norm (signalJ r (comp κ .norm v)) ρ; x.get) = (do
          let x ← ev κ n .norm v ρ
          signalOf r (← x.get)) := fun ρ => by
        show out n (signalJ r (comp κ .norm v)) ρ = _
        rw [out_signalJ]
        simp only [out, nn% v, bind_assoc]
      have hs2 (β : Type) (f : V → M V β) (ρ : Env V) : (do
          let x ← ev .js n .norm (signalJ r (comp κ .norm v)) ρ
          let y ← x.get
          f y) = (do
          let x ← ev κ n .norm v ρ
          let y ← x.get
          let z ← signalOf r y
          f z) := by
        have := congrArg (· >>= f) (hs ρ)
        simpa only [bind_assoc] using this
      simp only [ev, thisPriv, js_ctorField, js_used, js_priv, Bool.or_false, Bool.false_and, Bool.false_eq_true,
        ite_false, bind_assoc, pure_bind, val_get, fieldRef, privRef, RefD.of, hs2]
    | none =>
      cases o with
      | eq => simp only [ev, js_ctorField, js_used, Bool.or_false, nn% t, nn% v]
      | arith o => simp only [ev, js_ctorField, js_used, Bool.or_false, nn% t, nn% v]
      | logic o =>
        cases ha : alwaysPut κ t with
        | false => simp only [ev, js_ctorField, js_used, js_alwaysPut, Bool.or_false, nn% t, nn% v, Bool.false_eq_true,
            ite_false]
        | true =>
          have ht : ∃ d : RefD V, ev κ n .norm t ρ = pure d := by
            cases t <;> simp only [alwaysPut, Bool.false_eq_true] at ha
            exact ⟨_, by simp only [ev]; rfl⟩
          obtain ⟨d, hd⟩ := ht
          simp only [ev, js_ctorField, js_used, Bool.or_false, nn% t, nn% v, ite_true, hd, pure_bind, bind_assoc]
          congr 1; funext x
          split <;> simp only [bind_assoc, pure_bind, val_get]
  case cond c a b sp => intro m hm ρ; simp only [comp, ev, nn% c, nn% a, nn% b]
  case call f as o sp =>
    intro m hm ρ
    have hi := ih% f .inspected .norm .inspected
    have hr : ∀ r (ρ : Env V), ev .js n .norm (compRune κ r sp (compL κ .norm as) (comp κ .inspected f)) ρ = (do
        pure (val (← callRune κ r sp (evVs κ n as) (fun ρ => do
          let l ← op .listNew []
          evArgs κ n l as ρ
          op .array [l]) (fun ρ => do (← ev κ n .inspected f ρ).get) ρ))) := fun r ρ => by
      have h := out_compRune κ n r sp (compL κ .norm as) (comp κ .inspected f) ρ (evVs κ n as) (fun ρ => do
          let l ← op .listNew []
          evArgs κ n l as ρ
          op .array [l]) (fun ρ => do (← ev κ n .inspected f ρ).get)
        (fun ρ => by simp only [out_seq, evVs_comp κ n as]) (fun ρ => by simp only [out_array, evArgs_comp κ n _ as])
        (fun ρ => by simp only [out, hi])
      rw [← h]
      exact compRune_val ..
    have hc : ∀ m : Mode V, (match m with | .inspected => False | _ => True) → ev .js n m (match runeOf κ f with
        | some r => compRune κ r sp (compL κ .norm as) (comp κ .inspected f)
        | none => match loggedOf κ f with
          | some p => .callVia p (comp κ .norm f) (compL κ .norm as) o
          | none => .call (comp κ .norm f) (compL κ .norm as) o sp) ρ = ev κ n .norm (.call f as o sp) ρ := by
      intro m hm
      cases h : runeOf κ f with
      | some r =>
        refine (compRune_mode κ n r sp _ _ m hm ρ).trans ?_
        simp only [hr, ev, h]
      | none =>
        cases hl : loggedOf κ f with
        | some p => simp only [ev, h, hl, nn% f, evArgs_comp κ n _ as]
        | none =>
          cases m <;> first
            | exact hm.elim
            | simp only [ev, h, hl, nn% f, evArgs_comp κ n _ as, js_runeOf, js_loggedOf]
    cases m
    case inspected => simp only [Mode.js, Mode.cm, comp, ev, evArgs_comp κ n _ as, bind_assoc]
    case derivedD | derivedEl => simp [Mode.simple] at hm
    all_goals
      simp only [Mode.js, Mode.cm, comp]
      refine (hc _ trivial).trans ?_
      simp only [ev]
  case new f as sp => intro m hm ρ; simp only [comp, ev, nn% f, evArgs_comp κ n _ as]
  case superCall as ssp sp => intro m hm ρ; simp only [comp, ev, evArgs_comp κ n _ as]
  case member o k ke opt sp =>
    intro m hm ρ
    have hv : ∀ m : Mode V, (match m with | .inspected => False | _ => True) → ev .js n m (match k with
        | .privateName x => match κ.priv sp with
          | .plain => J.member (comp κ .norm o) k (compL κ .norm ke) opt sp
          | kind => .tgt opt [comp κ .norm o] (getJ (.member (.arg 0) (.privateName x) [] false noSpan))
              (writeJ kind (.member (.arg 1) (.privateName x) [] false noSpan) (.arg 0))
        | k => .member (comp κ .norm o) k (compL κ .norm ke) opt sp) ρ = ev κ n .norm (.member o k ke opt sp) ρ := by
      intro m hm
      have hp : ev .js n m (.member (comp κ .norm o) k (compL κ .norm ke) opt sp) ρ =
          ev .js n .norm (.member (comp κ .norm o) k (compL κ .norm ke) opt sp) ρ := by
        cases m <;> first | exact hm.elim | simp only [ev]
      cases k with
      | privateName x =>
        cases h : κ.priv sp
        case plain => refine hp.trans ?_; simp only [ev, nn% o, js_priv, h]
        all_goals
          have ht := fun b => fieldTgt (V := V) n _ (show κ.priv sp ≠ .plain by rw [h]; simp) x b ρ
          simp only [h, out] at ht
          simp only [ev, evVs, nn% o, h, bind_assoc, pure_bind, lastV_one, List.isEmpty_cons, Bool.false_eq_true,
            ite_false, ht]
          rfl
      | _ => refine hp.trans ?_; simp only [ev, nn% o, evVs_comp κ n ke]
    cases m
    case inspected =>
      simp only [Mode.js, Mode.cm, comp, ev]
      split
      · exact (ih% o .inspected .norm .inspected) ρ
      · simp only [ev]
    case derivedD | derivedEl => simp [Mode.simple] at hm
    all_goals
      simp only [Mode.js, Mode.cm, comp]
      refine (hv _ trivial).trans ?_
      simp only [ev]
  case superMember k ke ssp sp => intro m hm ρ; simp only [comp, ev, evVs_comp κ n ke]
  case chain e sp => intro m hm ρ; simp only [comp, ev, nn% e]
  case seq es sp => intro m hm ρ; simp only [comp, ev, evVs_comp κ n es]
  case yield d e sp => intro m hm ρ; simp only [comp, ev, evVs_comp κ n e]
  case await e sp =>
    intro m hm ρ
    simp only [comp]
    cases h : κ.suspends sp <;> cases h' : κ.tracks sp <;> simp only [ev, evVs, h, h', js_suspends, js_tracks, nn% e, bind_assoc,
      pure_bind, ite_true, ite_false, Bool.false_eq_true, val_get]
  case importCall as sp => intro m hm ρ; simp only [comp, ev, evArgs_comp κ n _ as]
  case objPat ps sp =>
    intro m hm ρ
    have ih := fun v l => evPats_comp κ n m hm v l ps
    cases m <;> simp only [Mode.js, Mode.cm] at ih ⊢ <;> first
      | (simp [Mode.simple] at hm; done)
      | simp only [comp, ev, ih]
  case arrPat es sp =>
    intro m hm ρ
    have ih := fun it => evElems_comp κ n m hm it es
    cases m <;> simp only [Mode.js, Mode.cm] at ih ⊢ <;> first
      | (simp [Mode.simple] at hm; done)
      | simp only [comp, ev, ih]
  case patProp k ke t sp =>
    intro m hm ρ
    have ih := ev_comp κ n t m hm
    cases m <;> simp only [Mode.js, Mode.cm] at ih ⊢ <;> first
      | (simp [Mode.simple] at hm; done)
      | simp only [comp, ev, ih, evVs_comp κ n ke]
  case defVal t v sp =>
    intro m hm ρ
    have ih := ev_comp κ n t m hm
    cases m <;> simp only [Mode.js, Mode.cm] at ih ⊢ <;> first
      | (simp [Mode.simple] at hm; done)
      | simp only [comp, ev, ih, nn% v]
  case rest t sp =>
    intro m hm ρ
    have ih := ev_comp κ n t m hm
    cases m <;> simp only [Mode.js, Mode.cm] at ih ⊢ <;> first
      | (simp [Mode.simple] at hm; done)
      | simp only [comp, ev, ih]
  case expr e sp => intro m hm ρ; simp only [comp, ev, nn% e]
  case varDecl k ds sp => intro m hm ρ; simp only [comp, ev, evL_comp κ n ds]
  case declarator k t i sp =>
    intro m hm ρ
    have hs := fun raw => ih% t (.stateD raw) .decl (.stateD raw)
    cases hr : initRune κ i with
    | none =>
      simp only [comp, ev, hr, declMode, js_initRune, compL_isEmpty, dd% t, evVs_comp κ n i, Option.map_eq_map,
        Option.map_none]
      rfl
    | some r =>
      have hi : i.isEmpty = false := by cases i <;> simp_all [initRune]
      have hj : ∀ (t' : J) (k' : VarKind) (sp' : Span), ev .js n .norm (.declarator k' t' (compL κ .norm i) sp') ρ = (do
          let v := lastV (← evVs κ n i ρ)
          let _ ← (← ev .js n .decl t' ρ).put false v
          pure unit) := fun t' k' sp' => by
        simp only [ev, declMode, js_initRune, compL_isEmpty, hi, Bool.false_eq_true, ite_false, evVs_comp κ n i,
          Option.map_eq_map, Option.map_none]
        rfl
      have hd : ∀ b : J, (do let _ ← out n (compD κ t b) ρ; pure (unit : RefD V)) = (do
          let v ← out n b ρ
          if isTarget t then
            let _ ← (← ev κ n .derivedD t ρ).put false v
          pure unit) := fun b => by
        cases ht : isTarget t with
        | false => simp only [compD_other κ t b ht, Bool.false_eq_true, ite_false]
        | true =>
          have := congrArg (· >>= fun _ => pure (unit : RefD V)) (compD_ok κ n t ht b ρ)
          simpa only [bind_assoc, pure_bind, ite_true] using this
      have hd := hd (.seq (compL κ .norm i) sp)
      simp only [out_seq, evVs_comp κ n i, bind_assoc, pure_bind] at hd
      have hx : ∀ xs b, ev .js n m.js (.declare xs b) ρ = (do
          let _ ← (← ev .js n .norm b ρ).get
          pure unit) := fun xs b => by simp only [ev]
      have he : ev κ n m (.declarator k t i sp) ρ = (do
          let v := lastV (← evVs κ n i ρ)
          if some (kindOf r) != some .derived || isTarget t then
            let _ ← (← ev κ n (declMode κ i) t ρ).put false v
          pure unit) := by
        simp only [ev, hi, hr, Bool.false_eq_true, ite_false, Option.map_eq_map, Option.map_some]
      have hk1 : (some Kind.state != some Kind.derived) = true := rfl
      have hk2 : (some Kind.raw != some Kind.derived) = true := rfl
      have hk3 : (some Kind.derived != some Kind.derived) = false := rfl
      rw [he]
      cases r <;> simp only [comp, hr, hx, hj, hs, declMode, kindOf, hk1, hk2, hk3, Bool.true_or, Bool.false_or, ite_true,
        bind_assoc, pure_bind, unit_get]
      all_goals
        refine Eq.trans ?_ hd
        simp only [out, bind_assoc]
  case block b sp => intro m hm ρ; simp only [comp, ev, lexL_comp, hoist_comp κ n b, evL_comp κ n b]
  case ifS c a b sp => intro m hm ρ; simp only [comp, ev, nn% c, nn% a, evL_comp κ n b]
  case forS i t u b sp =>
    intro m hm ρ
    simp only [comp, ev, lexL_comp, evL_comp κ n i, evVs_comp κ n t, evVs_comp κ n u, nn% b, compL_isEmpty]
  case forIn h l r b sp =>
    intro m hm ρ
    have h1 := nn% l
    have h2 := dd% l
    cases h <;> simp only [comp, ev, headLex, Option.isSome, Bool.false_eq_true, ite_true, ite_false, boundOf_comp, nn% r, nn% b, h1, h2]
  case forOf a h l r b sp =>
    intro m hm ρ
    have h1 := nn% l
    have h2 := dd% l
    cases ht : a && κ.tracks sp <;> cases h <;> simp only [comp, ev, evVs, headLex, Option.isSome, Bool.false_eq_true, ite_true,
      ite_false, boundOf_comp, nn% r, nn% b, h1, h2, ht, js_tracks, Bool.and_false, pure_bind, bind_assoc, val_get]
  case whileS c b sp => intro m hm ρ; simp only [comp, ev, nn% c, nn% b]
  case doWhile b c sp => intro m hm ρ; simp only [comp, ev, nn% c, nn% b]
  case ret e sp => intro m hm ρ; simp only [comp, ev, evVs_comp κ n e]
  case throw e sp => intro m hm ρ; simp only [comp, ev, nn% e]
  case tryS b bsp c p h csp hf f fsp sp =>
    intro m hm ρ
    simp only [comp, ev, lexL_comp, boundL_comp, hoist_comp κ n b, evL_comp κ n b, hoist_comp κ n h, evL_comp κ n h,
      hoist_comp κ n f, evL_comp κ n f, evCaught_comp κ n _ p]
  case switch d cs sp =>
    intro m hm ρ
    simp only [comp, ev, lexL_comp, nn% d, hoist_comp κ n cs, evSel_comp κ n _ _ cs, evFrom_comp κ n _ _ cs, findIdx_comp]
  case case t b sp =>
    intro m hm ρ
    cases m <;> simp only [Mode.js, comp, ev, evVs_comp κ n t, hoist_comp κ n b, evL_comp κ n b]
  case labeled l b sp => intro m hm ρ; simp only [comp, ev, nn% b]
  case rt o as => intro m hm ρ; simp only [comp, ev, evVs_comp κ n as]
  case callVia p f as o => intro m hm ρ; simp only [comp, ev, nn% f, evArgs_comp κ n _ as]
  case tgt o b g s => intro m hm ρ; simp only [comp, ev, evVs_comp κ n b, nn% g, nn% s, compL_isEmpty]
  case init x e => intro m hm ρ; simp only [comp, ev, nn% e]
  case letv x e b => intro m hm ρ; simp only [comp, ev, nn% e, nn% b]
  case orElse a b => intro m hm ρ; simp only [comp, ev, nn% a, nn% b]
  case restOf e ps => intro m hm ρ; simp only [comp, ev, nn% e, evKeys_comp κ n ps]
  case declare xs b => intro m hm ρ; simp only [comp, ev, nn% b]
  case group ms =>
    intro m hm ρ
    cases m <;> simp only [Mode.js, Mode.cm, comp, ev, evMembers_comp κ n _ _ ms]

theorem compD_ok (κ : Info) (n : Nat) (t : J) (h : isTarget t = true) (d : J) (ρ : Env V) :
    (do let _ ← out n (compD κ t d) ρ; pure ()) = (do
      let v ← out n d ρ
      let _ ← (← ev κ n .derivedD t ρ).put false v
      pure ()) := by
  cases t
  case ident x sp => simp only [compD, ev, out_init, bind_assoc, pure_bind]; rfl
  case objPat ps sp =>
    have hk : evKeys κ n ps = evKeys (V := V) .js n (compL κ .norm ps) := by
      funext l ρ; exact (evKeys_comp κ n ps l ρ).symm
    simp only [compD, ev, out_letv, out_seq, hk, compDP_ok κ n _ ps, bind_assoc, pure_bind, RefD.of]
  case arrPat es sp =>
    simp only [compD, ev, out_letv, out_seq, compDE_ok κ n _ es, bind_assoc, pure_bind, RefD.of, out_rt1, out_thunk, derive,
      out_getJ, funext (out_rt1 n _ _), out_ident, getOf]
  case rest t sp =>
    simp only [compD, ev]
    exact compD_ok κ n t h d ρ
  all_goals simp [isTarget] at h

theorem compEl_ok (κ : Info) (n : Nat) (e : J) (h : isElem e = true) (s : J) (ρ : Env V) :
    (do let _ ← ev κ n (.derivedEl (out n s)) e ρ; pure ()) = (do let _ ← out n (compEl κ e s) ρ; pure ()) := by
  cases e
  case defVal t v sp =>
    have hf : (fun ρ : Env V => do
        let w ← out n s ρ
        if Dom.isUndef w then do (← ev κ n .norm v ρ).get else pure w) = out n (.orElse s (comp κ .norm v)) := by
      funext ρ; rw [out_orElse]; simp only [out, nn% v]
    simp only [ev, hf]
    exact compD_new κ n t _ (fun h => compD_ok κ n t h _ ρ)
  case patProp k ke t sp =>
    have hf : (fun ρ : Env V => do
        let v ← out n s ρ
        op .get [v, ← accessKey (patKey k) (← evVs κ n ke ρ) ρ]) = out n (propOf s k (compL κ .norm ke)) := by
      funext ρ; simp only [out_propOf, evVs_comp κ n ke]
    simp only [ev, compEl, hf]
    cases hd : isDef t with
    | true => simp only [ite_true]; exact compEl_ok κ n t (by cases t <;> simp_all [isDef, isElem]) _ ρ
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact compD_new κ n t _ (fun h => compD_ok κ n t h _ ρ)
  all_goals simp [isElem] at h

theorem compDP_ok (κ : Info) (n : Nat) (ps' ps : List J) (ρ : Env V) :
    derivedProps κ n (evKeys .js n ps') ps ρ = (do let _ ← evVs .js n (compDP κ ps' ps) ρ; pure ()) := by
  cases ps
  case nil => simp only [derivedProps, compDP, evVs, pure_bind]
  case cons p ps =>
    simp only [derivedProps, compDP, evVs_cons, bind_assoc, pure_bind, compDP_ok κ n ps' ps]
    have hs : (getOf "%s" : Env V → M V V) = out n (getJ (.ident "%s" noSpan)) := by
      funext ρ; simp only [out_getJ, out_ident, getOf]
    cases hr : isRest p with
    | true =>
      have hf : (fun ρ : Env V => do
          let v ← getOf "%s" ρ
          let l ← op .listNew []
          evKeys .js n ps' l ρ
          op .copyRest [v, l]) = out n (.restOf (getJ (.ident "%s" noSpan)) ps') := by
        funext ρ; simp only [out_restOf, hs]
      have h := compD_new κ n p (.restOf (getJ (.ident "%s" noSpan)) ps') (fun h => compD_ok κ n p h _ ρ)
      have h := congrArg (· >>= fun _ => (do let _ ← evVs .js n (compDP κ ps' ps) ρ; pure ())) h
      cases ht : isTarget p <;>
        simpa only [ht, hf, ite_true, ite_false, Bool.false_eq_true, bind_assoc, pure_bind] using h
    | false =>
      cases he : isElem p with
      | false =>
        have h : compEl κ p (getJ (.ident "%s" noSpan)) = .undef := by cases p <;> simp_all [isElem, compEl]
        simp only [ite_false, Bool.false_eq_true, h, out_undef, pure_bind]
      | true =>
        have h := compEl_ok κ n p he (getJ (.ident "%s" noSpan)) ρ
        have h := congrArg (· >>= fun _ => (do let _ ← evVs .js n (compDP κ ps' ps) ρ; pure ())) h
        simpa only [hs, ite_true, ite_false, Bool.false_eq_true, bind_assoc, pure_bind] using h

theorem compDE_ok (κ : Info) (n : Nat) (i : Nat) (es : List J) (ρ : Env V) :
    derivedElems κ n i es ρ = (do let _ ← evVs .js n (compDE κ i es) ρ; pure ()) := by
  cases es
  case nil => simp only [derivedElems, compDE, evVs, pure_bind]
  case cons p ps =>
    simp only [derivedElems, compDE, evVs_cons, bind_assoc, pure_bind, compDE_ok κ n _ ps]
    cases hh : isHole p with
    | true => simp only [ite_true, out_undef, pure_bind]
    | false =>
      have hs : (fun ρ : Env V => do op (.rt (if isRest p then .slice i else .item i)) [← getOf "%l" ρ]) =
          out n (.rt (if isRest p then .slice i else .item i) [getJ (.ident "%l" noSpan)]) := by
        funext ρ; simp only [out_rt1, out_getJ, out_ident, getOf]
      cases hd : isDef p with
      | true =>
        have h := compEl_ok κ n p (by cases p <;> simp_all [isDef, isElem])
          (.rt (if isRest p then .slice i else .item i) [getJ (.ident "%l" noSpan)]) ρ
        have h := congrArg (· >>= fun _ => (do let _ ← evVs .js n (compDE κ (i + 1) ps) ρ; pure ())) h
        simpa only [hs, ite_true, ite_false, Bool.false_eq_true, bind_assoc, pure_bind] using h
      | false =>
        have h := compD_new κ n p (.rt (if isRest p then .slice i else .item i) [getJ (.ident "%l" noSpan)])
          (fun h => compD_ok κ n p h _ ρ)
        have h := congrArg (· >>= fun _ => (do let _ ← evVs .js n (compDE κ (i + 1) ps) ρ; pure ())) h
        cases ht : isTarget p <;>
          simpa only [ht, hs, ite_true, ite_false, Bool.false_eq_true, bind_assoc, pure_bind] using h

theorem evVs_comp (κ : Info) (n : Nat) (es : List J) (ρ : Env V) :
    evVs .js n (compL κ .norm es) ρ = evVs κ n es ρ := by
  cases es
  case nil => simp only [compL, evVs]
  case cons e es => simp only [compL, evVs, nn% e, evVs_comp κ n es]

theorem evStrs_comp (κ : Info) (n : Nat) (es : List J) (ρ : Env V) :
    evStrs .js n (compL κ .norm es) ρ = evStrs κ n es ρ := by
  cases es
  case nil => simp only [compL, evStrs]
  case cons e es => simp only [compL, evStrs, nn% e, evStrs_comp κ n es]

theorem evArgs_comp (κ : Info) (n : Nat) (l : V) (es : List J) (ρ : Env V) :
    evArgs .js n l (compL κ .norm es) ρ = evArgs κ n l es ρ := by
  cases es
  case nil => simp only [compL, evArgs]
  case cons e es => simp only [compL, evArgs, addOp, isSpread_comp, isHole_comp, nn% e, evArgs_comp κ n _ es]

theorem evProps_comp (κ : Info) (n : Nat) (o : V) (ps : List J) (ρ : Env V) :
    evProps .js n o (compL κ .norm ps) ρ = evProps κ n o ps ρ := by
  cases ps
  case nil => simp only [compL, evProps]
  case cons p ps => simp only [compL, evProps, isSpread_comp, ih% p (.into o) (.into o) .norm, evProps_comp κ n _ ps]

theorem evPats_comp (κ : Info) (n : Nat) (m : Mode V) (hm : m.simple = true) (v l : V) (ps : List J) (ρ : Env V) :
    evPats .js n m.js v l (compL κ m.cm ps) ρ = evPats κ n m v l ps ρ := by
  cases ps
  case nil => simp only [compL, evPats]
  case cons p ps => simp only [compL, evPats, isRest_comp, ev_comp κ n p m hm, evPats_comp κ n m hm _ _ ps]

theorem evElems_comp (κ : Info) (n : Nat) (m : Mode V) (hm : m.simple = true) (it : V) (es : List J) (ρ : Env V) :
    evElems .js n m.js it (compL κ m.cm es) ρ = evElems κ n m it es ρ := by
  cases es
  case nil => simp only [compL, evElems]
  case cons p ps =>
    simp only [compL, evElems, isRest_comp, isHole_comp, ev_comp κ n p m hm, evElems_comp κ n m hm _ ps]

theorem evKeys_comp (κ : Info) (n : Nat) (ps : List J) (l : V) (ρ : Env V) :
    evKeys .js n (compL κ .norm ps) l ρ = evKeys κ n ps l ρ := by
  cases ps
  case nil => simp only [compL, evKeys]
  case cons p ps => simp only [compL, evKeys, isRest_comp, ih% p .test .test .norm, evKeys_comp κ n ps]

theorem evL_comp (κ : Info) (n : Nat) (es : List J) (ρ : Env V) : evL .js n (compL κ .norm es) ρ = evL κ n es ρ := by
  cases es
  case nil => simp only [compL, evL]
  case cons e es => simp only [compL, evL, nn% e, evL_comp κ n es]

theorem hoist_comp (κ : Info) (n : Nat) (es : List J) (ρ : Env V) :
    hoist .js n (compL κ .norm es) ρ = hoist κ n es ρ := by
  cases es
  case nil => simp only [compL, hoist]
  case cons e es => simp only [compL, hoist, hoisted_comp, ih% e .hoist .hoist .norm, hoist_comp κ n es]

theorem evMembers_comp (κ : Info) (n : Nat) (F : V) (pre : List String) (ms : List J) (ρ : Env V) :
    evMembers .js n F [] (compL κ (.member pre) ms) ρ = evMembers κ n F pre ms ρ := by
  cases ms
  case nil => simp only [compL, evMembers]
  case cons e es =>
    simp only [compL, evMembers, ih% e (.member F pre) (.member F []) (.member pre), evMembers_comp κ n F pre es]

theorem evCaught_comp (κ : Info) (n : Nat) (x : V) (ps : List J) (ρ : Env V) :
    evCaught .js n x (compL κ .decl ps) ρ = evCaught κ n x ps ρ := by
  cases ps
  case nil => simp only [compL, evCaught]
  case cons e es => simp only [compL, evCaught, dd% e, evCaught_comp κ n x es]

theorem evSel_comp (κ : Info) (n : Nat) (v : V) (i : Nat) (cs : List J) (ρ : Env V) :
    evSel .js n v i (compL κ .norm cs) ρ = evSel κ n v i cs ρ := by
  cases cs
  case nil => simp only [compL, evSel]
  case cons e es => simp only [compL, evSel, isDefault_comp, ih% e .test .test .norm, evSel_comp κ n v _ es]

theorem evFrom_comp (κ : Info) (n : Nat) (j i : Nat) (cs : List J) (ρ : Env V) :
    evFrom .js n j i (compL κ .norm cs) ρ = evFrom κ n j i cs ρ := by
  cases cs
  case nil => simp only [compL, evFrom]
  case cons e es => simp only [compL, evFrom, nn% e, evFrom_comp κ n j _ es]

end

omit [Dom V] in
/-- The `this` value of the reference to a private member is the object, for a field of every kind
    (state.field.private-receiver). -/
theorem fieldRef_recv (k : Kind) (o p : V) : (fieldRef k o p).recv = o := by cases k <;> rfl

/-- **A call of a private member** `o.#x(...)` or `o.#x?.(...)` (state.field.private-receiver): `o` is evaluated once and
  is the `this` value of the call, whether or not a rune declares the field, in the source by the rules of this document
  and in the compiled code. -/
theorem call_private (κ : Info) (n : Nat) (o : J) (x : String) (as : List J) (q : Bool) (sp sp' : Span) (ρ : Env V) :
    let e : J := .call (.member o (.privateName x) [] false sp) as q sp'
    let run : M V (RefD V) := do
      let b ← (← ev κ n .norm o ρ).get
      let f ← (fieldRef (κ.priv sp) b (ρ.priv x)).get
      if q && Dom.nullish f then abr .short else do
        let l ← op .listNew []
        evArgs κ n l as ρ
        pure (val (← op .call [f, b, l]))
    ev κ n .norm e ρ = run ∧ ev .js n .norm (comp κ .norm e) ρ = run := by
  intro e run
  have h : ev κ n .norm e ρ = run := by
    show ev κ n .norm (.call (.member o (.privateName x) [] false sp) as q sp') ρ = _
    simp [ev, runeOf, loggedOf, fieldRef_recv, run]
  exact ⟨h, (ev_comp κ n e .norm rfl ρ).trans h⟩

/-- **A tagged template whose tag is a private member** (state.field.private-receiver): the same. -/
theorem tag_private (κ : Info) (n : Nat) (o : J) (x : String) (qs : List Quasi) (es : List J) (sp tsp sp' : Span) (ρ : Env V) :
    let e : J := .tagged (.member o (.privateName x) [] false sp) qs es tsp sp'
    let run : M V (RefD V) := do
      let b ← (← ev κ n .norm o ρ).get
      let f ← (fieldRef (κ.priv sp) b (ρ.priv x)).get
      let l ← op .listNew []
      let _ ← op .push [l, ← op (.tagObject qs sp') []]
      evArgs κ n l es ρ
      pure (val (← op .call [f, b, l]))
    ev κ n .norm e ρ = run ∧ ev .js n .norm (comp κ .norm e) ρ = run := by
  intro e run
  have h : ev κ n .norm e ρ = run := by
    show ev κ n .norm (.tagged (.member o (.privateName x) [] false sp) qs es tsp sp') ρ = _
    simp [ev, fieldRef_recv, run]
  exact ⟨h, (ev_comp κ n e .norm rfl ρ).trans h⟩

end SvelteRender.Pkg00Front21
