/-
  Annex D.6 (SvelteRender), package 00-front-21: the meaning of the generated forms of the output, for the proof of
  `ev_comp` (Pkg00Front21Theorems.lean).
-/
import SvelteRender.Pkg00Front21Names

namespace SvelteRender.Pkg00Front21

open SvelteCore (Span JsLiteral Ident VarKind Rune)
open SvelteStatic.Es (Key FnKind MethodKind)

variable {V : Type} [Dom V]

/-- Whether the mode is that of a source node, and not of a pattern that is applied to a derived. -/
def Mode.simple : Mode V → Bool
  | .derivedD | .derivedEl _ => false
  | _ => true

/-- Where a node that is evaluated in the mode `m` is, for the compilation. -/
def Mode.cm : Mode V → CM
  | .decl => .decl
  | .stateD raw => .stateD raw
  | .member _ pre => .member pre
  | .inspected => .inspected
  | _ => .norm

/-- The mode in which the output for a node is evaluated. -/
def Mode.js : Mode V → Mode V
  | .stateD _ => .decl
  | .member F _ => .member F []
  | .inspected => .norm
  | m => m

theorem rawRef_get (x : String) (ρ : Env V) : (rawRef x ρ).get = rawGet x ρ := by
  unfold rawRef rawGet; split <;> rfl

theorem lastV_one (v : V) : lastV [v] = v := rfl

theorem val_get (v : V) : (val v).get = pure v := rfl

theorem unit_get : (unit : RefD V).get = pure Dom.undef := rfl

/-- The value of the output `e`. -/
def out (n : Nat) (e : J) (ρ : Env V) : M V V := do (← ev .js n .norm e ρ).get

theorem out_arg (n i : Nat) (ρ : Env V) : out n (.arg i) ρ = pure (ρ.holes.getD i Dom.undef) := by
  simp only [out, ev, pure_bind, val_get]

theorem out_ident (n : Nat) (x : String) (sp : Span) (ρ : Env V) : out n (.ident x sp) ρ = rawGet x ρ := by
  simp only [out, ev, pure_bind, js_kind, varRef, rawRef_get]

theorem out_rt1 (n : Nat) (o : RtOp) (a : J) (ρ : Env V) :
    out n (.rt o [a]) ρ = (do op (.rt o) [← out n a ρ]) := by
  simp only [out, ev, evVs, pure_bind, bind_assoc, val_get, bind_pure]

theorem out_rt2 (n : Nat) (o : RtOp) (a b : J) (ρ : Env V) :
    out n (.rt o [a, b]) ρ = (do op (.rt o) [← out n a ρ, ← out n b ρ]) := by
  simp only [out, ev, evVs, pure_bind, bind_assoc, val_get, bind_pure]

theorem out_getJ (n : Nat) (s : J) (ρ : Env V) : out n (getJ s) ρ = (do op (.rt .get) [← out n s ρ]) :=
  out_rt1 ..

/-- An expression that `signalJ` makes has the value of `signalOf`. -/
theorem out_signalJ (n : Nat) (r : Rune) (e : J) (ρ : Env V) :
    out n (signalJ r e) ρ = (do signalOf r (← out n e ρ)) := by
  cases r <;> simp only [signalJ, signalOf, out_rt1, bind_assoc, bind_pure]

/-- The value of the output of `write`, with the signal `s` and the value `w`. -/
theorem out_writeJ (n : Nat) (k : Kind) (s w : J) (ρ : Env V) :
    out n (writeJ k s w) ρ = (do write k (← out n s ρ) (← out n w ρ)) := by
  cases k <;> simp only [writeJ, write, out_rt1, out_rt2, bind_assoc]

theorem out_priv (n : Nat) (i : Nat) (x : String) (ρ : Env V) :
    out n (.member (.arg i) (.privateName x) [] false noSpan) ρ =
      op .privGet [ρ.holes.getD i Dom.undef, ρ.priv x] := by
  simp only [out, ev, pure_bind, val_get, Bool.false_and, Bool.false_eq_true, ite_false, js_priv]
  rfl

theorem out_thisPriv (n : Nat) (x : String) (ρ : Env V) :
    out n (thisPriv x) ρ = (do op .privGet [← op .readCell [ρ.this], ρ.priv x]) := by
  simp only [out, thisPriv, ev, pure_bind, bind_assoc, val_get, Bool.false_and, Bool.false_eq_true, ite_false, js_priv]
  rfl

/-- The target of the output for a variable of the kind `k` is its reference. -/
theorem varTgt (n : Nat) (m : Mode V) (k : Kind) (hk : k ≠ .plain) (x : String) (sp : Span) (ρ : Env V) :
    ev .js n m (.tgt false [] (getJ (.ident x sp)) (writeJ k (.ident x sp) (.arg 0))) ρ = pure (varRef k x ρ) := by
  have h : ev .js n m (.tgt false [] (getJ (.ident x sp)) (writeJ k (.ident x sp) (.arg 0))) ρ =
      pure (.of Dom.undef (out n (getJ (.ident x sp)) ρ) fun w => out n (writeJ k (.ident x sp) (.arg 0)) (ρ.push w)) := by
    simp only [ev, evVs, pure_bind, Bool.false_and, Bool.false_eq_true, ite_false]
    rfl
  rw [h]
  simp only [out_getJ, out_writeJ, out_ident, out_arg, pure_bind]
  cases k <;> first | exact absurd rfl hk | rfl

/-- The target of the output for the initialization of a state variable. -/
theorem stateTgt (n : Nat) (raw : Bool) (x : String) (ρ : Env V) :
    ev .js n .decl (.tgt false [] .undef (.init x (signalJ (if raw then .stateRaw else .state) (.arg 0)))) ρ =
      pure (stateVar raw x ρ) := by
  have h : ev .js n .decl (.tgt false [] .undef (.init x (signalJ (if raw then .stateRaw else .state) (.arg 0)))) ρ =
      pure (.of Dom.undef (pure Dom.undef) fun w => do
        initVar x (← out n (signalJ (if raw then .stateRaw else .state) (.arg 0)) (ρ.push w)) (ρ.push w)) := by
    simp only [ev, evVs, pure_bind, bind_assoc, Bool.false_and, Bool.false_eq_true, ite_false, val_get, bind_pure, unit_get]
    rfl
  rw [h]
  simp only [out_signalJ, out_arg, pure_bind]
  rfl

/-- The target of the output for a private state field `x` of the value of `b`. -/
theorem fieldTgt (n : Nat) (k : Kind) (hk : k ≠ .plain) (x : String) (b : V) (ρ : Env V) :
    RefD.of b (out n (getJ (.member (.arg 0) (.privateName x) [] false noSpan)) (ρ.push b))
      (fun w => out n (writeJ k (.member (.arg 1) (.privateName x) [] false noSpan) (.arg 0)) ((ρ.push b).push w)) =
      fieldRef k b (ρ.priv x) := by
  simp only [out_getJ, out_writeJ, out_priv, out_arg, pure_bind]
  cases k <;> first | exact absurd rfl hk | rfl

/-- The members of the output for a state field are its accessors. -/
theorem evMembers_accessorJ (n : Nat) (F : V) (x : String) (k : Kind) (rest : List J) (ρ : Env V) :
    evMembers .js n F [] (accessorJ x k ++ rest) ρ = (do
      accessor F x k ρ
      evMembers .js n F [] rest ρ) := by
  have hg : ∀ ρ : Env V, (do let r ← ev .js n .norm (getJ (thisPriv (slot x))) ρ; r.get) = (do
      op (.rt .get) [← op .privGet [← op .readCell [ρ.this], ρ.priv (slot x)]]) := fun ρ => by
    show out n (getJ (thisPriv (slot x))) ρ = _
    simp only [out_getJ, out_thisPriv, bind_assoc]
  have hs : ∀ ρ : Env V, (do let r ← ev .js n .norm (writeJ k (thisPriv (slot x)) (.ident "v" noSpan)) ρ; r.get) = (do
      let s ← op .privGet [← op .readCell [ρ.this], ρ.priv (slot x)]
      write k s (← rawGet "v" ρ)) := fun ρ => by
    show out n (writeJ k (thisPriv (slot x)) (.ident "v" noSpan)) ρ = _
    simp only [out_writeJ, out_thisPriv, out_ident, bind_assoc]
  simp only [accessorJ, List.cons_append, List.nil_append, evMembers, ev, js_ctorFields, ctorSlots, accessor, evVs, evElems,
    boundL, boundOf, methodInfo, keyOf, isHole, isRest, bind_assoc, pure_bind, lastV_one]
  simp only [reduceCtorEq, ite_true, ite_false, Bool.false_eq_true, bind_pure, hg, hs, bind_assoc, pure_bind, val_get]
  rfl

/-- The members of the output for the state fields of a constructor. -/
theorem evMembers_slotsJ (n : Nat) (F : V) (ks : List (Key × Rune)) (rest : List J) (ρ : Env V) :
    evMembers .js n F [] (slotsJ ks ++ rest) ρ = (do
      ctorSlots F ρ ks
      evMembers .js n F [] rest ρ) := by
  induction ks with
  | nil => rfl
  | cons p ks ih =>
    obtain ⟨k, r⟩ := p
    cases h : publicOf k with
    | none => simp only [slotsJ, ctorSlots, h, List.nil_append, ih]
    | some x =>
      simp only [slotsJ, ctorSlots, h, List.append_assoc, evMembers_accessorJ, List.cons_append, List.nil_append,
        evMembers, ev, repeats_nil, js_initRune, evVs, ih]
      rfl

/-- An arrow function of the output has the behavior of its body. -/
theorem out_thunk (n : Nat) (b : J) (ρ : Env V) : out n (thunk [b]) ρ = arrowFn thunkInfo (out n b) ρ := by
  simp only [out, thunk, ev, evVs, evElems, thunkInfo, boundL, bind_assoc, pure_bind, lastV_one, ite_true, reduceCtorEq,
    ite_false, val_get, bind_pure]
  rfl

theorem out_asyncThunk (n : Nat) (b : J) (ρ : Env V) :
    out n (.func asyncThunkInfo [] [b] noSpan) ρ = arrowFn asyncThunkInfo (out n b) ρ := by
  simp only [out, ev, evVs, evElems, asyncThunkInfo, boundL, bind_assoc, pure_bind, lastV_one, ite_true, reduceCtorEq,
    ite_false, val_get, bind_pure]
  rfl

theorem out_rt0 (n : Nat) (o : RtOp) (ρ : Env V) : out n (.rt o []) ρ = op (.rt o) [] := by
  simp only [out, ev, evVs, pure_bind, bind_assoc, val_get, bind_pure]

theorem out_undef (n : Nat) (ρ : Env V) : out n .undef ρ = pure Dom.undef := by
  simp only [out, ev, pure_bind, unit_get]

theorem out_await (n : Nat) (e : J) (ρ : Env V) : out n (.await e noSpan) ρ = (do op .await [← out n e ρ]) := by
  simp only [out, ev, js_suspends, js_tracks, Bool.false_eq_true, ite_false, bind_assoc, pure_bind, val_get, bind_pure]

theorem out_seq (n : Nat) (es : List J) (sp : Span) (ρ : Env V) :
    out n (.seq es sp) ρ = (do pure (lastV (← evVs .js n es ρ))) := by
  simp only [out, ev, bind_assoc, pure_bind, val_get]

theorem out_array (n : Nat) (es : List J) (sp : Span) (ρ : Env V) :
    out n (.array es sp) ρ = (do
      let l ← op .listNew []
      evArgs .js n l es ρ
      op .array [l]) := by
  simp only [out, ev, bind_assoc, pure_bind, val_get, bind_pure]

theorem out_init (n : Nat) (x : String) (d : J) (ρ : Env V) :
    out n (.init x d) ρ = (do initVar x (← out n d ρ) ρ) := by
  simp only [out, ev, bind_assoc, pure_bind, val_get, bind_pure]

theorem out_letv (n : Nat) (x : String) (d b : J) (ρ : Env V) :
    out n (.letv x d b) ρ = (do out n b (← bindNew x (← out n d ρ) ρ)) := by
  simp only [out, ev, bind_assoc, pure_bind, val_get, bind_pure]

theorem out_orElse (n : Nat) (a b : J) (ρ : Env V) :
    out n (.orElse a b) ρ = (do
      let v ← out n a ρ
      if Dom.isUndef v then out n b ρ else pure v) := by
  simp only [out, ev, bind_assoc]
  congr 1; funext r; congr 1; funext v
  split <;> simp only [bind_assoc, pure_bind, val_get, bind_pure]

theorem out_restOf (n : Nat) (d : J) (ps : List J) (ρ : Env V) :
    out n (.restOf d ps) ρ = (do
      let v ← out n d ρ
      let l ← op .listNew []
      evKeys .js n ps l ρ
      op .copyRest [v, l]) := by
  simp only [out, ev, bind_assoc, pure_bind, val_get, bind_pure]

theorem out_propOf (n : Nat) (o : J) (k : Key) (ke : List J) (ρ : Env V) :
    out n (propOf o k ke) ρ = (do
      let v ← out n o ρ
      op .get [v, ← accessKey (patKey k) (← evVs .js n ke ρ) ρ]) := by
  cases k <;> simp only [out, propOf, patKey, ev, bind_assoc, pure_bind, Bool.false_and, Bool.false_eq_true, ite_false] <;> rfl

theorem evVs_cons (n : Nat) (e : J) (es : List J) (ρ : Env V) :
    evVs .js n (e :: es) ρ = (do pure ((← out n e ρ) :: (← evVs .js n es ρ))) := by
  simp only [out, evVs, bind_assoc]

theorem compD_other (κ : Info) (t d : J) (h : isTarget t = false) : compD κ t d = d := by
  induction t using J.rec (motive_2 := fun _ => True) with
  | _ => simp_all [compD, isTarget]

theorem comp_field (κ : Info) (c : CM) (st : Bool) (k : Key) (ke v : List J) (anon : Bool) (sp : Span) :
    (∃ ms, comp κ c (.field st k ke v anon sp) = .group ms) ∨
      comp κ c (.field st k ke v anon sp) = .field st k (compL κ .norm ke) (compL κ .norm v) anon sp := by
  simp only [comp]
  cases repeats c.pre st k ke v
  · cases (if st = true then none else initRune κ v)
    · exact .inr rfl
    · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩

/-- The output for the call of a rune has the value that `callRune` gives. -/
theorem out_compRune (κ : Info) (n : Nat) (r : Rune) (sp : Span) (as : List J) (i : J) (ρ : Env V)
    (args : Env V → M V (List V)) (arr inner : Env V → M V V)
    (h1 : ∀ ρ, out n (.seq as sp) ρ = (do pure (lastV (← args ρ)))) (h2 : ∀ ρ, out n (.array as noSpan) ρ = arr ρ)
    (h3 : ∀ ρ, out n i ρ = inner ρ) :
    out n (compRune κ r sp as i) ρ = callRune κ r sp args arr inner ρ := by
  have e1 := funext h1
  have e2 := funext h2
  have e3 := funext h3
  cases r <;> simp only [compRune, callRune] <;> (repeat' split) <;>
    simp only [derive, out_rt0, out_rt1, out_rt2, out_undef, out_await, out_thunk, out_asyncThunk, e1, e2, e3, bind_assoc]

/-- The output for the call of a rune is a value, in every position. -/
theorem compRune_val (κ : Info) (n : Nat) (r : Rune) (sp : Span) (as : List J) (i : J) (ρ : Env V) :
    ev .js n .norm (compRune κ r sp as i) ρ = (do pure (val (← out n (compRune κ r sp as i) ρ))) := by
  cases r <;> simp only [compRune] <;> (repeat' split) <;>
    simp only [out, ev, js_suspends, js_tracks, Bool.false_eq_true, ite_false, bind_assoc, pure_bind, val_get, unit_get] <;> rfl

theorem compRune_mode (κ : Info) (n : Nat) (r : Rune) (sp : Span) (as : List J) (i : J) (m : Mode V)
    (_ : match m with | .inspected => False | _ => True) (ρ : Env V) :
    ev .js n m (compRune κ r sp as i) ρ = ev .js n .norm (compRune κ r sp as i) ρ := by
  cases r <;> simp only [compRune] <;> (repeat' split) <;> simp only [ev]

/-- A pattern `t` that is applied to a new derived with the body `b`. -/
theorem compD_new (κ : Info) (n : Nat) (t b : J) {ρ : Env V}
    (h : isTarget t = true → (do let _ ← out n (compD κ t (.rt .derived [thunk [b]])) ρ; pure ()) = (do
      let v ← out n (.rt .derived [thunk [b]]) ρ
      let _ ← (← ev κ n .derivedD t ρ).put false v
      pure ())) :
    (do
      let _ ← (do
        let d ← derive (out n b) ρ
        if isTarget t then
          let _ ← (← ev κ n .derivedD t ρ).put false d
        pure (unit : RefD V))
      pure ()) = (do let _ ← out n (compD κ t (.rt .derived [thunk [b]])) ρ; pure ()) := by
  have hd : derive (out n b) ρ = out n (.rt .derived [thunk [b]]) ρ := by
    simp only [derive, out_rt1, out_thunk]
  cases ht : isTarget t with
  | false => simp only [compD_other κ t _ ht, Bool.false_eq_true, ite_false, hd, bind_assoc, pure_bind]
  | true => simp only [h ht, ite_true, hd, bind_assoc, pure_bind]

end SvelteRender.Pkg00Front21
