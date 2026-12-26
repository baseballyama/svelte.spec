/-
  Annex D.6 (SvelteRender), package 02-markup-08: an exception of an expression of a text run propagates
  from the instantiation or the update (markup.expression-tag.throws).

  `Raises` says that the instantiation of a node reaches a run with an expression that throws `w`, and
  `URaises` says it of an update; both follow the constructs from the outside to the run, through every
  node of the core language that has content: elements, `svelte:element`, blocks (the items and the else
  fragment of each blocks), render tags, components, boundaries without a `failed` snippet, and the `failed`
  snippet that a boundary shows. An update reaches the run in content that it keeps or that it creates.
  The instantiation or the update then ends with the exception `w` itself (`raises_mount`, `raises_update`).
  A boundary with a `failed` snippet stops it there and renders the snippet with `w` instead
  (`boundary_mount`, `boundary_update`); an exception of the shown snippet itself renders it again with the new
  exception (`boundary_failed_update`).

  Clause references: sec-expression-tag-runtime, sec-evaluatetextrun, sec-instantiatefragment,
  sec-createboundary, sec-boundaryfail.
-/
import SvelteRender.Pkg02Markup08Made

namespace SvelteRender.Pkg02Markup08

open SvelteCore

variable {V : Type} (P : Prog) (C : RCtx V)

/-- Evaluating the run `ps` reaches an expression that throws `w` (markup.expression-tag.throws): the parts
    before it are evaluated normally. -/
def RunThrows (sc : Scope V) (ps : List TPart) (w : V) : Prop :=
  ∃ pre e post s, ps = pre ++ .expr e :: post ∧ textRun C sc pre = .ok s ∧ C.eval sc e = .error (.js w)

theorem run_throws {sc : Scope V} {ps : List TPart} {w : V} (h : RunThrows C sc ps w) :
    textRun C sc ps = .error (.js w) := by
  obtain ⟨pre, e, post, s, rfl, h1, h2⟩ := h
  induction pre generalizing s with
  | nil => simp only [List.nil_append, textRun, h2]; rfl
  | cons q pre ih =>
    cases q with
    | text t =>
      simp only [textRun] at h1
      obtain ⟨r, hr, _⟩ := E.bind_ok h1
      simp only [List.cons_append, textRun, ih _ hr]; rfl
    | expr e' =>
      simp only [textRun] at h1
      obtain ⟨v, hv, h1⟩ := E.bind_ok h1
      obtain ⟨t, ht, h1⟩ := E.bind_ok h1
      obtain ⟨r, hr, _⟩ := E.bind_ok h1
      simp only [List.cons_append, textRun, hv, ih _ hr]
      show (C.text v >>= _) = _
      rw [ht]; rfl

/-- The scopes and the keys of the items of an each block (sec-createeachblock step 3), when the block is
    going to show its items. -/
def ItemsOf (sc : Scope V) (coll : Js) (ctx : Option Js) (idx : Option String) (key : Option Js)
    (scs : List (Scope V)) (keys : List V) : Prop :=
  ∃ v xs, C.eval sc coll = .ok v ∧ C.list v = .ok xs ∧
    (indexed xs 0).mapM (fun (x, i) => itemScope C sc ctx idx x i) = .ok scs ∧ eachKeys C key scs = .ok keys ∧
    hasDup C.sameValueZero keys = false ∧ xs.isEmpty = false

/-- The fragment and the scope that an await block shows (sec-createawaitblock), with the number of its
    state. -/
inductive AwaitShows (sc : Scope V) (e : Js) (pend : List RNode) (tp : Option Js) (tb : List RNode)
    (cp : Option Js) (cb : List RNode) : Nat → Scope V → List RNode → Prop
  | pending {v : V} : C.eval sc e = .ok v → C.awaitState v = .ok .pending →
      AwaitShows sc e pend tp tb cp cb 0 sc pend
  | value {v w : V} {bs : List (String × V)} : C.eval sc e = .ok v → C.awaitState v = .ok (.value w) →
      (match tp with | none => pure [] | some p => C.bind sc p w) = .ok bs →
      AwaitShows sc e pend tp tb cp cb 1 (valBinds bs ++ sc) tb
  | rejected {v w : V} {bs : List (String × V)} : C.eval sc e = .ok v → C.awaitState v = .ok (.rejected w) →
      (match cp with | none => pure [] | some p => C.bind sc p w) = .ok bs →
      AwaitShows sc e pend tp tb cp cb 2 (valBinds bs ++ sc) cb

mutual
/-- The instantiation of a node, with the bound `f` for components and snippets, reaches a text run with an
    expression that throws `w` (markup.expression-tag.throws). -/
inductive Raises (g : Nat) : Nat → List Nat → Scope V → RNode → V → Prop
  | text {f : Nat} {p : List Nat} {sc : Scope V} {ps : List TPart} {w : V} : RunThrows C sc ps w →
      Raises g f p sc (.text ps) w
  | element {f : Nat} {p : List Nat} {sc s : Scope V} {ns : Ns} {t : String} {as : List RAttr} {cs : List RNode}
      {d : EData V} {w : V} : attrsOf C false sc as = .ok d → fragScope C sc cs = .ok s →
      RaisesL g f p 0 s cs w → Raises g f p sc (.element ns t as cs) w
  | dynamic {f : Nat} {p : List Nat} {sc s : Scope V} {ns : Ns} {te : Js} {as : List RAttr} {cs : List RNode}
      {v : V} {t : String} {d : EData V} {w : V} : C.eval sc te = .ok v → C.truthy v = true →
      C.string? v = some t → attrsOf C true sc as = .ok d → fragScope C sc cs = .ok s →
      RaisesL g f (0 :: p) 0 s cs w → Raises g f p sc (.dynamic ns te as cs) w
  | ifb {f : Nat} {p : List Nat} {sc s : Scope V} {t : Js} {c a : List RNode} {v w : V} : C.eval sc t = .ok v →
      fragScope C sc (if C.truthy v then c else a) = .ok s →
      RaisesL g f p 0 s (if C.truthy v then c else a) w → Raises g f p sc (.ifb t c a) w
  | item {f : Nat} {p : List Nat} {sc s0 s : Scope V} {coll : Js} {ctx : Option Js} {idx : Option String}
      {key : Option Js} {body fb : List RNode} {scs : List (Scope V)} {keys : List V} {j : Nat} {w : V}
      {done : List (Inst V)} : ItemsOf C sc coll ctx idx key scs keys → scs[j]? = some s0 →
      mapR (fun (s0, j) => do
        let s ← fragScope C s0 body
        let c ← mList P C g (mount P C g f) (j :: 1 :: p) 0 s body
        pure (Inst.item ((keys[j]?).getD (C.index j)) c)) ((indexed scs 0).take j) = .ok done →
      fragScope C s0 body = .ok s → RaisesL g f (j :: 1 :: p) 0 s body w →
      Raises g f p sc (.each coll ctx idx key body fb) w
  | fallback {f : Nat} {p : List Nat} {sc s : Scope V} {coll : Js} {ctx : Option Js} {idx : Option String}
      {key : Option Js} {body fb : List RNode} {v w : V} : C.eval sc coll = .ok v → C.list v = .ok [] →
      fragScope C sc fb = .ok s → RaisesL g f (0 :: p) 0 s fb w → Raises g f p sc (.each coll ctx idx key body fb) w
  | key {f : Nat} {p : List Nat} {sc s : Scope V} {e : Js} {body : List RNode} {v w : V} : C.eval sc e = .ok v →
      fragScope C sc body = .ok s → RaisesL g f p 0 s body w → Raises g f p sc (.key e body) w
  | await {f : Nat} {p : List Nat} {sc s0 s : Scope V} {e : Js} {pend tb cb ns : List RNode} {tp cp : Option Js}
      {h : Bool} {b : Nat} {w : V} : AwaitShows C sc e pend tp tb cp cb b s0 ns → (b = 2 → h = true) →
      fragScope C s0 ns = .ok s → RaisesL g f p 0 s ns w → Raises g f p sc (.await e pend tp tb cp cb h) w
  | render {f : Nat} {p : List Nat} {sc clo s s' : Scope V} {fn : String} {args : List Js} {o : Bool} {sid : Nat}
      {d : SnipDef} {vs : List V} {w : V} : sc.lookup fn = some (.snip sid clo) →
      args.mapM (C.eval sc) = .ok vs → P.snip sid = some d → snippetScope C clo d vs = .ok s →
      fragScope C s d.body = .ok s' → RaisesL g f p 0 s' d.body w → Raises g (f + 1) p sc (.render fn args o) w
  | comp {f : Nat} {p : List Nat} {sc s s' : Scope V} {name : String} {props : List (String × AVal)}
      {sn : List (String × Nat)} {d : CompDef} {vals : List (String × V)} {w : V} :
      props.mapM (fun (n, a) => do let v ← attrValue C sc a; pure (n, v)) = .ok vals → P.comp name = some d →
      propScope C sc d vals sn = .ok s → fragScope C s d.body = .ok s' → RaisesL g f p 0 s' d.body w →
      Raises g (f + 1) p sc (.comp name props sn) w
  | boundary {f : Nat} {p : List Nat} {sc s : Scope V} {cs : List RNode} {w : V} : fragScope C sc cs = .ok s →
      RaisesL g f p 0 s cs w → Raises g f p sc (.boundary none cs) w
  | failed {f : Nat} {p : List Nat} {sc s s1 s2 : Scope V} {sid : Nat} {d : SnipDef} {cs : List RNode} {w0 w : V} :
      fragScope C sc cs = .ok s → RaisesL g (f + 1) p 0 s cs w0 → P.snip sid = some d →
      snippetScope C sc d [w0, C.reset] = .ok s1 → fragScope C s1 d.body = .ok s2 →
      RaisesL g f (1 :: p) 0 s2 d.body w → Raises g (f + 1) p sc (.boundary (some sid) cs) w
/-- `Raises` for the nodes of a fragment, instantiated in order: the nodes before the one that raises are
    instantiated normally (markup.expression-tag.throws). -/
inductive RaisesL (g : Nat) : Nat → List Nat → Nat → Scope V → List RNode → V → Prop
  | here {f : Nat} {p : List Nat} {i : Nat} {sc : Scope V} {n : RNode} {ns : List RNode} {w : V} :
      Raises g f (i :: p) sc n w → RaisesL g f p i sc (n :: ns) w
  | there {f : Nat} {p : List Nat} {i : Nat} {sc : Scope V} {n : RNode} {ns : List RNode} {x : Inst V} {w : V} :
      mNode P C g (mount P C g f) (i :: p) sc n = .ok x → RaisesL g f p (i + 1) sc ns w →
      RaisesL g f p i sc (n :: ns) w
end

variable {P C}

theorem mapR_error {α β : Type} {F : α → R V β} {w : Err V} : ∀ {l : List α} {j : Nat} {a : α} {done : List β},
    l[j]? = some a → mapR F (l.take j) = .ok done → F a = .error w → mapR F l = .error w
  | [], _, _, _, h, _, _ => by simp at h
  | x :: l, 0, a, _, h, _, he => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [mapR, he]; rfl
  | x :: l, j + 1, a, _, h, hd, he => by
    simp only [List.take_succ_cons, mapR] at hd
    obtain ⟨b, hb, hd⟩ := E.bind_ok hd
    obtain ⟨bs, hbs, _⟩ := E.bind_ok hd
    simp only [mapR, hb]
    show (mapR F l >>= _) = _
    rw [mapR_error (by simpa using h) hbs he]; rfl

mutual
theorem raises_node {g f : Nat} {p : List Nat} {sc : Scope V} {n : RNode} {w : V} :
    Raises P C g f p sc n w → mNode P C g (mount P C g f) p sc n = .error (.js w)
  | .text h => by simp only [mNode, run_throws C h]; rfl
  | .element h1 h2 h => by
    simp only [mNode, h1]; show (fragScope C _ _ >>= _) = _; rw [h2]
    show (mList .. >>= _) = _; rw [raises_list h]; rfl
  | .dynamic h1 h2 h3 h4 h5 h => by
    simp only [mNode, h1]; show (if _ then _ else _) = _; rw [ite_eq_left h2, h3]
    show (attrsOf .. >>= _) = _; rw [h4]; show (fragScope C _ _ >>= _) = _; rw [h5]
    show (mList .. >>= _) = _; rw [raises_list h]; rfl
  | .ifb (v := v) h1 h2 h => by
    simp only [mNode, h1]; show (if _ then _ else _) = _
    cases hb : C.truthy v <;> simp only [hb] at h2 h ⊢
    all_goals
      show (fragScope C _ _ >>= _) = _
      simp only [Bool.false_eq_true, ite_false, ite_true] at h2 h
      rw [h2]; show (mList .. >>= _) = _; rw [raises_list h]; rfl
  | .item (j := j) ⟨v, xs, h1, h2, h3, h4, h5, h6⟩ hj hd hs h => by
    simp only [mNode]; rw [h1]; simp only [bind, Except.bind, h2]; rw [h3]
    simp only [h4, h5, h6, Bool.false_eq_true, ite_false]
    erw [mapR_error (w := .js w) (indexed_getElem _ 0 j _ hj) hd (by
      simp only [Nat.zero_add, bind, Except.bind, hs, raises_list h])]
  | .fallback (key := key) h1 h2 h3 h => by
    have hk : eachKeys C key [] = .ok [] := by cases key <;> rfl
    simp only [mNode, bind, Except.bind, h1, h2, indexed, List.mapM_nil, pure, Except.pure, hk, hasDup,
      Bool.false_eq_true, ite_false, List.isEmpty_nil, ite_true, h3, raises_list h]
  | .key h1 h2 h => by
    simp only [mNode, h1]; show (fragScope C _ _ >>= _) = _; rw [h2]
    show (mList .. >>= _) = _; rw [raises_list h]; rfl
  | .await (tp := tp) (cp := cp) hsh hb h2 h => by
    cases hsh with
    | pending h1 h3 => simp only [mNode, bind, Except.bind, h1, h3, h2, raises_list h]
    | value h1 h3 h4 =>
      cases tp with
      | none => cases h4; simp only [mNode, bind, Except.bind, pure, Except.pure, h1, h3, h2, raises_list h]
      | some q => simp only [mNode, bind, Except.bind, h1, h3, show C.bind sc q _ = _ from h4, h2, raises_list h]
    | rejected h1 h3 h4 =>
      cases cp with
      | none =>
        cases h4
        simp only [mNode, bind, Except.bind, pure, Except.pure, h1, h3, hb rfl, ite_true, h2, raises_list h]
      | some q =>
        simp only [mNode, bind, Except.bind, h1, h3, hb rfl, ite_true, show C.bind sc q _ = _ from h4, h2,
          raises_list h]
  | .render h1 h2 h3 h4 h5 h => by
    simp only [mNode, h1]; show (List.mapM _ _ >>= _) = _; rw [h2]; simp only [bind, Except.bind, h3, h4]
    simp only [mount, bind, Except.bind, h5, raises_list h]
  | .comp h1 h2 h3 h4 h => by
    simp only [mNode]; rw [h1]; simp only [bind, Except.bind, h2, h3]
    simp only [mount, bind, Except.bind, h4, raises_list h]
  | .boundary h1 h => by
    simp only [mNode, h1, bind, Except.bind, raises_list h]; rfl
  | .failed h1 h0 h2 h3 h4 h => by
    simp only [mNode, h1, bind, Except.bind, raises_list h0, h2, h3]
    simp only [mount, bind, Except.bind, h4, raises_list h]
theorem raises_list {g f : Nat} {p : List Nat} {i : Nat} {sc : Scope V} {ns : List RNode} {w : V} :
    RaisesL P C g f p i sc ns w → mList P C g (mount P C g f) p i sc ns = .error (.js w)
  | .here h => by simp only [mList, raises_node h]; rfl
  | .there h1 h => by
    simp only [mList, h1]; show (mList .. >>= _) = _; rw [raises_list h]; rfl
end

/-- **An exception of an expression propagates from the instantiation** (markup.expression-tag.throws): when
    `mount` reaches a run with an expression that throws `w`, at any depth, it ends with `w`. -/
theorem raises_mount {g f : Nat} {p : List Nat} {sc s : Scope V} {ns : List RNode} {w : V}
    (hs : fragScope C sc ns = .ok s) (h : RaisesL P C g f p 0 s ns w) :
    mount P C g (f + 1) p sc ns = .error (.js w) := by
  simp only [mount, bind, Except.bind, hs, raises_list h]

/-- **A boundary with a `failed` snippet catches it** (markup.expression-tag.throws, sec-createboundary): its
    instance is that of the snippet with `w` and no node of the content is left. -/
theorem boundary_mount {g f : Nat} {p : List Nat} {sc s : Scope V} {cs : List RNode} {w : V} {sid : Nat}
    {d : SnipDef} (hs : fragScope C sc cs = .ok s) (h : RaisesL P C g f p 0 s cs w) (hd : P.snip sid = some d) :
    mNode P C g (mount P C g f) p sc (.boundary (some sid) cs) = (do
      let s ← snippetScope C sc d [w, C.reset]
      let c ← mount P C g f (1 :: p) s d.body
      pure (.boundary (some w) c)) := by
  simp only [mNode, hs, bind, Except.bind, raises_list h, hd]

/-! ## Updates -/

variable (P C)

mutual
/-- The update of an instance of a node reaches a text run with an expression that throws `w`
    (markup.expression-tag.throws): in content that the update keeps, or in content that it creates. -/
inductive URaises (g : Nat) : Nat → List Nat → Scope V → RNode → Inst V → V → Prop
  | text {f : Nat} {p : List Nat} {sc : Scope V} {ps : List TPart} {id : NodeId} {t : String} {w : V} :
      RunThrows C sc ps w → URaises g f p sc (.text ps) (.text id t) w
  | element {f : Nat} {p : List Nat} {sc s : Scope V} {ns ns' : Ns} {t t' : String} {as : List RAttr}
      {cs : List RNode} {id : NodeId} {d d' : EData V} {ks : List (Inst V)} {w : V} :
      attrsOf C false sc as = .ok d → fragScope C sc cs = .ok s → URaisesL g f p 0 s cs ks w →
      URaises g f p sc (.element ns t as cs) (.elem id ns' t' d' ks) w
  | dynamic {f : Nat} {p : List Nat} {sc s : Scope V} {ns ns' : Ns} {te : Js} {as : List RAttr} {cs : List RNode}
      {v : V} {t t' : String} {id : NodeId} {d d' : EData V} {ks : List (Inst V)} {w : V} : C.eval sc te = .ok v →
      C.truthy v = true → C.string? v = some t → attrsOf C true sc as = .ok d → fragScope C sc cs = .ok s →
      URaisesL g f (0 :: p) 0 s cs ks w →
      URaises g f p sc (.dynamic ns te as cs) (.dyn (some t) [.elem id ns' t' d' ks]) w
  | dynamicChange {f : Nat} {p : List Nat} {sc s : Scope V} {ns ns' : Ns} {te : Js} {as : List RAttr}
      {cs : List RNode} {v : V} {t t0 t' : String} {id : NodeId} {d d' : EData V} {ks : List (Inst V)} {w : V} :
      C.eval sc te = .ok v → C.truthy v = true → C.string? v = some t → t0 ≠ t → attrsOf C true sc as = .ok d →
      fragScope C sc cs = .ok s → RaisesL P C g f (0 :: p) 0 s cs w →
      URaises g f p sc (.dynamic ns te as cs) (.dyn (some t0) [.elem id ns' t' d' ks]) w
  | dynamicShow {f : Nat} {p : List Nat} {sc s : Scope V} {ns : Ns} {te : Js} {as : List RAttr} {cs : List RNode}
      {v : V} {t : String} {d : EData V} {c : List (Inst V)} {w : V} :
      C.eval sc te = .ok v → C.truthy v = true → C.string? v = some t → attrsOf C true sc as = .ok d →
      fragScope C sc cs = .ok s → RaisesL P C g f (0 :: p) 0 s cs w →
      URaises g f p sc (.dynamic ns te as cs) (.dyn none c) w
  | ifSame {f : Nat} {p : List Nat} {sc s : Scope V} {t : Js} {c a : List RNode} {v w : V} {ks : List (Inst V)} :
      C.eval sc t = .ok v → fragScope C sc (if C.truthy v then c else a) = .ok s →
      URaisesL g f p 0 s (if C.truthy v then c else a) ks w → URaises g f p sc (.ifb t c a) (.ifb (C.truthy v) ks) w
  | ifSwitch {f : Nat} {p : List Nat} {sc s : Scope V} {t : Js} {c a : List RNode} {v w : V}
      {ks : List (Inst V)} : C.eval sc t = .ok v → fragScope C sc (if C.truthy v then c else a) = .ok s →
      RaisesL P C g f p 0 s (if C.truthy v then c else a) w →
      URaises g f p sc (.ifb t c a) (.ifb (!C.truthy v) ks) w
  | itemKept {f : Nat} {p : List Nat} {sc s0 s : Scope V} {coll : Js} {ctx : Option Js} {idx : Option String}
      {key : Option Js} {body fb : List RNode} {scs : List (Scope V)} {keys : List V} {j : Nat} {w k0 : V}
      {items fbI done ks : List (Inst V)} {on : Bool} : ItemsOf C sc coll ctx idx key scs keys →
      scs[j]? = some s0 → mapR (fun (s0, j) => do
        let s ← fragScope C s0 body
        let k := (keys[j]?).getD (C.index j)
        match reuse C key.isSome items k j with
        | some (k0, c) => do
          let c' ← uList P C g (mount P C g f) (update P C g f) (j :: 1 :: p) 0 s body c
          pure (Inst.item k0 c')
        | none => do
          let c' ← mList P C g (mount P C g f) (j :: 1 :: p) 0 s body
          pure (Inst.item k c')) ((indexed scs 0).take j) = .ok done →
      reuse C key.isSome items ((keys[j]?).getD (C.index j)) j = some (k0, ks) → fragScope C s0 body = .ok s →
      URaisesL g f (j :: 1 :: p) 0 s body ks w →
      URaises g f p sc (.each coll ctx idx key body fb) (.each items on fbI) w
  | itemNew {f : Nat} {p : List Nat} {sc s0 s : Scope V} {coll : Js} {ctx : Option Js} {idx : Option String}
      {key : Option Js} {body fb : List RNode} {scs : List (Scope V)} {keys : List V} {j : Nat} {w : V}
      {items fbI done : List (Inst V)} {on : Bool} : ItemsOf C sc coll ctx idx key scs keys →
      scs[j]? = some s0 → mapR (fun (s0, j) => do
        let s ← fragScope C s0 body
        let k := (keys[j]?).getD (C.index j)
        match reuse C key.isSome items k j with
        | some (k0, c) => do
          let c' ← uList P C g (mount P C g f) (update P C g f) (j :: 1 :: p) 0 s body c
          pure (Inst.item k0 c')
        | none => do
          let c' ← mList P C g (mount P C g f) (j :: 1 :: p) 0 s body
          pure (Inst.item k c')) ((indexed scs 0).take j) = .ok done →
      reuse C key.isSome items ((keys[j]?).getD (C.index j)) j = none → fragScope C s0 body = .ok s →
      RaisesL P C g f (j :: 1 :: p) 0 s body w →
      URaises g f p sc (.each coll ctx idx key body fb) (.each items on fbI) w
  | fallbackKept {f : Nat} {p : List Nat} {sc s : Scope V} {coll : Js} {ctx : Option Js} {idx : Option String}
      {key : Option Js} {body fb : List RNode} {v w : V} {items fbI : List (Inst V)} : C.eval sc coll = .ok v →
      C.list v = .ok [] → fragScope C sc fb = .ok s → URaisesL g f (0 :: p) 0 s fb fbI w →
      URaises g f p sc (.each coll ctx idx key body fb) (.each items true fbI) w
  | fallbackNew {f : Nat} {p : List Nat} {sc s : Scope V} {coll : Js} {ctx : Option Js} {idx : Option String}
      {key : Option Js} {body fb : List RNode} {v w : V} {items fbI : List (Inst V)} : C.eval sc coll = .ok v →
      C.list v = .ok [] → fragScope C sc fb = .ok s → RaisesL P C g f (0 :: p) 0 s fb w →
      URaises g f p sc (.each coll ctx idx key body fb) (.each items false fbI) w
  | keySame {f : Nat} {p : List Nat} {sc s : Scope V} {e : Js} {body : List RNode} {k v w : V}
      {ks : List (Inst V)} : C.eval sc e = .ok v → fragScope C sc body = .ok s → C.sameValueZero k v = true →
      URaisesL g f p 0 s body ks w → URaises g f p sc (.key e body) (.key k ks) w
  | keyChange {f : Nat} {p : List Nat} {sc s : Scope V} {e : Js} {body : List RNode} {k v w : V}
      {ks : List (Inst V)} : C.eval sc e = .ok v → fragScope C sc body = .ok s → C.sameValueZero k v = false →
      RaisesL P C g f p 0 s body w → URaises g f p sc (.key e body) (.key k ks) w
  | awaitSame {f : Nat} {p : List Nat} {sc s0 s : Scope V} {e : Js} {pend tb cb ns : List RNode}
      {tp cp : Option Js} {h : Bool} {b : Nat} {ks : List (Inst V)} {w : V} :
      AwaitShows C sc e pend tp tb cp cb b s0 ns → (b = 2 → h = true) → fragScope C s0 ns = .ok s →
      URaisesL g f p 0 s ns ks w → URaises g f p sc (.await e pend tp tb cp cb h) (.await b ks) w
  | awaitChange {f : Nat} {p : List Nat} {sc s0 s : Scope V} {e : Js} {pend tb cb ns : List RNode}
      {tp cp : Option Js} {h : Bool} {b b' : Nat} {ks : List (Inst V)} {w : V} :
      AwaitShows C sc e pend tp tb cp cb b s0 ns → (b = 2 → h = true) → b' ≠ b → fragScope C s0 ns = .ok s →
      RaisesL P C g f p 0 s ns w → URaises g f p sc (.await e pend tp tb cp cb h) (.await b' ks) w
  | render {f : Nat} {p : List Nat} {sc clo s s' : Scope V} {fn : String} {args : List Js} {o : Bool} {sid : Nat}
      {d : SnipDef} {vs : List V} {ks : List (Inst V)} {w : V} : sc.lookup fn = some (.snip sid clo) →
      args.mapM (C.eval sc) = .ok vs → P.snip sid = some d → snippetScope C clo d vs = .ok s →
      fragScope C s d.body = .ok s' → URaisesL g f p 0 s' d.body ks w →
      URaises g (f + 1) p sc (.render fn args o) (.call sid ks) w
  | renderNew {f : Nat} {p : List Nat} {sc clo s s' : Scope V} {fn : String} {args : List Js} {o : Bool} {sid : Nat}
      {d : SnipDef} {vs : List V} {x : Inst V} {w : V} : sc.lookup fn = some (.snip sid clo) →
      args.mapM (C.eval sc) = .ok vs → P.snip sid = some d → snippetScope C clo d vs = .ok s →
      (∀ ks, x ≠ .call sid ks) → fragScope C s d.body = .ok s' → RaisesL P C g f p 0 s' d.body w →
      URaises g (f + 1) p sc (.render fn args o) x w
  | comp {f : Nat} {p : List Nat} {sc s s' : Scope V} {name : String} {props : List (String × AVal)}
      {sn : List (String × Nat)} {d : CompDef} {vals : List (String × V)} {ks : List (Inst V)} {w : V} :
      props.mapM (fun (n, a) => do let v ← attrValue C sc a; pure (n, v)) = .ok vals → P.comp name = some d →
      propScope C sc d vals sn = .ok s → fragScope C s d.body = .ok s' → URaisesL g f p 0 s' d.body ks w →
      URaises g (f + 1) p sc (.comp name props sn) (.comp ks) w
  | boundary {f : Nat} {p : List Nat} {sc s : Scope V} {cs : List RNode} {ks : List (Inst V)} {w : V} :
      fragScope C sc cs = .ok s → URaisesL g f p 0 s cs ks w →
      URaises g f p sc (.boundary none cs) (.boundary none ks) w
  | failed {f : Nat} {p : List Nat} {sc s s1 s2 : Scope V} {sid : Nat} {d : SnipDef} {cs : List RNode}
      {ks : List (Inst V)} {w0 w : V} : fragScope C sc cs = .ok s → URaisesL g (f + 1) p 0 s cs ks w0 →
      P.snip sid = some d → snippetScope C sc d [w0, C.reset] = .ok s1 → fragScope C s1 d.body = .ok s2 →
      RaisesL P C g f (1 :: p) 0 s2 d.body w → URaises g (f + 1) p sc (.boundary (some sid) cs) (.boundary none ks) w
  | failedAgain {f : Nat} {p : List Nat} {sc s1 s2 s3 s4 : Scope V} {sid : Nat} {d : SnipDef} {cs : List RNode}
      {ks : List (Inst V)} {e0 w0 w : V} : P.snip sid = some d → snippetScope C sc d [e0, C.reset] = .ok s1 →
      fragScope C s1 d.body = .ok s2 → URaisesL g f (1 :: p) 0 s2 d.body ks w0 →
      snippetScope C sc d [w0, C.reset] = .ok s3 → fragScope C s3 d.body = .ok s4 →
      RaisesL P C g f (1 :: p) 0 s4 d.body w →
      URaises g (f + 1) p sc (.boundary (some sid) cs) (.boundary (some e0) ks) w
/-- `URaises` for the nodes of a fragment, updated in order (markup.expression-tag.throws). -/
inductive URaisesL (g : Nat) : Nat → List Nat → Nat → Scope V → List RNode → List (Inst V) → V → Prop
  | here {f : Nat} {p : List Nat} {i : Nat} {sc : Scope V} {n : RNode} {ns : List RNode} {x : Inst V}
      {xs : List (Inst V)} {w : V} : URaises g f (i :: p) sc n x w → URaisesL g f p i sc (n :: ns) (x :: xs) w
  | there {f : Nat} {p : List Nat} {i : Nat} {sc : Scope V} {n : RNode} {ns : List RNode} {x x' : Inst V}
      {xs : List (Inst V)} {w : V} : uNode P C g (mount P C g f) (update P C g f) (i :: p) sc n x = .ok x' →
      URaisesL g f p (i + 1) sc ns xs w → URaisesL g f p i sc (n :: ns) (x :: xs) w
end

variable {P C}

set_option maxHeartbeats 1000000 in
mutual
theorem uraises_node {g f : Nat} {p : List Nat} {sc : Scope V} {n : RNode} {x : Inst V} {w : V} :
    URaises P C g f p sc n x w → uNode P C g (mount P C g f) (update P C g f) p sc n x = .error (.js w)
  | .text h => by simp only [uNode, run_throws C h]; rfl
  | .element h1 h2 h => by simp only [uNode, bind, Except.bind, h1, h2, uraises_list h]
  | .dynamic h1 h2 h3 h4 h5 h => by
    simp only [uNode, bind, Except.bind, h1, h2, ite_true, h3, h4, h5, uraises_list h]
  | .dynamicChange h1 h2 h3 hne h4 h5 h => by
    simp only [uNode, bind, Except.bind, h1, h2, ite_true, h3, hne, ite_false, h4, h5, raises_list h]
  | .dynamicShow h1 h2 h3 h4 h5 h => by
    simp only [uNode, bind, Except.bind, h1, h2, ite_true, h3, h4, h5, raises_list h]
  | .ifSame (v := v) h1 h2 h => by
    cases hb : C.truthy v <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true] at h2 h
    all_goals simp only [uNode, bind, Except.bind, h1, hb, h2, uraises_list h, Bool.false_eq_true, ite_false,
      ite_true]
  | .ifSwitch (v := v) h1 h2 h => by
    cases hb : C.truthy v <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true] at h2 h
    all_goals simp only [uNode, bind, Except.bind, h1, hb, h2, raises_list h, Bool.false_eq_true, ite_false,
      ite_true, Bool.not_true, Bool.not_false]
  | .itemKept (j := j) ⟨v, xs, h1, h2, h3, h4, h5, h6⟩ hj hd hr hs h => by
    simp only [uNode]; rw [h1]; simp only [bind, Except.bind, h2]; rw [h3]
    simp only [h4, h5, h6, Bool.false_eq_true, ite_false]
    erw [mapR_error (w := .js w) (indexed_getElem _ 0 j _ hj) hd (by
      simp only [Nat.zero_add, bind, Except.bind, hs, hr, uraises_list h])]
  | .itemNew (j := j) ⟨v, xs, h1, h2, h3, h4, h5, h6⟩ hj hd hr hs h => by
    simp only [uNode]; rw [h1]; simp only [bind, Except.bind, h2]; rw [h3]
    simp only [h4, h5, h6, Bool.false_eq_true, ite_false]
    erw [mapR_error (w := .js w) (indexed_getElem _ 0 j _ hj) hd (by
      simp only [Nat.zero_add, bind, Except.bind, hs, hr, raises_list h])]
  | .fallbackKept (key := key) h1 h2 h3 h => by
    have hk : eachKeys C key [] = .ok [] := by cases key <;> rfl
    simp only [uNode, bind, Except.bind, h1, h2, indexed, List.mapM_nil, pure, Except.pure, hk, hasDup,
      Bool.false_eq_true, ite_false, List.isEmpty_nil, ite_true, h3, uraises_list h]
  | .fallbackNew (key := key) h1 h2 h3 h => by
    have hk : eachKeys C key [] = .ok [] := by cases key <;> rfl
    simp only [uNode, bind, Except.bind, h1, h2, indexed, List.mapM_nil, pure, Except.pure, hk, hasDup,
      Bool.false_eq_true, ite_false, List.isEmpty_nil, ite_true, h3, raises_list h]
  | .keySame h1 h2 h3 h => by simp only [uNode, bind, Except.bind, h1, h2, h3, ite_true, uraises_list h]
  | .keyChange h1 h2 h3 h => by
    simp only [uNode, bind, Except.bind, h1, h2, h3, Bool.false_eq_true, ite_false, raises_list h]
  | .awaitSame (tp := tp) (cp := cp) hsh hb h2 h => by
    cases hsh with
    | pending h1 h3 => simp only [uNode, bind, Except.bind, h1, h3, h2, ite_true, uraises_list h]
    | value h1 h3 h4 =>
      cases tp with
      | none => cases h4; simp only [uNode, bind, Except.bind, pure, Except.pure, h1, h3, h2, ite_true, uraises_list h]
      | some q =>
        simp only [uNode, bind, Except.bind, h1, h3, show C.bind sc q _ = _ from h4, h2, ite_true, uraises_list h]
    | rejected h1 h3 h4 =>
      cases cp with
      | none =>
        cases h4
        simp only [uNode, bind, Except.bind, pure, Except.pure, h1, h3, hb rfl, ite_true, h2, ite_true, uraises_list h]
      | some q =>
        simp only [uNode, bind, Except.bind, h1, h3, hb rfl, ite_true, show C.bind sc q _ = _ from h4, h2, ite_true,
          uraises_list h]
  | .awaitChange (tp := tp) (cp := cp) hsh hb hne h2 h => by
    cases hsh with
    | pending h1 h3 => simp only [uNode, bind, Except.bind, h1, h3, h2, hne, ite_false, raises_list h]
    | value h1 h3 h4 =>
      cases tp with
      | none => cases h4; simp only [uNode, bind, Except.bind, pure, Except.pure, h1, h3, h2, hne, ite_false, raises_list h]
      | some q =>
        simp only [uNode, bind, Except.bind, h1, h3, show C.bind sc q _ = _ from h4, h2, hne, ite_false, raises_list h]
    | rejected h1 h3 h4 =>
      cases cp with
      | none =>
        cases h4
        simp only [uNode, bind, Except.bind, pure, Except.pure, h1, h3, hb rfl, ite_true, h2, hne, ite_false, raises_list h]
      | some q =>
        simp only [uNode, bind, Except.bind, h1, h3, hb rfl, ite_true, show C.bind sc q _ = _ from h4, h2, hne, ite_false,
          raises_list h]
  | .render h1 h2 h3 h4 h5 h => by
    simp only [uNode, h1]; rw [h2]
    simp only [bind, Except.bind, h3, h4, ite_true, update, h5, uraises_list h]
  | .renderNew (sid := sid) (x := x) h1 h2 h3 h4 hne h5 h => by
    simp only [uNode, h1]; rw [h2]
    simp only [bind, Except.bind, h3, h4]
    cases x with
    | call sid0 ks =>
      have h0 : sid0 ≠ sid := fun e => hne ks (by rw [e])
      simp only [h0, ite_false, mount, bind, Except.bind, h5, raises_list h]
    | _ => simp only [mount, bind, Except.bind, h5, raises_list h]
  | .comp h1 h2 h3 h4 h => by
    simp only [uNode]; rw [h1]
    simp only [bind, Except.bind, h2, h3, update, h4, uraises_list h]
  | .boundary h1 h => by
    simp only [uNode, h1, bind, Except.bind, uraises_list h]; rfl
  | .failed h1 h0 h2 h3 h4 h => by
    simp only [uNode, h1, bind, Except.bind, uraises_list h0, h2, h3]
    simp only [mount, bind, Except.bind, h4, raises_list h]
  | .failedAgain h1 h2 h3 h0 h4 h5 h => by
    simp only [uNode, h1, bind, Except.bind, h2, update, h3, uraises_list h0, h4]
    simp only [mount, bind, Except.bind, h5, raises_list h]
theorem uraises_list {g f : Nat} {p : List Nat} {i : Nat} {sc : Scope V} {ns : List RNode} {xs : List (Inst V)}
    {w : V} : URaisesL P C g f p i sc ns xs w →
      uList P C g (mount P C g f) (update P C g f) p i sc ns xs = .error (.js w)
  | .here h => by simp only [uList, uraises_node h]; rfl
  | .there h1 h => by simp only [uList, bind, Except.bind, h1, uraises_list h]
end

/-- **An exception of an expression propagates from the update** (markup.expression-tag.throws): when
    `update` reaches a run with an expression that throws `w`, in content that it keeps or creates, it ends
    with `w`. -/
theorem raises_update {g f : Nat} {p : List Nat} {sc s : Scope V} {ns : List RNode} {xs : List (Inst V)} {w : V}
    (hs : fragScope C sc ns = .ok s) (h : URaisesL P C g f p 0 s ns xs w) :
    update P C g (f + 1) p sc ns xs = .error (.js w) := by
  simp only [update, bind, Except.bind, hs, uraises_list h]

/-- **A boundary with a `failed` snippet catches it in an update** (markup.expression-tag.throws,
    sec-boundaryfail): the content is replaced by a new instance of the snippet with `w`. -/
theorem boundary_update {g f : Nat} {p : List Nat} {sc s : Scope V} {cs : List RNode} {ks : List (Inst V)} {w : V}
    {sid : Nat} {d : SnipDef} (hs : fragScope C sc cs = .ok s) (h : URaisesL P C g f p 0 s cs ks w)
    (hd : P.snip sid = some d) :
    uNode P C g (mount P C g f) (update P C g f) p sc (.boundary (some sid) cs) (.boundary none ks) = (do
      let s ← snippetScope C sc d [w, C.reset]
      let c ← mount P C g f (1 :: p) s d.body
      pure (.boundary (some w) c)) := by
  simp only [uNode, hs, bind, Except.bind, uraises_list h, hd]

/-- **An exception of the shown `failed` snippet is caught as well** (markup.expression-tag.throws,
    sec-boundaryfail): the snippet is instantiated again with the new exception. When this instance throws
    too, the exception propagates (`URaises.failedAgain`). -/
theorem boundary_failed_update {g f : Nat} {p : List Nat} {sc s1 s2 : Scope V} {cs : List RNode}
    {ks : List (Inst V)} {e0 w : V} {sid : Nat} {d : SnipDef} (hd : P.snip sid = some d)
    (h1 : snippetScope C sc d [e0, C.reset] = .ok s1) (h2 : fragScope C s1 d.body = .ok s2)
    (h : URaisesL P C g f (1 :: p) 0 s2 d.body ks w) :
    uNode P C g (mount P C g (f + 1)) (update P C g (f + 1)) p sc (.boundary (some sid) cs) (.boundary (some e0) ks) =
      (do
        let s ← snippetScope C sc d [w, C.reset]
        let c ← mount P C g (f + 1) (1 :: p) s d.body
        pure (.boundary (some w) c)) := by
  simp only [uNode, hd, bind, Except.bind, h1, update, h2, uraises_list h]

end SvelteRender.Pkg02Markup08
