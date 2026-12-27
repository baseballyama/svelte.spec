/-
  Annex D.7 (SvelteSSR), package 10-template-tags-10: raw snippets on the server (snippet.raw.server) and in a
  hydration (snippet.raw.hydrate).

  * `server_raw`, `server_tag`, `server_events`: the server output of a raw snippet, its place, and that the
    server calls nothing else;
  * `server_client`: the client would create the element from the same String;
  * `hydrate_same`, `adopt_order`: which nodes a hydration adopts; `hydrated`: what it calls;
  * `hydrate_no_mismatch`: the hydration of the server output of the same component with the same state finds the
    nodes that it expects.

  See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Pkg10TemplateTags10Reqs

namespace SvelteSSR.Pkg10TemplateTags10

open SvelteRender (R Err)
open SvelteRender.Pkg10TemplateTags06 (Rd Sg Res Bnd Env Ops bndVal envLook eval Param paramScope itemEnvs lift
  lift_ok)
open SvelteStatic.Pkg00Front09 (rawInsert trim SingleElement raw_new)

set_option autoImplicit false

variable {V : Type} {O : Ops V} {P : Prog V}

/-! ## The server -/

theorem run_snd {α : Type} {ρ ρ' : String → Res V V} (h : ∀ x, (ρ x).2 = (ρ' x).2) : ∀ e : Rd V α,
    (e.run ρ).2 = (e.run ρ').2
  | .ret _ => rfl
  | .err _ => rfl
  | .read x k => by
    have hx := h x
    simp only [Rd.run]
    generalize ρ x = r at hx ⊢
    generalize ρ' x = r' at hx ⊢
    obtain ⟨t, r | v⟩ := r <;> obtain ⟨t', r' | v'⟩ := r' <;> simp at hx ⊢
    · exact hx
    · subst hx; exact run_snd h (k v)

theorem argVals_ok {σ : List V} {env : Env V} : ∀ {args : List (Rd V V)} {vs : List V},
    argVals O σ env args = .ok vs → vs.length = args.length ∧
      ∀ (i : Nat) (a : Rd V V), args[i]? = some a → ∃ v, vs[i]? = some v ∧ (eval O σ env a).2 = .ok v
  | [], _, h => by simp only [argVals] at h; cases h; simp
  | a :: as, _, h => by
    simp only [argVals] at h
    obtain ⟨v, h1, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨vs, h2, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    obtain ⟨h3, h4⟩ := argVals_ok h2
    refine ⟨by simp [h3], fun i b hb => ?_⟩
    cases i with
    | zero => simp at hb; subst hb; exact ⟨v, rfl, lift_ok h1⟩
    | succ i => simp at hb; simpa using h4 i b hb

/-- Every name yields the same in the scope of a raw snippet on the server and in its scope on the client. -/
theorem scope_same {σ : List V} {env root : Env V} : ∀ {args : List (Rd V V)} {vs : List V} (k : Nat),
    argVals O σ env args = .ok vs → ∀ x, (envLook O σ (getterBinds env k args ++ root) x).2 =
      (envLook O σ (getterBinds [] k (vs.map .ret) ++ root) x).2
  | [], _, _, h, _ => by simp only [argVals] at h; cases h; rfl
  | a :: as, _, k, h, x => by
    simp only [argVals] at h
    obtain ⟨v, h1, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨vs, h2, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    simp only [List.map_cons, getterBinds, List.cons_append, envLook]
    split
    · have := lift_ok h1; simpa [bndVal, eval, Rd.run] using this
    · exact scope_same (k + 1) h2 x

/-- **[snippet.raw.server]**, one raw snippet: the function is called with exactly one getter for each argument of
    the render tag; each getter returns the value of its argument; `render` is called, and the output is the
    String that it returns, trimmed. These two calls are the only events: `setup` is not called. -/
theorem server_raw {σ : List V} {env : Env V} {args : List (Rd V V)} {fn : RawFn V} {h : Str} {l : List (Ev V)}
    (hs : rawServer O σ P env args fn = .ok (h, l)) :
    l = [.call 0 args.length, .render 0] ∧
    ∃ genv obj html, (eval O σ genv (fn (getters args.length))).2 = .ok obj ∧
      (eval O σ genv obj.render).2 = .ok html ∧ h = trim html ∧
      ∀ (i : Nat) (a g : Rd V V), args[i]? = some a → (getters args.length)[i]? = some g →
        ∃ v, (eval O σ env a).2 = .ok v ∧ ∀ σ', eval O σ' genv g = ([], .ok v) := by
  simp only [rawServer] at hs
  obtain ⟨vs, h1, hs⟩ := SvelteRender.E.bind_ok hs
  obtain ⟨obj, h2, hs⟩ := SvelteRender.E.bind_ok hs
  obtain ⟨html, h3, hs⟩ := SvelteRender.E.bind_ok hs
  cases SvelteRender.E.pure_ok hs
  refine ⟨rfl, _, obj, html, lift_ok h2, lift_ok h3, rfl, fun i a g ha hg => ?_⟩
  obtain ⟨h4, h5⟩ := argVals_ok h1
  obtain ⟨v, h6, h7⟩ := h5 i a ha
  refine ⟨v, h7, fun σ' => ?_⟩
  have hl : (vs.map (Rd.ret (V := V))).length = args.length := by simp [h4]
  rw [getter_read (O := O) σ' [] P.root (args := vs.map .ret) (i := i) (a := .ret v) (g := g) (by simp [h6])
    (by rw [hl]; exact hg)]
  rfl

/-- The client, with the same state, gets the same object and the same String: so the element that it would
    create is the first node of the HTML that the server outputs. -/
theorem server_client {σ : List V} {env : Env V} {args : List (Rd V V)} {fn : RawFn V} {h : Str} {l : List (Ev V)}
    (hs : rawServer O σ P env args fn = .ok (h, l)) :
    ∃ obj html, (eval O σ (getterScope env args P.root) (fn (getters args.length))).2 = .ok obj ∧
      (eval O σ (getterScope env args P.root) obj.render).2 = .ok html ∧ h = trim html := by
  simp only [rawServer] at hs
  obtain ⟨vs, h1, hs⟩ := SvelteRender.E.bind_ok hs
  obtain ⟨obj, h2, hs⟩ := SvelteRender.E.bind_ok hs
  obtain ⟨html, h3, hs⟩ := SvelteRender.E.bind_ok hs
  cases SvelteRender.E.pure_ok hs
  have hx := scope_same (root := P.root) 0 h1
  exact ⟨obj, html, (run_snd hx _).trans (lift_ok h2), (run_snd hx _).trans (lift_ok h3), rfl⟩

theorem serList_append : ∀ a b : List Hn, serList (a ++ b) = serList a ++ serList b
  | [], _ => rfl
  | x :: a, b => by simp [serList, serList_append a b]
theorem markupL_append : ∀ a b : List Ht, markupL (a ++ b) = markupL a ++ markupL b
  | [], _ => rfl
  | x :: a, b => by simp [markupL, markupL_append a b]

/-- **[snippet.raw.server]**, the place: in the output of any fragment (at any depth: the output of a component is
    made of outputs of fragments), a render tag whose callee evaluates to the raw snippet `fn` outputs the String
    of `server_raw`, verbatim, after the output of the nodes before the tag and before that of the nodes after
    it. -/
theorem server_tag {σ : List V} {env : Env V} {callee : Rd V V} {opt : Bool} {args : List (Rd V V)}
    {post : List (Nd V)} {v : V} (hv : (eval O σ env callee).2 = .ok v) {i : Nat} (hi : O.snip? v = some i)
    {fn : RawFn V} (hd : P.defs[i]? = some (.raw fn)) : ∀ {n : Nat} {pre : List (Nd V)} {hs : List Ht}
    {l : List (Ev V)}, sL O σ P n env (pre ++ .render callee opt args :: post) = .ok (hs, l) →
    ∃ a la h b lb m, hs = a ++ .grp [.raw h] :: b ∧ sL O σ P n env pre = .ok (a, la) ∧
      rawServer O σ P env args fn = .ok (h, [.call 0 args.length, .render 0]) ∧
      sL O σ P m env post = .ok (b, lb) ∧ l = la ++ ([.call 0 args.length, .render 0] ++ lb) ∧
      serList (markupL hs) = serList (markupL a) ++ (h ++ serList (markupL b))
  | 0, _, _, _, h => by simp only [sL] at h; cases h
  | n + 1, [], _, _, h => by
    simp only [List.nil_append, sL] at h
    obtain ⟨⟨x, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨⟨b, l2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    cases n with
    | zero => simp only [sN] at h1; cases h1
    | succ n =>
      simp only [sN] at h1
      obtain ⟨t, h3, h1⟩ := SvelteRender.E.bind_ok h1
      rw [target_of (O := O) (P := P) opt hv hi hd] at h3
      cases h3
      obtain ⟨⟨ks, l3⟩, h4, h1⟩ := SvelteRender.E.bind_ok h1
      cases SvelteRender.E.pure_ok h1
      cases n with
      | zero => simp only [sT] at h4; cases h4
      | succ n =>
        simp only [sT] at h4
        obtain ⟨⟨out, l4⟩, h5, h7⟩ := SvelteRender.E.bind_ok h4
        cases SvelteRender.E.pure_ok h7
        have h6 := (server_raw h5).1
        subst h6
        exact ⟨[], [], out, b, l2, _, rfl, by simp [sL], h5, h2, rfl,
          by simp [markupL, markup, serList, serNode]⟩
  | n + 1, nd :: pre, _, _, h => by
    simp only [List.cons_append, sL] at h
    obtain ⟨⟨x, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨⟨b, l2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    obtain ⟨a, la, out, b, lb, m, a1, a2, a3, a4, a5, a6⟩ := server_tag hv hi hd h2
    subst a1; subst a5
    refine ⟨x :: a, l1 ++ la, out, b, lb, m, rfl, ?_, a3, a4, by simp, ?_⟩
    · simp only [sL, h1, a2]; rfl
    · simp only [markupL, serList_append, a6]; simp

/-- The events of the server: calls of the function given to `createRawSnippet`, and of `render`. -/
def ServerEv (e : Ev V) : Prop := (∃ n, e = .call 0 n) ∨ e = .render 0

theorem server_all (σ : List V) (n : Nat) :
    (∀ env ns hs l, sL O σ P n env ns = .ok (hs, l) → ∀ e ∈ l, ServerEv e) ∧
    (∀ env nd h l, sN O σ P n env nd = .ok (h, l) → ∀ e ∈ l, ServerEv e) ∧
    (∀ env s args hs l, sT O σ P n env s args = .ok (hs, l) → ∀ e ∈ l, ServerEv e) ∧
    (∀ es ns hs l, sFs O σ P n es ns = .ok (hs, l) → ∀ e ∈ l, ServerEv e) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h _ _ <;> simp only [sL, sN, sT, sFs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun env ns hs l h => ?_, fun env nd x l h => ?_, fun env s args hs l h => ?_, fun es ns hs l h => ?_⟩
    · cases ns with
      | nil => simp only [sL] at h; cases h; simp
      | cons nd ns =>
        simp only [sL] at h
        obtain ⟨⟨x, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨b, l2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        intro e he
        exact (List.mem_append.mp he).elim (i2 _ _ _ _ h1 e) (i1 _ _ _ _ h2 e)
    · cases nd with
      | text e =>
        simp only [sN] at h
        obtain ⟨v, _, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h; simp
      | el tag acts kids =>
        simp only [sN] at h
        obtain ⟨⟨ks, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h; exact i1 _ _ _ _ h1
      | ifb t c a =>
        simp only [sN] at h
        obtain ⟨v, _, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ks, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h; exact i1 _ _ _ _ h1
      | each coll ctx idx body =>
        simp only [sN] at h
        obtain ⟨v, _, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ks, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h; exact i4 _ _ _ _ h1
      | render callee opt args =>
        simp only [sN] at h
        obtain ⟨r, _, h⟩ := SvelteRender.E.bind_ok h
        cases r with
        | none => cases SvelteRender.E.pure_ok h; simp
        | some r =>
          obtain ⟨⟨ks, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
          cases SvelteRender.E.pure_ok h; exact i3 _ _ _ _ _ h1
    · cases s with
      | block ps body => simp only [sT] at h; exact i1 _ _ _ _ h
      | raw fn =>
        simp only [sT] at h
        obtain ⟨⟨x, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        rw [(server_raw h1).1]
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        exact he.elim (fun h => .inl ⟨_, h⟩) .inr
    · cases es with
      | nil => simp only [sFs] at h; cases h; simp
      | cons e es =>
        simp only [sFs] at h
        obtain ⟨⟨x, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨b, l2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        intro e he
        exact (List.mem_append.mp he).elim (i1 _ _ _ _ h1 e) (i4 _ _ _ _ h2 e)

/-- **[snippet.raw.server]**, `setup` is not called on the server: whatever the component is, the server calls
    neither `setup`, nor a teardown function, nor an effect of any raw snippet. -/
theorem server_events {σ : List V} {n : Nat} {env : Env V} {ns : List (Nd V)} {hs : List Ht} {l : List (Ev V)}
    (h : sL O σ P n env ns = .ok (hs, l)) : ∀ e ∈ l, (∃ n, e = .call 0 n) ∨ e = .render 0 :=
  (server_all σ n).1 _ _ _ _ h

/-! ## Hydration: which nodes are adopted -/

mutual
/-- The raw snippets in the server-rendered DOM, in document order: the identity of the first node, and the
    nodes. -/
def svRaws : Sv → List (Nat × List Hn)
  | .text _ => []
  | .el _ _ ks => svRawsL ks
  | .grp ks => svRawsL ks
  | .raw id ns => [(id, ns)]
/-- `svRaws` for a list. -/
def svRawsL : List Sv → List (Nat × List Hn)
  | [] => []
  | x :: xs => svRaws x ++ svRawsL xs
end

/-- What a hydration of a raw snippet took from the server-rendered DOM. -/
def took (r : RawIn V) : Nat × Option Hn := (r.b.el, r.b.first)
/-- The identity of the first node, and the node. -/
def firstOf (p : Nat × List Hn) : Nat × Option Hn := (p.1, p.2.head?)

theorem adopt_all (σ : List V) (n : Nat) :
    (∀ env ns ds st st' xs, mL O σ P n env ns (some ds) st = .ok (xs, st') →
      (rawsL xs).map took = (svRawsL ds).map firstOf) ∧
    (∀ env nd d st st' x, mN O σ P n env nd (some d) st = .ok (x, st') →
      (raws x).map took = (svRaws d).map firstOf) ∧
    (∀ env a s args ds st st' xs, mT O σ P n env a s args (some ds) st = .ok (xs, st') →
      (rawsL xs).map took = (svRawsL ds).map firstOf) ∧
    (∀ es ns ds st st' xs, mFs O σ P n es ns (some ds) st = .ok (xs, st') →
      (rawsL xs).map took = (svRawsL ds).map firstOf) := by
  have grp : ∀ {d : Sv} {o : Option (List Sv)}, takeGrp (V := V) (some d) = .ok o →
      ∃ ks, o = some ks ∧ d = .grp ks := by
    intro d o h; cases d <;> simp only [takeGrp, mismatch] at h <;> cases h; exact ⟨_, rfl, rfl⟩
  have cons : ∀ {ds : List Sv} {d : Option Sv} {ds' : Option (List Sv)}, uncons (V := V) (some ds) = .ok (d, ds') →
      ∃ x xs, d = some x ∧ ds' = some xs ∧ ds = x :: xs := by
    intro ds d ds' h; cases ds <;> simp only [uncons, mismatch] at h <;> cases h; exact ⟨_, _, rfl, rfl, rfl⟩
  have fin : ∀ {ds : List Sv} {u : Unit}, takeEnd (V := V) (some ds) = .ok u → ds = [] := by
    intro ds u h; cases ds <;> simp only [takeEnd, mismatch] at h <;> cases h; rfl
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [mL, mN, mT, mFs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun env ns ds st st' xs h => ?_, fun env nd d st st' x h => ?_,
      fun env a s args ds st st' xs h => ?_, fun es ns ds st st' xs h => ?_⟩
    · cases ns with
      | nil =>
        simp only [mL] at h
        obtain ⟨_, h1, z1⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok z1; rw [fin h1]; rfl
      | cons nd ns =>
        simp only [mL] at h
        obtain ⟨⟨d, ds'⟩, h0, z2⟩ := SvelteRender.E.bind_ok h
        obtain ⟨d0, ds0, rfl, rfl, rfl⟩ := cons h0
        obtain ⟨⟨x, st1⟩, h1, z3⟩ := SvelteRender.E.bind_ok z2
        obtain ⟨⟨xs1, st2⟩, h2, z4⟩ := SvelteRender.E.bind_ok z3
        cases SvelteRender.E.pure_ok z4
        simp [rawsL, svRawsL, i2 _ _ _ _ _ _ h1, i1 _ _ _ _ _ _ h2]
    · cases nd with
      | text e =>
        simp only [mN] at h
        obtain ⟨v, _, z5⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨id, st1⟩, h1, z6⟩ := SvelteRender.E.bind_ok z5
        cases SvelteRender.E.pure_ok z6
        cases d <;> simp only [takeText, mismatch] at h1 <;> cases h1; rfl
      | el tag acts kids =>
        simp only [mN] at h
        obtain ⟨⟨id, ds, st1⟩, h1, z7⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ks, st2⟩, h2, z8⟩ := SvelteRender.E.bind_ok z7
        cases SvelteRender.E.pure_ok z8
        cases d <;> simp only [takeEl, mismatch] at h1 <;> try cases h1
        split at h1 <;> cases h1
        simp [raws, svRaws, i1 _ _ _ _ _ _ h2]
      | ifb t c a =>
        simp only [mN] at h
        obtain ⟨v, _, z9⟩ := SvelteRender.E.bind_ok h
        obtain ⟨ds, h1, z10⟩ := SvelteRender.E.bind_ok z9
        obtain ⟨g, rfl, rfl⟩ := grp h1
        obtain ⟨⟨ks, st2⟩, h2, z11⟩ := SvelteRender.E.bind_ok z10
        cases SvelteRender.E.pure_ok z11
        simp [raws, rawsL, svRaws, i1 _ _ _ _ _ _ h2]
      | each coll ctx idx body =>
        simp only [mN] at h
        obtain ⟨v, _, z12⟩ := SvelteRender.E.bind_ok h
        obtain ⟨ds, h1, z13⟩ := SvelteRender.E.bind_ok z12
        obtain ⟨g, rfl, rfl⟩ := grp h1
        obtain ⟨⟨ks, st2⟩, h2, z14⟩ := SvelteRender.E.bind_ok z13
        cases SvelteRender.E.pure_ok z14
        simp [raws, svRaws, i4 _ _ _ _ _ _ h2]
      | render callee opt args =>
        simp only [mN] at h
        obtain ⟨ds, h1, z15⟩ := SvelteRender.E.bind_ok h
        obtain ⟨g, rfl, rfl⟩ := grp h1
        obtain ⟨r, _, z16⟩ := SvelteRender.E.bind_ok z15
        cases r with
        | none =>
          obtain ⟨_, h2, z17⟩ := SvelteRender.E.bind_ok z16
          cases SvelteRender.E.pure_ok z17; rw [fin h2]; rfl
        | some r =>
          obtain ⟨⟨ks, st2⟩, h2, z18⟩ := SvelteRender.E.bind_ok z16
          cases SvelteRender.E.pure_ok z18
          simp [raws, svRaws, i3 _ _ _ _ _ _ _ _ h2]
    · cases s with
      | block ps body =>
        simp only [mT] at h
        obtain ⟨⟨ks, st2⟩, h2, z19⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok z19
        simp [raws, rawsL, i1 _ _ _ _ _ _ h2]
      | raw fn =>
        simp only [mT] at h
        obtain ⟨srv, h1, z20⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨r, st2⟩, h2, z21⟩ := SvelteRender.E.bind_ok z20
        cases SvelteRender.E.pure_ok z21
        unfold takeRaw at h1
        split at h1 <;> cases h1
        · rename_i he; cases he
        · rename_i he; cases he
          obtain ⟨_, _, h3, _⟩ := (rawNew_ok h2).1.obj
          simp only at h3
          simp [raws, rawsL, svRaws, svRawsL, took, firstOf, h3.1, h3.2.1]
    · cases es with
      | nil =>
        simp only [mFs] at h
        obtain ⟨_, h1, z22⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok z22; rw [fin h1]; rfl
      | cons e es =>
        simp only [mFs] at h
        obtain ⟨⟨d, ds'⟩, h0, z23⟩ := SvelteRender.E.bind_ok h
        obtain ⟨d0, ds0, rfl, rfl, rfl⟩ := cons h0
        obtain ⟨g, h1, z24⟩ := SvelteRender.E.bind_ok z23
        obtain ⟨g, rfl, rfl⟩ := grp h1
        obtain ⟨⟨ks, st1⟩, h2, z25⟩ := SvelteRender.E.bind_ok z24
        obtain ⟨⟨xs1, st2⟩, h3, z26⟩ := SvelteRender.E.bind_ok z25
        cases SvelteRender.E.pure_ok z26
        simp [rawsL, raws, svRawsL, svRaws, i1 _ _ _ _ _ _ h2, i4 _ _ _ _ _ _ h3]

theorem took_effects {xs xs' : List (In V)} (h : (rawsL xs').map (·.b) = (rawsL xs).map (·.b)) :
    (rawsL xs').map took = (rawsL xs).map took := by
  have := congrArg (List.map fun b : Born V => (b.el, b.first)) h
  simp only [List.map_map] at this
  exact this

/-- **[snippet.raw.hydrate]**, the elements: after the hydration of any server-rendered DOM `ds` that completes, the
    rendered raw snippets have, one by one and in document order, the first nodes of the raw snippets in `ds`: the
    same nodes (identity) with the content that they had. -/
theorem adopt_order [DecidableEq V] {σ : List V} {n i : Nat} {ns : List (Nd V)} {ds : List Sv} {xs : List (In V)}
    {st : St V} (h : mountC O σ P n ns (some ds) ⟨i, []⟩ = .ok (xs, st)) :
    (rawsL xs).map (fun r => (r.b.el, r.b.first)) = (svRawsL ds).map fun p => (p.1, p.2.head?) := by
  obtain ⟨xs1, st1, l, h1, h2, _⟩ := mountC_ok h
  exact (took_effects (pL_ok h2).1).trans ((adopt_all σ n).1 _ _ _ _ _ _ h1)

/-- **[snippet.raw.hydrate]**, the calls: in a hydration, neither `render` is called nor an element inserted, for any
    raw snippet; for each rendered raw snippet the function is called with one getter per argument, its element is
    adopted, and then `setup`, when the object has one, is called once with the adopted element. -/
theorem hydrated [DecidableEq V] {σ : List V} {n i : Nat} {ns : List (Nd V)} {ds : List Sv} {xs : List (In V)}
    {st : St V} (h : mountC O σ P n ns (some ds) ⟨i, []⟩ = .ok (xs, st)) :
    (∀ e ∈ st.log, (∀ j, e ≠ .render j) ∧ (∀ j a, e ≠ .insert j a) ∧ ∀ j, e ≠ .warn j) ∧
    ∀ r ∈ rawsL xs, r.b.hyd = true ∧ lifeOf r.b.id st.log = [.call r.b.id r.b.n, .adopt r.b.id r.b.el] ++
      (match r.b.su with
        | some su => [.setup r.b.id ⟨r.b.el, r.b.first, some r.b.anchor⟩ su.say]
        | none => []) := by
  have hi := reach_inv (Reach.mount h)
  have hyd : ∀ r ∈ rawsL xs, r.b.hyd = true := fun r hr => by
    obtain ⟨r0, h1, h2, _⟩ := mounted_now h r hr
    rw [← h1, h2]; rfl
  have hl : ∀ r ∈ rawsL xs, lifeOf r.b.id st.log = [.call r.b.id r.b.n, .adopt r.b.id r.b.el] ++
      (match r.b.su with
        | some su => [.setup r.b.id ⟨r.b.el, r.b.first, some r.b.anchor⟩ su.say]
        | none => []) := fun r hr => by
    rw [hi.alive r hr]; unfold births; cases r.b.su <;> simp [hyd r hr]
  refine ⟨fun e he => ?_, fun r hr => ⟨hyd r hr, hl r hr⟩⟩
  by_cases hlife : e.life = true
  · -- every such event is about a raw snippet that is rendered now
    obtain ⟨xs1, st1, l, h1, h2, rfl⟩ := mountC_ok h
    obtain ⟨d, a1, _, _, _, _, a6⟩ := ((mount_led σ true n).1 _ _ _ _ _ _ rfl h1).each ⟨by simp, by simp⟩
    have hids : (rawsL xs).map (·.b.id) = (rawsL xs1).map (·.b.id) := by
      have := congrArg (List.map Born.id) (pL_ok h2).1; simpa [Function.comp_def] using this
    simp only [a1, List.nil_append] at he
    have hd : e ∈ d := (List.mem_append.mp he).elim id fun h => by
      rw [((pL_ok h2).2 e h).1] at hlife; cases hlife
    have hm : e.id ∈ (rawsL xs1).map (·.b.id) := by
      refine Decidable.byContradiction fun hn => ?_
      have h0 := a6 e.id (by simp) hn
      have : e ∈ about e.id d := List.mem_filter.mpr ⟨hd, by simp⟩
      rw [h0] at this; cases this
    rw [← hids] at hm
    obtain ⟨r, hr, h5⟩ := List.mem_map.mp hm
    have h6 : e ∈ lifeOf r.b.id ({ st1 with log := st1.log ++ l } : St V).log :=
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨by simp only [a1, List.nil_append]; exact he, by simp [h5]⟩, hlife⟩
    rw [hl r hr] at h6
    cases hs : r.b.su <;> simp [hs] at h6
    · rcases h6 with rfl | rfl <;> simp
    · rcases h6 with rfl | rfl | rfl <;> simp
  · cases e <;> simp [Ev.life] at hlife ⊢

/-! ## Hydration of the server output of the component -/

theorem hydrate_all (σ : List V) (m : Nat) :
    (∀ n env ns hs l i st st' xs, sL O σ P n env ns = .ok (hs, l) →
      mL O σ P m env ns (some (numberL i hs).1) st = .ok (xs, st') → ∀ r ∈ rawsL xs,
        ∃ tag a args fn h l, Made O P σ tag a args fn (some (r.b.el, parseHtml h)) r ∧
          rawServer O σ P tag args fn = .ok (h, l)) ∧
    (∀ n env nd x l i st st' y, sN O σ P n env nd = .ok (x, l) →
      mN O σ P m env nd (some (number i x).1) st = .ok (y, st') → ∀ r ∈ raws y,
        ∃ tag a args fn h l, Made O P σ tag a args fn (some (r.b.el, parseHtml h)) r ∧
          rawServer O σ P tag args fn = .ok (h, l)) ∧
    (∀ n env a s args hs l i st st' xs, sT O σ P n env s args = .ok (hs, l) →
      mT O σ P m env a s args (some (numberL i hs).1) st = .ok (xs, st') → ∀ r ∈ rawsL xs,
        ∃ tag a args fn h l, Made O P σ tag a args fn (some (r.b.el, parseHtml h)) r ∧
          rawServer O σ P tag args fn = .ok (h, l)) ∧
    (∀ n es ns hs l i st st' xs, sFs O σ P n es ns = .ok (hs, l) →
      mFs O σ P m es ns (some (numberL i hs).1) st = .ok (xs, st') → ∀ r ∈ rawsL xs,
        ∃ tag a args fn h l, Made O P σ tag a args fn (some (r.b.el, parseHtml h)) r ∧
          rawServer O σ P tag args fn = .ok (h, l)) := by
  induction m with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h _ _ <;> simp only [mL, mN, mT, mFs] at h <;> cases h
  | succ m ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun n env ns hs l i st st' xs hs' h => ?_, fun n env nd x l i st st' y hs' h => ?_,
      fun n env a s args hs l i st st' xs hs' h => ?_, fun n es ns hs l i st st' xs hs' h => ?_⟩
    · cases n with
      | zero => simp only [sL] at hs'; cases hs'
      | succ n =>
        cases ns with
        | nil =>
          simp only [mL] at h
          obtain ⟨_, _, z1⟩ := SvelteRender.E.bind_ok h
          cases SvelteRender.E.pure_ok z1; simp [rawsL]
        | cons nd ns =>
          simp only [sL] at hs'
          obtain ⟨⟨x, l1⟩, s1, hs'⟩ := SvelteRender.E.bind_ok hs'
          obtain ⟨⟨b, l2⟩, s2, hs'⟩ := SvelteRender.E.bind_ok hs'
          cases SvelteRender.E.pure_ok hs'
          simp only [mL, numberL, uncons] at h
          obtain ⟨⟨d, ds'⟩, h0, z2⟩ := SvelteRender.E.bind_ok h
          cases h0
          obtain ⟨⟨x1, st1⟩, h1, z3⟩ := SvelteRender.E.bind_ok z2
          obtain ⟨⟨xs1, st2⟩, h2, z4⟩ := SvelteRender.E.bind_ok z3
          cases SvelteRender.E.pure_ok z4
          intro r hr
          simp only [rawsL, List.mem_append] at hr
          exact hr.elim (i2 _ _ _ _ _ _ _ _ _ s1 h1 r) (i1 _ _ _ _ _ _ _ _ _ s2 h2 r)
    · cases n with
      | zero => simp only [sN] at hs'; cases hs'
      | succ n =>
        cases nd with
        | text e =>
          simp only [mN] at h
          obtain ⟨v, _, z5⟩ := SvelteRender.E.bind_ok h
          obtain ⟨⟨id, st1⟩, h1, z6⟩ := SvelteRender.E.bind_ok z5
          cases SvelteRender.E.pure_ok z6; simp [raws]
        | el tag acts kids =>
          simp only [sN] at hs'
          obtain ⟨⟨k0, l1⟩, s1, hs'⟩ := SvelteRender.E.bind_ok hs'
          cases SvelteRender.E.pure_ok hs'
          simp only [mN, number, takeEl, ite_true] at h
          obtain ⟨⟨id, ds, st1⟩, h1, z7⟩ := SvelteRender.E.bind_ok h
          cases h1
          obtain ⟨⟨ks, st2⟩, h2, z8⟩ := SvelteRender.E.bind_ok z7
          cases SvelteRender.E.pure_ok z8
          exact i1 _ _ _ _ _ _ _ _ _ s1 h2
        | ifb t c a =>
          simp only [sN] at hs'
          obtain ⟨v0, s0, hs'⟩ := SvelteRender.E.bind_ok hs'
          obtain ⟨⟨k0, l1⟩, s1, hs'⟩ := SvelteRender.E.bind_ok hs'
          cases SvelteRender.E.pure_ok hs'
          simp only [mN, number, takeGrp] at h
          obtain ⟨v, h0, z9⟩ := SvelteRender.E.bind_ok h
          rw [s0] at h0; cases h0
          obtain ⟨ds, h1, z10⟩ := SvelteRender.E.bind_ok z9
          cases h1
          obtain ⟨⟨ks, st2⟩, h2, z11⟩ := SvelteRender.E.bind_ok z10
          cases SvelteRender.E.pure_ok z11
          simpa [raws, rawsL] using i1 _ _ _ _ _ _ _ _ _ s1 h2
        | each coll ctx idx body =>
          simp only [sN] at hs'
          obtain ⟨v0, s0, hs'⟩ := SvelteRender.E.bind_ok hs'
          obtain ⟨⟨k0, l1⟩, s1, hs'⟩ := SvelteRender.E.bind_ok hs'
          cases SvelteRender.E.pure_ok hs'
          simp only [mN, number, takeGrp] at h
          obtain ⟨v, h0, z12⟩ := SvelteRender.E.bind_ok h
          rw [s0] at h0; cases h0
          obtain ⟨ds, h1, z13⟩ := SvelteRender.E.bind_ok z12
          cases h1
          obtain ⟨⟨ks, st2⟩, h2, z14⟩ := SvelteRender.E.bind_ok z13
          cases SvelteRender.E.pure_ok z14
          exact i4 _ _ _ _ _ _ _ _ _ s1 h2
        | render callee opt args =>
          simp only [sN] at hs'
          obtain ⟨r0, s0, hs'⟩ := SvelteRender.E.bind_ok hs'
          simp only [mN] at h
          obtain ⟨ds, h1, z15⟩ := SvelteRender.E.bind_ok h
          obtain ⟨r, h0, z16⟩ := SvelteRender.E.bind_ok z15
          rw [s0] at h0; cases h0
          cases r0 with
          | none =>
            obtain ⟨_, _, z17⟩ := SvelteRender.E.bind_ok z16
            cases SvelteRender.E.pure_ok z17; simp [raws, rawsL]
          | some r =>
            obtain ⟨⟨k0, l1⟩, s1, hs'⟩ := SvelteRender.E.bind_ok hs'
            cases SvelteRender.E.pure_ok hs'
            simp only [number, takeGrp] at h1
            cases h1
            obtain ⟨⟨ks, st2⟩, h2, z18⟩ := SvelteRender.E.bind_ok z16
            cases SvelteRender.E.pure_ok z18
            exact i3 _ _ _ _ _ _ _ _ _ _ _ s1 h2
    · cases n with
      | zero => simp only [sT] at hs'; cases hs'
      | succ n =>
        cases s with
        | block ps body =>
          simp only [sT] at hs'
          simp only [mT] at h
          obtain ⟨⟨ks, st2⟩, h2, z19⟩ := SvelteRender.E.bind_ok h
          cases SvelteRender.E.pure_ok z19
          simpa [raws, rawsL] using i1 _ _ _ _ _ _ _ _ _ hs' h2
        | raw fn =>
          simp only [sT] at hs'
          obtain ⟨⟨x, l1⟩, s1, hs'⟩ := SvelteRender.E.bind_ok hs'
          cases SvelteRender.E.pure_ok hs'
          simp only [mT, numberL, number, takeRaw] at h
          obtain ⟨srv, h1, z20⟩ := SvelteRender.E.bind_ok h
          cases h1
          obtain ⟨⟨r, st2⟩, h2, z21⟩ := SvelteRender.E.bind_ok z20
          cases SvelteRender.E.pure_ok z21
          intro r1 hr
          simp only [raws, rawsL, List.append_nil, List.mem_singleton] at hr
          subst hr
          have hm := (rawNew_ok h2).1
          obtain ⟨_, _, h3, _⟩ := hm.obj
          simp only at h3
          exact ⟨_, _, _, _, x, l1, h3.1.symm ▸ hm, s1⟩
    · cases n with
      | zero => simp only [sFs] at hs'; cases hs'
      | succ n =>
        cases es with
        | nil =>
          simp only [mFs] at h
          obtain ⟨_, _, z22⟩ := SvelteRender.E.bind_ok h
          cases SvelteRender.E.pure_ok z22; simp [rawsL]
        | cons e es =>
          simp only [sFs] at hs'
          obtain ⟨⟨x, l1⟩, s1, hs'⟩ := SvelteRender.E.bind_ok hs'
          obtain ⟨⟨b, l2⟩, s2, hs'⟩ := SvelteRender.E.bind_ok hs'
          cases SvelteRender.E.pure_ok hs'
          simp only [mFs, numberL, number, uncons] at h
          obtain ⟨⟨d, ds'⟩, h0, z23⟩ := SvelteRender.E.bind_ok h
          cases h0
          simp only [takeGrp] at z23
          obtain ⟨g, h1, z24⟩ := SvelteRender.E.bind_ok z23
          cases h1
          obtain ⟨⟨k1, st1⟩, h2, z25⟩ := SvelteRender.E.bind_ok z24
          obtain ⟨⟨xs1, st2⟩, h3, z26⟩ := SvelteRender.E.bind_ok z25
          cases SvelteRender.E.pure_ok z26
          intro r hr
          simp only [rawsL, raws, List.mem_append] at hr
          exact hr.elim (i1 _ _ _ _ _ _ _ _ _ s1 h2 r) (i4 _ _ _ _ _ _ _ _ _ s2 h3 r)

/-- **[snippet.raw.hydrate]**, with the server output `hs` of the same component and the same state: every rendered raw
    snippet of the hydrated instance has adopted the element that the server rendered for its render tag, the
    first node of the String `h` that the server output there; its `setup` got this element (`Made`, `hydrated`);
    and this String is the trimmed one that `render` would return on the client. -/
theorem hydrate_same [DecidableEq V] {σ : List V} {n m i j : Nat} {ns : List (Nd V)} {hs : List Ht}
    {l : List (Ev V)} {xs : List (In V)} {st : St V} (h1 : sL O σ P n P.root ns = .ok (hs, l))
    (h2 : mountC O σ P m ns (some (numberL i hs).1) ⟨j, []⟩ = .ok (xs, st)) :
    ∀ r ∈ rawsL xs, ∃ tag a args fn h r0, r0.b = r.b ∧ Made O P σ tag a args fn (some (r.b.el, parseHtml h)) r0 ∧
      r.b.first = (parseHtml h).head? ∧ rawServer O σ P tag args fn = .ok (h, [.call 0 args.length, .render 0]) ∧
      ∃ obj html, (eval O σ r.b.env (fn (getters args.length))).2 = .ok obj ∧
        (eval O σ r.b.env obj.render).2 = .ok html ∧ h = trim html := by
  obtain ⟨xs1, st1, l', h3, h4, _⟩ := mountC_ok h2
  intro r hr
  have h5 : r.b ∈ (rawsL xs1).map (·.b) := (pL_ok h4).1 ▸ List.mem_map_of_mem hr
  obtain ⟨r0, h6, h7⟩ := List.mem_map.mp h5
  obtain ⟨tag, a, args, fn, h, l1, h8, h9⟩ := (hydrate_all σ m).1 _ _ _ _ _ _ _ _ _ h1 h3 r0 h6
  rw [h7] at h8
  have h10 := (server_raw h9).1
  subst h10
  obtain ⟨_, _, h11, _⟩ := h8.obj
  simp only [h7] at h11
  refine ⟨tag, a, args, fn, h, r0, h7, h8, h11.2.1, h9, ?_⟩
  rw [← h7, h8.env]
  exact server_client h9

/-! ## The hydration finds the nodes that it expects -/

/-- The computation does not stop because of the model: it completes, or JavaScript code threw. -/
def Sound {α : Type} (r : R V α) : Prop := ∀ msg, r ≠ .error (.model msg)

theorem Sound.bind {α β : Type} {x : R V α} {f : α → R V β} (h1 : Sound x) (h2 : ∀ a, x = .ok a → Sound (f a)) :
    Sound (x >>= f) := by
  cases x with
  | error e => exact fun msg h => h1 msg (by cases h; rfl)
  | ok a => exact h2 a rfl
theorem Sound.ok {α : Type} (a : α) : Sound (V := V) (.ok a) := fun _ h => by cases h
theorem Sound.pure {α : Type} (a : α) : Sound (V := V) (pure a) := fun _ h => by cases h
theorem Sound.lift {α : Type} (r : Res V α) : Sound (lift r) := fun _ h => by
  unfold SvelteRender.Pkg10TemplateTags06.lift at h; split at h <;> cases h

theorem rawNew_sound {σ : List V} {tag : Env V} {a : Nat} {args : List (Rd V V)} {fn : RawFn V}
    {srv : Option (Nat × List Hn)} {st : St V} : Sound (rawNew O σ P tag a args fn srv st) := by
  refine .bind (.lift _) fun obj _ => .bind ?_ fun x _ => ?_
  · cases srv with
    | some s => exact .ok _
    | none => exact .bind (.lift _) fun _ _ => .pure _
  · obtain ⟨e, first, warned, par, evs⟩ := x
    cases obj.setup with
    | none => exact .pure _
    | some f => exact .bind (.lift _) fun _ _ => .pure _

theorem sound_all (σ : List V) (n : Nat) :
    (∀ env ns hs l i st, sL O σ P n env ns = .ok (hs, l) → Sound (mL O σ P n env ns (some (numberL i hs).1) st)) ∧
    (∀ env nd x l i st, sN O σ P n env nd = .ok (x, l) → Sound (mN O σ P n env nd (some (number i x).1) st)) ∧
    (∀ env a s args hs l i st, sT O σ P n env s args = .ok (hs, l) →
      Sound (mT O σ P n env a s args (some (numberL i hs).1) st)) ∧
    (∀ es ns hs l i st, sFs O σ P n es ns = .ok (hs, l) →
      Sound (mFs O σ P n es ns (some (numberL i hs).1) st)) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [sL, sN, sT, sFs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun env ns hs l i st h => ?_, fun env nd x l i st h => ?_, fun env a s args hs l i st h => ?_,
      fun es ns hs l i st h => ?_⟩
    · cases ns with
      | nil =>
        simp only [sL] at h; cases h
        simp only [mL, numberL]
        exact .bind (.ok _) fun _ _ => .pure _
      | cons nd ns =>
        simp only [sL] at h
        obtain ⟨⟨x, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨b, l2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        simp only [mL, numberL, uncons]
        refine .bind (.ok _) fun a ha => ?_
        cases ha
        exact .bind (i2 _ _ _ _ _ _ h1) fun _ _ => .bind (i1 _ _ _ _ _ _ h2) fun _ _ => .pure _
    · cases nd with
      | text e =>
        simp only [sN] at h
        obtain ⟨v, _, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        simp only [mN, number, takeText]
        exact .bind (.lift _) fun _ _ => .bind (.ok _) fun _ _ => .pure _
      | el tag acts kids =>
        simp only [sN] at h
        obtain ⟨⟨ks, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        simp only [mN, number, takeEl, ite_true]
        refine .bind (.ok _) fun a ha => ?_
        cases ha
        exact .bind (i1 _ _ _ _ _ _ h1) fun _ _ => .pure _
      | ifb t c a =>
        simp only [sN] at h
        obtain ⟨v, h0, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ks, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        simp only [mN, number, takeGrp, h0]
        refine .bind (.ok _) fun a ha => ?_
        cases ha
        refine .bind (.ok _) fun a ha => ?_
        cases ha
        exact .bind (i1 _ _ _ _ _ _ h1) fun _ _ => .pure _
      | each coll ctx idx body =>
        simp only [sN] at h
        obtain ⟨v, h0, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ks, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        simp only [mN, number, takeGrp, h0]
        refine .bind (.ok _) fun a ha => ?_
        cases ha
        refine .bind (.ok _) fun a ha => ?_
        cases ha
        exact .bind (i4 _ _ _ _ _ _ h1) fun _ _ => .pure _
      | render callee opt args =>
        simp only [sN] at h
        obtain ⟨r, h0, h⟩ := SvelteRender.E.bind_ok h
        cases r with
        | none =>
          cases SvelteRender.E.pure_ok h
          simp only [mN, number, numberL, takeGrp, h0]
          refine .bind (.ok _) fun a ha => ?_
          cases ha
          refine .bind (.ok _) fun a ha => ?_
          cases ha
          exact .bind (.ok _) fun _ _ => .pure _
        | some r =>
          obtain ⟨⟨ks, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
          cases SvelteRender.E.pure_ok h
          simp only [mN, number, takeGrp, h0]
          refine .bind (.ok _) fun a ha => ?_
          cases ha
          refine .bind (.ok _) fun a ha => ?_
          cases ha
          exact .bind (i3 _ _ _ _ _ _ _ _ h1) fun _ _ => .pure _
    · cases s with
      | block ps body =>
        simp only [sT] at h
        simp only [mT]
        exact .bind (i1 _ _ _ _ _ _ h) fun _ _ => .pure _
      | raw fn =>
        simp only [sT] at h
        obtain ⟨⟨x, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        simp only [mT, numberL, number, takeRaw]
        exact .bind (.ok _) fun _ _ => .bind rawNew_sound fun _ _ => .pure _
    · cases es with
      | nil =>
        simp only [sFs] at h; cases h
        simp only [mFs, numberL]
        exact .bind (.ok _) fun _ _ => .pure _
      | cons e es =>
        simp only [sFs] at h
        obtain ⟨⟨x, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨b, l2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        simp only [mFs, numberL, number, uncons]
        refine .bind (.ok _) fun a ha => ?_
        cases ha
        refine .bind (.ok _) fun a ha => ?_
        cases ha
        exact .bind (i1 _ _ _ _ _ _ h1) fun _ _ => .bind (i4 _ _ _ _ _ _ h2) fun _ _ => .pure _

/-- The hydration of the server output of the component with the same state (`hydrate_same`) meets no node that
    it does not expect: it completes, or code of the component threw. -/
theorem hydrate_no_mismatch {σ : List V} {n i : Nat} {ns : List (Nd V)} {hs : List Ht} {l : List (Ev V)}
    (h : sL O σ P n P.root ns = .ok (hs, l)) (st : St V) (msg : String) :
    mL O σ P n P.root ns (some (numberL i hs).1) st ≠ .error (.model msg) :=
  (sound_all σ n).1 _ _ _ _ _ _ h msg

end SvelteSSR.Pkg10TemplateTags10
