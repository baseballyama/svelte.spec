/-
  Annex D.6 (SvelteRender), package 02-markup-12: the DOM nodes of a fragment, and the program.

  `Laid oc cl` says that the nodes `oc` of the core language are the lowering of the nodes `cl`, which white space
  processing made of a fragment. `laid_dom`: the DOM of every instance of `oc`, after `mount` and after every
  `update`, is made of the pieces of `cl` in order (`Pieces`): each maximal run of texts and expression tags is one
  `Text` node with the texts of `cl` as they are, and the other nodes give their own DOM nodes.

  `progCo` is the program that the command `whitespace` runs: every component is lowered with the compile options by
  `Rows.lowerComponentCo`. `every_fragment`: every fragment of every component of the program, at any depth, is in
  the program as the lowering of its nodes after white space processing.

  Clause references: sec-whitespace, sec-instantiatefragment, sec-evaluatetextrun, sec-compile-options.
-/
import SvelteRender.Pkg02Markup12Paths
import SvelteRender.Pkg02Markup08Text
import SvelteRender.Events

namespace SvelteRender.Pkg02Markup12

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt
open SvelteRender.Pkg02Markup08 (lm_bind lm_pure lm_throw lm_lift isRun partOf partsOf Made MadeL madeL_append made_text
  made_element made_decl head_dropWhile mem_takeWhile_run)

variable {V : Type}

/-! ## The lowering of the nodes of a fragment -/

/-- Whether a node of the core language has no DOM node at its place (sec-cleanfragmentnodes step 1): a const tag, a
    snippet, or `svelte:head`, `svelte:window`, `svelte:document` and `svelte:body`. -/
def isAside : RNode → Bool
  | .constTag _ _ | .snippet _ _ => true
  | .element _ t _ _ => isSpecialTag t
  | _ => false

section
variable (comps : List String) (renderCall : Js → Option (String × List Js × Bool))

/-- `oc` is the lowering of the nodes `cl` of a fragment after white space processing (sec-instantiatefragment): nodes
    without a DOM node at their place, then the nodes of `cl` in order. -/
def Laid (oc : List RNode) (cl : List Node) : Prop :=
  ∃ aside body n f fns s s', oc = aside ++ body ∧ (∀ r ∈ aside, isAside r = true) ∧
    lowerRunsU comps renderCall n f fns cl s = .ok (body, s')

variable {comps renderCall}

theorem decls_aside : ∀ (n : Nat) {f : FCtx} {group : List (String × Nat)} {l : List Node} {s s' : LState}
    {out : List RNode}, lowerDeclsU comps renderCall n f group l s = .ok (out, s') → ∀ r ∈ out, isAside r = true
  | 0, _, _, _, _, _, _, h => by simp only [lowerDeclsU] at h; exact (lm_throw h).elim
  | n + 1, _, _, [], _, _, _, h => by
    simp only [lowerDeclsU] at h
    obtain ⟨rfl, _⟩ := lm_pure h; simp
  | n + 1, f, group, nd :: rest, _, _, _, h => by
    simp only [lowerDeclsU] at h
    obtain ⟨tail, _, ht, h⟩ := lm_bind h
    have ih := decls_aside n ht
    split at h
    · obtain ⟨rfl, _⟩ := lm_pure h
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · rfl
      · exact ih r hr
    · obtain ⟨body, _, _, h⟩ := lm_bind h
      obtain ⟨_, _, _, h⟩ := lm_bind h
      obtain ⟨rfl, _⟩ := lm_pure h
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · rfl
      · exact ih r hr
    · obtain ⟨rfl, _⟩ := lm_pure h; exact ih

theorem specials_run (sn : List (Nat × SnipDef)) : ∀ (n : Nat) (f : FCtx) (l : List Node),
    Run sn (lowerSpecialsU comps renderCall n f l) (fun out => ∀ r ∈ out, isAside r = true)
  | 0, _, _ => by simp only [lowerSpecialsU]; exact run_throw
  | n + 1, _, [] => by simp only [lowerSpecialsU]; exact run_pure (fun _ h => by cases h)
  | n + 1, f, nd :: rest => by
    have add : ∀ {x : RNode} {tail : List RNode}, isAside x = true → (∀ r ∈ tail, isAside r = true) →
        ∀ r ∈ x :: tail, isAside r = true := by
      intro x tail hx ht r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hx
      · exact ht r hr
    simp only [lowerSpecialsU]
    refine run_bind (specials_run sn n f rest) (fun tail => ?_)
    split
    · split
      · exact run_bind run_lift (fun a => run_pure (fun _ ht => add rfl ht))
      · exact run_bind run_lift (fun a => run_pure (fun _ ht => add rfl ht))
      · exact run_bind run_lift (fun a => run_pure (fun _ ht => add rfl ht))
      · refine run_bind (run_weaken ((lower_every n).1 _ _ _) (fun _ _ => trivial : ∀ _, _ → True)) (fun kids => ?_)
        refine run_bind (run_weaken ((lower_every n).2.2.2.1 _ _ _ rfl) (fun _ _ => trivial : ∀ _, _ → True)) (fun ts => ?_)
        exact run_pure (fun _ _ ht => add rfl ht)
      · exact run_pure (fun ht => ht)
    · exact run_pure (fun ht => ht)

theorem specials_aside (n : Nat) {f : FCtx} {l : List Node} {s s' : LState} {out : List RNode}
    (h : lowerSpecialsU comps renderCall n f l s = .ok (out, s')) : ∀ r ∈ out, isAside r = true :=
  (specials_run s'.snippets n f l s out s' h (fun _ h => h)).2

/-- **What the lowering of a fragment is made of** (sec-instantiatefragment step 1): the nodes that white space
    processing gives for the fragment, in its context, in order. -/
theorem lowered_laid {g : FCtx} {q : PKind} {c : List Node} {oc : List RNode}
    (h : LoweredAs comps renderCall g q c oc) : Laid comps renderCall oc (cleaned g q c) := by
  obtain ⟨n, s, s', h⟩ := h
  cases n with
  | zero => simp only [lowerFragU] at h; exact (lm_throw h).elim
  | succ n =>
    simp only [lowerFragU] at h
    obtain ⟨_, _, _, h⟩ := lm_bind h
    obtain ⟨decls, _, hd, h⟩ := lm_bind h
    obtain ⟨specials, _, hs, h⟩ := lm_bind h
    obtain ⟨body, _, hb, h⟩ := lm_bind h
    obtain ⟨rfl, _⟩ := lm_pure h
    refine ⟨decls ++ specials, body, _, _, _, _, _, rfl, fun r hr => ?_, hb⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact decls_aside _ hd r hr
    · exact specials_aside _ hs r hr

end

/-! ## The DOM nodes, piece by piece -/

section
variable (comps : List String) (renderCall : Js → Option (String × List Js × Bool)) (P : Prog) (C : RCtx V)

/-- The DOM nodes of a piece of the nodes of a fragment in the scope `sc` (sec-instantiatefragment): a run of texts and
    expression tags gives one `Text` node with the texts as they are and the converted values in their places
    (EvaluateTextRun); any other node gives the DOM nodes of the instances of what it is lowered to. -/
inductive Piece (sc : Scope V) : List Node → List (Tree V) → Prop
  | run {nds : List Node} {str : String} : nds ≠ [] → (∀ nd ∈ nds, isRun nd = true) →
      textRun C sc (partsOf nds) = .ok str → Piece sc nds [.text str]
  | node {nd : Node} {r : List RNode} {xs : List (Inst V)} {n : Nat} {f : FCtx} {fns : Ns} {s s' : LState} :
      isRun nd = false → lowerNodeU comps renderCall n f fns nd s = .ok (r, s') → MadeL P C sc r xs →
      Piece sc [nd] (Tree.stripL (Inst.viewL xs))

/-- The nodes of a fragment and its DOM nodes, piece by piece, in order (markup.fragment.order); a run is maximal. -/
inductive Pieces (sc : Scope V) : List Node → List (Tree V) → Prop
  | nil : Pieces sc [] []
  | cons {nds rest : List Node} {ds ds' : List (Tree V)} : Piece comps renderCall P C sc nds ds → Pieces sc rest ds' →
      ((∀ nd ∈ nds, isRun nd = true) → ∀ nd ∈ rest.head?, isRun nd = false) → Pieces sc (nds ++ rest) (ds ++ ds')

variable {comps renderCall P C}

theorem stripL_append (a b : List (Tree V)) : Tree.stripL (a ++ b) = Tree.stripL a ++ Tree.stripL b := by
  induction a with
  | nil => simp [Tree.stripL]
  | cons x a ih => simp [Tree.stripL, ih, List.append_assoc]

theorem aside_none {sc : Scope V} : ∀ {l : List RNode} {is : List (Inst V)}, (∀ r ∈ l, isAside r = true) →
    MadeL P C sc l is → Tree.stripL (Inst.viewL is) = []
  | _, _, _, .nil => rfl
  | r :: l, _, h, .cons (x := x) hx hr => by
    have h1 : Tree.stripL (Inst.view x) = [] := by
      have ha := h r (List.mem_cons_self ..)
      cases r with
      | constTag a b => rw [made_decl (.inl ⟨a, b, rfl⟩) hx]; rfl
      | snippet a b => rw [made_decl (.inr ⟨a, b, rfl⟩) hx]; rfl
      | element ns t as cs =>
        obtain ⟨id, d, ks, s, rfl, -, -, -⟩ := made_element hx
        have ha : isSpecialTag t = true := ha
        simp [Inst.view, Tree.stripL, Tree.strip, ha]
      | _ => cases ha
    rw [Inst.viewL, stripL_append, h1, aside_none (fun r hr => h r (List.mem_cons_of_mem _ hr)) hr]
    rfl

theorem takeWhile_congr {α : Type} {p q : α → Bool} (h : ∀ x, p x = q x) (l : List α) : l.takeWhile p = l.takeWhile q := by
  rw [show p = q from funext h]

theorem run_pieces {sc : Scope V} {n : Nat} {f : FCtx} {fns : Ns}
    (ih : ∀ {l : List Node} {s s' : LState} {out : List RNode} {is : List (Inst V)},
      lowerRunsU comps renderCall n f fns l s = .ok (out, s') → MadeL P C sc out is →
        Pieces comps renderCall P C sc l (Tree.stripL (Inst.viewL is)))
    (Q : Node → Bool) (G : Node → Option TPart) (hQ : ∀ x, Q x = isRun x) (hG : ∀ x, G x = partOf x)
    (nd : Node) (rest : List Node) (hn : isRun nd = true) {s s' : LState} {out : List RNode} {is : List (Inst V)}
    (h : (do
        let tail ← lowerRunsU comps renderCall n f fns
          (List.drop (List.takeWhile Q (nd :: rest)).length (nd :: rest))
        pure (RNode.text (List.filterMap G (List.takeWhile Q (nd :: rest))) :: tail)) s = .ok (out, s'))
    (hm : MadeL P C sc out is) : Pieces comps renderCall P C sc (nd :: rest) (Tree.stripL (Inst.viewL is)) := by
  obtain rfl : Q = isRun := funext hQ
  obtain rfl : G = partOf := funext hG
  obtain ⟨tail, _, ht, h⟩ := lm_bind h
  obtain ⟨rfl, _⟩ := lm_pure h
  rw [← dropWhile_drop] at ht
  cases hm with
  | cons hx hxs =>
    obtain ⟨id, str, rfl, he⟩ := made_text hx
    have hp : nd :: rest = (nd :: rest).takeWhile isRun ++ (nd :: rest).dropWhile isRun :=
      (List.takeWhile_append_dropWhile ..).symm
    rw [Inst.viewL, stripL_append]
    have e : Tree.stripL (Inst.view (.text id str : Inst V)) = [.text str] := rfl
    rw [e]
    conv => lhs; rw [hp]
    refine .cons (.run ?_ (fun x hx => mem_takeWhile_run _ hx) he) (ih ht hxs) (fun _ => head_dropWhile _)
    rw [List.takeWhile_cons, hn]; simp

theorem runs_pieces {sc : Scope V} : ∀ (n : Nat) {f : FCtx} {fns : Ns} {l : List Node} {s s' : LState}
    {out : List RNode} {is : List (Inst V)}, lowerRunsU comps renderCall n f fns l s = .ok (out, s') →
      MadeL P C sc out is → Pieces comps renderCall P C sc l (Tree.stripL (Inst.viewL is))
  | 0, _, _, _, _, _, _, _, h, _ => by simp only [lowerRunsU] at h; exact (lm_throw h).elim
  | n + 1, f, fns, [], _, _, _, _, h, hm => by
    simp only [lowerRunsU] at h
    obtain ⟨rfl, _⟩ := lm_pure h
    cases hm; exact .nil
  | n + 1, f, fns, nd :: rest, _, _, _, _, h, hm => by
    simp only [lowerRunsU] at h
    split at h
    · exact run_pieces (runs_pieces n) _ _ (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) _ rest rfl h hm
    · exact run_pieces (runs_pieces n) _ _ (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) _ rest rfl h hm
    · rename_i h1 h2
      have hr : isRun nd = false := by
        cases nd with
        | text t => exact (h1 t rfl rfl HEq.rfl).elim
        | expressionTag t => exact (h2 t rfl rfl HEq.rfl).elim
        | _ => rfl
      obtain ⟨r, _, hn, h⟩ := lm_bind h
      obtain ⟨tail, _, ht, h⟩ := lm_bind h
      obtain ⟨rfl, _⟩ := lm_pure h
      obtain ⟨xs, ys, rfl, h3, h4⟩ := madeL_append hm
      rw [viewL_append, stripL_append]
      exact .cons (nds := [nd]) (.node hr hn h3) (runs_pieces n ht h4) (fun h => by rw [h nd (by simp)] at hr; cases hr)

/-- **The DOM of a fragment is made of its nodes after white space processing** (sec-whitespace, sec-instantiatefragment),
    in every instance of the fragment: after its instantiation (`Pkg02Markup08.mount_made`) and after every update
    (`Pkg02Markup08.update_made`), in every scope. White space is processed before the instantiation: no step after it
    changes a text. -/
theorem laid_dom {oc : List RNode} {cl : List Node} (h : Laid comps renderCall oc cl) {sc : Scope V} {is : List (Inst V)}
    (hm : MadeL P C sc oc is) : Pieces comps renderCall P C sc cl (Tree.stripL (Inst.viewL is)) := by
  obtain ⟨aside, body, n, f, fns, s, s', rfl, h1, h2⟩ := h
  obtain ⟨xs, ys, rfl, h3, h4⟩ := madeL_append hm
  rw [viewL_append, stripL_append, aside_none h1 h3, List.nil_append]
  exact runs_pieces n h2 h4

theorem partsOf_append (a b : List Node) : partsOf (a ++ b) = partsOf a ++ partsOf b := by
  simp [partsOf]

/-- The pieces before a node, its own, and those after it. -/
theorem pieces_at {sc : Scope V} {nodes : List Node} {ds : List (Tree V)} (h : Pieces comps renderCall P C sc nodes ds) :
    ∀ pre nd post, nodes = pre ++ nd :: post →
      ∃ a x y b d1 d d2, pre = a ++ x ∧ post = y ++ b ∧ ds = d1 ++ d ++ d2 ∧ Pieces comps renderCall P C sc a d1 ∧
        Piece comps renderCall P C sc (x ++ nd :: y) d ∧ Pieces comps renderCall P C sc b d2 := by
  induction h with
  | nil => intro pre nd post h; cases pre <;> cases h
  | @cons nds rest ds ds' hp hps hmax ih =>
    intro pre nd post he
    rcases List.append_eq_append_iff.mp he with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
    · -- the node is after the first piece
      obtain ⟨a, x, y, b, d1, d, d2, h3, h4, h5, h6, h7, h8⟩ := ih p nd post h2
      refine ⟨nds ++ a, x, y, b, ds ++ d1, d, d2, by rw [h1, h3]; simp, h4, by rw [h5]; simp, ?_, h7, h8⟩
      refine .cons hp h6 (fun hall z hz => ?_)
      cases a with
      | nil => cases hz
      | cons w a => refine hmax hall z ?_; rw [h2, h3]; simpa using hz
    · cases p with
      | nil =>
        rw [List.append_nil] at h1; subst h1
        obtain ⟨a, x, y, b, d1, d, d2, h3, h4, h5, h6, h7, h8⟩ := ih [] nd post (by simpa using h2.symm)
        obtain ⟨rfl, rfl⟩ : a = [] ∧ x = [] := by simpa using h3
        refine ⟨nds, [], y, b, ds ++ d1, d, d2, by simp, h4, by rw [h5]; simp, ?_, h7, h8⟩
        have := Pieces.cons hp h6 (fun _ z hz => by cases hz)
        simpa using this
      | cons w p =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, h2⟩ := h2
        exact ⟨[], pre, p, rest, [], ds, ds', rfl, h2, by simp, .nil, by rw [← h1]; exact hp, hps⟩

/-- **A text node of the processed fragment is in the DOM as it is** (sec-evaluatetextrun): its value is a part of the
    data of one `Text` node, between the texts and the values of the run on its left and on its right; when no
    expression tag and no text node is next to it, it is all of the data. -/
theorem text_dom {sc : Scope V} {pre post : List Node} {t : Text} {ds : List (Tree V)}
    (h : Pieces comps renderCall P C sc (pre ++ .text t :: post) ds) :
    ∃ a x y b d1 d2 l r, pre = a ++ x ∧ post = y ++ b ∧ ds = d1 ++ .text (l ++ t.data ++ r) :: d2 ∧
      Pieces comps renderCall P C sc a d1 ∧ Pieces comps renderCall P C sc b d2 ∧
      (∀ nd ∈ x ++ y, isRun nd = true) ∧ textRun C sc (partsOf x) = .ok l ∧ textRun C sc (partsOf y) = .ok r ∧
      (x = [] → l = "") ∧ (y = [] → r = "") := by
  obtain ⟨a, x, y, b, d1, d, d2, h1, h2, h3, h4, h5, h6⟩ := pieces_at h pre _ post rfl
  -- the piece is a run
  generalize hz : x ++ .text t :: y = z at h5
  cases h5 with
  | @run _ str _ hall he =>
    subst hz
    rw [partsOf_append, Pkg02Markup08.run_append] at he
    obtain ⟨l, hl, he⟩ := E.bind_ok he
    obtain ⟨u, hu, he⟩ := E.bind_ok he
    have he := E.pure_ok he
    have hu : textRun C sc (.text t.data :: partsOf y) = .ok u := hu
    simp only [textRun] at hu
    obtain ⟨r, hr, hu⟩ := E.bind_ok hu
    have hu := E.pure_ok hu
    refine ⟨a, x, y, b, d1, d2, l, r, h1, h2, ?_, h4, h6, fun nd hn => hall nd ?_, hl, hr, ?_, ?_⟩
    · rw [h3, ← he, ← hu]; simp [String.append_assoc]
    · rcases List.mem_append.mp hn with hn | hn
      · exact List.mem_append_left _ hn
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hn)
    · rintro rfl; exact (E.pure_ok hl).symm
    · rintro rfl; exact (E.pure_ok hr).symm
  | node hn =>
    exfalso
    cases x with
    | nil => simp only [List.nil_append, List.cons.injEq] at hz; obtain ⟨rfl, _⟩ := hz; cases hn
    | cons w x => simp at hz

end

/-! ## The program -/

section
variable (co : Rows.CompileRun) (renderCall : Js → Option (String × List Js × Bool))

/-- Lowers the components of a program with the compile options `co` (sec-compile-options,
    sec-component-instantiation), each with its name, its props and its template. -/
def lowerAll (names : List String) : List (String × List (String × Option Js) × List Node) → LM (List (String × CompDef))
  | [] => pure []
  | (name, props, tmpl) :: rest => do
    let body ← Rows.lowerComponentCo co names renderCall tmpl
    let tail ← lowerAll names rest
    pure ((name, { props := props, body := body }) :: tail)

/-- The program of a list of components (sec-annex-d-render-core), for the client and for the server: the command
    `whitespace` mounts, updates, renders on the server and hydrates this one program. -/
def progCo (comps : List (String × List (String × Option Js) × List Node)) : Except String Prog := do
  let (cs, st) ← (lowerAll co renderCall (comps.map (·.1)) comps).run {}
  pure { snippets := st.snippets, comps := cs }

variable {co renderCall}

theorem run_all (names : List String) (sn : List (Nat × SnipDef)) :
    ∀ l : List (String × List (String × Option Js) × List Node), Run sn (lowerAll co renderCall names l)
      (fun cs => ∀ name props tmpl, (name, props, tmpl) ∈ l → ∃ body, (name, { props := props, body := body }) ∈ cs ∧
        Every names renderCall sn (Rows.rootCtxCo co tmpl) .rootLike tmpl body)
  | [] => run_pure (fun _ _ _ h => by cases h)
  | (name, props, tmpl) :: rest => by
    simp only [lowerAll, Rows.lowerComponentCo]
    refine run_bind ((lower_every (sn := sn) 100000).1 _ _ _) (fun body => run_bind (run_all names sn rest) (fun tail => ?_))
    refine run_pure (fun ht hb n p t hm => ?_)
    rcases List.mem_cons.mp hm with h | h
    · cases h; exact ⟨body, List.mem_cons_self .., hb⟩
    · obtain ⟨b, h1, h2⟩ := ht n p t h
      exact ⟨b, List.mem_cons_of_mem _ h1, h2⟩

/-- The body of a component of the program is the lowering of the nodes of its template after white space processing. -/
theorem body_laid {comps : List (String × List (String × Option Js) × List Node)} {P : Prog} {name : String}
    {d : CompDef} (hp : progCo co renderCall comps = .ok P) (hd : (name, d) ∈ P.comps) :
    ∃ props tmpl, (name, props, tmpl) ∈ comps ∧
      Laid (comps.map (·.1)) renderCall d.body (cleaned (Rows.rootCtxCo co tmpl) .rootLike tmpl) := by
  unfold progCo at hp
  obtain ⟨⟨cs, st⟩, h1, hp⟩ := E.bind_ok hp
  cases E.pure_ok hp
  have key : ∀ (names : List String) (l : List (String × List (String × Option Js) × List Node)) (s s' : LState)
      (cs : List (String × CompDef)), lowerAll co renderCall names l s = .ok (cs, s') → (name, d) ∈ cs →
      ∃ props tmpl, (name, props, tmpl) ∈ l ∧
        Laid names renderCall d.body (cleaned (Rows.rootCtxCo co tmpl) .rootLike tmpl) := by
    intro names l
    induction l with
    | nil =>
      intro s s' cs h hm
      simp only [lowerAll] at h
      obtain ⟨rfl, _⟩ := lm_pure h; cases hm
    | cons a l ih =>
      obtain ⟨nm, props, tmpl⟩ := a
      intro s s' cs h hm
      simp only [lowerAll] at h
      obtain ⟨body, s1, hb, h⟩ := lm_bind h
      obtain ⟨tail, _, ht, h⟩ := lm_bind h
      obtain ⟨rfl, _⟩ := lm_pure h
      rcases List.mem_cons.mp hm with e | hm
      · cases e
        exact ⟨props, tmpl, List.mem_cons_self .., lowered_laid ⟨100000, s, s1, hb⟩⟩
      · obtain ⟨p, t, h1, h2⟩ := ih _ _ _ ht hm
        exact ⟨p, t, List.mem_cons_of_mem _ h1, h2⟩
  exact key _ comps {} st cs h1 hd

/-- The component `name` of the program `P` has a fragment whose nodes, after white space processing, are `cl`
    (sec-whitespace): `oc`, the body of the component or a list of nodes at its place below it, is their lowering. The
    DOM of every instance of `oc` is made of `cl` (`laid_dom`), and so is its server output
    (`SvelteSSR.Pkg02Markup12.laid_server`). -/
def Renders (names : List String) (renderCall : Js → Option (String × List Js × Bool)) (P : Prog) (name : String)
    (cl : List Node) : Prop :=
  ∃ d oc, (name, d) ∈ P.comps ∧ (oc = d.body ∨ In P.snippets d.body oc) ∧ Laid names renderCall oc cl

/-- `c` is a fragment, at any depth, of the template `tmpl` of the component `name` of a program `P` compiled with the
    compile options `co`; `as` are the nodes of the template that enclose it, the outermost first, `g` is its context
    and `q` its parent (sec-fragments-syntax). -/
structure Frag (co : Rows.CompileRun) (renderCall : Js → Option (String × List Js × Bool))
    (comps : List (String × List (String × Option Js) × List Node)) (P : Prog) (name : String) (tmpl as : List Node)
    (g : FCtx) (q : PKind) (c : List Node) : Prop where
  prog : progCo co renderCall comps = .ok P
  mem : ∃ props, (name, props, tmpl) ∈ comps
  below : Below (Rows.rootCtxCo co tmpl) .rootLike tmpl as g q c

variable {comps : List (String × List (String × Option Js) × List Node)} {P : Prog} {name : String}
  {tmpl as : List Node} {g : FCtx} {q : PKind} {c : List Node}

/-- **Every fragment of every component is white space processed** (sec-whitespace): the program has it, at its place, as
    the lowering of CleanFragmentNodes of its nodes in its context. -/
theorem every_fragment (h : Frag co renderCall comps P name tmpl as g q c) :
    Renders (comps.map (·.1)) renderCall P name (cleaned g q c) := by
  obtain ⟨hp, ⟨props, hm⟩, hb⟩ := h
  unfold progCo at hp
  obtain ⟨⟨cs, st⟩, h1, hp⟩ := E.bind_ok hp
  cases E.pure_ok hp
  obtain ⟨-, h2⟩ := run_all (co := co) (renderCall := renderCall) _ st.snippets comps {} cs st h1
    (fun _ h => h)
  obtain ⟨body, h3, h4⟩ := h2 name props tmpl hm
  obtain ⟨oc, h5, h6⟩ := h4 as g q c hb
  exact ⟨_, oc, h3, h6.imp (·.2) id, lowered_laid h5⟩

end

end SvelteRender.Pkg02Markup12
