/-
  Annex D.7 (SvelteSSR), work package 00-front-23: whole components with `{@html}`, class and style objects and directives,
  spread attributes, void and raw text elements, the three namespaces, `<svelte:head>`, handlers of any event, also on the
  window, the document and the body, and recursive snippets (conformance.runtime.client, conformance.profile.hydration).

  The constructs are cases of `Sx` (package 00-front-19), so `client_all`, `client_runs`, `hydrate_all`, `hydrate_runs`,
  `hydrate_html` and `client_batch` are about them. `client_page` and `hydrate_page` state them for what the compiler makes of
  the source (`page`) and for the two documents that a user sees (`shown`): the children of the target and the contents of the
  `<svelte:head>` elements in `document.head`. The other theorems say what the meaning of each construct is.
-/
import SvelteSSR.Pkg00Front23Place
import SvelteSSR.Pkg00Front23Deep

namespace SvelteSSR.Pkg00Front23

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19

set_option autoImplicit false

/-! ## The two documents -/

/-- A side effect as the user sees it: an effect that logs the document sees the children of the target. -/
def seenEv : Ev → Ev
  | .run t l d => .run t l (liveL true d)
  | e => e

/-- A step of a run as the user sees it: the side effects, the children of the target, and the contents of the `<svelte:head>`
    elements in `document.head`, in document order. -/
structure Shown where
  evs : List Ev
  body : List (DNode Unit)
  head : List (List (DNode Unit))

/-- The steps of a run as the user sees them. -/
def shown (tr : List (List Ev × List (DNode Unit))) : List Shown :=
  tr.map fun s => ⟨s.1.map seenEv, liveL true s.2, piecesL true s.2⟩

/-- The children of the target for the sources `S`. -/
def bodyOf (p : AppX) (S : Store) : List (DNode Unit) := liveL true (p.view S)

/-- The contents of the `<svelte:head>` elements for the sources `S`. -/
def headOf (p : AppX) (S : Store) : List (List (DNode Unit)) := piecesL true (p.view S)

/-- **Any component of the language on the client** (conformance.runtime.client, svelte-head.client.insert): for all operations
    (events of any type on any target, writes, flushes, `unmount`), what the user sees is what a run that `RunsW` allows shows:
    after `mount` the DOM and the head for the first values, and then for each operation the side effects in their order, the DOM
    and the head. Effects may write. -/
theorem client_page (p : AppX) (ops : List Op) :
    ∃ (S : Store) (evs : List Ev) (tr : List (List Ev × List (DNode Unit))),
      shown (plain (runClient (page p).lower ops).2) = ⟨evs.map seenEv, bodyOf (page p) S, headOf (page p) S⟩ :: shown tr ∧
        CreatedX (page p) S evs ∧ RunsW (page p) (some ⟨false, S, fun _ => .empty⟩) S ops tr := by
  obtain ⟨S, evs, tr, h1, h2, h3⟩ := client_all (page p) ops
  exact ⟨S, evs, tr, by rw [h1]; rfl, h2, h3⟩

/-- `client_page` for a component whose effects do not write, with `RunsX`. -/
theorem client_page_quiet (p : AppX) (hq : (page p).quiet = true) (ops : List Op) :
    ∃ (S : Store) (evs : List Ev) (tr : List (List Ev × List (DNode Unit))),
      shown (plain (runClient (page p).lower ops).2) = ⟨evs.map seenEv, bodyOf (page p) S, headOf (page p) S⟩ :: shown tr ∧
        CreatedX (page p) S evs ∧ RunsX (page p) (some (false, S)) S ops tr := by
  obtain ⟨S, evs, tr, h1, h2, h3⟩ := client_runs (page p) hq ops
  exact ⟨S, evs, tr, by rw [h1]; rfl, h2, h3⟩

/-- **The documents after a flush** (conformance.runtime.client, batch.flushsync.applies, svelte-head.client.reactive): in every
    state that a component reaches, after a flush that ends, the target and `document.head` show the current values. -/
theorem page_dom (p : AppX) {st : Pkg00Front11.St} (h : Reach (page p).lower st) (k : Nat) (n : Node) (hn : st.tree = some n)
    (he : (flushN k st.S n).2 = true) :
    let st' := ((Op.flush k).run st).1
    liveL true (stripList st'.dom) = bodyOf (page p) st'.S ∧ piecesL true (stripList st'.dom) = headOf (page p) st'.S := by
  simp only [bodyOf, headOf, (client_dom (page p)).2 h k n hn he, and_self]

/-- After `unmount` neither the target nor `document.head` has a node of the component (svelte-head.client.destroy). -/
theorem page_unmount (p : AppX) {st : Pkg00Front11.St} (h : Reach (page p).lower st) :
    liveL true (Op.unmount.run st).1.dom = [] ∧ piecesL true (Op.unmount.run st).1.dom = [] := by
  rw [client_unmount h]; exact ⟨rfl, rfl⟩

/-- **Any component of the language after hydration** (conformance.profile.hydration, html-tag.hydrate.adopt,
    svelte-head.hydrate): if the HTML parser reads the body and the head of `render` back (`ReadBack`), then `hydrate` on them
    succeeds, every operation shows the user what it shows for the mounted component, and that is what a run that `RunsW` allows
    shows. -/
theorem hydrate_page (M : Markers) (p : AppX) (h : ReadBack M (page p)) (ops : List Op) :
    ∃ r S evs tr, hydrateOn M (page p) (Pkg00Front11.render M (page p).lower) (renderHead M (page p).lower) ops = some r ∧
      shown (plain r.2) = shown (plain (runClient (page p).lower ops).2) ∧
      shown (plain r.2) = ⟨evs.map seenEv, bodyOf (page p) S, headOf (page p) S⟩ :: shown tr ∧
      CreatedX (page p) S evs ∧ RunsW (page p) (some ⟨false, S, fun _ => .empty⟩) S ops tr := by
  obtain ⟨r, h1, h2⟩ := hydrate_html M (page p) h ops
  obtain ⟨S, evs, tr, h3, h4, h5⟩ := client_page p ops
  exact ⟨r, S, evs, tr, h1, by rw [h2], by rw [h2]; exact h3, h4, h5⟩

/-! ## What the constructs mean -/

variable {fuel : Nat} {rd : Spec → List Dep} {late : Bool} {S0 S : Store}

theorem attrs_ok (sp : Bool) (as : List AttrX) (env : Env) : ∀ ns : List String,
    attrsDom ((closeAttrs env (ns.map fun n => (n, cookAt sp as n))).map fun a => (a.1, a.2.eval S)) =
      ns.filterMap fun n => (attrVal env S sp as n).map fun s => (n.toList, s.toList)
  | [] => rfl
  | n :: ns => by
    have h1 := cookAt_ok (env := env) (S := S) sp as n
    have h2 := attrs_ok sp as env ns
    simp only [attrsDom, closeAttrs, List.map_cons, List.filterMap_cons] at h2 ⊢
    rw [← h1, h2]
    by_cases h : at' env S (cookAt sp as n) = .undef
    · simp only [at'] at h; simp [Pkg00Front23.shownV, h]
    · simp only [at'] at h; simp [Pkg00Front23.shownV, h]

/-- The attributes that the parts of a start tag name, each once. -/
def namesOf (as : List AttrX) : List String := (as.flatMap AttrX.names).eraseDups

/-- **An element** (ns.element, attr.spread.order, class.*, style.*): it has the namespace and the name of the source, and for
    every attribute that a part of the start tag names exactly the value that `attrVal` says, or not the attribute; then its
    content. Void elements and raw text elements are elements too. -/
theorem el_dom (tag : EName) (as : List AttrX) (click : List (Hnd (List Act))) (hooks : List Hook) (kids : List Sx) (L : Path)
    (env : Env) (sn : List (List CE → Path → Sem)) :
    ((Sx.el tag as click hooks kids).sem fuel (semA rd late S0 S) L env sn).dom =
      [.element tag.ns tag.name.toList ((namesOf as).filterMap fun n =>
          (attrVal env S (hasSpread as) as n).map fun s => (n.toList, s.toList)) []
        (semL fuel (semA rd late S0 S) kids (if hooks.isEmpty then L else L ++ [0]) 0 env sn).dom] := by
  have h := attrs_ok (S := S) (hasSpread as) as env (namesOf as)
  simp only [Sx.sem]
  split <;> simp only [semA, cook, Bool.false_or, List.append_nil, namesOf] <;> simp only [namesOf] at h <;> rw [h]

/-- **`{@html e}`** (html-tag.insert, html-tag.namespace, html-tag.update): the nodes that the HTML parser makes of the value in the
    namespace of the fragment, without scripts, effects or handlers; an event on one of its elements (those for the sources of the
    last flush) reaches the elements around the tag. -/
theorem html_dom (ns : Ns) (e : Exp) (L : Path) (env : Env) (sn : List (List CE → Path → Sem)) :
    let x := (Sx.html ns e).sem fuel (semA rd late S0 S) L env sn
    x.dom = stripList (htmlNodes ns ((e.close env).eval S).text.toList) ∧ x.effs = [] ∧ x.insts = [] ∧ x.upd = [] ∧
      ∀ up, x.clicks up = rowsL up (htmlNodes ns ((e.close env).eval S0).text.toList) := by
  simp [Sx.sem, semA, leaf, CE.eval, Un.app, Val.text]

/-- **`<svelte:head>`** (svelte-head.client.insert, svelte-head.server): nothing at its place in the target; its content is in
    `document.head`, and the content of a component in it comes after it. -/
theorem head_dom (as : List AttrX) (click : List (Hnd (List Act))) (kids : List Sx) (L : Path) (env : Env)
    (sn : List (List CE → Path → Sem)) :
    let x := (Sx.el ⟨.html, headTag⟩ as click [] kids).sem fuel (semA rd late S0 S) L env sn
    let r := semL fuel (semA rd late S0 S) kids L 0 env sn
    liveL true x.dom = [] ∧ piecesL true x.dom = liveL true r.dom :: piecesL true r.dom := by
  simp [Sx.sem, semA, liveL, liveN, piecesL, piecesN]

/-- **`<svelte:window>`, `<svelte:document>` and `<svelte:body>`** (svelte-window.no-output): no node in the target or in
    `document.head`. -/
theorem global_dom {n : String} (hn : n ∈ globalTags) (as : List AttrX) (click : List (Hnd (List Act))) (hooks : List Hook) (L : Path)
    (env : Env) (sn : List (List CE → Path → Sem)) :
    let x := (Sx.el ⟨.html, n⟩ as click hooks []).sem fuel (semA rd late S0 S) L env sn
    liveL true x.dom = [] ∧ piecesL true x.dom = [] := by
  have h : special n.toList = true ∧ n.toList ≠ headTag.toList := by
    simp only [globalTags, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  simp only [Sx.sem]
  split <;> simp [semL, semA, liveL, liveN, piecesL, piecesN, h]

/-- The handlers of an element: its own with the functions in the scope of the element, then those of its ancestors; then the
    elements of its content. -/
theorem el_handlers (tag : EName) (as : List AttrX) (click : List (Hnd (List Act))) (kids : List Sx) (L : Path) (env : Env)
    (sn : List (List CE → Path → Sem)) (up : Row (List CAct)) :
    ((Sx.el tag as click [] kids).sem fuel (semA rd late S0 S) L env sn).clicks up =
      ((tag, closeOn env click) :: up) ::
        (semL fuel (semA rd late S0 S) kids L 0 env sn).clicks ((tag, closeOn env click) :: up) := by
  simp [Sx.sem, semA]

/-- **An event on an element** (event.attr.type, event.attr.capture, event.delegate.path-order, event.delegate.capture-first,
    svelte-window.event, svelte-document.event, svelte-body.event): first the capture handlers of the window, the document and the
    body and then of the path of the element, from the outside to the target; then, if the event bubbles, the other handlers from
    the target outwards, and last those of the body, the document and the window. Only handlers of its type are called. -/
theorem dispatch_el {α : Type} (rows : List (Row α)) (i : Nat) (r : Row α) (h : (rows.filter Row.inTarget)[i]? = some r)
    (type : String) : dispatch ⟨.el i, type, true⟩ rows =
      fnsAt type true (globalsOf "<window>" rows) ++ fnsAt type true (globalsOf "<document>" rows) ++
        fnsAt type true (globalsOf "<body>" rows) ++ r.reverse.flatMap (fun x => fnsAt type true x.2) ++
      r.flatMap (fun x => fnsAt type false x.2) ++ fnsAt type false (globalsOf "<body>" rows) ++
        fnsAt type false (globalsOf "<document>" rows) ++ fnsAt type false (globalsOf "<window>" rows) := by
  simp [dispatch, pathOf, h, List.flatMap_append, ← List.map_reverse, List.flatMap_map, List.append_assoc]

/-- **An event that does not bubble** (event.delegate.bubbles-only, event.attach.direct): the capture handlers on the path are
    called, and of the others only those of the element itself, and only if they are not delegated. -/
theorem dispatch_still {α : Type} (rows : List (Row α)) (i : Nat) (x : EName × List (Hnd α)) (r : Row α)
    (h : (rows.filter Row.inTarget)[i]? = some (x :: r)) (type : String) :
    dispatch ⟨.el i, type, false⟩ rows =
      fnsAt type true (globalsOf "<window>" rows) ++ fnsAt type true (globalsOf "<document>" rows) ++
        fnsAt type true (globalsOf "<body>" rows) ++ (x :: r).reverse.flatMap (fun x => fnsAt type true x.2) ++
      if Pkg12Events02.isDelegatedEventType type then [] else fnsAt type false x.2 := by
  by_cases hd : Pkg12Events02.isDelegatedEventType type = true <;>
    simp [dispatch, pathOf, h, direct, hd, List.flatMap_append, ← List.map_reverse, List.flatMap_map, List.append_assoc]

/-- **An event on the window** (svelte-window.event, svelte-window.event.capture): it calls the handlers of `<svelte:window>` alone,
    those of the capture phase first, whether it bubbles or not. -/
theorem dispatch_window {α : Type} (rows : List (Row α)) (type : String) (b : Bool) : dispatch ⟨.window, type, b⟩ rows =
    fnsAt type true (globalsOf "<window>" rows) ++ fnsAt type false (globalsOf "<window>" rows) := by
  cases b <;> simp [dispatch, pathOf, direct]

/-- **An event on the document or on `document.body`** (svelte-document.event, svelte-body.event): the handlers of the window, then of
    the document (and of the body) in the capture phase; then, from the inside out, the other handlers of the same objects if the
    event bubbles, and otherwise only those of the target. No element of the component is called. -/
theorem dispatch_outer {α : Type} (rows : List (Row α)) (type : String) (b : Bool) :
    dispatch ⟨.document, type, b⟩ rows =
      fnsAt type true (globalsOf "<window>" rows) ++ fnsAt type true (globalsOf "<document>" rows) ++
        fnsAt type false (globalsOf "<document>" rows) ++ (if b then fnsAt type false (globalsOf "<window>" rows) else []) ∧
    dispatch ⟨.body, type, b⟩ rows =
      fnsAt type true (globalsOf "<window>" rows) ++ fnsAt type true (globalsOf "<document>" rows) ++
        fnsAt type true (globalsOf "<body>" rows) ++ fnsAt type false (globalsOf "<body>" rows) ++
        (if b then fnsAt type false (globalsOf "<document>" rows) ++ fnsAt type false (globalsOf "<window>" rows) else []) := by
  cases b <;> simp [dispatch, pathOf, direct]

/-- A handler is called only for its own type. -/
theorem fnsAt_type {α : Type} (type : String) (cap : Bool) (hs : List (Hnd α)) (f : α) :
    f ∈ fnsAt type cap hs ↔ ∃ h ∈ hs, h.type = type ∧ h.cap = cap ∧ h.fn = f := by
  simp [fnsAt, and_assoc]

/-- **A snippet that renders itself** (snippet.scope.recursion): the snippet `s k` that is declared by `srec`, for the fuel `k + 1`, means its
    body in the scope of its block with its parameters, in which the snippet itself can be rendered again, as long as the fuel is
    enough (`Agree`). -/
theorem rec_ok (k n : Nat) (body : List Sx) (env : Env) (sn : List (List CE → Path → Sem)) (args : List CE) (L : Path) :
    let A := semA rd late S0 S
    let step := fun (g : List CE → Path → Sem) (args : List CE) (L' : Path) =>
      A.comp L' (env ++ paramEnv n args) [] (semL fuel A body L' 0 (env ++ paramEnv n args) (sn ++ [g]))
    let s := iter (fun _ L' => A.comp L' env [deepStmt] A.nil) step
    Agree (s (k + 1) args L) (step (s (k + 1)) args L) := by
  intro A step s
  refine agree_comp _ _ _ (deeperL (Nat.le_refl _) body _ _ _ _ _ (AgreeS.snoc ⟨rfl, fun i f g h1 h2 args L => ?_⟩ fun args L => ?_))
  · rw [h1] at h2; cases h2; exact .refl _
  · refine agree_iter (fun args L y => agree_deep _ _ _ _) (fun g g' hg args L => ?_) k (k + 1) (by omega) args L
    refine agree_comp _ _ _ (deeperL (Nat.le_refl _) body _ _ _ _ _ (AgreeS.snoc ⟨rfl, fun i f g h1 h2 args L => ?_⟩ hg))
    rw [h1] at h2; cases h2; exact .refl _

end SvelteSSR.Pkg00Front23
