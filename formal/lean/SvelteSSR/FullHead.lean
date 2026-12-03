/-
  Annex D.7 (SvelteSSR): the head of the server result, custom elements, and the observable
  hydration markers (sec-annex-d-ssr-full-head).

  * **The head.** A server render is a tree of component instances (`CTree`): each has its own
    head parts, in render order, and the instances that its template renders. The head parts of
    an instance come before those of its children: this is the definition of `partsOf`, which
    models svelte-head.hoisted rather than proving it. The head of
    the result is the non-title parts in render order (svelte-head.server.order), then the last
    title rendered (`title_last_wins`, svelte-head.title.server), then one `style` element for
    each component compiled with `css: "injected"` and rendered at least once, in order of
    first render (`styles_once`, `styles_complete`, css.injected.server), but none for a custom
    element (`styles_no_ce`, ce.server.no-css). The custom element option changes nothing else in
    the head (`ce_server_ordinary`; the body is not part of this model).
  * **The markers.** Server output whose comments are removed has no start marker, so hydrating
    it is the case without server output (`hydrate_stripped`, ssr.output.markers,
    api.hydrate.no-output-no-recover); and a hydration that succeeds keeps the start marker of
    the root in the target (`hydrated_keeps_root`, sec-hydration-markers).
-/
import SvelteSSR.FullAsync

namespace SvelteSSR.Head

open SvelteCore SvelteRender SvelteSSR

set_option linter.unusedSectionVars false

/-! ## The head of the server result -/

/-- A part of the head content that a `svelte:head` renders (sec-svelte-head-order): HTML other
    than a title, or the escaped text of a title element (svelte-head.title.server). -/
inductive HPart where
  | content (html : String)
  | title (text : String)
deriving Repr, DecidableEq

/-- What a component contributes to the head besides its `svelte:head` (sec-css-output,
    sec-ce-server-rendering): an identity of the component (so that two instances of one
    component share it), whether it is compiled with `css: "injected"`, whether it is compiled
    as a custom element, and its effective style sheet. -/
structure CInfo where
  comp : Nat
  injected : Bool
  ce : Bool
  css : String
deriving Repr, DecidableEq

/-- A component instance rendered on the server (sec-svelte-head-order): its component, the
    head parts of its `svelte:head` (hoisted, so rendered before the rest of its template), and
    the instances that its template renders, in render order. -/
inductive CTree where
  | node (info : CInfo) (head : List HPart) (children : List CTree)

mutual
/-- The head parts of an instance and its descendants in render order: the instance's own parts
    first, because `svelte:head` is hoisted (svelte-head.hoisted, svelte-head.server.order). -/
def partsOf : CTree → List HPart
  | .node _ h cs => h ++ partsOfL cs

/-- `partsOf` of each instance of a list (svelte-head.server.order). -/
def partsOfL : List CTree → List HPart
  | [] => []
  | c :: cs => partsOf c ++ partsOfL cs
end

mutual
/-- The components of the instances, in render order (css.injected.server). -/
def infosOf : CTree → List CInfo
  | .node i _ cs => i :: infosOfL cs

/-- `infosOf` of each instance of a list (css.injected.server). -/
def infosOfL : List CTree → List CInfo
  | [] => []
  | c :: cs => infosOf c ++ infosOfL cs
end

/-- The HTML of the parts that are not titles, in render order (svelte-head.server.order). -/
def contents (ps : List HPart) : List String :=
  ps.filterMap fun | .content s => some s | .title _ => none

/-- The texts of the titles, in render order (svelte-head.title.server). -/
def titles (ps : List HPart) : List String :=
  ps.filterMap fun | .content _ => none | .title t => some t

/-- The title element of the head: the last one rendered, if any (svelte-head.title.server). -/
def titleOut (ps : List HPart) : String :=
  match (titles ps).getLast? with
  | some t => "<title>" ++ t ++ "</title>"
  | none => ""

/-- The first entry of each component, in order (css.injected.server: one `style` element for
    each such component rendered at least once). -/
def dedupFirst : List (Nat × String) → List (Nat × String)
  | [] => []
  | p :: ps => p :: (dedupFirst ps).filter (fun q => q.1 != p.1)

/-- The style sheets of the components with `css: "injected"` that are not custom elements, in
    order of first render (css.injected.server, ce.server.no-css). -/
def stylesOf (t : CTree) : List (Nat × String) :=
  dedupFirst ((infosOf t).filterMap fun i => if i.injected && !i.ce then some (i.comp, i.css) else none)

/-- The `style` element of a style sheet (css.injected.server). -/
def styleElem (p : Nat × String) : String := "<style>" ++ p.2 ++ "</style>"

/-- The head output of a render, without the hydratable script (sec-rendercomponent,
    ssr.output.order, svelte-head.title.server, css.injected.server). -/
def headOf (t : CTree) : String :=
  String.join (contents (partsOf t)) ++ titleOut (partsOf t) ++ String.join ((stylesOf t).map styleElem)

/-- The `RunOut` of a render whose body is `body` and whose hydratable table is `hy`
    (sec-annex-d-ssr-full-api): the head fields of `resultOf` are those of `headOf`. -/
def runOutOf {T : Type} (t : CTree) (body : List String) (hy : T) : Api.RunOut T :=
  { head := contents (partsOf t), body := body, title := titleOut (partsOf t),
    styles := (stylesOf t).map styleElem, hydratables := hy }

/-- The head parts of the children in render order (svelte-head.server.order). -/
theorem partsOfL_append (a b : List CTree) : partsOfL (a ++ b) = partsOfL a ++ partsOfL b := by
  induction a with
  | nil => simp [partsOfL]
  | cons c cs ih => simp [partsOfL, ih, List.append_assoc]

theorem titles_append (a b : List HPart) : titles (a ++ b) = titles a ++ titles b := by
  simp [titles, List.filterMap_append]

theorem contents_append (a b : List HPart) : contents (a ++ b) = contents a ++ contents b := by
  simp [contents, List.filterMap_append]

/-- **The last title wins** (svelte-head.title.server): when the title with text `x` is rendered
    after every other title, the head has exactly that title element. -/
theorem title_last_wins (pre post : List HPart) (x : String) (hpost : titles post = []) :
    titleOut (pre ++ .title x :: post) = "<title>" ++ x ++ "</title>" := by
  have e : titles (pre ++ .title x :: post) = titles pre ++ [x] := by
    rw [titles_append]
    simp only [titles, List.filterMap_cons] at hpost ⊢
    rw [hpost]
  simp only [titleOut, e, List.getLast?_concat]

/-- No title rendered, no title element (svelte-head.title.server). -/
theorem title_none (ps : List HPart) (h : titles ps = []) : titleOut ps = "" := by
  simp [titleOut, h]

/-- **The order of the head** (sec-rendercomponent, ssr.output.order, svelte-head.server.order,
    css.injected.server): the result's head is the hydratable script, the non-title head content
    in render order, the last title, and the styles. -/
theorem render_head {T : Type} (H : Api.Hydr T) (o : Api.RenderOpts) (t : CTree)
    (body : List String) (hy : T) (sc : Option (String × String)) :
    (Api.resultOf H o (runOutOf t body hy) sc).head = (sc.map (·.1)).getD "" ++ headOf t := by
  simp [Api.resultOf, runOutOf, headOf, String.append_assoc]

theorem dedupFirst_sublist : ∀ (l : List (Nat × String)), (dedupFirst l).Sublist l
  | [] => .slnil
  | p :: ps => List.Sublist.cons_cons p ((List.filter_sublist).trans (dedupFirst_sublist ps))

theorem dedupFirst_nodup : ∀ (l : List (Nat × String)), ((dedupFirst l).map Prod.fst).Nodup
  | [] => List.nodup_nil
  | p :: ps => by
    simp only [dedupFirst, List.map_cons, List.nodup_cons, List.mem_map, List.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, ⟨_, hq⟩, e⟩
      simp [e] at hq
    · exact List.Pairwise.sublist ((List.filter_sublist).map Prod.fst) (dedupFirst_nodup ps)

theorem dedupFirst_mem : ∀ (l : List (Nat × String)) (k : Nat),
    k ∈ l.map Prod.fst → k ∈ (dedupFirst l).map Prod.fst
  | [], _, h => h
  | p :: ps, k, h => by
    simp only [List.map_cons, List.mem_cons] at h
    simp only [dedupFirst, List.map_cons, List.mem_cons]
    by_cases hk : k = p.1
    · exact .inl hk
    · rcases h with h | h
      · exact absurd h hk
      · have := dedupFirst_mem ps k h
        simp only [List.mem_map, List.mem_filter] at this ⊢
        obtain ⟨q, hq, e⟩ := this
        exact .inr ⟨q, ⟨hq, by simp [e, hk]⟩, e⟩

/-- **One style per component** (css.injected.server): no component has two `style` elements,
    however many of its instances are rendered. -/
theorem styles_once (t : CTree) : ((stylesOf t).map Prod.fst).Nodup :=
  dedupFirst_nodup _

/-- **Every injected component has its style** (css.injected.server): a component compiled with
    `css: "injected"`, not as a custom element, and rendered at least once has a `style`
    element. -/
theorem styles_complete (t : CTree) (i : CInfo) (hi : i ∈ infosOf t) (hj : i.injected = true)
    (hc : i.ce = false) : i.comp ∈ (stylesOf t).map Prod.fst := by
  apply dedupFirst_mem
  simp only [List.mem_map, List.mem_filterMap]
  exact ⟨(i.comp, i.css), ⟨i, hi, by simp [hj, hc]⟩, rfl⟩

/-- **No style for a custom element** (ce.server.no-css, css.injected.server): every `style`
    element of the head is the style sheet of a rendered component compiled with
    `css: "injected"` and not as a custom element. -/
theorem styles_no_ce (t : CTree) (p : Nat × String) (hp : p ∈ stylesOf t) :
    ∃ i ∈ infosOf t, i.comp = p.1 ∧ i.css = p.2 ∧ i.injected = true ∧ i.ce = false := by
  have hp' := (dedupFirst_sublist _).subset hp
  simp only [List.mem_filterMap] at hp'
  obtain ⟨i, hi, e⟩ := hp'
  by_cases h : i.injected = true ∧ i.ce = false
  · obtain ⟨h1, h2⟩ := h
    simp only [h1, h2, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq] at e
    exact ⟨i, hi, by rw [← e], by rw [← e], h1, h2⟩
  · exfalso
    cases h1 : i.injected <;> cases h2 : i.ce <;> simp_all

mutual
/-- The same render with the components' information changed by `f`, for example compiled with
    or without the custom element option (ce.server.ordinary). -/
def relabel (f : CInfo → CInfo) : CTree → CTree
  | .node i h cs => .node (f i) h (relabelL f cs)

/-- `relabel` of each instance of a list (ce.server.ordinary). -/
def relabelL (f : CInfo → CInfo) : List CTree → List CTree
  | [] => []
  | c :: cs => relabel f c :: relabelL f cs
end

mutual
theorem partsOf_relabel (f : CInfo → CInfo) : ∀ t, partsOf (relabel f t) = partsOf t
  | .node i h cs => by simp only [relabel, partsOf, partsOfL_relabel f cs]

theorem partsOfL_relabel (f : CInfo → CInfo) : ∀ cs, partsOfL (relabelL f cs) = partsOfL cs
  | [] => rfl
  | c :: cs => by simp only [relabelL, partsOfL, partsOf_relabel f c, partsOfL_relabel f cs]
end

/-- **A custom element contributes to the head like an ordinary component** (ce.server.ordinary,
    for the head only; ce.server.no-css): compiling the components with or without the custom
    element option changes the head only by the `style` elements; the head content and the title
    are the same. This holds because `partsOf` does not read `CInfo`; the body, which
    ce.server.ordinary is about, is not in this model. -/
theorem ce_server_ordinary (f : CInfo → CInfo) (t : CTree) :
    contents (partsOf (relabel f t)) = contents (partsOf t) ∧
      titleOut (partsOf (relabel f t)) = titleOut (partsOf t) := by
  simp [partsOf_relabel]


/-! ## The observable hydration markers -/

/-- A list without comment nodes at its top level has no start marker (sec-hydrate step 2). -/
theorem findStart_noComment (M : Markers) {L : Type} :
    ∀ (l : List (DNode L)), (∀ x ∈ l, ∀ c, x ≠ .comment c) → findStart M l = none
  | [], _ => rfl
  | n :: rest, h => by
    have ih := findStart_noComment M rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases n with
    | comment c => exact absurd rfl (h (.comment c) (by simp) c)
    | text d => simp only [findStart, ih, Option.map_none]
    | element ns n as ls cs => simp only [findStart, ih, Option.map_none]
    | raw r => simp only [findStart, ih, Option.map_none]

/-- `stripList` removes every comment node (sec-hydration-markers). -/
theorem stripList_noComment {L : Type} :
    ∀ (l : List (DNode L)), ∀ x ∈ stripList l, ∀ c, x ≠ .comment c
  | [], x, hx, _ => by simp [stripList] at hx
  | n :: ns, x, hx, c => by
    simp only [stripList, List.mem_append] at hx
    rcases hx with hx | hx
    · cases n <;> simp [stripNode] at hx <;> simp [hx]
    · exact stripList_noComment ns x hx c

section markers
variable {V : Type} (P : Prog) (S : SCtx V) (M : Markers) (g fuel : Nat) (sc : Scope V)
  (ns : List RNode)

/-- **Removing the comments of the server output is observable** (ssr.output.markers,
    sec-hydrate step 2): hydrating a target whose comments were removed is hydrating a target
    without server output, which mounts the component with `recover` and fails otherwise. -/
theorem hydrate_stripped (t head : List (DNode (Lis V))) (recover : Bool) :
    hydrate P S M g fuel sc ns (stripList t) head recover =
      recoverOrFail P S g fuel sc ns recover [] := by
  simp only [hydrate, findStart_noComment M _ (stripList_noComment t)]

/-- Without `recover`, hydrating the stripped output throws `hydration_failed`
    (api.hydrate.no-output-no-recover, ssr.output.markers). -/
theorem hydrate_stripped_no_recover (t head : List (DNode (Lis V))) :
    hydrate P S M g fuel sc ns (stripList t) head false = .failed .hydrationFailed [] := by
  rw [hydrate_stripped]; simp [recoverOrFail]

theorem recoverOrFail_ne (recover : Bool) (w : List String) (is : List (Inst V))
    (b h : List (DNode (Lis V))) (log : List HAction) :
    recoverOrFail P S g fuel sc ns recover w ≠ .hydrated is b h log := by
  unfold recoverOrFail
  split
  · split <;> nofun
  · nofun

/-- **Hydration keeps the markers** (sec-hydration-markers): when hydration succeeds, the target
    found a start marker, and its children are the nodes before it, the marker, and the claimed
    nodes. -/
theorem hydrated_keeps_root (target head : List (DNode (Lis V))) (recover : Bool)
    (is : List (Inst V)) (body head' : List (DNode (Lis V))) (log : List HAction)
    (h : hydrate P S M g fuel sc ns target head recover = .hydrated is body head' log) :
    ∃ before after, findStart M target = some (before, after) ∧
      ∃ rest, body = before ++ .comment (M.opening .root) :: rest := by
  unfold hydrate at h
  split at h
  · exact absurd h (recoverOrFail_ne P S g fuel sc ns _ _ _ _ _ _)
  · rename_i before after hf
    refine ⟨before, after, hf, ?_⟩
    split at h
    · nomatch h
    · exact absurd h (recoverOrFail_ne P S g fuel sc ns _ _ _ _ _ _)
    · split at h
      · split at h
        · split at h
          · cases h
            simp only [List.append_assoc, List.cons_append]
            exact ⟨_, rfl⟩
          · exact absurd h (recoverOrFail_ne P S g fuel sc ns _ _ _ _ _ _)
        · exact absurd h (recoverOrFail_ne P S g fuel sc ns _ _ _ _ _ _)
      · exact absurd h (recoverOrFail_ne P S g fuel sc ns _ _ _ _ _ _)

end markers

end SvelteSSR.Head
