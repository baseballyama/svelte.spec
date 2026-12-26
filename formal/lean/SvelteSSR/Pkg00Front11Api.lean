/-
  Annex D.7 (SvelteSSR), work package 00-front-11: the object that `render` returns, for the core language of
  SvelteRender (conformance.profile.ssr, sec-render, sec-rendercomponent).

  `FullApi.lean` models `render` over an abstract component. `coreComp` is the component of a program of the core
  language (every block, snippets, components, boundaries, `svelte:element`, `svelte:head`), whose templates are
  hoisted as the compiler does (`hoistP`). `render_profile`: the `body` and the `head` of the result are HTML
  texts from which the parser makes the DOM of the component and the content of its `svelte:head` elements, with
  the last `title` after the other content (ssr.output.order).
-/
import SvelteSSR.FullApi
import SvelteSSR.SsrIntHead
import SvelteSSR.Pkg18SsrHydration02HeadOrder

namespace SvelteSSR.Pkg00Front11.Core

open SvelteCore SvelteRender SvelteSSR SvelteSSR.Api

set_option autoImplicit false

variable {V L L' : Type}

/-- The node is a `title` element. At the top of the content of `svelte:head` it sets the title
    (svelte-head.title). -/
def isTitle : DNode L → Bool
  | .element _ n _ _ _ => n == "title".toList
  | _ => false

/-- The content of the head without titles, then the last title (sec-rendercomponent step 12). -/
def titleLast (xs : List (DNode L)) : List (DNode L) :=
  xs.filter (fun x => !isTitle x) ++ (xs.filter isTitle).getLast?.toList

/-- The component of a program of the core language as `render` sees it (sec-renderinstance): what server
    rendering of the hoisted template gives, or the exception that it throws. It starts no asynchronous work,
    registers no `onDestroy` callback, and has no hydratable values and no injected styles. -/
def coreComp (P : Prog) (S : SCtx V) (M : Markers) (fuel : Nat) (sc : Scope V) (ns : List RNode) :
    Component (Err V) Unit where
  run _ := match ssrTree (L := Unit) (hoistP P) S M fuel sc (hoistF ns) with
    | .error e => .error (.user e)
    | .ok (body, head) => .ok {
        head := [String.ofList (serList (head.filter fun x => !isTitle x))]
        body := [String.ofList (serList body)]
        title := String.ofList (serList (head.filter isTitle).getLast?.toList)
        styles := []
        hydratables := () }
  started _ := false
  callbacks _ := []

/-- No hydratable values. -/
def noHydr : Hydr Unit := ⟨fun _ => .ok none, id⟩

/-- `render(component, { props })` for a program of the core language. -/
def renderCore (P : Prog) (S : SCtx V) (M : Markers) (fuel : Nat) (sc : Scope V) (ns : List RNode) :
    Except (Exc (Err V)) (ResultObj (Err V)) :=
  renderApi noHydr (coreComp P S M fuel sc ns) {}

theorem norm_filter (p : DNode L → Bool) (p' : DNode L' → Bool)
    (h : ∀ x : DNode L, ∀ y ∈ (normNode x : List (DNode L')), p' y = p x) : ∀ xs : List (DNode L),
    (normList (xs.filter p) : List (DNode L')) = (normList xs).filter p'
  | [] => rfl
  | x :: xs => by
    have ih := norm_filter p p' h xs
    rw [List.filter_cons, normList, List.filter_append, ← ih]
    split
    · rename_i hp
      rw [normList, List.filter_eq_self.mpr fun y hy => (h x y hy).trans hp]
    · rename_i hp
      have : (normNode x : List (DNode L')).filter p' = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by rw [h x y hy]; exact hp
      rw [this, List.nil_append]

theorem isTitle_norm (x : DNode L) : ∀ y ∈ (normNode x : List (DNode L')), isTitle y = isTitle x := by
  intro y hy
  cases x with
  | text d => simp only [normNode] at hy; split at hy <;> simp at hy; subst hy; rfl
  | comment d => simp [normNode] at hy
  | raw d => simp only [normNode, List.mem_singleton] at hy; subst hy; rfl
  | element ns n as ls cs => simp only [normNode, List.mem_singleton] at hy; subst hy; rfl

theorem norm_last : ∀ xs : List (DNode L), (∀ x ∈ xs, isTitle x = true) →
    (normList xs.getLast?.toList : List (DNode L')) = (normList xs : List (DNode L')).getLast?.toList
  | [], _ => rfl
  | [x], h => by
    have := h x List.mem_cons_self
    cases x <;> simp [isTitle] at this
    simp [normList, normNode]
  | x :: y :: xs, h => by
    have ih := norm_last (y :: xs) fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hy := h y (List.mem_cons_of_mem _ List.mem_cons_self)
    have hx := h x List.mem_cons_self
    rw [List.getLast?_cons_cons, ih]
    cases x <;> simp [isTitle] at hx
    cases y <;> simp [isTitle] at hy
    simp [normList, normNode]

/-- Leaving out markers and empty texts and moving the title commute. -/
theorem norm_titleLast (xs : List (DNode L)) : (normList (titleLast xs) : List (DNode L')) = titleLast (normList xs) := by
  unfold titleLast
  rw [normList_append, norm_filter _ (fun x => !isTitle x) (fun x y hy => by rw [isTitle_norm x y hy]),
    norm_last _ (fun x hx => (List.mem_filter.mp hx).2), norm_filter _ isTitle isTitle_norm]

/-- **The object that `render` returns** (conformance.profile.ssr): for every admissible program of the core
    language, `render` returns an object that gives the same `body` and `head` read or awaited; a user agent that
    parses the `body` gets, without markers and empty texts, the DOM that the client creates for the component,
    without its special elements; one that parses the `head` gets the content of its `svelte:head` elements in the
    order in which they are rendered, with the last title at the end. -/
theorem render_profile (P : Prog) (S : SCtx V) (hL : S.Lawful) (hP : progAdm (hoistP P)) (M : Markers) (g n : Nat)
    (p : List Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (h : mount (hoistP P) S.srv g n p sc (hoistF ns) = .ok is) (hadm : tadmList (hoistF ns) = true)
    (hh : Inst.healthyL is = true)
    (hwf : wfList .html (rootOut M .root (dStripL (srvOfL M is : List (DNode Unit)))) = true)
    (htop : Pkg18SsrHydration02.topList (titleLast (dHeadL M (srvOfL M is : List (DNode Unit)))) = true) :
    ∃ obj res ts, renderCore P S M n sc ns = .ok obj ∧ obj.sync = .ok res ∧ obj.awaited = .ok res ∧
      SvelteRender.render (hoistP P) S.srv n sc (hoistF ns) = .ok ts ∧
      (normList (parseHtml res.body.toList : List (DNode Unit)) : List (DNode Unit)) =
        normList (domOfL (Tree.stripL ts)) ∧
      (normList (parseHtml res.head.toList : List (DNode Unit)) : List (DNode Unit)) =
        titleLast (normList (domOfL (headL ts))) := by
  obtain ⟨ts, h1, h2, h3, h4⟩ := ssr_render (L := Unit) (L' := Unit) (hoistP P) S hL hP M g n p sc (hoistF ns) is h hadm hh
  have hr : ∀ m, (renderComponent noHydr (coreComp P S M n sc ns) {} m).1 = .ok
      { body := String.ofList (serList (rootOut M .root (dStripL (srvOfL M is : List (DNode Unit)))))
        head := String.ofList (serList (titleLast (dHeadL M (srvOfL M is : List (DNode Unit)))))
        hashes := [] } := by
    intro m
    cases m <;>
      simp [renderComponent, completion, coreComp, h2, finish, firstThrow, noHydr, resultOf, titleLast, Pkg18SsrHydration02.serList_append,
        String.join, String.ofList_append]
  refine ⟨_, _, ts, rfl, hr .sync, hr .async, h1, ?_, ?_⟩
  · rw [String.toList_ofList, parse_serialize _ hwf, h3]
  · rw [String.toList_ofList, Pkg18SsrHydration02.parse_top _ htop, norm_titleLast, h4]

/-! ## Any attributes -/

theorem rel_filter {R : Str → List (Str × Str) → List (Str × Str) → Prop} {p : DNode L → Bool}
    (hp : ∀ ns n a a' ls cs cs', p (.element ns n a ls cs) = p (.element ns n a' ls cs')) {xs ys : List (DNode L)}
    (h : ARel R xs ys) : ARel R (xs.filter p) (ys.filter p) := by
  induction h with
  | nil => exact .nil
  | text _ ih => simp only [List.filter_cons]; split <;> first | exact .text ih | exact ih
  | comment _ ih => simp only [List.filter_cons]; split <;> first | exact .comment ih | exact ih
  | raw _ ih => simp only [List.filter_cons]; split <;> first | exact .raw ih | exact ih
  | @elem ns n a b ls cs cs' xs ys hr hc _ _ ih =>
    simp only [List.filter_cons, hp ns n a b ls cs cs']
    split
    · exact .elem hr hc ih
    · exact ih

theorem rel_last {R : Str → List (Str × Str) → List (Str × Str) → Prop} {xs ys : List (DNode L)} (h : ARel R xs ys) :
    ARel R xs.getLast?.toList ys.getLast?.toList := by
  induction h with
  | nil => exact .nil
  | text h ih => cases h <;> first | exact .text .nil | exact ih
  | comment h ih => cases h <;> first | exact .comment .nil | exact ih
  | raw h ih => cases h <;> first | exact .raw .nil | exact ih
  | elem hr hc h _ ih => cases h <;> first | exact .elem hr hc .nil | exact ih

theorem rel_titleLast {R : Str → List (Str × Str) → List (Str × Str) → Prop} {xs ys : List (DNode L)} (h : ARel R xs ys) :
    ARel R (titleLast xs) (titleLast ys) :=
  (rel_filter (fun _ _ _ _ _ _ _ => rfl) h).append (rel_last (rel_filter (fun _ _ _ _ _ _ _ => rfl) h))

/-- **The object that `render` returns, with any attributes** (conformance.profile.ssr): as `render_profile` for
    every program of the core language, also with boolean attributes, `hidden`, `translate`, spreads and values
    that are not Strings: the elements, the texts and their nesting are those of the DOM of the client, and the
    attributes of each element are what SerializeAttribute gives for the values for which the client sets its
    attributes (`AttrsBy`, sec-serializeattribute, sec-applyattribute). -/
theorem render_profile_values (P : Prog) (S : SCtx V) (M : Markers) (g n : Nat) (p : List Nat) (sc : Scope V)
    (ns : List RNode) (is : List (Inst V)) (out : List (DNode Unit))
    (h : mount (hoistP P) S.srv g n p sc (hoistF ns) = .ok is) (hs : sRender (hoistP P) S M n sc (hoistF ns) = .ok out)
    (hh : Inst.healthyL is = true) (hf : noFailedL M out = true)
    (hwf : wfList .html (rootOut M .root (dStripL out)) = true)
    (htop : Pkg18SsrHydration02.topList (titleLast (dHeadL M out)) = true) :
    ∃ obj res ts, renderCore P S M n sc ns = .ok obj ∧ obj.sync = .ok res ∧ obj.awaited = .ok res ∧
      SvelteRender.render (hoistP P) S.srv n sc (hoistF ns) = .ok ts ∧
      ARel (AttrsBy S) (normList (parseHtml res.body.toList : List (DNode Unit)) : List (DNode Unit))
        (normList (domOfL (Tree.stripL ts))) ∧
      ARel (AttrsBy S) (normList (parseHtml res.head.toList : List (DNode Unit)) : List (DNode Unit))
        (titleLast (normList (domOfL (headL ts)))) := by
  obtain ⟨_, _, ts, -, h1, h2, h3, h4⟩ :=
    ssr_parse_values (hoistP P) S M g n p sc (hoistF ns) is out h hs hh hf hwf
  have ht : ssrTree (L := Unit) (hoistP P) S M n sc (hoistF ns) = .ok (rootOut M .root (dStripL out), dHeadL M out) := by
    simp only [ssrTree, bind_ok_eq hs]; rfl
  have hr : ∀ m, (renderComponent noHydr (coreComp P S M n sc ns) {} m).1 = .ok
      { body := String.ofList (serList (rootOut M .root (dStripL out)))
        head := String.ofList (serList (titleLast (dHeadL M out)))
        hashes := [] } := by
    intro m
    cases m <;>
      simp [renderComponent, completion, coreComp, ht, finish, firstThrow, noHydr, resultOf, titleLast,
        Pkg18SsrHydration02.serList_append, String.join]
  refine ⟨_, _, ts, rfl, hr .sync, hr .async, h1, ?_, ?_⟩
  · rw [h2] at h3
    rw [String.toList_ofList, parse_serialize _ hwf]
    exact h3
  · rw [String.toList_ofList, Pkg18SsrHydration02.parse_top _ htop, norm_titleLast]
    exact rel_titleLast h4

end SvelteSSR.Pkg00Front11.Core
