/-
  Annex D.7 (SvelteSSR), work package 00-front-37: titles have no nodes that `hydrate` claims (svelte-head.title.client, svelte-head.title.server, conformance.profile.hydration).

  In the trees of the machine a `<title>` of `<svelte:head>` is an element with the name `titleTag` (package 00-front-25). `render` puts the last title after the contents of all `<svelte:head>` elements,
  and the client only sets `document.title`. So `hydrate` claims nodes for the tree without titles: `clearN` replaces each by an element without nodes in the page, so
  that the places of the other nodes stay; `clearT` does the same in the source. `good_clear`: the tree without titles represents the source without them.
-/
import SvelteSSR.Pkg00Front37

namespace SvelteSSR.Pkg00Front37

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front11 (App Tm Path Env Exp closeOn)
open SvelteSSR.Pkg00Front22 (Nd Rec Sto Good GoodL BI pendsL Blk)
open SvelteSSR.Pkg00Front25 (titleTag)
open SvelteSSR.Pkg00Front28 (bareT bareL)
open SvelteSSR.Pkg00Front31

set_option autoImplicit false

/-- An element that has no node in the page. -/
def noTag : EName := ⟨.html, "<window>"⟩

mutual
/-- The tree without its titles. -/
def clearN : Nd → Nd
  | .text r => .text r
  | .el tag as on kids => if tag.name = titleTag then .el noTag [] [] [] else .el tag as on (clearL kids)
  | .blk b L env born p r items => .blk (match b with | .ifb x y => .ifb (clearTL x) (clearTL y) | .each k x => .each k (clearTL x)) L env born p r (clearL items)
  | .item k born s h kids => .item k born s h (clearL kids)
  | .inst L born pres tpl lates => .inst L born pres (clearL tpl) lates

/-- `clearN` of each node. -/
def clearL : List Nd → List Nd
  | [] => []
  | n :: ns => clearN n :: clearL ns

/-- The template without its titles. -/
def clearT : Tm → Tm
  | .text e => .text e
  | .el (.lit s) as on kids => if s.name = titleTag then .el (.lit noTag) [] [] [] else .el (.lit s) as on (clearTL kids)
  | .el (.item ns) as on kids => .el (.item ns) as on (clearTL kids)
  | .ifb c a b => .ifb c (clearTL a) (clearTL b)
  | .each k e body => .each k e (clearTL body)
  | .comp props script body => .comp props script (clearTL body)

/-- `clearT` of each node. -/
def clearTL : List Tm → List Tm
  | [] => []
  | t :: ts => clearT t :: clearTL ts
end

/-- The contents of the `<svelte:head>` elements in the nodes of `document.head`, without the title that `render` puts after the last one. -/
def headsOf (M : Markers) (head : List (DNode Unit)) : List (List (DNode Unit)) :=
  splitHeads (M.opening .head) (head.filter fun n => match n with | .element _ n _ _ _ => n != "title".toList | _ => true)

mutual
/-- The nodes without the text that the server writes into a `textarea` for its value: `hydrate` removes it (bind.value.textarea-hydration, element.textarea.value), and the machine has the value as a property. -/
def emptyN : DNode Unit → DNode Unit
  | .element ns n as ls cs => .element ns n as ls (if n = "textarea".toList then [] else emptyL cs)
  | n => n

/-- `emptyN` of each node. -/
def emptyL : List (DNode Unit) → List (DNode Unit)
  | [] => []
  | n :: ns => emptyN n :: emptyL ns
end

/-- The component without its titles. -/
def _root_.SvelteSSR.Pkg00Front11.App.clear (p : App) : App := { p with body := clearTL p.body }

theorem clear_tm (p : App) : p.clear.tm = clearT p.tm := rfl

mutual
theorem pends_clear : ∀ n : Nd, n.pends = false → (clearN n).pends = false
  | .text _, _ => rfl
  | .el tag as on kids, h => by
    simp only [clearN]; split
    · rfl
    · exact pends_clearL kids h
  | .blk b L env born p r items, h => by
    simp only [Nd.pends, Bool.or_eq_false_iff] at h
    simp only [clearN, Nd.pends, h.1, pends_clearL items h.2, Bool.or_self]
  | .item k born s hh kids, h => pends_clearL kids h
  | .inst L born pres tpl lates, h => pends_clearL tpl h

theorem pends_clearL : ∀ ns : List Nd, pendsL ns = false → pendsL (clearL ns) = false
  | [], _ => rfl
  | n :: ns, h => by
    simp only [pendsL, Bool.or_eq_false_iff] at h
    simp only [clearL, pendsL, pends_clear n h.1, pends_clearL ns h.2, Bool.or_self]
end

mutual
/-- Without titles nothing changes. -/
theorem bare_clear : ∀ t : Tm, bareT t = true → clearT t = t
  | .text _, _ => rfl
  | .el (.lit s) as on kids, h => by
    simp only [bareT, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [clearT, h.1.1, ite_false, bare_clearL kids h.2]
  | .el (.item _) as on kids, h => by
    simp only [bareT, Bool.and_eq_true] at h
    simp only [clearT, bare_clearL kids h.2]
  | .ifb _ a b, h => by
    simp only [bareT, Bool.and_eq_true] at h
    simp only [clearT, bare_clearL a h.1, bare_clearL b h.2]
  | .each _ _ body, h => by simp only [clearT, bare_clearL body h]
  | .comp _ _ body, h => by simp only [clearT, bare_clearL body h]

theorem bare_clearL : ∀ ts : List Tm, bareL ts = true → clearTL ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [bareL, Bool.and_eq_true] at h
    simp only [clearTL, bare_clear t h.1, bare_clearL ts h.2]
end

mutual
theorem mends_clear : ∀ n : Nd, Pkg00Front24.mendsN n = true → Pkg00Front24.mendsN (clearN n) = true
  | .text _, h => h
  | .el tag as on kids, h => by
    simp only [Pkg00Front24.mendsN, Bool.and_eq_true] at h
    simp only [clearN]; split
    · rfl
    · simp only [Pkg00Front24.mendsN, h.1, mends_clearL kids h.2, Bool.and_self]
  | .blk _ _ _ _ _ _ items, h => mends_clearL items h
  | .item _ _ _ _ kids, h => mends_clearL kids h
  | .inst _ _ _ tpl _, h => mends_clearL tpl h

theorem mends_clearL : ∀ ns : List Nd, Pkg00Front24.mendsL ns = true → Pkg00Front24.mendsL (clearL ns) = true
  | [], _ => rfl
  | n :: ns, h => by
    simp only [Pkg00Front24.mendsL, Bool.and_eq_true] at h
    simp only [clearL, Pkg00Front24.mendsL, mends_clear n h.1, mends_clearL ns h.2, Bool.and_self]
end

theorem hd_clear : ∀ n : Nd, (clearN n).hd = n.hd
  | .text _ | .blk _ _ _ _ _ _ _ | .item _ _ _ _ _ | .inst _ _ _ _ _ => rfl
  | .el tag as on kids => by simp only [clearN]; split <;> rfl

theorem clearL_map : ∀ ns : List Nd, clearL ns = ns.map clearN
  | [] => rfl
  | n :: ns => by rw [clearL, clearL_map ns]; rfl

/-- The block without its titles. -/
theorem bi_clear {u : Bool} {S : Sto} {b b' : Blk} {L : Path} {e : Pkg00Front11.CE} {G G' : Nat → List Nd → Prop} {p : Bool} {r : Rec} {items : List Nd} (hk : ∀ v, b'.keys v = b.keys v)
    (hv : ∀ k, b'.var L e k = b.var L e k) (hG : ∀ k ns, G k ns → G' k (clearL ns)) (h : BI u S b L e G p r items) : BI u S b' L e G' p r (clearL items) := by
  refine ⟨h.own, fun n hn => ?_, ?_, fun k hk' c hc => h.var k (by rw [← hk]; exact hk') c (by rw [← hv]; exact hc)⟩
  · rw [clearL_map] at hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    obtain ⟨k, born, s, hh, kids, rfl, hg⟩ := h.each m hm
    exact ⟨k, born, s, hh, clearL kids, rfl, hG k kids hg⟩
  · rw [hk, clearL_map, List.map_map, List.map_congr_left (f := Nd.hd ∘ clearN) (g := Nd.hd) fun n _ => hd_clear n]
    exact h.sel

mutual
/-- **The tree without titles represents the source without titles**, for constant element names (which `App.steady` asks for). -/
theorem good_clear {u : Bool} {S : Sto} : ∀ (t : Tm) (g : Bool) (L : Path) (env : Env) (n : Nd), steadyN g (clearT t) = true → Good u S t L env n → Good u S (clearT t) L env (clearN n)
  | .text e, _, L, env, n, _, h => by obtain ⟨r, rfl, h⟩ := h; exact ⟨r, rfl, h⟩
  | .el (.lit s) as on kids, g, L, env, n, hs, h => by
    obtain ⟨rs, ns, rfl, h1, h2⟩ := h
    by_cases ht : s.name = titleTag
    · simp only [clearT, clearN, Pkg00Front11.TagName.name, ht, ite_true]
      exact ⟨[], [], rfl, .nil, rfl⟩
    · simp only [clearT, ht, ite_false, steadyN] at hs
      simp only [clearT, clearN, Pkg00Front11.TagName.name, ht, ite_false]
      exact ⟨rs, clearL ns, rfl, h1, good_clearL kids _ L 0 env ns hs h2⟩
  | .el (.item _) as on kids, g, L, env, n, hs, h => by simp only [clearT, steadyN] at hs; cases hs
  | .ifb c a b, g, L, env, n, hs, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    simp only [clearT, steadyN, Bool.and_eq_true] at hs
    refine ⟨born, p, r, clearL items, rfl, bi_clear (b := .ifb a b) (b' := .ifb (clearTL a) (clearTL b)) (fun _ => rfl) (fun _ => rfl) (fun k ns hk => ?_) h⟩
    split at hk
    · rename_i h0; rw [ite_eq_left h0]; exact good_clearL a _ _ 0 env ns hs.1.2 hk
    · rename_i h0; rw [ite_eq_right h0]; exact good_clearL b _ _ 0 env ns hs.2 hk
  | .each keyed c body, g, L, env, n, hs, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    simp only [clearT, steadyN, Bool.and_eq_true] at hs
    exact ⟨born, p, r, clearL items, rfl, bi_clear (b := .each keyed body) (b' := .each keyed (clearTL body)) (fun _ => rfl) (fun _ => by cases keyed <;> rfl) (fun k ns hk => good_clearL body _ _ 0 _ ns hs.2 hk) h⟩
  | .comp props script body, g, L, env, n, hs, h => by
    obtain ⟨born, pres, ns, lates, rfl, h1, h2, h3, h4, h5⟩ := h
    simp only [clearT, steadyN, Bool.and_eq_true] at hs
    exact ⟨born, pres, clearL ns, lates, rfl, h1, h2, h3, h4, good_clearL body _ L 0 _ ns hs.2 h5⟩

theorem good_clearL {u : Bool} {S : Sto} : ∀ (ts : List Tm) (g : Bool) (L : Path) (i : Nat) (env : Env) (ns : List Nd), steadyL g (clearTL ts) = true → GoodL u S ts L i env ns →
    GoodL u S (clearTL ts) L i env (clearL ns)
  | [], _, _, _, _, ns, _, h => by subst h; rfl
  | t :: ts, g, L, i, env, ns, hs, h => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    simp only [clearTL, steadyL, Bool.and_eq_true] at hs
    exact ⟨clearN n, clearL ns', rfl, good_clear t _ _ env n hs.1 h1, good_clearL ts g L (i + 1) env ns' hs.2 h2⟩
end

mutual
theorem tidy_clear : ∀ n : Nd, Pkg00Front28.tidyN n = true → Pkg00Front28.tidyN (clearN n) = true
  | .text _, _ => rfl
  | .el tag as on kids, h => by
    simp only [clearN]; split
    · rfl
    · exact tidy_clearL kids h
  | .blk _ _ _ _ _ _ items, h => by
    simp only [Pkg00Front28.tidyN, Bool.and_eq_true] at h
    simp only [clearN, Pkg00Front28.tidyN, item_clear items h.1, tidy_clearL items h.2, Bool.and_self]
  | .item _ _ _ _ kids, h => tidy_clearL kids h
  | .inst _ _ _ tpl _, h => tidy_clearL tpl h

theorem tidy_clearL : ∀ ns : List Nd, Pkg00Front28.tidyL ns = true → Pkg00Front28.tidyL (clearL ns) = true
  | [], _ => rfl
  | n :: ns, h => by
    simp only [Pkg00Front28.tidyL, Bool.and_eq_true] at h
    simp only [clearL, Pkg00Front28.tidyL, tidy_clear n h.1, tidy_clearL ns h.2, Bool.and_self]

theorem item_clear : ∀ ns : List Nd, ns.all Pkg00Front28.isItem = true → (clearL ns).all Pkg00Front28.isItem = true
  | [], _ => rfl
  | n :: ns, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [clearL, List.all_cons, item_clear ns h.2, Bool.and_true]
    cases n with
    | item => rfl
    | _ => cases h.1
end

end SvelteSSR.Pkg00Front37
