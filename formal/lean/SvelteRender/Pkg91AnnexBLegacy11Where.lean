/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-11: every slot element that a run shows, wherever it is
  written (in elements, blocks, fallback content, and in slot content that is passed on to another
  component), is a slot element of the template of a component instance of the run (`SlotAt`), and renders
  what this instance has received. So the theorems of `Pkg91AnnexBLegacy11Reqs.lean` are about all slot
  elements.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy11Reqs

namespace SvelteRender.Pkg91AnnexBLegacy11

set_option autoImplicit false

section
variable {V : Type} (O : Ops V) (P : List (Comp V))

/-- Where nodes come from that are shown with the received content `up`: nothing is received by the root;
    otherwise `up` is what an instance of a component `C` in the run has received, the nodes are of the
    template of `C`, and what is received comes from the parent in the same way. -/
inductive From (props : List (Attr V)) (σ : List V) (xs : List (In V)) : Up V → List (Nd V) → Prop
  | root {ns : List (Nd V)} : (∀ k ∈ ns, Within k (root props)) → From props σ xs .none ns
  | comp {sc : Sc V} {attrs : List (Attr V)} {lets : List Let} {kids ns : List (Nd V)} {C : Comp V}
      {own : List Nat} {ks : List (In V)} : CompAt O P props σ xs sc attrs lets kids C own ks →
      From props σ xs sc.up kids → (∀ k ∈ ns, Within k C.tmpl) →
      From props σ xs (childSc O C own sc attrs lets kids).up ns

variable {O P}

theorem From.sub {props : List (Attr V)} {σ : List V} {xs : List (In V)} {u : Up V} {ns ns' : List (Nd V)}
    (h : From O P props σ xs u ns) (hs : ∀ k ∈ ns', Within k ns) : From O P props σ xs u ns' := by
  cases h with
  | root h => exact .root fun k hk => (hs k hk).trans h
  | comp h1 h2 h3 => exact .comp h1 h2 fun k hk => (hs k hk).trans h3

/-- The template of the root is one component element without children. -/
theorem within_root {props : List (Attr V)} {k : Nd V} (h : Within k (root props)) :
    k = .comp 0 props [] [] := by
  generalize e : root props = ns at h
  induction h with
  | here h => subst e; exact List.mem_singleton.1 h
  | deep _ h ih => rw [ih e] at h; cases h

/-- Every position of a run comes from a component instance, or is the root. -/
theorem at_from {props : List (Attr V)} {xs : List (In V)} {st : St V} (hr : Reach O P props xs st)
    {path : List (Nat × Nat)} {sc sc' : Sc V} {ns ns' : List (Nd V)} {ys zs : List (In V)}
    (h : At O P st.cells false path sc ns ys sc' ns' zs) : ∀ {p0 : List (Nat × Nat)},
    At O P st.cells false p0 Sc.top (root props) xs sc ns ys → From O P props st.cells xs sc.up ns →
      From O P props st.cells xs sc'.up ns' := by
  induction h with
  | here => exact fun _ h => h
  | @step _ i j sc sc1 _ ns ns1 _ ys ks _ ps nd id hd own parts h1 h2 h3 h4 h5 h6 _ ih =>
    intro p0 h0 hf
    refine ih (h0.trans (.step h1 h2 h3 h4 h5 h6 .here)) ?_
    have hn := List.mem_of_getElem? h1
    rcases resolve_parts h3 h4 with ⟨e, h⟩ | ⟨c, attrs, lets, kids, C, rfl, hC, rfl, rfl, rfl, rfl⟩ |
      ⟨l, kids, env, up, n, -, hu, rfl, rfl⟩
    · rw [e]; exact hf.sub fun k hk => .deep (.here hn) (h k hk)
    · obtain ⟨y, e1, e2⟩ := shL_get (at_shows h0 (reach_good hr).shows) h1
      rw [h2] at e1; cases e1
      obtain ⟨C', id', own', ks', e3, e4, -, -⟩ := comp_shown e2
      cases e4
      exact .comp (.mk h0 h1 h2 hC) (hf.sub fun k hk => .deep (.here hn) hk) fun _ h => .here h
    · generalize e : sc.up = u at hf
      cases hf with
      | root _ => rw [e] at hu; cases hu
      | comp _ h7 _ =>
        rw [e] at hu
        simp only [childSc, Up.some.injEq] at hu
        obtain ⟨-, rfl, -, e'⟩ := hu
        rw [← e']
        exact h7.sub fun k hk => .here (content_mem.1 hk).1

variable {props : List (Attr V)} {xs : List (In V)} {st : St V}

/-- **Every slot element of a run** has an instance, and is a slot element of the template of a component
    instance of the run, so it renders what `slot_element`, `named`, `default` and `fallback` say. -/
theorem slot_everywhere (hr : Reach O P props xs st) {path : List (Nat × Nat)} {sc' : Sc V}
    {ns : List (Nd V)} {zs : List (In V)}
    (h : At O P st.cells false path Sc.top (root props) xs sc' ns zs) {j : Nat} {sattrs : List (Attr V)}
    {slets : List Let} {fb : List (Nd V)} (hj : ns[j]? = some (.slot sattrs slets fb)) :
    ∃ x sc attrs lets kids, zs[j]? = some x ∧
      SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x := by
  obtain ⟨x, e1, -⟩ := shL_get (at_shows h (reach_good hr).shows) hj
  have hf := at_from hr h .here (.root fun _ h => .here h)
  have hm := List.mem_of_getElem? hj
  generalize hu : sc'.up = u at hf
  cases hf with
  | root hw =>
    cases within_root (hw _ hm)
  | comp h1 _ h3 => exact ⟨x, _, _, _, _, e1, .mk h1 h hu (h3 _ hm) hj e1⟩

/-- **legacy.slot.forward, everywhere.** For every slot element of a run that renders content for its slot, with
    a slot element `f` among the children for this slot: `f` is in the template of an instance of a component
    `C`, and is shown as the content that this instance has received for the own slot name of `f`, in the
    scope of the parent of `C`, or as its own fallback content. -/
theorem forward_everywhere (hr : Reach O P props xs st) {sc1 sc2 : Sc V}
    {dattrs fattrs sattrs : List (Attr V)} {dlets flets slets : List Let} {dkids ffb fb : List (Nd V)}
    {x : In V} (h : SlotAt O P props st.cells xs sc1 dattrs dlets dkids sc2 sattrs slets fb x)
    (hf : .slot fattrs flets ffb ∈ dkids) (hs : textAttr "slot" fattrs = some (slotName sattrs)) :
    ∃ sc attrs lets kids C own ks, CompAt O P props st.cells xs sc attrs lets kids C own ks ∧
      Within (.slot fattrs flets ffb) C.tmpl ∧
      ∃ (ws : List (In V)) (j id : Nat) (own' : List Nat) (vs : List (In V)), view x = viewL ws ∧
        ws[j]? = some (.node id (.slot (present (slotName fattrs) kids)) own' [.fr vs]) ∧
        (present (slotName fattrs) kids = true →
          shL O P st.cells (slotSc O sc attrs lets (slotSc O sc1 dattrs dlets sc2 sattrs slets) fattrs flets)
            (content (slotName fattrs) kids) vs) ∧
        (present (slotName fattrs) kids = false →
          shL O P st.cells ((slotSc O sc1 dattrs dlets sc2 sattrs slets).enter O flets) ffb vs) := by
  have h' := h
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := h'
  have hw := at_from hr h1 .here (.root fun _ h => .here h)
  have hn := List.mem_of_getElem? h2
  generalize hu : sc1.up = u at hw
  cases hw with
  | root hw =>
    cases within_root (hw _ hn); cases hf
  | comp a _ b => exact ⟨_, _, _, _, _, _, _, a, .deep (b _ hn) hf, forward hr hu h hf hs⟩

end

end SvelteRender.Pkg91AnnexBLegacy11
