/-
  Annex D.7 (SvelteSSR), work package 00-front-28: the two strings of `render` without the server view of package 00-front-25
  (conformance.profile.hydration).

  Components without element properties, bindings and titles are rendered by `render` and `renderHead` of package 00-front-22, also those
  of the language of package 00-front-26. `App.bare` says it of the source; then the server view changes nothing
  (`srv_open`), and `read_render` and `read_renderHead` give the hypothesis of `hydrate_runs` for the parser of this package.
-/
import SvelteSSR.Pkg00Front28Hydrate

namespace SvelteSSR.Pkg00Front28

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front25 (titleTag hidden openN openL)

set_option autoImplicit false

variable {D : Src → Val → Prop}

mutual
/-- The node has no property, no title and no selected option. -/
def bareT : Tm → Bool
  | .text _ => true
  | .el tag as _ kids => (match tag with | .lit s => decide (s.name ≠ titleTag) | .item _ => true) && as.all (fun a => !hidden a.1.toList) && bareL kids
  | .ifb _ a b => bareL a && bareL b
  | .each _ _ body => bareL body
  | .comp _ _ body => bareL body

/-- `bareT` of each node. -/
def bareL : List Tm → Bool
  | [] => true
  | t :: ts => bareT t && bareL ts
end

/-- The component has none of what only the server view of package 00-front-25 renders. -/
def _root_.SvelteSSR.Pkg00Front11.App.bare (p : App) : Bool := bareT p.tm

/-- The nodes have no properties. -/
def Bare (X : List (DNode Unit)) : Prop := ∀ x, openL (liveL x X) = true ∧ openL (piecesL x X).flatten = true

theorem openL_append (a b : List (DNode Unit)) : openL (a ++ b) = (openL a && openL b) := by
  induction a with
  | nil => rfl
  | cons n a ih => simp only [List.cons_append, openL, ih, Bool.and_assoc]

theorem Bare.append {a b : List (DNode Unit)} (h : Bare a) (k : Bare b) : Bare (a ++ b) := fun x => by
  simp only [liveL_append, headL_append, List.flatten_append, openL_append, (h x).1, (h x).2, (k x).1, (k x).2, Bool.and_self, and_self]

theorem Bare.nil : Bare [] := fun _ => ⟨rfl, rfl⟩
theorem Bare.comment (d : Str) : Bare [.comment d] := fun _ => ⟨rfl, rfl⟩
theorem Bare.text (d : Str) : Bare [.text d] := fun _ => ⟨rfl, rfl⟩

theorem Bare.root {M : Markers} {b : Branch} {X : List (DNode Unit)} (h : Bare X) : Bare (rootOut M b X) := by
  have := ((Bare.comment (M.opening b)).append h).append (.comment M.close)
  simpa [rootOut] using this

theorem Bare.blk {M : Markers} {b : Branch} {X : List (DNode Unit)} (h : Bare X) : Bare (blk1 M b X) := by
  have := (((Bare.comment (M.opening b)).append h).append (.comment M.sep)).append (.comment M.close)
  simpa [blk1] using this

theorem Bare.keys {M : Markers} {f : Nat → Sto → Sto × List (DNode Unit)} : ∀ (ks : List Nat) (S : Sto),
    (∀ k ∈ ks, ∀ S, Safe D S → Bare (f k S).2 ∧ Safe D (f k S).1) → Safe D S → Bare (itemsOut M (Pkg00Front22.srvKeys f ks S).2)
  | [], _, _, _ => .nil
  | k :: ks, S, hf, hS => by
    obtain ⟨h1, h2⟩ := hf k List.mem_cons_self S hS
    have := (h1.append (.comment M.sep)).append (Bare.keys (M := M) ks _ (fun j hj => hf j (List.mem_cons_of_mem _ hj)) h2)
    simpa [itemsOut, Pkg00Front22.srvKeys] using this

theorem as_bare {env : Env} {a : List AV} (h : Knows D env a) {as : List (String × Exp)} (hb : as.all (fun a => !hidden a.1.toList) = true) {S : Sto} (hS : Safe D S) :
    (Pkg00Front22.srvAs (newAs env as S).2).all (fun a => !hidden a.1) = true := by
  rw [List.all_eq_true] at hb ⊢
  intro x hx
  obtain ⟨y, hy, e, -⟩ := (newAs_abs h as hS).2.2 x hx
  rw [e]; exact hb y hy

mutual
theorem srv_open {M : Markers} (hM : M.OK) : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto) (a : List AV) (anc : List Key) (pt inSel : Bool), Knows D env a → Safe D S → Agree D L a t →
    goodT a anc pt inSel t = true → bareT t = true → Bare (Pkg00Front22.srv M t L env S).2
  | .text e, L, env, S, a, anc, pt, inSel, hk, hS, hD, h, _ => by
    obtain ⟨-, h2⟩ := run_abs hk e hS ""
    by_cases hp : plainE e = true
    · simp only [Pkg00Front22.srv, leaf_plain M (close_html hk hp)]
      split
      · exact .nil
      · exact .text _
    · obtain ⟨ns, e', rfl⟩ : ∃ ns e', e = .un (.html ns) e' := by
        cases e with
        | un f e => cases f <;> first | exact ⟨_, _, rfl⟩ | exact absurd rfl hp
        | _ => exact absurd rfl hp
      simp only [goodT] at h
      split at h
      · rename_i vs hv
        simp only [Exp.abs, hv, Abs.map] at h2
        obtain ⟨y, hy, he⟩ := List.mem_map.mp h2
        have h3 := List.all_eq_true.mp h y hy
        simp only [Pkg00Front22.srv, Exp.close, srvLeaf]
        have he' : (newRec "" (Exp.close env (.un (.html ns) e')) S).2.v.v.text = y.text := by rw [← he]; rfl
        simp only [Exp.close] at he'
        rw [he']
        refine Bare.root fun x => ?_
        simp only [htmlFine, Bool.and_eq_true] at h3
        cases x with
        | true => simp only [liveL, live_raw, List.append_nil, h3.1.2, piecesL, head_raw]; exact ⟨trivial, rfl⟩
        | false => exact ⟨rfl, by simp only [piecesL, head_raw]; rfl⟩
      · cases h
  | .el tag as click kids, L, env, S, a, anc, pt, inSel, hk, hS, hD, h, hb => by
    have s1 := (newAs_abs hk as hS).1
    simp only [bareT, Bool.and_eq_true] at hb
    obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hb
    simp only [goodT] at h
    split at h
    · cases h
    · rename_i ts hts
      replace h := List.all_eq_true.mp h _ (name_known hk hts)
      have ha := as_bare hk hb2 hS
      generalize htg : tag.name env = tg at h
      simp only [Pkg00Front22.srv, htg]
      split at h
      · rename_i hh
        simp only [Bool.and_eq_true] at h
        have g := Bare.root (M := M) (b := .head) (srvL_open hM kids L 0 env _ a [headK] false false hk s1 hD.el h.1 hb3)
        simp only [inTag, hh, ite_true]
        intro x
        obtain ⟨g1, g2⟩ := g x
        simp only [liveL, liveN, piecesL, piecesN, ite_true, List.append_nil, List.flatten_cons, openL_append, g1, g2]
        exact ⟨rfl, rfl⟩
      · rename_i hh
        have hh' : tg.name.toList ≠ headTag.toList := fun e => hh (String.toList_inj.mp e)
        simp only [inTag, hh, ite_false]
        split at h
        · rename_i hsp
          simp only [Bool.and_eq_true] at h
          have g := srvL_open hM kids L 0 env _ a anc pt inSel hk s1 hD.el h.1 hb3
          intro x
          simp only [liveL, liveN, piecesL, piecesN, hh', hsp, ite_true, ite_false, List.append_nil]
          exact g x
        · rename_i hsp
          split at h
          · rename_i hti
            exfalso
            simp only [Bool.and_eq_true] at h
            cases tag with
            | lit s => simp only [TagName.name] at htg; subst htg; simp only [decide_eq_true_eq] at hb1; exact hb1 hti
            | item ns => cases h.2
          · rename_i hti
            have hti' : tg.name.toList ≠ titleTag.toList := fun e => hti (String.toList_inj.mp e)
            simp only [Bool.and_eq_true] at h
            obtain ⟨-, h4⟩ := h
            have g : Bare (Pkg00Front22.srvL M kids L 0 env (newAs env as S).1).2 := by
              split at h4
              · simp only [Bool.and_eq_true, List.isEmpty_iff] at h4
                rw [h4.2]; exact .nil
              · simp only [Bool.and_eq_true] at h4
                replace h4 := h4.2
                split at h4
                · unfold onlyGood at h4
                  split at h4
                  · simp only [Bool.and_eq_true, List.isEmpty_iff] at h4
                    rw [h4.1]; exact .nil
                  · split at h4
                    · exact .nil
                    · rename_i e
                      simp only [Bool.and_eq_true] at h4
                      simp only [Pkg00Front22.srvL, Pkg00Front22.srv, leaf_plain M (close_html hk h4.1), List.append_nil]
                      split
                      · exact .nil
                      · exact .text _
                    · cases h4
                · simp only [Bool.and_eq_true] at h4
                  exact srvL_open hM kids L 0 env _ a _ _ _ hk s1 hD.el h4.2 hb3
            intro x
            simp only [liveL, liveN, piecesL, piecesN, hh', hsp, ite_false, List.append_nil, openL, openN, Bool.and_true, Bool.false_eq_true]
            refine ⟨?_, (g x).2⟩
            simp only [ha, (g x).1, Bool.and_true, bne_iff_ne, ne_eq]
            exact hti'
  | .ifb c x y, L, env, S, a, anc, pt, inSel, hk, hS, hD, h, hb => by
    simp only [goodT, Bool.and_eq_true] at h
    simp only [bareT, Bool.and_eq_true] at hb
    obtain ⟨h1, -⟩ := run_abs hk c hS ""
    simp only [Pkg00Front22.srv]
    split
    · exact (srvL_open hM x _ 0 env _ a anc false inSel hk h1 hD.ifT h.1 hb.1).blk
    · exact (srvL_open hM y _ 0 env _ a anc false inSel hk h1 hD.ifF h.2 hb.2).blk
  | .each keyed c body, L, env, S, a, anc, pt, inSel, hk, hS, hD, h, hb => by
    simp only [goodT] at h
    simp only [bareT] at hb
    obtain ⟨h1, h2⟩ := run_safe (c.close env) hS
    have g := Bare.keys (M := M)
      (f := fun k S' => Pkg00Front22.srvL M body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k])
        (putVar ((Blk.each keyed body).var L (c.close env) k) (newRec "" (c.close env) S).2.v k S').1)
      (keysOf keyed (newRec "" (c.close env) S).2.v.v) (newRec "" (c.close env) S).1
      (fun k hk' S' hS' =>
        ⟨srvL_open hM body (L ++ [k]) 0 _ _ _ anc false inSel (hk.item keyed c L h2 hk') (putVar_safe h2 hS') (hD.each k) h hb,
          (srvL_fine hM body (L ++ [k]) 0 _ _ _ anc false inSel (hk.item keyed c L h2 hk') (putVar_safe h2 hS') (hD.each k) h).2⟩) h1
    exact g.root
  | .comp props script body, L, env, S, a, anc, pt, inSel, hk, hS, hD, h, hb => by
    simp only [goodT, Bool.and_eq_true] at h
    simp only [bareT] at hb
    obtain ⟨h1, h2⟩ := h
    have hk1 := hk.props h1
    exact (srvL_open hM body L 0 _ _ _ anc false inSel (hk1.script hD.script) (runSc_safe (j := 0) hk1 hD.script hS) hD.body h2 hb).blk

theorem srvL_open {M : Markers} (hM : M.OK) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto) (a : List AV) (anc : List Key) (pt inSel : Bool), Knows D env a → Safe D S → AgreeL D L i a ts →
    goodL a anc pt inSel ts = true → bareL ts = true → Bare (Pkg00Front22.srvL M ts L i env S).2
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => .nil
  | t :: ts, L, i, env, S, a, anc, pt, inSel, hk, hS, hD, h, hb => by
    simp only [goodL, Bool.and_eq_true] at h
    simp only [bareL, Bool.and_eq_true] at hb
    exact (srv_open hM t (L ++ [i]) env S a anc pt inSel hk hS hD.head h.1 hb.1).append
      (srvL_open hM ts L (i + 1) env _ a anc _ inSel hk (srv_fine hM t (L ++ [i]) env S a anc pt inSel hk hS hD.head h.1).2 hD.tail h.2 hb.2)
end

/-- **The strings of `render` of package 00-front-22 are read back** (conformance.profile.hydration), for every component, also one that the
    lowering of another package gives, whose source satisfies the two conditions. -/
theorem read_render {M : Markers} (hM : M.OK) {p : App} (h : p.reads = true) (hb : p.bare = true) :
    parseBody (Pkg00Front22.render M p) = Pkg00Front22.bodyNodes M p ∧ parseHead (Pkg00Front22.renderHead M p) = (Pkg00Front22.headPieces M p).flatten := by
  have ho := (srv_open hM p.tm [] [] .empty [] [bodyK] false false .nil (safe_decl _) (agree_decl _) h hb).root (M := M) (b := .root)
  have hf := app_fine hM h
  have h1 := (hf.body none (fun _ => rfl)).1.parse (by decide) (by decide)
  have h2 := (hf.head false).parse (by decide) (by decide)
  simp only [view] at h1
  rw [show Pkg00Front22.outNodes M p = rootOut M .root (Pkg00Front22.srv M p.tm [] [] .empty).2 from rfl] at h1 h2
  rw [fix_viewL _ none (ho false).1 (.inl rfl), fix_viewL _ none (ho true).1 (.inl rfl)] at h1
  rw [fix_viewL _ none (ho false).2 (.inl rfl), fix_viewL _ none (ho true).2 (.inl rfl)] at h2
  exact ⟨h1, h2⟩

end SvelteSSR.Pkg00Front28
