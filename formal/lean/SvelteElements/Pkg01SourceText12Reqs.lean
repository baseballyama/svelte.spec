/-
  Annex D.12 (SvelteElements), package "01-source-text-12": the options `preserveComments`,
  `preserveWhitespace` and `namespace`, on the client and on the server.

  * `render_shows`: what a component renders is what its source shows (`SFrag`), for `fragments: "tree"`
    and for every template that the HTML parser keeps with `fragments: "html"`;
  * `server_shows`: the server output, parsed as HTML, is the same content;
  * `no_comments`: without `preserveComments` there is no comment of the source in either output.
-/
import SvelteElements.Pkg01SourceText12Shows
import SvelteRender.Pkg12Events03Dom

namespace SvelteElements.Pkg01SourceText12

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt SvelteRender.Rows
open SvelteElements.Pkg22CustomRenderers03
open SvelteSSR (Str DNode serList parseHtml wfList parse_serialize)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} (cfg : Cfg V) (co : CompileRun) (W : Known)

theorem lowerS_idem (s : Str) : SvelteSSR.lowerS (SvelteSSR.lowerS s) = SvelteSSR.lowerS s := by
  simp [SvelteSSR.lowerS, SvelteSSR.lowerC, SvelteRender.Pkg12Events03.toLower_idem]

/-! ## Texts -/

theorem static_text (sc : Scope V) : ∀ (ps : List TPart) (d : Str), staticRun ps = some d →
    textRun cfg.C sc ps = .ok (String.ofList d)
  | [], _, h => by cases h; rfl
  | .expr _ :: _, _, h => by cases h
  | .text s :: ps, d, h => by
    simp only [staticRun, Option.map_eq_some_iff] at h
    obtain ⟨d', h1, rfl⟩ := h
    simp only [textRun, static_text sc ps d' h1]
    show Except.ok (s ++ String.ofList d') = _
    rw [String.ofList_append, String.ofList_toList]

/-- The data of a run is that of EvaluateTextRun (sec-evaluatetextrun), whether it is in the template or
    set by an effect. -/
theorem runText_eq (sc : EScope V) (ps : List TPart) :
    runText cfg sc ps ((staticRun ps).getD [' ']) = textRun cfg.C (vals sc) ps := by
  unfold runText
  cases h : staticRun ps with
  | none => rfl
  | some d => rw [static_text cfg _ ps d h]; rfl

theorem run_shows {f : FCtx} {fns : Ns} {sc : EScope V} {rest : List Node} {es : List (Tok V)}
    (hr : SNodes cfg co W f fns sc rest es) : ∀ (l : List Node) (s : String), (∀ n ∈ l, isRun n = true) →
      textRun cfg.C (vals sc) (runParts l) = .ok s → SNodes cfg co W f fns sc (l ++ rest) (chs s.toList ++ es)
  | [], s, _, h => by cases E.pure_ok h; exact hr
  | n :: l, s, hl, h => by
    have hl' : ∀ m ∈ l, isRun m = true := fun m hm => hl m (List.mem_cons_of_mem _ hm)
    have hn := hl n List.mem_cons_self
    cases n <;> cases hn
    · rename_i t
      obtain ⟨r, h1, h⟩ := E.bind_ok h
      cases E.pure_ok h
      have ih := run_shows hr l r hl' h1
      have h2 := SOne.text (cfg := cfg) (co := co) (W := W) f fns sc t
      have h3 := SNodes.cons (cfg := cfg) (co := co) (W := W) _ _ _ _ _ _ _ h2 ih
      cases hp : f.preserve with
      | true => rw [hp] at h3; simpa [chs] using h3
      | false =>
        rw [hp] at h3
        have := free_chs cfg co W hp h3 t.data.toList
        simpa [chs] using this
    · rename_i t
      obtain ⟨v, h1, h⟩ := E.bind_ok h
      obtain ⟨s1, h2, h⟩ := E.bind_ok h
      obtain ⟨r, h3, h⟩ := E.bind_ok h
      cases E.pure_ok h
      have := SNodes.cons (cfg := cfg) (co := co) (W := W) _ _ _ _ _ _ _
        (SOne.expr (cfg := cfg) (co := co) (W := W) f fns sc t v s1 h1 h2) (run_shows hr l r hl' h3)
      simpa [chs] using this

/-! ## The evaluation gives what the source shows -/

theorem rend_part {q : Part V} : Rend cfg (partNodes cfg q) := by
  intro m hm
  rcases clean_mem cfg hm with h | ⟨_, h⟩
  · cases m <;> first | exact .inl rfl | (simp [isTextN] at h)
  · exact h

theorem parts_shows (ev : Part V → R V (List (T V Unit))) : ∀ (qs : List (Part V)) (ts : List (T V Unit)),
    (∀ q ∈ qs, ∀ t, ev q = .ok t → SFrag cfg co W q (toksL t)) → evParts ev qs = .ok ts →
      SParts cfg co W qs (toksL ts)
  | [], ts, _, he => by cases E.pure_ok he; exact .nil
  | q :: qs, ts, h, he => by
    obtain ⟨a, h1, he⟩ := E.bind_ok he
    obtain ⟨b, h2, he⟩ := E.bind_ok he
    cases E.pure_ok he
    rw [toksL_append, toksL_pre]
    exact .cons _ _ _ _ (h q List.mem_cons_self a h1)
      (parts_shows ev qs b (fun q hq => h q (List.mem_cons_of_mem _ hq)) h2)

theorem toks_mark (ts : List (T V Unit)) : toksL (ts ++ [marker cfg]) = toksL ts := by
  rw [toksL_append]; simp [toksL, toksT, marker]

theorem shows_all (hw : ∀ p ∈ cfg.comps, SrcOK co W p.2.body) : ∀ n : Nat,
    (∀ (q : Part V) (ts : List (T V Unit)), GP W q → evF cfg co mkId n q = .ok ts → SFrag cfg co W q (toksL ts)) ∧
    (∀ (m : Nat) (f : FCtx) (fns : Ns) (sc : EScope V) (i : Nat) (ns : List Node) (ts : List (T V Unit)),
      Good W f → GS W sc → Rend cfg ns → fill cfg co mkId n f fns sc i ns (skel cfg m f fns ns) = .ok ts →
      SNodes cfg co W f fns sc ns (toksL ts)) ∧
    ∀ (m : Nat) (f : FCtx) (fns : Ns) (sc : EScope V) (nd : Node) (rest : List Node) (x : DN) (xs : List DN)
      (ts : List (T V Unit)), Good W f → GS W sc → isRun nd = false → sg cfg.preserveComments nd = true →
      skel cfg (m + 1) f fns (nd :: rest) = x :: xs →
      fillNode cfg co mkId n f fns sc nd x = .ok ts → SOne cfg co W f fns sc nd (toksL ts)
  | 0 => ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ h => (by cases h),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => (by cases h)⟩
  | n + 1 => by
    obtain ⟨ihF, ihR, ihN⟩ := shows_all hw n
    refine ⟨fun q ts hq he => ?_, fun m f fns sc i ns ts hf hs hr he => ?_,
      fun m f fns sc nd rest x xs ts hf hs hnr hg hsk he => ?_⟩
    · simp only [evF] at he
      obtain ⟨sc, h1, he⟩ := E.bind_ok he
      simp only [mkId] at he
      exact lift_clean cfg co W hq.1.2.2 h1 (ihR n _ _ _ _ _ _ hq.1
        (gs_frag cfg W (good_reset W hq.1 _) hq.2 h1) (rend_part cfg) he)
    · cases ns with
      | nil =>
        cases m <;> (simp only [skel] at he; cases E.pure_ok he; exact .nil _ _ _)
      | cons nd rest =>
        cases m with
        | zero => simp only [skel] at he; cases he
        | succ m =>
          cases hrun : isRun nd with
          | true =>
            simp only [skel, hrun, ite_true, fill] at he
            obtain ⟨s, h1, he⟩ := E.bind_ok he
            obtain ⟨tl, h2, he⟩ := E.bind_ok he
            cases E.pure_ok he
            rw [runText_eq] at h1
            have h3 := ihR m f fns sc (i + 1) _ tl hf hs
              (fun k hk => hr k ((List.dropWhile_sublist _).subset hk)) h2
            have h4 := run_shows cfg co W h3 _ s (fun k hk => by
              have := List.all_takeWhile (p := isRun) (l := nd :: rest)
              exact List.all_eq_true.mp this k hk) h1
            rw [List.takeWhile_append_dropWhile] at h4
            exact h4
          | false =>
            cases hsk : skel cfg (m + 1) f fns (nd :: rest) with
            | nil => rw [hsk] at he; cases he
            | cons x xs =>
              have hxs : xs = skel cfg m f fns rest := by
                simp only [skel, hrun, Bool.false_eq_true, ite_false] at hsk
                injection hsk with _ h; exact h.symm
              rw [hsk] at he
              simp only [fill, hrun, Bool.false_eq_true, ite_false] at he
              obtain ⟨a, h1, he⟩ := E.bind_ok he
              obtain ⟨tl, h2, he⟩ := E.bind_ok he
              cases E.pure_ok he
              subst hxs
              rw [toksL_append, toksL_pre]
              exact .cons _ _ _ _ _ _ _
                (ihN m f fns sc nd rest x _ a hf hs hrun
                  ((hr nd List.mem_cons_self).resolve_left (by simp [hrun])) hsk h1)
                (ihR m f fns sc (i + 1) rest tl hf hs (fun k hk => hr k (List.mem_cons_of_mem _ hk)) h2)
    · have hparts : ∀ (ts : List (T V Unit)),
          (do let ps ← planO cfg co f fns sc nd
              let ts ← evParts (evF cfg co mkId n) ps
              pure (ts ++ [marker cfg]) : R V _) = .ok ts → SOne cfg co W f fns sc nd (toksL ts) := by
        intro ts he
        obtain ⟨ps, h1, he⟩ := E.bind_ok he
        obtain ⟨a, h2, he⟩ := E.bind_ok he
        cases E.pure_ok he
        rw [toks_mark]
        have hb : isBlk nd = true := by
          obtain ⟨ps0, h0, _⟩ := E.bind_ok h1
          exact plan_blk cfg h0
        exact .parts _ _ _ _ ps _ hb h1 (parts_shows cfg co W _ ps a
          (fun q hq t ht => ihF q t (gp_plan cfg co W hw hf hs h1 q hq) ht) h2)
      simp only [skel, hnr, Bool.false_eq_true, ite_false] at hsk
      injection hsk with hx _
      cases nd with
      | comment c =>
        simp only at hx; subst hx
        cases E.pure_ok he
        have hc : cfg.preserveComments = true := hg
        have := SOne.comment (cfg := cfg) (co := co) (W := W) f fns sc c
        rw [ite_eq_left hc] at this
        simpa [toksL, toksT] using this
      | htmlTag t =>
        simp only at hx; subst hx
        simp only [fillNode] at he
        obtain ⟨v, h1, he⟩ := E.bind_ok he
        obtain ⟨s, h2, he⟩ := E.bind_ok he
        cases E.pure_ok he
        exact .html _ _ _ t v s h1 h2
      | element e =>
        simp only [fillNode] at he
        split at he
        · rename_i hform
          simp only [hform, show (ElementForm.regular == ElementForm.regular) = true from rfl, ite_true] at hx
          subst hx
          simp only at he
          obtain ⟨d, h1, he⟩ := E.bind_ok he
          obtain ⟨sc', h2, he⟩ := E.bind_ok he
          obtain ⟨kids, h3, he⟩ := E.bind_ok he
          cases E.pure_ok he
          have hk : Good W (kidPart f fns sc e).f := good_inside W hf _ _ _
          have h4 := ihR m _ _ _ _ _ _ (good_below W hk _)
            (gs_frag cfg W (good_reset W hk _) hs h2) (rend_part cfg) h3
          have h5 : SFrag cfg co W (kidPart f fns sc e) (toksL kids) := lift_clean cfg co W hk.2.2 h2 h4
          have hq : ∀ (ns : Ns) (nm : Str), qn ns (if ns = .html then SvelteSSR.lowerS nm else nm) = qn ns nm := by
            intro ns nm
            unfold qn
            split
            · rw [lowerS_idem]
            · rfl
          have h6 : itemsOf cfg (regNs f fns e) sc e.attributes =
              .ok (strItems cfg (statics (regNs f fns e) e.attributes) ++ d) := by
            simp only [itemsOf, regItems_ok cfg h1]; rfl
          have := SOne.elem (cfg := cfg) (co := co) (W := W) f fns sc e _ _ hform h6 h5
          simpa [toksL, toksT, hq] using this
        · rename_i hform
          split at he
          · cases he
          · obtain ⟨v, h1, he⟩ := E.bind_ok he
            split at he
            · rename_i hv
              split at he
              · cases he
              · rename_i t ht
                obtain ⟨items, h2, he⟩ := E.bind_ok he
                obtain ⟨kids, h3, he⟩ := E.bind_ok he
                cases E.pure_ok he
                have hgood : GP W (⟨.br 0, f.resetC f.seNs, .fixed f.seNs, sc, e.children⟩ : Part V) :=
                  ⟨good_reset W hf _, hs⟩
                have := SOne.dyn (cfg := cfg) (co := co) (W := W) f fns sc e v t items _ hform h1 hv ht
                  hf.1 hf.2.1 h2 (ihF _ _ hgood h3)
                simpa [toksL, toksT, marker] using this
            · rename_i hv
              cases E.pure_ok he
              have := SOne.dynNone (cfg := cfg) (co := co) (W := W) f fns sc e v hform h1 (by simpa using hv)
              simpa [toksL, toksT, marker] using this
        · exact hparts _ he
      | _ => first
        | exact hparts _ he
        | (cases hnr; done)

/-! ## Client -/

/-- The sources of a run have the known options. -/
def AllOK (src : List Node) : Prop := SrcOK co W src ∧ ∀ p ∈ cfg.comps, SrcOK co W p.2.body

theorem id_shows {n : Nat} {src : List Node} {sc : EScope V} {ts : List (T V Unit)} (hw : AllOK cfg co W src)
    (hs : GS W sc) (h : render cfg co mkId n src sc = .ok ts) : SFrag cfg co W (rootQ co src sc) (toksL ts) :=
  (shows_all cfg co W hw.2 n).1 _ ts ⟨good_root co W hw.1, hs⟩ h

/-- **What a component renders on the client is what its source shows** (options.preserve-comments,
    options.preserve-whitespace, options.namespace): for `fragments: "tree"` always, and for
    `fragments: "html"` when the HTML parser keeps the templates (`mkChk` succeeds). -/
theorem render_shows {n : Nat} {src : List Node} {sc : EScope V} {ts : List (T V Unit)}
    (hw : AllOK cfg co W src) (hs : GS W sc) :
    (render cfg co mkTree n src sc = .ok ts → SFrag cfg co W (rootQ co src sc) (toksL ts)) ∧
    (render cfg co mkChk n src sc = .ok ts →
      render cfg co mkHtml n src sc = .ok ts ∧ SFrag cfg co W (rootQ co src sc) (toksL ts)) :=
  ⟨fun h => id_shows cfg co W hw hs ((render_tree cfg co).mp h),
   fun h => ⟨(fragments_same_render cfg co h).1,
    id_shows cfg co W hw hs ((render_tree cfg co).mp (fragments_same_render cfg co h).2)⟩⟩

end SvelteElements.Pkg01SourceText12
