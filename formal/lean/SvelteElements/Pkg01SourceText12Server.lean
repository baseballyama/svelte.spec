/-
  Annex D.12 (SvelteElements), package "01-source-text-12": the server output with `preserveComments`,
  `preserveWhitespace` and `namespace`, and the absence of comments without `preserveComments`.

  * `server_shows`: the server output is the serialization of nodes that show what the source shows
    (`SFrag`), with additional comments as markers and without event attributes; when the HTML parser keeps
    these nodes, parsing the output gives them back;
  * `no_comments`: with `preserveComments: false` what the source shows has no comment.
-/
import SvelteElements.Pkg01SourceText12Options

namespace SvelteElements.Pkg01SourceText12

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt SvelteRender.Rows
open SvelteElements.Pkg22CustomRenderers03
open SvelteSSR (Str DNode serList parseHtml wfList parse_serialize)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} (cfg : Cfg V) (co : CompileRun) (W : Known)

/-! ## The nodes of the server output -/

/-- A token of the server output. -/
inductive DTok where
  | ch (c : Char)
  | comment (d : Str)
  | open_ (ns : Ns) (name : Str) (attrs : List (Str × Str))
  | raw (h : Str)
  | close
deriving DecidableEq

mutual
/-- The tokens of a node of the server output, in document order. -/
def dtoksT : DN → List DTok
  | .text d => d.map .ch
  | .comment d => [.comment d]
  | .element ns n as _ cs => .open_ ns n as :: (dtoksL cs ++ [.close])
  | .raw h => [.raw h, .close]
/-- `dtoksT` for a list. -/
def dtoksL : List DN → List DTok
  | [] => []
  | t :: ts => dtoksT t ++ dtoksL ts
end

/-- A token of what is shown, in the server output. -/
def srvTok : Tok V → DTok
  | .ch c => .ch c
  | .comment d => .comment d
  | .open_ q items => match unqn q with
    | some (ns, n) => .open_ ns n (srvAttrs cfg items)
    | none => .raw (((items.head?.bind fun p => cfg.C.string? p.2).getD "").toList)
  | .close => .close

/-- The second list is the first one with additional comments `m`, the markers. -/
inductive Marked (m : Str) : List DTok → List DTok → Prop where
  | nil : Marked m [] []
  | cons (t : DTok) (a b : List DTok) : Marked m a b → Marked m (t :: a) (t :: b)
  | mark (a b : List DTok) : Marked m a b → Marked m a (.comment m :: b)

theorem Marked.append {m : Str} {a b : List DTok} (h : Marked m a b) {c d : List DTok} (h' : Marked m c d) :
    Marked m (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact h'
  | cons t a b _ ih => exact .cons t _ _ ih
  | mark a b _ ih => exact .mark _ _ ih

theorem marked_refl (m : Str) : ∀ a : List DTok, Marked m a a
  | [] => .nil
  | t :: a => .cons t a a (marked_refl m a)

theorem dtoksL_append (a b : List DN) : dtoksL (a ++ b) = dtoksL a ++ dtoksL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [dtoksL, ih]

mutual
/-- The markers of a tree have the data of the configuration, and the markup of an HTML tag has no children. -/
def okT : T V Unit → Prop
  | .text _ _ _ => True
  | .comment _ _ m d => m = true → d = cfg.markData
  | .elem _ _ q _ kids => okL kids ∧ (unqn q = none → kids = [])
/-- `okT` for a list. -/
def okL : List (T V Unit) → Prop
  | [] => True
  | t :: ts => okT t ∧ okL ts
end

mutual
theorem srv_marked : ∀ t : T V Unit, okT cfg t →
    Marked cfg.markData.toList ((toksT t).map (srvTok cfg)) (dtoksL (srvT cfg t))
  | .text _ _ s, _ => by
    simp only [toksT, srvT, chs, List.map_map]
    split
    · rename_i h; rw [h]; exact .nil
    · simp only [dtoksL, dtoksT, List.append_nil]; exact marked_refl _ _
  | .comment _ _ m d, h => by
    cases m with
    | true => rw [h rfl]; exact .mark _ _ .nil
    | false => exact marked_refl _ _
  | .elem _ _ q items kids, h => by
    have ih := srvL_marked kids h.1
    simp only [toksT, srvT, List.map_cons, List.map_append]
    split
    · rename_i ns n hq
      simp only [dtoksL, dtoksT, List.append_nil, srvTok, hq]
      exact .cons _ _ _ (ih.append (marked_refl _ _))
    · rename_i hq
      rw [h.2 hq]
      simp only [srvTok, hq]
      exact marked_refl _ _
theorem srvL_marked : ∀ ts : List (T V Unit), okL cfg ts →
    Marked cfg.markData.toList ((toksL ts).map (srvTok cfg)) (dtoksL (srvL cfg ts))
  | [], _ => .nil
  | t :: ts, h => by
    simp only [toksL, srvL, List.map_append, dtoksL_append]
    exact (srv_marked t h.1).append (srvL_marked ts h.2)
end

theorem okL_append {a b : List (T V Unit)} (ha : okL cfg a) (hb : okL cfg b) : okL cfg (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons t a ih => exact ⟨ha.1, ih ha.2⟩

theorem okL_pre (k : KS V) {a : List (T V Unit)} (h : okL cfg a) : okL cfg (a.map (T.pre k)) := by
  induction a with
  | nil => trivial
  | cons t a ih =>
    refine ⟨?_, ih h.2⟩
    have := h.1
    cases t <;> exact this

theorem okL_mark : okL cfg [marker cfg] := ⟨fun _ => rfl, trivial⟩

theorem unqn_qn (ns : Ns) (name : Str) : (unqn (qn ns name)).isSome = true := by
  unfold unqn qn
  rw [String.toList_ofList]
  cases ns <;> rfl

theorem okL_parts {ev : Part V → R V (List (T V Unit))} (h : ∀ q t, ev q = .ok t → okL cfg t) :
    ∀ (qs : List (Part V)) (ts : List (T V Unit)), evParts ev qs = .ok ts → okL cfg ts
  | [], _, he => by cases E.pure_ok he; trivial
  | q :: qs, ts, he => by
    obtain ⟨a, h1, he⟩ := E.bind_ok he
    obtain ⟨b, h2, he⟩ := E.bind_ok he
    cases E.pure_ok he
    exact okL_append cfg (okL_pre cfg _ (h q a h1)) (okL_parts h qs b h2)

theorem ok_all (mk : Creator) : ∀ n : Nat,
    (∀ (q : Part V) (ts : List (T V Unit)), evF cfg co mk n q = .ok ts → okL cfg ts) ∧
    (∀ (f : FCtx) (fns : Ns) (sc : EScope V) (i : Nat) (ns : List Node) (ms : List DN) (ts : List (T V Unit)),
      fill cfg co mk n f fns sc i ns ms = .ok ts → okL cfg ts) ∧
    ∀ (f : FCtx) (fns : Ns) (sc : EScope V) (nd : Node) (m : DN) (ts : List (T V Unit)),
      fillNode cfg co mk n f fns sc nd m = .ok ts → okL cfg ts
  | 0 => ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ h => (by cases h)⟩
  | n + 1 => by
    obtain ⟨ihF, ihR, ihN⟩ := ok_all mk n
    refine ⟨fun q ts he => ?_, fun f fns sc i ns ms ts he => ?_, fun f fns sc nd m ts he => ?_⟩
    · simp only [evF] at he
      obtain ⟨sc, _, he⟩ := E.bind_ok he
      split at he
      · cases he
      · exact ihR _ _ _ _ _ _ _ he
    · cases ns with
      | nil => cases ms <;> cases he; trivial
      | cons nd rest =>
        cases ms with
        | nil => cases he
        | cons m ms =>
          simp only [fill] at he
          split at he
          · split at he
            · obtain ⟨s, _, he⟩ := E.bind_ok he
              obtain ⟨tl, h2, he⟩ := E.bind_ok he
              cases E.pure_ok he
              exact ⟨trivial, ihR _ _ _ _ _ _ _ h2⟩
            · cases he
          · obtain ⟨a, h1, he⟩ := E.bind_ok he
            obtain ⟨tl, h2, he⟩ := E.bind_ok he
            cases E.pure_ok he
            exact okL_append cfg (okL_pre cfg _ (ihN _ _ _ _ _ _ h1)) (ihR _ _ _ _ _ _ _ h2)
    · have hparts : ∀ (nd : Node) (ts : List (T V Unit)),
          (do let ps ← planO cfg co f fns sc nd
              let ts ← evParts (evF cfg co mk n) ps
              pure (ts ++ [marker cfg]) : R V _) = .ok ts → okL cfg ts := by
        intro nd ts he
        obtain ⟨ps, _, he⟩ := E.bind_ok he
        obtain ⟨a, h2, he⟩ := E.bind_ok he
        cases E.pure_ok he
        exact okL_append cfg (okL_parts cfg ihF ps a h2) (okL_mark cfg)
      have named : ∀ (ns : Ns) (nm : Str) (kids : List (T V Unit)), unqn (qn ns nm) = none → kids = [] := by
        intro ns nm kids h
        have := unqn_qn ns nm
        rw [h] at this; cases this
      cases nd with
      | comment c => cases m <;> cases he; exact ⟨fun h => (by cases h), trivial⟩
      | element e =>
        simp only [fillNode] at he
        split at he
        · split at he
          · obtain ⟨d, _, he⟩ := E.bind_ok he
            obtain ⟨sc', _, he⟩ := E.bind_ok he
            obtain ⟨kids, h3, he⟩ := E.bind_ok he
            cases E.pure_ok he
            exact ⟨⟨ihR _ _ _ _ _ _ _ h3, named _ _ _⟩, trivial⟩
          · cases he
        · split at he
          · cases he
          · obtain ⟨v, _, he⟩ := E.bind_ok he
            split at he
            · split at he
              · cases he
              · obtain ⟨items, _, he⟩ := E.bind_ok he
                obtain ⟨kids, h3, he⟩ := E.bind_ok he
                cases E.pure_ok he
                exact ⟨⟨ihF _ _ h3, named _ _ _⟩, okL_mark cfg⟩
            · cases E.pure_ok he; exact okL_mark cfg
        · exact hparts _ _ he
      | htmlTag t =>
        cases m with
        | comment d =>
          simp only [fillNode] at he
          obtain ⟨v, _, he⟩ := E.bind_ok he
          obtain ⟨s, _, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact ⟨⟨trivial, fun _ => rfl⟩, okL_mark cfg⟩
        | _ => exact hparts _ _ he
      | _ => cases m <;> exact hparts _ _ he

/-- **What the server writes is what the source shows** (options.preserve-comments,
    options.preserve-whitespace, options.namespace, options.element.no-output): the output is the
    serialization of nodes whose tokens are those of the source, in order, with markers added; and when the
    HTML parser keeps these nodes, the parsed output has exactly them. -/
theorem server_shows {n : Nat} {src : List Node} {sc : EScope V} {html : Str} (hw : AllOK cfg co W src)
    (hs : GS W sc) (h : serverHtml cfg co n src sc = .ok html) :
    ∃ (es : List (Tok V)) (ds : List DN), SFrag cfg co W (rootQ co src sc) es ∧ html = serList ds ∧
      Marked cfg.markData.toList (es.map (srvTok cfg)) (dtoksL ds) ∧
      (wfList .html ds = true → parseHtml html = ds) := by
  obtain ⟨ts, h1, h⟩ := E.bind_ok h
  cases E.pure_ok h
  exact ⟨toksL ts, srvL cfg ts, id_shows cfg co W hw hs h1, rfl,
    srvL_marked cfg ts ((ok_all cfg co mkId n).1 _ _ h1), parse_serialize _⟩

/-! ## Without `preserveComments` -/

/-- A list of tokens without a comment. -/
def NoCom (es : List (Tok V)) : Prop := ∀ d, Tok.comment d ∉ es

theorem noCom_chs (s : Str) : NoCom (chs (V := V) s) := by
  intro d h
  obtain ⟨c, _, h⟩ := List.mem_map.mp h
  cases h

theorem noCom_append {a b : List (Tok V)} (ha : NoCom a) (hb : NoCom b) : NoCom (a ++ b) := by
  intro d h
  rcases List.mem_append.mp h with h | h
  · exact ha d h
  · exact hb d h

theorem noCom_wrap {q : String} {items : List (String × V)} {a : List (Tok V)} (ha : NoCom a) :
    NoCom (.open_ q items :: (a ++ [.close])) := by
  intro d h
  rcases List.mem_cons.mp h with h | h
  · cases h
  · rcases List.mem_append.mp h with h | h
    · exact ha d h
    · rcases List.mem_cons.mp h with h | h <;> cases h

theorem noCom_drop {es : List (Tok V)} (h : NoCom es) : NoCom (dropNl es) := by
  unfold dropNl
  split
  · exact fun d hd => h d (List.mem_cons_of_mem _ hd)
  · exact fun d hd => h d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))
  · exact h

mutual
/-- **Without `preserveComments` no comment is shown** (options.preserve-comments), for every source, component
    and snippet; by `render_shows` and `server_shows` the client creates none and the server writes none
    but its markers. -/
theorem no_comments (hc : cfg.preserveComments = false) : ∀ {q : Part V} {es : List (Tok V)},
    SFrag cfg co W q es → NoCom es
  | _, _, .mk q sc es _ _ h => by
    have := no_comments_nodes hc h
    split
    · exact noCom_drop this
    · exact this
theorem no_comments_nodes (hc : cfg.preserveComments = false) : ∀ {f : FCtx} {fns : Ns} {sc : EScope V}
    {ns : List Node} {es : List (Tok V)}, SNodes cfg co W f fns sc ns es → NoCom es
  | _, _, _, _, _, .nil _ _ _ => fun _ h => by cases h
  | _, _, _, _, _, .cons _ _ _ _ _ _ _ h1 h2 => noCom_append (no_comments_one hc h1) (no_comments_nodes hc h2)
  | _, _, _, _, _, .free _ _ _ _ c es _ h => fun d hd => by
    rcases List.mem_cons.mp hd with hd | hd
    · cases hd
    · exact no_comments_nodes hc h d hd
theorem no_comments_one (hc : cfg.preserveComments = false) : ∀ {f : FCtx} {fns : Ns} {sc : EScope V}
    {n : Node} {es : List (Tok V)}, SOne cfg co W f fns sc n es → NoCom es
  | _, _, _, _, _, .text f _ _ t => by
    split
    · exact noCom_chs _
    · intro _ h; cases h
  | _, _, _, _, _, .expr _ _ _ _ _ s _ _ => noCom_chs _
  | _, _, _, _, _, .comment _ _ _ _ => by rw [hc]; intro _ h; cases h
  | _, _, _, _, _, .hidden _ _ _ _ _ => fun _ h => by cases h
  | _, _, _, _, _, .html _ _ _ _ _ _ _ _ => noCom_wrap (a := []) fun _ h => by cases h
  | _, _, _, _, _, .elem _ _ _ _ _ _ _ _ h => noCom_wrap (no_comments hc h)
  | _, _, _, _, _, .dyn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => noCom_wrap (no_comments hc h)
  | _, _, _, _, _, .dynNone _ _ _ _ _ _ _ _ => fun _ h => by cases h
  | _, _, _, _, _, .parts _ _ _ _ _ _ _ _ h => no_comments_parts hc h
theorem no_comments_parts (hc : cfg.preserveComments = false) : ∀ {qs : List (Part V)} {es : List (Tok V)},
    SParts cfg co W qs es → NoCom es
  | _, _, .nil => fun _ h => by cases h
  | _, _, .cons _ _ _ _ h1 h2 => noCom_append (no_comments hc h1) (no_comments_parts hc h2)
end

/-! ## With `preserveComments` -/

/-- **With `preserveComments` each comment of the source gives one comment with its data**
    (options.preserve-comments): what a comment node shows is that comment and nothing else. -/
theorem comment_shown (hc : cfg.preserveComments = true) {f : FCtx} {fns : Ns} {sc : EScope V} {c : Comment}
    {a : List (Tok V)} (h : SOne cfg co W f fns sc (.comment c) a) : a = [.comment c.data.toList] := by
  cases h with
  | comment => rw [hc]; rfl
  | hidden _ _ _ _ h => cases h
  | parts _ _ _ _ _ _ h => cases h

/-- **With preserved white space a text gives exactly its characters** (options.preserve-whitespace). -/
theorem text_shown {f : FCtx} (hp : f.preserve = true) {fns : Ns} {sc : EScope V} {t : Text}
    {a : List (Tok V)} (h : SOne cfg co W f fns sc (.text t) a) : a = chs t.data.toList := by
  cases h with
  | text => rw [hp]; rfl
  | hidden _ _ _ _ h => cases h
  | parts _ _ _ _ _ _ h => cases h

/-- **With preserved white space a fragment shows what each of its nodes shows, and no other character**
    (options.preserve-whitespace): in the order of the source, one list of tokens for each node. -/
theorem nodes_exact {f : FCtx} (hp : f.preserve = true) : ∀ {fns : Ns} {sc : EScope V} {ns : List Node}
    {es : List (Tok V)}, SNodes cfg co W f fns sc ns es →
      ∃ ps : List (Node × List (Tok V)), ps.map (·.1) = ns ∧ es = ps.flatMap (·.2) ∧
        ∀ p ∈ ps, SOne cfg co W f fns sc p.1 p.2
  | _, _, _, _, .nil _ _ _ => ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | _, _, _, _, .cons _ _ _ n ns a b h1 h2 => by
    obtain ⟨ps, rfl, rfl, h⟩ := nodes_exact hp h2
    refine ⟨(n, a) :: ps, rfl, rfl, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h1
    · exact h p hp
  | _, _, _, _, .free _ _ _ _ _ _ h _ => by rw [hp] at h; cases h

/-- **A fragment with preserved white space shows exactly its nodes** (options.preserve-whitespace), whatever the
    options of the other components are; the only exception is the line feed at the start of the content of a
    `pre` or `textarea` element (markup.whitespace.pre-newline). -/
theorem frag_exact {q : Part V} {es : List (Tok V)} (hp : q.f.preserve = true) (h : SFrag cfg co W q es) :
    ∃ (sc : EScope V) (ps : List (Node × List (Tok V))), fragSc cfg (q.f.resetC (partNs q)) q.sc q.body = .ok sc ∧ ps.map (·.1) = q.body ∧
      es = (if q.f.parentPre && leadNl cfg.preserveComments q.body then dropNl (ps.flatMap (·.2)) else ps.flatMap (·.2)) ∧
      ∀ p ∈ ps, SOne cfg co W (q.f.below (partNs q)) (partNs q) sc p.1 p.2 := by
  cases h with
  | mk _ sc es h1 h0 h2 =>
    obtain ⟨ps, h3, h4, h5⟩ := nodes_exact cfg co W (f := q.f.below (partNs q)) hp h2
    refine ⟨sc, ps, h1, h3, ?_, h5⟩
    simp only [hp, Bool.true_and]
    rw [h4]

end SvelteElements.Pkg01SourceText12
