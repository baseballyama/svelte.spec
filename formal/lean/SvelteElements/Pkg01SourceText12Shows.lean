/-
  Annex D.12 (SvelteElements), package "01-source-text-12": what a component shows, node by node of its
  source (options.preserve-comments, options.preserve-whitespace, options.namespace).

  `SFrag`, `SNodes`, `SOne`, `SParts` relate a fragment **as it is written** to what it shows, as a list of
  tokens: one for each character of a text, one for each comment, and one for the start and the end of an
  element. The relation does not mention white space processing, templates, positions or markers:

  * a comment gives a comment with its data when comments are preserved, and nothing otherwise;
  * when white space is preserved, a text gives exactly its characters; the only exception is the line feed
    at the start of a `pre` or `textarea` element (markup.whitespace.pre-newline). When it is not
    preserved, the relation says nothing about the characters (`free`): they are the subject of
    sec-whitespace;
  * nodes that do not render in place, `<svelte:options>` among them, give nothing;
  * a `svelte:element` without an enclosing regular element is created in the resolved namespace of its own
    component (`optNs`), which is `n` for every component when `W.ns = some n`.

  `render_shows`: what the evaluation gives satisfies the relation.
-/
import SvelteElements.Pkg01SourceText12Fragments

namespace SvelteElements.Pkg01SourceText12

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt SvelteRender.Rows
open SvelteElements.Pkg22CustomRenderers03
open SvelteSSR (Str DNode)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## Tokens -/

/-- A token of what is shown. -/
inductive Tok (V : Type) where
  | ch (c : Char)
  | comment (d : Str)
  | open_ (name : String) (items : List (String × V))
  | close

variable {V : Type}

/-- The tokens of a String. -/
def chs (s : Str) : List (Tok V) := s.map .ch

mutual
/-- The tokens of a tree: markers give none. -/
def toksT {P : Type} : T V P → List (Tok V)
  | .text _ _ s => chs s.toList
  | .comment _ _ m d => if m then [] else [.comment d.toList]
  | .elem _ _ q items kids => .open_ q items :: (toksL kids ++ [.close])
/-- `toksT` for a list. -/
def toksL {P : Type} : List (T V P) → List (Tok V)
  | [] => []
  | t :: ts => toksT t ++ toksL ts
end

theorem toksL_append {P : Type} (a b : List (T V P)) : toksL (a ++ b) = toksL a ++ toksL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [toksL, ih]

theorem toksL_pre {P : Type} (k : KS V) (a : List (T V P)) : toksL (a.map (T.pre k)) = toksL a := by
  induction a with
  | nil => rfl
  | cons t a ih =>
    have : toksT (T.pre k t) = toksT t := by cases t <;> rfl
    simp [toksL, ih, this]

/-! ## The relation -/

variable (cfg : Cfg V) (co : CompileRun)

/-- Whether step 1 of CleanFragmentNodes keeps a node. -/
def kept (pc : Bool) (n : Node) : Bool := match proj n with
  | .comment => pc
  | .hidden => false
  | _ => true

/-- Whether the first node of a fragment that renders is a text that starts with a line feed. -/
def leadNl (pc : Bool) (ns : List Node) : Bool := match ns.filter (kept pc) with
  | .text t :: _ => startsNl t.data.toList
  | _ => false

/-- The tokens without the line feed at the start (LF or CR LF). -/
def dropNl : List (Tok V) → List (Tok V)
  | .ch '\n' :: r => r
  | .ch '\r' :: .ch '\n' :: r => r
  | s => s

/-- What is known of the resolved options of every component of a run: their namespace when `ns` is given,
    and that they preserve white space when `pw` is true. -/
structure Known where
  ns : Option Ns := none
  pw : Bool := false

variable (W : Known)

mutual
/-- **What a fragment shows**: what its nodes show in the scope of the fragment, without the line feed at the
    start of a `pre` or `textarea` element. -/
inductive SFrag : Part V → List (Tok V) → Prop where
  | mk (q : Part V) (sc : EScope V) (es : List (Tok V)) :
      fragSc cfg (q.f.resetC (partNs q)) q.sc q.body = .ok sc →
      (W.pw = true → q.f.preserve = true) → SNodes (q.f.below (partNs q)) (partNs q) sc q.body es →
      SFrag q (if q.f.preserve && (q.f.parentPre && leadNl cfg.preserveComments q.body) then dropNl es else es)
/-- What a list of nodes shows: what each node shows, in order. Where white space is not preserved,
    characters are free. -/
inductive SNodes : FCtx → Ns → EScope V → List Node → List (Tok V) → Prop where
  | nil (f : FCtx) (fns : Ns) (sc : EScope V) : SNodes f fns sc [] []
  | cons (f : FCtx) (fns : Ns) (sc : EScope V) (n : Node) (ns : List Node) (a b : List (Tok V)) :
      SOne f fns sc n a → SNodes f fns sc ns b → SNodes f fns sc (n :: ns) (a ++ b)
  | free (f : FCtx) (fns : Ns) (sc : EScope V) (ns : List Node) (c : Char) (es : List (Tok V)) :
      f.preserve = false → SNodes f fns sc ns es → SNodes f fns sc ns (.ch c :: es)
/-- What one node shows. -/
inductive SOne : FCtx → Ns → EScope V → Node → List (Tok V) → Prop where
  | text (f : FCtx) (fns : Ns) (sc : EScope V) (t : Text) :
      SOne f fns sc (.text t) (if f.preserve then chs t.data.toList else [])
  | expr (f : FCtx) (fns : Ns) (sc : EScope V) (t : ExpressionTag) (v : V) (s : String) :
      cfg.C.eval (vals sc) t.expr = .ok v → cfg.C.text v = .ok s →
      SOne f fns sc (.expressionTag t) (chs s.toList)
  | comment (f : FCtx) (fns : Ns) (sc : EScope V) (c : Comment) :
      SOne f fns sc (.comment c) (if cfg.preserveComments then [.comment c.data.toList] else [])
  | hidden (f : FCtx) (fns : Ns) (sc : EScope V) (n : Node) : proj n = .hidden → SOne f fns sc n []
  | html (f : FCtx) (fns : Ns) (sc : EScope V) (t : HtmlTag) (v : V) (s : String) :
      cfg.C.eval (vals sc) t.expr = .ok v → cfg.C.text v = .ok s →
      SOne f fns sc (.htmlTag t) [.open_ (rawName fns) [("html", cfg.C.ofString s)], .close]
  | elem (f : FCtx) (fns : Ns) (sc : EScope V) (e : Element) (items : List (String × V)) (a : List (Tok V)) :
      e.form = .regular → itemsOf cfg (regNs f fns e) sc e.attributes = .ok items →
      SFrag (kidPart f fns sc e) a →
      SOne f fns sc (.element e) (.open_ (qn (regNs f fns e) e.name.toList) items :: (a ++ [.close]))
  | dyn (f : FCtx) (fns : Ns) (sc : EScope V) (e : Element) (v : V) (t : String) (items : List (String × V))
      (a : List (Tok V)) : e.form = .special .element → dynTag cfg sc e.attributes = .ok v →
      cfg.C.truthy v = true → cfg.C.string? v = some t →
      (f.encl = false → f.seNs = f.optNs) → (∀ n, W.ns = some n → f.optNs = n) →
      itemsOf cfg f.seNs sc (e.attributes.filter notThis) = .ok items →
      SFrag ⟨.br 0, f.resetC f.seNs, .fixed f.seNs, sc, e.children⟩ a →
      SOne f fns sc (.element e) (.open_ (qn f.seNs t.toList) items :: (a ++ [.close]))
  | dynNone (f : FCtx) (fns : Ns) (sc : EScope V) (e : Element) (v : V) : e.form = .special .element →
      dynTag cfg sc e.attributes = .ok v → cfg.C.truthy v = false → SOne f fns sc (.element e) []
  | parts (f : FCtx) (fns : Ns) (sc : EScope V) (n : Node) (ps : List (Part V)) (a : List (Tok V)) :
      isBlk n = true → planO cfg co f fns sc n = .ok ps → SParts ps a → SOne f fns sc n a
/-- What the parts of a block show, in order. -/
inductive SParts : List (Part V) → List (Tok V) → Prop where
  | nil : SParts [] []
  | cons (q : Part V) (qs : List (Part V)) (a b : List (Tok V)) : SFrag q a → SParts qs b →
      SParts (q :: qs) (a ++ b)
end

/-! ## Nodes that show nothing can be put back or left out -/

theorem free_chs {f : FCtx} (hp : f.preserve = false) {fns : Ns} {sc : EScope V} {ns : List Node}
    {es : List (Tok V)} (h : SNodes cfg co W f fns sc ns es) : ∀ s : Str, SNodes cfg co W f fns sc ns (chs s ++ es)
  | [] => h
  | _ :: s => .free _ _ _ _ _ _ hp (free_chs hp h s)

/-- A node that shows nothing. -/
def Quiet (f : FCtx) (n : Node) : Prop :=
  proj n = .hidden ∨ (proj n = .comment ∧ cfg.preserveComments = false) ∨
    (isTextN n = true ∧ f.preserve = false)

theorem quiet_one {f : FCtx} {fns : Ns} {sc : EScope V} {n : Node} (h : Quiet cfg f n) :
    SOne cfg co W f fns sc n [] := by
  rcases h with h | ⟨h, hc⟩ | ⟨h, hp⟩
  · exact .hidden _ _ _ _ h
  · cases n <;> first
      | (rename_i c; simpa [hc] using SOne.comment (cfg := cfg) (co := co) (W := W) f fns sc c)
      | (simp only [proj] at h; first | cases h | (split at h <;> cases h))
  · cases n <;> first
      | (rename_i t; simpa [hp] using SOne.text (cfg := cfg) (co := co) (W := W) f fns sc t)
      | cases h

theorem quiet_pre {f : FCtx} {fns : Ns} {sc : EScope V} {ns : List Node} {es : List (Tok V)}
    (h : SNodes cfg co W f fns sc ns es) : ∀ pre : List Node, (∀ n ∈ pre, Quiet cfg f n) →
      SNodes cfg co W f fns sc (pre ++ ns) es
  | [], _ => h
  | n :: pre, hq => .cons _ _ _ n _ [] _ (quiet_one cfg co W (hq n List.mem_cons_self))
      (quiet_pre h pre fun m hm => hq m (List.mem_cons_of_mem _ hm))

/-- Quiet nodes can be put back. -/
theorem put_back (q : Node → Bool) {f : FCtx} (hq : ∀ n, q n = false → Quiet cfg f n) :
    ∀ {fns : Ns} {sc : EScope V} {l : List Node} {es : List (Tok V)}, SNodes cfg co W f fns sc l es →
      ∀ ns : List Node, ns.filter q = l → SNodes cfg co W f fns sc ns es
  | _, _, _, _, .nil _ _ _, ns, h => by
    have := quiet_pre cfg co W (.nil f ‹Ns› ‹EScope V›) ns fun n hn => hq n (by
      have := List.filter_eq_nil_iff.mp h n hn; simpa using this)
    simpa using this
  | _, _, _, _, .cons _ _ _ n l a b h1 h2, ns, h => by
    obtain ⟨pre, post, rfl, hpre, _, hpost⟩ := List.filter_eq_cons_iff.mp h
    exact quiet_pre cfg co W (.cons _ _ _ _ _ _ _ h1 (put_back q hq h2 post hpost)) pre
      fun m hm => hq m (by simpa using hpre m hm)
  | _, _, _, _, .free _ _ _ _ c es hp h1, ns, h => .free _ _ _ _ _ _ hp (put_back q hq h1 ns h)

/-- Where white space is not preserved, texts can be left out. -/
theorem no_texts {f : FCtx} (hp : f.preserve = false) :
    ∀ {fns : Ns} {sc : EScope V} {l : List Node} {es : List (Tok V)}, SNodes cfg co W f fns sc l es →
      SNodes cfg co W f fns sc (l.filter fun n => !isTextN n) es
  | _, _, _, _, .nil _ _ _ => .nil _ _ _
  | _, _, _, _, .cons _ _ _ n l a b h1 h2 => by
    have h3 := no_texts hp h2
    cases ht : isTextN n with
    | false => simp only [List.filter_cons, ht]; exact .cons _ _ _ _ _ _ _ h1 h3
    | true =>
      cases n <;> cases ht
      rename_i t
      have ha : a = [] := by
        cases h1 with
        | text => simp [hp]
        | hidden _ _ _ _ h => cases h
        | parts _ _ _ _ _ _ h => cases h
      subst ha
      simpa [List.filter_cons, isTextN] using h3
  | _, _, _, _, .free _ _ _ _ c es _ h1 => .free _ _ _ _ _ _ hp (no_texts hp h1)

theorem kept_quiet {f : FCtx} {n : Node} (h : kept cfg.preserveComments n = false) : Quiet cfg f n := by
  unfold kept at h
  split at h
  · rename_i hc; exact .inr (.inl ⟨hc, h⟩)
  · rename_i hh; exact .inl hh
  · cases h

theorem dropNl_text (s : Str) (h : startsNl s = true) (es : List (Tok V)) :
    dropNl (chs s ++ es) = chs (stripNl s) ++ es := by
  unfold startsNl at h
  split at h
  · rfl
  · rfl
  · cases h

/-- **From the nodes after white space processing to the nodes as they are written.** -/
theorem lift_clean {q : Part V} {sc : EScope V} {es : List (Tok V)}
    (h0 : W.pw = true → q.f.preserve = true)
    (h1 : fragSc cfg (q.f.resetC (partNs q)) q.sc q.body = .ok sc)
    (h2 : SNodes cfg co W (q.f.below (partNs q)) (partNs q) sc (partNodes cfg q) es) :
    SFrag cfg co W q es := by
  have hb : (q.f.below (partNs q)).preserve = q.f.preserve := rfl
  cases hp : q.f.preserve with
  | false =>
    have := SFrag.mk (cfg := cfg) (co := co) (W := W) q sc es h1 h0 (by
      have h3 := no_texts cfg co W (hb.trans hp) h2
      unfold partNodes cleanC at h3
      rw [cleanN_others] at h3
      unfold step1N at h3
      rw [List.filter_filter] at h3
      refine put_back cfg co W _ (fun n hn => ?_) h3 _ rfl
      simp only [Bool.and_eq_false_iff] at hn
      rcases hn with hn | hn
      · exact .inr (.inr ⟨by simpa using hn, hb.trans hp⟩)
      · exact kept_quiet cfg hn)
    simpa [hp] using this
  | true =>
    have hcl : partNodes cfg q = step7N { wctx q.f (partNs q) with preserveComments := cfg.preserveComments }
        (q.body.filter (kept cfg.preserveComments)) := by
      unfold partNodes cleanC cleanN
      rw [ite_eq_left (show (wctx q.f (partNs q)).preserved = true from hp)]
      rfl
    rw [hcl] at h2
    have back : ∀ es, SNodes cfg co W (q.f.below (partNs q)) (partNs q) sc (q.body.filter (kept cfg.preserveComments)) es →
        SFrag cfg co W q (if q.f.preserve && (q.f.parentPre && leadNl cfg.preserveComments q.body) then dropNl es else es) :=
      fun es h => .mk q sc es h1 h0 (put_back cfg co W _ (fun n hn => kept_quiet cfg hn) h _ rfl)
    cases hl : q.body.filter (kept cfg.preserveComments) with
    | nil =>
      rw [hl] at h2 back
      have := back es h2
      simpa [leadNl, hl] using this
    | cons n rest =>
      rw [hl] at h2 back
      by_cases ht : isTextN n = true
      · cases n <;> cases ht
        rename_i t
        simp only [step7N, proj] at h2
        cases hc : (q.f.parentPre && startsNl t.data.toList) with
        | false =>
          rw [ite_eq_right (by simpa [wctx] using hc)] at h2
          have := back es h2
          simp only [leadNl, hl, hc, Bool.and_false, Bool.false_eq_true, ite_false] at this
          exact this
        | true =>
          rw [ite_eq_left (show ((wctx q.f (partNs q)).parentPre && startsNl t.data.toList) = true from hc)] at h2
          have hs : startsNl t.data.toList = true := (Bool.and_eq_true_iff.mp hc).2
          have fin : ∀ b, SNodes cfg co W (q.f.below (partNs q)) (partNs q) sc rest b →
              es = chs (stripNl t.data.toList) ++ b → SFrag cfg co W q es := by
            intro b hb2 he
            have h4 : SNodes cfg co W (q.f.below (partNs q)) (partNs q) sc (.text t :: rest)
                (chs t.data.toList ++ b) := by
              have := SOne.text (cfg := cfg) (co := co) (W := W) (q.f.below (partNs q)) (partNs q) sc t
              rw [ite_eq_left (hb.trans hp)] at this
              exact .cons _ _ _ _ _ _ _ this hb2
            have := back _ h4
            simp only [leadNl, hl, hp, hc, Bool.true_and, ite_true] at this
            rw [dropNl_text _ hs, ← he] at this
            exact this
          split at h2
          · rename_i he0
            exact fin es h2 (by rw [he0]; rfl)
          · cases h2 with
            | free _ _ _ _ _ _ hp' => rw [hb, hp] at hp'; cases hp'
            | cons _ _ _ _ _ a b ha hb2 =>
              refine fin b hb2 ?_
              cases ha with
              | text => rw [ite_eq_left (hb.trans hp)]; simp
              | hidden _ _ _ _ h => cases h
              | parts _ _ _ _ _ _ h => cases h
      · have h7 : ∀ c : Markup.WCtx, step7N c (n :: rest) = n :: rest := by
          intro c
          have := proj_cases n
          rcases this with ⟨t, rfl⟩ | ⟨w, hw, hnt⟩
          · exact absurd rfl ht
          · simp only [step7N, hw]
        rw [h7] at h2
        have := back es h2
        have hn : leadNl cfg.preserveComments q.body = false := by
          unfold leadNl; rw [hl]; cases n <;> first | rfl | exact absurd rfl ht
        simpa [hn] using this

/-! ## The contexts and scopes of a run -/

/-- A context of a component whose resolved options are as known: outside regular elements the static
    namespace of a `svelte:element` is that of the option (sec-svelteelementnamespace). -/
def Good (f : FCtx) : Prop :=
  (f.encl = false → f.seNs = f.optNs) ∧ (∀ n, W.ns = some n → f.optNs = n) ∧ (W.pw = true → f.preserve = true)

/-- A binding whose snippets have good contexts. -/
inductive GB : EBind V → Prop where
  | val (v : V) : GB (.val v)
  | snip (sid : Nat) (ps : Option Js) (body : List Node) (group : List SnippetBlock) (f : FCtx)
      (clo : List (String × EBind V)) : Good W f → (∀ p ∈ clo, GB p.2) → GB (.snip sid ps body group f clo)

/-- A scope whose snippets have good contexts. -/
def GS (sc : EScope V) : Prop := ∀ p ∈ sc, GB W p.2

theorem good_below {f : FCtx} (h : Good W f) (fns : Ns) : Good W (f.below fns) := h
theorem good_reset {f : FCtx} (h : Good W f) (fns : Ns) : Good W (f.resetC fns) := ⟨fun _ => rfl, h.2⟩
theorem good_inside {f : FCtx} (h : Good W f) (name : String) (a b : Ns) : Good W (f.inside name a b) :=
  ⟨fun he => (by cases he), h.2.1, fun hp => (by simp [FCtx.inside, h.2.2 hp])⟩

theorem gs_append {a b : EScope V} (ha : GS W a) (hb : GS W b) : GS W (a ++ b) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact ha p h
  · exact hb p h

theorem gs_vb (bs : List (String × V)) : GS W (vb bs) := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact .val _

theorem gs_group {f : FCtx} (hf : Good W f) {clo : EScope V} (hc : GS W clo) (all gs : List SnippetBlock) :
    GS W (bindGroup f clo all gs) := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact .snip _ _ _ _ _ _ hf hc

theorem gs_const : ∀ (ns : List Node) (sc sc' : EScope V), GS W sc → constScope cfg sc ns = .ok sc' → GS W sc'
  | [], _, _, h, he => by cases E.pure_ok he; exact h
  | n :: ns, sc, sc', h, he => by
    cases n <;> first
      | exact gs_const ns sc sc' h he
      | (cases he; done)
      | (obtain ⟨v, _, he⟩ := E.bind_ok he
         obtain ⟨bs, _, he⟩ := E.bind_ok he
         exact gs_const ns _ sc' (gs_append W (gs_vb W _) h) he)

theorem gs_frag {f : FCtx} (hf : Good W f) {sc sc' : EScope V} (h : GS W sc) {ns : List Node}
    (he : fragSc cfg f sc ns = .ok sc') : GS W sc' := by
  obtain ⟨sc1, h1, he⟩ := E.bind_ok he
  cases E.pure_ok he
  have h2 := gs_const cfg W ns sc sc1 h h1
  exact gs_append W (gs_group W hf h2 _ _) h2

theorem gs_idx (ix : Option Ident) (i : Nat) : GS W (idxBind cfg ix i) := by
  intro p hp
  cases ix <;> simp only [idxBind, List.mem_singleton, List.not_mem_nil] at hp
  subst hp; exact .val _

theorem gs_each {sc : EScope V} (h : GS W sc) (b : EachBlock) : ∀ (xs : List V) (i : Nat) (scs : List (EScope V)),
    eachScopes cfg sc b xs i = .ok scs → ∀ s ∈ scs, GS W s
  | [], _, _, he => by cases E.pure_ok he; intro s hs; cases hs
  | x :: xs, i, scs, he => by
    obtain ⟨bs, _, he⟩ := E.bind_ok he
    obtain ⟨r, h2, he⟩ := E.bind_ok he
    cases E.pure_ok he
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact gs_append W (gs_append W (gs_vb W _) (gs_idx cfg W _ _)) h
    · exact gs_each h b xs (i + 1) r h2 s hs

theorem lookup_mem {α : Type} {k : String} : ∀ {l : List (String × α)} {a : α}, l.lookup k = some a →
    ∃ k', (k', a) ∈ l
  | [], _, h => by cases h
  | (k', b) :: l, a, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨k', List.mem_cons_self⟩
    · obtain ⟨k2, h2⟩ := lookup_mem h; exact ⟨k2, List.mem_cons_of_mem _ h2⟩

theorem gb_dflt {d : Option Js} {b : EBind V} (h : propDflt cfg d = .ok b) : GB W b := by
  cases d with
  | none => cases E.pure_ok h; exact .val _
  | some e => obtain ⟨v, _, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .val _

theorem gb_prop {vs : List (String × V)} {sn : EScope V} (hs : GS W sn) {n : String} {d : Option Js}
    {b : EBind V} (h : propBind cfg vs sn n d = .ok b) : GB W b := by
  unfold propBind at h
  split at h
  · split at h
    · exact gb_dflt cfg W h
    · cases E.pure_ok h; exact .val _
  · split at h
    · rename_i hl
      cases E.pure_ok h
      obtain ⟨k, hk⟩ := lookup_mem hl
      exact hs _ hk
    · exact gb_dflt cfg W h

theorem gs_comp {vs : List (String × V)} {sn : EScope V} (hs : GS W sn) :
    ∀ (ps : List (String × Option Js)) (sc : EScope V), compScope cfg vs sn ps = .ok sc → GS W sc
  | [], _, h => by cases E.pure_ok h; intro p hp; cases hp
  | (n, d) :: ps, sc, h => by
    obtain ⟨b, h1, h⟩ := E.bind_ok h
    obtain ⟨r, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact gb_prop cfg W hs h1
    · exact gs_comp hs ps r h2 p hp

theorem gs_snips {f : FCtx} (hf : Good W f) (fns : Ns) {sc : EScope V} (h : GS W sc) (e : Element) :
    GS W (compSnips f fns sc e) := by
  refine gs_append W (gs_group W (good_reset W hf fns) h _ _) ?_
  split
  · intro p hp; cases hp
  · intro p hp
    rw [List.mem_singleton] at hp; subst hp
    exact .snip _ _ _ _ _ _ (good_reset W hf fns) h

/-- The resolved options of a source are as known. -/
def SrcOK (src : List Node) : Prop :=
  (∀ n, W.ns = some n → (resolveRun co src).ns = n) ∧ (W.pw = true → (resolveRun co src).preserveWhitespace = true)

theorem good_root {src : List Node} (h : SrcOK co W src) : Good W (rootCtxCo co src) :=
  ⟨fun _ => rfl, h.1, h.2⟩

/-- A part with a good context and a good scope. -/
def GP (q : Part V) : Prop := Good W q.f ∧ GS W q.sc

/-- **The parts of a block have good contexts and scopes.** -/
theorem gp_plan (hw : ∀ p ∈ cfg.comps, SrcOK co W p.2.body) {f : FCtx} (hf : Good W f) {fns : Ns}
    {sc : EScope V} (hs : GS W sc) {nd : Node} {ps : List (Part V)}
    (h : planO cfg co f fns sc nd = .ok ps) : ∀ q ∈ ps, GP W q := by
  obtain ⟨ps0, h0, he0⟩ := E.bind_ok h
  clear h
  have h := h0
  have he := E.pure_ok he0
  clear h0 he0
  have one : ∀ (k : KS V) (par : PKind) (s : EScope V) (b : List Node), GS W s →
      ∀ q ∈ [(⟨k, f, par, s, b⟩ : Part V)], GP W q := by
    intro k par s b hs' q hq
    rw [List.mem_singleton] at hq; subst hq; exact ⟨hf, hs'⟩
  have clause : ∀ (i : Nat) (c : AwaitClause) (w : V) (l : List (Part V)),
      clausePart cfg f sc i c w = .ok l → ∀ q ∈ l, GP W q := by
    intro i c w l h
    obtain ⟨bs, _, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact one _ _ _ _ (gs_append W (gs_vb W _) hs)
  cases nd with
  | element e =>
    simp only [plan] at h
    split at h
    · rename_i hf'
      split at h
      · cases h
      · rename_i c hc
        obtain ⟨vs, _, h⟩ := E.bind_ok h
        obtain ⟨s, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [hf', show (ElementForm.component == ElementForm.component) = true from rfl, ite_true,
          List.map_cons, List.map_nil] at he
        subst he
        intro q hq
        rw [List.mem_singleton] at hq; subst hq
        obtain ⟨k, hk⟩ := lookup_mem hc
        exact ⟨good_root co W (hw _ hk), gs_comp cfg W (gs_snips W hf fns hs e) _ _ h2⟩
    · rename_i hf'
      cases E.pure_ok h
      simp only [hf'] at he
      subst he
      exact one _ _ _ _ hs
    · cases h
  | ifBlock b =>
    dsimp only at he; subst he
    obtain ⟨r, _, h⟩ := E.bind_ok h
    cases E.pure_ok h; exact one _ _ _ _ hs
  | keyBlock b =>
    dsimp only at he; subst he
    obtain ⟨r, _, h⟩ := E.bind_ok h
    cases E.pure_ok h; exact one _ _ _ _ hs
  | eachBlock b =>
    dsimp only at he; subst he
    simp only [plan] at h
    obtain ⟨v, _, h⟩ := E.bind_ok h
    obtain ⟨xs, _, h⟩ := E.bind_ok h
    split at h
    · cases E.pure_ok h; exact one _ _ _ _ hs
    · obtain ⟨scs, h1, h⟩ := E.bind_ok h
      obtain ⟨ks, _, h⟩ := E.bind_ok h
      split at h
      · cases h
      · cases E.pure_ok h
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact ⟨hf, gs_each cfg W hs b xs 0 scs h1 p.2 (List.of_mem_zip hp).2⟩
  | awaitBlock b =>
    dsimp only at he; subst he
    simp only [plan] at h
    obtain ⟨v, _, h⟩ := E.bind_ok h
    obtain ⟨st, _, h⟩ := E.bind_ok h
    split at h
    · cases E.pure_ok h; exact one _ _ _ _ hs
    · split at h
      · exact clause _ _ _ _ h
      · cases E.pure_ok h; intro q hq; cases hq
    · split at h
      · exact clause _ _ _ _ h
      · cases h
  | renderTag t =>
    dsimp only at he; subst he
    simp only [plan] at h
    split at h
    · cases h
    · split at h
      · rename_i sid ps' body group sf clo hl
        obtain ⟨k, hk⟩ := lookup_mem hl
        obtain ⟨vs, _, h⟩ := E.bind_ok h
        obtain ⟨bs, _, h⟩ := E.bind_ok h
        cases E.pure_ok h
        intro q hq
        rw [List.mem_singleton] at hq; subst hq
        have hb := hs _ hk
        cases hb with
        | snip _ _ _ _ _ _ h1 h2 =>
          exact ⟨h1, gs_append W (gs_vb W _) (gs_append W (gs_group W h1 h2 _ _) h2)⟩
      · split at h
        · cases E.pure_ok h; intro q hq; cases hq
        · cases h
      · cases h
  | _ => cases h

end SvelteElements.Pkg01SourceText12
