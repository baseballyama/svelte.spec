/-
  Annex D.5 (SvelteStatic), work package 00-front-16: **the check of the `svelte-ignore` comments does not depend
  on positions** (notation.tests.whitespace-insignificant).

  `check-ignores` (`Pkg02Markup05.checkIgnores`) decides from the comments which warnings are suppressed, where
  `check-unified` takes the answers for the comments of the JavaScript from its input. It reads the source
  text between a comment of the JavaScript and the nodes of the JavaScript (`precedesB`), and through the check of the
  component without the data of its comments (`mute`). `ignores_same` and `ignores_insignificant` say that it
  gives the same diagnostics for two components that differ only in the white space of `_` and `__`.
-/
import SvelteStatic.Pkg00Front16
import SvelteStatic.Pkg02Markup05Check

set_option maxHeartbeats 0

namespace SvelteStatic.Pkg00Front16

open SvelteCore
open SvelteStatic.Pkg02Markup05 (JsComment JsFacts precedesB srcOf)

/-- `Pkg02Markup05.checkIgnores` with the diagnostics of the rules and the answer to "does this comment
    precede this node" as parameters (sec-svelte-ignore-scope, sec-svelte-ignore-evaluation). -/
def ignoreW (raw : List Unified.UDiag) (P : JsComment → Span → Bool) (u : Unified.UInput) (js : JsFacts)
    (c : Component) : List Unified.UDiag :=
  (raw ++ (Pkg02Markup05.bidiDiags (Pkg02Markup05.stOf u) js c ++
      ((Pkg02Markup05.wordCtx u c).checkIgnoreWords.map Unified.UDiag.ofX ++
        (js.comments.filter (fun k => isIgnoreComment k.data && js.targets.any (P k))).flatMap
          (fun k => ((Pkg02Markup05.wordCtx u c).wordDiags k.data k.span).map Unified.UDiag.ofX))).filter
      (fun d => !u.filtered.contains d.code.name)).filter fun d =>
    d.severity == .error || Pkg02Markup05.parseCode d.code ||
      !(Pkg02Markup05.nodeB (u.ctx c) (Pkg02Markup05.codeName d.code) d.span ||
        Pkg02Markup05.textB (u.ctx c) (Pkg02Markup05.codeName d.code) d.span ||
        Pkg02Markup05.scriptB (u.ctx c) (Pkg02Markup05.codeName d.code) d.span ||
        js.comments.any (fun k => Pkg02Markup05.namesB (u.ctx c).runes (Pkg02Markup05.codeName d.code) k.data &&
          js.targets.any (fun n => n.contains d.span && P k n)))

/-- **The function that `check-ignores` runs** reads the source text for these two parameters only. -/
theorem checkIgnores_eq (u : Unified.UInput) (js : JsFacts) (c : Component) : Pkg02Markup05.checkIgnores u js c =
    ignoreW (Pkg02Markup05.rulesRaw u c) (precedesB (srcOf c) js) u js c := rfl

theorem R.List.replicate {α' α : Type} {Rα : α' → α → Prop} (n' n : Nat) (hn : n' = n) (x' : α') (x : α)
    (hx : Rα x' x) : L2 Rα (List.replicate n' x') (List.replicate n x) := by
  subst hn
  induction n' with
  | zero => exact .nil
  | succ n ih => exact .cons hx ih

param SvelteStatic.Pkg00Front16.ignoreW
param SvelteStatic.Pkg02Markup05.mutedInput

/-! ## The component without the data of its comments -/

section
variable (σ : Mv)

mutual
/-- `muteNode` reads no position (sec-comments-syntax). -/
theorem mute_m : ∀ n, Pkg02Markup05.muteNode (A.SvelteCore.Node σ n) = A.SvelteCore.Node σ (Pkg02Markup05.muteNode n)
  | .element ⟨_, _, _, _, cs, _, _⟩ => by
    simp only [A.SvelteCore.Node, A.SvelteCore.Element, Pkg02Markup05.muteNode, Pkg02Markup05.muteElement, muteL_m cs]
  | .ifBlock ⟨bs, a, _⟩ => by
    simp only [A.SvelteCore.Node, A.SvelteCore.IfBlock, Pkg02Markup05.muteNode, Pkg02Markup05.muteIf, muteB_m bs, muteO_m a]
  | .eachBlock ⟨_, _, _, _, b, f, _⟩ => by
    simp only [A.SvelteCore.Node, A.SvelteCore.EachBlock, Pkg02Markup05.muteNode, Pkg02Markup05.muteEach, muteL_m b, muteO_m f]
  | .awaitBlock ⟨_, p, t, c, _⟩ => by
    simp only [A.SvelteCore.Node, A.SvelteCore.AwaitBlock, Pkg02Markup05.muteNode, Pkg02Markup05.muteAwait, muteO_m p,
      muteC_m t, muteC_m c]
  | .keyBlock ⟨_, b, _⟩ => by
    simp only [A.SvelteCore.Node, A.SvelteCore.KeyBlock, Pkg02Markup05.muteNode, Pkg02Markup05.muteKey, muteL_m b]
  | .snippetBlock ⟨_, _, _, b, _⟩ => by
    simp only [A.SvelteCore.Node, A.SvelteCore.SnippetBlock, Pkg02Markup05.muteNode, Pkg02Markup05.muteSnippet, muteL_m b]
  | .comment _ => by simp only [A.SvelteCore.Node, Pkg02Markup05.muteNode, A.SvelteCore.Comment]
  | .htmlTag _ | .renderTag _ | .text _ | .expressionTag _ | .constTag _ | .debugTag _ | .declarationTag _ => by
    simp only [A.SvelteCore.Node, Pkg02Markup05.muteNode]
theorem muteL_m : ∀ ns, Pkg02Markup05.muteNodes (AL.SvelteCore.Node σ ns) = AL.SvelteCore.Node σ (Pkg02Markup05.muteNodes ns)
  | [] => by simp only [AL.SvelteCore.Node, Pkg02Markup05.muteNodes]
  | n :: ns => by simp only [AL.SvelteCore.Node, Pkg02Markup05.muteNodes, mute_m n, muteL_m ns]
theorem muteO_m : ∀ o, Pkg02Markup05.muteOpt (AOL.SvelteCore.Node σ o) = AOL.SvelteCore.Node σ (Pkg02Markup05.muteOpt o)
  | none => by simp only [AOL.SvelteCore.Node, Pkg02Markup05.muteOpt]
  | some ns => by simp only [AOL.SvelteCore.Node, Pkg02Markup05.muteOpt, muteL_m ns]
theorem muteC_m : ∀ o, Pkg02Markup05.muteClause (AO.SvelteCore.AwaitClause σ o) =
    AO.SvelteCore.AwaitClause σ (Pkg02Markup05.muteClause o)
  | none => by simp only [AO.SvelteCore.AwaitClause, Pkg02Markup05.muteClause]
  | some ⟨_, b, _, _⟩ => by
    simp only [AO.SvelteCore.AwaitClause, A.SvelteCore.AwaitClause, Pkg02Markup05.muteClause, muteL_m b]
theorem muteB_m : ∀ o, Pkg02Markup05.muteBranches (AL.SvelteCore.IfBranch σ o) =
    AL.SvelteCore.IfBranch σ (Pkg02Markup05.muteBranches o)
  | [] => by simp only [AL.SvelteCore.IfBranch, Pkg02Markup05.muteBranches]
  | ⟨_, b, _⟩ :: bs => by
    simp only [AL.SvelteCore.IfBranch, A.SvelteCore.IfBranch, Pkg02Markup05.muteBranches, Pkg02Markup05.muteBranch,
      muteL_m b, muteB_m bs]
end
end

theorem mute_span (n : Node) : nodeSpan (Pkg02Markup05.muteNode n) = nodeSpan n := by
  cases n with
  | element b | ifBlock b | eachBlock b | awaitBlock b | keyBlock b | snippetBlock b => cases b; rfl
  | _ => rfl

/-- The fragments of a node without the data of its comments. -/
theorem child_mute (n : Node) : XCtx.childFragments (Pkg02Markup05.muteNode n) =
    (XCtx.childFragments n).map Pkg02Markup05.muteNodes := by
  cases n with
  | element e => cases e; rfl
  | ifBlock b =>
    obtain ⟨bs, a, _⟩ := b
    have : (fun b : IfBranch => (Pkg02Markup05.muteBranch b).body) = fun b => Pkg02Markup05.muteNodes b.body := by
      funext b; cases b; rfl
    cases a <;> simp [Pkg02Markup05.muteNode, Pkg02Markup05.muteIf, XCtx.childFragments, Pkg02Markup05.muteBranches_eq,
      Pkg02Markup05.muteOpt, this, Function.comp_def]
  | eachBlock b => obtain ⟨_, _, _, _, _, f, _⟩ := b; cases f <;> rfl
  | awaitBlock b =>
    obtain ⟨_, p, t, c, _⟩ := b
    cases p <;> rcases t with _ | ⟨_, _, _, _⟩ <;> rcases c with _ | ⟨_, _, _, _⟩ <;> rfl
  | keyBlock b => cases b; rfl
  | snippetBlock b => cases b; rfl
  | _ => rfl

theorem inside_mute {x : Node} {ms : List Node} (h : Inside x ms) :
    ∀ ns, ms = Pkg02Markup05.muteNodes ns → ∃ y, x = Pkg02Markup05.muteNode y ∧ Inside y ns := by
  induction h with
  | here h =>
    rintro ns rfl
    rw [Pkg02Markup05.muteNodes_eq] at h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact ⟨y, rfl, .here hy⟩
  | deep h1 h2 _ ih =>
    rintro ns rfl
    rw [Pkg02Markup05.muteNodes_eq] at h1
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1
    rw [child_mute] at h2
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h2
    obtain ⟨y, rfl, hy⟩ := ih f rfl
    exact ⟨y, rfl, .deep hz hf hy⟩

/-- **A component without the data of its comments** has the moves of the component (sec-comments-syntax). -/
theorem mute_placed {σ : Mv} {f : Span → String} {c₁ c : Component} (h : Placed σ f c₁ c) :
    Placed σ f (Pkg02Markup05.mute c₁) (Pkg02Markup05.mute c) := by
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6⟩, hc⟩ := h
  refine ⟨⟨h0, h1, h2, h3, h4, ?_, ?_⟩, ?_⟩
  · have e := L2.toMap (fun _ _ h => h) h5
    show L2 _ (Pkg02Markup05.muteNodes c₁.fragment) (Pkg02Markup05.muteNodes c.fragment)
    rw [e, ← AL.SvelteCore.Node_map, muteL_m, AL.SvelteCore.Node_map]
    exact L2.ofMap (f := A.SvelteCore.Node σ) (fun _ => rfl) _
  · intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · rw [show (Pkg02Markup05.mute c).fragment = Pkg02Markup05.muteNodes c.fragment from rfl,
        Pkg02Markup05.muteNodes_eq] at hn
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
      rw [mute_span]
      exact h6 m (List.mem_append_left _ hm)
    · exact h6 n (List.mem_append_right _ hn)
  · intro e he hi
    obtain ⟨y, hy, hin⟩ := inside_mute he _ rfl
    cases y with
    | element e₀ =>
      obtain ⟨_, _, _, _, _, _, _⟩ := e₀
      simp only [Pkg02Markup05.muteNode, Pkg02Markup05.muteElement, Node.element.injEq] at hy
      subst hy
      have := hc _ hin hi
      exact this
    | _ => cases hy

/-! ## The check with the svelte-ignore comments -/

/-- The early error of white space after `{` in the check of `Pkg02Markup05.rulesRaw`, which is that of
    `static_same` for the component without the data of its comments (sec-blocks-syntax). -/
def MutedBrace (u : Unified.UInput) (c : Component) : Prop := BraceError (Pkg02Markup05.mutedInput u) (Pkg02Markup05.mute c)

/-- Only the answers for the comments and the nodes of the JavaScript count (sec-svelte-ignore-scope). -/
theorem ignoreW_congr (raw : List Unified.UDiag) {P Q : JsComment → Span → Bool} (u : Unified.UInput) (js : JsFacts)
    (c : Component) (h : ∀ k ∈ js.comments, ∀ n ∈ js.targets, P k n = Q k n) :
    ignoreW raw P u js c = ignoreW raw Q u js c := by
  have anyCongr : ∀ {α : Type} {l : List α} {f g : α → Bool}, (∀ x ∈ l, f x = g x) → l.any f = l.any g := by
    intro α l f g hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.any_cons, List.any_cons, hl a (.head _), ih fun x hx => hl x (.tail _ hx)]
  have e1 : js.comments.filter (fun k => isIgnoreComment k.data && js.targets.any (P k)) =
      js.comments.filter (fun k => isIgnoreComment k.data && js.targets.any (Q k)) :=
    List.filter_congr fun k hk => by rw [anyCongr fun n hn => h k hk n hn]
  have e2 : ∀ d : Unified.UDiag, js.comments.any (fun k =>
        Pkg02Markup05.namesB (u.ctx c).runes (Pkg02Markup05.codeName d.code) k.data &&
          js.targets.any (fun n => n.contains d.span && P k n)) =
      js.comments.any (fun k => Pkg02Markup05.namesB (u.ctx c).runes (Pkg02Markup05.codeName d.code) k.data &&
          js.targets.any (fun n => n.contains d.span && Q k n)) := fun d =>
    anyCongr fun k hk => by rw [anyCongr (l := js.targets) fun n hn => by rw [h k hk n hn]]
  unfold ignoreW
  simp only [e1, e2]

/-- **The more exact check of the warnings is the same too** (`check-ignores`, sec-svelte-ignore,
    sec-text-warnings, notation.tests.whitespace-insignificant): the `svelte-ignore` comments of the template and
    of the JavaScript suppress the same warnings, and the warnings for the words of these comments and for
    bidirectional control characters are the same, in the same order and at corresponding places. `js` has the
    comments, nodes and literals of the JavaScript; a comment precedes the same nodes in both texts, since the text
    of the JavaScript is the same. -/
theorem ignores_same {σ₁ σ₂ : Mv} {f : Span → String} {u₁ u₂ u : Unified.UInput} {c₁ c₂ c : Component} {js : JsFacts}
    (hu₁ : S.SvelteStatic.Unified.UInput σ₁ u₁ u) (hu₂ : S.SvelteStatic.Unified.UInput σ₂ u₂ u)
    (hc₁ : Placed σ₁ f c₁ c) (hc₂ : Placed σ₂ f c₂ c)
    (hp : ∀ k ∈ js.comments, ∀ n ∈ js.targets,
      precedesB (srcOf c₁) (A.SvelteStatic.Pkg02Markup05.JsFacts σ₁ js) (A.SvelteStatic.Pkg02Markup05.JsComment σ₁ k)
          (A.SvelteCore.Span σ₁ n) =
        precedesB (srcOf c₂) (A.SvelteStatic.Pkg02Markup05.JsFacts σ₂ js) (A.SvelteStatic.Pkg02Markup05.JsComment σ₂ k)
          (A.SvelteCore.Span σ₂ n))
    (h1 : ClassApart ((Pkg02Markup05.mutedInput u).ctx (Pkg02Markup05.mute c)))
    (h2 : ClassApart (lateCtx (Pkg02Markup05.mutedInput u) (Pkg02Markup05.mute c)))
    (n₁ : ¬ MutedBrace u₁ c₁) (n₂ : ¬ MutedBrace u₂ c₂) :
    ∃ ds : List Unified.UDiag,
      Pkg02Markup05.checkIgnores u₁ (A.SvelteStatic.Pkg02Markup05.JsFacts σ₁ js) c₁ = ds.map (A.SvelteStatic.Unified.UDiag σ₁) ∧
      Pkg02Markup05.checkIgnores u₂ (A.SvelteStatic.Pkg02Markup05.JsFacts σ₂ js) c₂ = ds.map (A.SvelteStatic.Unified.UDiag σ₂) := by
  obtain ⟨ds, e₁, e₂⟩ := static_same (R.SvelteStatic.Pkg02Markup05.mutedInput σ₁ _ _ hu₁)
    (R.SvelteStatic.Pkg02Markup05.mutedInput σ₂ _ _ hu₂) (mute_placed hc₁) (mute_placed hc₂) h1 h2 n₁ n₂
  have side : ∀ {σ : Mv} {u' : Unified.UInput} {c' : Component} (P : JsComment → Span → Bool),
      S.SvelteStatic.Unified.UInput σ u' u → S.SvelteCore.Component σ c' c →
      _root_.SvelteStatic.unifiedLate (Pkg02Markup05.mutedInput u') (Pkg02Markup05.mute c') =
        ds.map (A.SvelteStatic.Unified.UDiag σ) →
      (∀ k ∈ js.comments, ∀ n ∈ js.targets, precedesB (srcOf c') (A.SvelteStatic.Pkg02Markup05.JsFacts σ js)
        (A.SvelteStatic.Pkg02Markup05.JsComment σ k) (A.SvelteCore.Span σ n) = P k n) →
      Pkg02Markup05.checkIgnores u' (A.SvelteStatic.Pkg02Markup05.JsFacts σ js) c' =
        (ignoreW (ds.filter (fun d => !Pkg02Markup05.ownCode d.code)) P u js c).map (A.SvelteStatic.Unified.UDiag σ) := by
    intro σ u' c' P hu hc e hP
    have hr : Pkg02Markup05.rulesRaw u' c' =
        (ds.filter (fun d => !Pkg02Markup05.ownCode d.code)).map (A.SvelteStatic.Unified.UDiag σ) := by
      unfold Pkg02Markup05.rulesRaw
      rw [e, List.filter_map]; rfl
    rw [checkIgnores_eq, hr, ignoreW_congr _ u js c fun k hk n hn => (hP k hk n hn).symm]
    refine L2.toMap (fun _ _ h => h) (R.SvelteStatic.Pkg00Front16.ignoreW σ _ _
      (L2.ofMap (f := A.SvelteStatic.Unified.UDiag σ) (fun _ => rfl) _) _ _ ?_ u' u hu _ js rfl c' c hc)
    intro k' k hk n' n hn
    subst hk; subst hn; rfl
  exact ⟨_, side _ hu₁ hc₁.moved e₁ (fun k hk n hn => rfl),
    side _ hu₂ hc₂.moved e₂ (fun k hk n hn => (hp k hk n hn).symm)⟩

/-- **A component with white space where the early error forbids it is rejected by this check too**
    (`block_unexpected_character`, sec-blocks-syntax): no `svelte-ignore` comment suppresses an error. -/
theorem ignores_rejected {u : Unified.UInput} {c : Component} (js : JsFacts) (h : MutedBrace u c) :
    ∃ sp, (⟨.base .block_unexpected_character, sp⟩ : Unified.UDiag) ∈ Pkg02Markup05.checkIgnores u js c := by
  obtain ⟨sp, h⟩ := rejected_of_braceError h
  refine ⟨sp, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_filter.mpr ⟨h, by show (!Pkg02Markup05.ownCode (.base .block_unexpected_character)) = true; decide⟩), ?_⟩⟩
  have : (⟨.base .block_unexpected_character, sp⟩ : Unified.UDiag).severity = .error := rfl
  simp [Pkg02Markup05.keptB, this]

/-- `ignores_same` and `ignores_rejected` for two source texts that differ only in the white space of `_` and `__`
    (notation.tests.whitespace-insignificant). -/
theorem ignores_insignificant {t₁ t₂ : Text} (h : Answers t₁ t₂) (hs : SvelteSyntax.Pkg00Front03.SameUpToWs t₁.S t₁.X t₂.S t₂.X)
    (hts : SvelteSyntax.Pkg00Front03.isTs t₁.S.toList = SvelteSyntax.Pkg00Front03.isTs t₂.S.toList) :
    ∃ c₁ c₂, t₁.component? = some c₁ ∧ t₂.component? = some c₂ ∧
      ∃ (σ₁ σ₂ : Mv) (c : Component), S.SvelteCore.Component σ₁ c₁ c ∧ S.SvelteCore.Component σ₂ c₂ c ∧
        ∀ u₁ u₂ u js, S.SvelteStatic.Unified.UInput σ₁ u₁ u → S.SvelteStatic.Unified.UInput σ₂ u₂ u →
          (∀ k ∈ js.comments, ∀ n ∈ js.targets,
            precedesB (srcOf c₁) (A.SvelteStatic.Pkg02Markup05.JsFacts σ₁ js)
                (A.SvelteStatic.Pkg02Markup05.JsComment σ₁ k) (A.SvelteCore.Span σ₁ n) =
              precedesB (srcOf c₂) (A.SvelteStatic.Pkg02Markup05.JsFacts σ₂ js)
                (A.SvelteStatic.Pkg02Markup05.JsComment σ₂ k) (A.SvelteCore.Span σ₂ n)) →
          ClassApart ((Pkg02Markup05.mutedInput u).ctx (Pkg02Markup05.mute c)) →
          ClassApart (lateCtx (Pkg02Markup05.mutedInput u) (Pkg02Markup05.mute c)) →
          (¬ MutedBrace u₁ c₁ → ¬ MutedBrace u₂ c₂ →
            (Pkg02Markup05.checkIgnores u₁ (A.SvelteStatic.Pkg02Markup05.JsFacts σ₁ js) c₁).map (·.code.name) =
              (Pkg02Markup05.checkIgnores u₂ (A.SvelteStatic.Pkg02Markup05.JsFacts σ₂ js) c₂).map (·.code.name)) ∧
          (MutedBrace u₁ c₁ → "block_unexpected_character" ∈
            (Pkg02Markup05.checkIgnores u₁ (A.SvelteStatic.Pkg02Markup05.JsFacts σ₁ js) c₁).map (·.code.name)) ∧
          (MutedBrace u₂ c₂ → "block_unexpected_character" ∈
            (Pkg02Markup05.checkIgnores u₂ (A.SvelteStatic.Pkg02Markup05.JsFacts σ₂ js) c₂).map (·.code.name)) := by
  obtain ⟨c₁, c₂, k₁, k₂, -⟩ := whitespace_insignificant h hs hts
  obtain ⟨σ₁, σ₂, f, c, hc₁, hc₂⟩ := placed_of (h.env hts) hs k₁ k₂
  refine ⟨c₁, c₂, k₁, k₂, σ₁, σ₂, c, hc₁.moved, hc₂.moved, ?_⟩
  intro u₁ u₂ u js hu₁ hu₂ hp a₁ a₂
  have rejected : ∀ {u : Unified.UInput} {c : Component} (js : JsFacts), MutedBrace u c →
      "block_unexpected_character" ∈ (Pkg02Markup05.checkIgnores u js c).map (·.code.name) := by
    intro u c js hb
    obtain ⟨sp, hsp⟩ := ignores_rejected js hb
    exact List.mem_map.mpr ⟨_, hsp, rfl⟩
  refine ⟨fun n₁ n₂ => ?_, rejected _, rejected _⟩
  obtain ⟨ds, h1, h2⟩ := ignores_same hu₁ hu₂ hc₁ hc₂ hp a₁ a₂ n₁ n₂
  rw [h1, h2, List.map_map, List.map_map]
  rfl

/-! ## An example -/

/-- One space put before the third code point of a text (sec-white-space-syntax). -/
def oneSpace : Mv where
  st p := if p < 2 then p else p + 1
  en p := if p ≤ 2 then p else p + 1
  en_le p := by split <;> split <;> omega
  en_succ p := by split <;> split <;> omega
  zero := rfl

/-- The JavaScript of `<p>{/*c*/ a}</p>`: a comment and the expression after it. -/
def oneComment : JsFacts := { comments := [⟨"c", ⟨4, 9⟩⟩], nodes := [⟨10, 11⟩] }

/-- **The hypothesis of `ignores_same` on the comments holds with a comment**, which precedes the expression in both
    texts: `<p>{/*c*/ a}</p>` and `<p >{/*c*/ a}</p>` (sec-svelte-ignore-evaluation). -/
theorem example_precedes : ∀ k ∈ oneComment.comments, ∀ n ∈ oneComment.targets,
    precedesB "<p>{/*c*/ a}</p>".toList.toArray oneComment k n = true ∧
      precedesB "<p >{/*c*/ a}</p>".toList.toArray (A.SvelteStatic.Pkg02Markup05.JsFacts oneSpace oneComment)
        (A.SvelteStatic.Pkg02Markup05.JsComment oneSpace k) (A.SvelteCore.Span oneSpace n) = true := by
  decide +kernel

end SvelteStatic.Pkg00Front16
