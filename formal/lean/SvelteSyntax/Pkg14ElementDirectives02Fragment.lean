/-
  Annex D.4 (SvelteSyntax), work package 14-element-directives-02: `{@attach` where a node of a
  fragment is read (attach.fragment), on every source text and in every open construct.

  `Pkg09ControlFlow01Open.lean` defines where a node is read: `Open S X D t κ` says that the text up
  to `t` is read as a component whose innermost open construct is of the kind `κ`, and that the next
  item of its content is read at `t`. There no production of a node matches `{@attach`, and the
  literals of the special tags fail one code point after `@` (`node_attach`).
-/
import SvelteSyntax.Pkg14ElementDirectives02Code

namespace SvelteSyntax.Pkg14ElementDirectives02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {k t u : Nat} {fs stk : Stk} {ex : Expected}
  {Γ : Env} {L : Level} {j₀ : Nat} {κ : Kind}

local notation "𝒫" => StopAt S X D (u + 1) fun fs ex => FragFail t fs ex ∧ Around (u + 1) fs
local notation "𝒯" => fun (fs : Stk) (p : Nat) (ex : Expected) => p = u + 1 ∧ FragFail t fs ex ∧ Around (u + 1) fs

section
variable (hA : Answers S X) (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hl : litAt S false kAttach u = true)
include hb hw hl

/-- One of the special tags `@render`, `@html`, `@const` and `@debug` at `{@attach`
    (sec-special-tags): only the `@` of its literal is there. -/
theorem special_attach {c : Nat} {cs : List Nat} {b : Expr} (hk : k ∈ [89, 90, 91, 93]) (hc : c ≠ 97)
    (hr : grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (64 :: c :: cs) false) b))))
    (hs : Around (u + 1) stk) : J S X 𝒫 𝒯 ((86, t) :: (16, t) :: stk) (.ref k) t Γ none true := by
  have hle := hw.1
  have h0 : S[u]? = some 64 := litAt_get hl 0 (by decide)
  have h1 : S[u + 1]? = some 97 := litAt_get hl 1 (by decide)
  have hn : litAt S false (64 :: c :: cs) u = false := by
    cases h : litAt S false (64 :: c :: cs) u with
    | false => rfl
    | true =>
      have := (litAt_cons.mp (litAt_cons.mp h).2).1
      rw [h1] at this; exact absurd (Option.some.inj this).symm hc
  have hok : ∀ k ∈ [89, 90, 91, 93], (k != 64 && k != 13 && (k != 3 && k != 18) && !isConstruct k && k != 16) = true ∧
      (blockTags.contains k && !contents.contains k) = false := by decide
  have hs' : Around (u + 1) ((k, t) :: (86, t) :: (16, t) :: stk) :=
    ((hs.push (f := (16, t)) (okFrame_lt rfl (by omega)) rfl).push (f := (86, t)) (okFrame_other rfl) rfl).push
      (okFrame_other (hok k hk).1) (hok k hk).2
  have hK : litK S ((k, t) :: (86, t) :: (16, t) :: stk) (64 :: c :: cs) false u = 1 := by
    have h2 := litK_diff hn (m := 1) (by simp) (by rw [h1]; simpa using fun h => hc h.symm)
      ((k, t) :: (86, t) :: (16, t) :: stk)
    have h3 : litK S ((k, t) :: (86, t) :: (16, t) :: stk) (64 :: c :: cs) false u ≠ 0 := by
      unfold litK
      rw [hs'.base.style]
      simp only [Bool.false_eq_true, ite_false]
      intro h
      obtain ⟨-, -, h4⟩ := litFailAt_first (litStep_none hn)
      rw [h] at h4
      rw [show litAt S false ((64 :: c :: cs).take (0 + 1)) u = true from litAt_cons.mpr ⟨h0, rfl⟩] at h4
      cases h4
    omega
  have hQ : FragFail t ((k, t) :: (86, t) :: (16, t) :: stk) (.lit (64 :: c :: cs) 1) := ⟨k, c :: cs, stk, hk, rfl, rfl⟩
  refine .refN hr (tag_no hb hw hn (stopAt_low.cls (by omega)) ?_ fun _ => ?_) <;> rw [hK]
  · exact ⟨.inr ⟨rfl, hQ, hs'⟩, declOk_of fun _ h => by cases h⟩
  · exact ⟨rfl, hQ, hs'⟩

include hA

/-- **No node begins with `{@attach`** (attach.fragment, sec-fragments): every production of a node fails,
    and the farthest failures are those of the special tags after the `@`. -/
theorem node_attach (hs : Around (u + 1) stk) : J S X 𝒫 𝒯 stk (.ref 16) t Γ none true := by
  have hL : Low S X D (u + 1) 𝒫 := stopAt_low
  have hle := hw.1
  have h0 : S[u]? = some 64 := litAt_get hl 0 (by decide)
  have h35 : S[u]? ≠ some 35 := by rw [h0]; simp
  have hsp := fun {k c cs b} hk hc hr => special_attach (X := X) (D := D) (Γ := Γ) (k := k) (c := c) (cs := cs) (b := b) hb hw hl hk hc hr hs
  obtain ⟨hd1, hd2⟩ := decl_marker (D := D) hA h0 (by omega)
  refine (node_of_block (h₁ := false) (h₂ := true) hL (by omega) hb ?_ (.choiceR (h₁ := true) (h₂ := false) ?_ ?_)).flag (by simp)
  · exact .choiceR (h₁ := false) (h₂ := false) (.refN r66 (tag_marker hL hb hw h35 (by omega)))
      (.choiceR (h₁ := false) (h₂ := false) (.refN r71 (tag_marker hL hb hw h35 (by omega)))
      (.choiceR (h₁ := false) (h₂ := false) (.refN r79 (tag_marker hL hb hw h35 (by omega)))
      (.choiceR (h₁ := false) (h₂ := false) (.refN r77 (tag_marker hL hb hw h35 (by omega)))
        (.refN r87 (tag_marker hL hb hw h35 (by omega))))))
  · refine .refN r86 ((J.choiceR (hsp (by decide) (by decide) r90) (.choiceR (hsp (by decide) (by decide) r89)
      (.choiceR (hsp (by decide) (by decide) r91) (.choiceR (hsp (by decide) (by decide) r93) (h₂ := false) ?_)))).flag (by simp))
    refine .refN r92 ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false)
      (jws hw (hL.cls (by omega)) (by simp)) (.seqNo (.extNo hd1 ?_ (by simp))))).flag (by simp))
    simp only [parserExternal, ite_true, extFail_eq h0 (by rfl : isWs 64 = false)]
    exact hL.low _ _ _ (by omega) hd2
  · refine .refN r19 ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false)
      (jws hw (hL.cls (by omega)) (by simp)) (.seqNo (.notNo (p := (u + 1, Γ)) ?_ (hL.not (by omega)) (by simp))))).flag (by simp))
    exact .ref (r := some (u + 1, Γ)) r20 (.choiceNext (lit_norun (litAt_head h35))
        (.choiceNext (lit_norun (litAt_head (by rw [h0]; simp))) (.choiceOk (lit1_run h0))))

/-- **attach.fragment** (sec-attach-tag), for all source texts: where a node of a fragment is read, in
    the component or in the content of any element or block (`Open`), a tag that starts with
    `{@attach`, with optional white space after the `{`, is the syntax error `expected_tag`, whatever
    follows it: an expression, no white space, or the end of the source text. -/
theorem attach_fragment {XTs : Option Ext} (ho : Open S X D t κ) : Coded S X XTs D "expected_tag" (u + 1) := by
  have hL : Low S X D (u + 1) 𝒫 := stopAt_low
  have hle := hw.1
  have h0 : S[u]? = some 64 := litAt_get hl 0 (by decide)
  have hne : S[t]? ≠ some 60 := by rw [hb]; simp
  obtain ⟨L, Γ, j₀, hx, -⟩ := ho
  refine frag_code hA hb hw hl ((dead_of_at (T := 𝒯) hA ⟨hL, by omega, fun h => by omega⟩ hx).2.2.2 (Nat.le_refl _) ?_)
  intro s₁ s₂ s₃ h1 h2 h3
  refine ⟨t, true, false, content_ends hne (fun _ _ _ => hL.here (by omega))
    (fun s hs _ => node_attach hA hb hw hl hs) h1, ?_, rfl⟩
  by_cases hk : L.kind.isBlock = true
  · have h47 : S[u]? ≠ some 47 := by rw [h0]; simp
    refine ⟨t, false, false, clauses_no hL hb hw (by omega) (by rw [h0]; simp) s₂, ?_, rfl⟩
    rw [close_eq hk]
    obtain ⟨cs, hcs⟩ : ∃ cs, (closerOf L.kind).2 = 47 :: cs := by
      cases L <;> first | exact ⟨_, rfl⟩ | cases hk
    exact .refN (hcs ▸ closer_rule hk) (tag_marker hL hb hw h47 (by omega))
  · exact element_end (by simpa using hk) hne (fun _ => by have := (Array.getElem?_eq_some_iff.mp hb).1; omega)
      (fun _ _ => hL.here (by omega)) h3

end

end SvelteSyntax.Pkg14ElementDirectives02
