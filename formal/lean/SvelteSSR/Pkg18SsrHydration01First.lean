/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-01: the first element of a parsed `head`
  (api.hydratable.csp.nonce, api.hydratable.csp.nonce-empty, api.hydratable.csp.hash,
  api.hydratable.csp.none).

  The `head` of an awaited render starts with the serialized `script` element of the hydratable
  table, and any HTML follows it: the content of `svelte:head` elements, which `{@html}` tags can
  fill with any text. `parse_first` proves that the HTML parser model reads the `script` element
  back as the first node whatever follows, so that the theorems on its attributes and its text are
  about the element that a browser gets.
-/
import SvelteSSR.RoundTrip

namespace SvelteSSR.Pkg18SsrHydration01

open SvelteSSR

variable {L : Type}

theorem normNL_append (a b : Str) (h : '\r' ∉ a) : normNL (a ++ b) = a ++ normNL b := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    have hc : c ≠ '\r' := fun e => h (e ▸ List.mem_cons_self)
    have ha : '\r' ∉ a := fun hm => h (List.mem_cons_of_mem _ hm)
    rw [List.cons_append, normNL]
    simp [hc, ih ha]

/-- The stack of open elements while the first child of the context is `el`. -/
def Kept (el : DNode L) : List (Frame L) → Prop
  | [] => False
  | [f] => ∃ ks, f.kids = ks ++ [el]
  | _ :: f :: s => Kept el (f :: s)

theorem Kept.push {el : DNode L} {s : List (Frame L)} (f : Frame L) (h : Kept el s) : Kept el (f :: s) := by
  cases s with
  | nil => exact h.elim
  | cons g s => exact h

theorem Kept.addKid {el : DNode L} {s : List (Frame L)} (n : DNode L) (h : Kept el s) :
    Kept el (addKid n s) := by
  cases s with
  | nil => exact h
  | cons f s =>
    cases s with
    | nil => obtain ⟨ks, h⟩ := h; exact ⟨n :: ks, by simp [h]⟩
    | cons g s => exact h

theorem Kept.merge {el : DNode L} {f p : Frame L} {s : List (Frame L)} (n : DNode L)
    (h : Kept el (f :: p :: s)) : Kept el ({ p with kids := n :: p.kids } :: s) :=
  Kept.addKid (s := p :: s) n h

theorem Kept.addChar {el : DNode L} (he : el.isText = false) {s : List (Frame L)} (c : Char)
    (h : Kept el s) : Kept el (addChar c s) := by
  cases s with
  | nil => exact h
  | cons f s =>
    cases s with
    | cons g s =>
      simp only [SvelteSSR.addChar]
      split <;> exact h
    | nil =>
      obtain ⟨ks, h⟩ := h
      simp only [SvelteSSR.addChar]
      split
      · rename_i t ks' hk
        rw [hk] at h
        cases ks with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          rw [← h.1] at he; simp [DNode.isText] at he
        | cons k ks =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact ⟨.text (t ++ [c]) :: ks, by simp [h.2]⟩
      · exact ⟨.text [c] :: ks, by simp [h]⟩

theorem Kept.closeTop {el : DNode L} {s : List (Frame L)} (h : Kept el s) : Kept el (closeTop s) := by
  unfold SvelteSSR.closeTop
  split
  · exact h.merge _
  · exact h

theorem Kept.closeUntil {el : DNode L} (n : Str) : ∀ (s : List (Frame L)), Kept el s →
    Kept el (closeUntil n s)
  | [], h => h.elim
  | [f], h => by unfold SvelteSSR.closeUntil; exact h
  | f :: p :: s, h => by
    unfold SvelteSSR.closeUntil
    dsimp only
    split
    · exact h.merge _
    · exact Kept.closeUntil n _ (h.merge _)
termination_by s => s.length

theorem Kept.popForeign {el : DNode L} : ∀ (s : List (Frame L)), Kept el s → Kept el (popForeign s)
  | [], h => h.elim
  | [f], h => by unfold SvelteSSR.popForeign; exact h
  | f :: p :: s, h => by
    unfold SvelteSSR.popForeign
    split
    · exact h
    · exact Kept.popForeign _ (h.merge _)
termination_by s => s.length

theorem Kept.startHtml {el : DNode L} {s : List (Frame L)} (n : Str) (as : List (Str × Str))
    (h : Kept el s) : Kept el (startHtml s n as).stack := by
  unfold SvelteSSR.startHtml
  split
  · exact h.push _
  · split
    · exact h.push _
    · split
      · exact h.addKid _
      · exact h.push _

theorem Kept.feed1 {el : DNode L} (he : el.isText = false) (st : BSt L) (t : Token)
    (h : Kept el st.stack) : Kept el (feed1 st t).stack := by
  unfold SvelteSSR.feed1
  split
  · split
    · split
      · split
        · exact h
        · split
          · exact h
          · exact h.addChar he _
      · exact h.addChar he _
    · exact h
  · exact h.addKid _
  · split
    · split
      · exact h.startHtml _ _
      · split
        · exact (Kept.popForeign _ h).startHtml _ _
        · exact h.push _
    · exact h
  · split
    · split
      · exact h.closeTop
      · dsimp only
        split
        · exact Kept.closeUntil _ _ h
        · exact h
    · exact h

theorem Kept.feed {el : DNode L} (he : el.isText = false) : ∀ (ts : List Token) (st : BSt L),
    Kept el st.stack → Kept el (feed st ts).stack
  | [], _, h => h
  | t :: ts, st, h => by
    rw [feed_cons]
    exact Kept.feed he ts _ (Kept.feed1 he st t h)

theorem Kept.closeAll {el : DNode L} : ∀ (s : List (Frame L)), Kept el s →
    ∃ more, closeAll s = el :: more
  | [], h => h.elim
  | [f], h => by
    obtain ⟨ks, h⟩ := h
    exact ⟨ks.reverse, by simp [SvelteSSR.closeAll, h]⟩
  | f :: p :: s, h => by
    unfold SvelteSSR.closeAll
    exact Kept.closeAll _ (h.merge _)
termination_by s => s.length

/-- **The first node of a parsed text** (sec-annex-d-ssr-parse): parsing the serialization of an
    element (or a comment) followed by any text, as HTML content, gives that node first, whatever
    the text is. -/
theorem parse_first (el : DNode L) (hw : wfNode .html el = true) (he : el.isText = false) (rest : Str) :
    ∃ more, (parseHtml (serNode el ++ rest) : List (DNode L)) = el :: more := by
  unfold parseHtml
  have hr : run .data (normNL (serNode el ++ rest)) = toksNode el ++ run .data (normNL rest) := by
    rw [normNL_append _ _ (cr_not_mem_serNode .html el hw)]
    simp only [run, steps_append, steps_node .html el hw, List.append_assoc]
  rw [hr, feed_append, feed_node el .html [] [] [] [] hw (fun h => by simp [he] at h)]
  exact Kept.closeAll _ (Kept.feed he _ _ ⟨[], rfl⟩)

end SvelteSSR.Pkg18SsrHydration01
