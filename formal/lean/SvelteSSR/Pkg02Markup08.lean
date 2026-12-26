/-
  Annex D.7 (SvelteSSR), package 02-markup-08: the server half of four clauses of the markup chapter.

  * The only comments of a server output are hydration markers (markup.comment.removed), for every program:
    `sRender_marks` and `server_comments`. A comment of a template is not in the program at all
    (`SvelteRender.Pkg02Markup08.progOf_noC`).
  * A void element, `command` included, is a start tag without an end tag (markup.void.command).
  * The text of an expression tag is escaped, so it starts no tag (markup.expression-tag.no-html).

  Clause references: sec-comments, sec-instantiatefragment, sec-expression-tag, sec-hydration-markers.
-/
import SvelteSSR.Exe
import SvelteRender.Pkg02Markup08Comments

namespace SvelteSSR.Pkg02Markup08

open SvelteCore SvelteRender SvelteSSR

/-! ## Comments -/

/-- The data of the hydration markers (sec-hydration-markers). -/
def IsMark (M : Markers) (d : Str) : Prop := (∃ b, d = M.opening b) ∨ d = M.sep ∨ d = M.close

mutual
/-- Every comment of a server node is a hydration marker, at any depth (markup.comment.removed). -/
def Marks {L : Type} (M : Markers) : DNode L → Prop
  | .comment d => IsMark M d
  | .element _ _ _ _ cs => MarksL M cs
  | _ => True
/-- `Marks` for a list of nodes (markup.comment.removed). -/
def MarksL {L : Type} (M : Markers) : List (DNode L) → Prop
  | [] => True
  | x :: xs => Marks M x ∧ MarksL M xs
end

variable {V L : Type} {M : Markers}

theorem marksL_append {a b : List (DNode L)} : MarksL M (a ++ b) ↔ MarksL M a ∧ MarksL M b := by
  induction a with
  | nil => simp [MarksL]
  | cons x a ih => simp [MarksL, ih, and_assoc]

theorem marks_blk1 {b : Branch} {c : List (DNode L)} (h : MarksL M c) : MarksL M (blk1 M b c) := by
  unfold blk1
  exact marksL_append.mpr ⟨⟨.inl ⟨b, rfl⟩, h⟩, .inr (.inl rfl), .inr (.inr rfl), trivial⟩

theorem marks_root {b : Branch} {c : List (DNode L)} (h : MarksL M c) : MarksL M (rootOut M b c) := by
  unfold rootOut
  exact marksL_append.mpr ⟨⟨.inl ⟨b, rfl⟩, h⟩, .inr (.inr rfl), trivial⟩

theorem marks_items : ∀ {its : List (List (DNode L))}, (∀ c ∈ its, MarksL M c) → MarksL M (itemsOut M its)
  | [], _ => trivial
  | c :: its, h => by
    simp only [itemsOut]
    exact marksL_append.mpr ⟨h c (List.mem_cons_self ..), .inr (.inl rfl),
      marks_items (fun c' hc => h c' (List.mem_cons_of_mem _ hc))⟩

theorem mapR_all {α β : Type} {Q : β → Prop} {f : α → R V β} (hf : ∀ a b, f a = .ok b → Q b) :
    ∀ {xs : List α} {ys : List β}, mapR f xs = .ok ys → ∀ y ∈ ys, Q y
  | [], ys, h, y, hy => by cases E.pure_ok h; cases hy
  | a :: xs, ys, h, y, hy => by
    simp only [mapR] at h
    obtain ⟨b, h1, h⟩ := E.bind_ok h
    obtain ⟨bs, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hf _ _ h1
    · exact mapR_all hf h2 y hy

section node
variable (P : Prog) (S : SCtx V) (call : Scope V → List RNode → R V (List (DNode L)))
  (HC : ∀ sc ns out, call sc ns = .ok out → MarksL M out)
include HC
set_option linter.unusedSectionVars false

mutual
theorem sList_marks : ∀ (ns : List RNode) (sc : Scope V) (out : List (DNode L)),
    sList P S M call sc ns = .ok out → MarksL M out
  | [], sc, out, h => by simp only [sList] at h; cases E.pure_ok h; trivial
  | n :: ns, sc, out, h => by
    simp only [sList] at h
    obtain ⟨a, h1, h⟩ := E.bind_ok h
    obtain ⟨b, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact marksL_append.mpr ⟨sNode_marks n sc a h1, sList_marks ns sc b h2⟩
theorem sNode_marks : ∀ (n : RNode) (sc : Scope V) (out : List (DNode L)),
    sNode P S M call sc n = .ok out → MarksL M out
  | .text parts, sc, out, h => by
    simp only [sNode] at h; peel h; cases E.pure_ok h
    split <;> simp [MarksL, Marks]
  | .html e, sc, out, h => by
    simp only [sNode] at h; peel h; peel h; cases E.pure_ok h
    refine marks_blk1 ?_
    split <;> simp [MarksL, Marks]
  | .element ns tag as cs, sc, out, h => by
    simp only [sNode] at h; peel h; peel h
    obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
    exact ⟨by simpa only [Marks] using sList_marks cs _ k hk, trivial⟩
  | .dynamic ns te as cs, sc, out, h => by
    simp only [sNode] at h; peel h
    split at h
    · split at h
      · peel h; peel h
        obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
        exact marks_blk1 ⟨by simpa only [Marks] using sList_marks cs _ k hk, trivial⟩
      · cases h
    · cases E.pure_ok h; exact marks_blk1 trivial
  | .ifb t c a, sc, out, h => by
    simp only [sNode] at h; peel h
    split at h
    · peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact marks_blk1 (sList_marks c _ k hk)
    · peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact marks_blk1 (sList_marks a _ k hk)
  | .each coll ctx idx key body fb, sc, out, h => by
    simp only [sNode] at h; peel h; peel h; peel h
    split at h
    · peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact marks_blk1 (sList_marks fb _ k hk)
    · obtain ⟨parts, hp, h⟩ := E.bind_ok h; cases E.pure_ok h
      refine marks_root (marks_items (mapR_all (fun s0 b hb => ?_) hp))
      obtain ⟨s, _, hb⟩ := E.bind_ok hb
      exact sList_marks body _ b hb
  | .key e body, sc, out, h => by
    simp only [sNode] at h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
    exact marks_blk1 (sList_marks body _ k hk)
  | .await e pend tp tb cp cb hasCatch, sc, out, h => by
    simp only [sNode] at h; peel h
    obtain ⟨st, _, h⟩ := E.bind_ok h
    cases st <;> simp only at h
    · peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact marks_blk1 (sList_marks pend _ k hk)
    · cases tp <;>
      · peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
        exact marks_blk1 (sList_marks tb _ k hk)
    · split at h
      · cases cp <;>
        · peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
          exact marks_blk1 (sList_marks cb _ k hk)
      · cases h
  | .snippet a b, sc, out, h => by simp only [sNode] at h; cases E.pure_ok h; trivial
  | .constTag a b, sc, out, h => by simp only [sNode] at h; cases E.pure_ok h; trivial
  | .render f args opt, sc, out, h => by
    simp only [sNode] at h
    split at h
    · peel h
      split at h
      · peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact marks_blk1 (HC _ _ _ hk)
      · cases h
    · split at h
      · cases E.pure_ok h; trivial
      · cases h
    · split at h
      · cases E.pure_ok h; trivial
      · cases h
  | .comp name props snips, sc, out, h => by
    simp only [sNode] at h; peel h
    split at h
    · peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact marks_blk1 (HC _ _ _ hk)
    · cases h
  | .boundary failed cs, sc, out, h => by
    simp only [sNode] at h
    split at h
    · rename_i f hf
      cases E.pure_ok h
      obtain ⟨s, _, hf⟩ := E.bind_ok hf
      exact marks_blk1 (sList_marks cs _ f hf)
    · split at h
      · split at h
        · peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact marks_blk1 (HC _ _ _ hk)
        · cases h
      · cases h
    · cases h
end
end node

theorem sRender_marks (P : Prog) (S : SCtx V) : ∀ (n : Nat) (sc : Scope V) (ns : List RNode)
    (out : List (DNode L)), sRender P S M n sc ns = .ok out → MarksL M out
  | 0, _, _, _, h => by cases h
  | n + 1, sc, ns, out, h => by
    simp only [sRender] at h; peel h
    exact sList_marks P S _ (fun sc ns out => sRender_marks P S n sc ns out) ns _ out h

mutual
theorem strip_marks : ∀ {x : DNode L}, Marks M x → MarksL M (dStrip x)
  | .element ns n as ls cs, h => by
    simp only [Marks] at h
    simp only [dStrip]
    split
    · trivial
    · exact ⟨by simpa only [Marks] using stripL_marks h, trivial⟩
  | .text _, h => ⟨h, trivial⟩
  | .raw _, h => ⟨h, trivial⟩
  | .comment _, h => ⟨h, trivial⟩
theorem stripL_marks : ∀ {xs : List (DNode L)}, MarksL M xs → MarksL M (dStripL xs)
  | [], _ => trivial
  | x :: xs, h => by
    simp only [MarksL] at h
    simp only [dStripL]
    exact marksL_append.mpr ⟨strip_marks h.1, stripL_marks h.2⟩
end

mutual
theorem specials_marks : ∀ {x : DNode L}, Marks M x → ∀ p ∈ dSpecials x, MarksL M p.2
  | .element ns n as ls cs, h, p, hp => by
    simp only [Marks] at h
    simp only [dSpecials] at hp
    rcases List.mem_append.mp hp with hp | hp
    · split at hp
      · cases List.mem_singleton.mp hp; exact h
      · cases hp
    · exact specialsL_marks h p hp
  | .text _, _, _, hp => by cases hp
  | .raw _, _, _, hp => by cases hp
  | .comment _, _, _, hp => by cases hp
theorem specialsL_marks : ∀ {xs : List (DNode L)}, MarksL M xs → ∀ p ∈ dSpecialsL xs, MarksL M p.2
  | [], _, _, hp => by cases hp
  | x :: xs, h, p, hp => by
    simp only [MarksL] at h
    simp only [dSpecialsL] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact specials_marks h.1 p hp
    · exact specialsL_marks h.2 p hp
end

theorem flat_marks {α : Type} {f : α → List (DNode L)} : ∀ {xs : List α}, (∀ x ∈ xs, MarksL M (f x)) →
    MarksL M (xs.flatMap f)
  | [], _ => trivial
  | x :: xs, h => by
    rw [List.flatMap_cons]
    exact marksL_append.mpr ⟨h x (List.mem_cons_self ..), flat_marks (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

/-- **Without `preserveComments`, no comment of a template is in the server output** (markup.comment.removed):
    the program that the server renders contains no comment (its components and its snippets, at any depth),
    and every comment of the body and of the head is a hydration marker. The comments are dropped by the
    cleaning of each fragment (`SvelteRender.Pkg02Markup08.comments_first`). Server output with
    `preserveComments` is not modelled: the lowering rejects such a comment. -/
theorem server_comments {cfg : SvelteRender.Pkg02Markup08.Cfg} (hs : cfg.preserveComments = false)
    {renderCall : Js → Option (String × List Js × Bool)}
    {comps : List (String × List (String × Option Js) × List Node)} {P : Prog}
    (h : SvelteRender.Pkg02Markup08.progOf cfg renderCall comps = .ok P) {S : SCtx V} {name : String}
    {d : CompDef} (_hd : P.comp name = some d) {n : Nat} {sc : Scope V} {body head : List (DNode L)}
    (hr : ssrTree P S M n sc d.body = .ok (body, head)) :
    SvelteRender.Pkg02Markup08.ProgNoC P ∧ MarksL M body ∧ MarksL M head := by
  refine ⟨SvelteRender.Pkg02Markup08.progOf_noC (.inl hs) h, ?_⟩
  unfold ssrTree at hr
  obtain ⟨out, ho, hr⟩ := E.bind_ok hr
  cases E.pure_ok hr
  have hm := sRender_marks P S n sc d.body out ho
  refine ⟨marks_root (stripL_marks hm), flat_marks (fun p hp => marks_blk1 (stripL_marks ?_))⟩
  exact specialsL_marks hm p (List.mem_filter.mp hp).1

/-! ## Void elements -/

/-- **A void element has no end tag** (markup.void.command): the server output of an element of the HTML
    namespace whose name is void is its start tag alone; what follows it is outside the element. -/
theorem void_start_tag {n : Str} (hv : isVoid n = true) (as : List (Str × Str)) (ls : List L)
    (cs rest : List (DNode L)) :
    serList (.element .html n as ls cs :: rest) = '<' :: n ++ serAttrs as ++ ['>'] ++ serList rest := by
  have h : voidIn .html n = true := hv
  simp only [serList, serNode, h, ite_true, List.append_nil]

/-- `command` is a void element (markup.void.command). -/
theorem command_void : isVoid "command".toList = true := by decide

/-! ## Text -/

theorem escText_no_lt (s : Str) : '<' ∉ escText s := by
  intro h
  unfold escText at h
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp h
  unfold escTextC at hc
  split at hc
  · revert hc; decide
  · split at hc
    · revert hc; decide
    · split at hc
      · revert hc; decide
      · rename_i h1 h2 h3
        exact h2 (List.mem_singleton.mp hc).symm

/-- **The server output of a text run starts no tag** (markup.expression-tag.no-html): a run whose string is
    `s` is one text whose HTML has no `<`, so its value creates no element and no comment. -/
theorem run_no_tag {P : Prog} {S : SCtx V} {call : Scope V → List RNode → R V (List (DNode L))}
    {sc : Scope V} {parts : List TPart} {out : List (DNode L)}
    (h : sNode P S M call sc (.text parts) = .ok out) :
    ∃ s, textRun S.srv sc parts = .ok s ∧ out = (if s = "" then [] else [.text s.toList]) ∧
      serList out = escText s.toList ∧ '<' ∉ serList out := by
  simp only [sNode] at h
  obtain ⟨s, hs, h⟩ := E.bind_ok h
  cases E.pure_ok h
  have e : serList (if s = "" then ([] : List (DNode L)) else [.text s.toList]) = escText s.toList := by
    by_cases h0 : s = ""
    · subst h0; rfl
    · simp [h0, serList, serNode]
  exact ⟨s, hs, rfl, e, e ▸ escText_no_lt _⟩

end SvelteSSR.Pkg02Markup08
