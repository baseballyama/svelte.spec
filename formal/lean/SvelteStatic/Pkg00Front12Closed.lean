/-
  Annex D.5 (SvelteStatic), package 00-front-12: in the template of a source text that the grammar matches,
  every element that is opened is closed at the end of its block (html.autoclose.unclosed,
  block.unclosed): the machine of sec-closed-by-end-tag (`Pkg02Markup06.closing`) reads the tags to the end, or it
  throws one of the two errors of HandleEndTag. `Pkg02Markup06.closing_eq` is the same for a template in which every
  implicitly closed element is a regular element; this file has no such hypothesis, so that it holds for
  the source texts that HandleEndTag rejects too.
-/
import SvelteStatic.Pkg02Markup06Errors
import SvelteStatic.FromSource
import SvelteSyntax.SyntaxFullSheet

namespace SvelteStatic.Pkg00Front12

open SvelteCore SvelteStatic.XCtx SvelteStatic.Pkg02Markup06

/-- The entries `P` on the top of the stack are elements with other names than `N`. -/
def Others (P : List Open) (N : String) : Prop := ∀ o ∈ P, ∃ r m sp, o = .element r m sp ∧ m ≠ N

/-- The end tag of an open element closes it, with the elements above it, or it is an error of HandleEndTag. -/
theorem handleEndTag_others {s : St} {P : List Open} {N : String} {r : Bool} {sp : Span} {stk : List Open}
    (h : s.stack = P ++ .element r N sp :: stk) (hP : Others P N) :
    (∃ e, handleEndTag s N = .error e ∧ e ≠ .unclosed) ∨ ∃ s', handleEndTag s N = .ok s' ∧ s'.stack = stk := by
  have key : ∀ {P : List Open}, Others P N → (∃ e, closeTo s.last N (P ++ .element r N sp :: stk) = .error e ∧ e ≠ .unclosed) ∨
      ∃ ws, closeTo s.last N (P ++ .element r N sp :: stk) = .ok (ws, stk) := by
    intro P
    induction P with
    | nil => intro _; exact .inr ⟨[], by simp [closeTo]⟩
    | cons o P ih =>
      intro hP
      obtain ⟨q, m, sp', rfl, hm⟩ := hP o List.mem_cons_self
      have hm : (m == N) = false := by simpa using hm
      simp only [List.cons_append, closeTo, hm, Bool.false_eq_true, ite_false]
      cases q with
      | false => exact .inl ⟨_, rfl, by cases named s.last N <;> simp⟩
      | true =>
        rcases ih fun o ho => hP o (List.mem_cons_of_mem _ ho) with ⟨e, h1, h2⟩ | ⟨ws, h1⟩
        · exact .inl ⟨e, by simp only [h1, ite_true], h2⟩
        · exact .inr ⟨_, by simp only [h1, ite_true]; rfl⟩
  unfold handleEndTag
  rw [h]
  rcases key hP with ⟨e, h1, h2⟩ | ⟨ws, h1⟩
  · exact .inl ⟨e, by rw [h1], h2⟩
  · exact .inr ⟨_, by rw [h1], rfl⟩

variable {src : String} {c : Component}

/-- An element that the next start tag closes is a regular element (sec-classifyelement): no start tag
    closes a `slot` or a `title`. -/
theorem regular_of_closed {anc : List Anc} {e : Element} {n : String} (hf : e.form = .regular)
    (hc : closesByStartTag e.name n = true) : isRegular anc e = true := by
  have hs : ∀ w, w = "slot" ∨ w = "title" → closesByStartTag w n = false := by
    rintro w (rfl | rfl) <;> (unfold closesByStartTag closers; rfl)
  have h1 : (e.name == "slot") = false := by
    cases h : e.name == "slot" with
    | false => rfl
    | true => rw [hs _ (.inl (beq_iff_eq.mp h))] at hc; cases hc
  have h2 : (e.name == "title") = false := by
    cases h : e.name == "title" with
    | false => rfl
    | true => rw [hs _ (.inr (beq_iff_eq.mp h))] at hc; cases hc
  unfold isRegular Ctx.isSlotElement Ctx.isTitleElement
  simp [hf, h1, h2, regular_beq]

/-- What the machine does with the tags of a fragment, from the stack `stk` around it: an error of HandleEndTag, or
    it reads them all, and the elements `P` that are still open are those that the end tag `</N>` after the
    fragment closes implicitly. -/
def Reads (src : String) (anc : List Anc) (s : St) (stk : List Open) (ns : List Node) : Prop :=
  (∃ e, run s (tags anc ns) = .error e ∧ e ≠ .unclosed) ∨
    ∃ P N s', run s (tags anc ns) = .ok s' ∧ s'.stack = P ++ stk ∧ Others P N ∧ (P = [] ∨ EndsAt src ns N)

/-- **The machine reads every fragment of a matched source text to its end, or throws an error of
    HandleEndTag** (sec-closed-by-end-tag). -/
theorem run_reads (H : Closing src c) : ∀ (k : Nat) (ns : List Node), sizeOf ns ≤ k →
    ∀ {anc : List Anc} {p : Option Node} {l1 : List Node} {s : St} {stk : List Open}, Of c anc p (l1 ++ ns) →
      Top anc p stk → (entered s ns).stack = stk → Reads src (around anc p) s stk ns := by
  intro k
  induction k with
  | zero => intro ns h; cases ns <;> simp at h
  | succ k ih =>
    intro ns hk anc p l1 s stk hl ht hs
    cases ns with
    | nil => exact .inr ⟨[], "", s, by rw [tags]; rfl, hs, by simp [Others], .inl rfl⟩
    | cons n ns =>
      have hl' : Of c anc p ((l1 ++ [n]) ++ ns) := by simpa using hl
      have hn : n ∈ l1 ++ n :: ns := by simp
      have hns : sizeOf ns ≤ k := by simp at hk; omega
      have hF := hl.around
      have ends : ∀ {N}, EndsAt src ns N → EndsAt src (n :: ns) N := by
        rintro N ⟨l, e, rfl, h⟩; exact ⟨n :: l, e, rfl, h⟩
      -- the rest of the fragment, after a node that is not closed implicitly
      have rest : (∀ e, n = .element e → ¬ Implicit e) → ∀ s' : St, s'.stack = stk → Reads src (around anc p) s' stk ns := by
        intro hi s' hs'
        refine ih ns hns hl' ht ?_
        rw [entered_same H hl' (hs' ▸ ht) ?_, hs']
        intro l3 e h
        obtain ⟨-, h⟩ := List.append_inj' h rfl
        exact hi e (List.cons.inj h).1
      have lift : ∀ {us s'}, run s (tags (around anc p) (n :: ns)) = run s' us → us = tags (around anc p) ns →
          Reads src (around anc p) s' stk ns → Reads src (around anc p) s stk (n :: ns) := by
        rintro us s' h rfl (⟨e, h1, h2⟩ | ⟨P, N, s'', h1, h2, h3, h4⟩)
        · exact .inl ⟨e, h.trans h1, h2⟩
        · exact .inr ⟨P, N, s'', h.trans h1, h2, h3, h4.imp id ends⟩
      by_cases he : ∃ e, n = .element e
      · obtain ⟨e, rfl⟩ := he
        rw [entered_eq] at hs
        cases ho : opens e with
        | false =>
          obtain ⟨hi, -⟩ := H.leaf ⟨_, hF⟩ hn ho
          refine lift (s' := handleStartTag s e.name) ?_ rfl (rest (by intro e' h; cases h; exact hi) _ hs)
          rw [tags_element, ho, run_cons_ok (s' := handleStartTag s e.name) _ (by simp [step])]
          rfl
        | true =>
          obtain ⟨-, hend⟩ := opens_eq ho
          have hc : Of c (around anc p) (some (.element e)) ([] ++ e.children) := .inside hF hn List.mem_cons_self
          have hck : sizeOf e.children ≤ k := by
            have := childFragments_size (n := .element e) (f := e.children) List.mem_cons_self
            simp at hk this; omega
          generalize hs1 : ({ handleStartTag s e.name with
              stack := .element (isRegular (around anc p) e) e.name e.span :: stk } : St) = s1
          have h1s : s1.stack = .element (isRegular (around anc p) e) e.name e.span :: stk := by rw [← hs1]
          have htop : Top (around anc p) (some (.element e)) s1.stack := ⟨stk, h1s, ho⟩
          have hin := ih e.children hck (s := s1) hc htop (by rw [entered_same H hc htop (by simp)])
          have hrun : run s (tags (around anc p) (.element e :: ns)) =
              run s1 (tags (around (around anc p) (some (.element e))) e.children ++
                ((if e.ending == .endTag then [.stop e.name] else []) ++ tags (around anc p) ns)) := by
            rw [tags_element, ho, run_cons_ok (s' := s1) _ (by simp only [step, ite_true]; rw [hs, hs1])]
            simp only [ite_true, List.append_assoc]
            rfl
          rcases hin with ⟨x, h1, h2⟩ | ⟨P, N, s2, h1, h2, h3, h4⟩
          · exact .inl ⟨x, by rw [hrun, run_append, h1], h2⟩
          rw [h1s] at h2
          rw [run_append, h1] at hrun
          simp only at hrun
          rcases hend with hend | hi
          · -- its own end tag
            have hP : Others P e.name := by
              rcases h4 with rfl | ⟨l, e', h5, h6, rfl⟩
              · simp [Others]
              · obtain ⟨-, q, hq, ⟨-, h7⟩ | ⟨h7, -⟩⟩ := H.tail ⟨_, hF⟩ hn List.mem_cons_self h5 h6
                · cases hq; rw [h7] at h3; exact h3
                · cases hq; rw [h7.2] at hend; cases hend
            simp only [hend, show (ElementEnd.endTag == ElementEnd.endTag) = true from rfl, ite_true, List.singleton_append] at hrun
            rcases handleEndTag_others h2 hP with ⟨x, h5, h6⟩ | ⟨s3, h5, h6⟩
            · exact .inl ⟨x, by rw [hrun]; simp only [run, step, h5], h6⟩
            · refine lift (s' := s3) (hrun.trans (run_cons_ok _ (by simp only [step, h5]))) rfl (rest ?_ _ h6)
              intro e' h h'; cases h; rw [h'.2] at hend; cases hend
          · have hne : (e.ending == .endTag) = false := by rw [hi.2]; decide
            simp only [hne, Bool.false_eq_true, ite_false, List.nil_append] at hrun
            rcases H.next ⟨_, hF⟩ hi with ⟨f, l3, rfl, hcl, hno⟩ | rfl
            · -- the start tag of the next node
              have hP : P = [] := by
                rcases h4 with h4 | ⟨l, e', h5, h6, -⟩
                · exact h4
                · exact absurd h6 (hno _ _ h5)
              subst hP
              refine lift hrun rfl (ih (.element f :: l3) hns hl' ht ?_)
              rw [entered_eq]
              unfold handleStartTag
              rw [h2, regular_of_closed hi.1 hcl]
              simp only [List.nil_append, hcl, ite_true]
            · -- the end tag of an element around it
              have hname : e.name ≠ endTagName src e.span.stop := by
                generalize hg : l1 ++ [Node.element e] = g at hl
                cases hl with
                | root => exact absurd hi (H.root hg.symm)
                | inside a1 a2 a3 => exact (H.tail ⟨_, a1⟩ a2 a3 hg.symm hi).1
              refine .inr ⟨P ++ [.element (isRegular (around anc p) e) e.name e.span], endTagName src e.span.stop, s2, ?_, ?_, ?_,
                .inr ⟨[], e, rfl, hi, rfl⟩⟩
              · rw [hrun, tags]; rfl
              · rw [h2]; simp
              · intro o ho
                rcases List.mem_append.mp ho with ho | ho
                · rcases h4 with rfl | ⟨l, e', h5, h6, rfl⟩
                  · cases ho
                  · obtain ⟨-, q, hq, ⟨h7, -⟩ | ⟨-, h7⟩⟩ := H.tail ⟨_, hF⟩ hn List.mem_cons_self h5 h6
                    · cases hq; rw [hi.2] at h7; cases h7
                    · cases hq; rw [← h7]; exact h3 o ho
                · cases List.mem_singleton.mp ho; exact ⟨_, _, _, rfl, hname⟩
      · -- a node that is not an element
        have he : ∀ e, n ≠ .element e := fun e h => he ⟨e, h⟩
        have hs' : s.stack = stk := by
          rw [← hs]; unfold entered
          split
          · rename_i h; exact absurd (List.cons.inj h).1 (he _)
          · rfl
        have blocks : ∀ (fs : List (List Node)), (∀ f ∈ fs, f ∈ childFragments n) → ∀ s1 : St, s1.stack = stk →
            (∃ e, run s1 (blockTags (ancOf n :: around anc p) fs) = .error e ∧ e ≠ .unclosed) ∨
              ∃ s2, run s1 (blockTags (ancOf n :: around anc p) fs) = .ok s2 ∧ s2.stack = stk := by
          intro fs
          induction fs with
          | nil => intro _ s1 h1; exact .inr ⟨s1, rfl, h1⟩
          | cons f fs ih2 =>
            intro hfs s1 h1
            have hf := hfs f List.mem_cons_self
            have hfk : sizeOf f ≤ k := by
              have := childFragments_size hf
              simp at hk; omega
            have hO : Of c (around anc p) (some n) ([] ++ f) := .inside hF hn hf
            have htop : Top (around anc p) (some n) (Open.other :: stk) := by
              refine ⟨stk, ?_⟩
              cases n with
              | element e => exact absurd rfl (he e)
              | _ => rfl
            unfold blockTags
            rw [List.flatMap_cons, List.append_assoc, List.cons_append,
              run_cons_ok (s' := { s1 with stack := .other :: s1.stack }) _ rfl]
            rcases ih f hfk (s := { s1 with stack := .other :: s1.stack }) hO htop
                (by rw [entered_same H hO (by rw [h1]; exact htop) (by simp), h1]) with ⟨x, h2, h3⟩ | ⟨P, N, s2, h2, h3, h4, h5⟩
            · exact .inl ⟨x, by rw [run_append, show run _ (tags (ancOf n :: around anc p) f) = _ from h2], h3⟩
            · have hP : P = [] := by
                rcases h5 with h5 | ⟨l, e', h5, h6, -⟩
                · exact h5
                · obtain ⟨-, q, hq, -⟩ := H.tail ⟨_, hF⟩ hn hf h5 h6
                  exact absurd hq (he q)
              subst hP
              rw [run_append, show run _ (tags (ancOf n :: around anc p) f) = _ from h2]
              simp only
              rw [List.singleton_append, run_cons_ok (s' := { s2 with stack := stk }) _ (by simp only [step, h3, List.nil_append])]
              exact ih2 (fun f hf => hfs f (List.mem_cons_of_mem _ hf)) _ rfl
        rcases blocks (childFragments n) (fun _ h => h) s hs' with ⟨x, h1, h2⟩ | ⟨s2, h1, h2⟩
        · exact .inl ⟨x, by rw [tags_block _ _ he, run_append, h1], h2⟩
        · exact lift (by rw [tags_block _ _ he, run_append_ok _ h1]) rfl (rest (fun e h => absurd h (he e)) _ h2)

/-- **No element is left open in the template of a matched source text** (html.autoclose.unclosed): the machine
    of sec-closed-by-end-tag throws only the errors of HandleEndTag. -/
theorem closing_ne_unclosed (H : Closing src c) : closing c ≠ .error .unclosed := by
  have ht : Top [] none start.stack := ⟨[], rfl⟩
  intro h
  rcases run_reads H _ c.fragment (Nat.le_refl _) (l1 := []) (s := start) .root ht
      (by rw [entered_other (stk := []) rfl]) with ⟨e, h1, h2⟩ | ⟨_, _, _, h1, _⟩
  · have h1 : closing c = .error e := h1
    rw [h] at h1; cases h1; exact h2 rfl
  · have h1 : closing c = .ok _ := h1
    rw [h] at h1; cases h1

/-- The same for the abstract syntax with style sheets (`constructFull`), for a source text without lone surrogates
    (sec-source-text-encoding). -/
theorem constructFull_closed {C : SvelteSyntax.Build.Ctx} {X : SvelteSyntax.Ext} (hS : Encoded C.S)
    (h : SvelteSyntax.Full.constructFull C X = some c) : closing c ≠ .error .unclosed := by
  obtain ⟨c₀, h0, -, -, -, hf, -⟩ := SvelteSyntax.Full.constructFull_same C X c h
  have := closing_ne_unclosed (closing_of_construct h0 hS)
  unfold closing at this ⊢
  rw [hf]; exact this

/-- Preprocessing keeps a text without lone surrogates (sec-preprocesscomponentsource). -/
theorem encoded_source {input : List Nat} (h : ∀ c ∈ input, c.isValidChar) : Encoded (sourceOf input) := by
  intro c hc
  apply h
  have h1 : c ∈ (SvelteSyntax.preprocess input).source := by simpa [sourceOf] using hc
  have h2 : c ∈ (SvelteSyntax.preprocess input).text := by
    unfold SvelteSyntax.preprocess SvelteSyntax.trimEndWs at h1
    unfold SvelteSyntax.preprocess
    simp only [List.mem_reverse] at h1
    simpa using (List.dropWhile_sublist _).subset h1
  rw [SvelteSyntax.preprocess_text] at h2
  split at h2
  · exact List.mem_of_mem_tail h2
  · exact h2

/-- The code points of a Lean string are characters. -/
theorem valid_string (s : String) : ∀ c ∈ SvelteSyntax.stringToCps s, c.isValidChar := by
  intro c hc
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
  exact x.valid

end SvelteStatic.Pkg00Front12
