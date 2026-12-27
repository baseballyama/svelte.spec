/-
  Annex D.7 (SvelteSSR), work package 00-front-15: a user agent that parses the `body` and the `head` of a render result
  gets the nodes that the document specifies (conformance.profile.ssr, ssr.output.body, ssr.output.markers).

  `ser` is `serNode` on the nodes that the model of the HTML parser can read back (`ser_eq`). The parser joins adjacent texts,
  which markers separate (`joinL`); `clean` removes the comments and joins the texts that are then adjacent. `Is.parse_body` and
  `Is.parse_head` say that parsing the result gives the specified nodes, on a condition on the specified nodes alone.
-/
import SvelteSSR.Pkg00Front15Profile
import SvelteSSR.Pkg18SsrHydration02Order

namespace SvelteSSR.Pkg00Front15

open SvelteCore SvelteRender SvelteSSR
open SvelteSSR.Pkg18SsrHydration02 (topNode topList headNames)

set_option autoImplicit false

variable {V σ : Type}

/-- The escaped text starts with a line feed when the text does. -/
theorem escText_head (d : Str) : ((escText d).head? == some '\n') = (d.head? == some '\n') := by
  cases d with
  | nil => rfl
  | cons c d =>
    have h : escText (c :: d) = escTextC c ++ escText d := by simp [escText]
    rw [h]
    unfold escTextC
    split
    · rename_i hc; subst hc; rfl
    · split
      · rename_i hc; subst hc; rfl
      · split
        · rename_i hc; subst hc; rfl
        · rfl

/-- The HTML of parseable nodes starts with a line feed when their first node is a text that does. -/
theorem serL_head {c : Ctx} : ∀ {cs : List N}, wfList c cs = true →
    ((serL cs).head? == some '\n') = startsWithLF cs
  | [], _ => rfl
  | .text [] :: _, h => by simp [wfList, wfNode] at h
  | .text (a :: d) :: ts, _ => by
    have e : (serL (.text (a :: d) :: ts)).head? = (escText (a :: d)).head? := by
      simp only [serL, ser]
      have : escText (a :: d) ≠ [] := by
        have h : escText (a :: d) = escTextC a ++ escText d := by simp [escText]
        rw [h]; unfold escTextC ampRef ltRef crRef
        split <;> (try split) <;> (try split) <;> simp
      cases hh : escText (a :: d) with
      | nil => exact absurd hh this
      | cons x xs => rfl
    rw [e, escText_head]
    by_cases ha : a = '\n'
    · subst ha; rfl
    · have : startsWithLF (.text (a :: d) :: ts : List N) = false := by
        unfold startsWithLF; split
        · rename_i heq; cases heq; exact absurd rfl ha
        · rfl
      rw [this]; simp [ha]
  | .comment _ :: _, _ => rfl
  | .element _ _ _ _ _ :: _, _ => rfl
  | .raw _ :: _, h => by simp [wfList, wfNode] at h

/-- No element of the model of the parser is a `textarea`. -/
theorem safe_textarea : safeName "textarea".toList = false := by decide

/-- The line feed that `ser` adds is that of `serNode`. -/
theorem guard_eq {c : Ctx} {ns : Ns} {n : Str} {cs : List N} (hn : ns = .html → n ≠ "textarea".toList)
    (h : wfList c cs = true) : guard ns n (serL cs) = preLF ns n cs ++ serL cs := by
  unfold guard preLF
  rw [serL_head h]
  have e : dropsLF ns n = (decide (ns = .html) && n == preName) := by
    cases ns <;> simp only [dropsLF, preName] <;> try rfl
    have := hn rfl
    simp only [show ((Ns.html == Ns.html) = true) from rfl, Bool.true_and, decide_true]
    rw [show (n == "textarea".toList) = false from by simpa using this, Bool.or_false]
    rfl
  rw [e]
  by_cases h1 : ns = .html <;> by_cases h2 : n = preName <;> cases startsWithLF cs <;> simp [h1, h2]

mutual
/-- On a node that the model of the parser reads back, `ser` is `serNode`. -/
theorem ser_eq {c : Ctx} : ∀ {t : N}, wfNode c t = true → ser t = serNode t
  | .text _, _ => rfl
  | .comment _, _ => rfl
  | .raw _, h => by simp [wfNode] at h
  | .element ns n as ls cs, h => by
    simp only [wfNode, Bool.and_eq_true] at h
    simp only [ser, serNode, openTag, closeTag]
    by_cases hv : voidIn ns n = true
    · simp [hv]
    · by_cases hr : rawIn ns n = true
      · simp [hv, hr]
      · have hc : wfList (childCtx ns n) cs = true := by simpa [hv, hr] using h.2
        have hn : ns = .html → n ≠ "textarea".toList := by
          rintro rfl rfl
          have := h.1.1.2
          cases c with
          | html => exact absurd (show safeName "textarea".toList = true from this) (by rw [safe_textarea]; decide)
          | _ => cases this
        rw [guard_eq hn hc, serL_eq hc]
        simp [hv, hr]

/-- `ser_eq` for a list. -/
theorem serL_eq {c : Ctx} : ∀ {ts : List N}, wfList c ts = true → serL ts = serList ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [wfList, Bool.and_eq_true] at h
    simp only [serL, serList]
    rw [ser_eq h.1.1, serL_eq h.1.2]
end

/-- `ser_eq` for the nodes of the head. -/
theorem ser_top : ∀ {t : N}, topNode t = true → ser t = serNode t
  | .text _, _ => rfl
  | .comment _, _ => rfl
  | .raw _, h => by simp [topNode, wfNode] at h
  | .element .svg n as ls cs, h => ser_eq (c := .html) h
  | .element .mathml n as ls cs, h => ser_eq (c := .html) h
  | .element .html n as ls cs, h => by
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · exact ser_eq h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨_, hm⟩, _⟩, hc⟩ := h
      have key : ∀ m ∈ headNames, m ≠ "textarea".toList ∧ rawIn .html m = false := by decide
      have hk := key n (by simpa using hm)
      simp only [ser, serNode, openTag, closeTag, hk.2]
      by_cases hv : voidIn .html n = true
      · simp [hv]
      · have hc : wfList .html cs = true := by
          rw [ite_eq_right (show ¬ isVoid n = true from hv)] at hc; exact hc
        rw [guard_eq (fun _ => hk.1) hc, serL_eq hc]
        simp [hv]

theorem serL_top : ∀ {ts : List N}, topList ts = true → serL ts = serList ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [topList, Bool.and_eq_true] at h
    simp only [serL, serList]
    rw [ser_top h.1.1, serL_top h.1.2]

/-! ## Nodes without comments, with adjacent texts joined -/

/-- Put a text before nodes: it is joined to a text at their start, and an empty text gives nothing. -/
def push (d : Str) : List N → List N
  | .text e :: ts => .text (d ++ e) :: ts
  | ts => if d = [] then ts else .text d :: ts

mutual
/-- Put a node without its comments before nodes. -/
def cleanN : N → List N → List N
  | .text d, ts => push d ts
  | .comment _, ts => ts
  | .element ns n as _ cs, ts => .element ns n as [] (clean cs) :: ts
  | .raw h, ts => .raw h :: ts

/-- The nodes after removing the comments and joining the texts that are then adjacent (ssr.output.markers). -/
def clean : List N → List N
  | [] => []
  | x :: xs => cleanN x (clean xs)
end

theorem push_append (a b : Str) (ts : List N) : push (a ++ b) ts = push a (push b ts) := by
  have h : ∀ ts : List N, (∀ e us, ts ≠ .text e :: us) → ∀ d, push d ts = if d = [] then ts else .text d :: ts := by
    intro ts h d
    unfold push
    split
    · rename_i e us; exact absurd rfl (h e us)
    · rfl
  by_cases ht : ∃ e us, ts = .text e :: us
  · obtain ⟨e, us, rfl⟩ := ht
    simp [push, List.append_assoc]
  · have ht' : ∀ e us, ts ≠ .text e :: us := fun e us h => ht ⟨e, us, h⟩
    rw [h ts ht', h ts ht']
    by_cases hb : b = []
    · subst hb; simp [h ts ht']
    · simp [hb, push]

/-- Additional comments do not count. -/
theorem Marks.clean {xs ys : List N} (h : Marks xs ys) : clean xs = clean ys := by
  induction h with
  | nil => rfl
  | extra d _ _ ih => simpa [Pkg00Front15.clean, cleanN] using ih
  | same x _ ih => simp [Pkg00Front15.clean, ih]
  | elem ns n as ls _ _ _ ih1 ih2 => simp [Pkg00Front15.clean, cleanN, ih1, ih2]

/-! ## Joining adjacent texts -/

/-- Put a node before nodes, joining two texts. -/
def glue : N → List N → List N
  | .text a, .text b :: ts => .text (a ++ b) :: ts
  | x, ts => x :: ts

mutual
/-- The node with the adjacent texts in it joined. -/
def joinN : N → N
  | .element ns n as ls cs => .element ns n as ls (if voidIn ns n || rawIn ns n then cs else joinL cs)
  | x => x

/-- The nodes with adjacent texts joined, as the HTML parser reads them. -/
def joinL : List N → List N
  | [] => []
  | x :: xs => glue (joinN x) (joinL xs)
end

theorem glue_cases (x : N) (ts : List N) :
    (∃ a b us, x = .text a ∧ ts = .text b :: us ∧ glue x ts = .text (a ++ b) :: us) ∨
      (glue x ts = x :: ts ∧ (x.isText && headIsText ts) = false) := by
  cases x with
  | text a =>
    cases ts with
    | nil => exact .inr ⟨rfl, rfl⟩
    | cons t ts =>
      cases t with
      | text b => exact .inl ⟨a, b, ts, rfl, rfl, rfl⟩
      | _ => exact .inr ⟨rfl, rfl⟩
  | _ => exact .inr ⟨rfl, rfl⟩

theorem serL_glue (x : N) (ts : List N) : serL (glue x ts) = ser x ++ serL ts := by
  rcases glue_cases x ts with ⟨a, b, us, rfl, rfl, h⟩ | ⟨h, -⟩ <;> rw [h]
  · simp [serL, ser, escText, List.append_assoc]
  · rfl

theorem clean_glue (x : N) (ts : List N) : clean (glue x ts) = cleanN x (clean ts) := by
  rcases glue_cases x ts with ⟨a, b, us, rfl, rfl, h⟩ | ⟨h, -⟩ <;> rw [h]
  · simp [clean, cleanN, push_append]
  · rfl

mutual
/-- Joining texts does not change the HTML. -/
theorem ser_join : ∀ x : N, ser (joinN x) = ser x
  | .text _ => rfl
  | .comment _ => rfl
  | .raw _ => rfl
  | .element ns n as ls cs => by
    simp only [joinN, ser]
    cases hv : voidIn ns n <;> cases hr : rawIn ns n <;> simp [serL_join cs]

theorem serL_join : ∀ xs : List N, serL (joinL xs) = serL xs
  | [] => rfl
  | x :: xs => by simp only [joinL, serL_glue, ser_join x, serL_join xs, serL]
end

mutual
/-- Joining texts does not change the nodes but for comments. -/
theorem cleanN_join : ∀ (x : N) (ts : List N), cleanN (joinN x) ts = cleanN x ts
  | .text _, _ => rfl
  | .comment _, _ => rfl
  | .raw _, _ => rfl
  | .element ns n as ls cs, ts => by
    simp only [joinN, cleanN]
    split
    · rfl
    · rw [clean_join cs]

theorem clean_join : ∀ xs : List N, clean (joinL xs) = clean xs
  | [] => rfl
  | x :: xs => by simp only [joinL, clean_glue, cleanN_join x, clean_join xs, clean]
end

/-! ## The nodes that the model of the parser reads -/

mutual
/-- A node that the model of the HTML parser can read back: `wfNode`, but texts may be adjacent. -/
def readN (c : Ctx) : N → Bool
  | .text d => !d.isEmpty && noNul d
  | .comment d => commentOK d
  | .element ns n as ls cs =>
    ls.isEmpty && elemOK c ns n && attrsOKIn ns as &&
      (if voidIn ns n then cs.isEmpty else if rawIn ns n then rawKids cs else readL (childCtx ns n) cs)
  | .raw _ => false

/-- A list of such nodes. -/
def readL (c : Ctx) : List N → Bool
  | [] => true
  | t :: ts => readN c t && readL c ts
end

theorem wf_glue {c : Ctx} {x : N} {ts : List N} (h : wfNode c x = true) (h' : wfList c ts = true) :
    wfList c (glue x ts) = true := by
  rcases glue_cases x ts with ⟨a, b, us, rfl, rfl, e⟩ | ⟨e, he⟩ <;> rw [e]
  · simp only [wfList, wfNode, Bool.and_eq_true, noNul, Bool.not_eq_true'] at h h' ⊢
    refine ⟨⟨⟨?_, ?_⟩, h'.1.2⟩, h'.2⟩
    · cases a <;> simp_all
    · have h1 := h.2; have h2 := h'.1.1.2
      simp only [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or] at h1 h2 ⊢
      exact ⟨h1, h2⟩
  · simp only [wfList, h, h', he, Bool.and_true, Bool.not_false]

mutual
theorem wf_join {c : Ctx} : ∀ {x : N}, readN c x = true → wfNode c (joinN x) = true
  | .text _, h => h
  | .comment _, h => h
  | .raw _, h => h
  | .element ns n as ls cs, h => by
    simp only [readN, Bool.and_eq_true] at h
    simp only [joinN, wfNode, h.1.1.1, h.1.1.2, h.1.2, Bool.true_and]
    have hc := h.2
    cases hv : voidIn ns n <;> cases hr : rawIn ns n <;> simp only [hv, hr, Bool.false_eq_true, ite_true, ite_false,
      Bool.or_false, Bool.or_true] at hc ⊢
    · exact wfL_join hc
    all_goals exact hc

theorem wfL_join {c : Ctx} : ∀ {xs : List N}, readL c xs = true → wfList c (joinL xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [readL, Bool.and_eq_true] at h
    exact wf_glue (wf_join h.1) (wfL_join h.2)
end

/-- The parser can also read the nodes with the added comments. -/
theorem Marks.readL {xs ys : List N} (h : Marks xs ys) : ∀ {c : Ctx}, readL c xs = true → readL c ys = true := by
  induction h with
  | nil => exact id
  | extra d hd _ ih => intro c h; simp only [Pkg00Front15.readL, readN, hd, ih h, Bool.and_self]
  | same x _ ih =>
    intro c h
    simp only [Pkg00Front15.readL, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | elem ns n as ls hn _ _ ih1 ih2 =>
    intro c h
    obtain ⟨hv, hr⟩ := commentsIn_facts hn
    simp only [Pkg00Front15.readL, readN, hv, hr, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ih1 h.1.2⟩, ih2 h.2⟩

/-- A node of the head that the parser can read back: `topNode`, but texts may be adjacent. -/
def readT : N → Bool
  | .element .html n as ls cs => readN .html (.element .html n as ls cs) ||
      (ls.isEmpty && headNames.contains n && attrsOK as && (if isVoid n then cs.isEmpty else readL .html cs))
  | t => readN .html t

theorem top_join {x : N} (h : readT x = true) : topNode (joinN x) = true := by
  unfold readT at h
  split at h
  · rename_i n as ls cs
    simp only [joinN, topNode]
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · have := wf_join h
      rw [joinN] at this
      rw [this, Bool.true_or]
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      have hr : rawIn .html n = false := (Pkg18SsrHydration02.headNames_facts n (by simpa using h2)).2.2.1
      rw [Bool.or_eq_true]
      refine .inr ?_
      simp only [h1, h2, h3, Bool.true_and, hr, Bool.or_false, voidIn]
      split
      · rename_i hv; rw [ite_eq_left hv] at h4; exact h4
      · rename_i hv; rw [ite_eq_right hv] at h4; exact wfL_join h4
  · rename_i hx
    have := wf_join h
    cases x with
    | element ns n as ls cs =>
      cases ns
      · exact absurd rfl (hx n as ls cs)
      all_goals exact this
    | _ => exact this

theorem top_glue {x : N} {ts : List N} (h : topNode x = true) (h' : topList ts = true) : topList (glue x ts) = true := by
  rcases glue_cases x ts with ⟨a, b, us, rfl, rfl, e⟩ | ⟨e, he⟩ <;> rw [e]
  · simp only [topList, topNode, wfNode, Bool.and_eq_true, noNul, Bool.not_eq_true'] at h h' ⊢
    refine ⟨⟨⟨?_, ?_⟩, h'.1.2⟩, h'.2⟩
    · cases a <;> simp_all
    · have h1 := h.2; have h2 := h'.1.1.2
      simp only [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or] at h1 h2 ⊢
      exact ⟨h1, h2⟩
  · simp only [topList, h, h', he, Bool.and_true, Bool.not_false]

theorem topL_join : ∀ {xs : List N}, xs.all readT = true → topList (joinL xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact top_glue (top_join h.1) (topL_join h.2)

theorem Marks.readT {xs ys : List N} (h : Marks xs ys) : xs.all readT = true → ys.all readT = true := by
  induction h with
  | nil => exact id
  | extra d hd _ ih => intro h; simp only [List.all_cons, Pkg00Front15.readT, readN, hd, ih h, Bool.and_self]
  | same x _ ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | elem ns n as ls hn hc _ _ ih2 =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih2 h.2⟩
    have key : ∀ {cs ds : List N}, Marks cs ds → readN .html (.element ns n as ls cs) = true →
        readN .html (.element ns n as ls ds) = true := by
      intro cs ds hc h
      have := (Marks.elem ns n as ls hn hc Marks.nil).readL (c := .html) (by simpa [Pkg00Front15.readL] using h)
      simpa [Pkg00Front15.readL] using this
    have h1 := h.1
    cases ns with
    | html =>
      simp only [Pkg00Front15.readT, Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
      rcases h1 with h1 | ⟨h1, h2⟩
      · exact .inl (key hc h1)
      · refine .inr ⟨h1, ?_⟩
        have hv : isVoid n = false := (commentsIn_facts hn).1
        simp only [hv, Bool.false_eq_true, ite_false] at h2 ⊢
        exact hc.readL h2
    | svg => exact key hc h1
    | mathml => exact key hc h1

/-! ## Parsing the result -/

/-- **Parsing the `body`** (conformance.profile.ssr, ssr.output.body, ssr.output.markers): parsing `body` as HTML and removing
    the comments gives the nodes that the document specifies, when the model of the HTML parser can read these nodes back
    (`readL`). The condition is on the specified nodes only, not on what the implementation adds. -/
theorem Is.parse_body {P : Prog} {out : Out} {w : World σ} {sc : Option (String × String)} {res : Api.RenderResult}
    (h : Is P out w sc res) (hr : readL .html out.nodes = true) :
    clean (parseHtml res.body.toList) = clean out.nodes := by
  obtain ⟨ys, h1, h2⟩ := h.body
  have hw := wfL_join (h1.readL hr)
  rw [h2, ← serL_join, serL_eq hw, parse_serialize _ hw, clean_join, h1.clean]

/-- **Parsing the `head`** (conformance.profile.ssr, ssr.output.order): `head` is the script of the hydratable values, if any,
    and a text that is parsed as the content of `svelte:head`, the last title and the styles, but for comments. -/
theorem Is.parse_head {P : Prog} {out : Out} {w : World σ} {sc : Option (String × String)} {res : Api.RenderResult}
    (h : Is P out w sc res) (hr : (out.heads ++ titleN out.title ++ styleN P w.styles).all readT = true) :
    ∃ s, res.head.toList = ((sc.map (·.1)).getD "").toList ++ s ∧
      clean (parseHtml s) = clean (out.heads ++ titleN out.title ++ styleN P w.styles) := by
  obtain ⟨ys, h1, h2⟩ := h.head
  have hw := topL_join (h1.readT hr)
  refine ⟨_, h2, ?_⟩
  rw [← serL_join, serL_top hw, Pkg18SsrHydration02.parse_top _ hw, clean_join, h1.clean]

/-- Two results of the same component have the same markup but for comments: the output does not depend on the choice of the
    markers (ssr.output.markers). -/
theorem Is.same {P : Prog} {H : Host V σ} {init : σ} {cid : Nat} {ps : List (String × V)} {o1 o2 : Out} {w1 w2 : World σ}
    {sc : Option (String × String)} {r1 r2 : Api.RenderResult} (h1 : Renders P H init cid ps (.ok o1) w1)
    (h2 : Renders P H init cid ps (.ok o2) w2) (i1 : Is P o1 w1 sc r1) (i2 : Is P o2 w2 sc r2) :
    ∃ ys zs, r1.body.toList = serL ys ∧ r2.body.toList = serL zs ∧ clean ys = clean zs := by
  obtain ⟨e, -⟩ := spec_det h1 h2
  cases e
  obtain ⟨ys, k1, k2⟩ := i1.body
  obtain ⟨zs, l1, l2⟩ := i2.body
  exact ⟨ys, zs, k2, l2, k1.clean.symm.trans l1.clean⟩

end SvelteSSR.Pkg00Front15
