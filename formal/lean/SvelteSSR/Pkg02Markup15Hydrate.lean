/-
  Annex D.7 (SvelteSSR), work package 02-markup-15: hydration of the server output.

  * `hyd_fine`: hydration of the server output of a fragment, in any client scope in which its `{#if}` blocks take the
    same branches, is no mismatch, and it claims exactly these nodes. The content of a `noscript` element is under no
    condition;
  * `noscript_step`, `noscript_hydrate` (markup.element.noscript-hydrate);
  * `input_defaults`, `input_keeps`, `textarea_text` (attr.runtime.hydration-remove-defaults).
-/
import SvelteSSR.Pkg02Markup15Nodes

namespace SvelteSSR.Pkg02Markup15

open SvelteCore SvelteRender SvelteSSR
open SvelteRender.Pkg11Bindings05 (Sane strip strip_spec El HLaws)

set_option autoImplicit false

variable {V : Type}

/-- A comment or a text. -/
def Nd.trivia : Nd → Bool
  | .comment _ | .text _ => true
  | _ => false

/-- The codes of comments. -/
def codesL (runes : Bool) (ds : List String) : List String := ds.flatMap (codesOf runes)

section steps
variable {S : MCtx V} {M : Markers} {runes : Bool} {inh own : List String} {sc : Scope V}

theorem hydL_cons {n : Nd} {ns : List Nd} {D : List DT} (hn : n.trivia = false) :
    hydL S M runes inh own sc (n :: ns) D =
      (hydN S M runes (inh ++ own) sc n D >>= fun r => hydL S M runes inh [] sc ns r.2.1 >>= fun q =>
        pure (r.1 ++ q.1, q.2.1, r.2.2 ++ q.2.2)) := by
  cases n <;> first | (cases hn; done) | (simp only [hydL])

/-- What a text run makes of the cursor: it takes the Text node there, or creates one. -/
def takeText (s : String) : List DT → List DT × List DT
  | .text i _ :: D => ([.text i s.toList], D)
  | D => (if s = "" then [] else [.fresh s.toList], D)

theorem hydL_text {ps : List TPart} {ns : List Nd} {D : List DT} :
    hydL S M runes inh own sc (.text ps :: ns) D =
      (up (textRun S.srv sc ps) >>= fun s => hydL S M runes inh (past ps own) sc ns (takeText s D).2 >>= fun q =>
        pure ((takeText s D).1 ++ q.1, q.2)) := by
  simp only [hydL]; rfl
end steps

/-! ## Hydration of server output is no mismatch -/

/-- A computation of hydration that is no mismatch and leaves the cursor at `rest`; it may throw an exception. -/
def Fine (rest : List DT) : HR V HOut → Prop
  | .ok r => r.2.1 = rest
  | .error (.err _) => True
  | .error .mismatch => False

theorem fine_up {α : Type} {rest : List DT} {x : R V α} {f : α → HR V HOut} (h : ∀ a, x = .ok a → Fine rest (f a)) :
    Fine rest (up x >>= f) := by
  cases x with
  | error e => trivial
  | ok a => exact h a rfl

theorem fine_bind {r1 rest : List DT} {x : HR V HOut} {f : HOut → HR V HOut} (hx : Fine r1 x)
    (h : ∀ r, r.2.1 = r1 → Fine rest (f r)) : Fine rest (x >>= f) := by
  cases x with
  | error e => cases e with
    | err _ => trivial
    | mismatch => cases hx
  | ok a => exact h a hx

mutual
/-- The client scope `sc'` gives the `{#if}` blocks of a node the same branches as the server scope `sc`. Nothing is
    asked of the content of a `noscript` element. -/
def Agree (S : MCtx V) (sc sc' : Scope V) : Nd → Prop
  | .el _ ns tag _ kids => isTag "noscript" ns tag = true ∨ AgreeL S sc sc' kids
  | .ifb t a b => (∀ v v', S.srv.eval sc t = .ok v → S.srv.eval sc' t = .ok v' → S.srv.truthy v = S.srv.truthy v') ∧
      AgreeL S sc sc' a ∧ AgreeL S sc sc' b
  | _ => True
/-- `Agree` for each node. -/
def AgreeL (S : MCtx V) (sc sc' : Scope V) : List Nd → Prop
  | [] => True
  | n :: ns => Agree S sc sc' n ∧ AgreeL S sc sc' ns
end

mutual
/-- No two texts of a fragment are adjacent once its comments are removed (sec-text-runs: they would be one run); `b`:
    the node before is a text. -/
def apartL (b : Bool) : List Nd → Bool
  | [] => true
  | .text _ :: ns => !b && apartL true ns
  | .comment _ :: ns => apartL b ns
  | n :: ns => apart n && apartL false ns
/-- `apartL` for the content of a node. -/
def apart : Nd → Bool
  | .el _ _ _ _ kids => apartL false kids
  | .ifb _ a b => apartL false a && apartL false b
  | _ => true
end

/-- The nodes do not start with a Text node. -/
def NoText : List DT → Prop
  | .text _ _ :: _ => False
  | _ => True

theorem loadL_append (i : Nat) (a b : List (DNode Unit)) :
    (loadL i (a ++ b)).1 = (loadL i a).1 ++ (loadL (loadL i a).2 b).1 := by
  induction a generalizing i with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append, loadL, ih]

theorem load_blk {M : Markers} {b : Branch} {c : List (DNode Unit)} (i : Nat) (rest : List DT) :
    (loadL i (blk1 M b c)).1 ++ rest =
      .comment (M.opening b) :: ((loadL i c).1 ++ .comment M.sep :: .comment M.close :: rest) := by
  simp only [blk1, List.cons_append, loadL, load1, loadL_append]; simp

section fine
variable {S : MCtx V} {M : Markers} {runes : Bool} {sc sc' : Scope V}

theorem noText_after : ∀ {ns : List Nd} {ds : List (DNode Unit)} {i : Nat} {rest : List DT}, apartL true ns = true →
    sL S M sc ns = .ok ds → NoText rest → NoText ((loadL i ds).1 ++ rest)
  | [], ds, i, rest, _, h, hr => by simp only [sL] at h; cases E.pure_ok h; exact hr
  | n :: ns, ds, i, rest, ha, h, hr => by
    simp only [sL] at h
    obtain ⟨a, h1, h⟩ := E.bind_ok h
    obtain ⟨b, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    cases n with
    | text ps => simp [apartL] at ha
    | comment d =>
      simp only [sN] at h1; cases E.pure_ok h1
      exact noText_after (by simpa [apartL] using ha) h2 hr
    | html pos e =>
      simp only [sN] at h1; peel h1; peel h1; cases E.pure_ok h1
      rw [loadL_append, List.append_assoc, load_blk]; trivial
    | ifb t x y =>
      simp only [sN] at h1; peel h1
      split at h1 <;> (peel h1; cases E.pure_ok h1; rw [loadL_append, List.append_assoc, load_blk]; trivial)
    | el pos ns' tag items kids =>
      simp only [sN] at h1; peel h1
      split at h1
      · peel h1
        split at h1
        · cases E.pure_ok h1; trivial
        · peel h1; cases E.pure_ok h1; trivial
      · peel h1; cases E.pure_ok h1; trivial

theorem closeB_ok (rest : List DT) : closeB M (.comment M.sep :: .comment M.close :: rest) = (.ok rest : HR V _) := by
  simp [closeB]

theorem rawOf_load (i : Nat) (s : String) (rest : List DT) :
    rawOf ((loadL i (if s = "" then [] else [.raw s.toList])).1 ++ .comment M.sep :: rest) =
      (s, .comment M.sep :: rest) := by
  split
  · rename_i e; subst e; rfl
  · simp [loadL, load1, rawOf]

mutual
theorem hyd_fine : ∀ {ns : List Nd} {b : Bool} {ds : List (DNode Unit)} {inh own : List String} {i : Nat}
    {rest : List DT}, sL S M sc ns = .ok ds → AgreeL S sc sc' ns → apartL b ns = true → NoText rest →
    Fine rest (hydL S M runes inh own sc' ns ((loadL i ds).1 ++ rest))
  | [], b, ds, inh, own, i, rest, h, _, _, _ => by
    simp only [sL] at h; cases E.pure_ok h; simp only [hydL]; rfl
  | n :: ns, b, ds, inh, own, i, rest, h, hg, ha, hr => by
    simp only [AgreeL] at hg
    have h0 := h
    simp only [sL] at h
    obtain ⟨x, h1, h⟩ := E.bind_ok h
    obtain ⟨y, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    by_cases ht : n.trivia = true
    · cases n with
      | comment d =>
        simp only [sN] at h1; cases E.pure_ok h1
        simp only [hydL]
        exact hyd_fine h2 hg.2 (by simpa [apartL] using ha) hr
      | text ps =>
        simp only [apartL, Bool.and_eq_true] at ha
        rw [hydL_text]
        refine fine_up fun s _ => ?_
        have hrec : ∀ j, Fine rest (hydL S M runes inh (past ps own) sc' ns ((loadL j y).1 ++ rest)) := fun j =>
          hyd_fine h2 hg.2 ha.2 hr
        simp only [sN] at h1
        obtain ⟨u, _, h1⟩ := E.bind_ok h1
        cases E.pure_ok h1
        have fin : ∀ (p : List DT) (j : Nat), Fine rest (hydL S M runes inh (past ps own) sc' ns ((loadL j y).1 ++ rest) >>= fun q =>
            pure (p ++ q.1, q.2)) := fun p j => fine_bind (hrec j) (fun r hr' => hr')
        split
        · have hn := noText_after (i := i) (rest := rest) ha.2 h2 hr
          have : takeText s ((loadL i ([] ++ y)).1 ++ rest) =
              (if s = "" then [] else [.fresh s.toList], (loadL i y).1 ++ rest) := by
            rw [List.nil_append]
            revert hn
            cases (loadL i y).1 ++ rest with
            | nil => intro _; rfl
            | cons z zs => cases z <;> intro hn <;> first | rfl | exact hn.elim
          rw [this]; exact fin _ _
        · exact fin [.text i s.toList] (i + 1)
      | html _ _ => cases ht
      | el _ _ _ _ _ => cases ht
      | ifb _ _ _ => cases ht
    · rw [Bool.not_eq_true] at ht
      have hap : apart n = true ∧ apartL false ns = true := by
        cases n <;> first | (cases ht; done) | simpa [apartL] using ha
      rw [hydL_cons ht, loadL_append, List.append_assoc]
      refine fine_bind (hydN_fine h1 hg.1 hap.1 ht) fun r hr' => ?_
      rw [hr']
      exact fine_bind (hyd_fine h2 hg.2 hap.2 hr) fun q hq => hq
theorem hydN_fine : ∀ {n : Nd} {ds : List (DNode Unit)} {ign : List String} {i : Nat} {rest : List DT},
    sN S M sc n = .ok ds → Agree S sc sc' n → apart n = true → n.trivia = false →
    Fine rest (hydN S M runes ign sc' n ((loadL i ds).1 ++ rest))
  | .text _, _, _, _, _, _, _, _, ht => by cases ht
  | .comment _, _, _, _, _, _, _, _, ht => by cases ht
  | .html pos e, ds, ign, i, rest, h, _, _, _ => by
    simp only [sN] at h; peel h
    obtain ⟨s, _, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [hydN]
    refine fine_up fun v _ => fine_up fun s' _ => ?_
    rw [load_blk]
    simp only [↓reduceIte, rawOf_load, closeB_ok]
    rfl
  | .ifb t a b, ds, ign, i, rest, h, hg, ha, _ => by
    simp only [Agree] at hg
    simp only [apart, Bool.and_eq_true] at ha
    simp only [sN] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    simp only [hydN]
    refine fine_up fun v' hv' => ?_
    have hvv := hg.1 v v' hv hv'
    have hns : ∀ rest, NoText (.comment M.sep :: rest) := fun _ => trivial
    split at h
    · rename_i htr
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      rw [load_blk]
      simp only [← hvv, htr, ↓reduceIte]
      refine fine_bind (hyd_fine hk hg.2.1 ha.1 (hns _)) fun r hr => ?_
      rw [hr, closeB_ok]; rfl
    · rename_i htr
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      rw [load_blk]
      simp only [← hvv, htr, Bool.false_eq_true, ↓reduceIte]
      refine fine_bind (hyd_fine hk hg.2.2 ha.2 (hns _)) fun r hr => ?_
      rw [hr, closeB_ok]; rfl
  | .el pos ns tag items kids, ds, ign, i, rest, h, hg, ha, _ => by
    simp only [Agree] at hg
    simp only [apart] at ha
    simp only [sN] at h; peel h
    cases hta : isTag "textarea" ns tag with
    | true =>
      have hno : isTag "noscript" ns tag = false := isTag_ne hta (by decide)
      have fin : ∀ x, Fine rest (hydN S M runes ign sc' (.el pos ns tag items kids)
          ((loadL i [.element ns (tagName ns tag).toList x [] ds]).1 ++ rest)) := by
        intro x
        simp only [hydN, loadL, load1, List.cons_append, List.nil_append, hno, hta, and_self, ↓reduceIte,
          Bool.false_eq_true]
        exact fine_up fun _ _ => fine_up fun _ _ => fine_up fun _ _ => rfl
      simp only [hta, ↓reduceIte] at h
      peel h
      split at h
      · cases E.pure_ok h
        simp only [hydN, loadL, load1, List.cons_append, List.nil_append, hno, hta, and_self, ↓reduceIte,
          Bool.false_eq_true]
        exact fine_up fun _ _ => fine_up fun _ _ => fine_up fun _ _ => rfl
      · peel h; cases E.pure_ok h
        simp only [hydN, loadL, load1, List.cons_append, List.nil_append, hno, hta, and_self, ↓reduceIte,
          Bool.false_eq_true]
        exact fine_up fun _ _ => fine_up fun _ _ => fine_up fun _ _ => rfl
    | false =>
      simp only [hta, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      cases hno : isTag "noscript" ns tag with
      | true => simp only [hydN, loadL, load1, List.cons_append, hno, and_self, ↓reduceIte]; rfl
      | false =>
        have hta' : (isHtml ns && (tagName ns tag).toList == "textarea".toList) = false := by
          rw [← hta]; unfold isTag; congr 1
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
          exact ⟨fun e => String.toList_injective e, fun e => congrArg _ e⟩
        simp only [hydN, loadL, load1, List.cons_append, List.nil_append, hno, hta, hta', and_self, ↓reduceIte,
          Bool.false_eq_true]
        refine fine_up fun _ _ => fine_up fun _ _ => fine_up fun _ _ => ?_
        have := hyd_fine (inh := ign) (own := []) (i := i + 1) (rest := []) hk
          (hg.resolve_left (by simp [hno])) ha trivial
        rw [List.append_nil] at this
        refine fine_bind this fun r hr => ?_
        rw [hr]; rfl
end
end fine

/-! ## `noscript` -/

section noscript
variable {S : MCtx V} {M : Markers} {runes : Bool}

/-- A `noscript` element at the cursor is adopted as it is, whatever its attributes, directives and content, and hydration
    goes on with the next node (markup.element.noscript-hydrate). What hydration records, among it the directives that it
    applies, is what it records of the next nodes. -/
theorem noscript_step {inh own : List String} {sc : Scope V} {pos : Nat} {ns : Ns} {tag : String} {items : List It}
    {kids post : List Nd} {i : Nat} {st : Form} {ks D : List DT} (hn : isTag "noscript" ns tag = true) :
    hydL S M runes inh own sc (.el pos ns tag items kids :: post) (.el i ns (tagName ns tag).toList st ks :: D) =
      (hydL S M runes inh [] sc post D >>= fun q => pure (.el i ns (tagName ns tag).toList st ks :: q.1, q.2)) := by
  rw [hydL_cons rfl]
  simp only [hydN, hn, and_self, ↓reduceIte]
  rfl

/-- The codes of the comments since the last node of `pre` that is neither a comment nor a text. -/
def ownAfter (runes : Bool) (own : List String) : List Nd → List String
  | [] => own
  | .comment d :: ns => ownAfter runes (own ++ codesOf runes d) ns
  | .text ps :: ns => ownAfter runes (past ps own) ns
  | _ :: ns => ownAfter runes [] ns

theorem hydL_append {inh : List String} {sc : Scope V} {post : List Nd} : ∀ {pre : List Nd} {own : List String}
    {D : List DT}, hydL S M runes inh own sc (pre ++ post) D =
      (hydL S M runes inh own sc pre D >>= fun r => hydL S M runes inh (ownAfter runes own pre) sc post r.2.1 >>= fun q =>
        pure (r.1 ++ q.1, q.2.1, r.2.2 ++ q.2.2))
  | [], own, D => by
    simp only [List.nil_append, hydL, ownAfter]
    show _ = (hydL S M runes inh own sc post D >>= _)
    cases hydL S M runes inh own sc post D <;> rfl
  | n :: pre, own, D => by
    by_cases ht : n.trivia = true
    · cases n with
      | comment d => simp only [List.cons_append, hydL, ownAfter]; exact hydL_append
      | text ps =>
        simp only [List.cons_append, hydL_text, ownAfter]
        cases up (textRun S.srv sc ps) with
        | error e => rfl
        | ok s =>
          show (hydL S M runes inh (past ps own) sc (pre ++ post) _ >>= _) = ((hydL S M runes inh (past ps own) sc pre _ >>= _) >>= _)
          rw [hydL_append]
          cases hydL S M runes inh (past ps own) sc pre (takeText s D).2 with
          | error e => rfl
          | ok r =>
            show ((hydL S M runes inh _ sc post r.2.1 >>= _) >>= _) = (hydL S M runes inh _ sc post r.2.1 >>= _)
            cases hydL S M runes inh (ownAfter runes (past ps own) pre) sc post r.2.1 with
            | error e => rfl
            | ok q => show Except.ok _ = Except.ok _; simp
      | html _ _ => cases ht
      | el _ _ _ _ _ => cases ht
      | ifb _ _ _ => cases ht
    · rw [Bool.not_eq_true] at ht
      have ho : ownAfter runes own (n :: pre) = ownAfter runes [] pre := by cases n <;> first | (cases ht; done) | rfl
      rw [List.cons_append, hydL_cons ht, hydL_cons ht, ho]
      cases hydN S M runes (inh ++ own) sc n D with
      | error e => rfl
      | ok r0 =>
        show (hydL S M runes inh [] sc (pre ++ post) _ >>= _) = ((hydL S M runes inh [] sc pre _ >>= _) >>= _)
        rw [hydL_append]
        cases hydL S M runes inh [] sc pre r0.2.1 with
        | error e => rfl
        | ok r =>
          show ((hydL S M runes inh _ sc post r.2.1 >>= _) >>= _) = (hydL S M runes inh _ sc post r.2.1 >>= _)
          cases hydL S M runes inh (ownAfter runes [] pre) sc post r.2.1 with
          | error e => rfl
          | ok q => show Except.ok _ = Except.ok _; simp

/-- **`noscript` in hydration** (markup.element.noscript-hydrate): a fragment with a `noscript` element between any
    nodes `pre` and `post` is rendered on the server and hydrated in the client scope `sc'`, in which the `{#if}` blocks
    outside the `noscript` element take the same branches. Then hydration is no mismatch and claims all nodes; and when it
    ends, the element `x` that the parser made of the `noscript` output, with its identity, attributes and content, is in
    the result between those of `pre` and of `post`, whose hydration started at the node after `x`. -/
theorem noscript_hydrate {inh own : List String} {sc sc' : Scope V} {pos : Nat} {ns : Ns} {tag : String} {items : List It}
    {kids pre post : List Nd} {ds : List (DNode Unit)} {i : Nat} {rest : List DT} {b : Bool}
    (hn : isTag "noscript" ns tag = true)
    (h : sL S M sc (pre ++ .el pos ns tag items kids :: post) = .ok ds)
    (hg : AgreeL S sc sc' (pre ++ .el pos ns tag items kids :: post))
    (ha : apartL b (pre ++ .el pos ns tag items kids :: post) = true) (hr : NoText rest) :
    Fine rest (hydL S M runes inh own sc' (pre ++ .el pos ns tag items kids :: post) ((loadL i ds).1 ++ rest)) ∧
      ∃ as ks j Da Dc, tagAttrs S ns tag items sc = .ok as ∧ sL S M sc kids = .ok ks ∧
        (loadL i ds).1 = Da ++ .el j ns (tagName ns tag).toList (born ns (tagName ns tag).toList (toD as) ks)
          (loadL (j + 1) ks).1 :: Dc ∧
        ∀ r, hydL S M runes inh own sc' (pre ++ .el pos ns tag items kids :: post) ((loadL i ds).1 ++ rest) = .ok r →
          ∃ ra rc, hydL S M runes inh own sc' pre ((loadL i ds).1 ++ rest) = .ok ra ∧
            hydL S M runes inh [] sc' post (Dc ++ rest) = .ok rc ∧
            r.1 = ra.1 ++ .el j ns (tagName ns tag).toList (born ns (tagName ns tag).toList (toD as) ks)
              (loadL (j + 1) ks).1 :: rc.1 := by
  refine ⟨hyd_fine h hg ha hr, ?_⟩
  obtain ⟨a, c, as, ks, h1, h2, h3, h4, rfl⟩ : ∃ a c as ks, sL S M sc pre = .ok a ∧ sL S M sc post = .ok c ∧
      nodeAttrs S ns tag items kids sc = .ok as ∧ sL S M sc kids = .ok ks ∧
      ds = a ++ .element ns (tagName ns tag).toList (toD as) [] ks :: c := by
    clear hg ha
    induction pre generalizing ds with
    | nil =>
      simp only [List.nil_append, sL] at h
      obtain ⟨x, hx, h⟩ := E.bind_ok h
      obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [sN, isTag_ne hn (show "noscript" ≠ "textarea" by decide), Bool.false_eq_true, ↓reduceIte] at hx
      obtain ⟨as, has, hx⟩ := E.bind_ok hx
      obtain ⟨ks, hks, hx⟩ := E.bind_ok hx
      cases E.pure_ok hx
      exact ⟨[], c, as, ks, by simp only [sL]; rfl, hc, has, hks, rfl⟩
    | cons n pre ih =>
      simp only [List.cons_append, sL] at h
      obtain ⟨x, hx, h⟩ := E.bind_ok h
      obtain ⟨y, hy, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨a, c, as, ks, h1, h2, h3, h4, rfl⟩ := ih hy
      exact ⟨x ++ a, c, as, ks, by simp only [sL, hx, h1]; rfl, h2, h3, h4, by simp⟩
  have hta' : (isHtml ns && (tagName ns tag).toList == "textarea".toList) = false := by
    rw [(isTag_name hn).2]; simp
  refine ⟨as, ks, (loadL i a).2, (loadL i a).1, (loadL (loadL ((loadL i a).2 + 1) ks).2 c).1, nodeAttrs_ok h3, h4, ?_, ?_⟩
  · rw [loadL_append]; simp only [loadL, load1, hta', Bool.false_eq_true, ↓reduceIte]
  intro r hr'
  have hap : ∀ (pre : List Nd) (b : Bool), apartL b (pre ++ .el pos ns tag items kids :: post) = true → apartL b pre = true := by
    intro pre
    induction pre with
    | nil => intros; simp [apartL]
    | cons n pre ih =>
      intro b h
      cases n <;> simp only [List.cons_append, apartL, Bool.and_eq_true] at h ⊢ <;>
        first | exact ih _ h | exact ⟨h.1, ih _ h.2⟩
  have hgp : ∀ pre : List Nd, AgreeL S sc sc' (pre ++ .el pos ns tag items kids :: post) → AgreeL S sc sc' pre := by
    intro pre
    induction pre with
    | nil => intros; trivial
    | cons n pre ih => intro h; exact ⟨h.1, ih h.2⟩
  rw [loadL_append, List.append_assoc] at hr' ⊢
  simp only [loadL, load1, hta', Bool.false_eq_true, ↓reduceIte] at hr' ⊢
  have hf := hyd_fine (runes := runes) (inh := inh) (own := own) (i := i)
    (rest := .el (loadL i a).2 ns (tagName ns tag).toList (born ns (tagName ns tag).toList (toD as) ks)
      (loadL ((loadL i a).2 + 1) ks).1 :: (loadL (loadL ((loadL i a).2 + 1) ks).2 c).1 ++ rest) h1 (hgp _ hg) (hap _ _ ha) trivial
  rw [hydL_append] at hr'
  obtain ⟨ra, hra, hr'⟩ := E.bind_ok hr'
  rw [hra] at hf
  have hf : ra.2.1 = _ := hf
  rw [hf, List.cons_append, noscript_step hn] at hr'
  obtain ⟨q, hq, hr'⟩ := E.bind_ok hr'
  cases E.pure_ok hr'
  obtain ⟨rc, hrc, hq⟩ := E.bind_ok hq
  cases E.pure_ok hq
  refine ⟨ra, rc, hra, ?_, rfl⟩
  -- the pending codes of `pre` end at the `noscript` element
  exact hrc
end noscript

end SvelteSSR.Pkg02Markup15
