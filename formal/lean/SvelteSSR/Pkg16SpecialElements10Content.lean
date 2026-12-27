/-
  Annex D.7 (SvelteSSR), package 16-special-elements-10: the text of the server output of a content is the text of
  what the client creates (svelte-element.server.rcdata).

  `dList_mount` and `dRender_mount` are `sList_mount` and `sRender_mount` (`ServerProofs.lean`) for the rendering with
  the checks of a `svelte:element`: when the client instantiates a content, the server renders it, and the text of its
  output is the text content of the nodes of the client. The names of the elements can differ in case, and the content
  of a void `svelte:element` is not on the server, so the statement is about the text and not about the nodes.
-/
import SvelteSSR.Pkg16SpecialElements10Server

namespace SvelteSSR.Pkg16SpecialElements10

open SvelteCore SvelteRender SvelteSSR
open SvelteStatic.Unified (dashedName)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} {L : Type}

mutual
/-- Every `svelte:element` that the instance shows has a valid tag name, and has no text in it if it is void. The
    content of a void `svelte:element` is on the client only (svelte-element.void). -/
def dynOK : Inst V → Bool
  | .dyn (some t) c =>
    dashedName t.toList && (if isVoid t.toList then (textL (domOfL (Inst.viewL c))).isEmpty else dynOKL c)
  | .dyn none _ => true
  | .elem _ _ _ _ cs => dynOKL cs
  | .ifb _ c => dynOKL c
  | .each items _ fb => dynOKL items && dynOKL fb
  | .item _ c => dynOKL c
  | .key _ c => dynOKL c
  | .await _ c => dynOKL c
  | .call _ c => dynOKL c
  | .comp c => dynOKL c
  | .boundary _ c => dynOKL c
  | _ => true
/-- `dynOK` of each instance. -/
def dynOKL : List (Inst V) → Bool
  | [] => true
  | x :: xs => dynOK x && dynOKL xs
end

theorem textL_append (a b : List (DNode L)) : textL (a ++ b) = textL a ++ textL b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [textL, ih]

theorem textL_blk (M : Markers) (b : Branch) (c : List (DNode L)) : textL (blk1 M b c) = textL c := by
  simp [blk1, textL, textL_append, text1]

theorem textL_root (M : Markers) (b : Branch) (c : List (DNode L)) : textL (rootOut M b c) = textL c := by
  simp [rootOut, textL, textL_append, text1]

/-- The text content of what an instance shows. -/
def itext (is : List (Inst V)) : Str := textL (domOfL (Inst.viewL is))

theorem itext_cons (x : Inst V) (xs : List (Inst V)) : itext (x :: xs) = itext [x] ++ itext xs := by
  simp [itext, Inst.viewL, domOfL_append, textL_append]

section mount
variable (P : Prog) (D : DCtx V) (hL : D.toSCtx.Lawful) (hP : progAdm P) (M : Markers) (dev : Bool)

theorem mapR_items_text {α : Type} (F : α × Nat → R V (Inst V)) (G : α → R V (Out L))
    (H : ∀ a j b, F (a, j) = .ok b → Inst.healthy b = true → dynOK b = true →
      ∃ k, G a = .ok k ∧ textL k.1 = itext [b]) :
    ∀ (xs : List α) (i : Nat) (items : List (Inst V)), mapR F (indexed xs i) = .ok items →
      Inst.healthyL items = true → dynOKL items = true →
      ∃ parts, mapR G xs = .ok parts ∧ textL (itemsOut M (parts.map (·.1))) = itext items
  | [], i, items, h, _, _ => by
    cases h; exact ⟨[], rfl, rfl⟩
  | x :: xs, i, items, h, hh, hd => by
    simp only [indexed, mapR] at h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    obtain ⟨bs, hbs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [Inst.healthyL, dynOKL, Bool.and_eq_true] at hh hd
    obtain ⟨k, hg, hk⟩ := H x i b hb hh.1 hd.1
    obtain ⟨parts, hp, he⟩ := mapR_items_text F G H xs (i + 1) bs hbs hh.2 hd.2
    refine ⟨k :: parts, ?_, ?_⟩
    · simp only [mapR, bind_ok_eq hg, bind_ok_eq hp]; rfl
    · rw [itext_cons, ← he, ← hk]
      simp [itemsOut, textL_append, textL, text1]

variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (call : List String → Scope V → List RNode → R V (Out L))
  (HM : ∀ p sc ns is, callM p sc ns = .ok is → tadmList ns = true → Inst.healthyL is = true → dynOKL is = true →
    ∀ op, ∃ k, call op sc ns = .ok k ∧ textL k.1 = itext is)
include hL hP HM

mutual
/-- **The server output of a content has the text of the client**: when the client instantiates an admissible
    content in the context of the server, and no boundary shows its `failed` snippet, the server renders the content,
    inside any open elements, and the text of its output is the text content of the nodes of the client. -/
theorem dList_mount : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V)
    (is : List (Inst V)), mList P D.srv g callM p i sc ns = .ok is → tadmList ns = true →
    Inst.healthyL is = true → dynOKL is = true →
    ∀ op, ∃ k, dList P D M dev call op sc ns = .ok k ∧ textL k.1 = itext is
  | [], _, _, _, is, h, _, _, _, _ => by cases h; exact ⟨_, rfl, rfl⟩
  | n :: ns, p, i, sc, is, h, hadm, hh, hy, op => by
    simp only [mList] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [tadmList, Bool.and_eq_true] at hadm
    simp only [Inst.healthyL, Bool.and_eq_true] at hh
    simp only [dynOKL, Bool.and_eq_true] at hy
    obtain ⟨k1, e1, t1⟩ := dNode_mount n (i :: p) sc a ha hadm.1 hh.1 hy.1 op
    obtain ⟨k2, e2, t2⟩ := dList_mount ns p (i + 1) sc b hb hadm.2 hh.2 hy.2 op
    refine ⟨(k1.1 ++ k2.1, k1.2 ++ k2.2), by simp only [dList, bind_ok_eq e1, bind_ok_eq e2]; rfl, ?_⟩
    rw [itext_cons, ← t1, ← t2, textL_append]

theorem dNode_mount : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x : Inst V),
    mNode P D.srv g callM p sc n = .ok x → tadm n = true → Inst.healthy x = true → dynOK x = true →
    ∀ op, ∃ k, dNode P D M dev call op sc n = .ok k ∧ textL k.1 = itext [x]
  | .text parts, p, sc, x, h, _, _, _, op => by
    simp only [mNode] at h
    obtain ⟨s, hs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    refine ⟨_, by simp only [dNode, bind_ok_eq hs]; rfl, ?_⟩
    by_cases he : s = ""
    · subst he; rfl
    · simp [he, itext, Inst.viewL, Inst.view, domOfL, domOf, textL, text1]
  | .html e, p, sc, x, h, _, _, _, op => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    obtain ⟨s, hs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    refine ⟨_, by simp only [dNode, bind_ok_eq hv, bind_ok_eq hs]; rfl, ?_⟩
    dsimp only
    rw [textL_blk]
    by_cases he : s = ""
    · subst he; rfl
    · simp [he, itext, Inst.viewL, Inst.view, domOfL, domOf, textL, text1]
  | .element ns tag as cs, p, sc, x, h, hadm, hh, hy, op => by
    simp only [mNode] at h
    obtain ⟨d, hd, h⟩ := E.bind_ok h
    obtain ⟨s, hs, h⟩ := E.bind_ok h
    obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [tadm, Bool.and_eq_true] at hadm
    simp only [Inst.healthy] at hh
    simp only [dynOK] at hy
    obtain ⟨k', e, t⟩ := dList_mount cs p 0 s k hk hadm.2 hh hy (enter tag op)
    refine ⟨_, by simp only [dNode, bind_ok_eq (srvData_eq D.toSCtx hL ns tag false sc hadm.1 hd), bind_ok_eq hs,
      bind_ok_eq e]; rfl, ?_⟩
    simp only [textL, text1, List.append_nil, t]
    simp [itext, Inst.viewL, Inst.view, domOfL, domOf, textL, text1]
  | .dynamic ns te as cs, p, sc, x, h, hadm, hh, hy, op => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    simp only [tadm, Bool.and_eq_true] at hadm
    cases ht : D.srv.truthy v
    · simp only [ht, Bool.false_eq_true, ite_false] at h
      cases E.pure_ok h
      exact ⟨_, dynamic_falsy P D M dev call op sc hv ht, by rw [textL_blk]; rfl⟩
    · simp only [ht, ite_true] at h
      cases hs : D.srv.string? v with
      | none => simp only [hs] at h; cases h
      | some t =>
        have hs' : tagOf D dev v = .ok t := by simp [tagOf, hs]; rfl
        simp only [hs] at h
        obtain ⟨d, hd, h⟩ := E.bind_ok h
        obtain ⟨s, hf, h⟩ := E.bind_ok h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [Inst.healthy, Inst.healthyL, Bool.and_true] at hh
        simp only [dynOK, Bool.and_eq_true] at hy
        have hsd := srvData_eq D.toSCtx hL (creationNs ns t) t true sc hadm.1 hd
        have ex : itext [.dyn (some t) [.elem (g, 0 :: p) (creationNs ns t) (normTag (creationNs ns t) t) d k]] =
            itext k := by simp [itext, Inst.viewL, Inst.view, domOfL, domOf, textL, text1]
        rw [ex]
        cases hvo : isVoid t.toList with
        | true =>
          refine ⟨_, dynamic_void P D M dev call op sc hv ht hs' hy.1 hsd hvo, ?_⟩
          have h2 := hy.2
          simp only [hvo, ite_true, List.isEmpty_iff] at h2
          have h3 : itext k = [] := by simpa [itext, Inst.viewL, Inst.view, domOfL, domOf, textL, text1] using h2
          rw [textL_blk, h3]; rfl
        | false =>
          have h2 := hy.2
          simp only [hvo, Bool.false_eq_true, ite_false, dynOKL, dynOK, Bool.and_true] at h2
          obtain ⟨k', e, t'⟩ := dList_mount cs (0 :: p) 0 s k hk hadm.2 hh h2 (t :: op)
          refine ⟨_, dynamic_ok P D M dev call op sc hv ht hs' hy.1 hsd hvo hf e, ?_⟩
          rw [textL_blk, ← t']; simp [textL, text1]
  | .ifb t c a, p, sc, x, h, hadm, hh, hy, op => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    simp only [tadm, Bool.and_eq_true] at hadm
    simp only [dNode, bind_ok_eq hv]
    cases ht : D.srv.truthy v
    · simp only [ht, Bool.false_eq_true, ite_false] at h ⊢
      obtain ⟨s, hs, h⟩ := E.bind_ok h
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [Inst.healthy] at hh; simp only [dynOK] at hy
      obtain ⟨k', e, t⟩ := dList_mount a p 0 s k hk hadm.2 hh hy op
      exact ⟨_, by simp only [bind_ok_eq hs, bind_ok_eq e]; rfl, by rw [textL_blk, t]; simp [itext, Inst.viewL, Inst.view]⟩
    · simp only [ht, ite_true] at h ⊢
      obtain ⟨s, hs, h⟩ := E.bind_ok h
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [Inst.healthy] at hh; simp only [dynOK] at hy
      obtain ⟨k', e, t⟩ := dList_mount c p 0 s k hk hadm.1 hh hy op
      exact ⟨_, by simp only [bind_ok_eq hs, bind_ok_eq e]; rfl, by rw [textL_blk, t]; simp [itext, Inst.viewL, Inst.view]⟩
  | .each coll ctx idx key body fb, p, sc, x, h, hadm, hh, hy, op => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    obtain ⟨xs, hxs, h⟩ := E.bind_ok h
    obtain ⟨scs, hscs, h⟩ := E.bind_ok h
    obtain ⟨keys, -, h⟩ := E.bind_ok h
    simp only [tadm, Bool.and_eq_true] at hadm
    simp only [dNode, bind_ok_eq hv, bind_ok_eq hxs, bind_ok_eq hscs]
    cases hd : hasDup D.srv.sameValueZero keys
    · simp only [hd, Bool.false_eq_true, ite_false] at h
      cases he : xs.isEmpty
      · simp only [he, Bool.false_eq_true, ite_false] at h ⊢
        obtain ⟨items, hitems, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [Inst.healthy, Inst.healthyL, Bool.and_true] at hh
        simp only [dynOK, dynOKL, Bool.and_true] at hy
        obtain ⟨parts, hp, hie⟩ := mapR_items_text M _ (fun s0 => do
            let s ← fragScope D.srv s0 body
            dList P D M dev call op s body) (fun a j b hb hb' hy' => by
          obtain ⟨s, hs, hb⟩ := E.bind_ok hb
          obtain ⟨c, hc, hb⟩ := E.bind_ok hb
          cases E.pure_ok hb
          simp only [Inst.healthy] at hb'
          simp only [dynOK] at hy'
          obtain ⟨k', e, t⟩ := dList_mount body _ 0 s c hc hadm.1 hb' hy' op
          exact ⟨k', by simp only [bind_ok_eq hs]; exact e, by rw [t]; simp [itext, Inst.viewL, Inst.view]⟩)
          scs 0 items hitems hh hy
        exact ⟨_, by simp only [bind_ok_eq hp]; rfl, by
          rw [textL_root, hie]; simp [itext, Inst.viewL, Inst.view]⟩
      · simp only [he, ite_true] at h ⊢
        obtain ⟨s, hs, h⟩ := E.bind_ok h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [Inst.healthy, Inst.healthyL, Bool.true_and] at hh
        simp only [dynOK, dynOKL, Bool.true_and] at hy
        obtain ⟨k', e, t⟩ := dList_mount fb (0 :: p) 0 s k hk hadm.2 hh hy op
        exact ⟨_, by simp only [bind_ok_eq hs, bind_ok_eq e]; rfl, by rw [textL_blk, t]; simp [itext, Inst.viewL, Inst.view]⟩
    · simp only [hd, ite_true] at h
      cases h
  | .key e body, p, sc, x, h, hadm, hh, hy, op => by
    simp only [mNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    obtain ⟨s, hs, h⟩ := E.bind_ok h
    obtain ⟨c, hc, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [tadm] at hadm
    simp only [Inst.healthy] at hh; simp only [dynOK] at hy
    obtain ⟨k', e, t⟩ := dList_mount body p 0 s c hc hadm hh hy op
    exact ⟨_, by simp only [dNode, bind_ok_eq hs, bind_ok_eq e]; rfl, by rw [textL_blk, t]; simp [itext, Inst.viewL, Inst.view]⟩
  | .await e pend tp tb cp cb hasCatch, p, sc, x, h, hadm, hh, hy, op => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    obtain ⟨st, hst, h⟩ := E.bind_ok h
    simp only [tadm, Bool.and_eq_true] at hadm
    simp only [dNode, bind_ok_eq hv, bind_ok_eq hst]
    cases st with
    | pending =>
      simp only at h ⊢
      obtain ⟨s, hs, h⟩ := E.bind_ok h
      obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [Inst.healthy] at hh; simp only [dynOK] at hy
      obtain ⟨k', e, t⟩ := dList_mount pend p 0 s c hc hadm.1.1 hh hy op
      exact ⟨_, by simp only [bind_ok_eq hs, bind_ok_eq e]; rfl, by rw [textL_blk, t]; simp [itext, Inst.viewL, Inst.view]⟩
    | value w =>
      simp only at h ⊢
      cases tp <;> simp only at h ⊢ <;> obtain ⟨bs, hbs, h⟩ := E.bind_ok h <;>
      simp only [bind_ok_eq hbs] <;>
      ( obtain ⟨s, hs, h⟩ := E.bind_ok h
        obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [Inst.healthy] at hh; simp only [dynOK] at hy
        obtain ⟨k', e, t⟩ := dList_mount tb p 0 s c hc hadm.1.2 hh hy op
        exact ⟨_, by simp only [bind_ok_eq hs, bind_ok_eq e]; rfl, by rw [textL_blk, t]; simp [itext, Inst.viewL, Inst.view]⟩)
    | rejected w =>
      simp only at h ⊢
      cases hasCatch
      · simp only [Bool.false_eq_true, ite_false] at h; cases h
      · simp only [ite_true] at h ⊢
        cases cp <;> simp only at h ⊢ <;> obtain ⟨bs, hbs, h⟩ := E.bind_ok h <;>
        simp only [bind_ok_eq hbs] <;>
        ( obtain ⟨s, hs, h⟩ := E.bind_ok h
          obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp only [Inst.healthy] at hh; simp only [dynOK] at hy
          obtain ⟨k', e, t⟩ := dList_mount cb p 0 s c hc hadm.2 hh hy op
          exact ⟨_, by simp only [bind_ok_eq hs, bind_ok_eq e]; rfl, by rw [textL_blk, t]; simp [itext, Inst.viewL, Inst.view]⟩)
  | .snippet _ _, p, sc, x, h, _, _, _, op => by
    simp only [mNode] at h; cases E.pure_ok h; exact ⟨_, rfl, rfl⟩
  | .constTag _ _, p, sc, x, h, _, _, _, op => by
    simp only [mNode] at h; cases E.pure_ok h; exact ⟨_, rfl, rfl⟩
  | .render f args opt, p, sc, x, h, _, hh, hy, op => by
    simp only [mNode] at h
    simp only [dNode]
    cases hl : sc.lookup f with
    | none =>
      simp only [hl] at h ⊢
      cases opt
      · simp only [Bool.false_eq_true, ite_false] at h; cases h
      · simp only [ite_true] at h ⊢; cases E.pure_ok h; exact ⟨_, rfl, rfl⟩
    | some b =>
      cases b with
      | val v =>
        simp only [hl] at h ⊢
        by_cases hc : (opt && D.srv.nullish v) = true
        · simp only [hc, ite_true] at h ⊢; cases E.pure_ok h; exact ⟨_, rfl, rfl⟩
        · simp only [hc, Bool.false_eq_true, ite_false] at h; cases h
      | snip sid clo =>
        simp only [hl] at h ⊢
        obtain ⟨vs, hvs, h⟩ := E.bind_ok h
        simp only [bind_ok_eq hvs]
        cases hd : P.snip sid with
        | none => simp only [hd] at h; cases h
        | some d =>
          simp only [hd] at h ⊢
          obtain ⟨s, hs, h⟩ := E.bind_ok h
          obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp only [Inst.healthy] at hh; simp only [dynOK] at hy
          obtain ⟨k', e, t⟩ := HM p s d.body c hc (hP.1 sid d hd) hh hy op
          exact ⟨_, by simp only [bind_ok_eq hs, bind_ok_eq e]; rfl, by rw [textL_blk, t]; simp [itext, Inst.viewL, Inst.view]⟩
  | .comp name props snips, p, sc, x, h, _, hh, hy, op => by
    simp only [mNode] at h
    obtain ⟨vals, hvals, h⟩ := E.bind_ok h
    simp only [dNode, bind_ok_eq hvals]
    cases hd : P.comp name with
    | none => simp only [hd] at h; cases h
    | some d =>
      simp only [hd] at h ⊢
      obtain ⟨s, hs, h⟩ := E.bind_ok h
      obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [Inst.healthy] at hh; simp only [dynOK] at hy
      obtain ⟨k', e, t⟩ := HM p s d.body c hc (hP.2 name d hd) hh hy op
      exact ⟨_, by simp only [bind_ok_eq hs, bind_ok_eq e]; rfl, by rw [textL_blk, t]; simp [itext, Inst.viewL, Inst.view]⟩
  | .boundary failed cs, p, sc, x, h, hadm, hh, hy, op => by
    simp only [mNode] at h
    simp only [tadm] at hadm
    split at h
    · rename_i c hin
      cases E.pure_ok h
      obtain ⟨s, hs, hk⟩ := E.bind_ok hin
      simp only [Inst.healthy, Option.isNone_none, Bool.true_and] at hh
      simp only [dynOK] at hy
      obtain ⟨k', e, t⟩ := dList_mount cs p 0 s c hk hadm hh hy op
      have hsrv : (do let s ← fragScope D.srv sc cs; dList P D M dev call op s cs : R V (Out L)) = .ok k' := by
        simp only [bind_ok_eq hs, e]
      exact ⟨_, by simp only [dNode]; rw [hsrv]; rfl, by rw [textL_blk, t]; simp [itext, Inst.viewL, Inst.view]⟩
    · split at h
      · split at h
        · obtain ⟨s, -, h⟩ := E.bind_ok h
          obtain ⟨c, -, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp [Inst.healthy] at hh
        · cases h
      · cases h
    · cases h
end

end mount

/-- `dList_mount` for a whole fragment, with the components and snippets that it renders. -/
theorem dRender_mount (P : Prog) (D : DCtx V) (hL : D.toSCtx.Lawful) (hP : progAdm P) (M : Markers) (dev : Bool)
    (g : Nat) : ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V)),
    mount P D.srv g n p sc ns = .ok is → tadmList ns = true → Inst.healthyL is = true → dynOKL is = true →
    ∀ op, ∃ k : Out L, dRender P D M dev n op sc ns = .ok k ∧ textL k.1 = itext is
  | 0, _, _, _, _, h, _, _, _, _ => by cases h
  | n + 1, p, sc, ns, is, h, hadm, hh, hy, op => by
    simp only [mount] at h
    obtain ⟨s, hs, h⟩ := E.bind_ok h
    simp only [dRender, bind_ok_eq hs]
    exact dList_mount P D hL hP M dev g (mount P D.srv g n) (dRender P D M dev n)
      (fun p sc ns is h ha hh hy op => dRender_mount P D hL hP M dev g n p sc ns is h ha hh hy op)
      ns p 0 s is h hadm hh hy op

end SvelteSSR.Pkg16SpecialElements10
