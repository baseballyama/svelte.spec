/-
  Annex D.6 (SvelteRender), package 02-markup-08: without the compile option `preserveComments`, no comment
  of a template produces a DOM node (markup.comment.removed), at any depth and after any instantiation and
  update.

  `noCL` says that a list of nodes of the core language has no comment (`encComment`) at any depth. It
  holds for everything that the lowering gives (`lower_noC`): the nodes, and the snippet bodies that it
  registers. `Shape` says what the instance of a node contains; from it, an instance made from nodes
  without comments has no `Comment` node (`made_noComment`).

  Clause references: sec-comments, sec-cleanfragmentnodes, sec-compile-options, sec-instantiatefragment.
-/
import SvelteRender.Pkg02Markup08Order

namespace SvelteRender.Pkg02Markup08

open SvelteCore SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt

variable {V : Type}

/-! ## No comment in the lowering -/

/-- Whether the tag of a lowered element is that of a comment (markup.comment.preserved). -/
def isComTag (t : String) : Bool := t.toList.head? == some '!'

mutual
/-- Whether a node of the core language has no comment, at any depth (markup.comment.removed). -/
def noC : RNode → Bool
  | .element _ t _ cs => !isComTag t && noCL cs
  | .dynamic _ _ _ cs => noCL cs
  | .ifb _ c a => noCL c && noCL a
  | .each _ _ _ _ b f => noCL b && noCL f
  | .key _ b => noCL b
  | .await _ p _ t _ c _ => noCL p && noCL t && noCL c
  | .boundary _ cs => noCL cs
  | _ => true
/-- `noC` for a list of nodes (markup.comment.removed). -/
def noCL : List RNode → Bool
  | [] => true
  | x :: xs => noC x && noCL xs
end

theorem noCL_append (a b : List RNode) : noCL (a ++ b) = (noCL a && noCL b) := by
  induction a with
  | nil => simp [noCL]
  | cons x a ih => simp [noCL, ih, Bool.and_assoc]

theorem encTag_noCom {t : String} (ht : tagOk t = true) (is : Option String) : isComTag (encTag t is) = false := by
  simp only [tagOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at ht
  have h := ht.2
  cases is with
  | none => simpa [isComTag, encTag] using h
  | some v =>
    simp only [isComTag, encTag, String.toList_ofList]
    cases hl : t.toList with
    | nil => simp
    | cons c l => rw [hl] at h; simpa using h

section
variable {cfg : Cfg} {comps : List String} {renderCall : Js → Option (String × List Js × Bool)}

/-- Every snippet body registered so far has no comment (sec-annex-d-render-core). -/
def SOk (s : LState) : Prop := ∀ p ∈ s.snippets, noCL p.2.body = true

/-- A run of the lowering that starts from `SOk` ends with `SOk`, and its result satisfies `Q`. -/
def Runs {α : Type} (m : LM α) (Q : α → Prop) : Prop := ∀ s a s', SOk s → m s = .ok (a, s') → Q a ∧ SOk s'

theorem runs_bind {α β : Type} {m : LM α} {k : α → LM β} {Q : α → Prop} {R : β → Prop} (h1 : Runs m Q)
    (h2 : ∀ a, Q a → Runs (k a) R) : Runs (m >>= k) R := by
  intro s b s' hs h
  obtain ⟨a, s1, ha, h⟩ := lm_bind h
  obtain ⟨hq, hs1⟩ := h1 s a s1 hs ha
  exact h2 a hq s1 b s' hs1 h

theorem runs_pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) : Runs (pure a) Q := by
  intro s b s' hs h'
  obtain ⟨rfl, rfl⟩ := lm_pure h'
  exact ⟨h, hs⟩

theorem runs_throw {α : Type} {e : String} {Q : α → Prop} : Runs (throw e : LM α) Q :=
  fun _ _ _ _ h => (lm_throw h).elim

theorem runs_lift {α : Type} (x : Except String α) : Runs (liftM x : LM α) (fun _ => True) := by
  intro s b s' hs h
  obtain ⟨_, rfl⟩ := lm_lift h
  exact ⟨trivial, hs⟩

theorem runs_alloc : Runs alloc (fun _ => True) := by
  intro s b s' hs h; cases h; exact ⟨trivial, hs⟩

theorem runs_register {sid : Nat} {d : SnipDef} (hd : noCL d.body = true) :
    Runs (register sid d) (fun _ => True) := by
  intro s b s' hs h; cases h
  refine ⟨trivial, fun p hp => ?_⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact hs p hp
  · rw [List.mem_singleton.mp hp]; exact hd

theorem runs_group : ∀ (l : List SnippetBlock) (acc : List (String × Nat)), Runs (allocGroup l acc) (fun _ => True)
  | [], _ => runs_pure trivial
  | _ :: l, _ => runs_bind runs_alloc (fun _ _ => runs_group l _)

theorem runs_foldr {α β : Type} (g : α → β → LM β) (Q : β → Prop) (hg : ∀ a b, Q b → Runs (g a b) Q) :
    ∀ (l : List α) (b : β), Q b → Runs (l.foldrM g b) Q
  | [], _, hb => runs_pure hb
  | x :: l, b, hb => by
    rw [List.foldrM_cons]
    exact runs_bind (runs_foldr g Q hg l b hb) (fun a ha => hg x a ha)

theorem scriptKids_noC (cs : List Node) : noCL (scriptKids cs) = true := by
  unfold scriptKids; split <;> rfl

/-- **The lowering gives no comment without `preserveComments`** (markup.comment.removed), and none for the
    server: by induction on the bound, over its four functions. -/
theorem lower_noC (hc : cfg.preserveComments = false ∨ cfg.server = true) : ∀ n,
    (∀ f p nodes, Runs (lowerFragX cfg comps renderCall n f p nodes) (fun o => noCL o = true)) ∧
    (∀ f g nodes, Runs (lowerDeclsX cfg comps renderCall n f g nodes) (fun o => noCL o = true)) ∧
    (∀ f fns nodes, Runs (lowerRunsX cfg comps renderCall n f fns nodes) (fun o => noCL o = true)) ∧
    ∀ f fns nd, Runs (lowerNodeX cfg comps renderCall n f fns nd) (fun o => noCL o = true)
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros
    · simp only [lowerFragX]; exact runs_throw
    · simp only [lowerDeclsX]; exact runs_throw
    · simp only [lowerRunsX]; exact runs_throw
    · simp only [lowerNodeX]; exact runs_throw
  | n + 1 => by
    obtain ⟨hF, hD, hR, hN⟩ := lower_noC hc n
    refine ⟨fun f p nodes => ?_, fun f g nodes => ?_, fun f fns nodes => ?_, fun f fns nd => ?_⟩
    · simp only [lowerFragX]
      split
      · exact runs_bind (Q := fun _ => True) runs_throw (fun _ _ => runs_bind (runs_group _ _) (fun _ _ =>
          runs_bind (hD _ _ _) (fun _ h1 => runs_bind (hR _ _ _) (fun _ h2 =>
            runs_pure (by rw [noCL_append, h1, h2]; rfl)))))
      · exact runs_bind (runs_group _ _) (fun _ _ => runs_bind (hD _ _ _) (fun _ h1 =>
          runs_bind (hR _ _ _) (fun _ h2 => runs_pure (by rw [noCL_append, h1, h2]; rfl))))
    · cases nodes with
      | nil => simp only [lowerDeclsX]; exact runs_pure rfl
      | cons nd rest =>
        simp only [lowerDeclsX]
        refine runs_bind (hD _ _ _) (fun tail ht => ?_)
        split
        · exact runs_pure (by simpa [noCL, noC] using ht)
        · exact runs_bind (hF _ _ _) (fun body hb => runs_bind (runs_register hb) (fun _ _ =>
            runs_pure (by simpa [noCL, noC] using ht)))
        · exact runs_pure ht
    · cases nodes with
      | nil => simp only [lowerRunsX]; exact runs_pure rfl
      | cons nd rest =>
        simp only [lowerRunsX]
        split
        · exact runs_bind (hR _ _ _) (fun tail ht => runs_pure (by simpa [noCL, noC] using ht))
        · exact runs_bind (hN _ _ _) (fun r h1 => runs_bind (hR _ _ _) (fun tail h2 =>
            runs_pure (by rw [noCL_append, h1, h2]; rfl)))
    · cases nd with
      | comment c =>
        simp only [lowerNodeX]
        rw [ite_eq_right (by rcases hc with h | h <;> simp [h])]
        exact runs_throw
      | htmlTag t => simp only [lowerNodeX]; exact runs_pure rfl
      | renderTag t =>
        simp only [lowerNodeX]
        split
        · exact runs_pure rfl
        · exact runs_throw
      | ifBlock b =>
        simp only [lowerNodeX]
        refine runs_bind (hF _ _ _) (fun alt ha => runs_foldr _ _ (fun br acc h1 => ?_) _ _ ha)
        exact runs_bind (hF _ _ _) (fun body hb => runs_pure (by simp [noCL, noC, h1, hb]))
      | eachBlock b =>
        simp only [lowerNodeX]
        exact runs_bind (hF _ _ _) (fun _ h1 => runs_bind (hF _ _ _) (fun _ h2 =>
          runs_pure (by simp [noCL, noC, h1, h2])))
      | keyBlock b =>
        simp only [lowerNodeX]
        exact runs_bind (hF _ _ _) (fun _ h1 => runs_pure (by simp [noCL, noC, h1]))
      | awaitBlock b =>
        simp only [lowerNodeX]
        exact runs_bind (hF _ _ _) (fun _ h1 => runs_bind (hF _ _ _) (fun _ h2 =>
          runs_bind (hF _ _ _) (fun _ h3 => runs_pure (by simp [noCL, noC, h1, h2, h3]))))
      | element e =>
        simp only [lowerNodeX]
        split
        · split
          · exact runs_throw
          rename_i hok
          have hok : tagOk (localName e.name (elemNs e.name fns f.encl)) = true := by simpa using hok
          split
          · have := encTag_noCom hok none
            exact runs_pure (by simpa [noCL, noC, encTag] using this)
          · refine runs_bind (runs_lift _) (fun items _ => runs_bind (runs_lift _) (fun _ _ =>
              runs_bind (runs_lift _) (fun attrs _ => ?_)))
            split
            · exact runs_bind (Q := fun k => noCL k = true) (runs_pure (scriptKids_noC _)) (fun kids hk =>
                runs_pure (by simp [noCL, noC, hk, encTag_noCom hok]))
            · exact runs_bind (hF _ _ _) (fun kids hk =>
                runs_pure (by simp [noCL, noC, hk, encTag_noCom hok]))
        · refine runs_bind (runs_lift _) (fun _ _ => runs_bind (runs_lift _) (fun _ _ =>
            runs_bind (runs_group _ _) (fun _ _ => runs_bind (hD _ _ _) (fun _ _ => ?_))))
          split
          · exact runs_bind runs_alloc (fun _ _ => runs_bind (hF _ _ _) (fun body hb =>
              runs_bind (runs_register hb) (fun _ _ => runs_pure rfl)))
          · exact runs_pure rfl
        · split
          · exact runs_throw
          · refine runs_bind (runs_lift _) (fun _ _ => ?_)
            split
            · exact runs_bind (Q := fun _ => True) runs_throw (fun _ _ => runs_bind (runs_lift _) (fun _ _ =>
                runs_bind (runs_lift _) (fun _ _ => runs_bind (hF _ _ _) (fun _ hk =>
                  runs_pure (by simp [noCL, noC, hk])))))
            · exact runs_bind (runs_lift _) (fun _ _ => runs_bind (runs_lift _) (fun _ _ =>
                runs_bind (hF _ _ _) (fun _ hk => runs_pure (by simp [noCL, noC, hk]))))
        · split
          · exact runs_throw
          · exact runs_bind (runs_group _ _) (fun _ _ => runs_bind (hD _ _ _) (fun _ _ =>
              runs_bind (hF _ _ _) (fun _ hk => runs_pure (by simp [noCL, noC, hk]))))
        · exact runs_throw
      | _ => simp only [lowerNodeX]; exact runs_throw

end

/-! ## What the instance of a node contains -/

section
variable (P : Prog) (C : RCtx V)

/-- `MadeL` in some scope (sec-instantiatefragment): whether there is a comment does not depend on the values. -/
def MadeS (ns : List RNode) (is : List (Inst V)) : Prop := ∃ s, MadeL P C s ns is

/-- What the instance of a node contains after an instantiation or an update (sec-instantiatefragment):
    the instances of the content that the node shows, each made from the nodes of a fragment of the node,
    of a snippet body or of a component. -/
inductive Shape : RNode → Inst V → Prop
  | text {ps : List TPart} {id : NodeId} {s : String} : Shape (.text ps) (.text id s)
  | html {e : Js} {id : NodeId} {v : V} {s : String} : Shape (.html e) (.raw id v s)
  | element {ns : Ns} {t : String} {as : List RAttr} {cs : List RNode} {id : NodeId} {d : EData V}
      {ks : List (Inst V)} : MadeS P C cs ks → Shape (.element ns t as cs) (.elem id ns t d ks)
  | dynNone {ns : Ns} {te : Js} {as : List RAttr} {cs : List RNode} : Shape (.dynamic ns te as cs) (.dyn none [])
  | dynSome {ns ns' : Ns} {te : Js} {as : List RAttr} {cs : List RNode} {id : NodeId} {t t' : String}
      {d : EData V} {ks : List (Inst V)} : MadeS P C cs ks →
      Shape (.dynamic ns te as cs) (.dyn (some t) [.elem id ns' t' d ks])
  | ifb {t : Js} {c a : List RNode} {b : Bool} {ks : List (Inst V)} : MadeS P C (if b then c else a) ks →
      Shape (.ifb t c a) (.ifb b ks)
  | each {coll : Js} {ctx : Option Js} {idx : Option String} {key : Option Js} {body fb : List RNode}
      {items fbI : List (Inst V)} {on : Bool} : (∀ x ∈ items, ∃ k c, x = .item k c ∧ MadeS P C body c) →
      (fbI = [] ∨ MadeS P C fb fbI) → Shape (.each coll ctx idx key body fb) (.each items on fbI)
  | key {e : Js} {body : List RNode} {k : V} {ks : List (Inst V)} : MadeS P C body ks →
      Shape (.key e body) (.key k ks)
  | await {e : Js} {p tb cb : List RNode} {tp cp : Option Js} {h : Bool} {b : Nat} {ks : List (Inst V)} :
      (MadeS P C p ks ∨ MadeS P C tb ks ∨ MadeS P C cb ks) → Shape (.await e p tp tb cp cb h) (.await b ks)
  | none {n : RNode} : Shape n .none
  | call {fn : String} {args : List Js} {o : Bool} {sid : Nat} {d : SnipDef} {ks : List (Inst V)} :
      P.snip sid = some d → MadeS P C d.body ks → Shape (.render fn args o) (.call sid ks)
  | comp {name : String} {props : List (String × AVal)} {sn : List (String × Nat)} {d : CompDef}
      {ks : List (Inst V)} : P.comp name = some d → MadeS P C d.body ks → Shape (.comp name props sn) (.comp ks)
  | boundary {fl : Option Nat} {cs : List RNode} {f : Option V} {ks : List (Inst V)} :
      (MadeS P C cs ks ∨ ∃ sid d, P.snip sid = some d ∧ MadeS P C d.body ks) →
      Shape (.boundary fl cs) (.boundary f ks)

variable {P C}

theorem mList_s {g f : Nat} (ns : List RNode) {p : List Nat} {i : Nat} {sc : Scope V} {is : List (Inst V)}
    (h : mList P C g (mount P C g f) p i sc ns = .ok is) : MadeS P C ns is := ⟨_, mList_made ns h⟩

theorem uList_s {g f : Nat} (ns : List RNode) {p : List Nat} {i : Nat} {sc : Scope V} {xs is : List (Inst V)}
    (h : uList P C g (mount P C g f) (update P C g f) p i sc ns xs = .ok is) : MadeS P C ns is :=
  ⟨_, uList_made ns h⟩

theorem mount_s {g n : Nat} {p : List Nat} {sc : Scope V} {ns : List RNode} {is : List (Inst V)}
    (h : mount P C g n p sc ns = .ok is) : MadeS P C ns is := (mount_made h).imp fun _ h => h.2

theorem update_s {g n : Nat} {p : List Nat} {sc : Scope V} {ns : List RNode} {xs is : List (Inst V)}
    (h : update P C g n p sc ns xs = .ok is) : MadeS P C ns is := (update_made h).imp fun _ h => h.2

theorem mNode_shape {g f : Nat} {p : List Nat} {sc : Scope V} (n : RNode) {x : Inst V}
    (h : mNode P C g (mount P C g f) p sc n = .ok x) : Shape P C n x := by
  cases n <;> simp only [mNode] at h
  case text ps => obtain ⟨s, _, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .text
  case html e => peel h; peel h; cases E.pure_ok h; exact .html
  case element ns t as cs =>
    peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .element (mList_s _ hk)
  case dynamic ns te as cs =>
    peel h
    split at h
    · split at h
      · peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .dynSome (mList_s _ hk)
      · cases h
    · cases E.pure_ok h; exact .dynNone
  case ifb t c a =>
    peel h
    split at h <;>
    · peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .ifb (mList_s _ hk)
  case each coll ctx idx key body fb =>
    peel h; peel h; peel h; peel h
    split at h
    · cases h
    · split at h
      · peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
        exact .each (by simp) (.inr (mList_s _ hk))
      · obtain ⟨items, hi, h⟩ := E.bind_ok h; cases E.pure_ok h
        refine .each (mapR_forall _ (fun x => ∃ k c, x = .item k c ∧ MadeS P C body c) (fun a b hb => ?_) _ _ hi)
          (.inl rfl)
        peel hb; obtain ⟨c, hc, hb⟩ := E.bind_ok hb; cases E.pure_ok hb
        exact ⟨_, c, rfl, mList_s _ hc⟩
  case key e body =>
    peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .key (mList_s _ hk)
  case await e pend tp tb cp cb hasCatch =>
    peel h
    obtain ⟨st, -, h⟩ := E.bind_ok h
    cases st <;> simp only at h
    · peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .await (.inl (mList_s _ hk))
    · cases tp <;>
      · peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
        exact .await (.inr (.inl (mList_s _ hk)))
    · split at h
      · cases cp <;>
        · peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
          exact .await (.inr (.inr (mList_s _ hk)))
      · cases h
  case snippet a b => cases E.pure_ok h; exact .none
  case constTag a b => cases E.pure_ok h; exact .none
  case render fn args o =>
    split at h
    · peel h
      split at h
      · rename_i d hd
        peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .call hd (mount_s hk)
      · cases h
    · split at h
      · cases E.pure_ok h; exact .none
      · cases h
    · split at h
      · cases E.pure_ok h; exact .none
      · cases h
  case comp name props sn =>
    peel h
    split at h
    · rename_i d hd
      peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .comp hd (mount_s hk)
    · cases h
  case boundary fl cs =>
    split at h
    · rename_i c hin
      cases E.pure_ok h
      peel hin
      exact .boundary (.inl (mList_s _ hin))
    · split at h
      · split at h
        · rename_i d hd
          peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
          exact .boundary (.inr ⟨_, d, hd, mount_s hk⟩)
        · cases h
      · cases h
    · cases h

theorem uNode_shape {g f : Nat} {p : List Nat} {sc : Scope V} (n : RNode) {x y : Inst V}
    (h : uNode P C g (mount P C g f) (update P C g f) p sc n y = .ok x) : Shape P C n x := by
  cases n
  case text ps =>
    obtain ⟨id, s, rfl, _⟩ := made_text (.inr ⟨_, _, _, _, h⟩); exact .text
  case html e =>
    cases y <;> simp only [uNode] at h
    case raw => peel h; peel h; split at h <;> (cases E.pure_ok h; exact .html)
    all_goals cases h
  case element ns t as cs =>
    obtain ⟨id, d, ks, _, rfl, _, _, hk⟩ := made_element (.inr ⟨_, _, _, _, h⟩); exact .element ⟨_, hk⟩
  case dynamic ns te as cs =>
    cases y <;> simp only [uNode] at h
    case dyn cur c =>
      peel h
      split at h
      · split at h
        · split at h
          · split at h
            · peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .dynSome (uList_s _ hk)
            · peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .dynSome (mList_s _ hk)
          · peel h; peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .dynSome (mList_s _ hk)
        · cases h
      · cases E.pure_ok h; exact .dynNone
    all_goals cases h
  case ifb t c a =>
    cases y <;> simp only [uNode] at h
    case ifb b0 k0 =>
      peel h
      split at h <;>
      · peel h
        split at h <;>
        · obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
          exact .ifb (by first | exact uList_s _ hk | exact mList_s _ hk)
    all_goals cases h
  case each coll ctx idx key body fb =>
    cases y <;> simp only [uNode] at h
    case each items0 on0 fb0 =>
      peel h; peel h; peel h; peel h
      split at h
      · cases h
      · split at h
        · peel h
          split at h <;>
          · obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
            exact .each (by simp) (.inr (by first | exact uList_s _ hk | exact mList_s _ hk))
        · obtain ⟨items, hi, h⟩ := E.bind_ok h; cases E.pure_ok h
          refine .each (mapR_forall _ (fun x => ∃ k c, x = .item k c ∧ MadeS P C body c) (fun a b hb => ?_) _ _ hi)
            (.inl rfl)
          peel hb
          split at hb <;>
          · obtain ⟨c, hc, hb⟩ := E.bind_ok hb; cases E.pure_ok hb
            exact ⟨_, c, rfl, by first | exact uList_s _ hc | exact mList_s _ hc⟩
    all_goals cases h
  case key e body =>
    cases y <;> simp only [uNode] at h
    case key k0 c0 =>
      peel h; peel h
      split at h <;>
      · obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
        exact .key (by first | exact uList_s _ hk | exact mList_s _ hk)
    all_goals cases h
  case await e pend tp tb cp cb hasCatch =>
    cases y <;> simp only [uNode] at h
    case await b0 c0 =>
      peel h
      obtain ⟨st, -, h⟩ := E.bind_ok h
      cases st <;> simp only at h
      · peel h
        split at h <;>
        · obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
          exact .await (.inl (by first | exact uList_s _ hk | exact mList_s _ hk))
      · cases tp <;>
        · peel h; peel h
          split at h <;>
          · obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
            exact .await (.inr (.inl (by first | exact uList_s _ hk | exact mList_s _ hk)))
      · split at h
        · cases cp <;>
          · peel h; peel h
            split at h <;>
            · obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
              exact .await (.inr (.inr (by first | exact uList_s _ hk | exact mList_s _ hk)))
        · cases h
    all_goals cases h
  case snippet a b => rw [made_decl (.inr ⟨_, _, rfl⟩) (.inr ⟨_, _, _, _, h⟩)]; exact .none
  case constTag a b => rw [made_decl (.inl ⟨_, _, rfl⟩) (.inr ⟨_, _, _, _, h⟩)]; exact .none
  case render fn args o =>
    simp only [uNode] at h
    split at h
    · peel h
      split at h
      · rename_i d hd
        peel h
        split at h
        · split at h <;>
          · obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
            exact .call hd (by first | exact update_s hk | exact mount_s hk)
        · obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .call hd (mount_s hk)
      · cases h
    · split at h
      · cases E.pure_ok h; exact .none
      · cases h
    · split at h
      · cases E.pure_ok h; exact .none
      · cases h
  case comp name props sn =>
    cases y <;> simp only [uNode] at h
    case comp c0 =>
      peel h
      split at h
      · rename_i d hd
        peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .comp hd (update_s hk)
      · cases h
    all_goals cases h
  case boundary fl cs =>
    cases y
    case boundary f0 c0 =>
      cases f0 <;> simp only [uNode] at h
      · split at h
        · rename_i c hin
          cases E.pure_ok h
          peel hin
          exact .boundary (.inl (uList_s _ hin))
        · split at h
          · split at h
            · rename_i d hd
              peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
              exact .boundary (.inr ⟨_, d, hd, mount_s hk⟩)
            · cases h
          · cases h
        · cases h
      · split at h
        · split at h
          · rename_i d hd
            peel h
            split at h
            · rename_i c hc
              cases E.pure_ok h
              exact .boundary (.inr ⟨_, d, hd, update_s hc⟩)
            · peel h; obtain ⟨k, hk, h⟩ := E.bind_ok h; cases E.pure_ok h
              exact .boundary (.inr ⟨_, d, hd, mount_s hk⟩)
            · cases h
          · cases h
        · cases h
    all_goals (simp only [uNode] at h; cases h)

/-- What the instance of a node contains, after an instantiation or an update (sec-instantiatefragment). -/
theorem made_shape {sc : Scope V} {n : RNode} {x : Inst V} (h : Made P C sc n x) : Shape P C n x := by
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩
  · exact mNode_shape n h
  · exact uNode_shape n h

theorem madeL_mem {sc : Scope V} : ∀ {ns : List RNode} {is : List (Inst V)}, MadeL P C sc ns is → noCL ns = true →
    ∀ x ∈ is, ∃ n, Made P C sc n x ∧ noC n = true
  | _, _, .nil, _, x, hx => by cases hx
  | _, _, .cons h hr, hn, x, hx => by
    simp only [noCL, Bool.and_eq_true] at hn
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, h, hn.1⟩
    · exact madeL_mem hr hn.2 x hx

/-! ## No `Comment` node in the DOM -/

mutual
/-- Whether a DOM node is not a comment and contains none, in its children and in its template contents
    (markup.comment.removed). -/
def noComment : DomNode V → Bool
  | .comment _ _ => false
  | .elem _ _ _ _ _ cs ts => noCommentL cs && noCommentL ts
  | _ => true
/-- `noComment` for a list of nodes (markup.comment.removed). -/
def noCommentL : List (DomNode V) → Bool
  | [] => true
  | x :: xs => noComment x && noCommentL xs
end

theorem noCommentL_append (a b : List (DomNode V)) : noCommentL (a ++ b) = (noCommentL a && noCommentL b) := by
  induction a with
  | nil => simp [noCommentL]
  | cons x a ih => simp [noCommentL, ih, Bool.and_assoc]

theorem dec_noCom {t : String} (h : isComTag t = false) : ∃ tag is, decTag t = .elem tag is := by
  unfold decTag
  split
  · rename_i ds he; simp [isComTag, he] at h
  · split
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩

/-- Every snippet body and component body of the program has no comment (markup.comment.removed). -/
def ProgNoC (P : Prog) : Prop :=
  (∀ sid d, P.snip sid = some d → noCL d.body = true) ∧ ∀ name d, P.comp name = some d → noCL d.body = true

mutual
theorem made_noComment (hP : ProgNoC P) {sc : Scope V} : ∀ (x : Inst V) (n : RNode), Made P C sc n x → noC n = true →
    noCommentL (dom x) = true
  | .text .., _, _, _ => rfl
  | .raw .., _, _, _ => rfl
  | .none, _, _, _ => rfl
  | .elem id ns t d ks, n, h, hn => by
    cases made_shape h with
    | element hk =>
      simp only [noC, Bool.and_eq_true, Bool.not_eq_true'] at hn
      have ih := madeL_noComment hP ks _ hk hn.2
      obtain ⟨tag, is, he⟩ := dec_noCom hn.1
      simp only [dom, mkNode, he]
      split <;> simp [noCommentL, noComment, ih]
  | .ifb b ks, n, h, hn => by
    cases made_shape h with
    | ifb hk =>
      simp only [noC, Bool.and_eq_true] at hn
      exact madeL_noComment hP ks _ hk (by split <;> simp [hn])
  | .each items on fb, n, h, hn => by
    cases made_shape h with
    | each hi hf =>
      simp only [noC, Bool.and_eq_true] at hn
      simp only [dom, noCommentL_append, Bool.and_eq_true]
      refine ⟨items_noComment hP items _ hi hn.1, ?_⟩
      rcases hf with rfl | hf
      · rfl
      · exact madeL_noComment hP fb _ hf hn.2
  | .item k c, n, h, hn => by cases made_shape h
  | .key k ks, n, h, hn => by
    cases made_shape h with
    | key hk => exact madeL_noComment hP ks _ hk (by simpa [noC] using hn)
  | .await b ks, n, h, hn => by
    cases made_shape h with
    | await hk =>
      simp only [noC, Bool.and_eq_true] at hn
      rcases hk with hk | hk | hk
      · exact madeL_noComment hP ks _ hk hn.1.1
      · exact madeL_noComment hP ks _ hk hn.1.2
      · exact madeL_noComment hP ks _ hk hn.2
  | .call sid ks, n, h, hn => by
    cases made_shape h with
    | call hd hk => exact madeL_noComment hP ks _ hk (hP.1 _ _ hd)
  | .comp ks, n, h, hn => by
    cases made_shape h with
    | comp hd hk => exact madeL_noComment hP ks _ hk (hP.2 _ _ hd)
  | .dyn t [], n, h, hn => rfl
  | .dyn t (.elem id ns t' d ks :: []), n, h, hn => by
    cases made_shape h with
    | dynSome hk =>
      have ih := madeL_noComment hP ks _ hk (by simpa [noC] using hn)
      simp [dom, noCommentL, noComment, ih]
  | .dyn t (x :: y :: r), n, h, hn => by cases made_shape h
  | .dyn t [.text ..], n, h, hn => by cases made_shape h
  | .dyn t [.raw ..], n, h, hn => by cases made_shape h
  | .dyn t [.none], n, h, hn => by cases made_shape h
  | .dyn t [.ifb ..], n, h, hn => by cases made_shape h
  | .dyn t [.each ..], n, h, hn => by cases made_shape h
  | .dyn t [.item ..], n, h, hn => by cases made_shape h
  | .dyn t [.key ..], n, h, hn => by cases made_shape h
  | .dyn t [.await ..], n, h, hn => by cases made_shape h
  | .dyn t [.call ..], n, h, hn => by cases made_shape h
  | .dyn t [.comp ..], n, h, hn => by cases made_shape h
  | .dyn t [.dyn ..], n, h, hn => by cases made_shape h
  | .dyn t [.boundary ..], n, h, hn => by cases made_shape h
  | .boundary f ks, n, h, hn => by
    cases made_shape h with
    | boundary hk =>
      rcases hk with hk | ⟨sid, d, hd, hk⟩
      · exact madeL_noComment hP ks _ hk (by simpa [noC] using hn)
      · exact madeL_noComment hP ks _ hk (hP.1 _ _ hd)
theorem madeL_noComment (hP : ProgNoC P) : ∀ (is : List (Inst V)) (ns : List RNode), MadeS P C ns is →
    noCL ns = true → noCommentL (domL is) = true
  | [], _, _, _ => rfl
  | x :: xs, _, ⟨s, .cons h hr⟩, hn => by
    simp only [noCL, Bool.and_eq_true] at hn
    simp only [domL, noCommentL_append, Bool.and_eq_true]
    exact ⟨made_noComment hP x _ h hn.1, madeL_noComment hP xs _ ⟨s, hr⟩ hn.2⟩
theorem items_noComment (hP : ProgNoC P) : ∀ (is : List (Inst V)) (body : List RNode),
    (∀ x ∈ is, ∃ k c, x = .item k c ∧ MadeS P C body c) → noCL body = true → noCommentL (domL is) = true
  | [], _, _, _ => rfl
  | .item k c :: xs, body, h, hn => by
    simp only [domL, dom, noCommentL_append, Bool.and_eq_true]
    refine ⟨?_, items_noComment hP xs body (fun y hy => h y (List.mem_cons_of_mem _ hy)) hn⟩
    obtain ⟨_, _, he, hc⟩ := h _ (List.mem_cons_self ..)
    cases he
    exact madeL_noComment hP c body hc hn
  | .text .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .raw .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .none :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .elem .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .ifb .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .each .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .key .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .await .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .call .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .comp .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .dyn .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .boundary .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
end

end

/-! ## The program -/

section
variable {cfg : Cfg}

/-- Lowers the components of a program (sec-component-instantiation), each with its template and the props
    that it declares: the program that the command runs. -/
def lowerAllX (cfg : Cfg) (names : List String) (renderCall : Js → Option (String × List Js × Bool)) :
    List (String × List (String × Option Js) × List Node) → LM (List (String × CompDef))
  | [] => pure []
  | (name, props, fragment) :: rest => do
    let body ← lowerComponentX cfg names renderCall fragment
    let tail ← lowerAllX cfg names renderCall rest
    pure ((name, { props := props, body := body }) :: tail)

/-- The program of a list of components (sec-annex-d-render-core). -/
def progOf (cfg : Cfg) (renderCall : Js → Option (String × List Js × Bool))
    (comps : List (String × List (String × Option Js) × List Node)) : Except String Prog := do
  let (cs, st) ← (lowerAllX cfg (comps.map (·.1)) renderCall comps).run {}
  pure { snippets := st.snippets, comps := cs }

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {a : α} {b : β},
    l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by cases h
  | (a', b') :: l, a, b, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i he; cases h; rw [eq_of_beq he]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem progOf_noC {renderCall : Js → Option (String × List Js × Bool)}
    {comps : List (String × List (String × Option Js) × List Node)} {P : Prog}
    (hc : cfg.preserveComments = false ∨ cfg.server = true) (h : progOf cfg renderCall comps = .ok P) :
    ProgNoC P := by
  have key : ∀ (l : List (String × List (String × Option Js) × List Node)) (names : List String),
      Runs (lowerAllX cfg names renderCall l) (fun o => ∀ p ∈ o, noCL p.2.body = true) := by
    intro l names
    induction l with
    | nil => exact runs_pure (by simp)
    | cons c l ih =>
      obtain ⟨name, props, fragment⟩ := c
      simp only [lowerAllX, lowerComponentX]
      refine runs_bind ((lower_noC hc 100000).1 _ _ _) (fun body hb => runs_bind ih (fun tail ht => runs_pure ?_))
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hb
      · exact ht p hp
  unfold progOf at h
  obtain ⟨⟨cs, st⟩, h1, h⟩ := E.bind_ok h
  cases E.pure_ok h
  obtain ⟨hcs, hst⟩ := key _ _ {} cs st (fun p hp => by cases hp) h1
  exact ⟨fun sid d hd => hst _ (lookup_mem hd), fun name d hd => hcs _ (lookup_mem hd)⟩

/-- **Without `preserveComments`, comments produce no DOM node** (markup.comment.removed): for every program
    and every component of it, whatever comments its templates, snippets and children have, the DOM of an
    instance has no `Comment` node at any depth, after `mount` and after every `update`. (`{@html}` markup
    is not part of the template; its nodes are the `raw` ones.) -/
theorem comments_removed {renderCall : Js → Option (String × List Js × Bool)}
    {comps : List (String × List (String × Option Js) × List Node)} {P : Prog} {C : RCtx V}
    (hc : cfg.preserveComments = false) (h : progOf cfg renderCall comps = .ok P) {name : String} {d : CompDef}
    (hd : P.comp name = some d) {is : List (Inst V)}
    (hm : (∃ g n p sc, mount P C g n p sc d.body = .ok is) ∨
      ∃ g n p sc xs, update P C g n p sc d.body xs = .ok is) :
    noCommentL (domL is) = true := by
  have hP := progOf_noC (.inl hc) h
  have hb : noCL d.body = true := hP.2 _ _ hd
  rcases hm with ⟨_, _, _, _, hm⟩ | ⟨_, _, _, _, _, hm⟩
  · exact madeL_noComment hP is _ (mount_s hm) hb
  · exact madeL_noComment hP is _ (update_s hm) hb

/-- **Comments are removed before white space processing** (markup.comment.removed): cleaning a fragment is
    cleaning the fragment without its comments, so the text nodes around a comment are neighbours. -/
theorem comments_first (c : Markup.WCtx) (hc : c.preserveComments = false) (ns : List Node) :
    cleanN c ns = cleanN c (ns.filter (fun n => match n with | .comment _ => false | _ => true)) := by
  have h : step1N c ns = step1N c (ns.filter (fun n => match n with | .comment _ => false | _ => true)) := by
    unfold step1N
    rw [List.filter_filter]
    apply List.filter_congr
    intro n _
    cases n <;> simp [proj, hc]
  unfold cleanN
  rw [h]

end

end SvelteRender.Pkg02Markup08
