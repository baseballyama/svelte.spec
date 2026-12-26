/-
  Annex D.7 (SvelteSSR), package 16-special-elements-07: the requirements svelte-head.title.server, svelte-head.hydrate,
  svelte-head.hydrate.missing, svelte-window.no-output, svelte-window.server, svelte-document.server and svelte-body.server.
-/
import SvelteSSR.Pkg16SpecialElements07Hydrate
import SvelteSSR.Pkg16SpecialElements07Drop
import SvelteSSR.RoundTrip

namespace SvelteSSR.Pkg16SpecialElements07

/-! ## The server -/

/-- **svelte-head.title.server**: for expressions that may do anything (any oracle), the head of the result is the content of the
    `svelte:head` elements, which has nothing of a title element, and then only the title element rendered last
    (`hist` are the texts of the title elements that the render reached, in their order): `<title>`, the escaped text and
    `</title>`; without a title element there is no title. -/
theorem title_server {σ : Type} (O : Orc σ) (h : Str) (body : List Node) (o : σ) {r : Res} {s : SSt σ} (e : render O h body o = (.ok r, s)) :
    r.title = s.hist.getLast? ∧ r.head = serList (r.out.heads.flatMap headBlock) ++ (match s.hist.getLast? with | some t => titleHtml t | none => []) := by
  have hl := srvN_last O (.comp h body) { o := o } rfl
  simp only [render] at e
  rcases hs : srvN O (.comp h body) { o := o } with ⟨x | x, s'⟩
  · rw [hs] at e; cases e
  · rw [hs] at e hl
    simp only [Prod.mk.injEq, Except.ok.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only at hl
    exact ⟨hl, by simp only [hl]; cases s'.hist.getLast? <;> rfl⟩

/-- **svelte-head.title.server**, for expressions with values: the title elements are rendered in the order of
    sec-svelte-head-order (`Out.titles`), the text is that of their parts with ToString, and the content of the `svelte:head` elements
    is what the template has there apart from title elements. -/
theorem title_server_values (E : Env) (h : Str) (body : List Node) : ∃ r s, render E.orc h body () = (.ok r, s) ∧
    r.out = (outN E (.comp h body)).srv ∧ s.hist = (outN E (.comp h body)).titles ∧ r.title = (outN E (.comp h body)).titles.getLast? := by
  have g := srvN_pure E (.comp h body) { o := () }
  have hh : (SSt.push { o := () } (outN E (.comp h body)).titles).hist = (outN E (.comp h body)).titles := by rw [push_hist]; rfl
  rcases e : render E.orc h body () with ⟨x, s⟩
  have e' := e
  simp only [render, g] at e'
  cases e'
  exact ⟨_, _, rfl, rfl, hh, by rw [(title_server _ _ _ _ e).1, hh]⟩

/-- The escaped title text has no `<`, so `</title>` ends it. -/
theorem title_escaped (t : Str) : '<' ∉ escText t := by
  intro h
  simp only [escText, List.mem_flatMap] at h
  obtain ⟨c, -, h⟩ := h
  revert h
  simp only [escTextC]
  split
  · decide
  · split
    · decide
    · split
      · decide
      · rename_i h2 _; intro h; exact h2 (List.mem_singleton.1 h).symm

/-- **The text of the title is the title text**: the escaped text is read as the characters of the title text, one for each, whatever it contains.
    (The tokenizer is that of text; in a `title` element HTML reads character references in the same way, and differs only after a `<`,
    which `title_escaped` excludes.) -/
theorem title_text (t : Str) : run .data (escText t) = t.map .char := tokens_escText t

/-- **svelte-window.server, svelte-document.server, svelte-body.server**: a render of a template is, for expressions that may
    do anything, the render of the template without its `svelte:window`, `svelte:document` and `svelte:body` elements: the same
    result, that is the same body and head or the same exception, and the same final state of the user code. So nothing is output for these
    elements, and no expression of them is evaluated: an evaluation could change the state or throw. -/
theorem glob_server {σ : Type} (O : Orc σ) (h : Str) (body : List Node) (o : σ) : render O h (dropL body) o = render O h body o := by
  have : srvN O (.comp h (dropL body)) = srvN O (.comp h body) := by simp only [srvN, srvH_drop, srvL_drop]
  simp only [render, this]

/-- Two templates that differ only in these elements, their attributes and their expressions have the same render. -/
theorem glob_server_any {σ : Type} (O : Orc σ) (h : Str) {body body' : List Node} (e : dropL body = dropL body') (o : σ) :
    render O h body o = render O h body' o := by rw [← glob_server, e, glob_server]

/-- **svelte-window.no-output**: templates that differ only in `svelte:window`, `svelte:document` and `svelte:body` elements give the
    same document, node by node, when they are mounted or hydrated, and after any flushes; and the same HTML on the server. -/
theorem no_output (E : Env) (h : Str) {body body' : List Node} (e : dropL body = dropL body') (P : Doc) (n : Nat) (Es : List Env) :
    ((mount E h body P n).updates Es).doc = ((mount E h body' P n).updates Es).doc ∧
    ((hydrate E h body P n).updates Es).doc = ((hydrate E h body' P n).updates Es).doc ∧
    (hydrate E h body P n).warned = (hydrate E h body' P n).warned ∧
    render E.orc h body () = render E.orc h body' () := by
  have m : ∀ b, ((mount E h b P n).updates Es).doc = ((mount E h (dropL b) P n).updates Es).doc := fun b => by rw [mount_drop, updates_drop]; rfl
  have y : ∀ b, ((hydrate E h b P n).updates Es).doc = ((hydrate E h (dropL b) P n).updates Es).doc := fun b => by rw [hydrate_drop, updates_drop]; rfl
  have w : ∀ b, (hydrate E h b P n).warned = (hydrate E h (dropL b) P n).warned := fun b => by rw [hydrate_drop]; rfl
  exact ⟨by rw [m body, m body', e], by rw [y body, y body', e], by rw [w body, w body', e], glob_server_any _ h e ()⟩

/-! ## A page that shows an instance -/

/-- The document of the page `W` shows, for the values of `E`, an instance of the component `h`: its nodes are in the target between
    `a` and `b`, and the contents of its `svelte:head` elements are in the slots `lay` of `document.head`. -/
structure Live (h : Str) (body : List Node) (lay : List Slot) (a b : List DN) (E : Env) (W : World) : Prop where
  lay : Layout lay a b W.doc (view W.inst) W.next
  is : Is E W.inst fun E => outN E (.comp h body)

/-- Head content from slots with different numbers. -/
theorem look_perm : ∀ (S : List Seg) (l : List Nat), l.Nodup → (S.map (·.1)).Nodup → (∀ g ∈ S, g.1 ∈ l) → (l.flatMap (look S)).Perm (S.flatMap (·.2))
  | [], l, _, _, _ => by
    have : l.flatMap (look []) = [] := by simp [look]
    rw [this]; exact .refl _
  | g :: S, l, h1, h2, h3 => by
    rw [List.map_cons, List.nodup_cons] at h2
    have ih := look_perm S l h1 h2.2 fun f hf => h3 f (.tail _ hf)
    have key : ∀ l : List Nat, (l.flatMap (look (g :: S))).Perm ((l.flatMap fun a => if g.1 = a then g.2 else []) ++ l.flatMap (look S)) := by
      intro l
      induction l with
      | nil => exact .refl _
      | cons a l ih =>
        have e : look (g :: S) a = (if g.1 = a then g.2 else []) ++ look S a := by simp [look]
        simp only [List.flatMap_cons, e, List.append_assoc]
        refine List.Perm.append_left _ ?_
        refine (List.Perm.append_left _ ih).trans ?_
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
    have one : ∀ l : List Nat, l.Nodup → (l.flatMap fun a => if g.1 = a then g.2 else []) = if g.1 ∈ l then g.2 else [] := by
      intro l nd
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.nodup_cons] at nd
        rw [List.flatMap_cons, ih nd.2]
        by_cases h : g.1 = a
        · have : g.1 ∉ l := h ▸ nd.1
          simp [h, h ▸ this]
        · simp [h]
    refine (key l).trans ?_
    rw [one l h1, ite_eq_left (h3 g (.head _)), List.flatMap_cons]
    exact List.Perm.append_left _ ih

/-- **`document.head` has each content once**: it consists of the nodes that are not of the instance and the content of each `svelte:head`
    element of the instance, once. -/
theorem Live.once {h : Str} {body : List Node} {lay : List Slot} {a b : List DN} {E : Env} {W : World} (l : Live h body lay a b E W) :
    W.doc.head.Perm (hosts lay ++ (segsL W.inst).flatMap (·.2)) := by
  rw [l.lay.head]
  have key : ∀ (S : List Seg) (lay : List Slot), (lay.flatMap (Slot.nodes S)).Perm (hosts lay ++ (lay.flatMap Slot.num).flatMap (look S)) := by
    intro S lay
    induction lay with
    | nil => exact .refl _
    | cons s lay ih =>
      cases s with
      | host x => exact List.Perm.cons _ ih
      | seg c =>
        have e1 : hosts (.seg c :: lay) = hosts lay := rfl
        rw [e1]
        simp only [List.flatMap_cons, Slot.nodes, Slot.num, List.flatMap_append, List.flatMap_nil, List.append_nil]
        refine (List.Perm.append_left _ ih).trans ?_
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
  exact (key _ lay).trans (List.Perm.append_left _ (look_perm _ _ l.lay.once (sgs_nodup l.lay.ok) l.lay.all))

/-- **The document shows what the template renders** for the current values: the nodes in the target, and the content of each `svelte:head`
    element, up to the comment that ends it. -/
theorem Live.shows {h : Str} {body : List Node} {lay : List Slot} {a b : List DN} {E : Env} {W : World} (l : Live h body lay a b E W) :
    erL W.doc.target = erL a ++ (outN E (.comp h body)).here ++ erL b ∧
    (segsL W.inst).map (fun g => erL g.2) = (outN E (.comp h body)).heads.map fun p => p.2 ++ [.comment sC] := by
  obtain ⟨h1, h2⟩ := seen_here W.inst
  rw [l.is.1] at h1 h2
  refine ⟨?_, h2.symm⟩
  rw [l.lay.target, erL_append, erL_append, h1]; rfl

/-- What the effects of the title elements do: they write the text of the `title` element of the document, and change no other node. -/
theorem runTitles_doc (W : World) : ∃ t m, W.runTitles = { W with doc := { W.doc with title := t }, next := m } ∧ W.next ≤ m ∧
    ∀ i s, W.doc.title = some (i, s) → ∃ s', t = some (i, s') := by
  simp only [World.runTitles]
  generalize duesL W.inst = ts
  induction ts generalizing W with
  | nil => exact ⟨W.doc.title, W.next, rfl, Nat.le_refl _, fun i s h => ⟨s, h⟩⟩
  | cons s ts ih =>
    obtain ⟨t, m, e, l, k⟩ := ih (W.setTitle s)
    rw [List.foldl_cons, e]
    cases ht : W.doc.title with
    | none =>
      have es : W.setTitle s = { W with doc := { W.doc with title := some (W.next, s) }, next := W.next + 1 } := by simp only [World.setTitle, ht]
      rw [es] at l ⊢
      exact ⟨t, m, rfl, by simp only at l; omega, fun i s h => by cases h⟩
    | some p =>
      have es : W.setTitle s = { W with doc := { W.doc with title := some (p.1, s) } } := by simp only [World.setTitle, ht]
      rw [es] at l k ⊢
      exact ⟨t, m, rfl, l, fun i s' h => by cases h; exact k i s rfl⟩

theorem Live.titles {h : Str} {body : List Node} {lay : List Slot} {a b : List DN} {E : Env} {W : World} (l : Live h body lay a b E W) :
    Live h body lay a b E W.runTitles := by
  obtain ⟨t, m, e, le, -⟩ := runTitles_doc W
  rw [e]; exact ⟨l.lay.mono le, l.is⟩

theorem hosts_segs (lay : List Slot) (ns : List Nat) : hosts (lay ++ ns.map .seg) = hosts lay := by
  simp [hosts]

/-- **A flush changes the content in place**: the slots stay, those of new `svelte:head` elements come after them, and the document
    shows what the template renders for the new values. -/
theorem Live.update {h : Str} {body : List Node} {lay : List Slot} {a b : List DN} {E : Env} {W : World} (l : Live h body lay a b E W) (E' : Env) :
    ∃ ns : List Nat, (∀ x ∈ ns, W.next ≤ x) ∧ Live h body (lay ++ ns.map .seg) a b E' (W.update E') := by
  obtain ⟨u, h1, h2, h3⟩ := updL_spec E' W.inst l.is.2.2 l.lay.ok.nd W.next l.lay.lt
  obtain ⟨ns, r, -, ly⟩ := l.lay.step u
  exact ⟨ns, r, Live.titles (W := { W with doc := W.doc.ops (updL E' W.inst W.next).2.1, inst := (updL E' W.inst W.next).1, next := (updL E' W.inst W.next).2.2 })
    ⟨ly, by rw [h1, l.is.2.1], fun E2 => by rw [h2, l.is.2.1], h3⟩⟩

/-- Any number of flushes. -/
theorem Live.updates {h : Str} {body : List Node} {a b : List DN} : ∀ (Es : List Env) {lay : List Slot} {E : Env} {W : World}, Live h body lay a b E W →
    ∃ ns : List Nat, Live h body (lay ++ ns.map .seg) a b (Es.getLast?.getD E) (W.updates Es)
  | [], lay, E, W, l => ⟨[], by simpa [World.updates] using l⟩
  | E' :: Es, lay, E, W, l => by
    obtain ⟨ns, -, l1⟩ := l.update E'
    obtain ⟨ms, l2⟩ := Live.updates Es l1
    refine ⟨ns ++ ms, ?_⟩
    have e : (E' :: Es).getLast?.getD E = Es.getLast?.getD E' := by cases Es <;> simp [List.getLast?_cons]
    rw [e, List.map_append, ← List.append_assoc]; exact l2

/-- **`unmount` removes the nodes of the instance**, in the target and in `document.head`, and no others. -/
theorem Live.unmount {h : Str} {body : List Node} {lay : List Slot} {a b : List DN} {E : Env} {W : World} (l : Live h body lay a b E W) :
    W.unmount.doc.head = hosts lay ∧ W.unmount.doc.target = a ++ b := by
  have out := l.lay.out
  have fr : ∀ F : List DN, (∀ x ∈ idsF F, x ∈ idsF (hosts lay) ++ idsF a ++ idsF b) → homF (.del (idsL W.inst)) F = F := fun F hF =>
    homF_frame _ _ fun i hi m => (out i (hF i m)).1 hi
  have hsg : ∀ c, homF (.del (idsL W.inst)) (look (segsL W.inst) c) = [] := fun c => homF_del _ _ fun i hi => by
    simp only [look, List.flatMap_def] at hi
    have : ∀ S : List Seg, (∀ g ∈ S, g ∈ segsL W.inst) → ∀ i ∈ idsF (S.map fun g => if g.1 = c then g.2 else []).flatten, i ∈ idsL W.inst := by
      intro S
      induction S with
      | nil => intro _ i h; cases h
      | cons g S ih =>
        intro hS i h
        rw [List.map_cons, List.flatten_cons, idsF_append, List.mem_append] at h
        rcases h with h | h
        · split at h
          · exact l.lay.ok.sgm (g := g) (hS g (.head _)) h
          · cases h
        · exact ih (fun f hf => hS f (.tail _ hf)) i h
    exact this _ (fun _ h => h) i hi
  constructor
  · show homF _ W.doc.head ++ [] = _
    rw [List.append_nil, l.lay.head]
    have : ∀ L : List Slot, (∀ x ∈ idsF (hosts L), x ∈ idsF (hosts lay)) → homF (.del (idsL W.inst)) (L.flatMap (Slot.nodes (segsL W.inst))) = hosts L := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons s L ih =>
        intro hL
        rw [List.flatMap_cons, homF_append]
        cases s with
        | seg c => exact (by rw [Slot.nodes, hsg]; exact ih hL)
        | host x =>
          have e : hosts (.host x :: L) = [x] ++ hosts L := rfl
          rw [e, idsF_append] at hL
          rw [ih fun y hy => hL y (List.mem_append_right _ hy), e, Slot.nodes, fr _ fun y hy => by simp [hL y (List.mem_append_left _ hy)]]
    exact this lay fun _ h => h
  · show homF _ W.doc.target = _
    rw [l.lay.target, homF_append, homF_append, fr a fun x hx => by simp [hx], fr b fun x hx => by simp [hx],
      homF_del (idsL W.inst) (view W.inst).shp fun i hi => l.lay.ok.shp hi]
    simp

/-! ## The nodes that a flush keeps -/

mutual
/-- The nodes that a flush for the values of `E` has to keep: all but those of an `{@html}` tag whose value changes and those of a branch whose
    key its block no longer gives. -/
def stayI (E : Env) : Inst → List Nat
  | .mk k cs => match k with
    | .text o i _ _ => [o, i]
    | .el i .. => i :: stayL E cs
    | .html o c e f => o :: c :: (if sameL f (markF (E.html e)) = true then idsF f else [])
    | .block o c e _ => o :: c :: stayK E (keys E e) cs
    | .branch a _ => a :: stayL E cs
    | .comp o c => o :: c :: stayL E cs
    | .seg _ c => c :: stayL E cs
    | .title .. => []
    | .glob .. => []
/-- `stayI` for a list. -/
def stayL (E : Env) : List Inst → List Nat
  | [] => []
  | i :: is => stayI E i ++ stayL E is
/-- `stayI` for the branches whose key is in `ks`. -/
def stayK (E : Env) (ks : List Nat) : List Inst → List Nat
  | [] => []
  | i :: is => (if i.key ∈ ks.map some then stayI E i else []) ++ stayK E ks is
end

/-- The nodes of instances, at their position and in `document.head`. -/
def allL (is : List Inst) : List Nat := idsF (shapeL is) ++ idsS (segsL is)

theorem mem_allL {x : Nat} {is : List Inst} : x ∈ allL is ↔ ∃ i ∈ is, x ∈ allL [i] := by
  induction is with
  | nil => simp [allL, shapeL, segsL, idsF, idsS]
  | cons i is ih =>
    simp only [allL, shapeL, segsL, idsF_append, idsS_append, List.mem_append, List.append_nil, List.mem_cons, exists_eq_or_imp] at ih ⊢
    rw [← ih]
    constructor
    · rintro ((h | h) | (h | h)) <;> simp [h]
    · rintro ((h | h) | (h | h)) <;> simp [h]

theorem updI_key (E : Env) (i : Inst) (n : Nat) : (updI E i n).1.key = i.key := by
  obtain ⟨k, cs⟩ := i
  by_cases hk : ∀ o c e b, k ≠ .block o c e b
  · rw [upd_kind E n cs hk]
    exact (kind_now E _ k hk {}).2.2.2 _ _
  · obtain ⟨o, c, e, body, rfl⟩ : ∃ o c e b, k = .block o c e b := by
      cases k <;> first | exact ⟨_, _, _, _, rfl⟩ | exact absurd (by simp) hk
    simp only [updI]; split <;> rfl

theorem updK_keysOf (E : Env) (ks : List Nat) : ∀ (is : List Inst) (n : Nat), keysOf (updK E ks is n).1 = keysOf is
  | [], _ => rfl
  | i :: is, n => by
    simp only [updK]
    split
    · have := updK_keysOf E ks is (updI E i n).2.2
      simp only [keysOf, List.filterMap_cons, updI_key] at this ⊢; rw [this]
    · have := updK_keysOf E ks is n
      simp only [keysOf, List.filterMap_cons] at this ⊢; rw [this]

theorem allL_wrap {x : Nat} (k : Kind) {cs : List Inst} (hk : ∀ ds, (∀ y ∈ idsF ds, y ∈ idsF (k.wrap ds)) ∨ k.sgs ds = k.sgs [] ∧ False ∨ ∀ y ∈ idsF ds, y ∈ idsS (k.sgs ds))
    (h : x ∈ allL cs) : x ∈ allL [.mk k cs] := by
  simp only [allL, shapeL, shape, segsL, segs, List.append_nil, idsS_append, List.mem_append] at h ⊢
  rcases h with h | h
  · rcases hk (shapeL cs) with h1 | h1 | h1
    · exact .inl (h1 x h)
    · exact h1.2.elim
    · exact .inr (.inl (h1 x h))
  · exact .inr (.inr h)

mutual
theorem stayI_sub (E : Env) : ∀ (i : Inst) (n : Nat), Good i → ∀ x ∈ stayI E i, x ∈ allL [(updI E i n).1]
  | .mk k cs, n, g, x, hx => by
    cases k with
    | text o i p s =>
      simp only [stayI, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [updI, Kind.upd, allL, shapeL, shape, Kind.wrap, idsF, idsT]
    | el i tag ats as =>
      have ih := stayL_sub E cs n g.2
      simp only [stayI, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [updI, Kind.upd, allL, shapeL, shape, Kind.wrap, idsF, idsT]
      · exact allL_wrap (.el i tag ats (attrsOf E ats)) (fun ds => .inl fun y hy => by simp [Kind.wrap, idsF, idsT, hy]) (ih x hx)
    | html o c e f =>
      simp only [stayI, List.mem_cons] at hx
      by_cases hs : sameL f (markF (E.html e)) = true
      · simp only [hs, ite_true] at hx
        rcases hx with rfl | rfl | hx <;> simp [updI, Kind.upd, allL, shapeL, shape, Kind.wrap, idsF, idsT, idsF_append, *]
      · simp only [hs] at hx
        rcases hx with rfl | rfl | hx
        · simp [updI, Kind.upd, hs, allL, shapeL, shape, Kind.wrap, idsF, idsT, idsF_append]
        · simp [updI, Kind.upd, hs, allL, shapeL, shape, Kind.wrap, idsF, idsT, idsF_append]
        · simp at hx
    | title => simp [stayI] at hx
    | glob => simp [stayI] at hx
    | branch a k =>
      have ih := stayL_sub E cs n g.2
      simp only [stayI, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [updI, Kind.upd, Kind.now, allL, shapeL, shape, Kind.wrap, idsF, idsT]
      · exact allL_wrap (.branch a k) (fun ds => .inl fun y hy => by simp [Kind.wrap, idsF, hy]) (ih x hx)
    | comp o c =>
      have ih := stayL_sub E cs n g.2
      simp only [stayI, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · simp [updI, Kind.upd, Kind.now, allL, shapeL, shape, Kind.wrap, idsF, idsT]
      · simp [updI, Kind.upd, Kind.now, allL, shapeL, shape, Kind.wrap, idsF, idsT, idsF_append]
      · exact allL_wrap (.comp o c) (fun ds => .inl fun y hy => by simp [Kind.wrap, idsF, idsF_append, hy]) (ih x hx)
    | seg h c =>
      have ih := stayL_sub E cs n g.2
      simp only [stayI, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [updI, Kind.upd, Kind.now, allL, segsL, segs, Kind.sgs, idsS, idsF, idsT, idsF_append]
      · exact allL_wrap (.seg h c) (fun ds => .inr (.inr fun y hy => by simp [Kind.sgs, idsS, idsF_append, hy])) (ih x hx)
    | block o c e body =>
      have ih := stayK_sub E (keys E e) cs n g.2
      have wr : ∀ {bs : List Inst} {y : Nat}, y ∈ allL bs → y ∈ allL [.mk (.block o c e body) bs] := fun h =>
        allL_wrap (.block o c e body) (fun ds => .inl fun y hy => by simp [Kind.wrap, idsF, idsF_append, hy]) h
      have oc : ∀ bs : List Inst, o ∈ allL [.mk (.block o c e body) bs] ∧ c ∈ allL [.mk (.block o c e body) bs] := fun bs => by
        simp [allL, shapeL, shape, Kind.wrap, idsF, idsT, idsF_append]
      simp only [stayI, List.mem_cons] at hx
      simp only [updI]
      split
      · rcases hx with rfl | rfl | hx
        · exact (oc _).1
        · exact (oc _).2
        · obtain ⟨b, h1, -, h2⟩ := ih x hx
          exact wr (mem_allL.2 ⟨b, h1, h2⟩)
      · rcases hx with rfl | rfl | hx
        · exact (oc _).1
        · exact (oc _).2
        · obtain ⟨b, h1, h3, h2⟩ := ih x hx
          obtain ⟨k, hk, e'⟩ := List.mem_map.1 h3
          refine wr (mem_allL.2 ⟨b, ?_, h2⟩)
          have nd : (keysOf (updK E (keys E e) cs n).1).Nodup := by rw [updK_keysOf]; exact g.1.1
          obtain ⟨hkL, -, -⟩ := place_mem (E := E) (c := c) (body := body) (n := (updK E (keys E e) cs n).2.2) nd (keys_nodup E e)
          exact pick_mem hkL (List.mem_append_left _ h1) e'.symm hk
/-- **The nodes that a flush has to keep are still the nodes of the instances.** -/
theorem stayL_sub (E : Env) : ∀ (is : List Inst) (n : Nat), GoodL is → ∀ x ∈ stayL E is, x ∈ allL (updL E is n).1
  | [], _, _, _, h => by cases h
  | i :: is, n, g, x, hx => by
    simp only [stayL, List.mem_append] at hx
    simp only [updL]
    rcases hx with hx | hx
    · exact mem_allL.2 ⟨_, .head _, stayI_sub E i n g.1 x hx⟩
    · obtain ⟨j, h1, h2⟩ := mem_allL.1 (stayL_sub E is (updI E i n).2.2 g.2 x hx)
      exact mem_allL.2 ⟨j, .tail _ h1, h2⟩
theorem stayK_sub (E : Env) (ks : List Nat) : ∀ (is : List Inst) (n : Nat), GoodL is → ∀ x ∈ stayK E ks is,
    ∃ b ∈ (updK E ks is n).1, b.key ∈ ks.map some ∧ x ∈ allL [b]
  | [], _, _, _, h => by cases h
  | i :: is, n, g, x, hx => by
    simp only [stayK, List.mem_append] at hx
    simp only [updK]
    split
    · rename_i hk
      simp only [hk, ite_true] at hx
      rcases hx with hx | hx
      · exact ⟨_, .head _, by rw [updI_key]; exact hk, stayI_sub E i n g.1 x hx⟩
      · obtain ⟨b, h1, h2⟩ := stayK_sub E ks is (updI E i n).2.2 g.2 x hx
        exact ⟨b, .tail _ h1, h2⟩
    · rename_i hk
      simp only [hk, ite_false, List.not_mem_nil, false_or] at hx
      obtain ⟨b, h1, h2⟩ := stayK_sub E ks is n g.2 x hx
      exact ⟨b, .tail _ h1, h2⟩
end

/-- **A flush applies to the nodes that are there**: a node of the instance, whether the server or the client created it, is still in the
    document unless it is of an `{@html}` tag whose value changes, or of a branch whose key its block no longer gives. -/
theorem Live.keeps {h : Str} {body : List Node} {lay : List Slot} {a b : List DN} {E : Env} {W : World} (l : Live h body lay a b E W) (E' : Env) :
    ∀ x ∈ stayL E' W.inst, x ∈ idsF (W.update E').doc.head ++ idsF (W.update E').doc.target := by
  intro x hx
  obtain ⟨ns, -, l'⟩ := l.update E'
  have h1 := stayL_sub E' W.inst W.next l.is.2.2 x hx
  have ei : (updL E' W.inst W.next).1 = (W.update E').inst := by
    simp only [World.update]
    obtain ⟨t, m, e, -, -⟩ := runTitles_doc { W with doc := W.doc.ops (updL E' W.inst W.next).2.1, inst := (updL E' W.inst W.next).1, next := (updL E' W.inst W.next).2.2 }
    rw [e]
  rw [ei] at h1
  rw [List.mem_append]
  rcases List.mem_append.1 h1 with h1 | h1
  · refine .inr ?_
    rw [l'.lay.target, idsF_append, idsF_append]
    exact List.mem_append_left _ (List.mem_append_right _ h1)
  · refine .inl ?_
    obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 h1
    have : ∀ (F G : List DN), F.Perm G → ∀ y ∈ idsF F, y ∈ idsF G := by
      intro F G p y
      have e : ∀ F : List DN, idsF F = F.flatMap idsT := fun F => by induction F <;> simp [idsF, *]
      rw [e, e, List.mem_flatMap, List.mem_flatMap]
      rintro ⟨z, hz, hy⟩
      exact ⟨z, p.mem_iff.1 hz, hy⟩
    refine this _ _ l'.once.symm x ?_
    rw [idsF_append]
    refine List.mem_append_right _ ?_
    obtain ⟨A, B, e⟩ := List.append_of_mem hg
    rw [e, List.flatMap_append, List.flatMap_cons, idsF_append, idsF_append]
    exact List.mem_append_right _ (List.mem_append_left _ hx)

/-! ## Hydration -/

/-- The head blocks of the document are, for each component, those that the server rendered (`hs`), in their order: all if `full`, otherwise the
    first ones. -/
def Holds (full : Bool) (K : List Chunk) (hs : List (Str × List D)) : Prop :=
  ∀ h, let a := (ofH h (opens K)).map fun b => erL b.B
    let c := (hs.filter fun p => p.1 = h).map (·.2)
    if full then a = c else a <+: c

/-- The document before hydration, for the values of `E`: the target has the nodes `F` of the body of `render` between other nodes, `document.head`
    consists of other nodes and of head blocks of the server output (`K`), and the nodes are different, with identities below `n`. No other node
    is a marker of the component or of its head content. -/
structure Page (full : Bool) (E : Env) (h : Str) (body : List Node) (P : Doc) (n : Nat) (a F b : List DN) (K : List Chunk) : Prop where
  out : ∃ r s, render E.orc h body () = (.ok r, s) ∧ erL F = r.out.here ∧ Holds full K r.out.heads
  head : P.head = curK K
  target : P.target = a ++ F ++ b
  free : ∀ x ∈ a, ∀ i, x ≠ .com i cO
  other : ∀ x, .host x ∈ K → ∀ p ∈ (outN E (.comp h body)).heads, ∀ i, x ≠ .com i (sO p.1)
  raw : ∀ b, .done b ∉ K
  nd : (idsF P.head ++ idsF P.target).Nodup
  lt : ∀ x ∈ idsF P.head ++ idsF P.target, x < n

/-- The slots of `document.head`: the other nodes and the head blocks, where the server output has them. -/
def slots (K : List Chunk) : List Slot := K.map fun
  | .host x => .host x
  | .blk b => .seg b.c
  | .done b => .seg b.c

theorem count_curK (x : Nat) : ∀ {K : List Chunk}, (∀ b, Chunk.done b ∉ K) →
    (idsF (curK K)).count x = (idsF (hosts (slots K))).count x + (idsB (opens K)).count x
  | [], _ => rfl
  | k :: K, h => by
    have ih := count_curK x (K := K) fun b m => h b (.tail _ m)
    cases k with
    | host y =>
      simp only [curK, List.flatMap_cons, Chunk.nodes, idsF_append, List.count_append, slots, List.map_cons, hosts, opens, List.filterMap_cons] at ih ⊢
      omega
    | blk b =>
      simp only [curK, List.flatMap_cons, Chunk.nodes, idsF_append, List.count_append, slots, List.map_cons, hosts, opens, List.filterMap_cons, idsB,
        List.nil_append] at ih ⊢
      omega
    | done b => exact absurd (.head _) (h b)

theorem outKeys_com {f : Nat → Out} {h : Str} (hf : ∀ k s, .comment s ∈ (f k).here → s ≠ sO h) : ∀ ks s, .comment s ∈ (outKeys f ks).here → s ≠ sO h
  | [], _, m => by cases m
  | k :: ks, s, m => by
    simp only [outKeys, Out.add, Out.branch, List.cons_append, List.mem_cons, List.mem_append, DNode.comment.injEq] at m
    rcases m with rfl | m | m
    · simp [brO, sO]
    · exact hf k s m
    · exact outKeys_com hf ks s m

mutual
theorem outN_com (E : Env) (h : Str) : ∀ (x : Node) (s : Str), .comment s ∈ (outN E x).here → s ≠ sO h
  | .text p, s, m => by simp [outN] at m; subst m; simp [tO, sO]
  | .el .., s, m => by simp [outN] at m
  | .html e, s, m => by
    simp only [outN, List.cons_append, List.mem_cons, List.mem_append, DNode.comment.injEq, List.not_mem_nil, or_false] at m
    rcases m with rfl | m | rfl
    · simp [hO, sO]
    · exact absurd rfl (mark_nocom _ _ m s)
    · simp [hC, sO]
  | .title _, _, m => by cases m
  | .head _, _, m => by cases m
  | .glob _ _, _, m => by cases m
  | .block e body, s, m => by
    have hb : ∀ k s, .comment s ∈ (outF E (body k)).here → s ≠ sO h := fun k s m => by
      have e : (outF E (body k)).here = (outL E (body k)).here := by simp [outF, Out.add]
      rw [e] at m; exact out_com E h (body k) s m
    have e0 : outN E (.block e body) = (outKeys (fun k => outF E (body k)) (keys E e)).between bO bC := rfl
    simp only [e0, Out.between, List.cons_append, List.mem_cons, List.mem_append, DNode.comment.injEq, List.not_mem_nil, or_false] at m
    rcases m with rfl | m | rfl
    · simp [bO, sO]
    · exact outKeys_com hb _ s m
    · simp [bC, sO]
  | .comp g body, s, m => by
    simp only [outN, Out.between, Out.add, outH_here, List.nil_append, List.cons_append, List.mem_cons, List.mem_append, DNode.comment.injEq,
      List.not_mem_nil, or_false] at m
    rcases m with rfl | m | rfl
    · simp [cO, sO]
    · exact out_com E h body s m
    · simp [cC, sO]
/-- The comments of a template that are not in `svelte:head` content are not markers of such content. -/
theorem out_com (E : Env) (h : Str) : ∀ (xs : List Node) (s : Str), .comment s ∈ (outL E xs).here → s ≠ sO h
  | [], _, m => by cases m
  | x :: xs, s, m => by
    simp only [outL, Out.add, List.mem_append] at m
    exact m.elim (outN_com E h x s) (out_com E h xs s)
end

/-- Each head content of a template is a fragment that it renders. -/
def Frags (E : Env) (o : Out) : Prop := ∀ p ∈ o.heads, ∃ xs, p.2 = (outL E xs).here

theorem Frags.add {E : Env} {a b : Out} (h1 : Frags E a) (h2 : Frags E b) : Frags E (a.add b) := fun p hp =>
  (List.mem_append.1 hp).elim (h1 p) (h2 p)

theorem Frags.none (E : Env) {o : Out} (h : o.heads = []) : Frags E o := fun p hp => by rw [h] at hp; cases hp

mutual
theorem outN_frags (E : Env) : ∀ x, Frags E (outN E x)
  | .text _ => .none E rfl
  | .el _ _ cs => fun p hp => outL_frags E cs p hp
  | .html _ => .none E rfl
  | .title _ => .none E rfl
  | .block e body => by
    have : ∀ ks, Frags E (outKeys (fun k => outF E (body k)) ks) := by
      intro ks
      induction ks with
      | nil => exact .none E rfl
      | cons k ks ih => exact Frags.add (a := (outF E (body k)).branch) ((outL_frags E (body k)).add (.none E rfl)) ih
    exact fun p hp => this (keys E e) p hp
  | .comp h body => fun p hp => Frags.add (outH_frags E h body) (outL_frags E body) p hp
  | .head _ => .none E rfl
  | .glob _ _ => .none E rfl
theorem outL_frags (E : Env) : ∀ xs, Frags E (outL E xs)
  | [] => .none E rfl
  | x :: xs => (outN_frags E x).add (outL_frags E xs)
theorem outH_frags (E : Env) (h : Str) : ∀ xs, Frags E (outH E h xs)
  | [] => .none E rfl
  | .head content :: xs => by
    refine Frags.add ?_ (outH_frags E h xs)
    intro p hp
    simp only [Out.asHead, Out.add, List.append_nil, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨content, rfl⟩
    · exact outL_frags E content p hp
  | .text _ :: xs | .el .. :: xs | .html _ :: xs | .title _ :: xs | .block .. :: xs | .comp .. :: xs | .glob .. :: xs => outH_frags E h xs
end

theorem prune_com {s : Str} : ∀ {F : List D}, DNode.comment s ∈ pruneL F → DNode.comment s ∈ F
  | [], h => h
  | x :: F, h => by
    simp only [pruneL, List.mem_append] at h
    rcases h with h | h
    · cases x with
      | text t => simp only [pruneT] at h; split at h <;> simp at h
      | comment t => simp only [pruneT, List.mem_singleton] at h; exact h ▸ .head _
      | element => simp [pruneT] at h
      | raw => simp [pruneT] at h
    · exact .tail _ (prune_com h)

/-- Without appended content there are no new slots. -/
theorem Layout.shrink {lay : List Slot} {a b : List DN} {P : Doc} {v : View} {n : Nat} {ns : List Nat} (h : Layout (lay ++ ns.map .seg) a b P v n)
    (e : ns.flatMap (look v.sgs) = []) : Layout lay a b P v n := by
  have num : (ns.map Slot.seg).flatMap Slot.num = ns := by
    clear e h
    induction ns with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.flatMap_cons, ih]; rfl
  have e' : (ns.map Slot.seg).flatMap (Slot.nodes v.sgs) = [] := by rw [List.flatMap_map]; exact e
  refine ⟨h.ok, h.lt, ?_, h.target, ?_, ?_, ?_, ?_⟩
  · rw [h.head, List.flatMap_append, e', List.append_nil]
  · have := h.out; rwa [hosts_segs] at this
  · have := h.once; rw [List.flatMap_append] at this; exact (List.nodup_append.1 this).1
  · exact fun x hx => h.num x (by rw [List.flatMap_append]; exact List.mem_append_left _ hx)
  · intro g hg
    have := h.all g hg
    rw [List.flatMap_append, num, List.mem_append] at this
    rcases this with m | m
    · exact m
    · have h1 := List.flatMap_eq_nil_iff.1 e g.1 m
      rw [h.ok.look hg] at h1
      have h2 := h.ok.key g hg
      rw [h1] at h2; cases h2

theorem tails_none : ∀ {l : List Op}, (∀ op ∈ l, op.tail = []) → tails l = []
  | [], _ => rfl
  | o :: l, h => by
    have h2 := tails_none (l := l) fun x hx => h x (.tail _ hx)
    simp only [tails, h o (.head _), homs_nil, h2, List.append_nil]

/-- The markers that open the head blocks, and the nodes that hydration created. -/
def dropped (K : List Chunk) (n : Nat) (i : Nat) : Bool := decide (n ≤ i) || decide (i ∈ (opens K).map (·.m))

/-- **Hydration over the server output**, with all of the head content or some. There is no warning. The document shows what the template
    renders; the nodes of the target and of `document.head` that were there, except the markers that open the head blocks, are there with
    the same data and attributes and at the same places; the content of each `svelte:head` element is in the block that the server rendered for it, or
    in new slots (`ns`) after all nodes of `document.head`, and there are none if all was there; and a `title` element of the document is kept. -/
theorem hydrate_page {full : Bool} {E : Env} {h : Str} {body : List Node} {P : Doc} {n : Nat} {a F b : List DN} {K : List Chunk}
    (g : Page full E h body P n a F b K) : ∃ ns : List Nat, (full = true → ns = []) ∧ (∀ x ∈ ns, n ≤ x) ∧
      (hydrate E h body P n).warned = false ∧
      Live h body (slots K ++ ns.map .seg) a b E (hydrate E h body P n) ∧
      leaveF (dropped K n) (hydrate E h body P n).doc.head = leaveF (dropped K n) P.head ∧
      leaveF (dropped K n) (hydrate E h body P n).doc.target = leaveF (dropped K n) P.target ∧
      ∀ i s, P.title = some (i, s) → ∃ s', (hydrate E h body P n).doc.title = some (i, s') := by
  obtain ⟨r, s, hr, hF, hK⟩ := g.out
  obtain ⟨r', s', hr', hout, -⟩ := title_server_values E h body
  rw [hr] at hr'
  simp only [Prod.mk.injEq, Except.ok.injEq] at hr'
  obtain ⟨rfl, rfl⟩ := hr'
  rw [hout] at hF hK
  have hF : erL F = pruneL (outN E (.comp h body)).here := hF
  have rdy : Ready full K ((outN E (.comp h body)).heads ++ []) := by
    intro h'
    have := hK h'
    simp only [Out.srv, List.filter_map, List.map_map] at this
    rw [List.append_nil]
    exact this
  let Hs := (outN E (.comp h body)).heads.map (·.1)
  have cnt : ∀ x, (idsF (hosts (slots K))).count x + (idsB (opens K)).count x + ((idsF a).count x + (idsF F).count x + (idsF b).count x) ≤ 1 := by
    intro x
    have h1 := List.nodup_iff_count.1 g.nd x
    rw [g.head, g.target, List.count_append, count_curK x g.raw, idsF_append, idsF_append, List.count_append, List.count_append] at h1
    omega
  have lt : ∀ x, x ∈ idsF (hosts (slots K)) ∨ x ∈ idsB (opens K) ∨ x ∈ idsF a ∨ x ∈ idsF F ∨ x ∈ idsF b → x < n := by
    intro x hx
    refine g.lt x ?_
    rw [← List.count_pos_iff, g.head, g.target, List.count_append, count_curK x g.raw, idsF_append, idsF_append, List.count_append, List.count_append]
    rcases hx with hx | hx | hx | hx | hx <;> have := List.count_pos_iff.2 hx <;> omega
  have dis : Dis F K n := by
    constructor
    · rw [List.nodup_iff_count]; intro x; have := cnt x; rw [List.count_append]; omega
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact lt x (by simp [hx])
      · exact lt x (by simp [hx])
  have nB := (List.nodup_append.1 dis.1).2.1
  have kok : KOK Hs K := by
    intro k hk
    cases k with
    | host x =>
      intro y hy h' hh i
      rw [List.mem_singleton.1 hy]
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hh
      exact g.other x hk p hp i
    | done b => exact absurd hk (g.raw b)
    | blk b =>
      have hb : b ∈ opens K := List.mem_filterMap.2 ⟨_, hk, rfl⟩
      have hm : erL b.B ∈ (((outN E (.comp h body)).heads ++ []).filter fun p : Str × List D => p.1 = b.h).map fun p : Str × List D => pruneL p.2 := by
        have h1 : erL b.B ∈ (ofH b.h (opens K)).map fun b => erL b.B := List.mem_map_of_mem (List.mem_filter.2 ⟨hb, by simp⟩)
        have := rdy b.h
        cases full with
        | true => simp only [ite_true] at this; rw [← this]; exact h1
        | false => simp only [Bool.false_eq_true, ite_false] at this; exact this.subset h1
      obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
      have hp := (List.mem_filter.1 hp).1
      rw [List.append_nil] at hp
      obtain ⟨xs, e2⟩ := outN_frags E (.comp h body) p hp
      intro y hy h' _ i e3
      have : er y ∈ erL b.B := by rw [erL_map]; exact List.mem_map_of_mem hy
      rw [← e, e2, e3] at this
      exact out_com E h' xs _ (prune_com this) rfl
  obtain ⟨U, is, ops, hd, n', hc, p, q⟩ := claimComp E full Hs h body (claimH_spec E full Hs h body) (claimL_spec E full Hs body) F b K [] n hF rdy kok
    (fun p hp => List.mem_map_of_mem hp) dis
  -- every block is claimed
  have hU : ∀ x ∈ opens K, x ∈ U := by
    intro x hx
    have h1 := p.rdy x.h
    have h2 : ofH x.h (opens (mark (U.map Blk.c) K)) = [] := by
      cases full with
      | true => simpa using h1
      | false => simpa using h1
    have h3 : x.c ∈ U.map Blk.c := by
      refine Classical.byContradiction fun hn => ?_
      have : x ∈ ofH x.h (opens (mark (U.map Blk.c) K)) := by
        rw [opens_mark]
        exact List.mem_filter.2 ⟨List.mem_filter.2 ⟨hx, by simp [hn]⟩, by simp⟩
      rw [h2] at this; cases this
    obtain ⟨y, hy, e⟩ := List.mem_map.1 h3
    exact c_uniq nB (p.sub y hy) hx e ▸ hy
  have okp : (pre F U).OK := pre_ok (dis.nodup p.sub p.nd)
  have mU : ∀ {x}, x ∈ (pre F U).ids → x ∈ idsF F ∨ x ∈ idsB (opens K) := fun {x} hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact .inl hx
    · obtain ⟨y, hy, hx⟩ := mem_idsB.1 hx
      exact .inr (mem_idsB.2 ⟨y, p.sub y hy, hx⟩)
  have numK : (slots K).flatMap Slot.num = (opens K).map Blk.c := by
    have : ∀ L : List Chunk, (∀ b, Chunk.done b ∉ L) → (slots L).flatMap Slot.num = (opens L).map Blk.c := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons k L ih =>
        intro hL
        have ih := ih fun b m => hL b (.tail _ m)
        simp only [slots, opens] at ih
        cases k with
        | done b => exact absurd (.head _) (hL b)
        | host x => simp only [slots, opens, List.map_cons, List.flatMap_cons, List.filterMap_cons, Slot.num, List.nil_append, ih]
        | blk x => simp only [slots, opens, List.map_cons, List.flatMap_cons, List.filterMap_cons, Slot.num, ih]; rfl
    exact this K g.raw
  have lay0 : Layout (slots K) a b P (pre F U) n := by
    refine ⟨okp, dis.lt p.sub, ?_, g.target, ?_, ?_, ?_, ?_⟩
    · rw [g.head]
      have : ∀ L : List Chunk, (∀ b, Chunk.done b ∉ L) → (∀ b ∈ opens L, b ∈ U) → curK L = (slots L).flatMap (Slot.nodes (pre F U).sgs) := by
        intro L
        induction L with
        | nil => intro _ _; rfl
        | cons k L ih =>
          intro h1 h2
          have ih := ih (fun b m => h1 b (.tail _ m)) fun b m => h2 b (by cases k <;> simp [opens] at m ⊢ <;> simp [m])
          simp only [curK, slots] at ih
          cases k with
          | done b => exact absurd (.head _) (h1 b)
          | host x => simp only [curK, slots, List.map_cons, List.flatMap_cons, ih]; rfl
          | blk x =>
            have := okp.look (g := (x.c, x.nodes)) (List.mem_map.2 ⟨x, h2 x (by simp [opens]), rfl⟩)
            simp only [curK, slots, List.map_cons, List.flatMap_cons, ih, Slot.nodes, this]; rfl
      exact this K g.raw hU
    · intro x hx
      have c := cnt x
      refine ⟨fun m => ?_, lt x ?_⟩
      · have h2 : 0 < (idsF F).count x + (idsB (opens K)).count x := by
          rcases mU m with m | m <;> have := List.count_pos_iff.2 m <;> omega
        have h1 := List.count_pos_iff.2 hx
        simp only [List.count_append] at h1
        omega
      · simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx <;> simp [hx]
    · rw [numK]
      have : ∀ L : List Blk, (idsB L).Nodup → (L.map Blk.c).Nodup := by
        intro L
        induction L with
        | nil => intro _; exact List.nodup_nil
        | cons x L ih =>
          intro nd
          have nd' := nd
          simp only [idsB, List.flatMap_cons] at nd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun m => ?_, ih (List.nodup_append.1 nd).2.1⟩
          obtain ⟨y, hy, e⟩ := List.mem_map.1 m
          have := c_uniq nd' (.tail _ hy) (.head _) e
          exact (List.nodup_cons.1 (blk_nodup nd')).1 (this ▸ hy)
      exact this _ nB
    · rw [numK]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact lt _ (.inr (.inl (mem_idsB.2 ⟨y, hy, c_mem y⟩)))
    · rw [numK]
      intro f hf
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hf
      exact List.mem_map_of_mem (p.sub y hy)
  obtain ⟨ns, l1, l2, l3⟩ := lay0.step p.upd
  -- the claim starts at the component
  have hyd : hydrate E h body P n = World.runTitles ⟨P.ops ops, is, n', false⟩ := by
    have hF2 := hF
    simp only [outN, Out.between, Out.add, outH_here, List.nil_append] at hF2
    obtain ⟨o, c, G, rfl, -⟩ := erL_between hF2
    have e1 : findM cO P.target = some (a, o, G ++ [.com c cC] ++ b) := by
      rw [g.target, List.append_assoc, findM_skip g.free]
      simp [findM]
    have e2 : claimN E (.comp h body) (.com o cO :: (G ++ [.com c cC] ++ b)) P.head n = some ⟨is, b, ops, hd, n'⟩ := by
      rw [g.head]; exact hc
    simp only [hydrate, e1, Option.bind_some, e2]
  obtain ⟨t, m, et, em, ek⟩ := runTitles_doc ⟨P.ops ops, is, n', false⟩
  have gen : ∀ op ∈ ops, Gentle (dropped K n) op := by
    intro op hop
    have := p.soft op hop
    cases op with
    | del X => obtain ⟨y, hy, rfl⟩ := this; intro x hx; rw [List.mem_singleton.1 hx]; simp [dropped]; exact .inr ⟨y, p.sub y hy, rfl⟩
    | after i G => obtain ⟨k, hk, rfl⟩ := this; intro x hx; simp [idsF, idsT] at hx; simp [dropped, hx, hk]
    | append G => intro x hx; simp [dropped, this.2 x hx]
    | _ => exact absurd this (by simp [Soft])
  obtain ⟨g1, g2⟩ := ops_gentle ops P gen
  have ttl : (P.ops ops).title = P.title := by
    have : ∀ (l : List Op) (P : Doc), (P.ops l).title = P.title := by
      intro l
      induction l with
      | nil => intro P; rfl
      | cons o l ih => intro P; simp only [Doc.ops, List.foldl_cons] at ih ⊢; rw [ih]; rfl
    exact this ops P
  have rest : ∀ ns : List Nat, Layout (slots K ++ ns.map .seg) a b (P.ops ops) (view is) n' →
      (hydrate E h body P n).warned = false ∧ Live h body (slots K ++ ns.map .seg) a b E (hydrate E h body P n) ∧
      leaveF (dropped K n) (hydrate E h body P n).doc.head = leaveF (dropped K n) P.head ∧
      leaveF (dropped K n) (hydrate E h body P n).doc.target = leaveF (dropped K n) P.target ∧
      ∀ i s, P.title = some (i, s) → ∃ s', (hydrate E h body P n).doc.title = some (i, s') := by
    intro ns l
    refine ⟨by rw [hyd, et], by rw [hyd]; exact Live.titles ⟨l, q⟩, by rw [hyd, et]; exact g1, by rw [hyd, et]; exact g2, fun i s hi => ?_⟩
    rw [hyd, et]; exact ek i s (ttl.trans hi)
  cases full with
  | false => exact ⟨ns, by simp, l1, rest ns l3⟩
  | true =>
    have tl : tails ops = [] := by
      have : ∀ op ∈ ops, op.tail = [] := fun op hop => by
        have := p.soft op hop
        cases op with
        | append G => exact absurd this.1 (by simp)
        | _ => rfl
      exact tails_none this
    refine ⟨[], fun _ => rfl, by simp, rest [] ?_⟩
    rw [List.map_nil, List.append_nil]
    exact l3.shrink (l2 ▸ tl)

/-- **svelte-head.hydrate**: when the head and the body of the server result are in the document, hydration reuses the nodes: there is no warning, no
    slot of `document.head` is new, each content is there once, the server-rendered nodes are there as they were except the opening
    markers, and also the `title` element is the one that was there. After any flushes the document shows what the template renders for the
    last values, in the same slots. -/
theorem svelte_head_hydrate {E : Env} {h : Str} {body : List Node} {P : Doc} {n : Nat} {a F b : List DN} {K : List Chunk}
    (g : Page true E h body P n a F b K) :
    (hydrate E h body P n).warned = false ∧ Live h body (slots K) a b E (hydrate E h body P n) ∧
    (hydrate E h body P n).doc.head.Perm (hosts (slots K) ++ (segsL (hydrate E h body P n).inst).flatMap (·.2)) ∧
    leaveF (dropped K n) (hydrate E h body P n).doc.head = leaveF (dropped K n) P.head ∧
    leaveF (dropped K n) (hydrate E h body P n).doc.target = leaveF (dropped K n) P.target ∧
    (∀ i s, P.title = some (i, s) → ∃ s', (hydrate E h body P n).doc.title = some (i, s')) ∧
    ∀ Es : List Env, ∃ ns : List Nat, Live h body (slots K ++ ns.map .seg) a b (Es.getLast?.getD E) ((hydrate E h body P n).updates Es) := by
  obtain ⟨ns, h0, -, h1, h2, h3, h4, h5⟩ := hydrate_page g
  rw [h0 rfl, List.map_nil, List.append_nil] at h2
  exact ⟨h1, h2, h2.once, h3, h4, h5, fun Es => h2.updates Es⟩

/-- **svelte-head.hydrate.missing**: when the head content of some or all instances is not in `document.head`, hydration succeeds without a
    warning and keeps the nodes of the target (the rest is hydrated as usual); the missing content is in new slots after all nodes
    of `document.head`, each content is there once; flushes change it in place; and `unmount` removes it, and only the nodes of
    the instance. -/
theorem svelte_head_hydrate_missing {E : Env} {h : Str} {body : List Node} {P : Doc} {n : Nat} {a F b : List DN} {K : List Chunk}
    (g : Page false E h body P n a F b K) : ∃ ns : List Nat, (∀ x ∈ ns, n ≤ x) ∧ (hydrate E h body P n).warned = false ∧
    Live h body (slots K ++ ns.map .seg) a b E (hydrate E h body P n) ∧
    (hydrate E h body P n).doc.head.Perm (hosts (slots K) ++ (segsL (hydrate E h body P n).inst).flatMap (·.2)) ∧
    leaveF (dropped K n) (hydrate E h body P n).doc.head = leaveF (dropped K n) P.head ∧
    leaveF (dropped K n) (hydrate E h body P n).doc.target = leaveF (dropped K n) P.target ∧
    ∀ Es : List Env, (∃ ms : List Nat, Live h body (slots K ++ ns.map .seg ++ ms.map .seg) a b (Es.getLast?.getD E) ((hydrate E h body P n).updates Es)) ∧
      ((hydrate E h body P n).updates Es).unmount.doc.head = hosts (slots K) ∧ ((hydrate E h body P n).updates Es).unmount.doc.target = a ++ b := by
  obtain ⟨ns, -, h0, h1, h2, h3, h4, -⟩ := hydrate_page g
  have o := h2.once
  rw [hosts_segs] at o
  refine ⟨ns, h0, h1, h2, o, h3, h4, fun Es => ?_⟩
  obtain ⟨ms, l⟩ := h2.updates Es
  obtain ⟨u1, u2⟩ := l.unmount
  rw [hosts_segs, hosts_segs] at u1
  exact ⟨⟨ms, l⟩, u1, u2⟩

end SvelteSSR.Pkg16SpecialElements07
