/-
  Annex D.7 (SvelteSSR), work package 00-front-28: the source of a component whose server output is read back
  (conformance.profile.hydration).

  `goodT` decides for a template node, from the source, the open elements around it and what is known of its variables (`Exp.abs`),
  that the HTML parser reads everything back that the server can render for it: each element stands where its start tag opens it
  (`okStart`), its attributes and texts can be written, texts are not next to texts, and each String that an `{@html}` tag can have
  gives the same nodes in the page (`htmlOK`). `App.reads` is the condition for a component with its props.

  `srv_fine`: then the parser makes of the two strings of `render` the nodes that hydration expects (`read_body`, `read_head`), in
  the server view of package 00-front-25, in which `value`, `checked`, `muted`, `open` and the option of a `select` are attributes and
  the value of a `textarea` is its content. Blocks and components are between comments, which can stand everywhere.
-/
import SvelteSSR.Pkg00Front28Abs
import SvelteSSR.Pkg00Front25Hydrate

namespace SvelteSSR.Pkg00Front28

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front25 (titleTag hidden propName effOf attrOf titlesN titlesL openN openL textL textN srvAttrs)

set_option autoImplicit false

variable {D : Src → Val → Prop}

/-! ## The server view -/

/-- The server view of the live nodes: `x = false` with the text of `{@html}` tags, `x = true` with their nodes. -/
abbrev view (x : Bool) (sel : Option String) (X : List (DNode Unit)) : List (DNode Unit) := Pkg00Front25.srvL sel (liveL x X)

theorem sview_append (sel : Option String) (a b : List (DNode Unit)) :
    Pkg00Front25.srvL sel (a ++ b) = Pkg00Front25.srvL sel a ++ Pkg00Front25.srvL sel b := by
  induction a with
  | nil => rfl
  | cons n a ih => simp only [List.cons_append, Pkg00Front25.srvL, ih, List.append_assoc]

theorem view_append (x : Bool) (sel : Option String) (a b : List (DNode Unit)) : view x sel (a ++ b) = view x sel a ++ view x sel b := by
  simp only [view, liveL_append, sview_append]

theorem titles_append (a b : List (DNode Unit)) : titlesL (a ++ b) = titlesL a ++ titlesL b := by
  induction a with
  | nil => rfl
  | cons n a ih => simp only [List.cons_append, titlesL, ih, List.append_assoc]

mutual
/-- The node has no `option` element. -/
def noOptN : DNode Unit → Bool
  | .element _ n _ _ cs => decide (n ≠ "option".toList) && noOptL cs
  | _ => true

/-- `noOptN` of each node. -/
def noOptL : List (DNode Unit) → Bool
  | [] => true
  | n :: ns => noOptN n && noOptL ns
end

theorem attr_open {as : List (Str × Str)} (h : as.all (fun a => !hidden a.1) = true) (p : String) (hp : hidden p.toList = true) : attrOf as p = none := by
  unfold attrOf
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro a ha
  have := List.all_eq_true.mp h a ha
  simp only [decide_eq_true_eq]; rintro e; rw [e, hp] at this; cases this

mutual
theorem fix_viewN : ∀ (n : DNode Unit) (sel : Option String), openN n = true → (sel = none ∨ noOptN n = true) → Pkg00Front25.srvN sel n = [n]
  | .element ns n as ls cs, sel, h, hs => by
    simp only [openN, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have ha : as.filter (fun a => !hidden a.1) = as := List.filter_eq_self.mpr fun a m => List.all_eq_true.mp h.1.2 a m
    have he := fun p => Pkg00Front25.eff_open h.1.2 p
    have hm : attrOf as (propName .plain "muted") = none := attr_open h.1.2 _ (Pkg00Front25.hidden_prop _ _)
    have hsel : (decide (n = "option".toList) && sel == some ((attrOf as "value").getD (textL cs))) = false := by
      rcases hs with rfl | hs
      · simp
      · simp only [noOptN, Bool.and_eq_true, decide_eq_true_eq] at hs
        rw [decide_eq_false hs.1, Bool.false_and]
    have hat : srvAttrs n as cs sel = as := by
      unfold srvAttrs
      rw [ha, he, he, he, he, hm, hsel]
      simp
    have hk : Pkg00Front25.srvL (if n = "select".toList then effOf as "value" else sel) cs = cs := by
      refine fix_viewL cs _ h.2 ?_
      rw [he]
      split
      · exact .inl rfl
      · exact hs.imp id fun hs => by simp only [noOptN, Bool.and_eq_true] at hs; exact hs.2
    simp only [Pkg00Front25.srvN, h.1.1, ite_false, hat, he, Option.isSome_none, Bool.and_false, Bool.false_eq_true]
    rw [he] at hk
    rw [hk]
  | .text _, _, _, _ | .comment _, _, _, _ | .raw _, _, _, _ => rfl

/-- The view changes nothing in nodes without properties, if no option can be selected. -/
theorem fix_viewL : ∀ (ns : List (DNode Unit)) (sel : Option String), openL ns = true → (sel = none ∨ noOptL ns = true) → Pkg00Front25.srvL sel ns = ns
  | [], _, _, _ => rfl
  | n :: ns, sel, h, hs => by
    simp only [openL, Bool.and_eq_true] at h
    simp only [noOptL, Bool.and_eq_true] at hs
    simp only [Pkg00Front25.srvL, fix_viewN n sel h.1 (hs.imp id (·.1)), fix_viewL ns sel h.2 (hs.imp id (·.2)), List.singleton_append]
end

mutual
theorem open_titlesN : ∀ n : DNode Unit, openN n = true → titlesN n = []
  | .element ns n as ls cs, h => by
    simp only [openN, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [titlesN, h.1.1, ite_false, open_titlesL cs h.2]
  | .text _, _ | .comment _, _ | .raw _, _ => rfl

theorem open_titlesL : ∀ ns : List (DNode Unit), openL ns = true → titlesL ns = []
  | [], _ => rfl
  | n :: ns, h => by
    simp only [openL, Bool.and_eq_true] at h
    simp only [titlesL, open_titlesN n h.1, open_titlesL ns h.2, List.append_nil]
end

/-! ## What the parser reads back of the output of a template node -/

/-- The context elements: the target of `hydrate`, and `document.head`. -/
def bodyK : Key := (.html, "main".toList)
def headK : Key := (.html, "head".toList)

/-- The parser reads the output `X` of a template node back in content with the open elements `anc`, after a text if `pt`; its last
    node is a text only if `o`. `inSel`: there is a `select` with a value around it. The contents of its `<svelte:head>` elements are
    read back in `document.head`, and the texts of its titles can be written. -/
structure Fine (anc : List Key) (pt inSel : Bool) (X : List (DNode Unit)) (o : Bool) : Prop where
  body : ∀ sel, (inSel = false → sel = none) → Reads anc pt (view false sel X) (view true sel X) ∧ (o = false → endsText pt (view true sel X) = false)
  head : ∀ p, Reads [headK] p (Pkg00Front25.srvL none (piecesL false X).flatten) (Pkg00Front25.srvL none (piecesL true X).flatten)
  titles : titlesL (piecesL true X).flatten = titlesL (piecesL false X).flatten ∧ ∀ t ∈ titlesL (piecesL false X).flatten, noNul t.toList = true
  own : titlesL (liveL true X) = titlesL (liveL false X) ∧ ∀ t ∈ titlesL (liveL false X), noNul t.toList = true

theorem Reads.after {anc : List Key} {p q : Bool} {A F : List (DNode Unit)} (h : Reads anc p A F) (hq : p = false → q = false) : Reads anc q A F :=
  ⟨h.cr, h.lf, h.emp, fun b hb ht => h.run b hb fun hp => ht (hq hp)⟩

theorem ends_append {pt : Bool} (F G : List (DNode Unit)) : endsText pt (F ++ G) = endsText (endsText pt F) G := by
  unfold endsText
  rw [List.getLast?_append]
  cases G.getLast? <;> simp

theorem ends_after {p q : Bool} {F : List (DNode Unit)} (h : endsText p F = false) (hq : p = false → q = false) : endsText q F = false := by
  unfold endsText at h ⊢
  cases hl : F.getLast? with
  | none => rw [hl] at h; exact hq h
  | some n => rw [hl] at h; exact h

theorem Fine.nil (anc : List Key) (pt inSel : Bool) : Fine anc pt inSel [] pt :=
  ⟨fun _ _ => ⟨.nil _ _, id⟩, fun _ => .nil _ _, ⟨rfl, by simp [piecesL, titlesL]⟩, ⟨rfl, by simp [liveL, titlesL]⟩⟩

theorem Fine.append {anc : List Key} {pt inSel o o' : Bool} {X Y : List (DNode Unit)} (h : Fine anc pt inSel X o) (k : Fine anc o inSel Y o') :
    Fine anc pt inSel (X ++ Y) o' := by
  refine ⟨fun sel hs => ?_, fun p => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h.body sel hs
    obtain ⟨k1, k2⟩ := k.body sel hs
    rw [view_append, view_append]
    exact ⟨h1.append (k1.after h2), fun ho => by rw [ends_append]; exact ends_after (k2 ho) h2⟩
  · simp only [headL_append, List.flatten_append, sview_append]
    exact (h.head p).append (k.head _)
  · simp only [headL_append, List.flatten_append, titles_append, h.titles.1, k.titles.1, List.mem_append]
    exact ⟨trivial, fun t ht => ht.elim (h.titles.2 t) (k.titles.2 t)⟩
  · simp only [liveL_append, titles_append, h.own.1, k.own.1, List.mem_append]
    exact ⟨trivial, fun t ht => ht.elim (h.own.2 t) (k.own.2 t)⟩

/-- A comment can stand everywhere. -/
theorem Fine.comment {anc : List Key} {d : Str} (h : commentOK d = true) (pt inSel : Bool) : Fine anc pt inSel [.comment d] false :=
  ⟨fun _ _ => ⟨.comment h pt, fun _ => rfl⟩, fun _ => .nil _ _, ⟨rfl, by simp [piecesL, piecesN, titlesL]⟩,
    ⟨rfl, by simp [liveL, liveN, titlesL, titlesN]⟩⟩

theorem Fine.root {M : Markers} (hM : M.OK) (b : Branch) {anc : List Key} {inSel o : Bool} {X : List (DNode Unit)} (h : Fine anc false inSel X o) (pt : Bool) :
    Fine anc pt inSel (rootOut M b X) false := by
  have := ((Fine.comment (anc := anc) (hM.opening_ok b) pt inSel).append h).append (.comment hM.close_ok o inSel)
  simpa [rootOut] using this

theorem Fine.blk {M : Markers} (hM : M.OK) (b : Branch) {anc : List Key} {inSel o : Bool} {X : List (DNode Unit)} (h : Fine anc false inSel X o) (pt : Bool) :
    Fine anc pt inSel (blk1 M b X) false := by
  have := (((Fine.comment (anc := anc) (hM.opening_ok b) pt inSel).append h).append (.comment hM.sep_ok o inSel)).append (.comment hM.close_ok false inSel)
  simpa [blk1] using this

/-- A text. -/
theorem Fine.text {anc : List Key} {inSel : Bool} {v : String} (hv : noNul v.toList = true) (ht : okText anc = true) :
    Fine anc false inSel (if v = "" then [] else [.text v.toList]) true := by
  split
  · have := Fine.nil anc false inSel
    exact ⟨fun sel hs => ⟨(this.body sel hs).1, by simp⟩, this.head, this.titles, this.own⟩
  · rename_i hne
    exact ⟨fun _ _ => ⟨.text (not_empty hne) hv ht, by simp⟩, fun _ => .nil _ _, ⟨rfl, by simp [piecesL, piecesN, titlesL]⟩,
      ⟨rfl, by simp [liveL, liveN, titlesL, titlesN]⟩⟩

/-- **The String of an `{@html}` tag** is fine at a place: `htmlOK`; it has no option for a `select` with a value; and it gives the same nodes
    if the element around the tag is the context of the parser, as for a sole tag (step 2.d of sec-renderhtmltag, html-tag.only-child). -/
def htmlFine (anc : List Key) (inSel : Bool) (ns : Ns) (v : Str) : Bool :=
  htmlOK anc ns v && decide (parseIn (curOf anc) v = htmlNodes ns v) && openL (htmlNodes ns v) && (!inSel || noOptL (htmlNodes ns v))

theorem Fine.html {M : Markers} (hM : M.OK) {anc : List Key} {inSel : Bool} {ns : Ns} {v : Str} (h : htmlFine anc inSel ns v = true) (pt : Bool) :
    Fine anc pt inSel (rootOut M .html [rawNode ns v]) false := by
  simp only [htmlFine, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, -⟩, h2⟩, h3⟩ := h
  have hf : liveL false (rootOut M .html [rawNode ns v]) = [.comment (M.opening .html), .raw v, .comment M.close] := by
    simp [rootOut, liveL, liveN, rawNode, rawLive]
  have ht : liveL true (rootOut M .html [rawNode ns v]) = .comment (M.opening .html) :: htmlNodes ns v ++ [.comment M.close] := by
    simp [rootOut, liveL, liveN, live_raw]
  have hp : ∀ x, piecesL x (rootOut M .html [rawNode ns v]) = [] := fun x => by simp [rootOut, piecesL, piecesN, head_raw]
  refine ⟨fun sel hs => ?_, fun p => ?_, ?_, ?_⟩
  · have hx : Pkg00Front25.srvL sel (htmlNodes ns v) = htmlNodes ns v := by
      refine fix_viewL _ _ h2 ?_
      cases inSel with
      | false => exact .inl (hs rfl)
      | true => exact .inr (by simpa using h3)
    have e1 : view false sel (rootOut M .html [rawNode ns v]) = [.comment (M.opening .html), .raw v, .comment M.close] := by
      rw [view, hf]; rfl
    have e2 : view true sel (rootOut M .html [rawNode ns v]) = .comment (M.opening .html) :: htmlNodes ns v ++ [.comment M.close] := by
      rw [view, ht, sview_append]
      simp only [Pkg00Front25.srvL, Pkg00Front25.srvN, hx, List.singleton_append, List.append_nil]
    rw [e1, e2]
    exact ⟨.html h1 (hM.opening_ok _) hM.close_ok pt, fun _ => by rw [ends_append]; rfl⟩
  · rw [hp, hp]; exact .nil _ _
  · rw [hp, hp]; exact ⟨rfl, by simp [titlesL]⟩
  · rw [hf, ht, titles_append]
    simp only [titlesL, titlesN, open_titlesL _ h2, List.append_nil]
    exact ⟨trivial, by simp⟩

/-! ## Attributes -/

/-- The name of a property under which the machine keeps it. -/
def isProp (p : String) (k : Str) : Bool :=
  decide (k = (propName .plain p).toList) || decide (k = (propName .bound p).toList) || decide (k = (propName .number p).toList)

/-- The names that the attributes of an element can have in the server output, for the names `ks` in the source. -/
def outNames (n : Str) (ks : List Str) (inSel : Bool) : List Str :=
  ks.filter (!hidden ·) ++
    (if n = "input".toList then (if ks.any (isProp "value") then ["value".toList] else []) ++
        (if ks.any (fun k => isProp "checked" k || isProp "group" k) then ["checked".toList] else []) else []) ++
    (if ks.any (· = (propName .plain "muted").toList) then ["muted".toList] else []) ++
    (if ks.any (isProp "open") then ["open".toList] else []) ++
    (if n = "option".toList && inSel then ["selected".toList] else [])

theorem eff_any {as : List (Str × Str)} {p : String} (h : (effOf as p).isSome = true) {ks : List Str} (hk : (as.map Prod.fst).Sublist ks) :
    ks.any (isProp p) = true := by
  unfold effOf at h
  rw [Option.isSome_map] at h
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  have h1 := List.mem_of_find?_eq_some ha
  have h2 := List.find?_some ha
  exact List.any_eq_true.mpr ⟨a.1, hk.subset (List.mem_map.mpr ⟨a, h1, rfl⟩), h2⟩

theorem eff_mem {as : List (Str × Str)} {p v : String} (h : effOf as p = some v) : ∃ a ∈ as, isProp p a.1 = true ∧ v.toList = a.2 := by
  unfold effOf at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  have h2 := List.find?_some ha
  exact ⟨a, List.mem_of_find?_eq_some ha, h2, String.toList_ofList⟩

theorem out_names {n : Str} {as : List (Str × Str)} {cs : List (DNode Unit)} {sel : Option String} {ks : List Str} {inSel : Bool}
    (hk : (as.map Prod.fst).Sublist ks) (hs : inSel = false → sel = none) : ((srvAttrs n as cs sel).map Prod.fst).Sublist (outNames n ks inSel) := by
  unfold srvAttrs outNames
  simp only [List.map_append]
  have opt : ∀ {b c : Bool} {x : Str} {v : Str}, (b = true → c = true) →
      (((if b then [(x, v)] else []) : List (Str × Str)).map Prod.fst).Sublist (if c then [x] else []) := fun {b c x v} h => by
    cases b with
    | false => exact List.nil_sublist _
    | true => rw [h rfl]; exact List.Sublist.refl _
  refine ((((?_ : List.Sublist _ _).append ?_).append ?_).append ?_).append ?_
  · have : (as.filter fun a => !hidden a.1).map Prod.fst = (as.map Prod.fst).filter (!hidden ·) := by
      rw [List.filter_map]; rfl
    rw [this]; exact hk.filter _
  · split
    · rw [List.map_append]
      refine List.Sublist.append ?_ ?_
      · split
        · rename_i v hv; rw [eff_any (p := "value") (by rw [hv]; rfl) hk]; exact List.Sublist.refl _
        · exact List.nil_sublist _
      · refine opt fun h => ?_
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        have : ∀ p, ks.any (isProp p) = true → (p = "checked" ∨ p = "group") → ks.any (fun k => isProp "checked" k || isProp "group" k) = true := by
          intro p hp hq
          obtain ⟨k, hk, hk'⟩ := List.any_eq_true.mp hp
          refine List.any_eq_true.mpr ⟨k, hk, ?_⟩
          rcases hq with rfl | rfl <;> simp [hk']
        rcases h.1 with h | h
        · exact this _ (eff_any h hk) (.inl rfl)
        · exact this _ (eff_any h hk) (.inr rfl)
    · exact List.nil_sublist _
  · refine opt fun h => ?_
    unfold attrOf at h
    rw [Option.isSome_map] at h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    have h1 := List.mem_of_find?_eq_some ha
    have h2 := List.find?_some ha
    exact List.any_eq_true.mpr ⟨a.1, hk.subset (List.mem_map.mpr ⟨a, h1, rfl⟩), h2⟩
  · exact opt fun h => eff_any h hk
  · refine opt fun h => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨h.1, ?_⟩
    cases inSel with
    | true => rfl
    | false => rw [hs rfl] at h; simp at h

theorem out_values {n : Str} {as : List (Str × Str)} {cs : List (DNode Unit)} {sel : Option String} (h : ∀ a ∈ as, noNul a.2 = true) :
    ∀ a ∈ srvAttrs n as cs sel, noNul a.2 = true := by
  intro a ha
  unfold srvAttrs at ha
  have opt : ∀ {b : Bool} {x : Str}, a ∈ (if b then [(x, [])] else [] : List (Str × Str)) → noNul a.2 = true := fun {b x} h => by
    cases b with
    | false => cases h
    | true => have : a = (x, []) := by simpa using h
              rw [this]; rfl
  simp only [List.mem_append] at ha
  rcases ha with (((ha | ha) | ha) | ha) | ha
  · exact h a (List.mem_filter.mp ha).1
  · split at ha
    · rcases List.mem_append.mp ha with ha | ha
      · split at ha
        · rename_i v hv
          have : a = ("value".toList, v.toList) := by simpa using ha
          obtain ⟨b, hb, -, e⟩ := eff_mem hv
          rw [this]; show noNul v.toList = true; rw [e]; exact h b hb
        · cases ha
      · exact opt ha
    · cases ha
  · exact opt ha
  · exact opt ha
  · exact opt ha

/-- The attributes of an element in the source: their values can be written, and their names in the server output are read back. -/
def attrsGood (env : List AV) (ns : Ns) (n : Str) (inSel : Bool) (as : List (String × Exp)) : Bool :=
  let ks := outNames n (as.map (·.1.toList)) inSel
  as.all (fun a => (a.2.abs env).isClean) && ks.all (keyOK ns) && decide ks.Nodup

theorem newAs_abs {env : Env} {a : List AV} (h : Knows D env a) : ∀ (as : List (String × Exp)) {S : Sto}, Safe D S → Safe D (newAs env as S).1 ∧
    ((srvAs (newAs env as S).2).map Prod.fst).Sublist (as.map (·.1.toList)) ∧
    ∀ x ∈ srvAs (newAs env as S).2, ∃ y ∈ as, x.1 = y.1.toList ∧ ∃ v, (y.2.abs a).Mem v ∧ x.2 = v.text.toList
  | [], S, hS => ⟨hS, .slnil, by simp [newAs, srvAs, attrsDom]⟩
  | b :: as, S, hS => by
    obtain ⟨h1, h2⟩ := run_abs h b.2 hS b.1
    obtain ⟨g1, g2, g3⟩ := newAs_abs h as h1
    refine ⟨g1, ?_, ?_⟩
    · simp only [newAs, srvAs, attrsDom, List.map_cons, List.filterMap_cons] at g2 ⊢
      split
      · exact g2.cons _
      · rename_i x hx
        split at hx
        · cases hx
        · cases hx; exact g2.cons_cons _
    · intro x hx
      simp only [newAs, srvAs, attrsDom, List.map_cons, List.filterMap_cons] at g3 hx
      split at hx
      · obtain ⟨y, hy, e⟩ := g3 x hx; exact ⟨y, List.mem_cons_of_mem _ hy, e⟩
      · rename_i z hz
        split at hz
        · cases hz
        · cases hz
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨b, List.mem_cons_self, rfl, _, h2, rfl⟩
          · obtain ⟨y, hy, e⟩ := g3 x hx; exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

theorem attrs_fine {env : Env} {a : List AV} (h : Knows D env a) {ns : Ns} {n : Str} {inSel : Bool} {as : List (String × Exp)}
    (hg : attrsGood a ns n inSel as = true) {S : Sto} (hS : Safe D S) (cs : List (DNode Unit)) {sel : Option String} (hs : inSel = false → sel = none) :
    attrsFine ns (srvAttrs n (srvAs (newAs env as S).2) cs sel) = true := by
  simp only [attrsGood, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg
  obtain ⟨⟨g1, g2⟩, g3⟩ := hg
  obtain ⟨-, h2, h3⟩ := newAs_abs h as hS
  have hsub := out_names (n := n) (cs := cs) h2 hs
  simp only [attrsFine, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨fun x hx => ⟨g2 _ (hsub.subset (List.mem_map.mpr ⟨x, hx, rfl⟩)), out_values (fun y hy => ?_) x hx⟩, hsub.nodup g3⟩
  obtain ⟨z, hz, -, v, hv, e⟩ := h3 y hy
  rw [e]; exact noNul_text (Abs.clean_of (g1 z hz) hv)

/-! ## The condition on the source -/

/-- The names that an element can have. -/
def tagNames (env : List AV) : TagName → Option (List EName)
  | .lit s => some [s]
  | .item ns => match env.getLast? with
    | some ⟨.fin vs, true⟩ => some (vs.map fun v => match v with | .num k => dynName ns (Val.ofCode k).text | _ => ⟨ns, ""⟩)
    | _ => none

/-- A text whose every value the element with text only can contain. -/
def textOnlyOK (m : Str) : Abs → Bool
  | .fin vs => vs.all fun v => decide (v.text = "") || onlyOK m [.text v.text.toList]
  | .clean => decide (clsOf m = .title)
  | .any => false

/-- The content of an element with text only: one text, and for a `textarea` its value instead. -/
def onlyGood (env : List AV) (m : Str) (as : List (String × Exp)) (kids : List Tm) : Bool :=
  if m = "textarea".toList && as.any (fun a => isProp "value" a.1.toList) then
    kids.isEmpty && as.all fun a => !isProp "value" a.1.toList || textOnlyOK m (a.2.abs env)
  else match kids with
    | [] => true
    | [.text e] => plainE e && textOnlyOK m (e.abs env)
    | _ => false

/-- The node is an expression without markup. -/
def plainText : Tm → Bool
  | .text e => plainE e
  | _ => false

mutual
/-- Whether the output of the node may end with a text, if `pt` says it of what is before. -/
def outT (pt : Bool) : Tm → Bool
  | .text e => plainE e
  | .el (.lit tag) _ _ kids => if tag.name = headTag ∨ tag.name = titleTag then pt else if special tag.name.toList then outL pt kids else false
  | _ => false

/-- `outT` of a fragment. -/
def outL (pt : Bool) : List Tm → Bool
  | [] => pt
  | t :: ts => outL (outT pt t) ts
end

mutual
/-- **The server output of the node is read back**: `env` is what is known of the variables, `anc` are the open elements around the node,
    `pt` says that a text may be before it, and `inSel` that it is in a `select` with a value. -/
def goodT (env : List AV) (anc : List Key) (pt inSel : Bool) : Tm → Bool
  | .text e => match e with
    | .un (.html ns) e' => match e'.abs env with
      | .fin vs => vs.all fun v => htmlFine anc inSel ns v.text.toList
      | _ => false
    | e => !pt && okText anc && (e.abs env).isClean
  | .el tag as _ kids => match tagNames env tag with
    | none => false
    | some ts => ts.all fun tg =>
      if tg.name = headTag then goodL env [headK] false false kids && (match tag with | .lit _ => true | _ => false)
      else if special tg.name.toList then goodL env anc pt inSel kids && (match tag with | .lit _ => true | _ => false)
      else if tg.name = titleTag then (match kids with | [.text e] => plainE e && (e.abs env).isClean | _ => false) && (match tag with | .lit _ => true | _ => false)
      else
        let n := tg.name.toList
        okStart anc tg.ns n && nameOKU n && attrsGood env tg.ns n inSel as &&
          if isEmptyEl tg.ns n then isVoid n && kids.isEmpty
          else !voidIn tg.ns n &&
            if isTextOnly (tg.ns, n) then onlyGood env n as kids
            else !rawIn tg.ns n && decide ((tg.ns, n) ≠ (.html, "listing".toList)) && decide (n ≠ "textarea".toList) && (!(decide (n = "option".toList) && inSel) || kids.all plainText) &&
              goodL env ((tg.ns, n) :: anc) false (if n = "select".toList then as.any (fun a => isProp "value" a.1.toList) else inSel) kids
  | .ifb _ a b => goodL env anc false inSel a && goodL env anc false inSel b
  | .each keyed e body => goodL (env ++ [itemAbs keyed e env]) anc false inSel body
  | .comp props script body => props.all (fun p => !p.2 || plainE p.1) && goodL (scriptAbs (propAbs env props) script) anc false inSel body

/-- `goodT` of a fragment. -/
def goodL (env : List AV) (anc : List Key) (pt inSel : Bool) : List Tm → Bool
  | [] => true
  | t :: ts => goodT env anc pt inSel t && goodL env anc (outT pt t) inSel ts
end

/-- **The component with its props can be rendered on the server and read back** in the target of `hydrate`. -/
def _root_.SvelteSSR.Pkg00Front11.App.reads (p : App) : Bool := goodT [] [bodyK] false false p.tm

/-! ## The condition is enough -/

theorem leaf_plain (M : Markers) {e : CE} (h : isHtmlE e = false) (v : String) : srvLeaf M e v = if v = "" then [] else [.text v.toList] := by
  unfold srvLeaf; split
  · cases h
  · rfl

theorem name_known {env : Env} {a : List AV} (h : Knows D env a) {tag : TagName} {ts : List EName} (ht : tagNames a tag = some ts) : tag.name env ∈ ts := by
  cases tag with
  | lit s => cases ht; exact List.mem_singleton.mpr rfl
  | item ns =>
    simp only [tagNames] at ht
    split at ht
    · rename_i vs hl
      cases ht
      have hne : env ≠ [] := by
        intro e
        have := h.len
        rw [e] at this
        have : a = [] := List.eq_nil_of_length_eq_zero this.symm
        rw [this] at hl; cases hl
      rw [List.getLast?_eq_getElem?] at hl
      have he : env[a.length - 1]? = some (env.getLast hne) := by
        rw [← h.len, ← List.getLast?_eq_getElem?, List.getLast?_eq_some_getLast hne]
      obtain ⟨h1, h2, -⟩ := h.abs _ _ _ he hl
      obtain ⟨k, hk⟩ := h2 rfl
      have hm : Val.num k ∈ vs := h1 (.num k) (by rw [hk]; rfl)
      refine List.mem_map.mpr ⟨.num k, hm, ?_⟩
      simp only [TagName.name, List.getLast?_eq_some_getLast hne, hk]
    · cases ht

theorem Fine.keys {M : Markers} (hM : M.OK) {anc : List Key} {inSel : Bool} {f : Nat → Sto → Sto × List (DNode Unit)} :
    ∀ (ks : List Nat) (S : Sto), (∀ k ∈ ks, ∀ S, Safe D S → (∃ o, Fine anc false inSel (f k S).2 o) ∧ Safe D (f k S).1) → Safe D S →
      Fine anc false inSel (itemsOut M (Pkg00Front22.srvKeys f ks S).2) false ∧ Safe D (Pkg00Front22.srvKeys f ks S).1
  | [], S, _, hS => ⟨.nil _ _ _, hS⟩
  | k :: ks, S, hf, hS => by
    obtain ⟨⟨o, h1⟩, h2⟩ := hf k List.mem_cons_self S hS
    obtain ⟨g1, g2⟩ := Fine.keys hM ks _ (fun j hj => hf j (List.mem_cons_of_mem _ hj)) h2
    refine ⟨?_, g2⟩
    have := (h1.append (.comment hM.sep_ok o inSel)).append g1
    simpa [itemsOut, Pkg00Front22.srvKeys] using this

theorem live_leaf (x : Bool) (v : String) : liveL x (if v = "" then [] else [.text v.toList]) = if v = "" then [] else [.text v.toList] := by
  split <;> rfl

theorem pieces_leaf (x : Bool) (v : String) : piecesL x (if v = "" then [] else [.text v.toList]) = [] := by
  split <;> rfl

/-- Texts are the same with and without the nodes of `{@html}` tags. -/
theorem texts_same (M : Markers) {env : Env} {a : List AV} (h : Knows D env a) : ∀ (ts : List Tm) (L : Path) (i : Nat) (S : Sto), ts.all plainText = true →
    liveL false (Pkg00Front22.srvL M ts L i env S).2 = liveL true (Pkg00Front22.srvL M ts L i env S).2
  | [], _, _, _, _ => rfl
  | t :: ts, L, i, S, ht => by
    simp only [List.all_cons, Bool.and_eq_true] at ht
    cases t with
    | text e =>
      simp only [Pkg00Front22.srvL, liveL_append, texts_same M h ts L _ _ ht.2, Pkg00Front22.srv, leaf_plain M (close_html h ht.1), live_leaf]
    | _ => cases ht.1

mutual
/-- **Every output of a good source is read back.** -/
theorem srv_fine {M : Markers} (hM : M.OK) : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto) (a : List AV) (anc : List Key) (pt inSel : Bool), Knows D env a → Safe D S → Agree D L a t →
    goodT a anc pt inSel t = true → Fine anc pt inSel (Pkg00Front22.srv M t L env S).2 (outT pt t) ∧ Safe D (Pkg00Front22.srv M t L env S).1
  | .text e, L, env, S, a, anc, pt, inSel, hk, hS, hD, h => by
    obtain ⟨h1, h2⟩ := run_abs hk e hS ""
    refine ⟨?_, h1⟩
    by_cases hp : plainE e = true
    · have h : (!pt && okText anc && (e.abs a).isClean) = true := by
        cases e with
        | un f e => cases f <;> first | exact h | cases hp
        | _ => exact h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨rfl, h3⟩, h4⟩ := h
      simp only [Pkg00Front22.srv, leaf_plain M (close_html hk hp), outT, hp]
      exact .text (noNul_text (Abs.clean_of h4 h2)) h3
    · obtain ⟨ns, e', rfl⟩ : ∃ ns e', e = .un (.html ns) e' := by
        cases e with
        | un f e => cases f <;> first | exact ⟨_, _, rfl⟩ | exact absurd rfl hp
        | _ => exact absurd rfl hp
      simp only [goodT] at h
      split at h
      · rename_i vs hv
        simp only [Exp.abs, hv, Abs.map] at h2
        obtain ⟨y, hy, he⟩ := List.mem_map.mp h2
        have := List.all_eq_true.mp h y hy
        simp only [Pkg00Front22.srv, Exp.close, srvLeaf]
        have he' : (newRec "" (Exp.close env (.un (.html ns) e')) S).2.v.v.text = y.text := by rw [← he]; rfl
        simp only [Exp.close] at he'
        rw [he']
        exact .html hM this pt
      · cases h
  | .el tag as click kids, L, env, S, a, anc, pt, inSel, hk, hS, hD, h => by
    obtain ⟨s1, s2, s3⟩ := newAs_abs hk as hS
    simp only [goodT] at h
    split at h
    · cases h
    · rename_i ts hts
      replace h := List.all_eq_true.mp h _ (name_known hk hts)
      generalize htg : tag.name env = tg at h
      simp only [Pkg00Front22.srv, htg]
      split at h
      · -- the content of `document.head`
        rename_i hh
        simp only [Bool.and_eq_true] at h
        obtain ⟨g1, g2⟩ := srvL_fine hM kids L 0 env _ a [headK] false false hk s1 hD.el h.1
        refine ⟨?_, g2⟩
        have ho : outT pt (.el tag as click kids) = pt := by
          cases tag with
          | lit s => simp only [TagName.name] at htg; subst htg; simp [outT, hh]
          | item ns => cases h.2
        rw [ho]
        simp only [inTag, hh, ite_true]
        have g1 := Fine.root hM .head g1
        have hl : ∀ x, liveL x [(.element tg.ns headTag.toList (srvAs (newAs env as S).2) [] (rootOut M .head (Pkg00Front22.srvL M kids L 0 env (newAs env as S).1).2) : DNode Unit)] = [] := fun x => by
          simp [liveL, liveN]
        have hp : ∀ x, piecesL x [(.element tg.ns headTag.toList (srvAs (newAs env as S).2) [] (rootOut M .head (Pkg00Front22.srvL M kids L 0 env (newAs env as S).1).2) : DNode Unit)] =
            liveL x (rootOut M .head (Pkg00Front22.srvL M kids L 0 env (newAs env as S).1).2) :: piecesL x (rootOut M .head (Pkg00Front22.srvL M kids L 0 env (newAs env as S).1).2) := fun x => by
          simp [piecesL, piecesN]
        generalize rootOut M .head (Pkg00Front22.srvL M kids L 0 env (newAs env as S).1).2 = X at g1 hl hp
        refine ⟨fun sel _ => ?_, fun p => ?_, ?_, ?_⟩
        · rw [view, view, hl, hl]; exact ⟨.nil _ _, id⟩
        · rw [hp, hp]
          simp only [List.flatten_cons, sview_append]
          exact ((g1 p).body none (fun _ => rfl)).1.append ((g1 p).head _)
        · rw [hp, hp]
          simp only [List.flatten_cons, titles_append, (g1 false).own.1, (g1 false).titles.1, List.mem_append]
          exact ⟨trivial, fun t ht => ht.elim ((g1 false).own.2 t) ((g1 false).titles.2 t)⟩
        · rw [hl, hl]; exact ⟨rfl, by simp [titlesL]⟩
      · rename_i hh
        have hh' : tg.name.toList ≠ headTag.toList := fun e => hh (String.toList_inj.mp e)
        simp only [inTag, hh, ite_false]
        split at h
        · -- a special element: its content
          rename_i hsp
          simp only [Bool.and_eq_true] at h
          obtain ⟨g1, g2⟩ := srvL_fine hM kids L 0 env _ a anc pt inSel hk s1 hD.el h.1
          refine ⟨?_, g2⟩
          have ho : outT pt (.el tag as click kids) = outL pt kids := by
            cases tag with
            | lit s =>
              simp only [TagName.name] at htg; subst htg
              have : s.name ≠ titleTag := by intro e; rw [e] at hsp; revert hsp; decide
              simp [outT, hh, hsp, this]
            | item ns => cases h.2
          rw [ho]
          generalize (Pkg00Front22.srvL M kids L 0 env (newAs env as S).1).2 = X at g1
          have hl : ∀ x, liveL x [(.element tg.ns tg.name.toList (srvAs (newAs env as S).2) [] X : DNode Unit)] = liveL x X := fun x => by
            simp [liveL, liveN, hh', hsp]
          have hp : ∀ x, piecesL x [(.element tg.ns tg.name.toList (srvAs (newAs env as S).2) [] X : DNode Unit)] = piecesL x X := fun x => by
            simp [piecesL, piecesN, hh']
          exact ⟨fun sel hs => by rw [view, view, hl, hl]; exact g1.body sel hs, fun p => by rw [hp, hp]; exact g1.head p,
            by rw [hp, hp]; exact g1.titles, by rw [hl, hl]; exact g1.own⟩
        · rename_i hsp
          split at h
          · -- a title in `document.head`
            rename_i hti
            simp only [Bool.and_eq_true] at h
            obtain ⟨h, hlit⟩ := h
            split at h
            · rename_i e
              simp only [Bool.and_eq_true] at h
              obtain ⟨r1, r2⟩ := run_abs hk e s1 ""
              have hv := noNul_text (Abs.clean_of h.2 r2)
              have hX : (Pkg00Front22.srvL M [.text e] L 0 env (newAs env as S).1).2 = if (newRec "" (e.close env) (newAs env as S).1).2.v.v.text = "" then [] else
                  [.text (newRec "" (e.close env) (newAs env as S).1).2.v.v.text.toList] := by
                simp only [Pkg00Front22.srvL, Pkg00Front22.srv, leaf_plain M (close_html hk h.1), List.append_nil]
              refine ⟨?_, r1⟩
              have ho : outT pt (.el tag as click [.text e]) = pt := by
                cases tag with
                | lit s => simp only [TagName.name] at htg; subst htg; simp [outT, hti]
                | item ns => cases hlit
              rw [ho, hX]
              generalize (newRec "" (e.close env) (newAs env as S).1).2.v.v.text = v at hv
              rw [hti]
              have hsp' : special titleTag.toList = false := by decide
              have hht : titleTag.toList ≠ headTag.toList := by decide
              have hl : ∀ x, liveL x [(.element tg.ns titleTag.toList (srvAs (newAs env as S).2) [] (if v = "" then [] else [.text v.toList]) : DNode Unit)] =
                  [.element tg.ns titleTag.toList (srvAs (newAs env as S).2) [] (if v = "" then [] else [.text v.toList])] := fun x => by
                simp only [liveL, liveN, hht, hsp', ite_false, Bool.false_eq_true, live_leaf, List.append_nil]
              have hp : ∀ x, piecesL x [(.element tg.ns titleTag.toList (srvAs (newAs env as S).2) [] (if v = "" then [] else [.text v.toList]) : DNode Unit)] = [] := fun x => by
                simp only [piecesL, piecesN, hht, ite_false, pieces_leaf, List.append_nil]
              refine ⟨fun sel _ => ?_, fun p => by rw [hp, hp]; exact .nil _ _, by rw [hp, hp]; exact ⟨rfl, by simp [titlesL]⟩, ?_⟩
              · rw [view, view, hl, hl]
                simp only [Pkg00Front25.srvL, Pkg00Front25.srvN, ite_true, List.append_nil]
                exact ⟨.nil _ _, id⟩
              · rw [hl, hl]
                refine ⟨rfl, fun t ht => ?_⟩
                have : t = v := by
                  simp only [titlesL, titlesN, ite_true, List.append_nil, List.mem_singleton] at ht
                  rw [ht]; split
                  · rename_i e; rw [e]; rfl
                  · simp [textL, textN]
                rw [this]; exact hv
            · cases h
          · -- an element of the document
            rename_i hti
            have hti' : tg.name.toList ≠ titleTag.toList := fun e => hti (String.toList_inj.mp e)
            simp only [Bool.and_eq_true] at h
            obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
            have ho : outT pt (.el tag as click kids) = false := by
              cases tag with
              | lit s => simp only [TagName.name] at htg; subst htg; simp [outT, hh, hti, hsp]
              | item ns => rfl
            rw [ho]
            have hat := fun (cs : List (DNode Unit)) (sel : Option String) (hs : inSel = false → sel = none) => attrs_fine hk h3 hS cs hs
            have hsp : special tg.name.toList = false := by simpa using hsp
            have hl : ∀ x X, liveL x [(.element tg.ns tg.name.toList (srvAs (newAs env as S).2) [] X : DNode Unit)] =
                [.element tg.ns tg.name.toList (srvAs (newAs env as S).2) [] (liveL x X)] := fun x X => by
              simp [liveL, liveN, hh', hsp]
            have hp : ∀ x X, piecesL x [(.element tg.ns tg.name.toList (srvAs (newAs env as S).2) [] X : DNode Unit)] = piecesL x X := fun x X => by
              simp [piecesL, piecesN, hh']
            have hview : ∀ x X sel, view x sel [(.element tg.ns tg.name.toList (srvAs (newAs env as S).2) [] X : DNode Unit)] =
                [.element tg.ns tg.name.toList (srvAttrs tg.name.toList (srvAs (newAs env as S).2) (liveL x X) sel) []
                  (if tg.name.toList = "textarea".toList && (effOf (srvAs (newAs env as S).2) "value").isSome then
                    (match (effOf (srvAs (newAs env as S).2) "value").getD "" with | "" => [] | v => [.text v.toList])
                  else Pkg00Front25.srvL (if tg.name.toList = "select".toList then effOf (srvAs (newAs env as S).2) "value" else sel) (liveL x X))] := fun x X sel => by
              rw [view, hl]
              simp only [Pkg00Front25.srvL, Pkg00Front25.srvN, hti', ite_false, List.append_nil]
              rfl
            have htl : ∀ x X, titlesL (liveL x [(.element tg.ns tg.name.toList (srvAs (newAs env as S).2) [] X : DNode Unit)]) = titlesL (liveL x X) := fun x X => by
              rw [hl]; simp only [titlesL, titlesN, hti', ite_false, List.append_nil]
            have hend : ∀ (n : DNode Unit), n.isText = false → endsText pt [n] = false := fun n hn => hn
            generalize hAS : srvAs (newAs env as S).2 = AS at s2 s3 hat hl hp hview htl
            split at h4
            · -- no content
              rename_i hem
              simp only [Bool.and_eq_true, List.isEmpty_iff] at h4
              obtain ⟨hv, rfl⟩ := h4
              have hns := empty_html hem
              have htx : tg.name.toList ≠ "textarea".toList := by
                intro e; rw [e] at hem; rw [hns] at hem; revert hem; decide
              refine ⟨⟨fun sel hs => ?_, fun p => by rw [hp, hp]; exact .nil _ _, by rw [hp, hp]; exact ⟨rfl, by simp [Pkg00Front22.srvL, piecesL, titlesL]⟩,
                by rw [htl, htl]; exact ⟨rfl, by simp [Pkg00Front22.srvL, liveL, titlesL]⟩⟩, s1⟩
              rw [hview, hview]
              have hat := hat [] sel hs
              simp only [Pkg00Front22.srvL, liveL, Pkg00Front25.srvL, htx, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
              rw [hns] at h1 hat hem ⊢
              exact ⟨.void h1 h2 hat hv hem pt, fun _ => hend _ rfl⟩
            · rename_i hem
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
              obtain ⟨hv, h4⟩ := h4
              split at h4
              · -- text only
                rename_i hto
                have hns := only_html hto
                have hsel : tg.name.toList ≠ "select".toList := by
                  intro e; rw [e, hns] at hto; revert hto; decide
                have hopt : tg.name.toList ≠ "option".toList := by
                  intro e; rw [e, hns] at hto; revert hto; decide
                have hone : ∀ (v : String), (v = "" ∨ onlyOK tg.name.toList [.text v.toList] = true) →
                    onlyOK tg.name.toList (if v = "" then [] else [.text v.toList]) = true := fun v hv => by
                  split
                  · rfl
                  · rename_i hne; exact hv.resolve_left hne
                have hread : ∀ {sel : Option String} {A : List (DNode Unit)} (cs : List (DNode Unit)), (inSel = false → sel = none) → onlyOK tg.name.toList A = true →
                    Reads anc pt [.element tg.ns tg.name.toList (srvAttrs tg.name.toList AS cs sel) [] A] [.element tg.ns tg.name.toList (srvAttrs tg.name.toList AS cs sel) [] A] := fun {sel A} cs hs hA => by
                  have hat := hat cs sel hs
                  rw [hns] at h1 hat hto ⊢
                  exact .only h1 h2 hat hto hA pt
                have hval : ∀ {e : Exp} {x : Val}, textOnlyOK tg.name.toList (e.abs a) = true → (e.abs a).Mem x → x.text = "" ∨ onlyOK tg.name.toList [.text x.text.toList] = true := by
                  intro e x hc hx
                  cases he : e.abs a with
                  | any => rw [he] at hc; cases hc
                  | clean =>
                    rw [he] at hc hx
                    have hc : clsOf tg.name.toList = .title := of_decide_eq_true hc
                    by_cases hne : x.text = ""
                    · exact .inl hne
                    · right
                      have hr : isRaw tg.name.toList = false := by
                        cases hr : isRaw tg.name.toList with
                        | false => rfl
                        | true =>
                          have : ∀ n ∈ rawNames, clsOf n ≠ .title := by decide
                          exact absurd hc (this _ (by simpa [isRaw] using hr))
                      simp only [onlyOK, noNul_text hx, hr, Bool.false_eq_true, ite_false, hc, Bool.and_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
                      exact not_empty hne
                  | fin vs =>
                    rw [he] at hc hx
                    have := List.all_eq_true.mp hc x hx
                    simpa using this
                unfold onlyGood at h4
                split at h4
                · -- a `textarea` with a value
                  rename_i hta
                  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h4 hta
                  obtain ⟨rfl, h4⟩ := h4
                  refine ⟨⟨fun sel hs => ?_, fun p => by rw [hp, hp]; exact .nil _ _, by rw [hp, hp]; exact ⟨rfl, by simp [Pkg00Front22.srvL, piecesL, titlesL]⟩,
                    by rw [htl, htl]; exact ⟨rfl, by simp [Pkg00Front22.srvL, liveL, titlesL]⟩⟩, s1⟩
                  rw [hview, hview]
                  simp only [Pkg00Front22.srvL, liveL, Pkg00Front25.srvL, hta.1, decide_true, Bool.true_and]
                  refine ⟨?_, fun _ => hend _ rfl⟩
                  rw [← hta.1]
                  refine hread [] hs ?_
                  split
                  · rename_i he
                    obtain ⟨v, he⟩ := Option.isSome_iff_exists.mp he
                    obtain ⟨b, hb, hb1, hb2⟩ := eff_mem he
                    obtain ⟨y, hy, e1, x, hx, e2⟩ := s3 b hb
                    have hy4 := List.all_eq_true.mp h4 y hy
                    rw [← e1, hb1] at hy4
                    simp only [Bool.not_true, Bool.false_or] at hy4
                    have hvx : v = x.text := String.toList_inj.mp (hb2.trans e2)
                    rw [he]
                    have := hone v (by rw [hvx]; exact hval hy4 hx)
                    simp only [Option.getD_some]
                    split
                    · rfl
                    · rename_i hne; rwa [ite_eq_right hne] at this
                  · rfl
                · rename_i hta
                  have hta' : (decide (tg.name.toList = "textarea".toList) && (effOf AS "value").isSome) = false := by
                    cases hq : (decide (tg.name.toList = "textarea".toList) && (effOf AS "value").isSome) with
                    | false => rfl
                    | true =>
                      exfalso
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
                      have h5 := eff_any hq.2 s2
                      rw [List.any_map] at h5
                      apply hta
                      simp only [Bool.and_eq_true, decide_eq_true_eq]
                      exact ⟨hq.1, h5⟩
                  split at h4
                  · refine ⟨⟨fun sel hs => ?_, fun p => by rw [hp, hp]; exact .nil _ _, by rw [hp, hp]; exact ⟨rfl, by simp [Pkg00Front22.srvL, piecesL, titlesL]⟩,
                      by rw [htl, htl]; exact ⟨rfl, by simp [Pkg00Front22.srvL, liveL, titlesL]⟩⟩, s1⟩
                    rw [hview, hview, hta']
                    simp only [Pkg00Front22.srvL, liveL, Pkg00Front25.srvL, Bool.false_eq_true, ite_false]
                    exact ⟨hread [] hs rfl, fun _ => hend _ rfl⟩
                  · rename_i e
                    simp only [Bool.and_eq_true] at h4
                    obtain ⟨r1, r2⟩ := run_abs hk e s1 ""
                    have hX : (Pkg00Front22.srvL M [.text e] L 0 env (newAs env as S).1).2 = if (newRec "" (e.close env) (newAs env as S).1).2.v.v.text = "" then [] else
                        [.text (newRec "" (e.close env) (newAs env as S).1).2.v.v.text.toList] := by
                      simp only [Pkg00Front22.srvL, Pkg00Front22.srv, leaf_plain M (close_html hk h4.1), List.append_nil]
                    refine ⟨?_, r1⟩
                    rw [hX]
                    have hA := hone _ (hval h4.2 r2)
                    generalize (newRec "" (e.close env) (newAs env as S).1).2.v.v.text = v at hA
                    refine ⟨fun sel hs => ?_, fun p => by rw [hp, hp, pieces_leaf, pieces_leaf]; exact .nil _ _,
                      by rw [hp, hp, pieces_leaf, pieces_leaf]; exact ⟨rfl, by simp [titlesL]⟩, ?_⟩
                    · rw [hview, hview, hta']
                      simp only [Bool.false_eq_true, ite_false, live_leaf]
                      have hvw : ∀ sel, Pkg00Front25.srvL sel (if v = "" then [] else [.text v.toList]) = if v = "" then [] else [.text v.toList] := fun sel => by
                        split <;> rfl
                      rw [hvw]
                      exact ⟨hread _ hs hA, fun _ => hend _ rfl⟩
                    · rw [htl, htl, live_leaf, live_leaf]
                      refine ⟨rfl, ?_⟩
                      split <;> simp [titlesL, titlesN]
                  · cases h4
              · -- an element with content
                rename_i hto
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h4
                obtain ⟨⟨⟨⟨hr, hli⟩, hta⟩, hopt⟩, h4⟩ := h4
                obtain ⟨g1, g2⟩ := srvL_fine hM kids L 0 env _ a ((tg.ns, tg.name.toList) :: anc) false _ hk s1 hD.el h4
                refine ⟨⟨fun sel hs => ?_, fun p => by rw [hp, hp]; exact g1.head p, by rw [hp, hp]; exact g1.titles, by rw [htl, htl]; exact g1.own⟩, g2⟩
                have htx : (decide (tg.name.toList = "textarea".toList) && (effOf AS "value").isSome) = false := by
                  cases hq : (decide (tg.name.toList = "textarea".toList) && (effOf AS "value").isSome) with
                  | false => rfl
                  | true =>
                    exfalso
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
                    exact hta hq.1
                rw [hview, hview, htx]
                simp only [Bool.false_eq_true, ite_false]
                have hsel : (if tg.name.toList = "select".toList then as.any (fun a => isProp "value" a.1.toList) else inSel) = false →
                    (if tg.name.toList = "select".toList then effOf AS "value" else sel) = none := by
                  split
                  · intro hn
                    cases hq : effOf AS "value" with
                    | none => rfl
                    | some v =>
                      have h5 := eff_any (p := "value") (by rw [hq]; rfl) s2
                      rw [List.any_map] at h5
                      have h5 : as.any (fun a => isProp "value" a.1.toList) = true := h5
                      rw [hn] at h5; cases h5
                  · exact hs
                obtain ⟨b1, -⟩ := g1.body _ hsel
                refine ⟨?_, fun _ => hend _ rfl⟩
                have hsame : srvAttrs tg.name.toList AS (liveL false (Pkg00Front22.srvL M kids L 0 env (newAs env as S).1).2) sel =
                    srvAttrs tg.name.toList AS (liveL true (Pkg00Front22.srvL M kids L 0 env (newAs env as S).1).2) sel := by
                  by_cases ho : tg.name.toList = "option".toList
                  · cases hin : inSel with
                    | false => rw [hs hin]; unfold srvAttrs; simp only [show ∀ x : String, ((none : Option String) == some x) = false from fun _ => rfl, Bool.and_false]; rfl
                    | true =>
                      rw [ho, hin] at hopt
                      have : kids.all plainText = true := by simpa using hopt
                      rw [texts_same M hk kids L 0 _ this]
                  · unfold srvAttrs; rw [decide_eq_false ho]; rfl
                rw [hsame]
                exact .el h1 h2 (hat _ sel hs) hv (by simpa using hem) (by simpa using hto) hr hli b1 pt
  | .ifb c x y, L, env, S, a, anc, pt, inSel, hk, hS, hD, h => by
    simp only [goodT, Bool.and_eq_true] at h
    obtain ⟨h1, -⟩ := run_abs hk c hS ""
    simp only [Pkg00Front22.srv]
    split
    · obtain ⟨g1, g2⟩ := srvL_fine hM x (L ++ [0]) 0 env _ a anc false inSel hk h1 hD.ifT h.1
      exact ⟨g1.blk hM _ pt, g2⟩
    · obtain ⟨g1, g2⟩ := srvL_fine hM y (L ++ [1]) 0 env _ a anc false inSel hk h1 hD.ifF h.2
      exact ⟨g1.blk hM _ pt, g2⟩
  | .each keyed c body, L, env, S, a, anc, pt, inSel, hk, hS, hD, h => by
    simp only [goodT] at h
    obtain ⟨h1, h2⟩ := run_safe (c.close env) hS
    obtain ⟨g1, g2⟩ := Fine.keys hM (anc := anc) (inSel := inSel)
      (f := fun k S' => Pkg00Front22.srvL M body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k])
        (putVar ((Blk.each keyed body).var L (c.close env) k) (newRec "" (c.close env) S).2.v k S').1)
      (keysOf keyed (newRec "" (c.close env) S).2.v.v) (newRec "" (c.close env) S).1
      (fun k hk' S' hS' => by
        obtain ⟨g1, g2⟩ := srvL_fine hM body (L ++ [k]) 0 _ _ _ anc false inSel (hk.item keyed c L h2 hk') (putVar_safe h2 hS') (hD.each k) h
        exact ⟨⟨_, g1⟩, g2⟩) h1
    exact ⟨g1.root hM _ pt, g2⟩
  | .comp props script body, L, env, S, a, anc, pt, inSel, hk, hS, hD, h => by
    simp only [goodT, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hk1 := hk.props h1
    obtain ⟨g1, g2⟩ := srvL_fine hM body L 0 _ _ _ anc false inSel (hk1.script hD.script) (runSc_safe (j := 0) hk1 hD.script hS) hD.body h2
    exact ⟨g1.blk hM _ pt, g2⟩

theorem srvL_fine {M : Markers} (hM : M.OK) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto) (a : List AV) (anc : List Key) (pt inSel : Bool), Knows D env a → Safe D S → AgreeL D L i a ts →
    goodL a anc pt inSel ts = true → Fine anc pt inSel (Pkg00Front22.srvL M ts L i env S).2 (outL pt ts) ∧ Safe D (Pkg00Front22.srvL M ts L i env S).1
  | [], _, _, _, _, _, _, _, _, _, hS, _, _ => ⟨.nil _ _ _, hS⟩
  | t :: ts, L, i, env, S, a, anc, pt, inSel, hk, hS, hD, h => by
    simp only [goodL, Bool.and_eq_true] at h
    obtain ⟨g1, g2⟩ := srv_fine hM t (L ++ [i]) env S a anc pt inSel hk hS hD.head h.1
    obtain ⟨k1, k2⟩ := srvL_fine hM ts L (i + 1) env _ a anc _ inSel hk g2 hD.tail h.2
    exact ⟨g1.append k1, k2⟩
end

end SvelteSSR.Pkg00Front28
