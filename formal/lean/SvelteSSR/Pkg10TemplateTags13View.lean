/-
  Annex D.7 (SvelteSSR), package 10-template-tags-13: what mount and update do to the DOM.

  * `runTag_eq`: one run of the effect of an HTML tag, on the whole list of children of its parent, with any
    other nodes before and after its place;
  * `Rel`: what one update must do to every HTML tag at any depth, the instance being any instance of the template
    (also one whose sole tags have children that other code put there);
  * `mount_ok`, `update_ok`: mount and update do that, and never fail except for an exception of an expression;
  * `rel_view`: after an update the DOM is the view of the new values;
  * `mount_ran`, `update_ran`: only `script` elements of the template itself run.
-/
import SvelteSSR.Pkg10TemplateTags13

namespace SvelteSSR.Pkg10TemplateTags13

open SvelteCore
open SvelteRender (Ns normTag creationNs)

set_option autoImplicit false

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem ite_rel {c : Prop} [Decidable c] {a b a' b' : Prop} (h : if c then a else b) (h1 : a → a') (h2 : b → b') :
    if c then a' else b' := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h ⊢; exact h1 h
  · rw [ite_eq_right hc] at h ⊢; exact h2 h

theorem pure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

/-! ## Created nodes -/

mutual
/-- The identities of a node and of everything below it. -/
def D.ids : D → List Nat
  | .text i _ | .comment i _ | .anchor i => [i]
  | .elem i _ _ _ _ ks => i :: idsL ks
def idsL : List D → List Nat
  | [] => []
  | d :: ds => d.ids ++ idsL ds
end

theorem id_mem_ids (d : D) : d.id ∈ d.ids := by cases d <;> simp [D.id, D.ids]

theorem id_mem_idsL {d : D} {ds : List D} (h : d ∈ ds) : d.id ∈ idsL ds := by
  induction ds with
  | nil => cases h
  | cons e ds ih =>
    simp only [idsL, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl (id_mem_ids d)
    · exact .inr (ih h)

theorem stripL_append (a b : List D) : stripL (a ++ b) = stripL a ++ stripL b := by
  induction a with
  | nil => rfl
  | cons d a ih => simp [stripL, ih]

theorem idsL_append (a b : List D) : idsL (a ++ b) = idsL a ++ idsL b := by
  induction a with
  | nil => rfl
  | cons d a ih => simp [idsL, ih]

mutual
theorem create_strip (b : Bool) : ∀ (f : F) (n : Nat), (create b f n).1.strip = [f]
  | .text _, _ | .comment _, _ => rfl
  | .elem ns nm as ks, n => by simp [create, D.strip, createL_strip b ks (n + 1)]
theorem createL_strip (b : Bool) : ∀ (fs : List F) (n : Nat), stripL (createL b fs n).1 = fs
  | [], _ => rfl
  | f :: fs, n => by simp [createL, stripL, create_strip b f n, createL_strip b fs]
end

mutual
theorem create_ids (b : Bool) : ∀ (f : F) (n : Nat),
    n ≤ (create b f n).2 ∧ ∀ i ∈ (create b f n).1.ids, n ≤ i ∧ i < (create b f n).2
  | .text _, n | .comment _, n => by simp [create, D.ids]
  | .elem ns nm as ks, n => by
    have h := createL_ids b ks (n + 1)
    simp only [create, D.ids, List.mem_cons]
    refine ⟨by omega, ?_⟩
    rintro i (rfl | hi)
    · omega
    · have := h.2 i hi; omega
theorem createL_ids (b : Bool) : ∀ (fs : List F) (n : Nat),
    n ≤ (createL b fs n).2 ∧ ∀ i ∈ idsL (createL b fs n).1, n ≤ i ∧ i < (createL b fs n).2
  | [], n => by simp [createL, idsL]
  | f :: fs, n => by
    have h1 := create_ids b f n
    have h2 := createL_ids b fs (create b f n).2
    simp only [createL, idsL, List.mem_append]
    refine ⟨by omega, ?_⟩
    rintro i (hi | hi)
    · have := h1.2 i hi; omega
    · have := h2.2 i hi; omega
end

mutual
/-- **The parser sets the flag "already started"**: no `script` element created for a fragment ever runs. -/
theorem create_runs : ∀ (f : F) (n : Nat), (create true f n).1.runs = []
  | .text _, _ | .comment _, _ => rfl
  | .elem ns nm as ks, n => by simp [create, D.runs, createL_runs ks (n + 1)]
theorem createL_runs : ∀ (fs : List F) (n : Nat), runsL (createL true fs n).1 = []
  | [], _ => rfl
  | f :: fs, n => by simp [createL, runsL, create_runs f n, createL_runs fs]
end

/-! ## One run of the effect -/

section
variable {V : Type} (J : JS V) (P : Parser)

theorem toStr_norm (L : Laws J P) {v : V} {s : String}
    (h : (if J.nullish v then pure "" else J.toStr v) = .ok s) : J.toStr (norm J v) = .ok s := by
  unfold norm
  split at h
  · rename_i hn; rw [ite_eq_left hn, L.empty]; exact h
  · rename_i hn; rw [ite_eq_right hn]; exact h

theorem insertBefore_at (a : Nat) (new pre post : List D) (h : ∀ d ∈ pre, d.id ≠ a) :
    insertBefore a new (pre ++ .anchor a :: post) = pre ++ new ++ .anchor a :: post := by
  induction pre with
  | nil => simp [insertBefore, D.id]
  | cons d pre ih =>
    have h1 : (d.id == a) = false := by simpa using h d List.mem_cons_self
    simp [insertBefore, h1, ih fun e he => h e (List.mem_cons_of_mem _ he)]

theorem filter_place (ns : List Nat) (a : Nat) (nodes pre post : List D) (hn : ∀ d ∈ nodes, d.id ∈ ns)
    (ha : a ∉ ns) (h1 : ∀ d ∈ pre, d.id ∉ ns) (h2 : ∀ d ∈ post, d.id ∉ ns) :
    (pre ++ nodes ++ .anchor a :: post).filter (fun d => !ns.contains d.id) = pre ++ .anchor a :: post := by
  have e1 : pre.filter (fun d => !ns.contains d.id) = pre :=
    List.filter_eq_self.mpr fun d hd => by simpa using h1 d hd
  have e2 : post.filter (fun d => !ns.contains d.id) = post :=
    List.filter_eq_self.mpr fun d hd => by simpa using h2 d hd
  have e3 : nodes.filter (fun d => !ns.contains d.id) = [] :=
    List.filter_eq_nil_iff.mpr fun d hd => by simpa using hn d hd
  rw [List.filter_append, List.filter_append, List.filter_cons, e1, e2, e3]
  have : (!ns.contains (D.anchor a).id) = true := by simpa [D.id] using ha
  rw [ite_eq_left this]; simp

/-- The nodes that a run creates for the String `s`, and the identities it uses up. -/
def fresh (c : Ctx) (s : String) (w : W) : List D := (createL true (P c s) w.next).1
def after (c : Ctx) (s : String) (w : W) : W := { w with next := (createL true (P c s) w.next).2 }

theorem inserted_set (c : Ctx) (s : String) (w : W) :
    inserted (setInner P c s w).1 (setInner P c s w).2 = after P c s w := by
  simp [inserted, setInner, after, createL_runs]

/-- **An HTML tag that is not sole, on the whole list of children of its parent** (html-tag.insert,
    html-tag.nullish, html-tag.tostring, html-tag.siblings, html-tag.update). `pre` and `post` are any other
    nodes before the place of the tag and after its anchor, and `nodes` the nodes of the previous value. For a value that is not strictly equal to the previous one,
    exactly `nodes` are removed, and the nodes of the String of the value stand in their place, between `pre` and
    `post`, as their siblings. For a strictly equal value the list is the same. No `script` element runs. -/
theorem runTag_eq (L : Laws J P) (c : Ctx) (a : Nat) (st : St V) {v0 : V} {s : String}
    (hs : (if J.nullish v0 then pure "" else J.toStr v0) = .ok s) (nodes pre post : List D) (w : W)
    (hn : ∀ d ∈ nodes, d.id ∈ st.nodes) (ha : a ∉ st.nodes) (hp : ∀ d ∈ pre, d.id ≠ a)
    (h1 : ∀ d ∈ pre, d.id ∉ st.nodes) (h2 : ∀ d ∈ post, d.id ∉ st.nodes) :
    runTag J P false c a st v0 (pre ++ nodes ++ .anchor a :: post) w =
      .ok (if J.strictEq (norm J v0) st.prev then (st, pre ++ nodes ++ .anchor a :: post, w)
        else (⟨norm J v0, (fresh P c s w).map D.id⟩, pre ++ fresh P c s w ++ .anchor a :: post, after P c s w)) := by
  have ht := toStr_norm J P L hs
  unfold runTag
  dsimp only
  split
  · rfl
  · rw [filter_place st.nodes a nodes pre post hn ha h1 h2]
    by_cases he : J.strictEq (norm J v0) J.empty = true
    · have : s = "" := by have := L.eqEmpty _ he; rw [ht] at this; exact Except.ok.inj this
      subst this
      simp [he, fresh, after, L.parse, createL]
    · simp only [he, Bool.false_eq_true, ↓reduceIte, ht, bind, Except.bind, pure, Except.pure]
      rw [inserted_set]
      simp only [setInner, insertBefore_at a _ pre post hp]
      rfl

/-- **A sole HTML tag** (html-tag.only-child, html-tag.update): for a value that is not strictly equal to the
    previous one, the children of the parent are replaced by the nodes of the String, parsed with the parent `c`
    as the context, whatever the children `kids` were, also nodes that the tag did not insert. For a
    strictly equal value `kids` stay as they are. No `script` element runs. -/
theorem runTag_sole (L : Laws J P) (c : Ctx) (a : Nat) (st : St V) {v0 : V} {s : String}
    (hs : (if J.nullish v0 then pure "" else J.toStr v0) = .ok s) (kids : List D) (w : W) :
    runTag J P true c a st v0 kids w =
      .ok (if J.strictEq (norm J v0) st.prev then (st, kids, w)
        else (⟨norm J v0, (fresh P c s w).map D.id⟩, fresh P c s w, after P c s w)) := by
  have ht := toStr_norm J P L hs
  unfold runTag
  dsimp only
  split
  · rfl
  · simp only [↓reduceIte, ht, bind, Except.bind, pure, Except.pure]
    rw [inserted_set]
    rfl

theorem fresh_strip (c : Ctx) (s : String) (w : W) : stripL (fresh P c s w) = P c s := createL_strip ..

theorem fresh_ids (c : Ctx) (s : String) (w : W) :
    w.next ≤ (after P c s w).next ∧ ∀ i ∈ idsL (fresh P c s w), w.next ≤ i ∧ i < (after P c s w).next :=
  createL_ids ..

/-! ## Instances of a template -/

mutual
/-- `x` is an instance of the template `t` whose identities are below `n`. The children of a sole tag's parent are
    any nodes. -/
def Shape (n : Nat) : T → I V → Prop
  | .text _, .text _ _ => True
  | .html _ _, .html a st seg => a < n ∧ a ∉ st.nodes ∧ (∀ i ∈ st.nodes, i < n) ∧
      ∃ nodes, seg = nodes ++ [.anchor a] ∧ ∀ d ∈ nodes, d.id ∈ st.nodes
  | .elem ns nm as ks, .elem _ ns' nm' as' xs => ns' = ns ∧ nm' = nm ∧ as' = as ∧ ShapeL n ks xs
  | .sole ns nm as _, .sole _ ns' nm' as' _ _ => ns' = ns ∧ nm' = nm ∧ as' = as
  | .dyn _ _ _ _, .none => True
  | .dyn _ _ as ks, .elem _ _ _ as' xs => as' = as ∧ ShapeL n ks xs
  | .ifb _ a b, .ifb o xs => if o then ShapeL n a xs else ShapeL n b xs
  | _, _ => False
def ShapeL (n : Nat) : List T → List (I V) → Prop
  | [], [] => True
  | t :: ts, x :: xs => Shape n t x ∧ ShapeL n ts xs
  | _, _ => False
end

mutual
/-- Every HTML tag of the instance shows the nodes of the String of its previous value. This holds for what mount
    and update make, and other code can break it for the parent of a sole tag. -/
def Faith : T → I V → Prop
  | .html _ c, .html _ st seg => ∃ s, J.toStr st.prev = .ok s ∧ stripL seg = P c s
  | .sole ns nm _ _, .sole _ _ _ _ st kids => ∃ s, J.toStr st.prev = .ok s ∧ stripL kids = P ⟨ns, nm⟩ s
  | .elem _ _ _ ks, .elem _ _ _ _ xs => FaithL ks xs
  | .dyn _ _ _ ks, .elem _ _ _ _ xs => FaithL ks xs
  | .ifb _ a b, .ifb o xs => if o then FaithL a xs else FaithL b xs
  | _, _ => True
def FaithL : List T → List (I V) → Prop
  | t :: ts, x :: xs => Faith t x ∧ FaithL ts xs
  | _, _ => True
end

/-- `x` is a new instance of `t` for the values `ρ`: it shows the view, and its nodes are new. -/
def Made (ρ : Env V) (n : Nat) (t : T) (x : I V) : Prop :=
  Faith J P t x ∧ (∃ F, viewN J P ρ t = .ok F ∧ stripL x.dom = F) ∧ ∀ i ∈ idsL x.dom, n ≤ i

/-- What an update does to an HTML tag (html-tag.update): `st` and `kids` become `st'` and `kids'`, `tail` being
    the anchor of a tag that is not sole. If the new value is strictly equal to the previous one, nothing changes.
    Otherwise `kids'` are new nodes, those of the String of the value in the context `c`, and `tail`. -/
def TagRel (ρ : Env V) (n : Nat) (h : Html) (c : Ctx) (tail : List D) (st : St V) (kids : List D) (st' : St V)
    (kids' : List D) : Prop :=
  ∃ v0, ρ h.expr = .ok v0 ∧
    if J.strictEq (norm J v0) st.prev then st' = st ∧ kids' = kids
    else ∃ s new, htmlText J ρ h = .ok s ∧ stripL new = P c s ∧ (∀ i ∈ idsL new, n ≤ i) ∧ kids' = new ++ tail ∧
      st'.prev = norm J v0

mutual
/-- **What one update does to an instance** with the new values `ρ`; new nodes have identities from `n` on. Texts and
    elements are kept; every HTML tag in a fragment that stays follows `TagRel`; a block that changes its branch
    and a `svelte:element` that changes its tag are made again. -/
def Rel (ρ : Env V) (n : Nat) : T → I V → I V → Prop
  | .text ps, .text i _, y => ∃ s, textOf J ρ ps = .ok s ∧ y = .text i s
  | .html h c, .html a st seg, y => ∃ st' seg', y = .html a st' seg' ∧
      TagRel J P ρ n h c [.anchor a] st seg st' seg'
  | .elem _ _ _ ks, .elem i ns nm as xs, y => ∃ ys, y = .elem i ns nm as ys ∧ RelL ρ n ks xs ys
  | .sole ns nm _ h, .sole i ns' nm' as st kids, y => ∃ st' kids', y = .sole i ns' nm' as st' kids' ∧
      TagRel J P ρ n h ⟨ns, nm⟩ [] st kids st' kids'
  | .dyn ns e as ks, .elem i ns' nm' as' xs, y => ∃ v, ρ e = .ok v ∧
      if ∃ t, (if J.truthy v then J.str? v else none) = some t ∧ nm' = normTag (creationNs ns t) t ∧
          ns' = creationNs ns t
      then ∃ ys, y = .elem i ns' nm' as' ys ∧ RelL ρ n ks xs ys
      else Made J P ρ n (.dyn ns e as ks) y
  | .dyn ns e as ks, _, y => Made J P ρ n (.dyn ns e as ks) y
  | .ifb e a b, .ifb o xs, y => ∃ v, ρ e = .ok v ∧
      if J.truthy v = o then ∃ ys, y = .ifb o ys ∧ if o then RelL ρ n a xs ys else RelL ρ n b xs ys
      else Made J P ρ n (.ifb e a b) y
  | _, _, _ => False
def RelL (ρ : Env V) (n : Nat) : List T → List (I V) → List (I V) → Prop
  | [], [], [] => True
  | t :: ts, x :: xs, y :: ys => Rel ρ n t x y ∧ RelL ρ n ts xs ys
  | _, _, _ => False
end

mutual
theorem Shape.mono {m n : Nat} (h : m ≤ n) : ∀ (t : T) (x : I V), Shape m t x → Shape n t x := by
  intro t x hx
  match t, x with
  | .text _, .text _ _ => trivial
  | .html _ _, .html a st seg =>
    obtain ⟨h1, h2, h3, h4⟩ := hx
    exact ⟨by omega, h2, fun i hi => by have := h3 i hi; omega, h4⟩
  | .elem ns nm as ks, .elem _ ns' nm' as' xs =>
    obtain ⟨h1, h2, h3, h4⟩ := hx
    exact ⟨h1, h2, h3, ShapeL.mono h ks xs h4⟩
  | .sole .., .sole .. => exact hx
  | .dyn .., .none => trivial
  | .dyn _ _ as ks, .elem _ _ _ as' xs => exact ⟨hx.1, ShapeL.mono h ks xs hx.2⟩
  | .ifb _ a b, .ifb o xs =>
    cases o
    · exact ShapeL.mono h b xs hx
    · exact ShapeL.mono h a xs hx
theorem ShapeL.mono {m n : Nat} (h : m ≤ n) : ∀ (ts : List T) (xs : List (I V)), ShapeL m ts xs → ShapeL n ts xs := by
  intro ts xs hx
  match ts, xs with
  | [], [] => trivial
  | t :: ts, x :: xs => exact ⟨Shape.mono h t x hx.1, ShapeL.mono h ts xs hx.2⟩
end

theorem htmlText_ok {ρ : Env V} {h : Html} {s : String} (hs : htmlText J ρ h = .ok s) :
    ∃ v0, ρ h.expr = .ok v0 ∧ (if J.nullish v0 then pure "" else J.toStr v0) = .ok s := bind_ok.mp hs

theorem idsL_id {ds : List D} {i : Nat} (h : i ∈ ds.map D.id) : i ∈ idsL ds := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
  exact id_mem_idsL hd

theorem stripL_anchor (ds : List D) (a : Nat) : stripL (ds ++ [.anchor a]) = stripL ds := by
  simp [stripL_append, stripL, D.strip]

theorem idsL_anchor (ds : List D) (a : Nat) : idsL (ds ++ [.anchor a]) = idsL ds ++ [a] := by
  simp [idsL_append, idsL, D.ids]

/-- Before the first run, a value that is strictly equal to `""` has the String `""`, so no node is missing. -/
theorem init_eq (L : Laws J P) {v0 : V} {s : String}
    (hs : (if J.nullish v0 then pure "" else J.toStr v0) = .ok s)
    (he : J.strictEq (norm J v0) (St.init J).prev = true) : s = "" := by
  have := L.eqEmpty _ he
  rw [toStr_norm J P L hs] at this
  exact Except.ok.inj this

mutual
/-- **Mount** (html-tag.insert): it succeeds when the expressions of the template do, shows the view, and all of its
    nodes are new. -/
theorem mount_ok (L : Laws J P) (ρ : Env V) : ∀ (t : T) (w : W) {F0 : List F}, viewN J P ρ t = .ok F0 →
    ∃ x w', mN J P ρ t w = .ok (x, w') ∧ w.next ≤ w'.next ∧ Shape w'.next t x ∧ Faith J P t x ∧
      stripL x.dom = F0 ∧ ∀ i ∈ idsL x.dom, w.next ≤ i
  | .text ps, w, F0, hv => by
    obtain ⟨s, h1, h2⟩ := bind_ok.mp hv
    cases h2
    exact ⟨.text w.next s, _, by simp [mN, h1, bind, Except.bind, pure, Except.pure]; rfl, by simp, trivial, trivial,
      by simp [I.dom, stripL, D.strip], by simp [I.dom, idsL, D.ids]⟩
  | .html h c, w, F0, hv => by
    obtain ⟨s, h1, h2⟩ := bind_ok.mp hv
    cases h2
    obtain ⟨v0, h2, h3⟩ := htmlText_ok J h1
    have hr := runTag_eq J P L c w.next (St.init J) h3 [] [] [] { w with next := w.next + 1 }
      (by simp) (by simp [St.init]) (by simp) (by simp) (by simp)
    simp only [List.nil_append] at hr
    have hf := fresh_ids P c s { w with next := w.next + 1 }
    refine ⟨_, _, by simp only [mN, h2, hr, bind, Except.bind, pure, Except.pure]; rfl, ?_⟩
    split
    · rename_i he
      have := init_eq J P L h3 he
      subst this
      refine ⟨by simp, ⟨by simp, by simp [St.init], by simp [St.init], [], rfl, by simp⟩, ⟨"", L.empty, ?_⟩, ?_, ?_⟩
      · simp [stripL, D.strip, L.parse]
      · simp [I.dom, stripL, D.strip, L.parse]
      · simp [I.dom, idsL, D.ids]
    · simp only at hf
      refine ⟨by simp only; omega, ⟨by simp only; omega, ?_, ?_, _, rfl, ?_⟩,
        ⟨s, toStr_norm J P L h3, by simp only; rw [stripL_anchor, fresh_strip]⟩, ?_, ?_⟩
      · intro hm; have := hf.2 _ (idsL_id hm); omega
      · intro i hi; exact (hf.2 _ (idsL_id hi)).2
      · intro d hd; exact List.mem_map_of_mem hd
      · simp only [I.dom]; rw [stripL_anchor, fresh_strip]
      · simp only [I.dom]; intro i hi
        rw [idsL_anchor, List.mem_append] at hi
        rcases hi with hi | hi
        · have := hf.2 _ hi; omega
        · simp at hi; omega
  | .elem ns nm as ks, w, F0, hv => by
    obtain ⟨r, h1, h2⟩ := bind_ok.mp hv
    cases h2
    obtain ⟨xs, w', e, hw, hsh, hfa, hst, hid⟩ := mountL_ok L ρ ks { w with next := w.next + 1 } h1
    simp only at hw hid
    refine ⟨.elem w.next ns nm as xs, made w.next nm w', by simp only [mN, e, bind, Except.bind, pure, Except.pure],
      by simp only [made]; omega, ⟨rfl, rfl, rfl, hsh⟩, hfa, by simp [I.dom, stripL, D.strip, hst], ?_⟩
    simp only [I.dom, idsL, D.ids, List.append_nil, List.mem_cons]
    rintro i (rfl | hi)
    · omega
    · have := hid i hi; omega
  | .sole ns nm as h, w, F0, hv => by
    obtain ⟨s, h1, h2⟩ := bind_ok.mp hv
    cases h2
    obtain ⟨v0, h2, h3⟩ := htmlText_ok J h1
    have hr := runTag_sole J P L ⟨ns, nm⟩ 0 (St.init J) h3 [] { w with next := w.next + 1 }
    have hf := fresh_ids P ⟨ns, nm⟩ s { w with next := w.next + 1 }
    refine ⟨_, _, by simp only [mN, h2, hr, bind, Except.bind, pure, Except.pure]; rfl, ?_⟩
    split
    · rename_i he
      have := init_eq J P L h3 he
      subst this
      exact ⟨by simp [made], ⟨rfl, rfl, rfl⟩, ⟨"", L.empty, by simp [stripL, L.parse]⟩,
        by simp [I.dom, stripL, D.strip, L.parse], by simp [I.dom, idsL, D.ids]⟩
    · simp only at hf
      refine ⟨by simp only [made]; omega, ⟨rfl, rfl, rfl⟩,
        ⟨s, toStr_norm J P L h3, by simp only; rw [fresh_strip]⟩, ?_, ?_⟩
      · simp only [I.dom, stripL, D.strip, List.append_nil]; rw [fresh_strip]
      · simp only [I.dom, idsL, D.ids, List.append_nil, List.mem_cons]
        rintro i (rfl | hi)
        · omega
        · have := hf.2 i hi; omega
  | .dyn ns e as ks, w, F0, hv => by
    obtain ⟨v, h1, h2⟩ := bind_ok.mp hv
    revert h2
    generalize ho : (if J.truthy v then J.str? v else none) = o
    intro h2
    cases o with
    | none =>
      cases h2
      exact ⟨.none, w, by simp only [mN, h1, ho, bind, Except.bind, pure, Except.pure], by simp, trivial, trivial,
        rfl, by simp [I.dom, idsL]⟩
    | some t =>
      obtain ⟨r, h3, h4⟩ := bind_ok.mp h2
      cases h4
      obtain ⟨xs, w', e', hw, hsh, hfa, hst, hid⟩ := mountL_ok L ρ ks { w with next := w.next + 1 } h3
      simp only at hw hid
      refine ⟨.elem w.next (creationNs ns t) (normTag (creationNs ns t) t) as xs, made w.next (normTag (creationNs ns t) t) w',
        by simp only [mN, h1, ho, e', bind, Except.bind, pure, Except.pure],
        by simp only [made]; omega, ⟨rfl, hsh⟩, hfa, by simp [I.dom, stripL, D.strip, hst], ?_⟩
      simp only [I.dom, idsL, D.ids, List.append_nil, List.mem_cons]
      rintro i (rfl | hi)
      · omega
      · have := hid i hi; omega
  | .ifb e a b, w, F0, hv => by
    obtain ⟨v, h1, h2⟩ := bind_ok.mp hv
    by_cases ht : J.truthy v = true
    · rw [ite_eq_left ht] at h2
      obtain ⟨xs, w', e', hw, hsh, hfa, hst, hid⟩ := mountL_ok L ρ a w h2
      exact ⟨.ifb true xs, w', by simp only [mN, h1, ht, e', bind, Except.bind, pure, Except.pure]; rfl, hw, hsh,
        hfa, hst, hid⟩
    · rw [ite_eq_right ht] at h2
      obtain ⟨xs, w', e', hw, hsh, hfa, hst, hid⟩ := mountL_ok L ρ b w h2
      exact ⟨.ifb false xs, w', by simp only [mN, h1, ht, e', bind, Except.bind, pure, Except.pure]; rfl, hw, hsh,
        hfa, hst, hid⟩
theorem mountL_ok (L : Laws J P) (ρ : Env V) : ∀ (ts : List T) (w : W) {F0 : List F}, viewL J P ρ ts = .ok F0 →
    ∃ xs w', mL J P ρ ts w = .ok (xs, w') ∧ w.next ≤ w'.next ∧ ShapeL w'.next ts xs ∧ FaithL J P ts xs ∧
      stripL (domL xs) = F0 ∧ ∀ i ∈ idsL (domL xs), w.next ≤ i
  | [], w, F0, hv => by
    cases hv
    exact ⟨[], w, rfl, Nat.le_refl _, trivial, trivial, rfl, by simp [domL, idsL]⟩
  | t :: ts, w, F0, hv => by
    obtain ⟨A, h1, h2⟩ := bind_ok.mp hv
    obtain ⟨B, h3, h4⟩ := bind_ok.mp h2
    cases h4
    obtain ⟨x, w1, e1, hw1, hs1, hf1, ht1, hi1⟩ := mount_ok L ρ t w h1
    obtain ⟨xs, w2, e2, hw2, hs2, hf2, ht2, hi2⟩ := mountL_ok L ρ ts w1 h3
    refine ⟨x :: xs, w2, by simp only [mL, e1, e2, bind, Except.bind, pure, Except.pure], by omega,
      ⟨Shape.mono hw2 t x hs1, hs2⟩, ⟨hf1, hf2⟩, by simp [domL, stripL_append, ht1, ht2], ?_⟩
    simp only [domL, idsL_append, List.mem_append]
    rintro i (hi | hi)
    · exact hi1 i hi
    · have := hi2 i hi; omega
end

/-- A node made again by an update. -/
theorem made_ok (L : Laws J P) (ρ : Env V) (t : T) (w : W) {F0 : List F} (hv : viewN J P ρ t = .ok F0) :
    ∃ x w', mN J P ρ t w = .ok (x, w') ∧ w.next ≤ w'.next ∧ Shape w'.next t x ∧ Made J P ρ w.next t x := by
  obtain ⟨x, w', e, hw, hs, hf, ht, hi⟩ := mount_ok J P L ρ t w hv
  exact ⟨x, w', e, hw, hs, hf, ⟨F0, hv, ht⟩, hi⟩

mutual
/-- **Update** (html-tag.update, html-tag.only-child): for every instance `x` of the template, whatever the children
    of the parents of sole tags are, an update succeeds when the expressions of the template do, and does what `Rel`
    says. -/
theorem update_ok (L : Laws J P) (ρ : Env V) : ∀ (t : T) (x : I V) (w : W) {F0 : List F}, Shape w.next t x →
    viewN J P ρ t = .ok F0 →
    ∃ y w', uN J P ρ t x w = .ok (y, w') ∧ w.next ≤ w'.next ∧ Shape w'.next t y ∧ Rel J P ρ w.next t x y := by
  intro t x w F0 hx hv
  match t, x with
  | .text ps, .text i s0 =>
    obtain ⟨s, h1, h2⟩ := bind_ok.mp hv
    exact ⟨.text i s, w, by simp only [uN, h1, bind, Except.bind, pure, Except.pure], Nat.le_refl _, trivial,
      ⟨s, h1, rfl⟩⟩
  | .html h c, .html a st seg =>
    obtain ⟨s, h1, -⟩ := bind_ok.mp hv
    obtain ⟨v0, h2, h3⟩ := htmlText_ok J h1
    obtain ⟨ha, hna, hlt, nodes, rfl, hn⟩ := hx
    have hr := runTag_eq J P L c a st h3 nodes [] [] w hn hna (by simp) (by simp) (by simp)
    simp only [List.nil_append] at hr
    have hf := fresh_ids P c s w
    refine ⟨_, _, by simp only [uN, h2, hr, bind, Except.bind, pure, Except.pure]; rfl, ?_⟩
    split
    · rename_i he
      exact ⟨Nat.le_refl _, ⟨ha, hna, hlt, nodes, rfl, hn⟩, _, _, rfl, v0, h2, by rw [ite_eq_left he]; exact ⟨rfl, rfl⟩⟩
    · rename_i he
      refine ⟨by simp only; omega, ⟨by simp only; omega, ?_, ?_, _, rfl, ?_⟩, _, _, rfl, v0, h2, ?_⟩
      · intro hm; have := hf.2 _ (idsL_id hm); omega
      · intro i hi; exact (hf.2 _ (idsL_id hi)).2
      · intro d hd; exact List.mem_map_of_mem hd
      · rw [ite_eq_right he]
        exact ⟨s, _, h1, fresh_strip P c s w, fun i hi => (hf.2 i hi).1, rfl, rfl⟩
  | .elem ns nm as ks, .elem i ns' nm' as' xs =>
    obtain ⟨r, h1, h2⟩ := bind_ok.mp hv
    obtain ⟨g1, g2, g3, g4⟩ := hx
    obtain ⟨ys, w', e, hw, hs, hr⟩ := updateL_ok L ρ ks xs w g4 h1
    exact ⟨.elem i ns' nm' as' ys, w', by simp only [uN, e, bind, Except.bind, pure, Except.pure], hw,
      ⟨g1, g2, g3, hs⟩, ys, rfl, hr⟩
  | .sole ns nm as h, .sole i ns' nm' as' st kids =>
    obtain ⟨s, h1, -⟩ := bind_ok.mp hv
    obtain ⟨v0, h2, h3⟩ := htmlText_ok J h1
    obtain ⟨rfl, rfl, rfl⟩ := hx
    have hr := runTag_sole J P L ⟨ns', nm'⟩ 0 st h3 kids w
    have hf := fresh_ids P ⟨ns', nm'⟩ s w
    refine ⟨_, _, by simp only [uN, h2, hr, bind, Except.bind, pure, Except.pure]; rfl, ?_⟩
    split
    · rename_i he
      exact ⟨Nat.le_refl _, ⟨rfl, rfl, rfl⟩, _, _, rfl, v0, h2, by rw [ite_eq_left he]; exact ⟨rfl, rfl⟩⟩
    · rename_i he
      refine ⟨by simp only; omega, ⟨rfl, rfl, rfl⟩, _, _, rfl, v0, h2, ?_⟩
      rw [ite_eq_right he]
      exact ⟨s, _, h1, fresh_strip P _ s w, fun i hi => (hf.2 i hi).1, by simp, rfl⟩
  | .dyn ns e as ks, .none =>
    obtain ⟨y, w', e1, hw, hs, hm⟩ := made_ok J P L ρ _ w hv
    refine ⟨y, w', ?_, hw, hs, hm⟩
    obtain ⟨v, h1, h2⟩ := bind_ok.mp hv
    simp only [uN, h1, bind, Except.bind]
    cases (if J.truthy v = true then J.str? v else none) <;> exact e1
  | .dyn ns e as ks, .elem i ns' nm' as' xs =>
    obtain ⟨y, w', e1, hw, hs, hm⟩ := made_ok J P L ρ _ w hv
    obtain ⟨v, h1, h2⟩ := bind_ok.mp hv
    revert h2
    generalize ho : (if J.truthy v then J.str? v else none) = o
    intro h2
    cases o with
    | none =>
      refine ⟨y, w', ?_, hw, hs, v, h1, ?_⟩
      · simp only [uN, h1, ho, bind, Except.bind]; exact e1
      · rw [ite_eq_right (by rintro ⟨t, h, _⟩; rw [ho] at h; cases h)]; exact hm
    | some t =>
      by_cases hc : nm' = normTag (creationNs ns t) t ∧ ns' = creationNs ns t
      · obtain ⟨r, h3, h4⟩ := bind_ok.mp h2
        obtain ⟨ys, w2, e2, hw2, hs2, hr2⟩ := updateL_ok L ρ ks xs w hx.2 h3
        refine ⟨.elem i ns' nm' as' ys, w2, ?_, hw2, ⟨hx.1, hs2⟩, v, h1, ?_⟩
        · simp only [uN, h1, ho, bind, Except.bind]
          rw [ite_eq_left hc]; simp only [e2, pure, Except.pure]
        · rw [ite_eq_left ⟨t, ho, hc⟩]; exact ⟨ys, rfl, hr2⟩
      · refine ⟨y, w', ?_, hw, hs, v, h1, ?_⟩
        · simp only [uN, h1, ho, bind, Except.bind]
          rw [ite_eq_right hc]; exact e1
        · rw [ite_eq_right (by rintro ⟨t', h, h'⟩; rw [ho] at h; cases h; exact hc h')]; exact hm
  | .ifb e a b, .ifb o xs =>
    obtain ⟨v, h1, h2⟩ := bind_ok.mp hv
    by_cases ht : J.truthy v = o
    · cases o with
      | true =>
        rw [ite_eq_left ht] at h2
        obtain ⟨ys, w', e', hw, hs, hr⟩ := updateL_ok L ρ a xs w hx h2
        exact ⟨.ifb true ys, w', by simp only [uN, h1, ht, e', bind, Except.bind, pure, Except.pure, ↓reduceIte], hw,
          hs, v, h1, by rw [ite_eq_left ht]; exact ⟨ys, rfl, hr⟩⟩
      | false =>
        rw [ite_eq_right (by simp [ht])] at h2
        obtain ⟨ys, w', e', hw, hs, hr⟩ := updateL_ok L ρ b xs w hx h2
        exact ⟨.ifb false ys, w', by simp [uN, h1, ht, e', bind, Except.bind, pure, Except.pure], hw,
          hs, v, h1, by rw [ite_eq_left ht]; exact ⟨ys, rfl, hr⟩⟩
    · obtain ⟨y, w', e1, hw, hs, hm⟩ := made_ok J P L ρ _ w hv
      exact ⟨y, w', by simp only [uN, h1, bind, Except.bind]; rw [ite_eq_right ht]; exact e1, hw, hs, v, h1,
        by rw [ite_eq_right ht]; exact hm⟩
theorem updateL_ok (L : Laws J P) (ρ : Env V) : ∀ (ts : List T) (xs : List (I V)) (w : W) {F0 : List F},
    ShapeL w.next ts xs → viewL J P ρ ts = .ok F0 →
    ∃ ys w', uL J P ρ ts xs w = .ok (ys, w') ∧ w.next ≤ w'.next ∧ ShapeL w'.next ts ys ∧
      RelL J P ρ w.next ts xs ys := by
  intro ts xs w F0 hx hv
  match ts, xs with
  | [], [] => exact ⟨[], w, rfl, Nat.le_refl _, trivial, trivial⟩
  | t :: ts, x :: xs =>
    obtain ⟨A, h1, h2⟩ := bind_ok.mp hv
    obtain ⟨B, h3, h4⟩ := bind_ok.mp h2
    obtain ⟨y, w1, e1, hw1, hs1, hr1⟩ := update_ok L ρ t x w hx.1 h1
    obtain ⟨ys, w2, e2, hw2, hs2, hr2⟩ := updateL_ok L ρ ts xs w1 (ShapeL.mono hw1 ts xs hx.2) h3
    exact ⟨y :: ys, w2, by simp only [uL, e1, e2, bind, Except.bind, pure, Except.pure], by omega,
      ⟨Shape.mono hw2 t y hs1, hs2⟩, hr1, RelL.mono hw1 ts xs ys hr2⟩
/-- New nodes are new with an earlier bound, too. -/
theorem Rel.mono {ρ : Env V} {m n : Nat} (h : m ≤ n) : ∀ (t : T) (x y : I V), Rel J P ρ n t x y →
    Rel J P ρ m t x y := by
  intro t x y hx
  have hM : ∀ t y, Made J P ρ n t y → Made J P ρ m t y := fun t y h' =>
    ⟨h'.1, h'.2.1, fun i hi => Nat.le_trans h (h'.2.2 i hi)⟩
  have hT : ∀ {h c tail st kids st' kids'}, TagRel J P ρ n h c tail st kids st' kids' →
      TagRel J P ρ m h c tail st kids st' kids' := by
    rintro _ _ _ _ _ _ _ ⟨v, hv, h'⟩
    refine ⟨v, hv, ?_⟩
    split at h'
    · rename_i he; rw [ite_eq_left he]; exact h'
    · rename_i he; rw [ite_eq_right he]
      obtain ⟨s, new, g1, g2, g3, g4⟩ := h'
      exact ⟨s, new, g1, g2, fun i hi => Nat.le_trans h (g3 i hi), g4⟩
  match t, x with
  | .text _, .text _ _ => exact hx
  | .html _ _, .html _ _ _ => obtain ⟨a, b, e, hx⟩ := hx; exact ⟨a, b, e, hT hx⟩
  | .elem _ _ _ ks, .elem _ _ _ _ xs => obtain ⟨ys, e, hx⟩ := hx; exact ⟨ys, e, RelL.mono h ks xs ys hx⟩
  | .sole _ _ _ _, .sole _ _ _ _ _ _ => obtain ⟨a, b, e, hx⟩ := hx; exact ⟨a, b, e, hT hx⟩
  | .dyn _ _ _ ks, .elem _ _ _ _ xs =>
    obtain ⟨v, hv, h'⟩ := hx
    refine ⟨v, hv, ?_⟩
    refine ite_rel h' (fun hx => ?_) (hM _ _)
    obtain ⟨ys, e, hx⟩ := hx; exact ⟨ys, e, RelL.mono h ks xs ys hx⟩
  | .dyn _ _ _ _, .none => exact hM _ _ hx
  | .dyn _ _ _ _, .text .. => exact hM _ _ hx
  | .dyn _ _ _ _, .html .. => exact hM _ _ hx
  | .dyn _ _ _ _, .sole .. => exact hM _ _ hx
  | .dyn _ _ _ _, .ifb .. => exact hM _ _ hx
  | .ifb _ a b, .ifb o xs =>
    obtain ⟨v, hv, h'⟩ := hx
    refine ⟨v, hv, ?_⟩
    split at h'
    · rename_i he; rw [ite_eq_left he]; obtain ⟨ys, e, hx⟩ := h'
      refine ⟨ys, e, ?_⟩
      cases o
      · exact RelL.mono h b xs ys hx
      · exact RelL.mono h a xs ys hx
    · rename_i he; rw [ite_eq_right he]; exact hM _ _ h'
theorem RelL.mono {ρ : Env V} {m n : Nat} (h : m ≤ n) : ∀ (ts : List T) (xs ys : List (I V)),
    RelL J P ρ n ts xs ys → RelL J P ρ m ts xs ys := by
  intro ts xs ys hx
  match ts, xs, ys with
  | [], [], [] => trivial
  | t :: ts, x :: xs, y :: ys => exact ⟨Rel.mono h t x y hx.1, RelL.mono h ts xs ys hx.2⟩
end

/-- An HTML tag after an update shows its view, if it showed the String of its previous value before. -/
theorem TagRel.view (L : Laws J P) (S : Stable J) {ρ : Env V} {n : Nat} {h : Html} {c : Ctx} {tail : List D}
    (ht : stripL tail = []) {st st' : St V} {kids kids' : List D} (hr : TagRel J P ρ n h c tail st kids st' kids')
    {s0 : String} (h1 : J.toStr st.prev = .ok s0) (h2 : stripL kids = P c s0) {s : String}
    (hs : htmlText J ρ h = .ok s) : J.toStr st'.prev = .ok s ∧ stripL kids' = P c s := by
  obtain ⟨v0, hv, h'⟩ := hr
  obtain ⟨v1, hv1, h3⟩ := htmlText_ok J hs
  rw [hv] at hv1; cases hv1
  have hn := toStr_norm J P L h3
  split at h'
  · rename_i he
    obtain ⟨rfl, rfl⟩ := h'
    have := S _ _ he
    rw [hn, h1] at this
    cases this
    exact ⟨h1, h2⟩
  · obtain ⟨s', new, g1, g2, -, rfl, g4⟩ := h'
    rw [hs] at g1; cases g1
    exact ⟨by rw [g4]; exact hn, by rw [stripL_append, ht, g2, List.append_nil]⟩

mutual
/-- **After an update the DOM is the view of the new values** (html-tag.insert, html-tag.update), if it was the view of
    the previous values (`Faith`). -/
theorem rel_view (L : Laws J P) (S : Stable J) (ρ : Env V) (n m : Nat) : ∀ (t : T) (x y : I V) {F0 : List F},
    Shape m t x → Faith J P t x → Rel J P ρ n t x y → viewN J P ρ t = .ok F0 →
    Faith J P t y ∧ stripL y.dom = F0 := by
  intro t x y F0 hx hf hr hv
  have hMade : ∀ {t y}, Made J P ρ n t y → viewN J P ρ t = .ok F0 → Faith J P t y ∧ stripL y.dom = F0 := by
    rintro t y ⟨h1, ⟨F1, h2, h3⟩, -⟩ hv
    rw [h2] at hv; cases hv
    exact ⟨h1, h3⟩
  match t, x with
  | .text ps, .text i s0 =>
    obtain ⟨s, h1, rfl⟩ := hr
    obtain ⟨s', h2, h3⟩ := bind_ok.mp hv
    rw [h1] at h2; cases h2; cases h3
    exact ⟨trivial, by simp [I.dom, stripL, D.strip]⟩
  | .html h c, .html a st seg =>
    obtain ⟨st', seg', rfl, hr⟩ := hr
    obtain ⟨s, h1, h2⟩ := bind_ok.mp hv
    cases h2
    obtain ⟨s0, g1, g2⟩ := hf
    have := hr.view J P L S (by simp [stripL, D.strip]) g1 g2 h1
    exact ⟨⟨s, this⟩, this.2⟩
  | .elem ns nm as ks, .elem i ns' nm' as' xs =>
    obtain ⟨ys, rfl, hr⟩ := hr
    obtain ⟨r, h1, h2⟩ := bind_ok.mp hv
    cases h2
    obtain ⟨rfl, rfl, rfl, g4⟩ := hx
    have := relL_view L S ρ n m ks xs ys g4 hf hr h1
    exact ⟨this.1, by simp [I.dom, stripL, D.strip, this.2]⟩
  | .sole ns nm as h, .sole i ns' nm' as' st kids =>
    obtain ⟨st', kids', rfl, hr⟩ := hr
    obtain ⟨s, h1, h2⟩ := bind_ok.mp hv
    cases h2
    obtain ⟨rfl, rfl, rfl⟩ := hx
    obtain ⟨s0, g1, g2⟩ := hf
    have := hr.view J P L S rfl g1 g2 h1
    exact ⟨⟨s, this⟩, by simp [I.dom, stripL, D.strip, this.2]⟩
  | .dyn ns e as ks, .none => exact hMade hr hv
  | .dyn ns e as ks, .elem i ns' nm' as' xs =>
    obtain ⟨v, h1, hr⟩ := hr
    by_cases hc : ∃ t, (if J.truthy v then J.str? v else none) = some t ∧ nm' = normTag (creationNs ns t) t ∧
        ns' = creationNs ns t
    · rw [ite_eq_left hc] at hr
      obtain ⟨t, ho, rfl, rfl⟩ := hc
      obtain ⟨ys, rfl, hr⟩ := hr
      obtain ⟨v', h1', h2⟩ := bind_ok.mp hv
      rw [h1] at h1'; cases h1'
      simp only [ho] at h2
      obtain ⟨r, h3, h4⟩ := bind_ok.mp h2
      cases h4
      obtain ⟨rfl, g4⟩ := hx
      have := relL_view L S ρ n m ks xs ys g4 hf hr h3
      exact ⟨this.1, by simp [I.dom, stripL, D.strip, this.2]⟩
    · rw [ite_eq_right hc] at hr; exact hMade hr hv
  | .ifb e a b, .ifb o xs =>
    obtain ⟨v, h1, hr⟩ := hr
    by_cases ht : J.truthy v = o
    · rw [ite_eq_left ht] at hr
      obtain ⟨ys, rfl, hr⟩ := hr
      obtain ⟨v', h1', h2⟩ := bind_ok.mp hv
      rw [h1] at h1'; cases h1'
      cases o with
      | true => rw [ite_eq_left ht] at h2; exact relL_view L S ρ n m a xs ys hx hf hr h2
      | false => rw [ite_eq_right (by simp [ht])] at h2; exact relL_view L S ρ n m b xs ys hx hf hr h2
    · rw [ite_eq_right ht] at hr; exact hMade hr hv
theorem relL_view (L : Laws J P) (S : Stable J) (ρ : Env V) (n m : Nat) : ∀ (ts : List T) (xs ys : List (I V))
    {F0 : List F}, ShapeL m ts xs → FaithL J P ts xs → RelL J P ρ n ts xs ys → viewL J P ρ ts = .ok F0 →
    FaithL J P ts ys ∧ stripL (domL ys) = F0 := by
  intro ts xs ys F0 hx hf hr hv
  match ts, xs, ys with
  | [], [], [] => cases hv; exact ⟨trivial, rfl⟩
  | t :: ts, x :: xs, y :: ys =>
    obtain ⟨A, h1, h2⟩ := bind_ok.mp hv
    obtain ⟨B, h3, h4⟩ := bind_ok.mp h2
    cases h4
    have a1 := rel_view L S ρ n m t x y hx.1 hf.1 hr.1 h1
    have a2 := relL_view L S ρ n m ts xs ys hx.2 hf.2 hr.2 h3
    exact ⟨⟨a1.1, a2.1⟩, by simp [domL, stripL_append, a1.2, a2.2]⟩
end

/-! ## Scripts -/

mutual
/-- The identities of the `script` elements that the template itself creates; the nodes of HTML tags are not
    among them. -/
def I.scripts : I V → List Nat
  | .elem i _ n _ ks => (if n == "script" then [i] else []) ++ scriptsL ks
  | .sole i _ n _ _ _ => if n == "script" then [i] else []
  | .ifb _ ks => scriptsL ks
  | _ => []
def scriptsL : List (I V) → List Nat
  | [] => []
  | x :: xs => x.scripts ++ scriptsL xs
end

/-- The run of an HTML tag runs no `script` element, whatever the value, the state and the other nodes are. -/
theorem runTag_ran {sole : Bool} {c : Ctx} {a : Nat} {st : St V} {v0 : V} {kids : List D} {w : W}
    {r : St V × List D × W} (h : runTag J P sole c a st v0 kids w = .ok r) : r.2.2.ran = w.ran := by
  unfold runTag at h
  dsimp only at h
  split at h
  · cases h; rfl
  · split at h
    · obtain ⟨s, _, h⟩ := bind_ok.mp h
      cases h; rw [inserted_set]; rfl
    · split at h
      · cases h; rfl
      · obtain ⟨s, _, h⟩ := bind_ok.mp h
        cases h; rw [inserted_set]; rfl

/-- The scripts that ran between two states are among `l`. -/
def RanIn (w w' : W) (l : List Nat) : Prop := ∃ e, w'.ran = w.ran ++ e ∧ ∀ i ∈ e, i ∈ l

theorem RanIn.same {w w' : W} (l : List Nat) (h : w'.ran = w.ran) : RanIn w w' l := ⟨[], by simp [h], by simp⟩

theorem RanIn.trans {w w1 w2 : W} {a b : List Nat} (h1 : RanIn w w1 a) (h2 : RanIn w1 w2 b) :
    RanIn w w2 (a ++ b) := by
  obtain ⟨e1, g1, k1⟩ := h1
  obtain ⟨e2, g2, k2⟩ := h2
  refine ⟨e1 ++ e2, by rw [g2, g1, List.append_assoc], fun i hi => ?_⟩
  rcases List.mem_append.mp hi with hi | hi
  · exact List.mem_append.mpr (.inl (k1 i hi))
  · exact List.mem_append.mpr (.inr (k2 i hi))

theorem RanIn.made {w w1 : W} {l : List Nat} (h : RanIn w w1 l) (i : Nat) (n : String) :
    RanIn w (made i n w1) ((if n == "script" then [i] else []) ++ l) := by
  obtain ⟨e, g, k⟩ := h
  refine ⟨e ++ if n == "script" then [i] else [], by simp [Pkg10TemplateTags13.made, g], fun j hj => ?_⟩
  rcases List.mem_append.mp hj with hj | hj
  · exact List.mem_append.mpr (.inr (k j hj))
  · exact List.mem_append.mpr (.inl hj)

mutual
/-- **Mounting runs only `script` elements of the template** (html-tag.scripts). -/
theorem mount_ran (ρ : Env V) : ∀ (t : T) (w : W) {x : I V} {w' : W}, mN J P ρ t w = .ok (x, w') →
    RanIn w w' x.scripts
  | .text ps, w, x, w', h => by
    obtain ⟨s, _, h⟩ := bind_ok.mp h
    cases h; exact .same _ rfl
  | .html h c, w, x, w', h' => by
    obtain ⟨v, _, h'⟩ := bind_ok.mp h'
    obtain ⟨r, h1, h'⟩ := bind_ok.mp h'
    cases h'; exact .same _ (runTag_ran J P h1 :)
  | .elem ns n as ks, w, x, w', h => by
    obtain ⟨r, h1, h⟩ := bind_ok.mp h
    cases h
    exact RanIn.made (w := w) (mountL_ran ρ ks { w with next := w.next + 1 } h1) _ _
  | .sole ns n as h, w, x, w', h' => by
    obtain ⟨v, _, h'⟩ := bind_ok.mp h'
    obtain ⟨r, h1, h'⟩ := bind_ok.mp h'
    cases h'
    have := RanIn.made (w := w) (.same [] (runTag_ran J P h1 :)) w.next n
    simpa [I.scripts] using this
  | .dyn ns e as ks, w, x, w', h => by
    obtain ⟨v, _, h⟩ := bind_ok.mp h
    revert h
    generalize (if J.truthy v then J.str? v else none) = o
    intro h
    cases o with
    | none => cases h; exact .same _ rfl
    | some t =>
      obtain ⟨r, h1, h⟩ := bind_ok.mp h
      cases h
      exact RanIn.made (w := w) (mountL_ran ρ ks { w with next := w.next + 1 } h1) _ _
  | .ifb e a b, w, x, w', h => by
    obtain ⟨v, _, h⟩ := bind_ok.mp h
    split at h
    · obtain ⟨r, h1, h⟩ := bind_ok.mp h
      cases h; exact mountL_ran ρ a w h1
    · obtain ⟨r, h1, h⟩ := bind_ok.mp h
      cases h; exact mountL_ran ρ b w h1
theorem mountL_ran (ρ : Env V) : ∀ (ts : List T) (w : W) {xs : List (I V)} {w' : W}, mL J P ρ ts w = .ok (xs, w') →
    RanIn w w' (scriptsL xs)
  | [], w, xs, w', h => by cases h; exact .same _ rfl
  | t :: ts, w, xs, w', h => by
    obtain ⟨x, h1, h⟩ := bind_ok.mp h
    obtain ⟨r, h2, h⟩ := bind_ok.mp h
    cases h
    exact (mount_ran ρ t w h1).trans (mountL_ran ρ ts _ h2)
end

mutual
/-- **An update runs only `script` elements of the template** (html-tag.scripts), those of a new branch or a new
    `svelte:element`. -/
theorem update_ran (ρ : Env V) : ∀ (t : T) (x : I V) (w : W) {y : I V} {w' : W}, uN J P ρ t x w = .ok (y, w') →
    RanIn w w' y.scripts := by
  intro t x w y w' h
  have app : ∀ {a b l}, RanIn a b l → ∀ l', RanIn a b (l' ++ l) := by
    rintro a b l ⟨e, g, k⟩ l'
    exact ⟨e, g, fun i hi => List.mem_append.mpr (.inr (k i hi))⟩
  match t, x with
  | .text ps, .text i s0 =>
    obtain ⟨s, _, h⟩ := bind_ok.mp h
    cases h; exact .same _ rfl
  | .html h0 c, .html a st seg =>
    obtain ⟨v, _, h⟩ := bind_ok.mp h
    obtain ⟨r, h1, h⟩ := bind_ok.mp h
    cases h; exact .same _ (runTag_ran J P h1)
  | .elem _ _ _ ks, .elem i ns n as xs =>
    obtain ⟨r, h1, h⟩ := bind_ok.mp h
    cases h; exact app (updateL_ran ρ ks xs w h1) _
  | .sole _ _ _ h0, .sole i ns n as st kids =>
    obtain ⟨v, _, h⟩ := bind_ok.mp h
    obtain ⟨r, h1, h⟩ := bind_ok.mp h
    cases h; exact .same _ (runTag_ran J P h1)
  | .dyn ns e as ks, .elem i ns' n' as' xs =>
    obtain ⟨v, _, h⟩ := bind_ok.mp h
    revert h
    generalize (if J.truthy v then J.str? v else none) = o
    intro h
    cases o with
    | none => exact mount_ran J P ρ _ w h
    | some t =>
      dsimp only at h
      split at h
      · obtain ⟨r, h1, h⟩ := bind_ok.mp h
        cases h; exact app (updateL_ran ρ ks xs w h1) _
      · exact mount_ran J P ρ _ w h
  | .dyn ns e as ks, .none | .dyn ns e as ks, .text .. | .dyn ns e as ks, .html .. | .dyn ns e as ks, .sole ..
  | .dyn ns e as ks, .ifb .. =>
    obtain ⟨v, _, h⟩ := bind_ok.mp h
    have h' : mN J P ρ (.dyn ns e as ks) w = .ok (y, w') := by
      revert h
      generalize (if J.truthy v then J.str? v else none) = o
      intro h
      cases o <;> exact h
    exact mount_ran J P ρ _ w h'
  | .ifb e a b, .ifb o xs =>
    obtain ⟨v, _, h⟩ := bind_ok.mp h
    split at h
    · cases o
      · have h : (uL J P ρ b xs w >>= fun r => pure (I.ifb false r.1, r.2)) = .ok (y, w') := h
        obtain ⟨r, h1, h⟩ := bind_ok.mp h
        cases h; exact updateL_ran ρ b xs w h1
      · have h : (uL J P ρ a xs w >>= fun r => pure (I.ifb true r.1, r.2)) = .ok (y, w') := h
        obtain ⟨r, h1, h⟩ := bind_ok.mp h
        cases h; exact updateL_ran ρ a xs w h1
    · exact mount_ran J P ρ _ w h
theorem updateL_ran (ρ : Env V) : ∀ (ts : List T) (xs : List (I V)) (w : W) {ys : List (I V)} {w' : W},
    uL J P ρ ts xs w = .ok (ys, w') → RanIn w w' (scriptsL ys) := by
  intro ts xs w ys w' h
  match ts, xs with
  | [], [] => cases h; exact .same _ rfl
  | t :: ts, x :: xs =>
    obtain ⟨y, h1, h⟩ := bind_ok.mp h
    obtain ⟨r, h2, h⟩ := bind_ok.mp h
    cases h
    exact (update_ran ρ t x w h1).trans (updateL_ran ρ ts xs _ h2)
end

/-! ## Children that other code changes -/

mutual
/-- Changing the children of the parent of a sole tag gives an instance of the same template. -/
theorem edit_shape (i : Nat) (ds : List D) (n : Nat) : ∀ (t : T) (x : I V), Shape n t x → Shape n t (x.edit i ds) := by
  intro t x hx
  match t, x with
  | .text _, .text _ _ => trivial
  | .html _ _, .html _ _ _ => exact hx
  | .elem _ _ _ ks, .elem _ _ _ _ xs => exact ⟨hx.1, hx.2.1, hx.2.2.1, editL_shape i ds n ks xs hx.2.2.2⟩
  | .sole .., .sole .. => exact hx
  | .dyn .., .none => trivial
  | .dyn _ _ _ ks, .elem _ _ _ _ xs => exact ⟨hx.1, editL_shape i ds n ks xs hx.2⟩
  | .ifb _ a b, .ifb o xs =>
    cases o
    · exact editL_shape i ds n b xs hx
    · exact editL_shape i ds n a xs hx
theorem editL_shape (i : Nat) (ds : List D) (n : Nat) : ∀ (ts : List T) (xs : List (I V)), ShapeL n ts xs →
    ShapeL n ts (editL i ds xs) := by
  intro ts xs hx
  match ts, xs with
  | [], [] => trivial
  | t :: ts, x :: xs => exact ⟨edit_shape i ds n t x hx.1, editL_shape i ds n ts xs hx.2⟩
end

end

end SvelteSSR.Pkg10TemplateTags13
