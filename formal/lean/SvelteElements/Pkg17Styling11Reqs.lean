/-
  Annex D.8 (SvelteStyle), package "17-styling-11": inheritance and server rendering.

  * `comp_val`, `custom_inherit` (css.custom-property.inherit): what the elements in a wrapper have as the value of a
    custom property;
  * `server_wrapper`, `server_style`, `server_tag`, `server_none`, `server_as_client`,
    `server_live`
    (css.custom-property.server).
-/
import SvelteElements.Pkg17Styling11Upd

namespace SvelteElements.Pkg17Styling11

open SvelteCore SvelteRender SvelteRender.BindEventsExt
open SvelteRender.Unify hiding compProps
open SvelteElements (Rd)
open SvelteElements.Pkg22CustomRenderers03 SvelteElements.Pkg22CustomRenderers04
open SvelteStyle (styleGet)
open SvelteSSR (DNode Str serList serNode escAttr escAttrC serAttrs serAttr)
open SvelteRender.Pkg14ElementDirectives04 (Decl)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} (x : CfgX V)

/-! ## Inheritance -/

/-- The children of a node (css.custom-property.inherit). -/
def NT.kids : NT V → List (NT V)
  | .elem _ _ _ _ cs | .wrapper _ _ _ cs => cs
  | _ => []

/-- The declared value of the custom property `m` on the node at the path `pa` (css.custom-property.inherit). -/
def declOf (D : Cascade V) (m : String) (pa : List Nat) : NT V → Option String
  | .elem _ ns n as _ => D pa ns n as
  | .wrapper _ _ vs _ => wrapDecl vs m
  | _ => none

/-- The node at a path (css.custom-property.inherit). -/
def nodeAt : List (NT V) → List Nat → Option (NT V)
  | _, [] => none
  | ts, [i] => ts[i]?
  | ts, i :: j :: r => (ts[i]?).bind fun t => nodeAt t.kids (j :: r)

/-- The value that `m` has at the end of a path, computed node by node from the root down: `ts` are the children of the
    node at the path `pa`, which has the value `inh` (css.custom-property.inherit). -/
def valAt (D : Cascade V) (m : String) : List Nat → Option String → List (NT V) → List Nat → Option String
  | _, inh, _, [] => inh
  | pa, inh, ts, i :: r => match ts[i]? with
    | none => inh
    | some t => valAt D m (pa ++ [i]) (computed (declOf D m (pa ++ [i]) t) inh) t.kids r

/-- No node of the path below `pa`, the last one included, has a declaration of `m` (css.custom-property.inherit). -/
def Clear (D : Cascade V) (m : String) : List Nat → List (NT V) → List Nat → Prop
  | _, _, [] => True
  | pa, ts, i :: r => match ts[i]? with
    | none => True
    | some t => declOf D m (pa ++ [i]) t = none ∧ Clear D m (pa ++ [i]) t.kids r

mutual
theorem compT_val (D : Cascade V) (m : String) : ∀ (t : NT V) (inh : Option String) (pa : List Nat),
    ∀ e ∈ compT D m inh pa t, ∃ r, e.1 = pa ++ r ∧ e.2.2 = valAt D m pa (computed (declOf D m pa t) inh) t.kids r
  | .text _ _, _, _, e, h => by cases h
  | .comment _ _ _, _, _, e, h => by cases h
  | .elem _ ns n as cs, inh, pa, e, h => by
    simp only [compT, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], (List.append_nil _).symm, rfl⟩
    · exact compL_val D m cs cs _ pa 0 (fun j => by rw [Nat.zero_add]) e h
  | .wrapper _ ns vs cs, inh, pa, e, h => by
    simp only [compT, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], (List.append_nil _).symm, rfl⟩
    · exact compL_val D m cs cs _ pa 0 (fun j => by rw [Nat.zero_add]) e h
theorem compL_val (D : Cascade V) (m : String) : ∀ (ts all : List (NT V)) (inh : Option String) (pa : List Nat) (i : Nat),
    (∀ j, all[i + j]? = ts[j]?) → ∀ e ∈ compL D m inh pa i ts, ∃ r, e.1 = pa ++ r ∧ e.2.2 = valAt D m pa inh all r
  | [], _, _, _, _, _, e, h => by cases h
  | t :: ts, all, inh, pa, i, ha, e, h => by
    simp only [compL, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨r, h1, h2⟩ := compT_val D m t inh _ e h
      have h0 : all[i]? = some t := by have := ha 0; simpa using this
      exact ⟨i :: r, by rw [h1, List.append_assoc]; rfl, by rw [h2]; simp only [valAt, h0]⟩
    · exact compL_val D m ts all inh pa (i + 1) (fun j => by
        have := ha (j + 1); rw [show i + 1 + j = i + (j + 1) by omega, this]; simp) e h
end

/-- **The computed values are those along the path** (css.custom-property.inherit): the value that `compL`, which the
    command runs, gives the element at a path is computed from the root down to this element (`valAt`). -/
theorem comp_val (D : Cascade V) (m : String) {ts : List (NT V)} {inh : Option String} {pa : List Nat} {n : String}
    {v : Option String} (h : (pa, n, v) ∈ compL D m inh [] 0 ts) : v = valAt D m [] inh ts pa := by
  obtain ⟨r, h1, h2⟩ := compL_val D m ts ts inh [] 0 (fun j => by rw [Nat.zero_add]) _ h
  simp only [List.nil_append] at h1
  rw [h1]; exact h2

mutual
theorem compT_all (D : Cascade V) (m : String) : ∀ (t : NT V) (inh : Option String) (pa r : List Nat) (u : NT V),
    nodeAt t.kids r = some u → ((∃ k ns n as cs, u = .elem k ns n as cs) ∨ ∃ k ns vs cs, u = .wrapper k ns vs cs) →
    ∃ n v, (pa ++ r, n, v) ∈ compT D m inh pa t
  | .text _ _, _, _, r, u, h, _ => by
    cases r with
    | nil => cases h
    | cons j r => cases r <;> simp [NT.kids, nodeAt] at h
  | .comment _ _ _, _, _, r, u, h, _ => by
    cases r with
    | nil => cases h
    | cons j r => cases r <;> simp [NT.kids, nodeAt] at h
  | .elem _ ns n as cs, inh, pa, r, u, h, hu => by
    obtain ⟨n', v, h1⟩ := compL_all D m cs (computed (D pa ns n as) inh) pa 0 r u h hu
    exact ⟨n', v, List.mem_cons_of_mem _ (by cases r with
      | nil => cases h
      | cons j r => simpa using h1)⟩
  | .wrapper _ ns vs cs, inh, pa, r, u, h, hu => by
    obtain ⟨n', v, h1⟩ := compL_all D m cs (computed (wrapDecl vs m) inh) pa 0 r u h hu
    exact ⟨n', v, List.mem_cons_of_mem _ (by cases r with
      | nil => cases h
      | cons j r => simpa using h1)⟩
theorem compL_all (D : Cascade V) (m : String) : ∀ (ts : List (NT V)) (inh : Option String) (pa : List Nat) (i : Nat)
    (r : List Nat) (u : NT V), nodeAt ts r = some u →
    ((∃ k ns n as cs, u = .elem k ns n as cs) ∨ ∃ k ns vs cs, u = .wrapper k ns vs cs) →
    ∃ n v, (pa ++ (r.head?.map (i + ·)).toList ++ r.tail, n, v) ∈ compL D m inh pa i ts
  | [], _, _, _, r, u, h, _ => by
    cases r with
    | nil => cases h
    | cons j r => cases r <;> simp [nodeAt] at h
  | t :: ts, inh, pa, i, r, u, h, hu => by
    cases r with
    | nil => cases h
    | cons j r =>
      cases j with
      | zero =>
        cases r with
        | nil =>
          simp only [nodeAt, List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          rcases hu with ⟨k, ns, n, as, cs, rfl⟩ | ⟨k, ns, vs, cs, rfl⟩
          · exact ⟨n, _, List.mem_append_left _ (by simp only [compT]; simp; exact .inl rfl)⟩
          · exact ⟨wrapTag ns, _, List.mem_append_left _ (by simp only [compT]; simp; exact .inl rfl)⟩
        | cons j' r =>
          simp only [nodeAt, List.getElem?_cons_zero, Option.bind_some] at h
          obtain ⟨n, v, h1⟩ := compT_all D m t inh (pa ++ [i]) (j' :: r) u h hu
          exact ⟨n, v, List.mem_append_left _ (by simpa using h1)⟩
      | succ j =>
        have h' : nodeAt ts (j :: r) = some u := by
          cases r with
          | nil => simpa [nodeAt] using h
          | cons j' r => simpa [nodeAt] using h
        obtain ⟨n, v, h1⟩ := compL_all D m ts inh pa (i + 1) (j :: r) u h' hu
        refine ⟨n, v, List.mem_append_right _ ?_⟩
        have e : i + (j + 1) = i + 1 + j := by omega
        simpa [e] using h1
end

/-- **Every element has a computed value** (css.custom-property.inherit): the list of `compL` has every element and
    every wrapper of the document, at its path. -/
theorem comp_all (D : Cascade V) (m : String) {ts : List (NT V)} (inh : Option String) {pa : List Nat} {u : NT V}
    (h : nodeAt ts pa = some u)
    (hu : (∃ k ns n as cs, u = .elem k ns n as cs) ∨ ∃ k ns vs cs, u = .wrapper k ns vs cs) :
    ∃ n v, (pa, n, v) ∈ compL D m inh [] 0 ts := by
  obtain ⟨n, v, h1⟩ := compL_all D m ts inh [] 0 pa u h hu
  refine ⟨n, v, ?_⟩
  cases pa with
  | nil => cases h
  | cons j r => simpa using h1

theorem val_clear (D : Cascade V) (m : String) : ∀ (r pa : List Nat) (ts : List (NT V)) (inh : Option String),
    Clear D m pa ts r → valAt D m pa inh ts r = inh
  | [], _, _, _, _ => rfl
  | i :: r, pa, ts, inh, h => by
    simp only [Clear] at h
    simp only [valAt]
    split
    · rfl
    · rename_i t ht
      rw [ht] at h
      rw [h.1]
      exact val_clear D m r _ _ _ h.2

theorem val_split (D : Cascade V) (m : String) {u : NT V} : ∀ (p pa : List Nat) (ts : List (NT V)) (inh : Option String)
    (r : List Nat), nodeAt ts p = some u → valAt D m pa inh ts (p ++ r) =
      valAt D m (pa ++ p) (computed (declOf D m (pa ++ p) u) (valAt D m pa inh ts p.dropLast)) u.kids r
  | [], _, _, _, _, h => by cases h
  | [i], pa, ts, inh, r, h => by
    simp only [nodeAt] at h
    simp only [List.cons_append, List.nil_append, valAt, h, List.dropLast_singleton]
  | i :: j :: p, pa, ts, inh, r, h => by
    simp only [nodeAt] at h
    obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have h3 := val_split D m (j :: p) (pa ++ [i]) t.kids (computed (declOf D m (pa ++ [i]) t) inh) r h2
    rw [List.dropLast_cons_of_ne_nil (by simp)]
    simp only [List.cons_append, valAt, h1, List.append_assoc, List.nil_append] at h3 ⊢
    exact h3

/-- The declared value on a wrapper is that of its attribute (css.custom-property.inherit). -/
theorem wrapDecl_of {m : String} : ∀ {vs : List (String × Option String)}, (vs.map (·.1)).Nodup →
    ∀ {s : String}, (m, some s) ∈ vs → s ≠ "" → wrapDecl vs m = some s
  | [], _, _, h, _ => by cases h
  | (n, v) :: vs, hd, s, h, hs => by
    simp only [List.map_cons, List.nodup_cons] at hd
    unfold wrapDecl
    rw [live_cons, SvelteStyle.styleGet_append]
    rcases List.mem_cons.mp h with h | h
    · cases h; simp [hs, styleGet]
    · have hne : n ≠ m := by rintro rfl; exact hd.1 (List.mem_map_of_mem (f := (·.1)) h)
      have ih := wrapDecl_of hd.2 h hs
      unfold wrapDecl at ih
      cases v with
      | none => simpa [styleGet] using ih
      | some w => by_cases hw : w = "" <;> simpa [hw, styleGet, hne] using ih

/-- A value without a keyword or `var()` is its own computed value (css.custom-property.inherit). -/
theorem computed_plain {s : String} (h : Plain s) (inh : Option String) : computed (some s) inh = some s := by
  simp only [computed, h.1, h.2.1, ite_false]

/-- **The content of the component inherits the custom properties** (css.custom-property.inherit): in a document `ts`,
    anywhere (at the path `p`), let there be the wrapper of a component whose attribute `m` has the value `s`. An
    element in it, at the path `r` below the wrapper, such that neither it nor an element between them declares `m`
    (`Clear`; the content is the component, by `wrapper_fragment`), has the value `s` for `m`, whatever the elements
    around the wrapper declare, and `var(m)` stands for `s` in its style, with any fallback. -/
theorem custom_inherit (D : Cascade V) {ts : List (NT V)} {p : List Nat} {k : List (KS V)} {ns : Ns}
    {vs : List (String × Option String)} {kids : List (NT V)} (hw : nodeAt ts p = some (.wrapper k ns vs kids))
    (hv : Names vs) {m s : String} (hm : (m, some s) ∈ vs) (hs : s ≠ "") (hp : Plain s) {r : List Nat}
    (hr : Clear D m p kids r) {inh : Option String} {n : String} {v : Option String}
    (he : (p ++ r, n, v) ∈ compL D m inh [] 0 ts) : v = some s ∧ ∀ fallback, varOf v fallback = s := by
  have h : v = some s := by
    rw [comp_val D m he, val_split D m p [] ts inh r hw, List.nil_append]
    simp only [declOf, NT.kids, wrapDecl_of hv.nodup hm hs, computed_plain hp]
    exact val_clear D m r _ kids _ hr
  exact ⟨h, fun _ => by rw [h]; rfl⟩

/-- **A value that is not set is not in the way** (css.custom-property.inherit, css.custom-property.nullish): in a
    document `ts`, anywhere (at the path `p`), let there be a wrapper whose attribute `m` has no value. An element in it
    without a declaration of `m` on the way has the value that `m` has on the parent of the wrapper (`comp_val`). -/
theorem custom_unset (D : Cascade V) {ts : List (NT V)} {p : List Nat} {k : List (KS V)} {ns : Ns}
    {vs : List (String × Option String)} {kids : List (NT V)} (hw : nodeAt ts p = some (.wrapper k ns vs kids))
    (hv : Names vs) {m : String} (hm : (m, none) ∈ vs) {r : List Nat} (hr : Clear D m p kids r) {inh : Option String}
    {n : String} {v : Option String} (he : (p ++ r, n, v) ∈ compL D m inh [] 0 ts) :
    v = valAt D m [] inh ts p.dropLast := by
  have h0 : wrapDecl vs m = none := by
    refine get_none fun h => ?_
    obtain ⟨p, h1, rfl⟩ := List.mem_map.mp h
    obtain ⟨d, h2, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h1).1
    obtain ⟨⟨n, v⟩, h3, h4⟩ := List.mem_filterMap.mp h2
    cases v with
    | none => cases h4
    | some v =>
      cases h4
      have hd := hv.nodup
      clear h h1 h2 hw
      induction vs with
      | nil => cases h3
      | cons q vs ih =>
        simp only [List.map_cons, List.nodup_cons] at hd
        rcases List.mem_cons.mp hm with rfl | hm' <;> rcases List.mem_cons.mp h3 with h | h
        · cases h
        · exact hd.1 (List.mem_map_of_mem (f := (·.1)) h)
        · subst h; exact hd.1 (List.mem_map_of_mem (f := (·.1)) hm')
        · have hv' : Names vs := ⟨fun n hn => hv.dash n (List.mem_cons_of_mem _ hn), hd.2⟩
          first
          | exact ih hv' h hm' hd.2
          | exact ih hv' h hd.2 hm'
  rw [comp_val D m he, val_split D m p [] ts inh r hw, List.nil_append]
  simp only [declOf, h0, NT.kids, computed]
  exact val_clear D m r _ kids _ hr

/-! ## The server -/

theorem srvL_append (a b : List (NT V)) : srvL x (a ++ b) = srvL x a ++ srvL x b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [srvL, ih]

theorem serList_append {L : Type} (a b : List (DNode L)) : serList (a ++ b) = serList a ++ serList b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [serList, ih]

theorem srvHtml_append (a b : List (NT V)) : srvHtml x (a ++ b) = srvHtml x a ++ srvHtml x b := by
  simp [srvHtml, srvL_append, serList_append]

/-- The start tag of the wrapper in the server output (css.custom-property.server). -/
def startTag (ns : Ns) (vs : List (String × Option String)) : Str :=
  "<".toList ++ (wrapTag ns).toList ++ " style=\"".toList ++ escAttr (srvStyle ns vs).toList ++ "\">".toList

/-- **The server output of the wrapper** (css.custom-property.server): where a list of nodes has the wrapper of a
    component, the HTML text has `<svelte-css-wrapper style="…">`, or `<g style="…">` in an SVG position, the HTML of
    the content of the component, and the end tag. -/
theorem server_wrapper (k : List (KS V)) (ns : Ns) (vs : List (String × Option String)) (kids A B : List (NT V)) :
    srvHtml x (A ++ .wrapper k ns vs kids :: B) = srvHtml x A ++ (startTag ns vs ++ srvHtml x kids ++
      ("</".toList ++ (wrapTag ns).toList ++ ">".toList) ++ srvHtml x B) ∧
    (ns = .svg → wrapTag ns = "g") ∧ (ns ≠ .svg → wrapTag ns = "svelte-css-wrapper") := by
  refine ⟨?_, by rintro rfl; rfl, by intro h; cases ns <;> first | rfl | exact absurd rfl h⟩
  rw [srvHtml_append]
  congr 1
  have key : serNode (DNode.element ns (wrapTag ns).toList [("style".toList, (srvStyle ns vs).toList)] ([] : List Unit)
      (srvL x kids)) = startTag ns vs ++ srvHtml x kids ++ ("</".toList ++ (wrapTag ns).toList ++ ">".toList) := by
    have h1 : SvelteSSR.voidIn ns (wrapTag ns).toList = false := by cases ns <;> decide +kernel
    have h2 : SvelteSSR.rawIn ns (wrapTag ns).toList = false := by cases ns <;> decide +kernel
    have h3 : SvelteSSR.preLF ns (wrapTag ns).toList (srvL x kids) = [] := by
      have : (wrapTag ns).toList ≠ SvelteSSR.preName := by cases ns <;> decide +kernel
      simp [SvelteSSR.preLF, this]
    simp only [serNode, h1, h2, h3, Bool.false_eq_true, ite_false, List.nil_append, serAttrs, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, serAttr, startTag, srvHtml]
    simp
  show serList (srvT x (.wrapper k ns vs kids) ++ srvL x B) = _
  rw [serList_append]
  simp only [srvT, serList, key, List.append_nil]
  rfl

theorem escAttr_append (a b : Str) : escAttr (a ++ b) = escAttr a ++ escAttr b := by simp [escAttr]

theorem escAttr_id {a : Str} (h : ∀ c ∈ a, c ≠ '&' ∧ c ≠ '"' ∧ c ≠ '<' ∧ c ≠ '\r') : escAttr a = a := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h c List.mem_cons_self
    have := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [escAttr, List.flatMap_cons] at this ⊢
    rw [this]; simp [escAttrC, h1, h2, h3, h4]

/-- The text of the declarations in the start tag (css.custom-property.server): `name: value;` for each, with a space
    between two, the values escaped. -/
def declsHtml : List (String × String) → Str
  | [] => []
  | [(n, v)] => n.toList ++ ": ".toList ++ escAttr v.toList ++ ";".toList
  | (n, v) :: d :: ds => n.toList ++ ": ".toList ++ escAttr v.toList ++ "; ".toList ++ declsHtml (d :: ds)

theorem declsHtml_text : ∀ (ds : List Decl), (∀ d ∈ ds, d.2.2 = false ∧ ∀ c ∈ d.1.toList, c ≠ '&' ∧ c ≠ '"' ∧ c ≠ '<' ∧ c ≠ '\r') →
    escAttr (declText ds).toList = declsHtml (ds.map fun d => (d.1, d.2.1))
  | [], _ => rfl
  | [(n, v, i)], h => by
    obtain ⟨h1, h2⟩ := h _ List.mem_cons_self
    dsimp only at h1 h2; subst h1
    have e1 : escAttr [':', ' '] = [':', ' '] := by decide
    have e2 : escAttr [';'] = [';'] := by decide
    have hd : (declText [(n, v, false)]).toList = n.toList ++ ([':', ' '] ++ (v.toList ++ [';'])) := by
      simp [declText, String.intercalate_singleton, String.toList_append]
    rw [hd]
    simp only [escAttr_append, escAttr_id h2, e1, e2, List.map_cons, List.map_nil, declsHtml]
    simp
  | (n, v, i) :: d :: ds, h => by
    obtain ⟨h1, h2⟩ := h _ List.mem_cons_self
    dsimp only at h1 h2; subst h1
    have ih := declsHtml_text (d :: ds) fun e he => h e (List.mem_cons_of_mem _ he)
    have e1 : escAttr [':', ' '] = [':', ' '] := by decide
    have e2 : escAttr [';', ' '] = [';', ' '] := by decide
    have hd : (declText ((n, v, false) :: d :: ds)).toList =
        n.toList ++ ([':', ' '] ++ (v.toList ++ ([';', ' '] ++ (declText (d :: ds)).toList))) := by
      simp [declText, String.intercalate_cons_cons, String.toList_append]
    rw [hd]
    simp only [escAttr_append, escAttr_id h2, e1, e2, ih, List.map_cons, declsHtml]
    simp

theorem custom_mem {vs : List (String × Option String)} {d : Decl} :
    d ∈ customDecls vs ↔ d.2.2 = false ∧ (d.1, some d.2.1) ∈ vs := by
  unfold customDecls
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨n, v⟩, h1, h2⟩
    cases v with
    | none => cases h2
    | some v => cases h2; exact ⟨rfl, h1⟩
  · obtain ⟨n, s, i⟩ := d
    rintro ⟨h1, h2⟩
    dsimp only at h1 h2; subst h1
    exact ⟨_, h2, rfl⟩

/-- **The text of the `style` attribute in the server output** (css.custom-property.server): for the values `vs` of the
    attributes `its` it is `display: contents; `, except in an SVG position, and then `name: value;` for exactly the
    attributes whose value is not null, undefined or the empty String, in the order of the attributes, with the value
    as a String, escaped. The names have no character that is escaped (`hs`). -/
theorem server_style (ns : Ns) {sc : EScope V} {its : List AttrItem} {vs : List (String × Option String)}
    (h : customVals x sc (customs its) = .ok vs)
    (hs : ∀ p ∈ vs, ∀ c ∈ p.1.toList, c ≠ '&' ∧ c ≠ '"' ∧ c ≠ '<' ∧ c ≠ '\r') :
    escAttr (srvStyle ns vs).toList = (if ns = .svg then [] else "display: contents; ".toList) ++
      declsHtml ((customs its).filterMap fun p => match Pkg14ElementDirectives04.dirValue x.base.C (vals sc) p.2 with
        | .ok (some s) => some (p.1, s)
        | _ => none) := by
  have hv : (customDecls vs).map (fun d => (d.1, d.2.1)) =
      (customs its).filterMap fun p => match Pkg14ElementDirectives04.dirValue x.base.C (vals sc) p.2 with
        | .ok (some s) => some (p.1, s)
        | _ => none := by
    clear hs
    generalize customs its = cs at h
    induction cs generalizing vs with
    | nil => cases h; rfl
    | cons c cs ih =>
      obtain ⟨n, a⟩ := c
      obtain ⟨v, h1, h⟩ := E.bind_ok h
      obtain ⟨r, h2, h⟩ := E.bind_ok h
      cases E.pure_ok h
      have := ih h2
      cases v with
      | none => simp only [List.filterMap_cons, h1, ← this]; rfl
      | some s => simp only [List.filterMap_cons, h1, ← this]; rfl
  have hd := declsHtml_text (customDecls vs) fun d hd => by
    obtain ⟨h1, h2⟩ := custom_mem.mp hd
    exact ⟨h1, hs _ h2⟩
  rw [← hv, ← hd]
  unfold srvStyle
  rw [String.toList_append, escAttr_append]
  congr 1
  cases ns <;> decide +kernel

/-- **No value can end the attribute or the tag** (css.custom-property.server): the HTML tokenizer reads the start tag of
    the wrapper as one start tag with the one attribute `style`, whose value is the String before the escaping, for any
    values without U+0000. -/
theorem server_tag (ns : Ns) (vs : List (String × Option String)) (h : SvelteSSR.noNul (srvStyle ns vs).toList = true) :
    SvelteSSR.run .data (startTag ns vs) =
      [.startTag (wrapTag ns).toList [("style".toList, (srvStyle ns vs).toList)] false] := by
  have h0 : startTag ns vs = '<' :: (wrapTag ns).toList ++ serAttrs [("style".toList, (srvStyle ns vs).toList)] ++ ['>'] := by
    simp [startTag, serAttrs, serAttr]
  rw [h0]
  refine SvelteSSR.tokens_startTag _ _ (by cases ns <;> decide +kernel) ?_ (by cases ns <;> decide +kernel)
  have h1 : SvelteSSR.attrNameOK "style".toList = true := by decide +kernel
  simp [SvelteSSR.attrsOK, h] at h1 ⊢
  exact h1

/-- **The declarations of the server output are those of the client** (css.custom-property.server,
    css.custom-property.wrapper): when no value has an empty String, they are the ones that the effect of the wrapper
    sets (`Follows`). The value `""` itself is none (`dirValue`); an object with an empty String, such as `[]`, gives
    `--x: ;` in the server output and no declaration on the client. -/
theorem server_live {vs : List (String × Option String)} (h : ∀ n, (n, some "") ∉ vs) :
    (customDecls vs).map (fun d => (d.1, d.2.1)) = liveDecls vs := by
  induction vs with
  | nil => rfl
  | cons q vs ih =>
    obtain ⟨n, v⟩ := q
    have ih := ih fun n hn => h n (List.mem_cons_of_mem _ hn)
    rw [live_cons, ← ih]
    cases v with
    | none => rfl
    | some s =>
      have : s ≠ "" := by rintro rfl; exact h n List.mem_cons_self
      simp [this, customDecls]

/-- **The server output has the text of the `style` attribute that the DOM view has** (css.custom-property.server,
    css.custom-property.wrapper): when a custom property has a value, the `style` String of the server is that of the
    wrapper in `domT`. Without one, the server output has `display: contents; `, or an empty String in SVG. -/
theorem server_as_client (P : DomProg x) (ns : Ns) (vs : List (String × Option String)) :
    (customDecls vs ≠ [] → styleText (wrapDecls x ns vs) = some (srvStyle ns vs)) ∧
    (customDecls vs = [] → srvStyle ns vs = if ns = .svg then "" else "display: contents; ") := by
  constructor
  · intro h
    cases ns with
    | svg =>
      have hw : wrapDecls x .svg vs = customDecls vs := by unfold wrapDecls; rw [P.svg.2]; rfl
      unfold styleText srvStyle
      rw [hw]
      have : (customDecls vs).isEmpty = false := by simpa using h
      rw [this]
      exact congrArg some (String.empty_append (s := declText (customDecls vs))).symm
    | _ =>
      have hw : ∀ ns : Ns, ns ≠ .svg → wrapDecls x ns vs = ("display", "contents", false) :: customDecls vs := by
        intro ns h; cases ns <;> first | rfl | exact absurd rfl h
      unfold styleText srvStyle
      rw [hw _ (by decide)]
      obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil h
      rw [hd]
      simp only [declText, List.map_cons, String.intercalate_cons_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false]
      congr 1
  · intro h
    unfold srvStyle
    rw [h]
    cases ns <;> rfl

/-- **The server output of a fragment** (css.custom-property.server, css.custom-property.svg,
    css.custom-property.mathml): an element `e` of any fragment that renders a component and has a custom property
    attribute gives in the HTML text the wrapper of the namespace of the fragment around the HTML of the component
    that it renders (`Content`) and a marker. -/
theorem server_fragment {n : Nat} {o : Own} {q : Part V} {ts : List (NT V)} (h : evFragN x n o q = .ok ts)
    {e : Element} (he : .element e ∈ q.body) (hf : isComp e = true) (hc : customs e.attributes ≠ []) :
    ∃ sc vs kids a b, fragSc x.base (q.f.resetC (partNs q)) q.sc q.body = .ok sc ∧
      customVals x sc (customs e.attributes) = .ok vs ∧ Content x (q.f.below (partNs q)) (partNs q) sc e kids ∧
      srvHtml x ts = a ++ (startTag (partNs q) vs ++ srvHtml x (kids ++ [markerN x]) ++
        ("</".toList ++ (wrapTag (partNs q)).toList ++ ">".toList) ++ b) := by
  obtain ⟨sc, vs, kids, j, A, B, h1, h2, h3, rfl⟩ := wrapper_fragment x h he hf hc
  exact ⟨sc, vs, kids, _, _, h1, h2, h3, (server_wrapper x _ _ _ _ _ _).1⟩

/-- **Without a custom property attribute there is no wrapper in the server output** (css.custom-property.server,
    css.custom-property.wrapper): the element gives the HTML of the component and a marker. -/
theorem server_none {n : Nat} {o : Own} {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element} (hf : isComp e = true)
    (hc : ∀ a, AttrItem.attribute a ∈ e.attributes → a.name.startsWith "--" = false) {ts : List (NT V)}
    (h : evNodeN x n o f fns sc (.element e) = .ok ts) :
    ∃ kids, Content x f fns sc e kids ∧ srvHtml x ts = srvHtml x kids ++ srvHtml x [markerN x] := by
  obtain ⟨kids, h1, rfl⟩ := no_wrapper x hf hc h
  exact ⟨kids, h1, srvHtml_append x _ _⟩

end SvelteElements.Pkg17Styling11
