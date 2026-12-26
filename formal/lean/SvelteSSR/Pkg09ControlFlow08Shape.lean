/-
  Annex D.7 (SvelteSSR), work package 09-control-flow-08: what instantiation and server rendering make
  of a template.

  `Of P n x` says that `x` is an instance of the node `n`: it has the constructs of `n`, one branch of
  each block, any number of items, and any values. Two facts connect it with the models:

  * `mount_of`: what the client instantiates is an instance of the template;
  * `sRender_of`: what the server renders is the server output of an instance of the template. The
    keys of this instance are arbitrary: the server does not evaluate them (each.server.key).

  From the shape follow the hypotheses of `claimNode_twin`: `of_tidy`, `of_eok`, `of_tsep` (when no two
  text runs are next to each other, `apartL`) and `of_twin` (when both sides show the same snippets and
  elements, `Agrees`).
-/
import SvelteSSR.Pkg09ControlFlow08Hydrate

namespace SvelteSSR.Pkg09ControlFlow08

open SvelteCore SvelteRender SvelteSSR

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Instances of a template -/

mutual
/-- `x` is an instance of the node `n`; see the file header. -/
inductive Of (P : Prog) : RNode → Inst V → Prop where
  | text {ps i s} : Of P (.text ps) (.text i s)
  | html {e i v s} : Of P (.html e) (.raw i v s)
  | element {ns tag as cs i d k} : ((dAttrs d).map Prod.fst).Nodup → OfL P cs k →
      Of P (.element ns tag as cs) (.elem i ns tag d k)
  | dynSome {ns te as cs i t d k} : ((dAttrs d).map Prod.fst).Nodup → OfL P cs k →
      Of P (.dynamic ns te as cs)
        (.dyn (some t) [.elem i (creationNs ns t) (normTag (creationNs ns t) t) d k])
  | dynNone {ns te as cs} : Of P (.dynamic ns te as cs) (.dyn none [])
  | ifT {t c a k} : OfL P c k → Of P (.ifb t c a) (.ifb true k)
  | ifF {t c a k} : OfL P a k → Of P (.ifb t c a) (.ifb false k)
  | items {coll ctx idx key body fb items} : OfI P body items →
      Of P (.each coll ctx idx key body fb) (.each items false [])
  | fallback {coll ctx idx key body fb k} : OfL P fb k →
      Of P (.each coll ctx idx key body fb) (.each [] true k)
  | key {e body k c} : OfL P body c → Of P (.key e body) (.key k c)
  | pending {e p tp tb cp cb h c} : OfL P p c → Of P (.await e p tp tb cp cb h) (.await 0 c)
  | value {e p tp tb cp cb h c} : OfL P tb c → Of P (.await e p tp tb cp cb h) (.await 1 c)
  | rejected {e p tp tb cp cb h c} : OfL P cb c → Of P (.await e p tp tb cp cb h) (.await 2 c)
  | snippet {n s} : Of P (.snippet n s) .none
  | constTag {p i} : Of P (.constTag p i) .none
  | call {f as o sid d c} : P.snip sid = some d → OfL P d.body c → Of P (.render f as o) (.call sid c)
  | noCall {f as} : Of P (.render f as true) .none
  | comp {n ps ss d c} : P.comp n = some d → OfL P d.body c → Of P (.comp n ps ss) (.comp c)
  | boundary {f cs c} : OfL P cs c → Of P (.boundary f cs) (.boundary none c)
  | failed {sid cs d e c} : P.snip sid = some d → OfL P d.body c →
      Of P (.boundary (some sid) cs) (.boundary (some e) c)
/-- `Of` for the nodes of a fragment. -/
inductive OfL (P : Prog) : List RNode → List (Inst V) → Prop where
  | nil : OfL P [] []
  | cons {n ns x xs} : Of P n x → OfL P ns xs → OfL P (n :: ns) (x :: xs)
/-- The items of an each block with the body `body`. -/
inductive OfI (P : Prog) : List RNode → List (Inst V) → Prop where
  | nil {body} : OfI P body []
  | cons {body k c xs} : OfL P body c → OfI P body xs → OfI P body (.item k c :: xs)
end

/-! ## Attributes have one name each -/

/-- An attribute of the core language as lowering makes it: `class` and `style` are `classAttr` and
    `styleAttr`, not `attr` (sec-annex-d-render-core). -/
def named : RAttr → Bool
  | .attr n _ => n != "class" && n != "style" && n.toLower != "class" && n.toLower != "style"
  | _ => true

mutual
/-- `named` for every attribute of a node, at any depth, and no text run next to another in a fragment
    (consecutive text nodes and expression tags are one text run, sec-expression-tag-runtime), also
    when only nodes without server output are between them. -/
def neat : RNode → Bool
  | .element _ _ as cs => as.all named && neatL cs
  | .dynamic _ _ as cs => as.all named && neatL cs
  | .ifb _ c a => neatL c && neatL a
  | .each _ _ _ _ b f => neatL b && neatL f
  | .key _ b => neatL b
  | .await _ p _ t _ c _ => neatL p && neatL t && neatL c
  | .boundary _ cs => neatL cs
  | _ => true
/-- `neat` for a fragment. -/
def neatL : List RNode → Bool
  | [] => true
  | n :: ns => neat n && neatL ns && (match n with
    | .text _ => !textFirst ns
    | _ => true)
/-- Whether the server output of a fragment can start with a text. -/
def textFirst : List RNode → Bool
  | [] => false
  | n :: ns => match n with
    | .text _ => true
    | .snippet _ _ => textFirst ns
    | .constTag _ _ => textFirst ns
    | .render _ _ o => o && textFirst ns
    | .element _ t _ _ => isSpecialTag t && textFirst ns
    | _ => false
end

/-- Every snippet and component of the program is `neatL`. -/
def Neat (P : Prog) : Prop :=
  (∀ sid d, P.snip sid = some d → neatL d.body = true) ∧
    ∀ name d, P.comp name = some d → neatL d.body = true

/-- The names of a list of attributes are distinct, and none is `class` or `style`. -/
def Names (l : List (String × String)) : Prop :=
  (l.map Prod.fst).Nodup ∧ "class" ∉ l.map Prod.fst ∧ "style" ∉ l.map Prod.fst

theorem Names.nil : Names [] := by simp [Names]

theorem Names.filter {l : List (String × String)} (h : Names l) (p : String × String → Bool) :
    Names (l.filter p) :=
  have hs : ((l.filter p).map Prod.fst).Sublist (l.map Prod.fst) := List.filter_sublist.map Prod.fst
  ⟨hs.nodup h.1, fun hm => h.2.1 (hs.subset hm), fun hm => h.2.2 (hs.subset hm)⟩

theorem Names.set {l : List (String × String)} (h : Names l) (n s : String) (h1 : n ≠ "class")
    (h2 : n ≠ "style") : Names (l.filter (fun p => p.1 != n) ++ [(n, s)]) := by
  have hf := h.filter fun p => p.1 != n
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hf.1, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb; subst e
    obtain ⟨p, hp, hk⟩ := List.mem_map.mp ha
    have := (List.mem_filter.mp hp).2
    simp [hk] at this
  · rw [List.map_append, List.mem_append]
    rintro (hm | hm)
    · exact hf.2.1 hm
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm; exact h1 hm.symm
  · rw [List.map_append, List.mem_append]
    rintro (hm | hm)
    · exact hf.2.2 hm
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm; exact h2 hm.symm

theorem names_dAttrs (d : EData V) (h : Names d.attrs) : ((dAttrs d).map Prod.fst).Nodup := by
  have e : (d.attrs.map fun p => (p.1.toList, p.2.toList)).map Prod.fst =
      (d.attrs.map Prod.fst).map String.toList := by
    rw [List.map_map, List.map_map]; rfl
  have hn : ((d.attrs.map Prod.fst).map String.toList).Nodup :=
    List.Pairwise.map _ (fun a b hab => fun hc => hab (String.toList_inj.mp hc)) h.1
  have hm : ∀ s : String, s ∉ d.attrs.map Prod.fst →
      s.toList ∉ (d.attrs.map Prod.fst).map String.toList := by
    intro s hs hc
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hc
    exact hs (String.toList_inj.mp he ▸ ht)
  have hc := hm _ h.2.1
  have hs := hm _ h.2.2
  simp only [dAttrs, List.map_append, e]
  generalize (d.attrs.map Prod.fst).map String.toList = l at hn hc hs
  have key : ∀ A B : List (List Char), (A = [] ∨ A = ["class".toList]) →
      (B = [] ∨ B = ["style".toList]) → (l ++ A ++ B).Nodup := by
    rintro A B (h1 | h1) (h2 | h2) <;> rw [h1, h2]
    · simpa using hn
    · simp only [List.append_nil]
      exact List.nodup_append.mpr ⟨hn, by simp, fun a ha b hb e => by
        simp only [List.mem_singleton] at hb; exact hs (hb ▸ e ▸ ha)⟩
    · simp only [List.append_nil]
      exact List.nodup_append.mpr ⟨hn, by simp, fun a ha b hb e => by
        simp only [List.mem_singleton] at hb; exact hc (hb ▸ e ▸ ha)⟩
    · rw [List.append_assoc]
      refine List.nodup_append.mpr ⟨hn, ?_, fun a ha b hb e => ?_⟩
      · simp
      · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with hb | hb
        · exact hc (hb ▸ e ▸ ha)
        · exact hs (hb ▸ e ▸ ha)
  refine key _ _ ?_ ?_
  · cases d.classes with
    | none => exact Or.inl rfl
    | some c => exact Or.inr rfl
  · cases d.style with
    | none => exact Or.inl rfl
    | some ds => cases ds with
      | nil => exact Or.inl rfl
      | cons a ds => exact Or.inr rfl

theorem attrStep_names (C : RCtx V) (spread : Bool) (sc : Scope V) {acc acc' : AttrAcc V} {a : RAttr}
    (ha : named a = true) (hn : Names acc.attrs) (h : attrStep C spread sc acc a = .ok acc') :
    Names acc'.attrs := by
  cases a with
  | attr name v =>
    simp only [named, Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
    have fin : ∀ o : Option String, (match o with
        | some s => pure { acc with attrs := acc.attrs.filter (fun p => p.1 != name) ++ [(name, s)] }
        | none => pure { acc with attrs := acc.attrs.filter (fun p => p.1 != name) } :
          R V (AttrAcc V)) = .ok acc' → Names acc'.attrs := by
      intro o h
      cases o with
      | some s => cases E.pure_ok h; exact hn.set name s ha.1.1.1 ha.1.1.2
      | none => cases E.pure_ok h; exact hn.filter _
    simp only [attrStep] at h
    split at h
    · obtain ⟨_, -, h⟩ := E.bind_ok h
      obtain ⟨o, -, h⟩ := E.bind_ok h
      exact fin o h
    · obtain ⟨o, -, h⟩ := E.bind_ok h
      exact fin o h
  | classAttr v clsx =>
    simp only [attrStep] at h
    split at h
    · obtain ⟨_, -, h⟩ := E.bind_ok h
      obtain ⟨_, -, h⟩ := E.bind_ok h
      split at h <;> (obtain ⟨_, -, h⟩ := E.bind_ok h; cases E.pure_ok h; exact hn)
    · obtain ⟨_, -, h⟩ := E.bind_ok h
      split at h <;> (obtain ⟨_, -, h⟩ := E.bind_ok h; cases E.pure_ok h; exact hn)
  | styleAttr v =>
    simp only [attrStep] at h
    split at h
    · obtain ⟨_, -, h⟩ := E.bind_ok h
      obtain ⟨_, -, h⟩ := E.bind_ok h
      cases E.pure_ok h; exact hn
    · obtain ⟨_, -, h⟩ := E.bind_ok h
      cases E.pure_ok h; exact hn
  | classDir n e =>
    simp only [attrStep] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    cases E.pure_ok h; exact hn
  | styleDir n v imp =>
    simp only [attrStep] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    split at h
    · cases E.pure_ok h; exact hn
    · obtain ⟨_, -, h⟩ := E.bind_ok h
      cases E.pure_ok h; exact hn
  | event t e =>
    simp only [attrStep] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    split at h <;> (cases E.pure_ok h; exact hn)

theorem srvStep_names (S : SCtx V) (ns : Ns) (tag : String) (spread : Bool) (sc : Scope V)
    {acc acc' : AttrAcc V} {a : RAttr} (ha : named a = true) (hn : Names acc.attrs)
    (h : srvStep S ns tag spread sc acc a = .ok acc') : Names acc'.attrs := by
  cases a with
  | attr name v =>
    simp only [named, Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
    simp only [srvStep] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    obtain ⟨o, -, h⟩ := E.bind_ok h
    cases o with
    | none => cases E.pure_ok h; exact hn.filter _
    | some s =>
      cases E.pure_ok h
      refine hn.set _ s ?_ ?_ <;> split
      · exact ha.1.2
      · exact ha.1.1.1
      · exact ha.2
      · exact ha.1.1.2
  | event t e => cases E.pure_ok h; exact hn
  | classAttr v clsx =>
    simp only [srvStep] at h
    exact attrStep_names S.srv spread sc (a := .classAttr v clsx) rfl hn h
  | styleAttr v =>
    simp only [srvStep] at h
    exact attrStep_names S.srv spread sc (a := .styleAttr v) rfl hn h
  | classDir n e =>
    simp only [srvStep] at h
    exact attrStep_names S.srv spread sc (a := .classDir n e) rfl hn h
  | styleDir n v imp =>
    simp only [srvStep] at h
    exact attrStep_names S.srv spread sc (a := .styleDir n v imp) rfl hn h

theorem fold_names (F : AttrAcc V → RAttr → R V (AttrAcc V))
    (H : ∀ acc acc' a, named a = true → Names acc.attrs → F acc a = .ok acc' → Names acc'.attrs) :
    ∀ (as : List RAttr) (acc acc' : AttrAcc V), as.all named = true → Names acc.attrs →
      as.foldlM F acc = .ok acc' → Names acc'.attrs
  | [], acc, acc', _, hn, h => by cases h; exact hn
  | a :: as, acc, acc', ha, hn, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    simp only [List.foldlM_cons] at h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    exact fold_names F H as b acc' ha.2 (H _ _ _ ha.1 hn hb) h

theorem attrsOf_names (C : RCtx V) (spread : Bool) (sc : Scope V) {as : List RAttr} {d : EData V}
    (ha : as.all named = true) (h : attrsOf C spread sc as = .ok d) :
    ((dAttrs d).map Prod.fst).Nodup := by
  simp only [attrsOf] at h
  obtain ⟨acc, hacc, h⟩ := E.bind_ok h
  cases E.pure_ok h
  exact names_dAttrs _ (fold_names _ (fun _ _ _ => attrStep_names C spread sc) as {} acc ha .nil hacc)

theorem srvData_names (S : SCtx V) (ns : Ns) (tag : String) (spread : Bool) (sc : Scope V)
    {as : List RAttr} {d : EData V} (ha : as.all named = true)
    (h : srvData S ns tag spread sc as = .ok d) : ((dAttrs d).map Prod.fst).Nodup := by
  simp only [srvData] at h
  obtain ⟨acc, hacc, h⟩ := E.bind_ok h
  cases E.pure_ok h
  exact names_dAttrs _
    (fold_names _ (fun _ _ _ => srvStep_names S ns tag spread sc) as {} acc ha .nil hacc)

/-! ## The client instantiates an instance of the template -/

section mount
variable (P : Prog) (C : RCtx V) (hP : Neat P)

theorem mapR_of {α : Type} (F : α → R V (Inst V)) (body : List RNode)
    (H : ∀ a b, F a = .ok b → ∃ k c, b = .item k c ∧ OfL P body c) :
    ∀ (l : List α) (r : List (Inst V)), mapR F l = .ok r → OfI P body r
  | [], r, h => by cases h; exact .nil
  | a :: l, r, h => by
    simp only [mapR] at h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    obtain ⟨bs, hbs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    obtain ⟨k, c, rfl, hc⟩ := H a b hb
    exact .cons hc (mapR_of F body H l bs hbs)

variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (HM : ∀ p sc ns is, callM p sc ns = .ok is → neatL ns = true → OfL P ns is)
include HM hP

mutual
theorem mList_of : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V)
    (is : List (Inst V)), mList P C g callM p i sc ns = .ok is → neatL ns = true → OfL P ns is
  | [], _, _, _, is, h, _ => by cases h; exact .nil
  | n :: ns, p, i, sc, is, h, hn => by
    simp only [mList] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [neatL, Bool.and_eq_true] at hn
    exact .cons (mNode_of n (i :: p) sc a ha hn.1.1) (mList_of ns p (i + 1) sc b hb hn.1.2)

theorem mNode_of : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x : Inst V),
    mNode P C g callM p sc n = .ok x → neat n = true → Of P n x
  | .text _, p, sc, x, h, _ => by
    simp only [mNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    cases E.pure_ok h; exact .text
  | .html _, p, sc, x, h, _ => by
    simp only [mNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    cases E.pure_ok h; exact .html
  | .element ns tag as cs, p, sc, x, h, hn => by
    simp only [mNode] at h
    obtain ⟨d, hd, h⟩ := E.bind_ok h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [neat, Bool.and_eq_true] at hn
    exact .element (attrsOf_names C _ _ hn.1 hd) (mList_of cs p 0 s k hk hn.2)
  | .dynamic ns te as cs, p, sc, x, h, hn => by
    simp only [mNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    simp only [neat, Bool.and_eq_true] at hn
    split at h
    · split at h
      · obtain ⟨d, hd, h⟩ := E.bind_ok h
        obtain ⟨s, -, h⟩ := E.bind_ok h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact .dynSome (attrsOf_names C _ _ hn.1 hd) (mList_of cs (0 :: p) 0 s k hk hn.2)
      · cases h
    · cases E.pure_ok h; exact .dynNone
  | .ifb t c a, p, sc, x, h, hn => by
    simp only [mNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    simp only [neat, Bool.and_eq_true] at hn
    split at h
    · obtain ⟨s, -, h⟩ := E.bind_ok h
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact .ifT (mList_of c p 0 s k hk hn.1)
    · obtain ⟨s, -, h⟩ := E.bind_ok h
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact .ifF (mList_of a p 0 s k hk hn.2)
  | .each coll ctx idx key body fb, p, sc, x, h, hn => by
    simp only [mNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    simp only [neat, Bool.and_eq_true] at hn
    split at h
    · cases h
    · split at h
      · obtain ⟨s, -, h⟩ := E.bind_ok h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact .fallback (mList_of fb (0 :: p) 0 s k hk hn.2)
      · obtain ⟨items, hitems, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact .items (mapR_of P _ body (fun a b hb => by
          obtain ⟨s, -, hb⟩ := E.bind_ok hb
          obtain ⟨c, hc, hb⟩ := E.bind_ok hb
          cases E.pure_ok hb
          exact ⟨_, _, rfl, mList_of body _ 0 s c hc hn.1⟩) _ items hitems)
  | .key e body, p, sc, x, h, hn => by
    simp only [mNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    obtain ⟨c, hc, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [neat] at hn
    exact .key (mList_of body p 0 s c hc hn)
  | .await e pend tp tb cp cb hasCatch, p, sc, x, h, hn => by
    simp only [mNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    obtain ⟨st, -, h⟩ := E.bind_ok h
    simp only [neat, Bool.and_eq_true] at hn
    cases st with
    | pending =>
      simp only at h
      obtain ⟨s, -, h⟩ := E.bind_ok h
      obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact .pending (mList_of pend p 0 s c hc hn.1.1)
    | value w =>
      simp only at h
      cases tp <;>
      · obtain ⟨_, -, h⟩ := E.bind_ok h
        obtain ⟨s, -, h⟩ := E.bind_ok h
        obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact .value (mList_of tb p 0 s c hc hn.1.2)
    | rejected w =>
      simp only at h
      split at h
      · cases cp <;>
        · obtain ⟨_, -, h⟩ := E.bind_ok h
          obtain ⟨s, -, h⟩ := E.bind_ok h
          obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact .rejected (mList_of cb p 0 s c hc hn.2)
      · cases h
  | .snippet _ _, p, sc, x, h, _ => by
    simp only [mNode] at h; cases E.pure_ok h; exact .snippet
  | .constTag _ _, p, sc, x, h, _ => by
    simp only [mNode] at h; cases E.pure_ok h; exact .constTag
  | .render f args opt, p, sc, x, h, _ => by
    simp only [mNode] at h
    split at h
    · obtain ⟨_, -, h⟩ := E.bind_ok h
      split at h
      · rename_i d hd
        obtain ⟨s, -, h⟩ := E.bind_ok h
        obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact .call hd (HM _ _ _ c hc (hP.1 _ d hd))
      · cases h
    · split at h
      · rename_i ho
        cases E.pure_ok h
        simp only [Bool.and_eq_true] at ho
        rw [ho.1]; exact .noCall
      · cases h
    · split at h
      · rename_i ho
        cases E.pure_ok h
        rw [ho]; exact .noCall
      · cases h
  | .comp name props snips, p, sc, x, h, _ => by
    simp only [mNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    split at h
    · rename_i d hd
      obtain ⟨s, -, h⟩ := E.bind_ok h
      obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact .comp hd (HM _ _ _ c hc (hP.2 _ d hd))
    · cases h
  | .boundary failed cs, p, sc, x, h, hn => by
    simp only [mNode] at h
    simp only [neat] at hn
    split at h
    · rename_i c hin
      cases E.pure_ok h
      obtain ⟨s, -, hin⟩ := E.bind_ok hin
      exact .boundary (mList_of cs p 0 s c hin hn)
    · split at h
      · split at h
        · rename_i d hd
          obtain ⟨s, -, h⟩ := E.bind_ok h
          obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact .failed hd (HM _ _ _ c hc (hP.1 _ d hd))
        · cases h
      · cases h
    · cases h
end

end mount

/-- What the client instantiates is an instance of the template (sec-instantiatefragment). -/
theorem mount_of (P : Prog) (C : RCtx V) (hP : Neat P) (g : Nat) :
    ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V)),
      mount P C g n p sc ns = .ok is → neatL ns = true → OfL P ns is
  | 0, _, _, _, _, h, _ => by cases h
  | n + 1, p, sc, ns, is, h, hn => by
    simp only [mount] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    exact mList_of P C hP g _ (mount_of P C hP g n) ns p 0 s is h hn

/-! ## The server renders an instance of the template -/

section server
variable (P : Prog) (S : SCtx V) (hP : Neat P) (M : Markers) {L : Type}

include S in
theorem mapR_srv {α : Type} (F : α → R V (List (DNode L))) (body : List RNode)
    (H : ∀ a b, F a = .ok b → ∃ c : List (Inst V), OfL P body c ∧ b = srvOfL M c) :
    ∀ (l : List α) (r : List (List (DNode L))), mapR F l = .ok r →
      ∃ items : List (Inst V), OfI P body items ∧ itemsOut M r = srvItems M items ∧
        items.length = l.length
  | [], r, h => by cases h; exact ⟨[], .nil, rfl, rfl⟩
  | a :: l, r, h => by
    simp only [mapR] at h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    obtain ⟨bs, hbs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    obtain ⟨c, hc, rfl⟩ := H a b hb
    obtain ⟨items, hi, he, hl⟩ := mapR_srv F body H l bs hbs
    exact ⟨.item S.noop c :: items, .cons hc hi, by simp only [itemsOut, he, srvItems, srvOf],
      by simp [hl]⟩

variable (call : Scope V → List RNode → R V (List (DNode L)))
  (HM : ∀ sc ns out, call sc ns = .ok out → neatL ns = true →
    ∃ is : List (Inst V), OfL P ns is ∧ out = srvOfL M is)
include HM hP

mutual
theorem sList_of : ∀ (ns : List RNode) (sc : Scope V) (out : List (DNode L)),
    sList P S M call sc ns = .ok out → neatL ns = true →
    ∃ is : List (Inst V), OfL P ns is ∧ out = srvOfL M is
  | [], _, out, h, _ => by cases h; exact ⟨[], .nil, rfl⟩
  | n :: ns, sc, out, h, hn => by
    simp only [sList] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [neatL, Bool.and_eq_true] at hn
    obtain ⟨x, hx, rfl⟩ := sNode_of n sc a ha hn.1.1
    obtain ⟨xs, hxs, rfl⟩ := sList_of ns sc b hb hn.1.2
    exact ⟨x :: xs, .cons hx hxs, rfl⟩

theorem sNode_of : ∀ (n : RNode) (sc : Scope V) (out : List (DNode L)),
    sNode P S M call sc n = .ok out → neat n = true →
    ∃ x : Inst V, Of P n x ∧ out = srvOf M x
  | .text _, sc, out, h, _ => by
    simp only [sNode] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    cases E.pure_ok h; exact ⟨.text (0, []) s, .text, rfl⟩
  | .html _, sc, out, h, _ => by
    simp only [sNode] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    cases E.pure_ok h; exact ⟨.raw (0, []) v s, .html, rfl⟩
  | .element ns tag as cs, sc, out, h, hn => by
    simp only [sNode] at h
    obtain ⟨d, hd, h⟩ := E.bind_ok h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [neat, Bool.and_eq_true] at hn
    obtain ⟨is, hi, rfl⟩ := sList_of cs s k hk hn.2
    exact ⟨.elem (0, []) ns tag d is, .element (srvData_names S _ _ _ _ hn.1 hd) hi, rfl⟩
  | .dynamic ns te as cs, sc, out, h, hn => by
    simp only [sNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    simp only [neat, Bool.and_eq_true] at hn
    split at h
    · split at h
      · rename_i t _
        obtain ⟨d, hd, h⟩ := E.bind_ok h
        obtain ⟨s, -, h⟩ := E.bind_ok h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨is, hi, rfl⟩ := sList_of cs s k hk hn.2
        exact ⟨.dyn (some t) [.elem (0, []) (creationNs ns t) (normTag (creationNs ns t) t) d is],
          .dynSome (srvData_names S _ _ _ _ hn.1 hd) hi, rfl⟩
      · cases h
    · cases E.pure_ok h; exact ⟨.dyn none [], .dynNone, rfl⟩
  | .ifb t c a, sc, out, h, hn => by
    simp only [sNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    simp only [neat, Bool.and_eq_true] at hn
    split at h
    · obtain ⟨s, -, h⟩ := E.bind_ok h
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨is, hi, rfl⟩ := sList_of c s k hk hn.1
      exact ⟨.ifb true is, .ifT hi, rfl⟩
    · obtain ⟨s, -, h⟩ := E.bind_ok h
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨is, hi, rfl⟩ := sList_of a s k hk hn.2
      exact ⟨.ifb false is, .ifF hi, rfl⟩
  | .each coll ctx idx key body fb, sc, out, h, hn => by
    simp only [sNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    obtain ⟨scs, -, h⟩ := E.bind_ok h
    simp only [neat, Bool.and_eq_true] at hn
    split at h
    · obtain ⟨s, -, h⟩ := E.bind_ok h
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨is, hi, rfl⟩ := sList_of fb s k hk hn.2
      exact ⟨.each [] true is, .fallback hi, rfl⟩
    · obtain ⟨parts, hp, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨items, hi, he, -⟩ := mapR_srv P S M _ body (fun a b hb => by
        obtain ⟨s, -, hb⟩ := E.bind_ok hb
        exact sList_of body s b hb hn.1) _ parts hp
      exact ⟨.each items false [], .items hi, by rw [he]; rfl⟩
  | .key e body, sc, out, h, hn => by
    simp only [sNode] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [neat] at hn
    obtain ⟨is, hi, rfl⟩ := sList_of body s k hk hn
    exact ⟨.key S.noop is, .key hi, rfl⟩
  | .await e pend tp tb cp cb hasCatch, sc, out, h, hn => by
    simp only [sNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    obtain ⟨st, -, h⟩ := E.bind_ok h
    simp only [neat, Bool.and_eq_true] at hn
    cases st with
    | pending =>
      simp only at h
      obtain ⟨s, -, h⟩ := E.bind_ok h
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨is, hi, rfl⟩ := sList_of pend s k hk hn.1.1
      exact ⟨.await 0 is, .pending hi, rfl⟩
    | value w =>
      simp only at h
      cases tp <;>
      · obtain ⟨_, -, h⟩ := E.bind_ok h
        obtain ⟨s, -, h⟩ := E.bind_ok h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨is, hi, rfl⟩ := sList_of tb s k hk hn.1.2
        exact ⟨.await 1 is, .value hi, rfl⟩
    | rejected w =>
      simp only at h
      split at h
      · cases cp <;>
        · obtain ⟨_, -, h⟩ := E.bind_ok h
          obtain ⟨s, -, h⟩ := E.bind_ok h
          obtain ⟨k, hk, h⟩ := E.bind_ok h
          cases E.pure_ok h
          obtain ⟨is, hi, rfl⟩ := sList_of cb s k hk hn.2
          exact ⟨.await 2 is, .rejected hi, rfl⟩
      · cases h
  | .snippet _ _, sc, out, h, _ => by
    simp only [sNode] at h; cases E.pure_ok h; exact ⟨.none, .snippet, rfl⟩
  | .constTag _ _, sc, out, h, _ => by
    simp only [sNode] at h; cases E.pure_ok h; exact ⟨.none, .constTag, rfl⟩
  | .render f args opt, sc, out, h, _ => by
    simp only [sNode] at h
    split at h
    · rename_i sid clo _
      obtain ⟨_, -, h⟩ := E.bind_ok h
      split at h
      · rename_i d hd
        obtain ⟨s, -, h⟩ := E.bind_ok h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨is, hi, rfl⟩ := HM _ _ k hk (hP.1 _ d hd)
        exact ⟨.call sid is, .call hd hi, rfl⟩
      · cases h
    · split at h
      · rename_i ho
        cases E.pure_ok h
        simp only [Bool.and_eq_true] at ho
        rw [ho.1]; exact ⟨.none, .noCall, rfl⟩
      · cases h
    · split at h
      · rename_i ho
        cases E.pure_ok h
        rw [ho]; exact ⟨.none, .noCall, rfl⟩
      · cases h
  | .comp name props snips, sc, out, h, _ => by
    simp only [sNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    split at h
    · rename_i d hd
      obtain ⟨s, -, h⟩ := E.bind_ok h
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨is, hi, rfl⟩ := HM _ _ k hk (hP.2 _ d hd)
      exact ⟨.comp is, .comp hd hi, rfl⟩
    · cases h
  | .boundary failed cs, sc, out, h, hn => by
    simp only [sNode] at h
    simp only [neat] at hn
    split at h
    · rename_i c hin
      cases E.pure_ok h
      obtain ⟨s, -, hin⟩ := E.bind_ok hin
      obtain ⟨is, hi, rfl⟩ := sList_of cs s c hin hn
      exact ⟨.boundary none is, .boundary hi, rfl⟩
    · rename_i e _
      split at h
      · split at h
        · rename_i d hd
          obtain ⟨_, -, h⟩ := E.bind_ok h
          obtain ⟨s, -, h⟩ := E.bind_ok h
          obtain ⟨k, hk, h⟩ := E.bind_ok h
          cases E.pure_ok h
          obtain ⟨is, hi, rfl⟩ := HM _ _ k hk (hP.1 _ d hd)
          exact ⟨.boundary (some e) is, .failed hd hi, rfl⟩
        · cases h
      · cases h
    · cases h
end

end server

/-- What the server renders is the server output of an instance of the template
    (sec-ssr-construct-output). -/
theorem sRender_of (P : Prog) (S : SCtx V) (hP : Neat P) (M : Markers) {L : Type} :
    ∀ (n : Nat) (sc : Scope V) (ns : List RNode) (out : List (DNode L)),
      sRender P S M n sc ns = .ok out → neatL ns = true →
      ∃ is : List (Inst V), OfL P ns is ∧ out = srvOfL M is
  | 0, _, _, _, h, _ => by cases h
  | n + 1, sc, ns, out, h, hn => by
    simp only [sRender] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    exact sList_of P S hP M _ (sRender_of P S hP M n) ns s out h hn

/-! ## What follows from the shape -/

/-- The content of a `svelte:element` that shows an element is an instance of that element. -/
theorem dyn_content {P : Prog} {ns : Ns} {te : Js} {as : List RAttr} {cs : List RNode} {t : String}
    {c : List (Inst V)} (h : Of P (.dynamic ns te as cs) (.dyn (some t) c)) :
    OfL P [.element (creationNs ns t) (normTag (creationNs ns t) t) as cs] c := by
  cases h with
  | dynSome hd hk => exact .cons (.element hd hk) .nil

theorem dyn_empty {P : Prog} {ns : Ns} {te : Js} {as : List RAttr} {cs : List RNode}
    {c : List (Inst V)} (h : Of P (.dynamic ns te as cs) (.dyn none c)) : c = [] := by
  cases h; rfl

section shape
variable (P : Prog)

mutual
theorem of_eok : ∀ (x : Inst V) (n : RNode), Of P n x → Inst.eok x = true
  | .text _ _, _, _ => rfl
  | .raw _ _ _, _, _ => rfl
  | .elem _ _ _ _ cs, _, h => by cases h with | element _ h => exact ofL_eok cs _ h
  | .none, _, _ => rfl
  | .ifb _ c, _, h => by cases h with
    | ifT h => exact ofL_eok c _ h
    | ifF h => exact ofL_eok c _ h
  | .each items _ fb, _, h => by cases h with
    | items h => simp [Inst.eok, Inst.eokL, ofI_eok items _ h]
    | fallback h => simp [Inst.eok, Inst.eokL, ofL_eok fb _ h]
  | .item _ c, _, h => by cases h
  | .key _ c, _, h => by cases h with | key h => exact ofL_eok c _ h
  | .await _ c, _, h => by cases h with
    | pending h => exact ofL_eok c _ h
    | value h => exact ofL_eok c _ h
    | rejected h => exact ofL_eok c _ h
  | .call _ c, _, h => by cases h with | call _ h => exact ofL_eok c _ h
  | .comp c, _, h => by cases h with | comp _ h => exact ofL_eok c _ h
  | .dyn t c, n, h => by
    have : ∃ ns, OfL P ns c := by
      cases n <;> try (cases h; done)
      cases t with
      | none => exact ⟨[], dyn_empty h ▸ .nil⟩
      | some t => exact ⟨_, dyn_content h⟩
    obtain ⟨ns, h⟩ := this
    exact ofL_eok c ns h
  | .boundary _ c, _, h => by cases h with
    | boundary h => exact ofL_eok c _ h
    | failed _ h => exact ofL_eok c _ h

theorem ofL_eok : ∀ (xs : List (Inst V)) (ns : List RNode), OfL P ns xs → Inst.eokL xs = true
  | [], _, _ => rfl
  | x :: xs, _, h => by cases h with
    | cons h1 h2 => simp [Inst.eokL, of_eok x _ h1, ofL_eok xs _ h2]

theorem ofI_eok : ∀ (xs : List (Inst V)) (body : List RNode), OfI P body xs → Inst.eokL xs = true
  | [], _, _ => rfl
  | .item _ c :: xs, _, h => by cases h with
    | cons h1 h2 => simp [Inst.eokL, Inst.eok, ofL_eok c _ h1, ofI_eok xs _ h2]
end

mutual
theorem of_tidy : ∀ (x : Inst V) (n : RNode), Of P n x → Tidy x
  | .text _ _, _, _ => trivial
  | .raw _ _ _, _, _ => trivial
  | .elem _ _ _ _ cs, _, h => by cases h with | element hd h => exact ⟨hd, ofL_tidy cs _ h⟩
  | .none, _, _ => trivial
  | .ifb _ c, _, h => by cases h with
    | ifT h => exact ofL_tidy c _ h
    | ifF h => exact ofL_tidy c _ h
  | .each items _ fb, _, h => by cases h with
    | items h => exact ⟨ofI_tidy items _ h, trivial⟩
    | fallback h => exact ⟨trivial, ofL_tidy fb _ h⟩
  | .item _ c, _, h => by cases h
  | .key _ c, _, h => by cases h with | key h => exact ofL_tidy c _ h
  | .await _ c, _, h => by cases h with
    | pending h => exact ofL_tidy c _ h
    | value h => exact ofL_tidy c _ h
    | rejected h => exact ofL_tidy c _ h
  | .call _ c, _, h => by cases h with | call _ h => exact ofL_tidy c _ h
  | .comp c, _, h => by cases h with | comp _ h => exact ofL_tidy c _ h
  | .dyn t c, n, h => by
    have : ∃ ns, OfL P ns c := by
      cases n <;> try (cases h; done)
      cases t with
      | none => exact ⟨[], dyn_empty h ▸ .nil⟩
      | some t => exact ⟨_, dyn_content h⟩
    obtain ⟨ns, h⟩ := this
    exact ofL_tidy c ns h
  | .boundary _ c, _, h => by cases h with
    | boundary h => exact ofL_tidy c _ h
    | failed _ h => exact ofL_tidy c _ h

theorem ofL_tidy : ∀ (xs : List (Inst V)) (ns : List RNode), OfL P ns xs → TidyL xs
  | [], _, _ => trivial
  | x :: xs, _, h => by cases h with
    | cons h1 h2 => exact ⟨of_tidy x _ h1, ofL_tidy xs _ h2⟩

theorem ofI_tidy : ∀ (xs : List (Inst V)) (body : List RNode), OfI P body xs → TidyL xs
  | [], _, _ => trivial
  | .item _ c :: xs, _, h => by cases h with
    | cons h1 h2 => exact ⟨ofL_tidy c _ h1, ofI_tidy xs _ h2⟩
end

/-! ### Text runs that no text follows -/

variable (M : Markers)

theorem head_blk1 {L : Type} (b : Branch) (c rest : List (DNode L)) :
    headIsText (dStripL (blk1 M b c) ++ rest) = false := by
  rw [dStripL_blk1]; rfl

theorem head_rootOut {L : Type} (b : Branch) (c rest : List (DNode L)) :
    headIsText (dStripL (rootOut M b c) ++ rest) = false := by
  rw [dStripL_rootOut]; rfl

/-- The server output of an instance of a fragment that cannot start with a text does not. -/
theorem ofL_head : ∀ (xs : List (Inst V)) (ns : List RNode), OfL P ns xs → textFirst ns = false →
    headIsText (dStripL (srvOfL M xs : List (DNode (Lis V)))) = false
  | [], _, _, _ => rfl
  | x :: xs, _, h, ht => by
    cases h with
    | cons h1 h2 =>
      simp only [srvOfL, dStripL_append]
      cases h1 with
      | text => simp [textFirst] at ht
      | html => exact head_blk1 M _ _ _
      | element hd hk =>
        rename_i ns tag as cs i d k
        simp only [textFirst] at ht
        by_cases hs : isSpecialTag tag = true
        · simp only [srvOf, dStripL, dStrip, dSpecial_toList, hs, ite_true, List.nil_append]
          exact ofL_head xs _ h2 (by simpa [hs] using ht)
        · simp [srvOf, dStripL, dStrip, dSpecial_toList, hs, headIsText, DNode.isText]
      | dynSome => exact head_blk1 M _ _ _
      | dynNone => exact head_blk1 M _ _ _
      | ifT => exact head_blk1 M _ _ _
      | ifF => exact head_blk1 M _ _ _
      | items => exact head_rootOut M _ _ _
      | fallback => exact head_blk1 M _ _ _
      | key => exact head_blk1 M _ _ _
      | pending => exact head_blk1 M _ _ _
      | value => exact head_blk1 M _ _ _
      | rejected => exact head_blk1 M _ _ _
      | snippet => exact ofL_head xs _ h2 (by simpa [textFirst] using ht)
      | constTag => exact ofL_head xs _ h2 (by simpa [textFirst] using ht)
      | call => exact head_blk1 M _ _ _
      | noCall => exact ofL_head xs _ h2 (by simpa [textFirst] using ht)
      | comp => exact head_blk1 M _ _ _
      | boundary => exact head_blk1 M _ _ _
      | failed => exact head_blk1 M _ _ _

variable (hP : Neat P)
include hP

mutual
theorem of_tsep : ∀ (x : Inst V) (n : RNode), Of P n x → neat n = true → Inst.tsep M x = true
  | .text _ _, _, _, _ => rfl
  | .raw _ _ _, _, _, _ => rfl
  | .elem _ _ _ _ cs, _, h, hn => by cases h with
    | element _ h =>
      simp only [neat, Bool.and_eq_true] at hn
      exact ofL_tsep cs _ h hn.2
  | .none, _, _, _ => rfl
  | .ifb _ c, _, h, hn => by cases h with
    | ifT h => simp only [neat, Bool.and_eq_true] at hn; exact ofL_tsep c _ h hn.1
    | ifF h => simp only [neat, Bool.and_eq_true] at hn; exact ofL_tsep c _ h hn.2
  | .each items _ fb, _, h, hn => by cases h with
    | items h =>
      simp only [neat, Bool.and_eq_true] at hn
      simp [Inst.tsep, Inst.tsepL, ofI_tsep items _ h hn.1]
    | fallback h =>
      simp only [neat, Bool.and_eq_true] at hn
      simp [Inst.tsep, Inst.tsepI, ofL_tsep fb _ h hn.2]
  | .item _ c, _, h, _ => by cases h
  | .key _ c, _, h, hn => by cases h with
    | key h => simp only [neat] at hn; exact ofL_tsep c _ h hn
  | .await _ c, _, h, hn => by cases h with
    | pending h => simp only [neat, Bool.and_eq_true] at hn; exact ofL_tsep c _ h hn.1.1
    | value h => simp only [neat, Bool.and_eq_true] at hn; exact ofL_tsep c _ h hn.1.2
    | rejected h => simp only [neat, Bool.and_eq_true] at hn; exact ofL_tsep c _ h hn.2
  | .call _ c, _, h, _ => by cases h with
    | call hd h => exact ofL_tsep c _ h (hP.1 _ _ hd)
  | .comp c, _, h, _ => by cases h with
    | comp hd h => exact ofL_tsep c _ h (hP.2 _ _ hd)
  | .dyn t c, n, h, hn => by
    have : ∃ ns, OfL P ns c ∧ neatL ns = true := by
      cases n <;> try (cases h; done)
      cases t with
      | none => exact ⟨[], dyn_empty h ▸ .nil, rfl⟩
      | some t => exact ⟨_, dyn_content h, by simpa [neat, neatL] using hn⟩
    obtain ⟨ns, h, hn⟩ := this
    exact ofL_tsep c ns h hn
  | .boundary _ c, _, h, hn => by cases h with
    | boundary h => simp only [neat] at hn; exact ofL_tsep c _ h hn
    | failed hd h => exact ofL_tsep c _ h (hP.1 _ _ hd)

theorem ofL_tsep : ∀ (xs : List (Inst V)) (ns : List RNode), OfL P ns xs → neatL ns = true →
    Inst.tsepL M xs = true
  | [], _, _, _ => rfl
  | x :: xs, _, h, hn => by cases h with
    | cons h1 h2 =>
      simp only [neatL, Bool.and_eq_true] at hn
      simp only [Inst.tsepL, of_tsep x _ h1 hn.1.1, ofL_tsep xs _ h2 hn.1.2, Bool.true_and,
        Bool.or_eq_true, Bool.not_eq_true']
      cases h1 with
      | text => exact Or.inr (ofL_head P M xs _ h2 (by simpa using hn.2))
      | _ => exact Or.inl rfl

theorem ofI_tsep : ∀ (xs : List (Inst V)) (body : List RNode), OfI P body xs → neatL body = true →
    Inst.tsepI M xs = true
  | [], _, _, _ => rfl
  | .item _ c :: xs, _, h, hn => by cases h with
    | cons h1 h2 => simp [Inst.tsepI, Inst.tsep, ofL_tsep c _ h1 hn, ofI_tsep xs _ h2 hn]
end

end shape

/-! ### Two instances of one template -/

mutual
/-- At the places that both instances show, a render tag shows the same snippet, or none, and
    `svelte:element` an element with the same tag. When they do not, the server output is not that of
    the client's template, and what hydration does is a mismatch (sec-hydration-mismatch) or
    implementation-defined (sec-hydration-repairs). -/
def Agrees : Inst V → Inst V → Prop
  | .elem _ _ _ _ cs, .elem _ _ _ _ cs' => AgreesL cs cs'
  | .ifb t c, .ifb t' c' => t = t' → AgreesL c c'
  | .each xs on fb, .each ys on' fb' => (on = true → on' = true → AgreesL fb fb') ∧ AgreesL xs ys
  | .item _ c, .item _ c' => AgreesL c c'
  | .key _ c, .key _ c' => AgreesL c c'
  | .await b c, .await b' c' => b = b' → AgreesL c c'
  | .call s c, .call s' c' => s = s' ∧ AgreesL c c'
  | .call _ _, .none => False
  | .none, .call _ _ => False
  | .comp c, .comp c' => AgreesL c c'
  | .dyn t c, .dyn t' c' => t.isSome = t'.isSome → t = t' ∧ AgreesL c c'
  | .boundary f c, .boundary f' c' => f.isSome = f'.isSome → AgreesL c c'
  | _, _ => True
/-- `Agrees` for the positions that both lists have. -/
def AgreesL : List (Inst V) → List (Inst V) → Prop
  | x :: xs, y :: ys => Agrees x y ∧ AgreesL xs ys
  | _, _ => True
end

section two
variable (P : Prog)

mutual
/-- Two instances of one node that agree are twins. -/
theorem of_twin : ∀ (x y : Inst V) (n : RNode), Of P n x → Of P n y → Agrees x y → Twin x y
  | .text _ _, y, _, h, h', _ => by cases h; cases h'; trivial
  | .raw _ _ _, y, _, h, h', _ => by cases h; cases h'; trivial
  | .elem _ _ _ _ cs, y, _, h, h', ha => by
    cases h with
    | element _ h => cases h' with
      | element _ h' => exact ⟨rfl, rfl, ofL_twin cs _ _ h h' ha⟩
  | .none, y, _, h, h', ha => by
    cases h <;> cases h' <;> first | trivial | exact ha
  | .ifb _ c, y, _, h, h', ha => by
    cases h with
    | ifT h => cases h' with
      | ifT h' => exact fun e => ofL_twin c _ _ h h' (ha e)
      | ifF h' => exact fun e => by cases e
    | ifF h => cases h' with
      | ifT h' => exact fun e => by cases e
      | ifF h' => exact fun e => ofL_twin c _ _ h h' (ha e)
  | .each items _ fb, y, _, h, h', ha => by
    cases h with
    | items h => cases h' with
      | items h' => exact ⟨fun e => by (cases e), ofI_twin items _ _ h h' ha.2⟩
      | fallback h' => exact ⟨fun e => by (cases e), by cases items <;> trivial⟩
    | fallback h => cases h' with
      | items h' => exact ⟨fun _ e => by (cases e), trivial⟩
      | fallback h' => exact ⟨fun _ _ => ofL_twin fb _ _ h h' (ha.1 rfl rfl), trivial⟩
  | .item _ c, y, _, h, _, _ => by cases h
  | .key _ c, y, _, h, h', ha => by
    cases h with
    | key h => cases h' with
      | key h' => exact ofL_twin c _ _ h h' ha
  | .await _ c, y, _, h, h', ha => by
    cases h with
    | pending h => cases h' with
      | pending h' => exact fun _ => ofL_twin c _ _ h h' (ha rfl)
      | value h' => exact fun e => by cases e
      | rejected h' => exact fun e => by cases e
    | value h => cases h' with
      | pending h' => exact fun e => by cases e
      | value h' => exact fun _ => ofL_twin c _ _ h h' (ha rfl)
      | rejected h' => exact fun e => by cases e
    | rejected h => cases h' with
      | pending h' => exact fun e => by cases e
      | value h' => exact fun e => by cases e
      | rejected h' => exact fun _ => ofL_twin c _ _ h h' (ha rfl)
  | .call _ c, y, _, h, h', ha => by
    cases h with
    | call hd h => cases h' with
      | call hd' h' =>
        obtain ⟨rfl, ha⟩ := ha
        rw [hd] at hd'; cases hd'
        exact ofL_twin c _ _ h h' ha
      | noCall => exact ha
  | .comp c, y, _, h, h', ha => by
    cases h with
    | comp hd h => cases h' with
      | comp hd' h' =>
        rw [hd] at hd'; cases hd'
        exact ofL_twin c _ _ h h' ha
  | .dyn t c, y, n, h, h', ha => by
    cases n <;> try (cases h; done)
    cases y <;> try (cases h'; done)
    rename_i t' c'
    intro e
    obtain ⟨rfl, ha'⟩ := ha e
    cases t with
    | none => rw [dyn_empty h, dyn_empty h']; trivial
    | some t => exact ofL_twin c _ _ (dyn_content h) (dyn_content h') ha'
  | .boundary _ c, y, _, h, h', ha => by
    cases h with
    | boundary h => cases h' with
      | boundary h' => exact fun e => ofL_twin c _ _ h h' (ha e)
      | failed _ h' => exact fun e => by cases e
    | failed hd h => cases h' with
      | boundary h' => exact fun e => by cases e
      | failed hd' h' =>
        rw [hd] at hd'; cases hd'
        exact fun e => ofL_twin c _ _ h h' (ha e)

theorem ofL_twin : ∀ (xs ys : List (Inst V)) (ns : List RNode), OfL P ns xs → OfL P ns ys →
    AgreesL xs ys → TwinL xs ys
  | [], ys, _, h, h', _ => by cases h; cases h'; trivial
  | x :: xs, ys, _, h, h', ha => by
    cases h with
    | cons h1 h2 => cases h' with
      | cons h1' h2' => exact ⟨of_twin x _ _ h1 h1' ha.1, ofL_twin xs _ _ h2 h2' ha.2⟩

theorem ofI_twin : ∀ (xs ys : List (Inst V)) (body : List RNode), OfI P body xs → OfI P body ys →
    AgreesL xs ys → TwinI xs ys
  | [], ys, _, _, _, _ => trivial
  | .item _ c :: xs, ys, _, h, h', ha => by
    cases h with
    | cons h1 h2 => cases h' with
      | nil => trivial
      | cons h1' h2' => exact ⟨ofL_twin c _ _ h1 h1' ha.1, ofI_twin xs _ _ h2 h2' ha.2⟩
end

end two

/-! ### Templates whose shape depends on branches and lists only -/

mutual
/-- A node without render tags and without `svelte:element`, at any depth. -/
def still : RNode → Bool
  | .element _ _ _ cs => stillL cs
  | .dynamic _ _ _ _ => false
  | .render _ _ _ => false
  | .ifb _ c a => stillL c && stillL a
  | .each _ _ _ _ b f => stillL b && stillL f
  | .key _ b => stillL b
  | .await _ p _ t _ c _ => stillL p && stillL t && stillL c
  | .boundary _ cs => stillL cs
  | _ => true
/-- `still` for a fragment. -/
def stillL : List RNode → Bool
  | [] => true
  | n :: ns => still n && stillL ns
end

/-- Every snippet and component of the program is `stillL`. -/
def Still (P : Prog) : Prop :=
  (∀ sid d, P.snip sid = some d → stillL d.body = true) ∧
    ∀ name d, P.comp name = some d → stillL d.body = true

section still
variable (P : Prog) (hP : Still P)
include hP

mutual
/-- Two instances of a node without render tags and `svelte:element` agree. -/
theorem of_agrees : ∀ (x y : Inst V) (n : RNode), Of P n x → Of P n y → still n = true → Agrees x y
  | .text _ _, y, _, h, h', _ => by cases h; cases h'; trivial
  | .raw _ _ _, y, _, h, h', _ => by cases h; cases h'; trivial
  | .elem _ _ _ _ cs, y, _, h, h', hn => by
    cases h with
    | element _ h => cases h' with
      | element _ h' => simp only [still] at hn; exact ofL_agrees cs _ _ h h' hn
  | .none, y, _, h, h', hn => by
    cases h <;> cases h' <;> first | trivial | simp [still] at hn
  | .ifb _ c, y, _, h, h', hn => by
    cases h with
    | ifT h => cases h' with
      | ifT h' =>
        simp only [still, Bool.and_eq_true] at hn
        exact fun _ => ofL_agrees c _ _ h h' hn.1
      | ifF h' => exact fun e => by cases e
    | ifF h => cases h' with
      | ifT h' => exact fun e => by cases e
      | ifF h' =>
        simp only [still, Bool.and_eq_true] at hn
        exact fun _ => ofL_agrees c _ _ h h' hn.2
  | .each items _ fb, y, _, h, h', hn => by
    cases h with
    | items h => cases h' with
      | items h' =>
        simp only [still, Bool.and_eq_true] at hn
        exact ⟨fun e => by (cases e), ofI_agrees items _ _ h h' hn.1⟩
      | fallback h' => exact ⟨fun e => by (cases e), by cases items <;> trivial⟩
    | fallback h => cases h' with
      | items h' => exact ⟨fun _ e => by (cases e), trivial⟩
      | fallback h' =>
        simp only [still, Bool.and_eq_true] at hn
        exact ⟨fun _ _ => ofL_agrees fb _ _ h h' hn.2, trivial⟩
  | .item _ c, y, _, h, _, _ => by cases h
  | .key _ c, y, _, h, h', hn => by
    cases h with
    | key h => cases h' with
      | key h' => simp only [still] at hn; exact ofL_agrees c _ _ h h' hn
  | .await _ c, y, _, h, h', hn => by
    cases h with
    | pending h => cases h' with
      | pending h' =>
        simp only [still, Bool.and_eq_true] at hn
        exact fun _ => ofL_agrees c _ _ h h' hn.1.1
      | value h' => exact fun e => by cases e
      | rejected h' => exact fun e => by cases e
    | value h => cases h' with
      | pending h' => exact fun e => by cases e
      | value h' =>
        simp only [still, Bool.and_eq_true] at hn
        exact fun _ => ofL_agrees c _ _ h h' hn.1.2
      | rejected h' => exact fun e => by cases e
    | rejected h => cases h' with
      | pending h' => exact fun e => by cases e
      | value h' => exact fun e => by cases e
      | rejected h' =>
        simp only [still, Bool.and_eq_true] at hn
        exact fun _ => ofL_agrees c _ _ h h' hn.2
  | .call _ c, y, _, h, _, hn => by cases h with | call => simp [still] at hn
  | .comp c, y, _, h, h', hn => by
    cases h with
    | comp hd h => cases h' with
      | comp hd' h' =>
        rw [hd] at hd'; cases hd'
        exact ofL_agrees c _ _ h h' (hP.2 _ _ hd)
  | .dyn t c, y, n, h, _, hn => by
    cases n <;> try (cases h; done)
    simp [still] at hn
  | .boundary _ c, y, _, h, h', hn => by
    cases h with
    | boundary h => cases h' with
      | boundary h' => simp only [still] at hn; exact fun _ => ofL_agrees c _ _ h h' hn
      | failed _ h' => exact fun e => by cases e
    | failed hd h => cases h' with
      | boundary h' => exact fun e => by cases e
      | failed hd' h' =>
        rw [hd] at hd'; cases hd'
        exact fun _ => ofL_agrees c _ _ h h' (hP.1 _ _ hd)

theorem ofL_agrees : ∀ (xs ys : List (Inst V)) (ns : List RNode), OfL P ns xs → OfL P ns ys →
    stillL ns = true → AgreesL xs ys
  | [], ys, _, h, h', _ => by cases h; cases h'; trivial
  | x :: xs, ys, _, h, h', hn => by
    cases h with
    | cons h1 h2 => cases h' with
      | cons h1' h2' =>
        simp only [stillL, Bool.and_eq_true] at hn
        exact ⟨of_agrees x _ _ h1 h1' hn.1, ofL_agrees xs _ _ h2 h2' hn.2⟩

theorem ofI_agrees : ∀ (xs ys : List (Inst V)) (body : List RNode), OfI P body xs → OfI P body ys →
    stillL body = true → AgreesL xs ys
  | [], ys, _, _, _, _ => trivial
  | .item _ c :: xs, ys, _, h, h', hn => by
    cases h with
    | cons h1 h2 => cases h' with
      | nil => trivial
      | cons h1' h2' => exact ⟨ofL_agrees c _ _ h1 h1' hn, ofI_agrees xs _ _ h2 h2' hn⟩
end

end still

/-! ## Hydration of the server output of other values -/

section main
variable (P : Prog) (S S' : SCtx V) (M : Markers) (hM : M.OK) (hP : Neat P) (g n n' : Nat)
include hM hP

/-- **An each block hydrates over any number of server items** (each.hydrate.count): the client
    instantiates an each block with the items `xs` (`S`, `sc`), and the server rendered the same block
    with its own values (`S'`, `sc'`), so with any list and with any texts, attributes and branches in
    the items, also the common ones. Then hydration of the block does not fail; it takes the whole
    server output of the block, and its nodes, without markers, are the client's DOM of the items
    `xs`, in list order, up to what hydration keeps (`Like`; the texts are equal,
    `Like.texts_eq`). The last hypothesis is on the render tags and `svelte:element`s in the items, for
    every instance whose server output it is; `each_hydrate_count` is for items without them. -/
theorem each_hydrate_count_agrees (p : List Nat) (sc sc' : Scope V) (coll : Js) (ctx : Option Js)
    (idx : Option String) (key : Option Js) (body fb : List RNode) (xs : List (Inst V))
    (out rest : List (DNode (Lis V)))
    (hn : neat (.each coll ctx idx key body fb) = true)
    (hx : mNode P S.srv g (mount P S.srv g n) p sc (.each coll ctx idx key body fb) =
      .ok (.each xs false []))
    (hs : sNode P S' M (sRender P S' M n') sc' (.each coll ctx idx key body fb) = .ok out)
    (ha : ∀ y : Inst V, Of P (.each coll ctx idx key body fb) y → out = srvOf M y →
      Agrees (.each xs false []) y) :
    ∃ o log, claimNode M (.each xs false []) (dStripL out ++ rest) = .ok (o, rest, log) ∧
      Like (stripList o) (dStripL (domOfL (Inst.viewL xs))) := by
  have h := mNode_of P S.srv hP g _ (mount_of P S.srv hP g n) _ p sc _ hx hn
  obtain ⟨y, h', rfl⟩ := sNode_of P S' hP M _ (sRender_of P S' hP M n') _ sc' out hs hn
  obtain ⟨o, log, h1, h2⟩ := claimNode_twin M hM _ y rest (of_twin P _ y _ h h' (ha y h' rfl))
    (of_eok P _ _ h) (of_eok P y _ h') (of_tidy P _ _ h) (of_tidy P y _ h')
    (of_tsep P M hP y _ h' hn) (fun hy => by cases h' <;> cases hy)
  exact ⟨o, log, h1, by simpa [Inst.view, Inst.viewL] using h2⟩

/-- **An each block hydrates over any number of server items** (each.hydrate.count), for items without
    render tags and `svelte:element`, in the block and in the components: see
    `each_hydrate_count_agrees`; there is no condition on the values. -/
theorem each_hydrate_count (hS : Still P) (p : List Nat) (sc sc' : Scope V) (coll : Js)
    (ctx : Option Js) (idx : Option String) (key : Option Js) (body fb : List RNode)
    (xs : List (Inst V)) (out rest : List (DNode (Lis V)))
    (hn : neat (.each coll ctx idx key body fb) = true)
    (hb : still (.each coll ctx idx key body fb) = true)
    (hx : mNode P S.srv g (mount P S.srv g n) p sc (.each coll ctx idx key body fb) =
      .ok (.each xs false []))
    (hs : sNode P S' M (sRender P S' M n') sc' (.each coll ctx idx key body fb) = .ok out) :
    ∃ o log, claimNode M (.each xs false []) (dStripL out ++ rest) = .ok (o, rest, log) ∧
      Like (stripList o) (dStripL (domOfL (Inst.viewL xs))) :=
  each_hydrate_count_agrees P S S' M hM hP g n n' p sc sc' coll ctx idx key body fb xs out rest hn hx hs
    fun y h' _ => of_agrees P hS _ y _
      (mNode_of P S.srv hP g _ (mount_of P S.srv hP g n) _ p sc _ hx hn) h' hb

/-- **`hydrate` over the server output of other values** (each.hydrate.count, in a whole component):
    when the client instantiates a component without `svelte:head`, render tags and `svelte:element`,
    and the server rendered it with its own values, `hydrate` does not throw and does not recover, and
    the target has the client's DOM (`Like`) between the nodes that were around the server output;
    each blocks at any depth, with any numbers of items on the two sides, included. -/
theorem hydrate_other_values (hS : Still P) (sc sc' : Scope V) (ns : List RNode)
    (xs : List (Inst V)) (body head before after headNodes : List (DNode (Lis V))) (recover : Bool)
    (hn : neatL ns = true) (hb : stillL ns = true) (hh : Inst.headsL xs = [])
    (hx : mount P S.srv g n [] sc ns = .ok xs)
    (hs : ssrTree P S' M n' sc' ns = .ok (body, head)) (hf : findStart M before = none) :
    ∃ b log, hydrate P S M g n sc ns (before ++ body ++ after) headNodes recover =
        .hydrated xs b headNodes log ∧
      Like (stripList b) (stripList before ++ dStripL (domOfL (Inst.viewL xs)) ++ stripList after) := by
  have h := mount_of P S.srv hP g n [] sc ns xs hx hn
  simp only [ssrTree] at hs
  obtain ⟨out, ho, hs⟩ := E.bind_ok hs
  cases E.pure_ok hs
  obtain ⟨ys, h', rfl⟩ := sRender_of P S' hP M n' sc' ns out ho hn
  obtain ⟨kids, log, h1, h2⟩ := claimList_twin M hM xs ys (.comment M.close :: after)
    (ofL_twin P xs ys ns h h' (ofL_agrees P hS xs ys ns h h' hb))
    (ofL_eok P xs _ h) (ofL_eok P ys _ h') (ofL_tidy P xs _ h) (ofL_tidy P ys _ h')
    (ofL_tsep P M hP ys _ h' hn) rfl
  have et : before ++ rootOut M .root (dStripL (srvOfL M ys)) ++ after =
      before ++ .comment (M.opening .root) :: (dStripL (srvOfL M ys) ++ .comment M.close :: after) := by
    simp [rootOut]
  refine ⟨before ++ .comment (M.opening .root) :: kids ++ .comment M.close :: after, log ++ [], ?_, ?_⟩
  · rw [et]
    simp only [hydrate, findStart_append M _ before hf, hx, h1, hh, claimHeads, ite_true,
      List.append_nil]
  · have e : stripList (before ++ .comment (M.opening .root) :: kids ++ .comment M.close :: after) =
        stripList before ++ stripList kids ++ stripList after := by
      simp [stripList_append, stripList, stripNode]
    rw [e]
    exact ((Like.refl _).append h2).append (Like.refl _)

end main

end SvelteSSR.Pkg09ControlFlow08
