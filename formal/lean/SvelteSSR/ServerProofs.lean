/-
  Annex D.7 (SvelteSSR): the server output is the client's DOM (sec-annex-d-ssr-theorems).

  * `srvData_eq`: for admissible attributes, the attributes, classes and styles of an element in
    the server output are those that the client applies (SerializeAttribute agrees with
    ApplyAttribute).
  * `sList_mount`, `sRender_mount`: when the client instantiates a fragment in the server's
    context (`mount` with `SCtx.srv`), the server renders it, and its output is `srvOfL` of the
    instance, for every admissible fragment and every instance in which no boundary shows its
    `failed` snippet.
  * `srvOf_norm`: without markers and empty text nodes, `srvOfL` of an instance is the DOM of the
    instance (`domOfL` of its view).
-/
import SvelteSSR.Server

namespace SvelteSSR

open SvelteCore SvelteRender

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Attributes -/

theorem bind_ok_eq {ε α β : Type} {x : Except ε α} {a : α} (hx : x = .ok a) (f : α → Except ε β) :
    (x >>= f) = f a := by
  rw [hx]; rfl

/-- The accumulated state of the attributes of an element, without its listeners (sec-annex-d-ssr-render). -/
def noL (acc : AttrAcc V) : AttrAcc V := { acc with listeners := [] }

section attrs
variable (S : SCtx V) (hL : S.Lawful)
include hL

theorem serializeAttr_plain {name : String} {w : V} {o : Option String}
    (hh : name ≠ "hidden") (ht : name ≠ "translate") (hbd : name.startsWith "bind:" = false)
    (h : attrStringV S.srv name w = .ok o) : serializeAttr S false name w = .ok o := by
  have hh' : (name == "hidden") = false := by simpa using hh
  have ht' : (name == "translate") = false := by simpa using ht
  unfold attrStringV at h
  simp only [hbd, Bool.false_eq_true, ite_false] at h
  simp only [serializeAttr, hh', ht', Bool.false_and, Bool.false_or, Bool.false_eq_true,
    ite_false]
  cases hn : S.nullish w
  · have hn' : S.srv.nullish w = false := hn
    simp only [hn', Bool.false_eq_true, ite_false] at h
    simp only [ite_false, Bool.false_eq_true]
    cases hs : S.string? w with
    | some s =>
      have hs' : S.srv.string? w = some s := hs
      simp only [hs'] at h
      cases E.pure_ok h
      rw [hL.text_string w s hs]
      rfl
    | none =>
      have hs' : S.srv.string? w = none := hs
      simp only [hs'] at h
      cases hp : plainAttrName name
      · simp only [hp, Bool.false_eq_true, ite_false] at h
        cases h
      · simp only [hp, ite_true] at h
        exact h
  · have hn' : S.srv.nullish w = true := hn
    simp only [hn', ite_true] at h
    simp only [ite_true]
    exact h

theorem serialize_ofString {name : String} (s : String) (hh : name ≠ "hidden")
    (ht : name ≠ "translate") (hbd : name.startsWith "bind:" = false) :
    serializeAttr S false name (S.ofString s) = .ok (some s) := by
  apply serializeAttr_plain S hL hh ht hbd
  simp only [attrStringV, hbd, Bool.false_eq_true, ite_false, SCtx.srv, hL.nullish_ofString,
    hL.string_ofString]
  rfl

/-- SerializeAttribute and ApplyAttribute agree on an admissible attribute of an element without
    a spread attribute (sec-serializeattribute, sec-applyattribute). -/
theorem attr_agree {name : String} {v : AVal} {sc : Scope V} {o : Option String}
    (hb : v ≠ .bool) (hh : name ≠ "hidden") (ht : name ≠ "translate")
    (hbd : name.startsWith "bind:" = false) (h : attrString S.srv sc name v = .ok o) :
    ∃ w, attrValue S.srv sc v = .ok w ∧ serializeAttr S false name w = .ok o := by
  cases v with
  | bool => exact absurd rfl hb
  | text s =>
    cases E.pure_ok h
    exact ⟨_, rfl, serialize_ofString S hL s hh ht hbd⟩
  | expr e =>
    simp only [attrString] at h
    obtain ⟨w, hw, h⟩ := E.bind_ok h
    exact ⟨w, hw, serializeAttr_plain S hL hh ht hbd h⟩
  | concat ps =>
    simp only [attrString] at h
    obtain ⟨s, hs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    refine ⟨_, ?_, serialize_ofString S hL s hh ht hbd⟩
    simp only [attrValue, hs]
    rfl

theorem srvStep_agree (ns : Ns) (tag : String) (spread : Bool) (sc : Scope V)
    {acc acc' : AttrAcc V} {a : RAttr} (ha : attrAdm a = true)
    (h : attrStep S.srv spread sc acc a = .ok acc') :
    srvStep S ns tag spread sc (noL acc) a = .ok (noL acc') := by
  cases a with
  | attr name v =>
    simp only [attrAdm, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨hlow, hbool⟩, hh⟩, ht⟩, -⟩, -⟩, hbd⟩, hv⟩ := ha
    have hbd : name.startsWith "bind:" = false := by simpa using hbd
    have hb : v ≠ .bool := by
      intro e; subst e; simp at hv
    have hbo : isBooleanAttr name = false := by simpa using hbool
    have hbc : boolCovered ns tag spread name v = false := by
      simp [boolCovered, hbo]
    have hnm : (if isHtml ns = true then name.toLower else name) = name := by
      split <;> simp [hlow]
    have fin : ∀ (w : V) (o : Option String), attrValue S.srv sc v = .ok w →
        serializeAttr S false name w = .ok o →
        (match o with
         | some s => pure { acc with attrs := acc.attrs.filter (fun p => p.1 != name) ++ [(name, s)] }
         | none => pure { acc with attrs := acc.attrs.filter (fun p => p.1 != name) } :
           R V (AttrAcc V)) = .ok acc' →
        srvStep S ns tag spread sc (noL acc) (.attr name v) = .ok (noL acc') := by
      intro w o hw hser h
      simp only [srvStep, hbc, hnm, hbo, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ite_false, hw]
      show (serializeAttr S false name w >>= _) = _
      rw [hser]
      cases o with
      | some s => cases E.pure_ok h; rfl
      | none => cases E.pure_ok h; rfl
    cases spread
    · simp only [attrStep, Bool.false_eq_true, ite_false] at h
      obtain ⟨o, ho, h⟩ := E.bind_ok h
      obtain ⟨w, hw, hser⟩ := attr_agree S hL hb hh ht hbd ho
      exact fin w o hw hser h
    · simp only [attrStep, ite_true] at h
      obtain ⟨w, hw, h⟩ := E.bind_ok h
      obtain ⟨o, ho, h⟩ := E.bind_ok h
      exact fin w o hw (serializeAttr_plain S hL hh ht hbd ho) h
  | event t e =>
    simp only [attrStep] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    split at h <;> (cases E.pure_ok h; rfl)
  | classAttr v clsx =>
    simp only [srvStep]
    cases spread
    · simp only [attrStep, Bool.false_eq_true, ite_false] at h ⊢
      obtain ⟨b, hb, h⟩ := E.bind_ok h
      simp only [bind_ok_eq hb]
      cases v
      case bool =>
        simp only at h ⊢
        obtain ⟨bd, hbd, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [bind_ok_eq hbd]
        rfl
      all_goals (simp only at h ⊢; cases E.pure_ok h; rfl)
    · simp only [attrStep, ite_true] at h ⊢
      obtain ⟨w, hw, h⟩ := E.bind_ok h
      obtain ⟨b, hb, h⟩ := E.bind_ok h
      simp only [bind_ok_eq hw, bind_ok_eq hb]
      cases E.pure_ok h
      rfl
  | styleAttr v =>
    simp only [srvStep]
    cases spread
    · simp only [attrStep, Bool.false_eq_true, ite_false] at h ⊢
      obtain ⟨b, hb, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [bind_ok_eq hb]
      rfl
    · simp only [attrStep, ite_true] at h ⊢
      obtain ⟨w, hw, h⟩ := E.bind_ok h
      obtain ⟨b, hb, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [bind_ok_eq hw, bind_ok_eq hb]
      rfl
  | classDir n e =>
    simp only [srvStep, attrStep] at h ⊢
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    cases E.pure_ok h
    rw [hb]
    rfl
  | styleDir n v imp =>
    simp only [srvStep, attrStep] at h ⊢
    obtain ⟨w, hw, h⟩ := E.bind_ok h
    rw [hw]
    show (if _ then _ else _) = _
    split at h
    · rename_i hn
      cases E.pure_ok h
      simp only [hn, ite_true]
      rfl
    · rename_i hn
      obtain ⟨s, hs, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [hn, Bool.false_eq_true, ite_false, hs]
      rfl

theorem fold_agree (ns : Ns) (tag : String) (spread : Bool) (sc : Scope V) :
    ∀ (as : List RAttr) (acc acc' : AttrAcc V), as.all attrAdm = true →
      as.foldlM (attrStep S.srv spread sc) acc = .ok acc' →
      as.foldlM (srvStep S ns tag spread sc) (noL acc) = .ok (noL acc')
  | [], acc, acc', _, h => by cases h; rfl
  | a :: as, acc, acc', hadm, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hadm
    simp only [List.foldlM_cons] at h ⊢
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    rw [srvStep_agree S hL ns tag spread sc hadm.1 hb]
    exact fold_agree ns tag spread sc as b acc' hadm.2 h

/-- **The server writes the attributes that the client applies** (sec-serializeattribute,
    sec-applyattribute, attr.server.serialize, attr.class.server, class.server,
    attr.style.server, style.server): for admissible attributes, the state of an element in the
    server output is the state that the client computes, without its listeners
    (event.server.omitted). -/
theorem srvData_eq (ns : Ns) (tag : String) (spread : Bool) (sc : Scope V) {as : List RAttr}
    {d : EData V} (hadm : as.all attrAdm = true) (h : attrsOf S.srv spread sc as = .ok d) :
    srvData S ns tag spread sc as = .ok { d with listeners := [] } := by
  simp only [attrsOf] at h
  obtain ⟨acc, hacc, h⟩ := E.bind_ok h
  cases E.pure_ok h
  simp only [srvData]
  have := fold_agree S hL ns tag spread sc as {} acc hadm hacc
  rw [show (noL ({} : AttrAcc V)) = {} from rfl] at this
  rw [this]
  rfl

end attrs

/-! ## Server rendering of an instance -/

section mount
variable (P : Prog) (S : SCtx V) (hL : S.Lawful) (hP : progAdm P) (M : Markers) {L : Type}

theorem mapR_items_srv {α : Type} (F : α × Nat → R V (Inst V)) (G : α → R V (List (DNode L)))
    (H : ∀ a j b, F (a, j) = .ok b → Inst.healthy b = true →
      ∃ k c, b = .item k c ∧ G a = .ok (srvOfL M c)) :
    ∀ (xs : List α) (i : Nat) (items : List (Inst V)), mapR F (indexed xs i) = .ok items →
      Inst.healthyL items = true → ∃ parts, mapR G xs = .ok parts ∧ itemsOut M parts = srvItems M items
  | [], i, items, h, _ => by
    cases h; exact ⟨[], rfl, rfl⟩
  | x :: xs, i, items, h, hh => by
    simp only [indexed, mapR] at h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    obtain ⟨bs, hbs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [Inst.healthyL, Bool.and_eq_true] at hh
    obtain ⟨k, c, rfl, hg⟩ := H x i b hb hh.1
    obtain ⟨parts, hp, he⟩ := mapR_items_srv F G H xs (i + 1) bs hbs hh.2
    refine ⟨srvOfL M c :: parts, ?_, ?_⟩
    · simp only [mapR, bind_ok_eq hg, bind_ok_eq hp]; rfl
    · simp only [itemsOut, he, srvItems, srvOf]

variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (call : Scope V → List RNode → R V (List (DNode L)))
  (HM : ∀ p sc ns is, callM p sc ns = .ok is → tadmList ns = true → Inst.healthyL is = true →
    call sc ns = .ok (srvOfL M is))
include hL hP HM

mutual
theorem sList_mount : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V)
    (is : List (Inst V)), mList P S.srv g callM p i sc ns = .ok is → tadmList ns = true →
    Inst.healthyL is = true → sList P S M call sc ns = .ok (srvOfL M is)
  | [], _, _, _, is, h, _, _ => by cases h; rfl
  | n :: ns, p, i, sc, is, h, hadm, hh => by
    simp only [mList] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [tadmList, Bool.and_eq_true] at hadm
    simp only [Inst.healthyL, Bool.and_eq_true] at hh
    simp only [sList, bind_ok_eq (sNode_mount n (i :: p) sc a ha hadm.1 hh.1),
      bind_ok_eq (sList_mount ns p (i + 1) sc b hb hadm.2 hh.2)]
    rfl

theorem sNode_mount : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x : Inst V),
    mNode P S.srv g callM p sc n = .ok x → tadm n = true → Inst.healthy x = true →
    sNode P S M call sc n = .ok (srvOf M x)
  | .text parts, p, sc, x, h, _, _ => by
    simp only [mNode] at h
    obtain ⟨s, hs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [sNode, bind_ok_eq hs]
    rfl
  | .html e, p, sc, x, h, _, _ => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    obtain ⟨s, hs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [sNode, bind_ok_eq hv, bind_ok_eq hs]
    rfl
  | .element ns tag as cs, p, sc, x, h, hadm, hh => by
    simp only [mNode] at h
    obtain ⟨d, hd, h⟩ := E.bind_ok h
    obtain ⟨s, hs, h⟩ := E.bind_ok h
    obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [tadm, Bool.and_eq_true] at hadm
    simp only [Inst.healthy] at hh
    simp only [sNode, bind_ok_eq (srvData_eq S hL ns tag false sc hadm.1 hd), bind_ok_eq hs,
      bind_ok_eq (sList_mount cs p 0 s k hk hadm.2 hh)]
    rfl
  | .dynamic ns te as cs, p, sc, x, h, hadm, hh => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    simp only [tadm, Bool.and_eq_true] at hadm
    simp only [sNode, bind_ok_eq hv]
    cases ht : S.srv.truthy v
    · simp only [ht, Bool.false_eq_true, ite_false] at h ⊢
      cases E.pure_ok h
      rfl
    · simp only [ht, ite_true] at h ⊢
      cases hs : S.srv.string? v with
      | none => simp only [hs] at h; cases h
      | some t =>
        simp only [hs] at h ⊢
        obtain ⟨d, hd, h⟩ := E.bind_ok h
        obtain ⟨s, hs, h⟩ := E.bind_ok h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [Inst.healthy, Inst.healthyL, Bool.and_true] at hh
        simp only [bind_ok_eq (srvData_eq S hL _ _ true sc hadm.1 hd), bind_ok_eq hs,
          bind_ok_eq (sList_mount cs (0 :: p) 0 s k hk hadm.2 hh)]
        rfl
  | .ifb t c a, p, sc, x, h, hadm, hh => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    simp only [tadm, Bool.and_eq_true] at hadm
    simp only [sNode, bind_ok_eq hv]
    cases ht : S.srv.truthy v
    · simp only [ht, Bool.false_eq_true, ite_false] at h ⊢
      obtain ⟨s, hs, h⟩ := E.bind_ok h
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [Inst.healthy] at hh
      simp only [bind_ok_eq hs, bind_ok_eq (sList_mount a p 0 s k hk hadm.2 hh)]
      rfl
    · simp only [ht, ite_true] at h ⊢
      obtain ⟨s, hs, h⟩ := E.bind_ok h
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [Inst.healthy] at hh
      simp only [bind_ok_eq hs, bind_ok_eq (sList_mount c p 0 s k hk hadm.1 hh)]
      rfl
  | .each coll ctx idx key body fb, p, sc, x, h, hadm, hh => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    obtain ⟨xs, hxs, h⟩ := E.bind_ok h
    obtain ⟨scs, hscs, h⟩ := E.bind_ok h
    obtain ⟨keys, -, h⟩ := E.bind_ok h
    simp only [tadm, Bool.and_eq_true] at hadm
    simp only [sNode, bind_ok_eq hv, bind_ok_eq hxs, bind_ok_eq hscs]
    cases hd : hasDup S.srv.sameValueZero keys
    · simp only [hd, Bool.false_eq_true, ite_false] at h
      cases he : xs.isEmpty
      · simp only [he, Bool.false_eq_true, ite_false] at h ⊢
        obtain ⟨items, hitems, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [Inst.healthy, Inst.healthyL, Bool.and_true] at hh
        obtain ⟨parts, hp, hie⟩ := mapR_items_srv M _ (fun s0 => do
            let s ← fragScope S.srv s0 body
            sList P S M call s body) (fun a j b hb hb' => by
          obtain ⟨s, hs, hb⟩ := E.bind_ok hb
          obtain ⟨c, hc, hb⟩ := E.bind_ok hb
          cases E.pure_ok hb
          simp only [Inst.healthy] at hb'
          exact ⟨_, c, rfl, by
            simp only [bind_ok_eq hs]
            exact sList_mount body _ 0 s c hc hadm.1 hb'⟩) scs 0 items hitems hh
        simp only [bind_ok_eq hp, srvOf, Bool.false_eq_true, ite_false]
        rw [hie]
        rfl
      · simp only [he, ite_true] at h ⊢
        obtain ⟨s, hs, h⟩ := E.bind_ok h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [Inst.healthy, Inst.healthyL, Bool.true_and] at hh
        simp only [bind_ok_eq hs, bind_ok_eq (sList_mount fb (0 :: p) 0 s k hk hadm.2 hh)]
        rfl
    · simp only [hd, ite_true] at h
      cases h
  | .key e body, p, sc, x, h, hadm, hh => by
    simp only [mNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    obtain ⟨s, hs, h⟩ := E.bind_ok h
    obtain ⟨c, hc, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [tadm] at hadm
    simp only [Inst.healthy] at hh
    simp only [sNode, bind_ok_eq hs, bind_ok_eq (sList_mount body p 0 s c hc hadm hh)]
    rfl
  | .await e pend tp tb cp cb hasCatch, p, sc, x, h, hadm, hh => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    obtain ⟨st, hst, h⟩ := E.bind_ok h
    simp only [tadm, Bool.and_eq_true] at hadm
    simp only [sNode, bind_ok_eq hv, bind_ok_eq hst]
    cases st with
    | pending =>
      simp only at h ⊢
      obtain ⟨s, hs, h⟩ := E.bind_ok h
      obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [Inst.healthy] at hh
      simp only [bind_ok_eq hs, bind_ok_eq (sList_mount pend p 0 s c hc hadm.1.1 hh)]
      rfl
    | value w =>
      simp only at h ⊢
      cases tp <;> simp only at h ⊢ <;> obtain ⟨bs, hbs, h⟩ := E.bind_ok h <;>
      simp only [bind_ok_eq hbs] <;>
      ( obtain ⟨s, hs, h⟩ := E.bind_ok h
        obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [Inst.healthy] at hh
        simp only [bind_ok_eq hs, bind_ok_eq (sList_mount tb p 0 s c hc hadm.1.2 hh)]
        rfl)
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
          simp only [Inst.healthy] at hh
          simp only [bind_ok_eq hs, bind_ok_eq (sList_mount cb p 0 s c hc hadm.2 hh)]
          rfl)
  | .snippet _ _, p, sc, x, h, _, _ => by
    simp only [mNode] at h; cases E.pure_ok h; rfl
  | .constTag _ _, p, sc, x, h, _, _ => by
    simp only [mNode] at h; cases E.pure_ok h; rfl
  | .render f args opt, p, sc, x, h, _, hh => by
    simp only [mNode] at h
    simp only [sNode]
    cases hl : sc.lookup f with
    | none =>
      simp only [hl] at h ⊢
      cases opt
      · simp only [Bool.false_eq_true, ite_false] at h; cases h
      · simp only [ite_true] at h ⊢; cases E.pure_ok h; rfl
    | some b =>
      cases b with
      | val v =>
        simp only [hl] at h ⊢
        by_cases hc : (opt && S.srv.nullish v) = true
        · simp only [hc, ite_true] at h ⊢; cases E.pure_ok h; rfl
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
          simp only [Inst.healthy] at hh
          simp only [bind_ok_eq hs, bind_ok_eq (HM p s d.body c hc (hP.1 sid d hd) hh)]
          rfl
  | .comp name props snips, p, sc, x, h, _, hh => by
    simp only [mNode] at h
    obtain ⟨vals, hvals, h⟩ := E.bind_ok h
    simp only [sNode, bind_ok_eq hvals]
    cases hd : P.comp name with
    | none => simp only [hd] at h; cases h
    | some d =>
      simp only [hd] at h ⊢
      obtain ⟨s, hs, h⟩ := E.bind_ok h
      obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [Inst.healthy] at hh
      simp only [bind_ok_eq hs, bind_ok_eq (HM p s d.body c hc (hP.2 name d hd) hh)]
      rfl
  | .boundary failed cs, p, sc, x, h, hadm, hh => by
    simp only [mNode] at h
    simp only [tadm] at hadm
    split at h
    · rename_i c hin
      cases E.pure_ok h
      obtain ⟨s, hs, hk⟩ := E.bind_ok hin
      simp only [Inst.healthy, Option.isNone_none, Bool.true_and] at hh
      have hsrv : (do let s ← fragScope S.srv sc cs; sList P S M call s cs :
          R V (List (DNode L))) = .ok (srvOfL M c) := by
        simp only [bind_ok_eq hs, sList_mount cs p 0 s c hk hadm hh]
      simp only [sNode]
      rw [hsrv]
      rfl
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

section mount2
variable (P : Prog) (S : SCtx V) (hL : S.Lawful) (hP : progAdm P) (M : Markers) {L : Type}
include hL hP

/-- **The server renders what the client mounts** (sec-ssr-construct-output,
    sec-instantiatefragment): when the client instantiates an admissible fragment in the context
    in which the server evaluates it (`SCtx.srv`), the server output of the fragment is `srvOfL`
    of the instance, provided no boundary of the instance shows its `failed` snippet. -/
theorem sRender_mount (g : Nat) : ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode)
    (is : List (Inst V)), mount P S.srv g n p sc ns = .ok is → tadmList ns = true →
    Inst.healthyL is = true → sRender (L := L) P S M n sc ns = .ok (srvOfL M is)
  | 0, _, _, _, _, h, _, _ => by cases h
  | n + 1, p, sc, ns, is, h, hadm, hh => by
    simp only [mount] at h
    obtain ⟨s, hs, h⟩ := E.bind_ok h
    simp only [sRender, bind_ok_eq hs]
    exact sList_mount P S hL hP M g (mount P S.srv g n) (sRender P S M n)
      (fun p sc ns is h ha hh => sRender_mount g n p sc ns is h ha hh) ns p 0 s is h hadm hh

end mount2

/-! ## The server output of an instance is the DOM of the instance -/

section norm
variable {L L' : Type}

theorem normList_append (a b : List (DNode L)) :
    (normList (a ++ b) : List (DNode L')) = normList a ++ normList b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [normList, ih]

theorem dStripL_append (a b : List (DNode L)) : dStripL (a ++ b) = dStripL a ++ dStripL b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [dStripL, ih]

theorem dSpecialsL_append (a b : List (DNode L)) :
    dSpecialsL (a ++ b) = dSpecialsL a ++ dSpecialsL b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [dSpecialsL, ih]

theorem stripList_append (a b : List (DNode L)) : stripList (a ++ b) = stripList a ++ stripList b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [stripList, ih]

theorem domOfL_append (a b : List (Tree V)) : domOfL (a ++ b) = domOfL a ++ domOfL b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [domOfL, ih]

theorem normList_blk1 (M : Markers) (b : Branch) (c : List (DNode L)) :
    (normList (blk1 M b c) : List (DNode L')) = normList c := by
  simp [blk1, normList_append, normList, normNode]

theorem normList_rootOut (M : Markers) (b : Branch) (c : List (DNode L)) :
    (normList (rootOut M b c) : List (DNode L')) = normList c := by
  simp [rootOut, normList_append, normList, normNode]

theorem normList_itemsOut (M : Markers) (ps : List (List (DNode L))) :
    (normList (itemsOut M ps) : List (DNode L')) = normList ps.flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [itemsOut, normList_append, normList, normNode, ih]

theorem dSpecial_toList (t : String) : dSpecial t.toList = isSpecialTag t := by
  simp only [dSpecial, isSpecialTag]
  generalize specialTags = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, List.contains_cons, ih]
    congr 1
    by_cases h : a = t
    · subst h; simp
    · have h' : a.toList ≠ t.toList := fun e => h (String.toList_inj.mp e)
      rw [beq_eq_false_iff_ne.mpr (Ne.symm h), beq_eq_false_iff_ne.mpr h']

end norm

section srvNorm
variable (M : Markers) {L L' : Type}

mutual
theorem srvOf_norm : ∀ (x : Inst V), Inst.eok x = true →
    (normList (srvOf M x : List (DNode L)) : List (DNode L')) = normList (domOfL (Inst.view x))
  | .text _ s, _ => by
    by_cases h : s = ""
    · subst h; rfl
    · simp [srvOf, Inst.view, domOfL, domOf, normList, normNode, h]
  | .raw _ _ s, _ => by
    rw [srvOf, normList_blk1]
    by_cases h : s = "" <;> simp [Inst.view, domOfL, domOf, h] <;> rfl
  | .elem _ ns tag d cs, h => by
    simp only [Inst.eok] at h
    simp [srvOf, Inst.view, domOfL, domOf, normList, normNode, srvOfL_norm cs h]
  | .none, _ => rfl
  | .ifb t c, h => by
    simp only [Inst.eok] at h
    simp only [srvOf, normList_blk1, Inst.view, srvOfL_norm c h]
  | .each items fbOn fb, h => by
    simp only [Inst.eok, Bool.and_eq_true] at h
    obtain ⟨⟨he, hi⟩, hf⟩ := h
    simp only [srvOf, Inst.view]
    cases fbOn
    · simp only [Bool.false_eq_true, ite_false, List.isEmpty_iff] at he
      subst he
      simp only [Bool.false_eq_true, ite_false, normList_rootOut, srvItems_norm items hi]
      simp [Inst.viewL]
    · simp only [ite_true, List.isEmpty_iff] at he
      subst he
      simp only [ite_true, normList_blk1, srvOfL_norm fb hf]
      simp [Inst.viewL]
  | .item _ c, h => by
    simp only [Inst.eok] at h
    simp only [srvOf, Inst.view, srvOfL_norm c h]
  | .key _ c, h => by
    simp only [Inst.eok] at h
    simp only [srvOf, normList_blk1, Inst.view, srvOfL_norm c h]
  | .await _ c, h => by
    simp only [Inst.eok] at h
    simp only [srvOf, normList_blk1, Inst.view, srvOfL_norm c h]
  | .call _ c, h => by
    simp only [Inst.eok] at h
    simp only [srvOf, normList_blk1, Inst.view, srvOfL_norm c h]
  | .comp c, h => by
    simp only [Inst.eok] at h
    simp only [srvOf, normList_blk1, Inst.view, srvOfL_norm c h]
  | .dyn _ c, h => by
    simp only [Inst.eok] at h
    simp only [srvOf, normList_blk1, Inst.view, srvOfL_norm c h]
  | .boundary _ c, h => by
    simp only [Inst.eok] at h
    simp only [srvOf, normList_blk1, Inst.view, srvOfL_norm c h]

theorem srvOfL_norm : ∀ (xs : List (Inst V)), Inst.eokL xs = true →
    (normList (srvOfL M xs : List (DNode L)) : List (DNode L')) = normList (domOfL (Inst.viewL xs))
  | [], _ => rfl
  | x :: xs, h => by
    simp only [Inst.eokL, Bool.and_eq_true] at h
    simp only [srvOfL, Inst.viewL, normList_append, domOfL_append, srvOf_norm x h.1,
      srvOfL_norm xs h.2]

theorem srvItems_norm : ∀ (xs : List (Inst V)), Inst.eokL xs = true →
    (normList (srvItems M xs : List (DNode L)) : List (DNode L')) = normList (domOfL (Inst.viewL xs))
  | [], _ => rfl
  | x :: xs, h => by
    simp only [Inst.eokL, Bool.and_eq_true] at h
    simp only [srvItems, Inst.viewL, normList_append, domOfL_append, srvOf_norm x h.1, normList,
      normNode, List.nil_append, srvItems_norm xs h.2]
end

end srvNorm

/-! ## `mount` creates each blocks with items or an else fragment -/

section eok
variable (P : Prog) (C : RCtx V)

theorem mapR_eok {α : Type} (F : α → R V (Inst V)) (H : ∀ a b, F a = .ok b → Inst.eok b = true) :
    ∀ (l : List α) (r : List (Inst V)), mapR F l = .ok r → Inst.eokL r = true
  | [], r, h => by cases h; rfl
  | a :: l, r, h => by
    simp only [mapR] at h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    obtain ⟨bs, hbs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp [Inst.eokL, H a b hb, mapR_eok F H l bs hbs]

variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (HM : ∀ p sc ns is, callM p sc ns = .ok is → Inst.eokL is = true)
include HM

mutual
theorem mList_eok : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V)
    (is : List (Inst V)), mList P C g callM p i sc ns = .ok is → Inst.eokL is = true
  | [], _, _, _, is, h => by cases h; rfl
  | n :: ns, p, i, sc, is, h => by
    simp only [mList] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp [Inst.eokL, mNode_eok n (i :: p) sc a ha, mList_eok ns p (i + 1) sc b hb]

theorem mNode_eok : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x : Inst V),
    mNode P C g callM p sc n = .ok x → Inst.eok x = true
  | .text _, p, sc, x, h => by
    simp only [mNode] at h; peel h; cases E.pure_ok h; rfl
  | .html _, p, sc, x, h => by
    simp only [mNode] at h; peel h; peel h; cases E.pure_ok h; rfl
  | .element ns tag as cs, p, sc, x, h => by
    simp only [mNode] at h
    peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact mList_eok cs p 0 s k hk
  | .dynamic ns te as cs, p, sc, x, h => by
    simp only [mNode] at h
    peel h
    split at h
    · split at h
      · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp [Inst.eok, Inst.eokL, mList_eok cs (0 :: p) 0 s k hk]
      · cases h
    · cases E.pure_ok h; rfl
  | .ifb t c a, p, sc, x, h => by
    simp only [mNode] at h
    peel h
    split at h
    · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact mList_eok c p 0 s k hk
    · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact mList_eok a p 0 s k hk
  | .each coll ctx idx key body fb, p, sc, x, h => by
    simp only [mNode] at h
    peel h; peel h; peel h; peel h
    split at h
    · cases h
    · split at h
      · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp [Inst.eok, Inst.eokL, mList_eok fb (0 :: p) 0 s k hk]
      · obtain ⟨items, hitems, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have := mapR_eok _ (fun a b hb => by
          obtain ⟨s, -, hb⟩ := E.bind_ok hb
          obtain ⟨c, hc, hb⟩ := E.bind_ok hb
          cases E.pure_ok hb
          exact mList_eok body _ 0 s c hc) _ items hitems
        simp [Inst.eok, Inst.eokL, this]
  | .key e body, p, sc, x, h => by
    simp only [mNode] at h
    peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact mList_eok body p 0 s c hc
  | .await e pend tp tb cp cb hasCatch, p, sc, x, h => by
    simp only [mNode] at h
    peel h
    obtain ⟨st, -, h⟩ := E.bind_ok h
    cases st with
    | pending =>
      simp only at h
      obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact mList_eok pend p 0 s c hc
    | value w =>
      simp only at h
      cases tp <;>
      · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact mList_eok tb p 0 s c hc
    | rejected w =>
      simp only at h
      split at h
      · cases cp <;>
        · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact mList_eok cb p 0 s c hc
      · cases h
  | .snippet _ _, p, sc, x, h => by
    simp only [mNode] at h; cases E.pure_ok h; rfl
  | .constTag _ _, p, sc, x, h => by
    simp only [mNode] at h; cases E.pure_ok h; rfl
  | .render f args opt, p, sc, x, h => by
    simp only [mNode] at h
    split at h
    · peel h
      split at h
      · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact HM _ _ _ c hc
      · cases h
    · split at h
      · cases E.pure_ok h; rfl
      · cases h
    · split at h
      · cases E.pure_ok h; rfl
      · cases h
  | .comp name props snips, p, sc, x, h => by
    simp only [mNode] at h
    peel h
    split at h
    · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact HM _ _ _ c hc
    · cases h
  | .boundary failed cs, p, sc, x, h => by
    simp only [mNode] at h
    split at h
    · rename_i c hin
      cases E.pure_ok h
      obtain ⟨s, -, hin⟩ := E.bind_ok hin
      exact mList_eok cs p 0 s c hin
    · split at h
      · split at h
        · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact HM _ _ _ c hc
        · cases h
      · cases h
    · cases h
end

end eok

/-- `mount` creates instances whose each blocks record either items or their else fragment
    (sec-createeachblock step 3) (sec-annex-d-ssr-render). -/
theorem mount_eok (P : Prog) (C : RCtx V) (g : Nat) : ∀ (n : Nat) (p : List Nat) (sc : Scope V)
    (ns : List RNode) (is : List (Inst V)), mount P C g n p sc ns = .ok is → Inst.eokL is = true
  | 0, _, _, _, _, h => by cases h
  | n + 1, p, sc, ns, is, h => by
    simp only [mount] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    exact mList_eok P C g (mount P C g n) (mount_eok P C g n) ns p 0 s is h

/-! ## Body and head -/

section bodyHead
variable {L L' : Type}

theorem toList_beq (a b : String) : (a.toList == b.toList) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have h' : a.toList ≠ b.toList := fun e => h (String.toList_inj.mp e)
    rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']

theorem normList_flatMap {α : Type} (l : List α) (f : α → List (DNode L)) :
    (normList (l.flatMap f) : List (DNode L')) = l.flatMap (fun a => normList (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [normList_append, ih]

theorem dStripL_flatMap {α : Type} (l : List α) (f : α → List (DNode L)) :
    dStripL (l.flatMap f) = l.flatMap (fun a => dStripL (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [dStripL_append, ih]

theorem domOfL_flatMap {α : Type} (l : List α) (f : α → List (Tree V)) :
    domOfL (l.flatMap f) = l.flatMap (fun a => domOfL (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [domOfL_append, ih]

mutual
theorem norm_strip1 : ∀ (x : DNode L),
    (normList (dStrip x) : List (DNode L')) = dStripL (normNode x : List (DNode L'))
  | .text d => by
    by_cases h : d.isEmpty = true <;> simp [dStrip, normList, normNode, dStripL, h]
  | .comment _ => by simp [dStrip, normList, normNode, dStripL]
  | .raw _ => by simp [dStrip, normList, normNode, dStripL, dStrip]
  | .element ns n as ls cs => by
    by_cases h : dSpecial n = true
    · simp [dStrip, normList, normNode, dStripL, h]
    · simp [dStrip, normList, normNode, dStripL, h, norm_stripL cs]

theorem norm_stripL : ∀ (xs : List (DNode L)),
    (normList (dStripL xs) : List (DNode L')) = dStripL (normList xs : List (DNode L'))
  | [] => rfl
  | x :: xs => by
    simp only [dStripL, normList, normList_append, norm_strip1 x, norm_stripL xs, dStripL_append]
end

mutual
theorem norm_specials1 : ∀ (x : DNode L),
    dSpecialsL (normNode x : List (DNode L')) = (dSpecials x).map (fun p => (p.1, normList p.2))
  | .text d => by
    by_cases h : d.isEmpty = true <;> simp [dSpecials, normNode, dSpecialsL, h]
  | .comment _ => by simp [dSpecials, normNode, dSpecialsL]
  | .raw _ => by simp [dSpecials, normNode, dSpecialsL]
  | .element ns n as ls cs => by
    by_cases h : dSpecial n = true
    · simp [dSpecials, normNode, dSpecialsL, h, norm_specialsL cs]
    · simp [dSpecials, normNode, dSpecialsL, h, norm_specialsL cs]

theorem norm_specialsL : ∀ (xs : List (DNode L)),
    dSpecialsL (normList xs : List (DNode L')) = (dSpecialsL xs).map (fun p => (p.1, normList p.2))
  | [] => rfl
  | x :: xs => by
    simp only [dSpecialsL, normList, dSpecialsL_append, norm_specials1 x, norm_specialsL xs,
      List.map_append]
end

mutual
theorem strip_dom1 : ∀ (t : Tree V), dStripL (domOf t) = domOfL (Tree.strip t)
  | .text s => by simp [domOf, dStripL, dStrip, Tree.strip, domOfL]
  | .raw s => by
    by_cases h : s = "" <;> simp [domOf, dStripL, dStrip, Tree.strip, domOfL, h]
  | .elem ns t d cs => by
    by_cases h : isSpecialTag t = true
    · simp [domOf, dStripL, dStrip, Tree.strip, domOfL, h, dSpecial_toList]
    · simp [domOf, dStripL, dStrip, Tree.strip, domOfL, h, dSpecial_toList, strip_domL cs]

theorem strip_domL : ∀ (ts : List (Tree V)), dStripL (domOfL ts) = domOfL (Tree.stripL ts)
  | [] => rfl
  | t :: ts => by
    simp only [domOfL, Tree.stripL, dStripL_append, strip_dom1 t, strip_domL ts, domOfL_append]
end

mutual
theorem specials_dom1 : ∀ (t : Tree V),
    dSpecialsL (domOf t) = (Tree.specials t).map (fun x => (x.1.toList, domOfL x.2.2))
  | .text s => by simp [domOf, dSpecialsL, dSpecials, Tree.specials]
  | .raw s => by
    by_cases h : s = "" <;> simp [domOf, dSpecialsL, dSpecials, Tree.specials, h]
  | .elem ns t d cs => by
    by_cases h : isSpecialTag t = true
    · simp [domOf, dSpecialsL, dSpecials, Tree.specials, h, dSpecial_toList, specials_domL cs]
    · simp [domOf, dSpecialsL, dSpecials, Tree.specials, h, dSpecial_toList, specials_domL cs]

theorem specials_domL : ∀ (ts : List (Tree V)),
    dSpecialsL (domOfL ts) = (Tree.specialsL ts).map (fun x => (x.1.toList, domOfL x.2.2))
  | [] => rfl
  | t :: ts => by
    simp only [domOfL, Tree.specialsL, dSpecialsL_append, specials_dom1 t, specials_domL ts,
      List.map_append]
end

/-- The content of the `svelte:head` elements of DOM nodes without markers (sec-annex-d-ssr-render). -/
def dHead0 (xs : List (DNode L)) : List (DNode L) :=
  ((dSpecialsL xs).filter (fun x => x.1 == headName)).flatMap (fun x => dStripL x.2)

theorem norm_dHead (M : Markers) (xs : List (DNode L)) :
    (normList (dHeadL M xs) : List (DNode L')) = dHead0 (normList xs : List (DNode L')) := by
  simp only [dHeadL, dHead0, normList_flatMap, normList_blk1, norm_stripL, norm_specialsL,
    List.filter_map, List.flatMap_map]
  rfl

theorem norm_dHead0 (xs : List (DNode L)) :
    (normList (dHead0 xs) : List (DNode L')) = dHead0 (normList xs : List (DNode L')) := by
  simp only [dHead0, normList_flatMap, norm_stripL, norm_specialsL, List.filter_map,
    List.flatMap_map]
  rfl

theorem head_dom (ts : List (Tree V)) : dHead0 (domOfL ts) = domOfL (headL ts) := by
  simp only [dHead0, headL, specials_domL, List.filter_map, List.flatMap_map, domOfL_flatMap,
    strip_domL]
  congr 2
  funext x
  exact toList_beq x.1 "svelte:head"

end bodyHead

/-! ## Server rendering is client rendering -/

section main
variable (P : Prog) (S : SCtx V) (hL : S.Lawful) (hP : progAdm P) (M : Markers) {L L' : Type}
include hL hP

/-- **The server output is the client's DOM** (sec-annex-d-ssr-theorems; ssr.output.body,
    svelte-head.server, sec-instantiatefragment): for an admissible fragment that the client
    instantiates in the server's context without a boundary showing its `failed` snippet, server
    rendering succeeds; its `body` nodes are the root markers around `srvOfL` of the instance
    without the special elements, and its `head` nodes the content of the `svelte:head`
    elements; and, without hydration markers, empty text nodes and listeners, they are the DOM
    that `SvelteRender.render` gives for the same fragment: the forest without its special
    elements (`Tree.stripL`), and the content of `svelte:head` (`headL`). -/
theorem ssr_render (g n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode)
    (is : List (Inst V)) (h : mount P S.srv g n p sc ns = .ok is) (hadm : tadmList ns = true)
    (hh : Inst.healthyL is = true) :
    ∃ ts, render P S.srv n sc ns = .ok ts ∧
      ssrTree (L := L) P S M n sc ns =
        .ok (rootOut M .root (dStripL (srvOfL M is)), dHeadL M (srvOfL M is)) ∧
      (normList (rootOut M .root (dStripL (srvOfL M is : List (DNode L)))) : List (DNode L')) =
        normList (domOfL (Tree.stripL ts)) ∧
      (normList (dHeadL M (srvOfL M is : List (DNode L))) : List (DNode L')) =
        normList (domOfL (headL ts)) := by
  have hv := mount_view P S.srv g n p sc ns
  rw [h] at hv
  have he := mount_eok P S.srv g n p sc ns is h
  refine ⟨Inst.viewL is, hv.symm, ?_, ?_, ?_⟩
  · simp only [ssrTree, bind_ok_eq (sRender_mount P S hL hP M g n p sc ns is h hadm hh)]
    rfl
  · rw [normList_rootOut, norm_stripL, srvOfL_norm M is he, ← norm_stripL, strip_domL]
  · rw [norm_dHead, srvOfL_norm M is he, ← norm_dHead0, head_dom]

/-- **The browser parses the server's HTML into the client's DOM** (sec-annex-d-ssr-theorems;
    ssr.output.body, sec-hydration-markers): when, in addition, the `body` nodes are serializable
    (`wfList .html`, sec-annex-d-ssr-parse), the HTML parser of the model applied to the `body`
    text gives back exactly these nodes, so, without markers and empty text nodes, the DOM that
    `render` gives on the client. -/
theorem ssr_parse (g n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode)
    (is : List (Inst V)) (h : mount P S.srv g n p sc ns = .ok is) (hadm : tadmList ns = true)
    (hh : Inst.healthyL is = true)
    (hwf : wfList .html (rootOut M .root (dStripL (srvOfL M is : List (DNode Unit)))) = true) :
    ∃ body head ts, ssr P S M n sc ns = .ok (body, head) ∧ render P S.srv n sc ns = .ok ts ∧
      parseHtml body = rootOut M .root (dStripL (srvOfL M is : List (DNode Unit))) ∧
      (normList (parseHtml body : List (DNode Unit)) : List (DNode Unit)) =
        normList (domOfL (Tree.stripL ts)) := by
  obtain ⟨ts, hr, ht, hb, -⟩ := ssr_render (L := Unit) (L' := Unit) P S hL hP M g n p sc ns is h hadm hh
  refine ⟨_, serList (dHeadL M (srvOfL M is : List (DNode Unit))), ts, ?_, hr,
    parse_serialize _ hwf, ?_⟩
  · simp only [ssr, bind_ok_eq ht]
    rfl
  · rw [parse_serialize _ hwf, hb]

end main

end SvelteSSR
