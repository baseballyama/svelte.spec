/-
  Annex D.7 (SvelteSSR), package 08-async-10: what hydration, settlements and microtasks do when the async expressions
  give the client the values that the server had (sec-async-hydration).

  `Range` describes the nodes that the browser makes of the server output of a template, `Hyd` hydrated instances with the
  range of server nodes that they came from, and `New` instances that are created apart from the document. `claimL_range`,
  `setL_hyd` and `micL_hyd` prove that hydration does not fail, and that the instances stay related to the same range.
-/
import SvelteSSR.Pkg08Async10Doc

namespace SvelteSSR.Pkg08Async10

open SvelteRender.Pkg16SpecialElements06 (Val)
open Pkg16SpecialElements07 (DN Op D er erL idsT idsF homs touches markT markF pruneT pruneL tagText erL_map erL_append pruneL_append)

/-! ## The nodes of the server output -/

/-- The nodes that the browser makes of the output for a template: there is no Text node for an empty text. -/
inductive Range (E : Out) : List Node → List DN → Prop where
  | nil : Range E [] []
  | text {p ns i j s X} : s = textE E p → s ≠ [] → Range E ns X → Range E (.text p :: ns) (.com i tO :: .text j s :: X)
  | empty {p ns i X} : textE E p = [] → Range E ns X → Range E (.text p :: ns) (.com i tO :: X)
  | el {t ats cs ns i Y X} : Range E cs Y → Range E ns X → Range E (.el t ats cs :: ns) (.el i t (attrsE E ats) Y :: X)
  | block {e b ns o c Y X} : Range E (b (e.val E)) Y → Range E ns X → Range E (.block e b :: ns) (.com o bO :: Y ++ .com c bC :: X)
  | boundary {sn ct ns o c Y X} : Range E sn Y → Range E ns X → Range E (.boundary sn ct :: ns) (.com o pO :: Y ++ .com c bC :: X)

theorem er_text {x : DN} {s : Str} (h : er x = .text s) : ∃ i, x = .text i s := by cases x <;> simp_all [er]
theorem er_com {x : DN} {s : Str} (h : er x = .comment s) : ∃ i, x = .com i s := by cases x <;> simp_all [er]
theorem er_el {x : DN} {t : Str} {as : List (Str × Str)} {cs : List D} (h : er x = .element .html t as [] cs) :
    ∃ i Y, x = .el i t as Y ∧ erL Y = cs := by
  cases x with
  | text => simp [er] at h
  | com => simp [er] at h
  | el i t' as' Y => simp only [er, DNode.element.injEq, true_and] at h; exact ⟨i, Y, by rw [h.1, h.2.1], h.2.2⟩

theorem erL_cons {X : List DN} {d : D} {ds : List D} (h : erL X = d :: ds) : ∃ x Y, X = x :: Y ∧ er x = d ∧ erL Y = ds := by
  cases X with
  | nil => simp [erL] at h
  | cons x Y => simp only [erL, List.cons.injEq] at h; exact ⟨x, Y, rfl, h.1, h.2⟩

theorem erL_app {X : List DN} {a b : List D} (h : erL X = a ++ b) : ∃ Y Z, X = Y ++ Z ∧ erL Y = a ∧ erL Z = b := by
  rw [erL_map] at h
  obtain ⟨Y, Z, h1, h2, h3⟩ := List.map_eq_append_iff.1 h
  exact ⟨Y, Z, h1, by rw [erL_map]; exact h2, by rw [erL_map]; exact h3⟩

theorem range_mark {m : Str} {Y : List D} {rest : List D} {X : List DN} (h : erL X = .comment m :: Y ++ .comment bC :: rest) :
    ∃ o F c Z, X = .com o m :: F ++ .com c bC :: Z ∧ erL F = Y ∧ erL Z = rest := by
  obtain ⟨x, X1, rfl, h1, h2⟩ := erL_cons h
  obtain ⟨o, rfl⟩ := er_com h1
  obtain ⟨F, Z, rfl, h3, h4⟩ := erL_app h2
  obtain ⟨y, Z, rfl, h5, h6⟩ := erL_cons h4
  obtain ⟨c, rfl⟩ := er_com h5
  exact ⟨o, F, c, Z, rfl, h3, h6⟩

/-- The nodes whose content is the server output, without empty Text nodes, are a `Range`. -/
theorem range_of (E : Out) : ∀ (ns : List Node) (X : List DN), erL X = pruneL (srvL E ns) → Range E ns X := by
  intro ns
  induction ns using Node.ind with
  | nil => intro X h; cases X <;> simp_all [srvL, pruneL, erL]; exact .nil
  | text p ns ih =>
    intro X h
    by_cases hs : textE E p = []
    · simp only [srvL, srvN, List.cons_append, List.nil_append, pruneL, pruneT, hs, ite_true] at h
      obtain ⟨x, X1, rfl, h1, h2⟩ := erL_cons h
      obtain ⟨i, rfl⟩ := er_com h1
      exact .empty hs (ih _ h2)
    · simp only [srvL, srvN, List.cons_append, List.nil_append, pruneL, pruneT, hs, ite_false] at h
      obtain ⟨x, X1, rfl, h1, h2⟩ := erL_cons h
      obtain ⟨i, rfl⟩ := er_com h1
      obtain ⟨y, X2, rfl, h3, h4⟩ := erL_cons h2
      obtain ⟨j, rfl⟩ := er_text h3
      exact .text rfl hs (ih _ h4)
  | el t ats cs ns h1 ih =>
    intro X h
    simp only [srvL, srvN, List.cons_append, List.nil_append, pruneL, pruneT] at h
    obtain ⟨x, X1, rfl, h2, h3⟩ := erL_cons h
    obtain ⟨i, Y, rfl, h4⟩ := er_el h2
    exact .el (h1 _ h4) (ih _ h3)
  | block e b ns h1 ih =>
    intro X h
    simp only [srvL, srvN, List.cons_append, pruneL, pruneT, pruneL_append, List.nil_append, List.append_assoc] at h
    obtain ⟨o, F, c, Z, rfl, h2, h3⟩ := range_mark (by simpa using h)
    exact .block (h1 _ _ h2) (ih _ h3)
  | boundary sn ct ns h1 _ ih =>
    intro X h
    simp only [srvL, srvN, List.cons_append, pruneL, pruneT, pruneL_append, List.nil_append, List.append_assoc] at h
    obtain ⟨o, F, c, Z, rfl, h2, h3⟩ := range_mark (by simpa using h)
    exact .boundary (h1 _ h2) (ih _ h3)

theorem Range.out {E : Out} {ns : List Node} {X : List DN} (h : Range E ns X) : erL X = pruneL (srvL E ns) := by
  induction h with
  | nil => rfl
  | text hs h0 _ ih => subst hs; simp [srvL, srvN, pruneL, pruneT, erL, er, ih, h0]
  | empty hs _ ih => simp [srvL, srvN, pruneL, pruneT, erL, er, ih, hs]
  | el _ _ h1 ih => simp [srvL, srvN, pruneL, pruneT, erL, er, ih, h1]
  | block _ _ h1 ih => simp [srvL, srvN, pruneL, pruneT, erL, er, ih, h1, erL_append, pruneL_append]
  | boundary _ _ h1 ih => simp [srvL, srvN, pruneL, pruneT, erL, er, ih, h1, erL_append, pruneL_append]

/-- The markers of a range are balanced: an async block finds the marker that closes it after any complete content. -/
theorem Range.balanced {E : Out} {ns : List Node} {X : List DN} (h : Range E ns X) :
    ∀ (d : Nat) (Z : List DN), cut d (X ++ Z) = (cut d Z).map fun r => (X ++ r.1, r.2) := by
  have nb : ¬(tO = bO ∨ tO = pO) := by decide
  have nc : ¬(tO = bC) := by decide
  have cb : ¬(bC = bO ∨ bC = pO) := by decide
  induction h with
  | nil => intro d Z; simp
  | text _ _ _ ih => intro d Z; simp [cut, nb, nc, ih, Function.comp_def]
  | empty _ _ ih => intro d Z; simp [cut, nb, nc, ih, Function.comp_def]
  | el _ _ _ ih => intro d Z; simp [cut, ih, Function.comp_def]
  | block _ _ h1 ih =>
    intro d Z
    simp only [List.cons_append, List.append_assoc, cut, true_or, ite_true, h1, cb, ite_false, ih]
    simp [Function.comp_def]
  | boundary _ _ h1 ih =>
    intro d Z
    simp only [List.cons_append, List.append_assoc, cut, or_true, ite_true, h1, cb, ite_false, ih]
    simp [Function.comp_def]

/-- The next node is not a Text node. -/
def noText : List DN → Bool
  | .text _ _ :: _ => false
  | _ => true

theorem Range.notText {E : Out} {ns : List Node} {X Z : List DN} (h : Range E ns X) (hz : noText Z = true) :
    noText (X ++ Z) = true := by cases h <;> simp_all [noText]

/-! ## Texts and attributes -/

/-- The async expressions of a text run. -/
def waits : List Part → List Name
  | [] => []
  | .tag (.wait a) :: ps => a :: waits ps
  | _ :: ps => waits ps

/-- The parts of a text run on the client, when the settled async expressions `H` had the values `E`. -/
def Slots (E : Out) (H : Name → Prop) : List Part → List Slot → Prop
  | [], [] => True
  | .txt s :: ps, .got s' :: l => s' = s ∧ Slots E H ps l
  | .tag (.known v) :: ps, .got s' :: l => s' = tagText v ∧ Slots E H ps l
  | .tag (.wait a) :: ps, .got s' :: l => (s' = tagText (E a) ∧ H a) ∧ Slots E H ps l
  | .tag (.wait a) :: ps, .run b :: l => b = a ∧ Slots E H ps l
  | _, _ => False

theorem slots_new (E : Out) (H : Name → Prop) : ∀ p, Slots E H p (p.map slot)
  | [] => trivial
  | .txt _ :: ps => by simp [slot, Slots, slots_new E H ps]
  | .tag (.known _) :: ps => by simp [slot, Slots, slots_new E H ps]
  | .tag (.wait _) :: ps => by simp [slot, Slots, slots_new E H ps]

/-- The settled expressions after a settlement of `a`. -/
abbrev also (a : Name) (H : Name → Prop) : Name → Prop := fun x => x = a ∨ H x

theorem slots_fill {E : Out} {H : Name → Prop} (a : Name) : ∀ {p l}, Slots E H p l → Slots E (also a H) p (fill a (E a) l)
  | [], [], _ => trivial
  | .txt _ :: _, .got _ :: _, h => ⟨h.1, slots_fill a h.2⟩
  | .tag (.known _) :: _, .got _ :: _, h => ⟨h.1, slots_fill a h.2⟩
  | .tag (.wait _) :: _, .got _ :: _, h => ⟨⟨h.1.1, .inr h.1.2⟩, slots_fill a h.2⟩
  | .tag (.wait w) :: _, .run b :: l, h => by
    obtain ⟨rfl, h⟩ := h
    by_cases e : b = a
    · subst e; simp only [fill, ite_true, Slots]; exact ⟨⟨trivial, .inl rfl⟩, slots_fill b h⟩
    · simp only [fill, e, ite_false, Slots]; exact ⟨trivial, slots_fill a h⟩

theorem slots_done {E : Out} {H : Name → Prop} : ∀ {p l}, Slots E H p l → runs l = [] → join l = textE E p ∧ ∀ a ∈ waits p, H a
  | [], [], _, _ => ⟨rfl, by simp [waits]⟩
  | .txt _ :: _, .got _ :: _, h, r => by have := slots_done h.2 r; simp [join, textE, waits, h.1, this.1]; exact this.2
  | .tag (.known _) :: _, .got _ :: _, h, r => by have := slots_done h.2 r; simp [join, textE, waits, h.1, this.1, Ex.val]; exact this.2
  | .tag (.wait _) :: _, .got _ :: _, h, r => by
    have := slots_done h.2 r; simp only [join, textE, waits, h.1.1, this.1, Ex.val, List.mem_cons, true_and]
    rintro a (rfl | m)
    · exact h.1.2
    · exact this.2 a m
  | .tag (.wait _) :: _, .run _ :: _, _, r => by simp [runs] at r

theorem slots_runs {E : Out} {H : Name → Prop} : ∀ {p l}, Slots E H p l → ∀ a ∈ runs l, a ∈ waits p
  | [], [], _ => by simp [runs]
  | .txt _ :: _, .got _ :: _, h => by have := slots_runs h.2; simpa [runs, waits] using this
  | .tag (.known _) :: _, .got _ :: _, h => by have := slots_runs h.2; simpa [runs, waits] using this
  | .tag (.wait _) :: _, .got _ :: _, h => fun a m => .tail _ (slots_runs h.2 a m)
  | .tag (.wait _) :: _, .run _ :: _, h => by
    intro a m
    simp only [runs, List.mem_cons] at m
    rcases m with rfl | m
    · rw [h.1]; exact .head _
    · exact .tail _ (slots_runs h.2 a m)

theorem runs_fill (a : Name) (v : Val) : ∀ l, runs l = [] → runs (fill a v l) = []
  | [], _ => rfl
  | .got _ :: l, h => runs_fill a v l h
  | .run _ :: _, h => by simp [runs] at h

/-- `Slots` for attributes. -/
def ASlotsOk (E : Out) (H : Name → Prop) : List (Str × List Part) → ASlots → Prop
  | [], [] => True
  | a :: r, b :: q => b.1 = a.1 ∧ Slots E H a.2 b.2 ∧ ASlotsOk E H r q
  | _, _ => False

/-- The async expressions of attributes. -/
def awaits (ats : List (Str × List Part)) : List Name := ats.flatMap fun a => waits a.2

theorem aslots_new (E : Out) (H : Name → Prop) : ∀ p, ASlotsOk E H p (aslot p)
  | [] => trivial
  | _ :: ps => ⟨rfl, slots_new E H _, aslots_new E H ps⟩

theorem aslots_fill {E : Out} {H : Name → Prop} (a : Name) : ∀ {p l}, ASlotsOk E H p l → ASlotsOk E (also a H) p (afill a (E a) l)
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1, slots_fill a h.2.1, aslots_fill a h.2.2⟩

theorem aslots_done {E : Out} {H : Name → Prop} : ∀ {p l}, ASlotsOk E H p l → aruns l = [] → ajoin l = attrsE E p ∧ ∀ a ∈ awaits p, H a
  | [], [], _, _ => ⟨rfl, by simp [awaits]⟩
  | x :: p, y :: l, h, r => by
    simp only [aruns, List.flatMap_cons, List.append_eq_nil_iff] at r
    have h1 := slots_done h.2.1 r.1
    have h2 := aslots_done h.2.2 r.2
    refine ⟨?_, fun a m => ?_⟩
    · have := h2.1; simp only [ajoin, attrsE] at this ⊢; simp [this, h1.1, h.1]
    · simp only [awaits, List.flatMap_cons, List.mem_append] at m
      exact m.elim (h1.2 a) (h2.2 a)

theorem aslots_runs {E : Out} {H : Name → Prop} : ∀ {p l}, ASlotsOk E H p l → ∀ a ∈ aruns l, a ∈ awaits p
  | [], [], _ => by simp [aruns]
  | x :: p, y :: l, h => by
    intro a m
    simp only [aruns, awaits, List.flatMap_cons, List.mem_append] at m ⊢
    exact m.imp (slots_runs h.2.1 a) (aslots_runs h.2.2 a)

theorem aruns_fill (a : Name) (v : Val) : ∀ l, aruns l = [] → aruns (afill a v l) = []
  | [], _ => rfl
  | x :: l, h => by
    simp only [aruns, afill, List.map_cons, List.flatMap_cons, List.append_eq_nil_iff] at h ⊢
    exact ⟨runs_fill a v _ h.1, aruns_fill a v l h.2⟩

/-! ## What a boundary waits for -/

mutual
/-- The async expressions of a template that a boundary around it waits for: those that are reached with the values `E`,
    without the content of boundaries inside it (async.pending.nearest). The `pending` snippet of a boundary inside it is
    rendered only while the content of that boundary is pending; `s` says whether its expressions are counted. -/
def ownN (s : Bool) (E : Out) : Node → List Name
  | .text p => waits p
  | .el _ ats cs => awaits ats ++ ownL s E cs
  | .block (.known v) b => ownL s E (b v)
  | .block (.wait a) b => a :: ownL s E (b (E a))
  | .boundary sn _ => if s then ownL s E sn else []
/-- `ownN` for a list. -/
def ownL (s : Bool) (E : Out) : List Node → List Name
  | [] => []
  | x :: xs => ownN s E x ++ ownL s E xs
end

/-! ## New instances -/

/-- Instances of a template that were created apart from the document; `H` are the settled async expressions. A boundary
    shows its content if and only if nothing that the content waits for is pending. -/
inductive New (E : Out) (H : Name → Prop) : List Node → List Inst → Prop where
  | nil : New E H [] []
  | text {p ns i j s sl is} : Slots E H p sl → (runs sl = [] → s = join sl) → New E H ns is → New E H (.text p :: ns) (.text i j s sl :: is)
  | el {t ats cs ns i as sl ks is} : ASlotsOk E H ats sl → (aruns sl = [] → as = ajoin sl) → New E H cs ks → New E H ns is →
      New E H (.el t ats cs :: ns) (.el i t as sl ks :: is)
  | known {v b ns o c ks is} : New E H (b v) ks → New E H ns is → New E H (.block (.known v) b :: ns) (.grp o c bO ks :: is)
  | done {a b ns o c ks is} : H a → New E H (b (E a)) ks → New E H ns is → New E H (.block (.wait a) b :: ns) (.grp o c bO ks :: is)
  | wait {a b ns o c is} : New E H ns is → New E H (.block (.wait a) b :: ns) (.wait o c a b :: is)
  | apart {sn ct ns o c ks ms is} : New E H sn ks → New E H ct ms → pendL ms ≠ [] → New E H ns is →
      New E H (.boundary sn ct :: ns) (.apart o c ks ms :: is)
  | shown {sn ct ns o c ms is} : New E H ct ms → pendL ms = [] → New E H ns is → New E H (.boundary sn ct :: ns) (.grp o c pO ms :: is)

/-- What new content shows in the document when nothing that it waits for is pending (sec-createboundarycontent); `H` are the settled async
    expressions and `R` the pending runs. A boundary in it shows its `pending` snippet only while an async expression of its own content is
    pending, and otherwise its content, and then every async expression that this content waits for has settled. -/
inductive Shows (E : Out) (H R : Name → Prop) : List Node → List D → Prop where
  | nil : Shows E H R [] []
  | text {p ns ds} : Shows E H R ns ds → Shows E H R (.text p :: ns) (.comment tO :: .text (textE E p) :: ds)
  | el {t ats cs ns ks ds} : Shows E H R cs ks → Shows E H R ns ds → Shows E H R (.el t ats cs :: ns) (.element .html t (attrsE E ats) [] ks :: ds)
  | block {e b ns ks ds} : Shows E H R (b (e.val E)) ks → Shows E H R ns ds → Shows E H R (.block e b :: ns) (.comment bO :: ks ++ .comment bC :: ds)
  | pending {sn ct ns ks ds} : (∃ a, R a ∧ a ∈ ownL true E ct) → (∀ a ∈ ownL false E sn, H a) → Shows E H R sn ks → Shows E H R ns ds →
      Shows E H R (.boundary sn ct :: ns) (.comment pO :: ks ++ .comment bC :: ds)
  | content {sn ct ns ks ds} : (∀ a ∈ ownL false E ct, H a) → Shows E H R ct ks → Shows E H R ns ds →
      Shows E H R (.boundary sn ct :: ns) (.comment pO :: ks ++ .comment bC :: ds)

theorem mkL_new (E : Out) (H : Name → Prop) : ∀ (ns : List Node) (n : Nat), New E H ns (mkL ns n).1 := by
  intro ns
  induction ns using Node.ind with
  | nil => intro n; exact .nil
  | text p ns ih => intro n; exact .text (slots_new E H p) (fun h => by simp [first, h]) (ih _)
  | el t ats cs ns h ih => intro n; exact .el (aslots_new E H ats) (fun h => by simp [h]) (h _) (ih _)
  | block e b ns h ih =>
    intro n
    cases e with
    | known v => exact .known (h _ _) (ih _)
    | wait a => exact .wait (ih _)
  | boundary sn ct ns h g ih =>
    intro n
    simp only [mkL, mkN]
    split
    · rename_i hp; exact .shown (g _) hp (ih _)
    · rename_i hp; exact .apart (h _) (g _) hp (ih _)

theorem New.settled {E : Out} {H : Name → Prop} {ns : List Node} {is : List Inst} (h : New E H ns is) :
    pendL is = [] → ∀ a ∈ ownL false E ns, H a := by
  induction h with
  | nil => intro _; simp [ownL]
  | text h1 _ _ ih =>
    intro hp a m; simp only [pendL, pend, List.append_eq_nil_iff] at hp
    simp only [ownL, ownN, List.mem_append] at m
    exact m.elim ((slots_done h1 hp.1).2 a) (ih hp.2 a)
  | el h1 _ _ _ h3 ih =>
    intro hp a m; simp only [pendL, pend, List.append_eq_nil_iff] at hp
    simp only [ownL, ownN, List.mem_append] at m
    exact m.elim (fun m => m.elim ((aslots_done h1 hp.1.1).2 a) (h3 hp.1.2 a)) (ih hp.2 a)
  | known _ _ h3 ih =>
    intro hp a m; simp only [pendL, pend, List.append_eq_nil_iff] at hp
    simp only [ownL, ownN, List.mem_append] at m
    exact m.elim (h3 hp.1 a) (ih hp.2 a)
  | done h1 _ _ h3 ih =>
    intro hp a m; simp only [pendL, pend, List.append_eq_nil_iff] at hp
    simp only [ownL, ownN, List.mem_append, List.mem_cons] at m
    exact m.elim (fun m => m.elim (fun e => e ▸ h1) (h3 hp.1 a)) (ih hp.2 a)
  | wait => intro hp; simp [pendL, pend] at hp
  | apart _ _ _ _ _ _ ih =>
    intro hp a m; simp only [pendL, pend, List.append_eq_nil_iff] at hp
    simp only [ownL, ownN, List.mem_append] at m
    exact m.elim (fun m => by simp at m) (ih hp.2 a)
  | shown _ _ _ _ ih =>
    intro hp a m; simp only [pendL, pend, List.append_eq_nil_iff] at hp
    simp only [ownL, ownN, List.mem_append] at m
    exact m.elim (fun m => by simp at m) (ih hp.2 a)

theorem New.waiting {E : Out} {H : Name → Prop} {ns : List Node} {is : List Inst} (h : New E H ns is) :
    ∀ a ∈ pendL is, a ∈ ownL true E ns := by
  induction h with
  | nil => simp [pendL]
  | text h1 _ _ ih =>
    intro a m; simp only [pendL, pend, ownL, ownN, List.mem_append] at m ⊢; exact m.imp (slots_runs h1 a) (ih a)
  | el h1 _ _ _ h3 ih =>
    intro a m; simp only [pendL, pend, ownL, ownN, List.mem_append] at m ⊢; exact m.imp (·.imp (aslots_runs h1 a) (h3 a)) (ih a)
  | known _ _ h3 ih => intro a m; simp only [pendL, pend, ownL, ownN, List.mem_append] at m ⊢; exact m.imp (h3 a) (ih a)
  | done _ _ _ h3 ih =>
    intro a m; simp only [pendL, pend, ownL, ownN, List.mem_append] at m ⊢; exact m.imp (fun m => .tail _ (h3 a m)) (ih a)
  | wait _ ih =>
    intro a m; simp only [pendL, pend, ownL, ownN, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m ⊢; exact m.imp .inl (ih a)
  | apart _ _ _ _ h3 _ ih => intro a m; simp only [pendL, pend, ownL, ownN, List.mem_append, ite_true] at m ⊢; exact m.imp (h3 a) (ih a)
  | shown _ h2 _ _ ih => intro a m; simp only [pendL, pend, ownL, ownN, List.mem_append, h2] at m ⊢; exact m.imp (by simp) (ih a)

theorem pend_all : ∀ is, ∀ a ∈ pendL is, a ∈ allL is := by
  intro is
  induction is using Inst.ind with
  | nil => simp [pendL]
  | text i j s sl is ih => intro a; simp only [pendL, pend, allL, allN, List.mem_append]; exact Or.imp id (ih a)
  | el i t as sl cs is h ih => intro a; simp only [pendL, pend, allL, allN, List.mem_append]; exact Or.imp (Or.imp id (h a)) (ih a)
  | grp o c m cs is h ih => intro a; simp only [pendL, pend, allL, allN, List.mem_append]; exact Or.imp (h a) (ih a)
  | held o c a b X is ih => intro a; simp only [pendL, pend, allL, allN, List.mem_append]; exact Or.imp id (ih a)
  | wait o c a b is ih => intro a; simp only [pendL, pend, allL, allN, List.mem_append]; exact Or.imp id (ih a)
  | todo o c ks ct is h ih => intro a; simp only [pendL, pend, allL, allN, List.mem_append]; exact Or.imp (h a) (ih a)
  | apart o c ks ms is h _ ih => intro a; simp only [pendL, pend, allL, allN, List.mem_append]; exact Or.imp (fun m => .inl (h a m)) (ih a)

/-- New content for which nothing is pending shows its template, and each boundary in it its snippet or its content (`Shows`). -/
theorem New.shows {E : Out} {H R : Name → Prop} {ns : List Node} {is : List Inst} (h : New E H ns is) :
    (∀ a ∈ allL is, R a) → pendL is = [] → Shows E H R ns (erL (viewL is)) := by
  induction h with
  | nil => intro _ _; exact .nil
  | text h1 h2 _ ih =>
    intro hr hp; simp only [allL, allN, List.mem_append] at hr; simp only [pendL, pend, List.append_eq_nil_iff] at hp
    simp only [viewL, view, List.cons_append, List.nil_append, erL, er, h2 hp.1, (slots_done h1 hp.1).1]
    exact .text (ih (fun a m => hr a (.inr m)) hp.2)
  | el h1 h2 _ _ h3 ih =>
    intro hr hp; simp only [allL, allN, List.mem_append] at hr; simp only [pendL, pend, List.append_eq_nil_iff] at hp
    simp only [viewL, view, List.cons_append, List.nil_append, erL, er, h2 hp.1.1, (aslots_done h1 hp.1.1).1]
    exact .el (h3 (fun a m => hr a (.inl (.inr m))) hp.1.2) (ih (fun a m => hr a (.inr m)) hp.2)
  | known _ _ h3 ih =>
    intro hr hp; simp only [allL, allN, List.mem_append] at hr; simp only [pendL, pend, List.append_eq_nil_iff] at hp
    simp only [viewL, view, List.cons_append, List.append_assoc, List.nil_append, erL, er, erL_append]
    exact .block (h3 (fun a m => hr a (.inl m)) hp.1) (ih (fun a m => hr a (.inr m)) hp.2)
  | done _ _ _ h3 ih =>
    intro hr hp; simp only [allL, allN, List.mem_append] at hr; simp only [pendL, pend, List.append_eq_nil_iff] at hp
    simp only [viewL, view, List.cons_append, List.append_assoc, List.nil_append, erL, er, erL_append]
    exact .block (h3 (fun a m => hr a (.inl m)) hp.1) (ih (fun a m => hr a (.inr m)) hp.2)
  | wait => intro _ hp; simp [pendL, pend] at hp
  | @apart _ _ _ _ _ _ ms _ h1 h4 hn _ h3 _ ih =>
    intro hr hp; simp only [allL, allN, List.mem_append] at hr; simp only [pendL, pend, List.append_eq_nil_iff] at hp
    obtain ⟨a, m⟩ := List.exists_mem_of_ne_nil _ hn
    simp only [viewL, view, List.cons_append, List.append_assoc, List.nil_append, erL, er, erL_append]
    exact .pending ⟨a, hr a (.inl (.inr (pend_all _ a m))), h4.waiting a m⟩ (h1.settled hp.1) (h3 (fun a m => hr a (.inl (.inl m))) hp.1)
      (ih (fun a m => hr a (.inr m)) hp.2)
  | shown h1 h2 _ h3 ih =>
    intro hr hp; simp only [allL, allN, List.mem_append] at hr; simp only [pendL, pend, List.append_eq_nil_iff] at hp
    simp only [viewL, view, List.cons_append, List.append_assoc, List.nil_append, erL, er, erL_append]
    exact .content (h1.settled h2) (h3 (fun a m => hr a (.inl m)) h2) (ih (fun a m => hr a (.inr m)) hp.2)

/-- When nothing is pending any more, new content is shown completely, with the content of all boundaries. -/
theorem New.full {E : Out} {H : Name → Prop} {ns : List Node} {is : List Inst} (h : New E H ns is) :
    allL is = [] → erL (viewL is) = fullL E ns := by
  induction h with
  | nil => intro _; rfl
  | text h1 h2 _ ih =>
    intro hp; simp only [allL, allN, List.append_eq_nil_iff] at hp
    simp [viewL, view, erL, er, h2 hp.1, (slots_done h1 hp.1).1, ih hp.2, fullL, fullN]
  | el h1 h2 _ _ h3 ih =>
    intro hp; simp only [allL, allN, List.append_eq_nil_iff] at hp
    simp [viewL, view, erL, er, h2 hp.1.1, (aslots_done h1 hp.1.1).1, h3 hp.1.2, ih hp.2, fullL, fullN]
  | known _ _ h3 ih =>
    intro hp; simp only [allL, allN, List.append_eq_nil_iff] at hp
    simp [viewL, view, erL, er, erL_append, h3 hp.1, ih hp.2, fullL, fullN, Ex.val]
  | done _ _ _ h3 ih =>
    intro hp; simp only [allL, allN, List.append_eq_nil_iff] at hp
    simp [viewL, view, erL, er, erL_append, h3 hp.1, ih hp.2, fullL, fullN, Ex.val]
  | wait => intro hp; simp [allL, allN] at hp
  | @apart _ _ _ _ _ _ ms _ _ _ hn _ _ _ _ =>
    intro hp; simp only [allL, allN, List.append_eq_nil_iff] at hp
    refine absurd (List.eq_nil_iff_forall_not_mem.2 fun a m => ?_) hn
    have := pend_all ms a m; simp [hp.1.2] at this
  | shown _ _ _ h3 ih =>
    intro hp; simp only [allL, allN, List.append_eq_nil_iff] at hp
    simp [viewL, view, erL, er, erL_append, h3 hp.1, ih hp.2, fullL, fullN]

theorem mkL_ids (ns : List Node) (n : Nat) : n ≤ (mkL ns n).2 ∧ ∀ x ∈ idsL (mkL ns n).1, n ≤ x :=
  ⟨(mkL_fresh ns n).1, fun x hx => ((mkL_fresh ns n).2.2 x hx).1⟩

/-- **A settlement in new content**: its instances are again those of the template, their nodes are new, there is no
    mismatch, and content that waits for nothing keeps waiting for nothing. -/
theorem setL_new {E : Out} {H : Name → Prop} (a : Name) {ns : List Node} {is : List Inst} (h : New E H ns is) :
    ∀ n, New E (also a H) ns (setL a (E a) is n).is ∧ (setL a (E a) is n).ok = true ∧ n ≤ (setL a (E a) is n).n ∧
      (pendL is = [] → pendL (setL a (E a) is n).is = []) ∧ ∀ m ≤ n, (∀ x ∈ idsL is, m ≤ x) → ∀ x ∈ idsL (setL a (E a) is n).is, m ≤ x := by
  induction h with
  | nil => intro n; exact ⟨.nil, rfl, Nat.le_refl _, fun _ => rfl, fun _ _ h => h⟩
  | @text p ns i j s sl is h1 h2 _ ih =>
    intro n
    have f := slots_fill a h1
    simp only [setL, setN]
    split
    · obtain ⟨g1, g2, g3, g4, g5⟩ := ih n
      refine ⟨.text f (fun _ => rfl) g1, by simp [g2], g3, ?_, ?_⟩
      · simp only [pendL, pend, List.append_eq_nil_iff]; exact fun hp => ⟨runs_fill a _ _ hp.1, g4 hp.2⟩
      · intro m hm hi x hx; simp only [idsL, idsI, List.mem_append] at hi hx
        exact hx.elim (fun hx => hi x (.inl hx)) (g5 m hm (fun x hx => hi x (.inr hx)) x)
    · rename_i hc
      obtain ⟨g1, g2, g3, g4, g5⟩ := ih n
      refine ⟨.text f (fun hr => Decidable.byContradiction fun hs => hc ⟨hr, hs⟩) g1, by simp [g2], g3, ?_, ?_⟩
      · simp only [pendL, pend, List.append_eq_nil_iff]; exact fun hp => ⟨runs_fill a _ _ hp.1, g4 hp.2⟩
      · intro m hm hi x hx; simp only [idsL, idsI, List.mem_append] at hi hx
        exact hx.elim (fun hx => hi x (.inl hx)) (g5 m hm (fun x hx => hi x (.inr hx)) x)
  | @el t ats cs ns i as sl ks is h1 h2 _ _ h3 ih =>
    intro n
    have f := aslots_fill a h1
    obtain ⟨k1, k2, k3, k4, k5⟩ := h3 n
    obtain ⟨g1, g2, g3, g4, g5⟩ := ih (setL a (E a) ks n).n
    have ids : ∀ m ≤ n, (∀ x ∈ idsL (.el i t as sl ks :: is), m ≤ x) → ∀ x ∈ (i :: idsL (setL a (E a) ks n).is) ++ idsL (setL a (E a) is (setL a (E a) ks n).n).is, m ≤ x := by
      intro m hm hi x hx; simp only [idsL, idsI, List.mem_append, List.mem_cons] at hi hx
      rcases hx with (rfl | hx) | hx
      · exact hi _ (.inl (.inl rfl))
      · exact k5 m hm (fun x hx => hi x (.inl (.inr hx))) x hx
      · exact g5 m (by omega) (fun x hx => hi x (.inr hx)) x hx
    simp only [setL, setN]
    split
    · refine ⟨.el f (fun _ => rfl) k1 g1, by simp [g2, k2], by first | omega | (simp only; omega), ?_, ids⟩
      simp only [pendL, pend, List.append_eq_nil_iff]; exact fun hp => ⟨⟨aruns_fill a _ _ hp.1.1, k4 hp.1.2⟩, g4 hp.2⟩
    · rename_i hc
      refine ⟨.el f (fun hr => Decidable.byContradiction fun hs => hc ⟨hr, hs⟩) k1 g1, by simp [g2, k2], by first | omega | (simp only; omega), ?_, ids⟩
      simp only [pendL, pend, List.append_eq_nil_iff]; exact fun hp => ⟨⟨aruns_fill a _ _ hp.1.1, k4 hp.1.2⟩, g4 hp.2⟩
  | @known v b ns o c ks is _ _ h3 ih =>
    intro n
    obtain ⟨k1, k2, k3, k4, k5⟩ := h3 n
    obtain ⟨g1, g2, g3, g4, g5⟩ := ih (setL a (E a) ks n).n
    refine ⟨.known k1 g1, by simp [setL, setN, g2, k2], by simp only [setL, setN]; omega, ?_, ?_⟩
    · simp only [setL, setN, pendL, pend, List.append_eq_nil_iff]; exact fun hp => ⟨k4 hp.1, g4 hp.2⟩
    · intro m hm hi x hx; have a1 := k5 m hm; have a2 := g5 m (by omega); simp only [setL, setN, idsL, idsI, List.mem_append, List.mem_cons] at hi hx; grind
  | @done w b ns o c ks is h1 _ _ h3 ih =>
    intro n
    obtain ⟨k1, k2, k3, k4, k5⟩ := h3 n
    obtain ⟨g1, g2, g3, g4, g5⟩ := ih (setL a (E a) ks n).n
    refine ⟨.done (.inr h1) k1 g1, by simp [setL, setN, g2, k2], by simp only [setL, setN]; omega, ?_, ?_⟩
    · simp only [setL, setN, pendL, pend, List.append_eq_nil_iff]; exact fun hp => ⟨k4 hp.1, g4 hp.2⟩
    · intro m hm hi x hx; have a1 := k5 m hm; have a2 := g5 m (by omega); simp only [setL, setN, idsL, idsI, List.mem_append, List.mem_cons] at hi hx; grind
  | @wait w b ns o c is _ ih =>
    intro n
    simp only [setL, setN]
    split
    · rename_i e; subst e
      obtain ⟨m1, m2⟩ := mkL_ids (b (E w)) n
      obtain ⟨g1, g2, g3, g4, g5⟩ := ih (mkL (b (E w)) n).2
      refine ⟨.done (.inl rfl) (mkL_new _ _ _ _) g1, by simp [g2], by first | omega | (simp only; omega), by simp [pendL, pend], ?_⟩
      intro m hm hi x hx; have a1 := m2 x; have a2 := g5 m (by omega); simp only [idsL, idsI, List.mem_append, List.mem_cons] at hi hx; grind
    · obtain ⟨g1, g2, g3, g4, g5⟩ := ih n
      refine ⟨.wait g1, by simp [g2], g3, by simp [pendL, pend], ?_⟩
      intro m hm hi x hx; have a2 := g5 m hm; simp only [idsL, idsI, List.mem_append, List.mem_cons] at hi hx; grind
  | @apart sn ct ns o c ks ms is _ _ _ _ h3 h4 ih =>
    intro n
    obtain ⟨k1, k2, k3, k4, k5⟩ := h3 n
    obtain ⟨l1, l2, l3, l4, l5⟩ := h4 (setL a (E a) ks n).n
    obtain ⟨g1, g2, g3, g4, g5⟩ := ih (setL a (E a) ms (setL a (E a) ks n).n).n
    simp only [setL, setN, reveal]
    split
    · rename_i hp
      refine ⟨.shown l1 hp g1, by simp [g2, k2, l2], by first | omega | (simp only; omega), ?_, ?_⟩
      · simp only [pendL, pend, List.append_eq_nil_iff]; exact fun h => ⟨hp, g4 h.2⟩
      · intro m hm hi x hx; have a1 := l5 m (by omega); have a2 := g5 m (by omega); simp only [idsL, idsI, List.mem_append, List.mem_cons] at hi hx; grind
    · rename_i hp
      refine ⟨.apart k1 l1 hp g1, by simp [g2, k2, l2], by first | omega | (simp only; omega), ?_, ?_⟩
      · simp only [pendL, pend, List.append_eq_nil_iff]; exact fun h => ⟨k4 h.1, g4 h.2⟩
      · intro m hm hi x hx; have a0 := k5 m hm; have a1 := l5 m (by omega); have a2 := g5 m (by omega); simp only [idsL, idsI, List.mem_append, List.mem_cons] at hi hx; grind
  | @shown sn ct ns o c ms is _ hp _ h3 ih =>
    intro n
    obtain ⟨k1, k2, k3, k4, k5⟩ := h3 n
    obtain ⟨g1, g2, g3, g4, g5⟩ := ih (setL a (E a) ms n).n
    refine ⟨.shown k1 (k4 hp) g1, by simp [setL, setN, g2, k2], by simp only [setL, setN]; omega, ?_, ?_⟩
    · simp only [setL, setN, pendL, pend, List.append_eq_nil_iff]; exact fun h => ⟨k4 h.1, g4 h.2⟩
    · intro m hm hi x hx; have a1 := k5 m hm; have a2 := g5 m (by omega); simp only [setL, setN, idsL, idsI, List.mem_append, List.mem_cons] at hi hx; grind

theorem New.noTodo {E : Out} {H : Name → Prop} {ns : List Node} {is : List Inst} (h : New E H ns is) : todoL is = false := by
  induction h <;> simp_all [todoL, todoN]

/-- The microtask does nothing where no boundary waits for it. -/
theorem micL_same : ∀ (is : List Inst) (n : Nat), todoL is = false → micL is n = ⟨is, n, [], true⟩ := by
  intro is
  induction is using Inst.ind with
  | nil => intro n _; rfl
  | text i j s sl is ih => intro n h; simp only [todoL, todoN, Bool.false_or] at h; simp [micL, micN, ih n h]
  | el i t as sl cs is h1 ih => intro n h; simp only [todoL, todoN, Bool.or_eq_false_iff] at h; simp [micL, micN, h1 n h.1, ih n h.2]
  | grp o c m cs is h1 ih => intro n h; simp only [todoL, todoN, Bool.or_eq_false_iff] at h; simp [micL, micN, h1 n h.1, ih n h.2]
  | held o c a b X is ih => intro n h; simp only [todoL, todoN, Bool.false_or] at h; simp [micL, micN, ih n h]
  | wait o c a b is ih => intro n h; simp only [todoL, todoN, Bool.false_or] at h; simp [micL, micN, ih n h]
  | todo o c ks ct is _ _ => intro n h; simp [todoL, todoN] at h
  | apart o c ks ms is h1 _ ih => intro n h; simp only [todoL, todoN, Bool.or_eq_false_iff] at h; simp [micL, micN, h1 n h.1.1, ih n h.2]

/-! ## Hydrated instances -/

/-- Instances of a template that came from the range of server nodes `X`. The nodes of the range are those of the instances, with
    the same identities, except in a boundary whose content is shown: that content is new (its identities are `n0` or more). An
    empty Text node is new too. A `held` block has its range as it was. -/
inductive Hyd (E : Out) (n0 : Nat) (H : Name → Prop) : List Node → List DN → List Inst → Prop where
  | nil : Hyd E n0 H [] [] []
  | text {p ns i j sl X is} : Slots E H p sl → textE E p ≠ [] → Hyd E n0 H ns X is →
      Hyd E n0 H (.text p :: ns) (.com i tO :: .text j (textE E p) :: X) (.text i j (textE E p) sl :: is)
  | empty {p ns i j sl X is} : Slots E H p sl → textE E p = [] → n0 ≤ j → Hyd E n0 H ns X is →
      Hyd E n0 H (.text p :: ns) (.com i tO :: X) (.text i j [] sl :: is)
  | el {t ats cs ns i sl Y X ks is} : ASlotsOk E H ats sl → Hyd E n0 H cs Y ks → Hyd E n0 H ns X is →
      Hyd E n0 H (.el t ats cs :: ns) (.el i t (attrsE E ats) Y :: X) (.el i t (attrsE E ats) sl ks :: is)
  | known {v b ns o c Y X ks is} : Hyd E n0 H (b v) Y ks → Hyd E n0 H ns X is →
      Hyd E n0 H (.block (.known v) b :: ns) (.com o bO :: Y ++ .com c bC :: X) (.grp o c bO ks :: is)
  | done {a b ns o c Y X ks is} : H a → Hyd E n0 H (b (E a)) Y ks → Hyd E n0 H ns X is →
      Hyd E n0 H (.block (.wait a) b :: ns) (.com o bO :: Y ++ .com c bC :: X) (.grp o c bO ks :: is)
  | held {a b ns o c Y X is} : Range E (b (E a)) Y → Hyd E n0 H ns X is →
      Hyd E n0 H (.block (.wait a) b :: ns) (.com o bO :: Y ++ .com c bC :: X) (.held o c a b Y :: is)
  | todo {sn ct ns o c Y X ks is} : Hyd E n0 H sn Y ks → Hyd E n0 H ns X is →
      Hyd E n0 H (.boundary sn ct :: ns) (.com o pO :: Y ++ .com c bC :: X) (.todo o c ks ct :: is)
  | apart {sn ct ns o c Y X ks ms is} : Hyd E n0 H sn Y ks → New E H ct ms → pendL ms ≠ [] → (∀ x ∈ idsL ms, n0 ≤ x) → Hyd E n0 H ns X is →
      Hyd E n0 H (.boundary sn ct :: ns) (.com o pO :: Y ++ .com c bC :: X) (.apart o c ks ms :: is)
  | shown {sn ct ns o c Y X ms is} : Range E sn Y → New E H ct ms → pendL ms = [] → (∀ x ∈ idsL ms, n0 ≤ x) → Hyd E n0 H ns X is →
      Hyd E n0 H (.boundary sn ct :: ns) (.com o pO :: Y ++ .com c bC :: X) (.grp o c pO ms :: is)

theorem Hyd.range {E : Out} {n0 : Nat} {H : Name → Prop} {ns : List Node} {X : List DN} {is : List Inst} (h : Hyd E n0 H ns X is) : Range E ns X := by
  induction h with
  | nil => exact .nil
  | text _ h _ ih => exact .text rfl h ih
  | empty _ h _ _ ih => exact .empty h ih
  | el _ _ _ h1 ih => exact .el h1 ih
  | known _ _ h1 ih => exact .block (e := .known _) h1 ih
  | done _ _ _ h1 ih => exact .block (e := .wait _) h1 ih
  | held h1 _ ih => exact .block (e := .wait _) h1 ih
  | todo _ _ h1 ih => exact .boundary h1 ih
  | apart _ _ _ _ _ h1 ih => exact .boundary h1 ih
  | shown h1 _ _ _ _ ih => exact .boundary h1 ih

/-- An operation that only adds an empty Text node, which HTML cannot express. -/
def Quiet (op : Op) : Prop := ∃ i n, op = .after i [.text n []]

mutual
/-- Whether a template has no boundary with a `pending` snippet that is reached with the values `E`. -/
def plainN (E : Out) : Node → Bool
  | .text _ => true
  | .el _ _ cs => plainL E cs
  | .block e b => plainL E (b (e.val E))
  | .boundary _ _ => false
/-- `plainN` for a list. -/
def plainL (E : Out) : List Node → Bool
  | [] => true
  | x :: xs => plainN E x && plainL E xs
end

theorem claimN_empty {p : List Part} {i n : Nat} {X : List DN} (h : noText X = true) : claimN (.text p) (.com i tO :: X) n =
    some ⟨.text i n (first (p.map slot)) (p.map slot), X, n + 1, [.after i [.text n (first (p.map slot))]]⟩ := by
  cases X with
  | nil => simp [claimN]
  | cons x X => cases x <;> simp_all [claimN, noText]

theorem first_empty {E : Out} {p : List Part} (h : textE E p = []) : first (p.map slot) = [] := by
  simp only [first]; split
  · rename_i hr; rw [(slots_done (slots_new E (fun _ => True) p) hr).1, h]
  · rfl

/-- **Hydration of the server output**: the range of a template is claimed up to its end, for every template and whatever follows it;
    there is no mismatch, and nothing is done except that empty Text nodes are added. -/
theorem claimL_range {E : Out} {n0 : Nat} (H : Name → Prop) {ns : List Node} {X : List DN} (h : Range E ns X) :
    ∀ (Z : List DN) (n : Nat), noText Z = true → n0 ≤ n → ∃ is n' ops, claimL ns (X ++ Z) n = some ⟨is, Z, n', ops⟩ ∧ n ≤ n' ∧
      Hyd E n0 H ns X is ∧ ∀ op ∈ ops, Quiet op := by
  induction h with
  | nil => intro Z n _ _; exact ⟨[], n, [], rfl, Nat.le_refl _, .nil, by simp⟩
  | @text p ns i j s X hs h0 _ ih =>
    intro Z n hz hn
    subst hs
    obtain ⟨is, n', ops, e, l, hy, q⟩ := ih Z n hz hn
    have hc : ¬(runs (p.map slot) = [] ∧ textE E p ≠ join (p.map slot)) := fun hr => hr.2 (slots_done (slots_new E H p) hr.1).1.symm
    exact ⟨.text i j (textE E p) (p.map slot) :: is, n', ops, by simp [claimL, claimN, hc, e], l, .text (slots_new E H p) h0 hy, q⟩
  | @empty p ns i X h0 hr ih =>
    intro Z n hz hn
    obtain ⟨is, n', ops, e, l, hy, q⟩ := ih Z (n + 1) hz (by omega)
    refine ⟨.text i n [] (p.map slot) :: is, n', .after i [.text n []] :: ops, ?_, by omega, .empty (slots_new E H p) h0 hn hy, ?_⟩
    · simp [claimL, claimN_empty (hr.notText hz), first_empty h0, e]
    · intro op m
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨i, n, rfl⟩
      · exact q op m
  | @el t ats cs ns i Y X _ _ h1 ih =>
    intro Z n hz hn
    obtain ⟨ks, n1, o1, e1, l1, k1, q1⟩ := h1 [] n rfl hn
    obtain ⟨is, n2, o2, e2, l2, k2, q2⟩ := ih Z n1 hz (by omega)
    have hc : ¬(aruns (aslot ats) = [] ∧ attrsE E ats ≠ ajoin (aslot ats)) := fun hr => hr.2 (aslots_done (aslots_new E H ats) hr.1).1.symm
    simp only [List.append_nil] at e1
    refine ⟨.el i t (attrsE E ats) (aslot ats) ks :: is, n2, o1 ++ o2, by simp [claimL, claimN, e1, hc, e2], by omega, .el (aslots_new E H ats) k1 k2, ?_⟩
    intro op m; exact (List.mem_append.1 m).elim (q1 op) (q2 op)
  | @block e b ns o c Y X hr _ h1 ih =>
    intro Z n hz hn
    cases e with
    | known v =>
      obtain ⟨ks, n1, o1, e1, l1, k1, q1⟩ := h1 (.com c bC :: (X ++ Z)) n rfl hn
      obtain ⟨is, n2, o2, e2, l2, k2, q2⟩ := ih Z n1 hz (by omega)
      simp only [Ex.val] at e1 k1
      refine ⟨.grp o c bO ks :: is, n2, o1 ++ o2, by simp [claimL, claimN, e1, e2], by omega, .known k1 k2, ?_⟩
      intro op m; exact (List.mem_append.1 m).elim (q1 op) (q2 op)
    | wait a =>
      obtain ⟨is, n2, o2, e2, l2, k2, q2⟩ := ih Z n hz hn
      have hc : cut 0 (Y ++ .com c bC :: (X ++ Z)) = some (Y, c, X ++ Z) := by
        rw [hr.balanced]; simp [cut, show ¬(bC = bO ∨ bC = pO) by decide]
      exact ⟨.held o c a b Y :: is, n2, o2, by simp [claimL, claimN, hc, e2], l2, .held hr k2, q2⟩
  | @boundary sn ct ns o c Y X _ _ h1 ih =>
    intro Z n hz hn
    obtain ⟨ks, n1, o1, e1, l1, k1, q1⟩ := h1 (.com c bC :: (X ++ Z)) n rfl hn
    obtain ⟨is, n2, o2, e2, l2, k2, q2⟩ := ih Z n1 hz (by omega)
    refine ⟨.todo o c ks ct :: is, n2, o1 ++ o2, by simp [claimL, claimN, e1, e2], by omega, .todo k1 k2, ?_⟩
    intro op m; exact (List.mem_append.1 m).elim (q1 op) (q2 op)

/-- **A settlement with the value of the server**: there is no mismatch, and the instances are again related to the same range of
    server nodes. Without boundaries that have a `pending` snippet, nothing is done except that empty Text nodes are added. -/
theorem setL_hyd {E : Out} {n0 : Nat} {H : Name → Prop} (a : Name) {ns : List Node} {X : List DN} {is : List Inst}
    (h : Hyd E n0 H ns X is) : ∀ n, n0 ≤ n → Hyd E n0 (also a H) ns X (setL a (E a) is n).is ∧ (setL a (E a) is n).ok = true ∧
      n ≤ (setL a (E a) is n).n ∧ (plainL E ns = true → ∀ op ∈ (setL a (E a) is n).ops, Quiet op) := by
  have app : ∀ {P Q : Prop} {o1 o2 : List Op}, (P → ∀ op ∈ o1, Quiet op) → (Q → ∀ op ∈ o2, Quiet op) → P ∧ Q → ∀ op ∈ o1 ++ o2, Quiet op :=
    fun h1 h2 hp op m => (List.mem_append.1 m).elim (h1 hp.1 op) (h2 hp.2 op)
  induction h with
  | nil => intro n _; exact ⟨.nil, rfl, Nat.le_refl _, by simp [setL]⟩
  | @text p ns i j sl X is h1 h0 _ ih =>
    intro n hn
    have f := slots_fill a h1
    have hc : ¬(runs (fill a (E a) sl) = [] ∧ textE E p ≠ join (fill a (E a) sl)) := fun hr => hr.2 (slots_done f hr.1).1.symm
    obtain ⟨g1, g2, g3, g4⟩ := ih n hn
    simp only [setL, setN, hc, ite_false]
    exact ⟨.text f h0 g1, by simp [g2], g3, by simpa [plainL, plainN] using g4⟩
  | @empty p ns i j sl X is h1 h0 hj _ ih =>
    intro n hn
    have f := slots_fill a h1
    have hc : ¬(runs (fill a (E a) sl) = [] ∧ [] ≠ join (fill a (E a) sl)) := fun hr => hr.2 ((slots_done f hr.1).1.trans h0).symm
    obtain ⟨g1, g2, g3, g4⟩ := ih n hn
    simp only [setL, setN, hc, ite_false]
    exact ⟨.empty f h0 hj g1, by simp [g2], g3, by simpa [plainL, plainN] using g4⟩
  | @el t ats cs ns i sl Y X ks is h1 _ _ h3 ih =>
    intro n hn
    have f := aslots_fill a h1
    have hc : ¬(aruns (afill a (E a) sl) = [] ∧ attrsE E ats ≠ ajoin (afill a (E a) sl)) := fun hr => hr.2 (aslots_done f hr.1).1.symm
    obtain ⟨k1, k2, k3, k4⟩ := h3 n hn
    obtain ⟨g1, g2, g3, g4⟩ := ih (setL a (E a) ks n).n (by omega)
    simp only [setL, setN, hc, ite_false]
    exact ⟨.el f k1 g1, by simp [g2, k2], by first | omega | (simp only; omega), by simp only [plainL, plainN, Bool.and_eq_true]; exact app k4 g4⟩
  | @known v b ns o c Y X ks is _ _ h3 ih =>
    intro n hn
    obtain ⟨k1, k2, k3, k4⟩ := h3 n hn
    obtain ⟨g1, g2, g3, g4⟩ := ih (setL a (E a) ks n).n (by omega)
    simp only [setL, setN]
    exact ⟨.known k1 g1, by simp [g2, k2], by first | omega | (simp only; omega), by simp only [plainL, plainN, Bool.and_eq_true]; exact app k4 g4⟩
  | @done w b ns o c Y X ks is h1 _ _ h3 ih =>
    intro n hn
    obtain ⟨k1, k2, k3, k4⟩ := h3 n hn
    obtain ⟨g1, g2, g3, g4⟩ := ih (setL a (E a) ks n).n (by omega)
    simp only [setL, setN]
    exact ⟨.done (.inr h1) k1 g1, by simp [g2, k2], by first | omega | (simp only; omega), by simp only [plainL, plainN, Bool.and_eq_true]; exact app k4 g4⟩
  | @held w b ns o c Y X is hr _ ih =>
    intro n hn
    simp only [setL, setN]
    by_cases e : w = a
    · subst e
      obtain ⟨ks, n1, o1, e1, l1, k1, q1⟩ := claimL_range (also w H) hr [] n rfl hn
      obtain ⟨g1, g2, g3, g4⟩ := ih n1 (by omega)
      simp only [List.append_nil] at e1
      simp only [ite_true, e1]
      exact ⟨.done (.inl rfl) k1 g1, by simp [g2], by first | omega | (simp only; omega), by simp only [plainL, plainN, Bool.and_eq_true]; exact app (fun _ => q1) g4⟩
    · obtain ⟨g1, g2, g3, g4⟩ := ih n hn
      simp only [e, ite_false]
      exact ⟨.held hr g1, by simp [g2], g3, by simp only [plainL, plainN, Bool.and_eq_true]; exact fun h => by simpa using g4 h.2⟩
  | @todo sn ct ns o c Y X ks is _ _ h3 ih =>
    intro n hn
    obtain ⟨k1, k2, k3, _⟩ := h3 n hn
    obtain ⟨g1, g2, g3, _⟩ := ih (setL a (E a) ks n).n (by omega)
    simp only [setL, setN]
    exact ⟨.todo k1 g1, by simp [g2, k2], by first | omega | (simp only; omega), by simp [plainL, plainN]⟩
  | @apart sn ct ns o c Y X ks ms is hy h4 _ hi _ h3 ih =>
    intro n hn
    obtain ⟨k1, k2, k3, _⟩ := h3 n hn
    obtain ⟨l1, l2, l3, _, l5⟩ := setL_new a h4 (setL a (E a) ks n).n
    obtain ⟨g1, g2, g3, _⟩ := ih (setL a (E a) ms (setL a (E a) ks n).n).n (by omega)
    simp only [setL, setN, reveal]
    split
    · rename_i hp
      exact ⟨.shown hy.range l1 hp (l5 n0 (by omega) hi) g1, by simp [g2, k2, l2], by first | omega | (simp only; omega), by simp [plainL, plainN]⟩
    · rename_i hp
      exact ⟨.apart k1 l1 hp (l5 n0 (by omega) hi) g1, by simp [g2, k2, l2], by first | omega | (simp only; omega), by simp [plainL, plainN]⟩
  | @shown sn ct ns o c Y X ms is hr h4 hp hi _ ih =>
    intro n hn
    obtain ⟨l1, l2, l3, l4, l5⟩ := setL_new a h4 n
    obtain ⟨g1, g2, g3, _⟩ := ih (setL a (E a) ms n).n (by omega)
    simp only [setL, setN]
    exact ⟨.shown hr l1 (l4 hp) (l5 n0 hn hi) g1, by simp [g2, l2], by first | omega | (simp only; omega), by simp [plainL, plainN]⟩

/-- **The microtask after hydration**: every boundary has created its content afterwards. -/
theorem micL_hyd {E : Out} {n0 : Nat} {H : Name → Prop} {ns : List Node} {X : List DN} {is : List Inst}
    (h : Hyd E n0 H ns X is) : ∀ n, n0 ≤ n → Hyd E n0 H ns X (micL is n).is ∧ (micL is n).ok = true ∧ n ≤ (micL is n).n ∧
      todoL (micL is n).is = false ∧ (plainL E ns = true → ∀ op ∈ (micL is n).ops, Quiet op) := by
  have app : ∀ {P Q : Prop} {o1 o2 : List Op}, (P → ∀ op ∈ o1, Quiet op) → (Q → ∀ op ∈ o2, Quiet op) → P ∧ Q → ∀ op ∈ o1 ++ o2, Quiet op :=
    fun h1 h2 hp op m => (List.mem_append.1 m).elim (h1 hp.1 op) (h2 hp.2 op)
  induction h with
  | nil => intro n _; exact ⟨.nil, rfl, Nat.le_refl _, rfl, by simp [micL]⟩
  | text h1 h0 _ ih =>
    intro n hn
    obtain ⟨g1, g2, g3, g5, g4⟩ := ih n hn
    simp only [micL, micN]
    exact ⟨.text h1 h0 g1, by simp [g2], g3, by simp [todoL, todoN, g5], by simpa [plainL, plainN] using g4⟩
  | empty h1 h0 hj _ ih =>
    intro n hn
    obtain ⟨g1, g2, g3, g5, g4⟩ := ih n hn
    simp only [micL, micN]
    exact ⟨.empty h1 h0 hj g1, by simp [g2], g3, by simp [todoL, todoN, g5], by simpa [plainL, plainN] using g4⟩
  | @el t ats cs ns i sl Y X ks is h1 _ _ h3 ih =>
    intro n hn
    obtain ⟨k1, k2, k3, k5, k4⟩ := h3 n hn
    obtain ⟨g1, g2, g3, g5, g4⟩ := ih (micL ks n).n (by omega)
    simp only [micL, micN]
    exact ⟨.el h1 k1 g1, by simp [g2, k2], by first | omega | (simp only; omega), by simp [todoL, todoN, g5, k5], by simp only [plainL, plainN, Bool.and_eq_true]; exact app k4 g4⟩
  | @known v b ns o c Y X ks is _ _ h3 ih =>
    intro n hn
    obtain ⟨k1, k2, k3, k5, k4⟩ := h3 n hn
    obtain ⟨g1, g2, g3, g5, g4⟩ := ih (micL ks n).n (by omega)
    simp only [micL, micN]
    exact ⟨.known k1 g1, by simp [g2, k2], by first | omega | (simp only; omega), by simp [todoL, todoN, g5, k5], by simp only [plainL, plainN, Bool.and_eq_true]; exact app k4 g4⟩
  | @done w b ns o c Y X ks is h1 _ _ h3 ih =>
    intro n hn
    obtain ⟨k1, k2, k3, k5, k4⟩ := h3 n hn
    obtain ⟨g1, g2, g3, g5, g4⟩ := ih (micL ks n).n (by omega)
    simp only [micL, micN]
    exact ⟨.done h1 k1 g1, by simp [g2, k2], by first | omega | (simp only; omega), by simp [todoL, todoN, g5, k5], by simp only [plainL, plainN, Bool.and_eq_true]; exact app k4 g4⟩
  | held hr _ ih =>
    intro n hn
    obtain ⟨g1, g2, g3, g5, g4⟩ := ih n hn
    simp only [micL, micN]
    exact ⟨.held hr g1, by simp [g2], g3, by simp [todoL, todoN, g5], by simp only [plainL, plainN, Bool.and_eq_true]; exact fun h => by simpa using g4 h.2⟩
  | @todo sn ct ns o c Y X ks is hy _ h3 ih =>
    intro n hn
    obtain ⟨k1, k2, k3, k5, _⟩ := h3 n hn
    obtain ⟨m1, m2⟩ := mkL_ids ct (micL ks n).n
    have mn := mkL_new E H ct (micL ks n).n
    obtain ⟨g1, g2, g3, g5, _⟩ := ih (mkL ct (micL ks n).n).2 (by omega)
    have hi : ∀ x ∈ idsL (mkL ct (micL ks n).n).1, n0 ≤ x := fun x hx => by have := m2 x hx; omega
    simp only [micL, micN, reveal]
    split
    · rename_i hp
      exact ⟨.shown hy.range mn hp hi g1, by simp [g2, k2], by first | omega | (simp only; omega), by simp [todoL, todoN, g5, mn.noTodo], by simp [plainL, plainN]⟩
    · rename_i hp
      exact ⟨.apart k1 mn hp hi g1, by simp [g2, k2], by first | omega | (simp only; omega), by simp [todoL, todoN, g5, k5, mn.noTodo], by simp [plainL, plainN]⟩
  | @apart sn ct ns o c Y X ks ms is hy h4 hp hi _ h3 ih =>
    intro n hn
    obtain ⟨k1, k2, k3, k5, _⟩ := h3 n hn
    obtain ⟨g1, g2, g3, g5, _⟩ := ih (micL ks n).n (by omega)
    simp only [micL, micN]
    exact ⟨.apart k1 h4 hp hi g1, by simp [g2, k2], by first | omega | (simp only; omega), by simp [todoL, todoN, g5, k5, h4.noTodo], by simp [plainL, plainN]⟩
  | @shown sn ct ns o c Y X ms is hr h4 hp hi _ ih =>
    intro n hn
    obtain ⟨g1, g2, g3, g5, _⟩ := ih n hn
    simp only [micL, micN, micL_same ms n h4.noTodo]
    exact ⟨.shown hr h4 hp hi g1, by simp [g2], g3, by simp [todoL, todoN, g5, h4.noTodo], by simp [plainL, plainN]⟩

/-- When nothing is pending any more and every boundary has created its content, the document shows the template completely. -/
theorem Hyd.full {E : Out} {n0 : Nat} {H : Name → Prop} {ns : List Node} {X : List DN} {is : List Inst} (h : Hyd E n0 H ns X is) :
    allL is = [] → todoL is = false → erL (viewL is) = fullL E ns := by
  induction h with
  | nil => intro _ _; rfl
  | text _ _ _ ih =>
    intro hp ht; simp only [allL, allN, List.append_eq_nil_iff] at hp; simp only [todoL, todoN, Bool.false_or] at ht
    simp [viewL, view, erL, er, ih hp.2 ht, fullL, fullN]
  | empty _ h0 _ _ ih =>
    intro hp ht; simp only [allL, allN, List.append_eq_nil_iff] at hp; simp only [todoL, todoN, Bool.false_or] at ht
    simp [viewL, view, erL, er, ih hp.2 ht, fullL, fullN, h0]
  | el _ _ _ h3 ih =>
    intro hp ht; simp only [allL, allN, List.append_eq_nil_iff] at hp; simp only [todoL, todoN, Bool.or_eq_false_iff] at ht
    simp [viewL, view, erL, er, h3 hp.1.2 ht.1, ih hp.2 ht.2, fullL, fullN]
  | known _ _ h3 ih =>
    intro hp ht; simp only [allL, allN, List.append_eq_nil_iff] at hp; simp only [todoL, todoN, Bool.or_eq_false_iff] at ht
    simp [viewL, view, erL, er, erL_append, h3 hp.1 ht.1, ih hp.2 ht.2, fullL, fullN, Ex.val]
  | done _ _ _ h3 ih =>
    intro hp ht; simp only [allL, allN, List.append_eq_nil_iff] at hp; simp only [todoL, todoN, Bool.or_eq_false_iff] at ht
    simp [viewL, view, erL, er, erL_append, h3 hp.1 ht.1, ih hp.2 ht.2, fullL, fullN, Ex.val]
  | held => intro hp; simp [allL, allN] at hp
  | todo => intro _ ht; simp [todoL, todoN] at ht
  | @apart _ _ _ _ _ _ _ _ ms _ _ _ hn _ _ _ _ =>
    intro hp; simp only [allL, allN, List.append_eq_nil_iff] at hp
    refine absurd (List.eq_nil_iff_forall_not_mem.2 fun a m => ?_) hn
    have := pend_all ms a m; simp [hp.1.2] at this
  | shown _ h4 _ _ _ ih =>
    intro hp ht; simp only [allL, allN, List.append_eq_nil_iff] at hp; simp only [todoL, todoN, Bool.or_eq_false_iff] at ht
    simp [viewL, view, erL, er, erL_append, h4.full hp.1, ih hp.2 ht.2, fullL, fullN]

end SvelteSSR.Pkg08Async10
