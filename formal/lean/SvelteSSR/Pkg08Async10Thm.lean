/-
  Annex D.7 (SvelteSSR), package 08-async-10: the theorems for async.hydrate.resolved and async.hydrate.pending
  (sec-async-hydration).

  `Page` is the hypothesis on the document: the target has the nodes that the browser makes of the server output, possibly among
  other nodes. `page_html` proves it for the parsed HTML. The events after `hydrate` are any list of microtasks and settlements in any order, of
  which `Same` says that each value is that of the server.
-/
import SvelteSSR.Pkg08Async10Shape

namespace SvelteSSR.Pkg08Async10

open SvelteRender.Pkg16SpecialElements06 (Val)
open Pkg16SpecialElements07 (DN Op D er erL idsT idsF homT homF homs touches markT markF pruneT pruneL numT numF tagText erL_map erL_append
  pruneL_append homs_append_ops idsF_append numF_spec)

/-! ## The page -/

/-- The target `D` before hydration: the nodes `X` that the browser made of the output for `ns`, between the markers `r` and `q` of the
    component, after the nodes `pre` and before the nodes `post`; `n` is above all identities. -/
structure Page (E : Out) (ns : List Node) (D : List DN) (n : Nat) (pre X post : List DN) (r q : Nat) : Prop where
  doc : D = pre ++ (.com r rO :: X ++ [.com q bC]) ++ post
  out : erL X = pruneL (srvL E ns)
  mark : ∀ i, .com i rO ∉ pre
  nd : (idsF D).Nodup
  lt : ∀ x ∈ idsF D, x < n

theorem er_doms (E : Out) : ∀ ns, erL (doms (pruneL (srvL E ns))) = pruneL (srvL E ns) := by
  have app : ∀ a b : List D, erL (doms (a ++ b)) = erL (doms a) ++ erL (doms b) := by
    intro a b; induction a with
    | nil => rfl
    | cons x a ih => simp [doms, erL, ih]
  intro ns
  induction ns using Node.ind with
  | nil => rfl
  | text p ns ih =>
    simp only [srvL, srvN, List.cons_append, List.nil_append, pruneL, pruneT]
    split <;> simp [doms, dom, erL, er, ih]
  | el t ats cs ns h ih => simp [srvL, srvN, pruneL, pruneT, doms, dom, erL, er, h, ih]
  | block e b ns h ih => simp [srvL, srvN, pruneL, pruneT, pruneL_append, doms, dom, erL, er, app, h, ih]
  | boundary sn ct ns h _ ih => simp [srvL, srvN, pruneL, pruneT, pruneL_append, doms, dom, erL, er, app, h, ih]

/-- **A target with the HTML of an awaited render is a `Page`**: the browser parses the serialized output, and each node gets an
    identity. The hypothesis is that the HTML parser accepts the elements where they are (`parse_serialize`). -/
theorem page_html (E : Out) (ns : List Node) (h : wfList .html (outOf E ns) = true) :
    ∃ X r q, Page E ns (target E ns).1 (target E ns).2 [] X [] r q := by
  have app : ∀ a b : List D, erL (doms (a ++ b)) = erL (doms a) ++ erL (doms b) := by
    intro a b; induction a with
    | nil => rfl
    | cons x a ih => simp [doms, erL, ih]
  have e : erL (target E ns).1 = .comment rO :: pruneL (srvL E ns) ++ .comment bC :: [] := by
    rw [target, parse_serialize _ h, (numF_spec _ 0).2.2.2, outOf, app]
    simp [doms, dom, erL, er, er_doms]
  obtain ⟨r, X, q, Z, e1, e2, e3⟩ := range_mark e
  have hz : Z = [] := by cases Z <;> simp_all [erL]
  subst hz
  exact ⟨X, r, q, by simp [e1], e2, by simp, (numF_spec _ 0).2.1, fun x hx => ((numF_spec _ 0).2.2.1 x hx).2⟩

/-- The settlements give the values that the server had: the condition of async.hydrate.resolved. -/
def Same (E : Out) (evs : List Ev) : Prop := ∀ a v, .settle a v ∈ evs → v = E a

/-- The async expressions that have settled. -/
def Settled (evs : List Ev) : Name → Prop := fun a => ∃ v, .settle a v ∈ evs

/-- The names of all pending runs of a page. -/
def World.runs (W : World) : List Name := allL W.is

/-- What is true of the page at every moment. -/
structure Inv (E : Out) (ns : List Node) (n0 : Nat) (pre X post : List DN) (r q : Nat) (H : Name → Prop) (W : World) : Prop where
  ok : W.ok = true
  doc : W.doc = pre ++ (.com r rO :: viewL W.is ++ [.com q bC]) ++ post
  hyd : Hyd E n0 H ns X W.is
  nd : (idsF pre ++ (r :: idsL W.is ++ [q]) ++ idsF post).Nodup
  lt : ∀ x ∈ idsF pre ++ (r :: idsL W.is ++ [q]) ++ idsF post, x < W.n
  le : n0 ≤ W.n
  log : plainL E ns = true → ∀ op ∈ W.log, Quiet op

/-- An update of the component is one of the target. -/
theorem Upd.target {pre post : List DN} {r q : Nat} {I I' : List Nat} {F F' : List DN} {n n' : Nat} {ops : List Op}
    (nd : (idsF pre ++ (r :: I ++ [q]) ++ idsF post).Nodup) (lt : ∀ x ∈ idsF pre ++ (r :: I ++ [q]) ++ idsF post, x < n)
    (s : ∀ x ∈ idsF F, x ∈ I) (h : Upd I F n ops I' F' n') :
    Upd (idsF pre ++ (r :: I ++ [q]) ++ idsF post) (pre ++ (.com r rO :: F ++ [.com q bC]) ++ post) n ops
      (idsF pre ++ (r :: I' ++ [q]) ++ idsF post) (pre ++ (.com r rO :: F' ++ [.com q bC]) ++ post) n' := by
  have nd1 := (List.nodup_append.1 nd).1
  have lt1 : ∀ x ∈ idsF pre ++ (r :: I ++ [q]), x < n := fun x hx => lt x (List.mem_append_left _ hx)
  have nd2 := (List.nodup_append.1 nd1).2.1
  have lt2 : ∀ x ∈ r :: I ++ [q], x < n := fun x hx => lt1 x (List.mem_append_right _ hx)
  have h1 := Upd.between (m := rO) nd2 lt2 s h
  have s2 : ∀ x ∈ idsF (.com r rO :: F ++ [.com q bC]), x ∈ r :: I ++ [q] := by
    intro x hx; have := s x; simp only [List.cons_append, idsF, idsT, List.mem_append, List.mem_cons, idsF_append] at hx ⊢; grind
  have h2 := Upd.app nd1 lt1 s2 (.refl ⟨(List.nodup_append.1 nd1).1, fun x hx => lt1 x (List.mem_append_left _ hx), fun _ h => h⟩) h1
  have h3 := Upd.app nd lt (fun _ h => h) h2
    (.refl ⟨(List.nodup_append.1 nd).2.1, fun x hx => Nat.lt_of_lt_of_le (lt x (List.mem_append_right _ hx)) h2.le, fun _ h => h⟩)
  simpa using h3

theorem Inv.go {E : Out} {ns : List Node} {n0 : Nat} {pre X post : List DN} {r q : Nat} {H H' : Name → Prop} {W : World}
    (i : Inv E ns n0 pre X post r q H W) {c : Res (List Inst)} (u : Good W.is W.n → Chg W.is W.n c) (h : Hyd E n0 H' ns X c.is) (ok : c.ok = true)
    (l : plainL E ns = true → ∀ op ∈ c.ops, Quiet op) : Inv E ns n0 pre X post r q H' (W.go c) := by
  have g : Good W.is W.n := by
    have h1 := (List.nodup_append.1 (List.nodup_append.1 i.nd).1).2.1
    exact mid h1 fun x hx => i.lt x (List.mem_append_left _ (List.mem_append_right _ hx))
  have t := Upd.target i.nd i.lt (view_ids _) (u g)
  have o := t.good ⟨i.nd, i.lt, by
    intro x hx; have := view_ids W.is x
    simp only [List.cons_append, idsF, idsT, List.mem_append, List.mem_cons, idsF_append] at hx ⊢; grind⟩
  refine ⟨by simp [World.go, i.ok, ok], ?_, h, o.nd, o.lt, Nat.le_trans i.le t.le, ?_⟩
  · simp only [World.go, i.doc]; exact t.shp
  · intro p op m
    simp only [World.go, List.mem_append] at m
    exact m.elim (i.log p op) (l p op)

theorem findRoot_mid {pre X : List DN} {r : Nat} (h : ∀ i, .com i rO ∉ pre) : findRoot (pre ++ .com r rO :: X) = some X := by
  induction pre with
  | nil => simp [findRoot]
  | cons x pre ih =>
    have h' : ∀ i, .com i rO ∉ pre := fun i m => h i (.tail _ m)
    cases x with
    | com i m =>
      have : m ≠ rO := fun e => h i (e ▸ .head _)
      simp [findRoot, this, ih h']
    | _ => simp [findRoot, ih h']

/-- What `hydrate` has done when it returns: there is no mismatch, and only empty Text nodes are new. -/
theorem hydrate_inv {E : Out} {ns : List Node} {D : List DN} {n : Nat} {pre X post : List DN} {r q : Nat} (p : Page E ns D n pre X post r q)
    (H : Name → Prop) : Inv E ns n pre X post r q H (hydrate ns D n) ∧ ∀ op ∈ (hydrate ns D n).log, Quiet op := by
  obtain ⟨is, n', ops, e, l, hy, qu⟩ := claimL_range (n0 := n) H (range_of E ns X p.out) (.com q bC :: post) n rfl (Nat.le_refl _)
  have ed : D = pre ++ .com r rO :: (X ++ .com q bC :: post) := by simp [p.doc]
  have hw : hydrate ns D n = ⟨homs ops D, is, n', ops, true⟩ := by
    have f : findRoot D = some (X ++ .com q bC :: post) := by rw [ed]; exact findRoot_mid p.mark
    simp only [hydrate, f, e, ite_true]
  obtain ⟨Y, e1, u⟩ := claimL_upd _ _ _ _ e
  obtain rfl : X = Y := List.append_cancel_right e1
  have ei : idsF D = idsF pre ++ (r :: idsF X ++ [q]) ++ idsF post := by simp [p.doc, idsF_append, idsF, idsT]
  have nd := p.nd; have lt := p.lt
  rw [ei] at nd lt
  have g := mid (List.nodup_append.1 (List.nodup_append.1 nd).1).2.1 fun x hx => lt x (List.mem_append_left _ (List.mem_append_right _ hx))
  have t := Upd.target nd lt (fun _ h => h) (u ⟨g.1, g.2, fun _ h => h⟩)
  have o := t.good ⟨nd, lt, fun x hx => by rw [← p.doc, ei] at hx; exact hx⟩
  rw [hw]
  exact ⟨⟨rfl, by rw [p.doc]; exact t.shp, hy, o.nd, o.lt, l, fun _ => qu⟩, qu⟩

theorem Inv.step {E : Out} {ns : List Node} {n0 : Nat} {pre X post : List DN} {r q : Nat} {H : Name → Prop} {W : World}
    (i : Inv E ns n0 pre X post r q H W) (a : Name) : Inv E ns n0 pre X post r q (also a H) (W.step (.settle a (E a))) := by
  obtain ⟨h1, h2, _, h4⟩ := setL_hyd a i.hyd W.n i.le
  exact i.go (setL_upd a (E a) W.is W.n) h1 h2 h4

theorem Inv.micro {E : Out} {ns : List Node} {n0 : Nat} {pre X post : List DN} {r q : Nat} {H : Name → Prop} {W : World}
    (i : Inv E ns n0 pre X post r q H W) : Inv E ns n0 pre X post r q H (W.step .micro) ∧ todoL (W.step .micro).is = false := by
  obtain ⟨h1, h2, _, h5, h4⟩ := micL_hyd i.hyd W.n i.le
  exact ⟨i.go (micL_upd W.is W.n) h1 h2 h4, h5⟩

theorem run_snoc (W : World) (evs : List Ev) (e : Ev) : W.run (evs ++ [e]) = (W.run evs).step e := by simp [World.run]

theorem run_append (W : World) (a b : List Ev) : W.run (a ++ b) = (W.run a).run b := by simp [World.run]

/-- Induction on lists from the end. -/
theorem snocInd {α : Type} {P : List α → Prop} (nil : P []) (snoc : ∀ l x, P l → P (l ++ [x])) (l : List α) : P l := by
  have : ∀ l : List α, P l.reverse := by
    intro l; induction l with
    | nil => exact nil
    | cons x l ih => rw [List.reverse_cons]; exact snoc _ _ ih
  simpa using this l.reverse

/-- **The page at every moment**: after `hydrate` and any events with the values of the server. -/
theorem run_inv {E : Out} {ns : List Node} {D : List DN} {n : Nat} {pre X post : List DN} {r q : Nat} (p : Page E ns D n pre X post r q)
    (evs : List Ev) : Same E evs → Inv E ns n pre X post r q (Settled evs) ((hydrate ns D n).run evs) := by
  induction evs using snocInd with
  | nil => intro _; exact (hydrate_inv p _).1
  | snoc evs e ih =>
    intro s
    have i := ih fun a v m => s a v (List.mem_append_left _ m)
    rw [run_snoc]
    cases e with
    | micro =>
      have : Settled (evs ++ [.micro]) = Settled evs := by funext a; simp [Settled]
      rw [this]; exact i.micro.1
    | settle a v =>
      obtain rfl := s a v (by simp)
      have : Settled (evs ++ [.settle a (E a)]) = also a (Settled evs) := by
        funext b
        simp only [Settled, List.mem_append, List.mem_singleton, Ev.settle.injEq, eq_iff_iff]
        constructor
        · rintro ⟨v, h | ⟨h, _⟩⟩
          · exact .inr ⟨v, h⟩
          · exact .inl h
        · rintro (rfl | ⟨v, h⟩)
          · exact ⟨_, .inr ⟨rfl, rfl⟩⟩
          · exact ⟨v, .inl h⟩
      rw [this]; exact i.step a

/-! ## No node is removed, changed or replaced -/

theorem markF_append : ∀ (F G : List DN), markF (F ++ G) = markF F ++ markF G
  | [], _ => rfl
  | x :: F, G => by simp [markF, markF_append F G]

theorem quiet_at (i n k : Nat) (x : DN) : markF (Op.at_ (.after i [.text n []]) k x) = markT x := by
  simp only [Op.at_]; split <;> simp [markF, markT]

mutual
theorem quietT (i n : Nat) : ∀ x, markF (homT (.after i [.text n []]) x) = markT x
  | .text k s => by simp only [homT, quiet_at]; rfl
  | .com k s => by simp only [homT, quiet_at]
  | .el k t as cs => by simp only [homT, quiet_at, markT, quietF i n cs, Op.ats]
theorem quietF (i n : Nat) : ∀ F, markF (homF (.after i [.text n []]) F) = markF F
  | [] => rfl
  | x :: F => by simp only [homF, markF_append, quietT i n x, quietF i n F, markF]
end

/-- Operations that only add empty Text nodes leave every element and every Text node with data: the same nodes with the same
    attributes and data, in the same tree. -/
theorem quiet_keeps : ∀ (ops : List Op) (F : List DN), (∀ op ∈ ops, Quiet op) → markF (homs ops F) = markF F
  | [], _, _ => rfl
  | op :: ops, F, h => by
    obtain ⟨i, n, rfl⟩ := h _ (.head _)
    rw [Pkg16SpecialElements07.homs_cons, quiet_keeps ops _ fun op m => h op (.tail _ m), quietF]

theorem hydrate_log (ns : List Node) (D : List DN) (n : Nat) : (hydrate ns D n).doc = homs (hydrate ns D n).log D := by
  unfold hydrate
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem step_log {D : List DN} {W : World} (h : W.doc = homs W.log D) (e : Ev) : (W.step e).doc = homs (W.step e).log D := by
  cases e <;> simp [World.step, World.go, h, homs_append_ops]

/-- The document is what the operations of the log make of the document before hydration. -/
theorem run_log (ns : List Node) (D : List DN) (n : Nat) (evs : List Ev) :
    ((hydrate ns D n).run evs).doc = homs ((hydrate ns D n).run evs).log D := by
  induction evs using snocInd with
  | nil => exact hydrate_log ns D n
  | snoc evs e ih => rw [run_snoc]; exact step_log ih e

theorem plain_full (E : Out) : ∀ ns, plainL E ns = true → fullL E ns = srvL E ns := by
  intro ns
  induction ns using Node.ind with
  | nil => intro _; rfl
  | text p ns ih => intro h; simp only [plainL, plainN, Bool.true_and] at h; simp [fullL, fullN, srvL, srvN, ih h]
  | el t ats cs ns h1 ih => intro h; simp only [plainL, plainN, Bool.and_eq_true] at h; simp [fullL, fullN, srvL, srvN, ih h.2, h1 h.1]
  | block e b ns h1 ih => intro h; simp only [plainL, plainN, Bool.and_eq_true] at h; simp [fullL, fullN, srvL, srvN, ih h.2, h1 _ h.1]
  | boundary sn ct ns _ _ _ => intro h; simp [plainL, plainN] at h

theorem Hyd.plain {E : Out} {n0 : Nat} {H : Name → Prop} {ns : List Node} {X : List DN} {is : List Inst} (h : Hyd E n0 H ns X is) :
    plainL E ns = true → todoL is = false := by
  induction h with
  | nil => intro _; rfl
  | text _ _ _ ih => intro h; simp only [plainL, plainN, Bool.true_and] at h; simp [todoL, todoN, ih h]
  | empty _ _ _ _ ih => intro h; simp only [plainL, plainN, Bool.true_and] at h; simp [todoL, todoN, ih h]
  | el _ _ _ h1 ih => intro h; simp only [plainL, plainN, Bool.and_eq_true] at h; simp [todoL, todoN, ih h.2, h1 h.1]
  | known _ _ h1 ih => intro h; simp only [plainL, plainN, Bool.and_eq_true] at h; simp [todoL, todoN, ih h.2, h1 h.1]
  | done _ _ _ h1 ih => intro h; simp only [plainL, plainN, Bool.and_eq_true] at h; simp [todoL, todoN, ih h.2, h1 h.1]
  | held _ _ ih => intro h; simp only [plainL, plainN, Bool.and_eq_true] at h; simp [todoL, todoN, ih h.2]
  | todo => intro h; simp [plainL, plainN] at h
  | apart => intro h; simp [plainL, plainN] at h
  | shown => intro h; simp [plainL, plainN] at h

/-! ## What the document shows at a moment -/

/-- The range `Y` of the document, compared with the server-rendered range `X` of the template `ns`: `H` are the settled async expressions, `R` the
    pending runs, and `first` says that the microtask that creates the content of boundaries is still to come.

    * Texts and elements are the server's nodes; only an empty text can have a new Text node (`empty`).
    * A block whose async expression is pending has its range as the server rendered it (`later`); when it has settled, the content
      is hydrated in the same way (`block`).
    * A boundary shows its hydrated `pending` snippet as long as an async expression of its content is pending (`snippet`), and otherwise
      its content, which has only new nodes, and then every async expression that the content waits for has settled (`content`). The same
      holds for each boundary in that content (`Shows`). -/
inductive Now (E : Out) (n0 : Nat) (H R : Name → Prop) (first : Prop) : List Node → List DN → List DN → Prop where
  | nil : Now E n0 H R first [] [] []
  | text {p ns i j X Y} : Now E n0 H R first ns X Y →
      Now E n0 H R first (.text p :: ns) (.com i tO :: .text j (textE E p) :: X) (.com i tO :: .text j (textE E p) :: Y)
  | empty {p ns i j X Y} : textE E p = [] → n0 ≤ j → Now E n0 H R first ns X Y →
      Now E n0 H R first (.text p :: ns) (.com i tO :: X) (.com i tO :: .text j [] :: Y)
  | el {t ats cs ns i S T X Y} : Now E n0 H R first cs S T → Now E n0 H R first ns X Y →
      Now E n0 H R first (.el t ats cs :: ns) (.el i t (attrsE E ats) S :: X) (.el i t (attrsE E ats) T :: Y)
  | block {e b ns o c S T X Y} : (∀ a, e = .wait a → H a) → Now E n0 H R first (b (e.val E)) S T → Now E n0 H R first ns X Y →
      Now E n0 H R first (.block e b :: ns) (.com o bO :: S ++ .com c bC :: X) (.com o bO :: T ++ .com c bC :: Y)
  | later {a b ns o c S X Y} : R a → erL S = pruneL (srvL E (b (E a))) → Now E n0 H R first ns X Y →
      Now E n0 H R first (.block (.wait a) b :: ns) (.com o bO :: S ++ .com c bC :: X) (.com o bO :: S ++ .com c bC :: Y)
  | snippet {sn ct ns o c S T X Y} : (first ∨ ∃ a, R a ∧ a ∈ ownL true E ct) → Now E n0 H R first sn S T → Now E n0 H R first ns X Y →
      Now E n0 H R first (.boundary sn ct :: ns) (.com o pO :: S ++ .com c bC :: X) (.com o pO :: T ++ .com c bC :: Y)
  | content {sn ct ns o c S T X Y} : erL S = pruneL (srvL E sn) → Shows E H R ct (erL T) → (∀ x ∈ idsF T, n0 ≤ x) →
      (∀ a ∈ ownL false E ct, H a) → Now E n0 H R first ns X Y →
      Now E n0 H R first (.boundary sn ct :: ns) (.com o pO :: S ++ .com c bC :: X) (.com o pO :: T ++ .com c bC :: Y)

theorem Hyd.now {E : Out} {n0 : Nat} {H R : Name → Prop} {first : Prop} {ns : List Node} {X : List DN} {is : List Inst} (h : Hyd E n0 H ns X is) :
    (∀ a ∈ allL is, R a) → (todoL is = true → first) → Now E n0 H R first ns X (viewL is) := by
  induction h with
  | nil => intro _ _; exact .nil
  | text _ _ _ ih =>
    intro hr ht; simp only [allL, allN, List.mem_append] at hr; simp only [todoL, todoN, Bool.false_or] at ht
    exact .text (ih (fun a m => hr a (.inr m)) ht)
  | empty _ h0 hj _ ih =>
    intro hr ht; simp only [allL, allN, List.mem_append] at hr; simp only [todoL, todoN, Bool.false_or] at ht
    exact .empty h0 hj (ih (fun a m => hr a (.inr m)) ht)
  | el _ _ _ h1 ih =>
    intro hr ht; simp only [allL, allN, List.mem_append] at hr; simp only [todoL, todoN, Bool.or_eq_true] at ht
    exact .el (h1 (fun a m => hr a (.inl (.inr m))) fun h => ht (.inl h)) (ih (fun a m => hr a (.inr m)) fun h => ht (.inr h))
  | known _ _ h1 ih =>
    intro hr ht; simp only [allL, allN, List.mem_append] at hr; simp only [todoL, todoN, Bool.or_eq_true] at ht
    simpa [viewL, view] using Now.block (e := .known _) (by simp) (h1 (fun a m => hr a (.inl m)) fun h => ht (.inl h)) (ih (fun a m => hr a (.inr m)) fun h => ht (.inr h))
  | done ha _ _ h1 ih =>
    intro hr ht; simp only [allL, allN, List.mem_append] at hr; simp only [todoL, todoN, Bool.or_eq_true] at ht
    simpa [viewL, view] using Now.block (e := .wait _) (by simpa using ha) (h1 (fun a m => hr a (.inl m)) fun h => ht (.inl h)) (ih (fun a m => hr a (.inr m)) fun h => ht (.inr h))
  | held h1 _ ih =>
    intro hr ht; simp only [allL, allN, List.mem_append, List.mem_singleton] at hr; simp only [todoL, todoN, Bool.false_or] at ht
    simpa [viewL, view] using Now.later (hr _ (.inl rfl)) h1.out (ih (fun a m => hr a (.inr m)) ht)
  | todo _ _ h1 ih =>
    intro hr ht; simp only [allL, allN, List.mem_append] at hr
    have f : first := ht (by simp [todoL, todoN])
    simpa [viewL, view] using Now.snippet (.inl f) (h1 (fun a m => hr a (.inl m)) fun _ => f) (ih (fun a m => hr a (.inr m)) fun _ => f)
  | @apart _ _ _ _ _ _ _ _ ms _ _ h4 hp _ _ h1 ih =>
    intro hr ht; simp only [allL, allN, List.mem_append] at hr; simp only [todoL, todoN, Bool.or_eq_true] at ht
    obtain ⟨a, m⟩ := List.exists_mem_of_ne_nil _ hp
    simpa [viewL, view] using Now.snippet (.inr ⟨a, hr a (.inl (.inr (pend_all _ a m))), h4.waiting a m⟩)
      (h1 (fun a m => hr a (.inl (.inl m))) fun h => ht (.inl (.inl h))) (ih (fun a m => hr a (.inr m)) fun h => ht (.inr h))
  | shown h1 h4 hp hi _ ih =>
    intro hr ht; simp only [allL, allN, List.mem_append] at hr; simp only [todoL, todoN, Bool.or_eq_true] at ht
    simpa [viewL, view] using Now.content h1.out (h4.shows (fun a m => hr a (.inl m)) hp) (fun x hx => hi x (view_ids _ x hx)) (h4.settled hp) (ih (fun a m => hr a (.inr m)) fun h => ht (.inr h))

/-! ## The requirements -/

/-- **async.hydrate.resolved.** A template has async expressions anywhere, and no boundary with a `pending` snippet; the page has the nodes of the
    awaited render. After `hydrate` and any events, when the async expressions settle in any order and at any time with the values
    of the server:

    * there was no hydration mismatch;
    * every operation on the document only added an empty Text node, so at each moment every element and every Text node with data of the
      whole target is the server's node, at its place in the tree, with its attributes and data;
    * the component's nodes in the document are the nodes of its instances, and when no run is pending, these are all of its template,
      which shows the server output. -/
theorem hydrate_resolved {E : Out} {ns : List Node} {D : List DN} {n : Nat} {pre X post : List DN} {r q : Nat} (p : Page E ns D n pre X post r q)
    (hb : plainL E ns = true) (evs : List Ev) (hs : Same E evs) :
    let W := (hydrate ns D n).run evs
    W.ok = true ∧ (∀ op ∈ W.log, Quiet op) ∧ markF W.doc = markF D ∧
      W.doc = pre ++ (.com r rO :: viewL W.is ++ [.com q bC]) ++ post ∧ (W.runs = [] → erL (viewL W.is) = srvL E ns) := by
  have i := run_inv p evs hs
  refine ⟨i.ok, i.log hb, ?_, i.doc, fun h => ?_⟩
  · rw [run_log]; exact quiet_keeps _ _ (i.log hb)
  · rw [i.hyd.full h (i.hyd.plain hb), plain_full E ns hb]

/-- **async.hydrate.resolved, with boundaries around or beside the content.** At every moment there was no mismatch, the other nodes of the target are there,
    and the range of the component is related by `Now` to the range that the server rendered: outside the content of boundaries with a `pending`
    snippet, the texts and elements are those of the server. -/
theorem hydrate_now {E : Out} {ns : List Node} {D : List DN} {n : Nat} {pre X post : List DN} {r q : Nat} (p : Page E ns D n pre X post r q)
    (evs : List Ev) (hs : Same E evs) :
    let W := (hydrate ns D n).run evs
    W.ok = true ∧ ∃ Y, W.doc = pre ++ (.com r rO :: Y ++ [.com q bC]) ++ post ∧
      Now E n (Settled evs) (· ∈ W.runs) (todoL W.is = true) ns X Y := by
  have i := run_inv p evs hs
  exact ⟨i.ok, _, i.doc, i.hyd.now (fun _ m => m) id⟩

/-- **async.hydrate.pending, first part: the snippet is hydrated.** When `hydrate` returns, every element and Text node with data of the target is the
    server's, those of the `pending` snippets included. -/
theorem hydrate_snippet {E : Out} {ns : List Node} {D : List DN} {n : Nat} {pre X post : List DN} {r q : Nat} (p : Page E ns D n pre X post r q) :
    (hydrate ns D n).ok = true ∧ markF (hydrate ns D n).doc = markF D := by
  obtain ⟨i, l⟩ := hydrate_inv p (fun _ => False)
  exact ⟨i.ok, by rw [hydrate_log]; exact quiet_keeps _ _ l⟩

/-- **async.hydrate.pending, second part: the content replaces the snippet once its async work has settled.** After the microtask that follows any events,
    a boundary shows its `pending` snippet only if an async expression of its content is pending (`Now.snippet` with `first` false); the snippet then
    has the server's nodes. Otherwise its place has the content, with new nodes, and every async expression that the content waits for has
    settled (`Now.content`). When no run is pending, every boundary shows its content. -/
theorem hydrate_pending {E : Out} {ns : List Node} {D : List DN} {n : Nat} {pre X post : List DN} {r q : Nat} (p : Page E ns D n pre X post r q)
    (evs : List Ev) (hs : Same E evs) :
    let W := (hydrate ns D n).run (evs ++ [.micro])
    W.ok = true ∧ ∃ Y, W.doc = pre ++ (.com r rO :: Y ++ [.com q bC]) ++ post ∧
      Now E n (Settled evs) (· ∈ W.runs) False ns X Y ∧ (W.runs = [] → erL Y = fullL E ns) := by
  have i := run_inv p evs hs
  rw [run_snoc]
  obtain ⟨j, t⟩ := i.micro
  exact ⟨j.ok, _, j.doc, j.hyd.now (fun _ m => m) (fun h => by rw [t] at h; cases h), fun h => j.hyd.full h t⟩

/-! ## Every order of settlement ends -/

mutual
/-- The number of runs that a template can start, with the values `E`. -/
def costN (E : Out) : Node → Nat
  | .text p => (waits p).length
  | .el _ ats cs => (awaits ats).length + costL E cs
  | .block (.known v) b => costL E (b v)
  | .block (.wait a) b => 1 + costL E (b (E a))
  | .boundary sn ct => costL E sn + costL E ct
/-- `costN` for a list. -/
def costL (E : Out) : List Node → Nat
  | [] => 0
  | x :: xs => costN E x + costL E xs
end

mutual
/-- The number of runs that are pending or can still be started. -/
def leftN (E : Out) : Inst → Nat
  | .text _ _ _ sl => (runs sl).length
  | .el _ _ _ sl cs => (aruns sl).length + leftL E cs
  | .grp _ _ _ cs => leftL E cs
  | .held _ _ a b _ => 1 + costL E (b (E a))
  | .wait _ _ a b => 1 + costL E (b (E a))
  | .todo _ _ ks ct => leftL E ks + costL E ct
  | .apart _ _ ks ms => leftL E ks + leftL E ms
/-- `leftN` for a list. -/
def leftL (E : Out) : List Inst → Nat
  | [] => 0
  | x :: xs => leftN E x + leftL E xs
end

theorem runs_slot : ∀ p, runs (p.map slot) = waits p
  | [] => rfl
  | .txt _ :: ps => by simp [slot, runs, waits, runs_slot ps]
  | .tag (.known _) :: ps => by simp [slot, runs, waits, runs_slot ps]
  | .tag (.wait _) :: ps => by simp [slot, runs, waits, runs_slot ps]

theorem aruns_slot : ∀ ats, aruns (aslot ats) = awaits ats
  | [] => rfl
  | a :: ats => by have := aruns_slot ats; simp only [aruns, aslot, awaits, List.map_cons, List.flatMap_cons, runs_slot] at this ⊢; rw [this]

theorem mkL_left (E : Out) : ∀ (ns : List Node) (n : Nat), leftL E (mkL ns n).1 ≤ costL E ns := by
  intro ns
  induction ns using Node.ind with
  | nil => intro n; exact Nat.le_refl _
  | text p ns ih => intro n; have := ih (n + 2); simp only [mkL, mkN, leftL, leftN, costL, costN, runs_slot]; omega
  | el t ats cs ns h ih => intro n; have := h (n + 1); have := ih (mkL cs (n + 1)).2; simp only [mkL, mkN, leftL, leftN, costL, costN, aruns_slot]; omega
  | block e b ns h ih =>
    intro n
    cases e with
    | known v => have := h v (n + 2); have := ih (mkL (b v) (n + 2)).2; simp only [mkL, mkN, leftL, leftN, costL, costN]; omega
    | wait a => have := ih (n + 2); simp only [mkL, mkN, leftL, leftN, costL, costN]; omega
  | boundary sn ct ns h g ih =>
    intro n
    have h1 := g (n + 2); have h2 := h (mkL ct (n + 2)).2
    simp only [mkL, mkN]
    split
    · have := ih (mkL ct (n + 2)).2; simp only [leftL, leftN, costL, costN]; omega
    · have := ih (mkL sn (mkL ct (n + 2)).2).2; simp only [leftL, leftN, costL, costN]; omega

theorem claimL_left (E : Out) : ∀ (ns : List Node) (X : List DN) (n : Nat) (r : Claim (List Inst)), claimL ns X n = some r → leftL E r.is = costL E ns := by
  intro ns
  have step : ∀ (x : Node) (ns : List Node), (∀ X n a, claimN x X n = some a → leftN E a.is = costN E x) →
      (∀ X n r, claimL ns X n = some r → leftL E r.is = costL E ns) → ∀ X n r, claimL (x :: ns) X n = some r → leftL E r.is = costL E (x :: ns) := by
    intro x ns h1 h2 X n r h
    simp only [claimL] at h
    split at h
    · cases h
    · rename_i a ha
      split at h
      · cases h
      · rename_i b hb
        cases h
        simp only [leftL, costL, h1 _ _ _ ha, h2 _ _ _ hb]
  induction ns using Node.ind with
  | nil => intro X n r h; simp only [claimL, Option.some.injEq] at h; subst h; rfl
  | text p ns ih =>
    refine step _ _ ?_ ih
    intro X n a h
    obtain ⟨i, ⟨j, s, X', rfl, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨X', rfl, rfl⟩⟩ := claimN_text h <;> simp only [leftN, costN, runs_slot]
  | el t ats cs ns h1 ih =>
    refine step _ _ ?_ ih
    intro X n a h
    obtain ⟨i, u, as, Y, X', ks, n', ops, rfl, hc, h⟩ := claimN_el h
    have := h1 _ _ _ hc
    rcases h with ⟨_, _, rfl⟩ | rfl <;> simp only at this <;> simp only [leftN, costN, aruns_slot, this]
  | block e b ns h1 ih =>
    refine step _ _ ?_ ih
    intro X n a h
    cases e with
    | known v =>
      obtain ⟨o, X', ks, c, X'', n', ops, rfl, hc, rfl⟩ := claimN_known h
      have := h1 _ _ _ _ hc
      simp only at this; simp only [leftN, costN, this]
    | wait w => obtain ⟨o, X', Y, c, X'', rfl, hc, rfl⟩ := claimN_wait h; rfl
  | boundary sn ct ns h1 _ ih =>
    refine step _ _ ?_ ih
    intro X n a h
    obtain ⟨o, X', ks, c, X'', n', ops, rfl, hc, rfl⟩ := claimN_boundary h
    have := h1 _ _ _ hc
    simp only at this; simp only [leftN, costN, this]

theorem fill_left (a : Name) (v : Val) : ∀ l, (runs (fill a v l)).length ≤ (runs l).length ∧ (a ∈ runs l → (runs (fill a v l)).length < (runs l).length)
  | [] => by simp [fill, runs]
  | .got _ :: l => by have := fill_left a v l; simpa [fill, runs] using this
  | .run b :: l => by
    have := fill_left a v l
    by_cases e : b = a
    · simp only [fill, e, ite_true, runs, List.length_cons]; exact ⟨by omega, fun _ => by omega⟩
    · simp only [fill, e, ite_false, runs, List.length_cons, List.mem_cons]
      exact ⟨by omega, fun h => by have := this.2 (h.resolve_left fun h => e h.symm); omega⟩

theorem afill_left (a : Name) (v : Val) : ∀ l, (aruns (afill a v l)).length ≤ (aruns l).length ∧ (a ∈ aruns l → (aruns (afill a v l)).length < (aruns l).length)
  | [] => by simp [afill, aruns]
  | x :: l => by
    have h1 := fill_left a v x.2; have h2 := afill_left a v l
    simp only [aruns, afill, List.map_cons, List.flatMap_cons, List.length_append, List.mem_append] at h2 ⊢
    refine ⟨by omega, fun h => ?_⟩
    rcases h with h | h
    · have := h1.2 h; omega
    · have := h2.2 h; omega

/-- A settlement of a pending run leaves less to settle. -/
theorem setL_left (E : Out) (a : Name) : ∀ (is : List Inst) (n : Nat), (setL a (E a) is n).ok = true →
    leftL E (setL a (E a) is n).is ≤ leftL E is ∧ (a ∈ allL is → leftL E (setL a (E a) is n).is < leftL E is) := by
  intro is
  induction is using Inst.ind with
  | nil => intro n _; simp [setL, allL]
  | text i j s sl is ih =>
    intro n hk
    have f := fill_left a (E a) sl
    by_cases hc : runs (fill a (E a) sl) = [] ∧ s ≠ join (fill a (E a) sl)
    · simp only [setL, setN, ite_eq_left hc] at hk ⊢
      have := ih n (by simpa using hk)
      simp only [leftL, leftN, allL, allN, List.mem_append]
      grind
    · simp only [setL, setN, ite_eq_right hc] at hk ⊢
      have := ih n (by simpa using hk)
      simp only [leftL, leftN, allL, allN, List.mem_append]
      grind
  | el i t as sl cs is h ih =>
    intro n hk
    have f := afill_left a (E a) sl
    by_cases hc : aruns (afill a (E a) sl) = [] ∧ as ≠ ajoin (afill a (E a) sl)
    · simp only [setL, setN, ite_eq_left hc, Bool.and_eq_true] at hk ⊢
      have h1 := h n hk.1
      have h2 := ih _ hk.2
      simp only [leftL, leftN, allL, allN, List.mem_append]
      grind
    · simp only [setL, setN, ite_eq_right hc, Bool.and_eq_true] at hk ⊢
      have h1 := h n hk.1
      have h2 := ih _ hk.2
      simp only [leftL, leftN, allL, allN, List.mem_append]
      grind
  | grp o c m cs is h ih =>
    intro n hk
    simp only [setL, setN, Bool.and_eq_true] at hk ⊢
    have h1 := h n hk.1
    have h2 := ih _ hk.2
    simp only [leftL, leftN, allL, allN, List.mem_append]
    grind
  | held o c b body X is ih =>
    intro n hk
    simp only [setL, setN] at hk ⊢
    by_cases e : b = a
    · subst e
      simp only [ite_true] at hk ⊢
      split at hk
      · rename_i ks n' ops hc
        have h2 := ih _ (by simpa using hk)
        have := claimL_left E _ _ _ _ hc
        simp only [leftL, leftN, allL, allN, List.mem_append] at this ⊢
        grind
      · simp at hk
    · simp only [e, ite_false] at hk ⊢
      have h2 := ih _ (by simpa using hk)
      simp only [leftL, leftN, allL, allN, List.mem_append, List.mem_singleton]
      grind
  | wait o c b body is ih =>
    intro n hk
    simp only [setL, setN] at hk ⊢
    by_cases e : b = a
    · subst e
      simp only [ite_true] at hk ⊢
      have h2 := ih _ (by simpa using hk)
      have := mkL_left E (body (E b)) n
      simp only [leftL, leftN, allL, allN, List.mem_append]
      grind
    · simp only [e, ite_false] at hk ⊢
      have h2 := ih _ (by simpa using hk)
      simp only [leftL, leftN, allL, allN, List.mem_append, List.mem_singleton]
      grind
  | todo o c ks ct is h ih =>
    intro n hk
    simp only [setL, setN, Bool.and_eq_true] at hk ⊢
    have h1 := h n hk.1
    have h2 := ih _ hk.2
    simp only [leftL, leftN, allL, allN, List.mem_append]
    grind
  | apart o c ks ms is h g ih =>
    intro n hk
    simp only [setL, setN, Bool.and_eq_true] at hk ⊢
    have h1 := h n hk.1.1
    have h3 := g _ hk.1.2
    have h2 := ih _ hk.2
    simp only [reveal]
    split <;> simp only [leftL, leftN, allL, allN, List.mem_append] <;> grind

theorem micL_left (E : Out) : ∀ (is : List Inst) (n : Nat), leftL E (micL is n).is ≤ leftL E is := by
  intro is
  induction is using Inst.ind with
  | nil => intro n; exact Nat.le_refl _
  | text i j s sl is ih => intro n; have := ih n; simp only [micL, micN, leftL]; omega
  | el i t as sl cs is h ih => intro n; have := h n; have := ih (micL cs n).n; simp only [micL, micN, leftL, leftN]; omega
  | grp o c m cs is h ih => intro n; have := h n; have := ih (micL cs n).n; simp only [micL, micN, leftL, leftN]; omega
  | held o c b body X is ih => intro n; have := ih n; simp only [micL, micN, leftL]; omega
  | wait o c b body is ih => intro n; have := ih n; simp only [micL, micN, leftL]; omega
  | todo o c ks ct is h ih =>
    intro n
    have := h n; have := mkL_left E ct (micL ks n).n; have := ih (mkL ct (micL ks n).n).2
    simp only [micL, micN, reveal]
    split <;> simp only [leftL, leftN] <;> omega
  | apart o c ks ms is h _ ih => intro n; have := h n; have := ih (micL ks n).n; simp only [micL, micN, leftL, leftN]; omega

/-- Each settlement in the list settles a run that is pending at that time. -/
def Each (W : World) : List Ev → Prop
  | [] => True
  | .micro :: evs => Each (W.step .micro) evs
  | .settle a v :: evs => a ∈ W.runs ∧ Each (W.step (.settle a v)) evs

/-- The number of settlements. -/
def settles : List Ev → Nat
  | [] => 0
  | .micro :: evs => settles evs
  | .settle _ _ :: evs => settles evs + 1

/-- **Every order of settlement ends**: there are at most as many settlements of pending runs as async expressions that the template reaches with
    the values of the server. -/
theorem settles_le {E : Out} {ns : List Node} {D : List DN} {n : Nat} {pre X post : List DN} {r q : Nat} (p : Page E ns D n pre X post r q)
    (evs : List Ev) (hs : Same E evs) (he : Each (hydrate ns D n) evs) : settles evs ≤ costL E ns := by
  have gen : ∀ (evs : List Ev) (H : Name → Prop) (W : World), Inv E ns n pre X post r q H W → Same E evs → Each W evs → settles evs ≤ leftL E W.is := by
    intro evs
    induction evs with
    | nil => intro _ _ _ _ _; exact Nat.zero_le _
    | cons e evs ih =>
      intro H W i hs he
      have hs' : Same E evs := fun a v m => hs a v (.tail _ m)
      cases e with
      | micro => exact Nat.le_trans (ih _ _ i.micro.1 hs' he) (micL_left E W.is W.n)
      | settle a v =>
        obtain rfl := hs a v (.head _)
        have h1 := ih _ _ (i.step a) hs' he.2
        have h2 := (setL_left E a W.is W.n (setL_hyd a i.hyd W.n i.le).2.1).2 he.1
        simp only [settles]
        exact Nat.lt_of_le_of_lt h1 h2
  obtain ⟨i, _⟩ := hydrate_inv p (fun _ => False)
  refine Nat.le_trans (gen evs _ _ i hs he) (Nat.le_of_eq ?_)
  obtain ⟨is, n', ops, e, _⟩ := claimL_range (n0 := n) (fun _ => False) (range_of E ns X p.out) (.com q bC :: post) n rfl (Nat.le_refl _)
  have f : findRoot D = some (X ++ .com q bC :: post) := by
    rw [show D = pre ++ .com r rO :: (X ++ .com q bC :: post) by simp [p.doc]]; exact findRoot_mid p.mark
  simp only [hydrate, f, e, ite_true]
  exact claimL_left E _ _ _ _ e

/-- **From every moment the work can be finished**: after any events there are further settlements with the values of the server, each of a pending run, after
    which no run is pending and, by `hydrate_pending` and `hydrate_resolved`, the page shows everything. -/
theorem can_finish {E : Out} {ns : List Node} {D : List DN} {n : Nat} {pre X post : List DN} {r q : Nat} (p : Page E ns D n pre X post r q)
    (evs : List Ev) (hs : Same E evs) : ∃ more, Same E more ∧ Each ((hydrate ns D n).run evs) (more ++ [.micro]) ∧
      ((hydrate ns D n).run (evs ++ more ++ [.micro])).runs = [] := by
  have gen : ∀ (k : Nat) (H : Name → Prop) (W : World), Inv E ns n pre X post r q H W → leftL E W.is ≤ k →
      ∃ more, Same E more ∧ Each W (more ++ [.micro]) ∧ (W.run (more ++ [.micro])).runs = [] := by
    intro k
    induction k with
    | zero =>
      intro H W i l
      refine ⟨[], fun _ _ m => (by cases m), trivial, ?_⟩
      have l2 := micL_left E W.is W.n
      refine List.eq_nil_iff_forall_not_mem.2 fun a m => ?_
      have := (setL_left E a _ _ (setL_hyd a i.micro.1.hyd _ i.micro.1.le).2.1).2 m
      simp only [World.step, World.go] at this
      omega
    | succ k ih =>
      intro H W i l
      by_cases hr : (W.step .micro).runs = []
      · exact ⟨[], fun _ _ m => (by cases m), trivial, hr⟩
      · obtain ⟨a, m⟩ := List.exists_mem_of_ne_nil _ hr
        have l1 := micL_left E W.is W.n
        have l2 := (setL_left E a _ _ (setL_hyd a i.micro.1.hyd _ i.micro.1.le).2.1).2 m
        obtain ⟨more, s, e, d⟩ := ih _ _ (i.micro.1.step a) (by simp only [World.step, World.go] at l1 l2 ⊢; omega)
        refine ⟨.micro :: .settle a (E a) :: more, ?_, ⟨m, e⟩, d⟩
        intro b v h
        simp only [List.mem_cons, reduceCtorEq, false_or, Ev.settle.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | h
        · rfl
        · exact s b v h
  obtain ⟨more, s, e, d⟩ := gen _ _ _ (run_inv p evs hs) (Nat.le_refl _)
  exact ⟨more, s, e, by rw [List.append_assoc, run_append]; exact d⟩

end SvelteSSR.Pkg08Async10
