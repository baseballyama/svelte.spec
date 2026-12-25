/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-03": what `Shows` leaves open.

  `Shows` lists the elements and comments that a fragment may show; it does not say how they are
  nested, in which scope an attribute is evaluated, which part of a block is shown and where the texts
  are. This file closes these gaps:

  * `RFrag q es`: the fragment of the part `q`, in its scope, is exactly the list `es` of texts, comments
    and elements with their attribute items and children. The relation has no recursion bound, no keys
    and no markers, and it determines `es` (`rfrag_det`);
  * `ev_exact`: the evaluation gives this list, apart from the markers; `mount_exact` and `update_exact`:
    the creations of a mount are exactly the nodes of this list, texts included, and those of an update
    are a part of them; `run_exact`: the list after a run is the one of the last scope;
  * `Level`: the children lists at the same place in the mounted trees and in the new ones;
    `dyn_replaced`, `dyn_kept`, `dyn_gone`: what an update does with the element of a `svelte:element`
    at any depth when its tag changes, stays or becomes falsy; `dyn_place`: the place of a
    `svelte:element` does not depend on the scope; `dyn_fragment`: both together;
  * `attr_auto`: the exception for `autofocus`; `false_set`: `false` is set like any other value.
-/
import SvelteElements.Pkg22CustomRenderers03Reqs

namespace SvelteElements.Pkg22CustomRenderers03

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteElements (NewKind Prog Store Rec Kind)
open SvelteRender.BindEventsExt.Markup (oget ohas oset merge lastOf otherCaseOn)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} (cfg : Cfg V)

/-! ## The exact tree of a fragment -/

/-- A node of the content of a component: no key, and no markers among the children. -/
inductive Tr (V : Type) where
  | text (s : String)
  | comment (d : String)
  | elem (name : String) (items : List (String × V)) (kids : List (Tr V))

mutual
/-- A tree without keys, variables and markers. -/
def stripT {P : Type} : T V P → List (Tr V)
  | .text _ _ s => [.text s]
  | .comment _ _ m d => if m then [] else [.comment d]
  | .elem _ _ n as cs => [.elem n as (stripL cs)]
/-- `stripT` for a list. -/
def stripL {P : Type} : List (T V P) → List (Tr V)
  | [] => []
  | t :: ts => stripT t ++ stripL ts
end

mutual
/-- **The content of a fragment** in the scope of the part (sec-instantiatefragment,
    sec-custom-renderer-nodes): that of its nodes after white space processing, in the scope of the
    fragment. -/
inductive RFrag : Part V → List (Tr V) → Prop where
  | mk (q : Part V) (sc : EScope V) (es : List (Tr V)) :
      fragSc cfg (q.f.resetC (fragNs q.f.cls q.f.inh q.par q.body)) q.sc q.body = .ok sc →
      RNodes (q.f.below (fragNs q.f.cls q.f.inh q.par q.body)) (fragNs q.f.cls q.f.inh q.par q.body) sc
        (cleanC cfg q.f (fragNs q.f.cls q.f.inh q.par q.body) q.body) es → RFrag q es
/-- The content of a list of nodes in a scope, in order: one text for each longest run of texts and
    expression tags; a comment with its data, only with `preserveComments`; an element under its name as
    written, or under the value of `this`, with the items of its start tag in this scope and the
    content of its children; for the other nodes the content of the parts that they show now. -/
inductive RNodes : FCtx → Ns → EScope V → List Node → List (Tr V) → Prop where
  | nil (f : FCtx) (fns : Ns) (sc : EScope V) : RNodes f fns sc [] []
  | run (f : FCtx) (fns : Ns) (sc : EScope V) (n : Node) (ns : List Node) (s : String) (es : List (Tr V)) :
      isRun n = true → textRun cfg.C (vals sc) (runParts ((n :: ns).takeWhile isRun)) = .ok s →
      RNodes f fns sc ((n :: ns).dropWhile isRun) es → RNodes f fns sc (n :: ns) (.text s :: es)
  | comment (f : FCtx) (fns : Ns) (sc : EScope V) (c : Comment) (ns : List Node) (es : List (Tr V)) :
      cfg.preserveComments = true → RNodes f fns sc ns es →
      RNodes f fns sc (.comment c :: ns) (.comment c.data :: es)
  | elem (f : FCtx) (fns : Ns) (sc : EScope V) (e : Element) (ns : List Node) (items : List (String × V))
      (a b : List (Tr V)) : e.form = .regular → elemItems cfg false sc e.attributes = .ok items →
      RFrag ⟨.br 0, f.inside e.name (elemNs e.name fns f.encl)
        (ofM (Markup.childNs e.name (clsU f.cls e.name e.children))),
        .regular e.name (clsU f.cls e.name e.children), sc, e.children⟩ a →
      RNodes f fns sc ns b → RNodes f fns sc (.element e :: ns) (.elem e.name items a :: b)
  | dyn (f : FCtx) (fns : Ns) (sc : EScope V) (e : Element) (ns : List Node) (v : V) (t : String)
      (items : List (String × V)) (a b : List (Tr V)) : e.form = .special .element →
      dynTag cfg sc e.attributes = .ok v → cfg.C.truthy v = true → cfg.C.string? v = some t →
      elemItems cfg true sc (e.attributes.filter notThis) = .ok items →
      RFrag ⟨.br 0, f.resetC f.seNs, .fixed f.seNs, sc, e.children⟩ a → RNodes f fns sc ns b →
      RNodes f fns sc (.element e :: ns) (.elem t items a :: b)
  | dynNone (f : FCtx) (fns : Ns) (sc : EScope V) (e : Element) (ns : List Node) (v : V) (b : List (Tr V)) :
      e.form = .special .element → dynTag cfg sc e.attributes = .ok v → cfg.C.truthy v = false →
      RNodes f fns sc ns b → RNodes f fns sc (.element e :: ns) b
  | parts (f : FCtx) (fns : Ns) (sc : EScope V) (n : Node) (ns : List Node) (ps : List (Part V))
      (a b : List (Tr V)) : isBlk n = true → plan cfg f fns sc n = .ok ps → RParts ps a →
      RNodes f fns sc ns b → RNodes f fns sc (n :: ns) (a ++ b)
/-- The content of the parts of a block, in order. -/
inductive RParts : List (Part V) → List (Tr V) → Prop where
  | nil : RParts [] []
  | cons (q : Part V) (qs : List (Part V)) (a b : List (Tr V)) : RFrag q a → RParts qs b →
      RParts (q :: qs) (a ++ b)
end

theorem stripL_append {P : Type} (a b : List (T V P)) : stripL (a ++ b) = stripL a ++ stripL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [stripL, ih]

theorem stripL_pre {P : Type} (k : KS V) (a : List (T V P)) : stripL (a.map (T.pre k)) = stripL a := by
  induction a with
  | nil => rfl
  | cons t a ih =>
    have : stripT (T.pre k t) = stripT t := by cases t <;> rfl
    simp [stripL, ih, this]

/-- The nodes that `evRuns` gets: texts, expression tags, and nodes that render. -/
def Rend (ns : List Node) : Prop := ∀ m ∈ ns, isRun m = true ∨ sg cfg.preserveComments m = true

theorem plan_blk {f : FCtx} {fns : Ns} {sc : EScope V} {n : Node} {ps : List (Part V)}
    (h : plan cfg f fns sc n = .ok ps) : isBlk n = true := by
  cases n with
  | element e =>
    simp only [plan] at h
    split at h
    · rename_i hf; simp only [isBlk, hf]; rfl
    · rename_i hf; simp only [isBlk, hf]; rfl
    · cases h
  | ifBlock _ => rfl
  | eachBlock _ => rfl
  | keyBlock _ => rfl
  | awaitBlock _ => rfl
  | renderTag _ => rfl
  | _ => cases h

theorem parts_exact (ev : Part V → R V (List (T V Unit))) :
    ∀ (qs : List (Part V)) (ts : List (T V Unit)),
      (∀ q t, ev q = .ok t → RFrag cfg q (stripL t)) → evParts ev qs = .ok ts → RParts cfg qs (stripL ts)
  | [], ts, _, he => by cases E.pure_ok he; exact .nil
  | q :: qs, ts, h, he => by
    obtain ⟨a, h1, he⟩ := E.bind_ok he
    obtain ⟨b, h2, he⟩ := E.bind_ok he
    cases E.pure_ok he
    rw [stripL_append, stripL_pre]
    exact .cons _ _ _ _ (h q a h1) (parts_exact ev qs b h h2)

theorem exact_all : ∀ n : Nat,
    (∀ (q : Part V) (ts : List (T V Unit)), evFrag cfg n q = .ok ts → RFrag cfg q (stripL ts)) ∧
    (∀ (f : FCtx) (fns : Ns) (sc : EScope V) (i : Nat) (ns : List Node) (ts : List (T V Unit)),
      Rend cfg ns → evRuns cfg n f fns sc i ns = .ok ts → RNodes cfg f fns sc ns (stripL ts)) ∧
    ∀ (f : FCtx) (fns : Ns) (sc : EScope V) (nd : Node) (ts : List (T V Unit)),
      sg cfg.preserveComments nd = true → evNode cfg n f fns sc nd = .ok ts →
      ∀ (ns : List Node) (es : List (Tr V)), RNodes cfg f fns sc ns es →
        RNodes cfg f fns sc (nd :: ns) (stripL ts ++ es)
  | 0 => by
    refine ⟨fun q ts h => ?_, fun f fns sc i ns ts _ h => ?_, fun f fns sc nd ts _ h => ?_⟩ <;> cases h
  | n + 1 => by
    obtain ⟨ihF, ihR, ihN⟩ := exact_all n
    refine ⟨fun q ts he => ?_, fun f fns sc i ns ts hr he => ?_, fun f fns sc nd ts hg he ns es hrest => ?_⟩
    · simp only [evFrag] at he
      obtain ⟨sc, h1, he⟩ := E.bind_ok he
      refine .mk q sc _ h1 (ihR _ _ _ _ _ _ (fun m hm => ?_) he)
      rcases clean_mem cfg hm with h | ⟨_, h⟩
      · cases m <;> first | exact .inl rfl | (simp [isTextN] at h)
      · exact h
    · cases ns with
      | nil => cases E.pure_ok he; exact .nil _ _ _
      | cons nd rest =>
        simp only [evRuns] at he
        split at he
        · rename_i hrun
          obtain ⟨s, h0, he⟩ := E.bind_ok he
          obtain ⟨tl, h1, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact .run _ _ _ _ _ _ _ hrun h0
            (ihR _ _ _ _ _ _ (fun m hm => hr m ((List.dropWhile_sublist _).subset hm)) h1)
        · rename_i hrun
          obtain ⟨a, h1, he⟩ := E.bind_ok he
          obtain ⟨tl, h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          rw [stripL_append, stripL_pre]
          exact ihN _ _ _ _ _ ((hr nd List.mem_cons_self).resolve_left hrun) h1 _ _
            (ihR _ _ _ _ _ _ (fun m hm => hr m (List.mem_cons_of_mem _ hm)) h2)
    · have hparts : ∀ (ps : List (Part V)) (ts : List (T V Unit)), plan cfg f fns sc nd = .ok ps →
          evParts (evFrag cfg n) ps = .ok ts → RNodes cfg f fns sc (nd :: ns) (stripL (ts ++ [marker cfg]) ++ es) := by
        intro ps ts h1 h2
        rw [stripL_append]
        simp only [marker, stripL, stripT, ite_true, List.append_nil]
        exact .parts _ _ _ _ _ ps _ _ (plan_blk cfg h1) h1 (parts_exact cfg _ ps ts ihF h2) hrest
      simp only [evNode] at he
      split at he
      · rename_i c
        cases E.pure_ok he
        exact .comment _ _ _ c _ _ hg hrest
      · rename_i e
        split at he
        · rename_i hf
          obtain ⟨items, h1, he⟩ := E.bind_ok he
          obtain ⟨kids, h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact .elem _ _ _ e _ items _ _ hf h1 (ihF _ _ h2) hrest
        · rename_i hf
          obtain ⟨v, h1, he⟩ := E.bind_ok he
          split at he
          · rename_i hv
            split at he
            · cases he
            · rename_i t ht
              obtain ⟨items, h2, he⟩ := E.bind_ok he
              obtain ⟨kids, h3, he⟩ := E.bind_ok he
              cases E.pure_ok he
              exact .dyn _ _ _ e _ v t items _ _ hf h1 hv ht h2 (ihF _ _ h3) hrest
          · rename_i hv
            cases E.pure_ok he
            exact .dynNone _ _ _ e _ v _ hf h1 (by simpa using hv) hrest
        · obtain ⟨ps, h1, he⟩ := E.bind_ok he
          obtain ⟨ts', h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact hparts ps ts' h1 h2
      · obtain ⟨ps, h1, he⟩ := E.bind_ok he
        obtain ⟨ts', h2, he⟩ := E.bind_ok he
        cases E.pure_ok he
        exact hparts ps ts' h1 h2

/-- The template of a component in the scope of an update. -/
def rootPart (root : List Node) (sc : EScope V) : Part V := ⟨.br 0, {}, .rootLike, sc, root⟩

/-- **The tree of a component is the content of its template in the given scope**, apart from the markers
    (renderer.tree.elements, renderer.tree.comments, renderer.tree.markers): the same nesting and order,
    each element with the attribute items of its start tag in the scope of its position, one text for
    each run and no other text. -/
theorem ev_exact {n : Nat} {root : List Node} {sc : EScope V} {ts : List (T V Unit)}
    (he : evRoot cfg n root sc = .ok ts) : RFrag cfg (rootPart root sc) (stripL ts) :=
  (exact_all cfg n).1 _ ts he

/-- **White space processing keeps** every element, block and, with `preserveComments`, comment of a
    fragment (renderer.tree.elements, renderer.tree.comments). -/
theorem clean_keeps {f : FCtx} {fns : Ns} {ns : List Node} {n : Node} (h : n ∈ ns)
    (hg : sg cfg.preserveComments n = true) : n ∈ cleanC cfg f fns ns := by
  have : n ∈ (cleanC cfg f fns ns).filter (sg cfg.preserveComments) := by
    rw [clean_filter]; exact List.mem_filter.mpr ⟨h, hg⟩
  exact (List.mem_filter.mp this).1

/-! ### The content is determined -/

theorem blk_form {e : Element} (h : isBlk (.element e) = true) : e.form ≠ .regular ∧ e.form ≠ .special .element := by
  constructor <;> intro hf <;> simp only [isBlk, hf] at h <;> revert h <;> decide

mutual
/-- **`RFrag` determines the content**: a fragment has at most one content in a scope. -/
theorem rfrag_det : ∀ {q : Part V} {a b : List (Tr V)}, RFrag cfg q a → RFrag cfg q b → a = b
  | _, _, _, .mk _ sc _ h1 h2, .mk _ sc' _ h1' h2' => by
    rw [h1] at h1'; cases h1'
    exact rnodes_det h2 h2'
theorem rnodes_det : ∀ {f : FCtx} {fns : Ns} {sc : EScope V} {ns : List Node} {a b : List (Tr V)},
    RNodes cfg f fns sc ns a → RNodes cfg f fns sc ns b → a = b
  | _, _, _, _, _, b, .nil _ _ _, h => by cases h; rfl
  | _, _, _, _, _, b, .run _ _ _ n ns s es h1 h2 h3, h => by
    cases h with
    | run _ _ _ _ _ s' es' _ h2' h3' => rw [h2] at h2'; cases h2'; rw [rnodes_det h3 h3']
    | parts _ _ _ _ _ _ _ _ hb => cases n <;> first | (cases h1; done) | (cases hb; done)
    | _ => cases h1
  | _, _, _, _, _, b, .comment _ _ _ c ns es h1 h2, h => by
    cases h with
    | run _ _ _ _ _ _ _ h1' => cases h1'
    | comment _ _ _ _ _ es' _ h2' => rw [rnodes_det h2 h2']
    | parts _ _ _ _ _ _ _ _ hb => cases hb
  | _, _, _, _, _, b, .elem _ _ _ e ns items x y h1 h2 h3 h4, h => by
    cases h with
    | run _ _ _ _ _ _ _ h1' => cases h1'
    | elem _ _ _ _ _ items' x' y' _ h2' h3' h4' =>
      rw [h2] at h2'; cases h2'; rw [rfrag_det h3 h3', rnodes_det h4 h4']
    | dyn _ _ _ _ _ _ _ _ _ _ h1' => rw [h1] at h1'; cases h1'
    | dynNone _ _ _ _ _ _ _ h1' => rw [h1] at h1'; cases h1'
    | parts _ _ _ _ _ _ _ _ hb => exact absurd h1 (blk_form hb).1
  | _, _, _, _, _, b, .dyn _ _ _ e ns v t items x y h1 h2 h3 h4 h5 h6 h7, h => by
    cases h with
    | run _ _ _ _ _ _ _ h1' => cases h1'
    | elem _ _ _ _ _ _ _ _ h1' => rw [h1] at h1'; cases h1'
    | dyn _ _ _ _ _ v' t' items' x' y' _ h2' _ h4' h5' h6' h7' =>
      rw [h2] at h2'; cases h2'
      rw [h4] at h4'; cases h4'
      rw [h5] at h5'; cases h5'
      rw [rfrag_det h6 h6', rnodes_det h7 h7']
    | dynNone _ _ _ _ _ v' _ _ h2' h3' => rw [h2] at h2'; cases h2'; rw [h3] at h3'; cases h3'
    | parts _ _ _ _ _ _ _ _ hb => exact absurd h1 (blk_form hb).2
  | _, _, _, _, _, b, .dynNone _ _ _ e ns v y h1 h2 h3 h4, h => by
    cases h with
    | run _ _ _ _ _ _ _ h1' => cases h1'
    | elem _ _ _ _ _ _ _ _ h1' => rw [h1] at h1'; cases h1'
    | dyn _ _ _ _ _ v' _ _ _ _ _ h2' h3' => rw [h2] at h2'; cases h2'; rw [h3] at h3'; cases h3'
    | dynNone _ _ _ _ _ _ _ _ _ _ h4' => exact rnodes_det h4 h4'
    | parts _ _ _ _ _ _ _ _ hb => exact absurd h1 (blk_form hb).2
  | _, _, _, _, _, b, .parts _ _ _ n ns ps x y hb h2 h3 h4, h => by
    cases h with
    | run _ _ _ _ _ _ _ h1' => cases n <;> first | (cases h1'; done) | (cases hb; done)
    | comment => cases hb
    | elem _ _ _ _ _ _ _ _ h1' => exact absurd h1' (blk_form hb).1
    | dyn _ _ _ _ _ _ _ _ _ _ h1' => exact absurd h1' (blk_form hb).2
    | dynNone _ _ _ _ _ _ _ h1' => exact absurd h1' (blk_form hb).2
    | parts _ _ _ _ _ ps' _ _ _ h2' h3' h4' =>
      rw [h2] at h2'; cases h2'; rw [rparts_det h3 h3', rnodes_det h4 h4']
theorem rparts_det : ∀ {qs : List (Part V)} {a b : List (Tr V)}, RParts cfg qs a → RParts cfg qs b → a = b
  | _, _, b, .nil, h => by cases h; rfl
  | _, _, b, .cons _ _ _ _ h1 h2, h => by
    cases h with
    | cons _ _ _ _ h1' h2' => rw [rfrag_det h1 h1', rparts_det h2 h2']
end

/-! ### Creations and runs -/

mutual
/-- The creations of a node and its children, in document order. -/
def Tr.kinds : Tr V → List NewKind
  | .text s => [.text s]
  | .comment d => [.comment d]
  | .elem n _ cs => .element n :: Tr.kindsL cs
/-- `Tr.kinds` for a list. -/
def Tr.kindsL : List (Tr V) → List NewKind
  | [] => []
  | t :: ts => t.kinds ++ Tr.kindsL ts
end

theorem trKinds_append (a b : List (Tr V)) : Tr.kindsL (a ++ b) = Tr.kindsL a ++ Tr.kindsL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [Tr.kindsL, ih]

mutual
theorem kindsT_strip {P : Type} : ∀ (t : T V P), kindsT t = Tr.kindsL (stripT t)
  | .text _ _ _ => rfl
  | .comment _ _ m _ => by cases m <;> rfl
  | .elem _ _ n as cs => by simp [kindsT, stripT, Tr.kindsL, Tr.kinds, kindsL_strip cs]
theorem kindsL_strip {P : Type} : ∀ (ts : List (T V P)), kindsL ts = Tr.kindsL (stripL ts)
  | [] => rfl
  | t :: ts => by simp [kindsL, stripL, trKinds_append, kindsT_strip t, kindsL_strip ts]
end

mutual
theorem stripT_erase : ∀ (t : T V Nat), stripT (erase t) = stripT t
  | .text _ _ _ => rfl
  | .comment _ _ _ _ => rfl
  | .elem _ _ n as cs => by simp [erase, stripT, stripL_erase cs]
theorem stripL_erase : ∀ (ts : List (T V Nat)), stripL (eraseL ts) = stripL ts
  | [] => rfl
  | t :: ts => by simp [eraseL, stripL, stripT_erase t, stripL_erase ts]
end

/-- **The creations of a mount, exactly** (renderer.tree.elements, renderer.tree.comments,
    renderer.tree.markers): the calls that do not create a marker create the nodes of the content of
    the template, once each and in document order: an element for each element, a comment for each
    preserved comment and a text for each run, and nothing else. The markers are comments. -/
theorem mount_exact {n : Nat} {root : List Node} {sc : EScope V} {ts : List (T V Unit)}
    (he : evRoot cfg n root sc = .ok ts) (p len : Nat) :
    (∃ es, RFrag cfg (rootPart root sc) es ∧ made (updL cfg p [] ts len).calls = Tr.kindsL es) ∧
      ∀ k ∈ marked (updL cfg p [] ts len).calls, ∃ d, k = .comment d :=
  ⟨⟨stripL ts, ev_exact cfg he, by rw [made_mount, kindsL_strip]⟩, marks_updL cfg ts p [] len⟩

/-- **The creations of an update** (renderer.tree.elements, renderer.tree.markers): a part of the nodes of
    the content of the template in the new scope, in document order, and markers, which are comments. -/
theorem update_exact {n : Nat} {root : List Node} {sc : EScope V} {ts : List (T V Unit)}
    (he : evRoot cfg n root sc = .ok ts)
    {st : Store Nat V} {p len : Nat} {r : Rec Nat V} {pre : List Nat} {lay : List (T V Nat)}
    (h : Mounted cfg st p r pre lay len) :
    (∃ es, RFrag cfg (rootPart root sc) es ∧ (made (updL cfg p lay ts len).calls).Sublist (Tr.kindsL es)) ∧
      ∀ k ∈ marked (updL cfg p lay ts len).calls, ∃ d, k = .comment d := by
  refine ⟨⟨stripL ts, ev_exact cfg he, ?_⟩, marks_updL cfg ts p lay len⟩
  rw [made_updL cfg ts p lay len h.nodup h.below]
  have := newL_sub len (updL cfg p lay ts len).lay
  rwa [kindsL_strip, ← stripL_erase, erase_updL] at this

theorem erase_runUI (p : Nat) : ∀ (steps : List (List (T V Unit))) (lay : List (T V Nat)) (len : Nat),
    eraseL (runUI cfg p lay steps len).lay = (steps.getLast?).getD (eraseL lay)
  | [], _, _ => rfl
  | t :: ts, lay, len => by
    simp only [runUI]
    rw [erase_runUI p ts, erase_updL, List.getLast?_cons]; cases ts.getLast? <;> rfl

/-- **After a run the component shows the last scope** (renderer.tree.elements, renderer.attr.update): the
    mounted tree, which the renderer holds (`run_shows`, `any_renderer`), is exactly the content of the
    template in the scope of the last update; no attribute, text or element of an earlier scope is
    left. -/
theorem run_exact {n : Nat} {root : List Node} {scs : List (EScope V)} {steps : List (List (T V Unit))}
    (hst : Steps cfg n root scs steps) {sc : EScope V} (hl : scs.getLast? = some sc) (p len : Nat) :
    RFrag cfg (rootPart root sc) (stripL (runUI cfg p [] steps len).lay) := by
  have h1 := congrArg List.getLast? hst.1
  rw [List.getLast?_map, List.getLast?_map, hl] at h1
  cases h2 : steps.getLast? with
  | none => rw [h2] at h1; cases h1
  | some t =>
    rw [h2] at h1
    have h3 : evRoot cfg n root sc = .ok t := Option.some.inj h1
    rw [← stripL_erase, erase_runUI, h2]
    exact ev_exact cfg h3

/-! ## `svelte:element` at any depth -/

mutual
theorem len_updT : ∀ (t : T V Unit) (p : Nat) (o : Option (T V Nat)) (len : Nat), len ≤ (updT cfg p o t len).len
  | .text k _ s, p, o, len => by unfold updT; split <;> simp
  | .comment k _ m d, p, o, len => by unfold updT; split <;> simp
  | .elem k _ n as cs, p, o, len => by
    unfold updT; split
    · exact len_updL cs _ _ len
    · exact Nat.le_trans (Nat.le_succ len) (len_updL cs _ _ (len + 1))
theorem len_updL : ∀ (ts : List (T V Unit)) (p : Nat) (av : List (T V Nat)) (len : Nat), len ≤ (updL cfg p av ts len).len
  | [], _, _, _ => Nat.le_refl _
  | t :: ts, p, _, len => Nat.le_trans (len_updT t p _ len) (len_updL ts p _ _)
end

/-- The update of one node within the update of a list: the mounted nodes it can keep are those of the
    list that the nodes before it did not keep. -/
theorem split_upd (p : Nat) (t : T V Unit) : ∀ (ts₁ ts₂ : List (T V Unit)) (av : List (T V Nat)) (len : Nat),
    ∃ av' l, len ≤ l ∧ (∀ u ∈ av', u ∈ av) ∧ (∀ o ∈ av, (∀ s ∈ ts₁, compat cfg o s = false) → o ∈ av') ∧
      (∀ c ∈ (updT cfg p (pick cfg t av').1 t l).calls, c ∈ (updL cfg p av (ts₁ ++ t :: ts₂) len).calls) ∧
      (updT cfg p (pick cfg t av').1 t l).lay ∈ (updL cfg p av (ts₁ ++ t :: ts₂) len).lay
  | [], ts₂, av, len => ⟨av, len, Nat.le_refl _, fun _ h => h, fun _ h _ => h,
      fun c hc => by simp only [List.nil_append, updL, List.mem_append]; exact .inl hc,
      by simp [updL]⟩
  | s :: ts₁, ts₂, av, len => by
    obtain ⟨av', l, h1, h2, h3, h4, h5⟩ := split_upd p t ts₁ ts₂ (pick cfg s av).2 (updT cfg p (pick cfg s av).1 s len).len
    refine ⟨av', l, Nat.le_trans (len_updT cfg s p _ len) h1, fun u hu => ?_, fun o ho hs => h3 o ?_ fun s' hs' =>
      hs s' (List.mem_cons_of_mem _ hs'), fun c hc => ?_, ?_⟩
    · have := h2 u hu
      rcases pick_spec cfg s av with ⟨_, h, _⟩ | ⟨a, o, b, h, h', _, _⟩
      · rwa [h] at this
      · rw [h'] at this; rw [h]
        rcases List.mem_append.mp this with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · rcases pick_spec cfg s av with ⟨_, h, _⟩ | ⟨a, o', b, h, h', hc, _⟩
      · rwa [h]
      · rw [h'] ; rw [h] at ho
        rcases List.mem_append.mp ho with h | h
        · exact List.mem_append_left _ h
        · rcases List.mem_cons.mp h with rfl | h
          · rw [hs s List.mem_cons_self] at hc; cases hc
          · exact List.mem_append_right _ h
    · simp only [List.cons_append, updL, List.mem_append]; exact .inr (h4 c hc)
    · simp only [List.cons_append, updL, List.mem_cons]; exact .inr h5

theorem compat_pl {o : T V Nat} {t : T V Unit} (h : compat cfg o t = true) : samePl cfg o.keyOf t.keyOf = true := by
  simp only [compat, Bool.and_eq_true] at h; exact key_pl cfg h.1

/-- Two nodes of a list at the same place are the same node. -/
theorem pair_eq (L : KeyLaw cfg) {P : Type} : ∀ {l : List (T V P)}, l.Pairwise (Apart cfg) → ∀ {a b : T V P},
    a ∈ l → b ∈ l → samePl cfg a.keyOf b.keyOf = true → a = b
  | [], _, _, _, h, _, _ => by simp at h
  | u :: l, hp, a, b, ha, hb, h => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · have := hp.1 b hb'; unfold Apart at this; rw [h] at this; cases this
    · have := hp.1 a ha'; unfold Apart at this; rw [key_symm cfg L _ _ h] at this; cases this
    · exact pair_eq L hp.2 ha' hb' h

/-- **The same place of two trees**: `lay'` and `ts'` are children lists of the mounted trees `lay` and of
    the new trees `ts` whose parents are at the same places and have the same names, all the way up. -/
inductive Level : List (T V Nat) → List (T V Unit) → List (T V Nat) → List (T V Unit) → Prop where
  | here (lay : List (T V Nat)) (ts : List (T V Unit)) : Level lay ts lay ts
  | under {lay : List (T V Nat)} {ts : List (T V Unit)} {k0 k : List (KS V)} {x : Nat} {n : String}
      {as0 as : List (String × V)} {cs0 lay' : List (T V Nat)} {cs ts' : List (T V Unit)} :
      T.elem k0 x n as0 cs0 ∈ lay → T.elem k () n as cs ∈ ts → keyEq cfg k0 k = true → Level cs0 cs lay' ts' →
      Level lay ts lay' ts'

theorem sep_mem {P : Type} {k : List (KS V)} {x : P} {n : String} {as : List (String × V)} {cs : List (T V P)} :
    ∀ {ts : List (T V P)}, SepL cfg ts → T.elem k x n as cs ∈ ts → cs.Pairwise (Apart cfg) ∧ SepL cfg cs
  | [], _, h => by simp at h
  | t :: ts, hs, h => by
    simp only [SepL] at hs
    rcases List.mem_cons.mp h with rfl | h
    · simpa only [SepT] using hs.1
    · exact sep_mem hs.2 h

theorem pos_mem {k : List (KS V)} {x : Nat} {n : String} {as : List (String × V)} {cs : List (T V Nat)} :
    ∀ {ts : List (T V Nat)}, T.elem k x n as cs ∈ ts → (posL cs).Sublist (posL ts)
  | [], h => by simp at h
  | t :: ts, h => by
    simp only [posL]
    rcases List.mem_cons.mp h with rfl | h
    · simp only [posT]; exact ((List.Sublist.refl _).cons _).trans (List.sublist_append_left _ _)
    · exact (pos_mem h).trans (List.sublist_append_right _ _)

theorem els_mem {k : List (KS V)} {x : Nat} {n : String} {as : List (String × V)} {cs : List (T V Nat)} :
    ∀ {ts : List (T V Nat)}, T.elem k x n as cs ∈ ts → ⟨x, k, n, as⟩ ∈ elsL ts ∧ ∀ e ∈ elsL cs, e ∈ elsL ts
  | [], h => by simp at h
  | t :: ts, h => by
    simp only [elsL, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · simp only [elsT, List.mem_cons]; exact ⟨.inl (.inl trivial), fun e he => .inl (.inr he)⟩
    · exact ⟨.inr (els_mem h).1, fun e he => .inr ((els_mem h).2 e he)⟩

/-- **The update of a whole tree contains the update of every pair of children lists at the same place**:
    its calls and its elements. -/
theorem level_upd (L : KeyLaw cfg) {lay lay' : List (T V Nat)} {ts ts' : List (T V Unit)} (h : Level cfg lay ts lay' ts') :
    ∀ (p len : Nat), (posL lay).Nodup → (∀ y ∈ posL lay, y < len) → lay.Pairwise (Apart cfg) → SepL cfg lay →
      ts.Pairwise (Apart cfg) → SepL cfg ts →
      ∃ p' l, len ≤ l ∧ (∀ c ∈ (updL cfg p' lay' ts' l).calls, c ∈ (updL cfg p lay ts len).calls) ∧
        (∀ e ∈ elsL (updL cfg p' lay' ts' l).lay, e ∈ elsL (updL cfg p lay ts len).lay) ∧
        (posL lay').Nodup ∧ (∀ y ∈ posL lay', y < l) ∧ lay'.Pairwise (Apart cfg) ∧ ts'.Pairwise (Apart cfg) := by
  induction h with
  | here lay ts => intro p len h1 h2 h3 _ h5 _; exact ⟨p, len, Nat.le_refl _, fun _ h => h, fun _ h => h, h1, h2, h3, h5⟩
  | @under lay ts k0 k x n as0 as cs0 lay' cs ts' ho ht hk _ ih =>
    intro p len h1 h2 h3 h4 h5 h6
    obtain ⟨ts₁, ts₂, rfl⟩ := List.append_of_mem ht
    have hc : compat cfg (.elem k0 x n as0 cs0) (.elem k () n as cs) = true := by
      simp [compat, T.keyOf, hk]
    obtain ⟨av', l, g1, g2, g3, g4, g5⟩ := split_upd cfg p (.elem k () n as cs) ts₁ ts₂ lay len
    have hin : T.elem k0 x n as0 cs0 ∈ av' := g3 _ ho fun s hs => by
      cases hq : compat cfg (.elem k0 x n as0 cs0) s with
      | false => rfl
      | true =>
        have := (List.pairwise_append.mp h5).2.2 s hs _ List.mem_cons_self
        unfold Apart at this
        rw [key_trans cfg L _ _ _ (key_symm cfg L _ _ (compat_pl cfg hq)) (compat_pl cfg hc)] at this; cases this
    have hp : (pick cfg (.elem k () n as cs) av').1 = some (.elem k0 x n as0 cs0) := by
      rcases pick_spec cfg (.elem k () n as cs) av' with ⟨_, _, h⟩ | ⟨a, o, b, h, h', hco, _⟩
      · rw [h _ hin] at hc; cases hc
      · rw [h']
        have hm : o ∈ lay := g2 o (h ▸ List.mem_append_right _ List.mem_cons_self)
        exact congrArg some (pair_eq cfg L h3 hm ho
          (key_trans cfg L _ _ _ (compat_pl cfg hco) (key_symm cfg L _ _ (compat_pl cfg hc))))
    rw [hp] at g4 g5
    simp only [updT] at g4 g5
    have hs := pos_mem ho
    obtain ⟨hb1, hb2⟩ := sep_mem cfg h4 ho
    obtain ⟨hd1, hd2⟩ := sep_mem cfg h6 ht
    obtain ⟨p', l', i1, i2, i3, i4⟩ := ih x l (h1.sublist hs) (fun y hy => Nat.lt_of_lt_of_le (h2 y (hs.subset hy)) g1)
      hb1 hb2 hd1 hd2
    exact ⟨p', l', Nat.le_trans g1 i1, fun c hc => g4 c (List.mem_append_right _ (List.mem_append_left _ (i2 c hc))),
      fun e he => (els_mem g5).2 e (i3 e he), i4⟩

theorem keyOf_erase (t : T V Nat) : (erase t).keyOf = t.keyOf := by cases t <;> rfl

mutual
theorem sepT_erase : ∀ (t : T V Nat), SepT cfg (erase t) → SepT cfg t
  | .text _ _ _, _ => trivial
  | .comment _ _ _ _, _ => trivial
  | .elem _ _ n as cs, h => by
    simp only [erase, SepT] at h ⊢
    exact ⟨pair_erase cs h.1, sepL_erase cs h.2⟩
theorem sepL_erase : ∀ (ts : List (T V Nat)), SepL cfg (eraseL ts) → SepL cfg ts
  | [], _ => trivial
  | t :: ts, h => by
    simp only [eraseL, SepL] at h ⊢
    exact ⟨sepT_erase t h.1, sepL_erase ts h.2⟩
theorem pair_erase : ∀ (ts : List (T V Nat)), (eraseL ts).Pairwise (Apart cfg) → ts.Pairwise (Apart cfg)
  | [], _ => .nil
  | t :: ts, h => by
    simp only [eraseL, List.pairwise_cons] at h ⊢
    refine ⟨fun u hu => ?_, pair_erase ts h.2⟩
    have : erase u ∈ eraseL ts := by
      clear h
      induction ts with
      | nil => simp at hu
      | cons a ts ih =>
        simp only [eraseL, List.mem_cons]
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inl rfl
        · exact .inr (ih hu)
    have := h.1 _ this
    unfold Apart at this ⊢
    rwa [keyOf_erase, keyOf_erase] at this
end

/-- An update of a component: the trees `lay` that are mounted are those of the template in a scope, and
    `ts` are its trees in another scope. -/
structure Update (root : List Node) (st : Store Nat V) (p len : Nat) (r : Rec Nat V) (pre : List Nat)
    (lay : List (T V Nat)) (ts : List (T V Unit)) : Prop where
  mounted : Mounted cfg st p r pre lay len
  old : ∃ n sc, evRoot cfg n root sc = .ok (eraseL lay)
  new : ∃ n sc, evRoot cfg n root sc = .ok ts

section dyn
variable {root : List Node} {st : Store Nat V} {p len : Nat} {r : Rec Nat V} {pre : List Nat}
  {lay lay' : List (T V Nat)} {ts ts' : List (T V Unit)}

theorem update_level (L : KeyLaw cfg) (h : Update cfg root st p len r pre lay ts) (hl : Level cfg lay ts lay' ts') :
    ∃ p' l, len ≤ l ∧ (∀ c ∈ (updL cfg p' lay' ts' l).calls, c ∈ (updL cfg p lay ts len).calls) ∧
      (∀ e ∈ elsL (updL cfg p' lay' ts' l).lay, e ∈ elsL (updL cfg p lay ts len).lay) ∧
      (posL lay').Nodup ∧ (∀ y ∈ posL lay', y < l) ∧ lay'.Pairwise (Apart cfg) ∧ ts'.Pairwise (Apart cfg) := by
  obtain ⟨n, sc, h0⟩ := h.old
  obtain ⟨n', sc', h1⟩ := h.new
  obtain ⟨a1, a2⟩ := ev_sep cfg n root sc _ h0
  obtain ⟨b1, b2⟩ := ev_sep cfg n' root sc' _ h1
  exact level_upd cfg L hl p len h.mounted.nodup h.mounted.below (pair_erase cfg _ a1) (sepL_erase cfg _ a2) b1 b2

/-- **A changed tag gives a new element** (renderer.construct.svelte-element): at any depth, when an element
    of the new tree has another name than the mounted element at the same place, the mounted one is
    removed, `createElement` is called with the new name, and the element of the new tree is a node that
    did not exist. Only a `svelte:element` can change the name at a place (`dyn_place`). -/
theorem dyn_replaced (L : KeyLaw cfg) (h : Update cfg root st p len r pre lay ts) (hl : Level cfg lay ts lay' ts')
    {k0 k : List (KS V)} {x : Nat} {a b : String} {as0 as : List (String × V)} {cs0 : List (T V Nat)}
    {cs : List (T V Unit)} (ho : T.elem k0 x a as0 cs0 ∈ lay') (ht : T.elem k () b as cs ∈ ts')
    (hk : samePl cfg k0 k = true) (hab : a ≠ b) :
    Call.remove x ∈ (updL cfg p lay ts len).calls ∧
      Call.create false (.element b) ∈ (updL cfg p lay ts len).calls ∧
      ∃ y, len ≤ y ∧ ⟨y, k, b, as⟩ ∈ elsL (updL cfg p lay ts len).lay := by
  obtain ⟨p', l, h1, h2, h3, h4, h5, h6, h7⟩ := update_level cfg L h hl
  have hno : compat cfg (.elem k0 x a as0 cs0) (.elem k () b as cs) = false := by simp [compat, hab]
  constructor
  · obtain ⟨u, w, rfl⟩ := List.append_of_mem ho
    refine h2 _ (old_removed cfg (.elem k0 x a as0 cs0) ts' p' u w l (fun s hs => ?_) h4 h5).1
    cases hq : compat cfg (.elem k0 x a as0 cs0) s with
    | false => rfl
    | true =>
      have := pair_eq cfg L h7 hs ht (key_trans cfg L _ _ _ (key_symm cfg L _ _ (compat_pl cfg hq)) hk)
      rw [this, hno] at hq; cases hq
  · obtain ⟨ts₁, ts₂, rfl⟩ := List.append_of_mem ht
    obtain ⟨av', l', g1, g2, _, g4, g5⟩ := split_upd cfg p' (.elem k () b as cs) ts₁ ts₂ lay' l
    have hp : (pick cfg (.elem k () b as cs) av').1 = none := by
      rcases pick_spec cfg (.elem k () b as cs) av' with ⟨h, _, _⟩ | ⟨u, o, w, h, _, hco, _⟩
      · exact h
      · have hm : o ∈ lay' := g2 o (h ▸ List.mem_append_right _ List.mem_cons_self)
        have := pair_eq cfg L h6 hm ho (key_trans cfg L _ _ _ (compat_pl cfg hco) (key_symm cfg L _ _ hk))
        rw [this, hno] at hco; cases hco
    rw [hp] at g4 g5
    simp only [updT] at g4 g5
    exact ⟨h2 _ (g4 _ List.mem_cons_self), l', Nat.le_trans h1 g1, h3 _ (els_mem g5).1⟩

/-- **An unchanged tag keeps the element** (renderer.construct.svelte-element): at any depth, the mounted
    element at the same place with the same name stays the same node, with the new items. -/
theorem dyn_kept (L : KeyLaw cfg) (h : Update cfg root st p len r pre lay ts) (hl : Level cfg lay ts lay' ts')
    {k0 k : List (KS V)} {x : Nat} {a : String} {as0 as : List (String × V)} {cs0 : List (T V Nat)}
    {cs : List (T V Unit)} (ho : T.elem k0 x a as0 cs0 ∈ lay') (ht : T.elem k () a as cs ∈ ts')
    (hk : keyEq cfg k0 k = true) : ⟨x, k, a, as⟩ ∈ elsL (updL cfg p lay ts len).lay := by
  obtain ⟨p', l, _, _, h3, _, _, h6, h7⟩ := update_level cfg L h hl
  have hc : compat cfg (.elem k0 x a as0 cs0) (.elem k () a as cs) = true := by simp [compat, T.keyOf, hk]
  obtain ⟨ts₁, ts₂, rfl⟩ := List.append_of_mem ht
  obtain ⟨av', l', _, g2, g3, _, g5⟩ := split_upd cfg p' (.elem k () a as cs) ts₁ ts₂ lay' l
  have hin : T.elem k0 x a as0 cs0 ∈ av' := g3 _ ho fun s hs => by
    cases hq : compat cfg (.elem k0 x a as0 cs0) s with
    | false => rfl
    | true =>
      have := (List.pairwise_append.mp h7).2.2 s hs _ List.mem_cons_self
      unfold Apart at this
      rw [key_trans cfg L _ _ _ (key_symm cfg L _ _ (compat_pl cfg hq)) (compat_pl cfg hc)] at this; cases this
  have hp : (pick cfg (.elem k () a as cs) av').1 = some (.elem k0 x a as0 cs0) := by
    rcases pick_spec cfg (.elem k () a as cs) av' with ⟨_, _, h⟩ | ⟨u, o, w, h, h', hco, _⟩
    · rw [h _ hin] at hc; cases hc
    · rw [h']
      have hm : o ∈ lay' := g2 o (h ▸ List.mem_append_right _ List.mem_cons_self)
      exact congrArg some (pair_eq cfg L h6 hm ho
        (key_trans cfg L _ _ _ (compat_pl cfg hco) (key_symm cfg L _ _ (compat_pl cfg hc))))
  rw [hp] at g5
  simp only [updT] at g5
  exact h3 _ (els_mem g5).1

/-- **An element whose place is empty is removed** (renderer.construct.svelte-element): at any depth, such as
    the element of `svelte:element` when the value of `this` becomes falsy. -/
theorem dyn_gone (L : KeyLaw cfg) (h : Update cfg root st p len r pre lay ts) (hl : Level cfg lay ts lay' ts')
    {o : T V Nat} (ho : o ∈ lay') (hk : ∀ t ∈ ts', samePl cfg o.keyOf t.keyOf = false) :
    Call.remove o.at ∈ (updL cfg p lay ts len).calls := by
  obtain ⟨p', l, _, h2, _, h4, h5, _, _⟩ := update_level cfg L h hl
  obtain ⟨u, w, rfl⟩ := List.append_of_mem ho
  refine h2 _ (old_removed cfg o ts' p' u w l (fun s hs => ?_) h4 h5).1
  cases hq : compat cfg o s with
  | false => rfl
  | true => have := hk s hs; rw [compat_pl cfg hq] at this; cases this

end dyn

/-! ### The place of a `svelte:element` -/

/-- The keys of a list start with a position that satisfies `q`. -/
def PosIn (q : Nat → Prop) (ts : List (T V Unit)) : Prop := ∀ t ∈ ts, ∃ j r, t.keyOf = .pos j :: r ∧ q j

theorem posIn_pre (q : Nat → Prop) {i : Nat} (h : q i) (a : List (T V Unit)) : PosIn q (a.map (T.pre (.pos i))) := by
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  exact ⟨i, _, keyOf_pre _ u, h⟩

/-- The nodes of one node of the markup in the tree of its fragment: their keys start with a position
    `i + j`, where `j` depends only on the nodes before it and not on the scope, and no other node has
    this position. -/
theorem place_split : ∀ (m : Nat) (a : List Node), a.length ≤ m → ∀ (nd : Node) (b : List Node), isRun nd = false →
    ∃ j, ∀ (n : Nat) (f : FCtx) (fns : Ns) (sc : EScope V) (i : Nat) (ts : List (T V Unit)),
      evRuns cfg n f fns sc i (a ++ nd :: b) = .ok ts → ∃ n' A c B, evNode cfg n' f fns sc nd = .ok c ∧
        ts = A ++ (c.map (T.pre (.pos (i + j))) ++ B) ∧ PosIn (· < i + j) A ∧ PosIn (i + j < ·) B := by
  have base : ∀ (nd : Node) (b : List Node), isRun nd = false →
      ∀ (n : Nat) (f : FCtx) (fns : Ns) (sc : EScope V) (i : Nat) (ts : List (T V Unit)),
        evRuns cfg n f fns sc i (nd :: b) = .ok ts → ∃ n' A c B, evNode cfg n' f fns sc nd = .ok c ∧
          ts = A ++ (c.map (T.pre (.pos (i + 0))) ++ B) ∧ PosIn (· < i + 0) A ∧ PosIn (i + 0 < ·) B := by
    intro nd b hr n f fns sc i ts he
    cases n with
    | zero => cases he
    | succ n =>
      simp only [evRuns, hr, Bool.false_eq_true, ite_false] at he
      obtain ⟨c, h1, he⟩ := E.bind_ok he
      obtain ⟨tl, h2, he⟩ := E.bind_ok he
      cases E.pure_ok he
      refine ⟨n, [], c, tl, h1, rfl, fun t ht => by simp at ht, fun t ht => ?_⟩
      obtain ⟨k, r, h3, j, h4, rfl⟩ := ((ev_sep_all cfg n).2.1 _ _ _ _ _ _ h2).2.2 t ht
      exact ⟨j, r, h3, by omega⟩
  have join : ∀ {a : List Node} {nd : Node} {b : List Node} {j i n : Nat} {f : FCtx} {fns : Ns} {sc : EScope V}
      {hd tl : List (T V Unit)}, (∃ n' A c B, evNode cfg n' f fns sc nd = .ok c ∧
        tl = A ++ (c.map (T.pre (.pos (i + 1 + j))) ++ B) ∧ PosIn (· < i + 1 + j) A ∧ PosIn (i + 1 + j < ·) B) →
      PosIn (· = i) hd → ∃ n' A c B, evNode cfg n' f fns sc nd = .ok c ∧
        hd ++ tl = A ++ (c.map (T.pre (.pos (i + (j + 1)))) ++ B) ∧ PosIn (· < i + (j + 1)) A ∧
          PosIn (i + (j + 1) < ·) B := by
    intro a nd b j i n f fns sc hd tl ⟨n', A, c, B, h1, h2, h3, h4⟩ hh
    have e : i + 1 + j = i + (j + 1) := by omega
    rw [e] at h2 h3 h4
    refine ⟨n', hd ++ A, c, B, h1, by rw [h2, List.append_assoc], fun t ht => ?_, h4⟩
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨k, r, h, rfl⟩ := hh t ht; exact ⟨k, r, h, by omega⟩
    · exact h3 t ht
  intro m
  induction m with
  | zero =>
    intro a ha nd b hr
    obtain rfl : a = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨0, base nd b hr⟩
  | succ m ih =>
    intro a ha nd b hr
    cases a with
    | nil => exact ⟨0, base nd b hr⟩
    | cons d a =>
      have ha : a.length ≤ m := by simp at ha; omega
      by_cases hd : isRun d = true
      · have hdrop : ∀ a : List Node, (a ++ nd :: b).dropWhile isRun = a.dropWhile isRun ++ nd :: b := by
          intro a
          induction a with
          | nil => simp [hr]
          | cons u a iha => by_cases hu : isRun u = true <;> simp [hu, iha]
        obtain ⟨j, hj⟩ := ih (a.dropWhile isRun)
          (Nat.le_trans (List.dropWhile_sublist (l := a) isRun).length_le ha) nd b hr
        refine ⟨j + 1, fun n f fns sc i ts he => ?_⟩
        cases n with
        | zero => cases he
        | succ n =>
          simp only [List.cons_append, evRuns, hd, ite_true] at he
          obtain ⟨s, _, he⟩ := E.bind_ok he
          obtain ⟨tl, h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          rw [List.dropWhile_cons_of_pos hd, hdrop] at h2
          exact join (a := a) (b := b) (n := n) (hd := [.text [.pos i] () s]) (hj _ _ _ _ _ _ h2)
            fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact ⟨i, [], rfl, rfl⟩
      · obtain ⟨j, hj⟩ := ih a ha nd b hr
        refine ⟨j + 1, fun n f fns sc i ts he => ?_⟩
        cases n with
        | zero => cases he
        | succ n =>
          simp only [List.cons_append, evRuns, hd, ite_false, Bool.false_eq_true] at he
          obtain ⟨c, _, he⟩ := E.bind_ok he
          obtain ⟨tl, h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact join (a := a) (b := b) (n := n) (hj _ _ _ _ _ _ h2) (posIn_pre (· = i) rfl c)

/-- **The place of a `svelte:element`** (renderer.construct.svelte-element): there is a position `j`, the same
    for every scope, such that in the tree of its fragment the element of a truthy value `t` of `this` has
    the key `j, t` and the name `t`, and for a falsy value no node is at this place. -/
theorem dyn_place {e : Element} (hf : e.form = .special .element) (a b : List Node) :
    ∃ j, ∀ (n : Nat) (f : FCtx) (fns : Ns) (sc : EScope V) (ts : List (T V Unit)),
      evRuns cfg n f fns sc 0 (a ++ .element e :: b) = .ok ts → ∃ v, dynTag cfg sc e.attributes = .ok v ∧
        ((cfg.C.truthy v = false ∧ ∀ t ∈ ts, ∀ s, samePl cfg [.pos j, .tag s] t.keyOf = false) ∨
          (cfg.C.truthy v = true ∧ ∃ t items kids, cfg.C.string? v = some t ∧
            elemItems cfg true sc (e.attributes.filter notThis) = .ok items ∧
            T.elem [.pos j, .tag t] () t items kids ∈ ts)) := by
  obtain ⟨j, hj⟩ := place_split cfg a.length a (Nat.le_refl _) (.element e) b rfl
  refine ⟨j, fun n f fns sc ts he => ?_⟩
  obtain ⟨n', A, c, B, h1, rfl, h2, h3⟩ := hj n f fns sc 0 ts he
  rw [Nat.zero_add] at h2 h3 ⊢
  cases n' with
  | zero => cases h1
  | succ n' =>
    obtain ⟨v, h4, h5⟩ := dyn_name cfg hf h1
    refine ⟨v, h4, ?_⟩
    rcases h5 with ⟨h5, rfl⟩ | ⟨h5, t, items, kids, h6, h7, rfl⟩
    · refine .inl ⟨h5, fun t ht s => ?_⟩
      have far : ∀ {i : Nat} {r : List (KS V)}, i ≠ j → samePl cfg [.pos j, .tag s] (.pos i :: r) = false := by
        intro i r hi
        simp only [samePl, ksPl, ksEq]
        rw [show (j == i) = false by simpa using Ne.symm hi, Bool.false_and]
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨i, r, h, hi⟩ := h2 t ht; rw [h]; exact far (by omega)
      · rcases List.mem_append.mp ht with ht | ht
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ht; subst ht
          simp [marker, T.pre, T.keyOf, samePl]
        · obtain ⟨i, r, h, hi⟩ := h3 t ht; rw [h]; exact far (by omega)
    · refine .inr ⟨h5, t, items, kids, h6, h7, List.mem_append_right _ (List.mem_append_left _ ?_)⟩
      simp [T.pre]

/-- **`svelte:element` in an update** (renderer.construct.svelte-element): a fragment that is the template of
    the component or the content of an element, in an update from the scope of `q0` to the scope of `q1`.
    Let `v0` and `v1` be the values of `this`. If `v1` is another String than `v0`, then
    `createElement(v1)` is called, the element with the name `v1` and the items of the new scope is a new
    node, and the old element is removed; if it is the same String, the element is the same node; if `v1`
    is falsy, the old element is removed. If `v0` was falsy, an element for `v1` is in the new tree
    (`dyn_place`). -/
theorem dyn_fragment (L : KeyLaw cfg) {root : List Node} {st : Store Nat V} {p len : Nat} {r : Rec Nat V}
    {pre : List Nat} {lay lay' : List (T V Nat)} {ts ts' : List (T V Unit)}
    (h : Update cfg root st p len r pre lay ts) (hl : Level cfg lay ts lay' ts') {n0 n1 : Nat} {f : FCtx} {par : PKind}
    {k0 k1 : KS V} {body : List Node} {s0 s1 : EScope V} (h0 : evFrag cfg n0 ⟨k0, f, par, s0, body⟩ = .ok (eraseL lay'))
    (h1 : evFrag cfg n1 ⟨k1, f, par, s1, body⟩ = .ok ts') {e : Element} (hf : e.form = .special .element)
    (he : .element e ∈ body) :
    ∃ sc0 sc1 v0 v1, fragSc cfg (f.resetC (fragNs f.cls f.inh par body)) s0 body = .ok sc0 ∧
      fragSc cfg (f.resetC (fragNs f.cls f.inh par body)) s1 body = .ok sc1 ∧
      dynTag cfg sc0 e.attributes = .ok v0 ∧ dynTag cfg sc1 e.attributes = .ok v1 ∧
      (cfg.C.truthy v0 = true → ∃ x a, cfg.C.string? v0 = some a ∧ (∃ k as cs, T.elem k x a as cs ∈ lay') ∧
        (cfg.C.truthy v1 = false → Call.remove x ∈ (updL cfg p lay ts len).calls) ∧
        (cfg.C.truthy v1 = true → ∃ b items k, cfg.C.string? v1 = some b ∧
          elemItems cfg true sc1 (e.attributes.filter notThis) = .ok items ∧
          (a = b → ⟨x, k, b, items⟩ ∈ elsL (updL cfg p lay ts len).lay) ∧
          (a ≠ b → Call.remove x ∈ (updL cfg p lay ts len).calls ∧
            Call.create false (.element b) ∈ (updL cfg p lay ts len).calls ∧
            ∃ y, len ≤ y ∧ ⟨y, k, b, items⟩ ∈ elsL (updL cfg p lay ts len).lay))) := by
  have hg : sg cfg.preserveComments (.element e) = true := by simp [sg, inPlace, Lower.rendersInPlace, hf]; rfl
  obtain ⟨a, b, hab⟩ := List.append_of_mem (clean_keeps cfg (f := f) (fns := fragNs f.cls f.inh par body) he hg)
  obtain ⟨j, hj⟩ := dyn_place cfg hf a b
  cases n0 with
  | zero => cases h0
  | succ n0 =>
    cases n1 with
    | zero => cases h1
    | succ n1 =>
      simp only [evFrag, hab] at h0 h1
      obtain ⟨sc0, g0, h0⟩ := E.bind_ok h0
      obtain ⟨sc1, g1, h1⟩ := E.bind_ok h1
      obtain ⟨v0, i0, j0⟩ := hj _ _ _ _ _ h0
      obtain ⟨v1, i1, j1⟩ := hj _ _ _ _ _ h1
      refine ⟨sc0, sc1, v0, v1, g0, g1, i0, i1, fun ht => ?_⟩
      rcases j0 with ⟨h, _⟩ | ⟨_, t0, as0, cs0, h2, _, h3⟩
      · rw [h] at ht; cases ht
      · obtain ⟨x, cs0', hx⟩ : ∃ x cs, T.elem [.pos j, .tag t0] x t0 as0 cs ∈ lay' := unerase _ h3
        refine ⟨x, t0, h2, ⟨_, _, _, hx⟩, fun hv => ?_, fun hv => ?_⟩
        · rcases j1 with ⟨_, h4⟩ | ⟨h4, _⟩
          · exact dyn_gone cfg L h hl hx fun t ht => h4 t ht t0
          · rw [hv] at h4; cases h4
        · rcases j1 with ⟨h4, _⟩ | ⟨_, t1, as1, cs1, h4, h5, h6⟩
          · rw [hv] at h4; cases h4
          · refine ⟨t1, as1, [.pos j, .tag t1], h4, h5, fun hab => ?_, fun hab => ?_⟩
            · subst hab; exact dyn_kept cfg L h hl hx h6 (by simp [keyEq, ksEq])
            · exact dyn_replaced cfg L h hl hx h6 (by simp [samePl, ksPl, ksEq]) hab
where
  unerase {k : List (KS V)} {n : String} {as : List (String × V)} {cs : List (T V Unit)} :
      ∀ (l : List (T V Nat)), T.elem k () n as cs ∈ eraseL l → ∃ x cs', T.elem k x n as cs' ∈ l
    | [], h => by simp [eraseL] at h
    | t :: l, h => by
      simp only [eraseL, List.mem_cons] at h
      rcases h with h | h
      · cases t with
        | elem k' x n' as' cs' =>
          simp only [erase, T.elem.injEq] at h
          obtain ⟨rfl, _, rfl, rfl, _⟩ := h
          exact ⟨x, cs', List.mem_cons_self⟩
        | _ => simp [erase] at h
      · obtain ⟨x, cs', h⟩ := unerase l h
        exact ⟨x, cs', List.mem_cons_of_mem _ h⟩

/-! ## The exception for `autofocus`, and false -/

/-- **`autofocus`** (renderer.attr.value-as-is, the exception): also when the implementation removes a falsy
    `autofocus` in a spread or on a `svelte:element`, a truthy value is passed as it is; without a spread
    and on a regular element, every value is. -/
theorem attr_auto {dyn : Bool} {sc : EScope V} {its l₁ l₂ : List AttrItem} {a : Attribute}
    {items : List (String × V)} (h : elemItems cfg dyn sc its = .ok items) (hi : its = l₁ ++ .attribute a :: l₂)
    (hn : NoLater cfg dyn sc its l₂ "autofocus") (ha : a.name = "autofocus") :
    ∃ v, attrVal cfg (spreadMode dyn its) "autofocus" sc (Lower.avalOf a.value) = .ok v ∧
      (spreadMode dyn its = false ∨ cfg.C.truthy v = true → oget items "autofocus" = some v) := by
  obtain ⟨raw, sp, c, s, h1, _, h3, h4, hg⟩ := elem_parts cfg h
  obtain ⟨x, vs, b, rfl, h5, h6⟩ : ∃ a' v b, raw = a' ++ (v ++ b) ∧
      itemVals cfg (spreadMode dyn its) sc (.attribute a) = .ok v ∧ rawVals cfg (spreadMode dyn its) sc l₂ = .ok b := by
    have : ∀ m, rawVals cfg m sc its = .ok raw → ∃ a' v b, raw = a' ++ (v ++ b) ∧
        itemVals cfg m sc (.attribute a) = .ok v ∧ rawVals cfg m sc l₂ = .ok b := by
      intro m hm; rw [hi] at hm; exact raw_split cfg _ l₂ l₁ raw hm
    exact this _ h1
  have hev : isEvent a = false := by simp [isEvent, ha]
  simp only [itemVals, hev, Bool.and_false, Bool.false_eq_true, ite_false, ha] at h5
  obtain ⟨v, h7, h5⟩ := E.bind_ok h5
  cases E.pure_ok h5
  refine ⟨v, h7, fun hv => ?_⟩
  have hl : lastOf (x ++ ([("autofocus", v)] ++ b) ++ (c ++ s)) "autofocus" = some v := by
    rw [last_append, last_none, last_append, last_append, last_none (hn b h6)]
    · simp [lastOf]
    · intro hm
      obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
      rcases List.mem_append.mp hp with hp | hp
      · rw [classItem_key cfg h3 p hp] at he; exact absurd he (by decide)
      · rw [styleItem_key cfg h4 p hp] at he; exact absurd he (by decide)
  rw [hg, hl]
  split
  · rename_i hm
    have hv : cfg.C.truthy v = true := hv.resolve_left (by rw [hm]; decide)
    rw [ite_eq_left (by decide +kernel)]
    simp [fixAuto, hv]
  · rfl

/-- **`false` is set like any other value** (renderer.attr.nullish): when only null and undefined are nullish,
    an item whose value is neither is set if the element did not have it before. -/
theorem false_set {isNull : V → Prop} (hN : ∀ v, cfg.C.nullish v = true ↔ isNull v) (hs : SameOK cfg)
    {st : Store Nat V} {p len : Nat} {r : Rec Nat V} {pre : List Nat} {lay : List (T V Nat)}
    (h : Mounted cfg st p r pre lay len) (ts : List (T V Unit)) {e : El V}
    (he : e ∈ elsL (updL cfg p lay ts len).lay) {k : String} {v : V} (hi : oget e.items k = some v)
    (hv : ¬ isNull v) (hc : want cfg (before lay e.x) k ≠ some v) :
    Call.setAttr e.x k v ∈ (updL cfg p lay ts len).calls :=
  changed_set cfg hs h ts he hi (by
    cases hq : cfg.C.nullish v with
    | false => rfl
    | true => exact absurd ((hN v).mp hq) hv) hc

end SvelteElements.Pkg22CustomRenderers03
