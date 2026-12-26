/-
  Annex D.7 (SvelteSSR), package "19-custom-elements-08": the data of custom elements during hydration
  (ce.data.hydration).

  * `claimL_trace`: hydration with any server-rendered nodes performs the calls of `performAll`, the ones
    of a client mount, for the custom elements of the instance in document order;
  * `hydrate_data`: for whole programs and any children of the target, every custom element of the page has
    one call for each attribute that SetCustomElementData applies to, in source order, with the value of
    the client, and an attribute named like a setter of a defined element is assigned to the property;
  * `ce_calls`: these attributes are those of the start tag other than `class`, `style`, `autofocus` and
    event attributes, with the values of their expressions on the client;
  * `el_data`: every custom element that the template instantiates is among those of `hydrate_data`;
  * `hydrated_attrs`, `hydrated_attr_value`: an attribute that a call sets or removes has the state that the client gives it,
    whatever the server rendered, on the element that hydration claimed.
-/
import SvelteSSR.Pkg19CustomElements08Names
import SvelteElements.HostProofs

namespace SvelteSSR.Pkg19CustomElements08

open SvelteCore SvelteRender SvelteSSR SvelteElements SvelteElements.CE.Full

variable {V : Type}

/-! ## The custom elements of an instance -/

mutual
/-- The data of the custom elements of an output, in document order. -/
def Out.ces : Out V → List (CeData V)
  | .text _ => []
  | .el _ _ t kids => t.ce.toList ++ Out.cesL kids
  | .slotEl _ kids => Out.cesL kids
  | .block _ kids => Out.cesL kids
  | .inst _ kids => Out.cesL kids
/-- `Out.ces` of a list. -/
def Out.cesL : List (Out V) → List (CeData V)
  | [] => []
  | x :: xs => x.ces ++ Out.cesL xs
end

variable (S : XCtx V) (G : Reg)

/-- `perform` for each custom element, in order. -/
def performAll (seen : List String) : List (CeData V) → List (Performed V) × List String
  | [] => ([], seen)
  | c :: cs =>
    let a := perform S G seen c
    let b := performAll a.2 cs
    (a.1 :: b.1, b.2)

theorem performAll_append : ∀ (seen : List String) (a b : List (CeData V)),
    performAll S G seen (a ++ b) =
      ((performAll S G seen a).1 ++ (performAll S G (performAll S G seen a).2 b).1,
        (performAll S G (performAll S G seen a).2 b).2)
  | _, [], _ => rfl
  | seen, c :: a, b => by simp only [List.cons_append, performAll, performAll_append]

mutual
/-- A client mount performs the calls of every custom element, in document order. -/
theorem fresh_trace (M : Markers) : ∀ (seen : List String) (x : Out V),
    ((fresh S G M seen x).trace, (fresh S G M seen x).seen) = performAll S G seen x.ces
  | _, .text _ => by simp only [fresh, Out.ces, performAll]
  | seen, .el _ _ ⟨d, some c⟩ kids => by
    have h := freshL_trace M (perform S G seen c).2 kids
    simp only [fresh, Out.ces, Option.toList, List.cons_append, List.nil_append, performAll, ← h]
  | seen, .el _ _ ⟨d, none⟩ kids => by
    have h := freshL_trace M seen kids
    simp only [fresh, Out.ces, Option.toList, List.nil_append, ← h]
  | seen, .slotEl _ kids => by simp only [fresh, Out.ces, ← freshL_trace M seen kids]
  | seen, .block _ kids => by simp only [fresh, Out.ces, ← freshL_trace M seen kids]
  | seen, .inst _ kids => by simp only [fresh, Out.ces, ← freshL_trace M seen kids]
theorem freshL_trace (M : Markers) : ∀ (seen : List String) (xs : List (Out V)),
    ((freshL S G M seen xs).trace, (freshL S G M seen xs).seen) = performAll S G seen (Out.cesL xs)
  | _, [] => by simp only [freshL, Out.cesL, performAll]
  | seen, x :: xs => by
    have h1 := fresh_trace M seen x
    have h2 := freshL_trace M (fresh S G M seen x).seen xs
    simp only [Out.cesL, performAll_append, ← h1, ← h2, freshL]
end

/-! ## Hydration -/

theorem claimBlock_trace {M : Markers} {b : Branch} {new : Made V}
    {cl : List (DNode (Lis V)) → Except HFail (Claimed V)} {T : List (Performed V) × List String}
    (hn : (new.trace, new.seen) = T) (hc : ∀ ns r, cl ns = .ok r → (r.trace, r.seen) = T)
    {ns : List (DNode (Lis V))} {r : Claimed V} (h : claimBlock M b new cl ns = .ok r) :
    (r.trace, r.seen) = T := by
  unfold claimBlock at h
  split at h
  · split at h
    · obtain ⟨r', hr', h⟩ := E.bind_ok h
      split at h
      · split at h
        · cases h
          have := hc _ _ hr'
          exact this
        · cases h
      · cases h
    · split at h
      · split at h
        · cases h; exact hn
        · cases h
      · cases h
  · cases h

mutual
theorem claim_trace (M : Markers) : ∀ (seen : List String) (x : Out V) (ns : List (DNode (Lis V)))
    (r : Claimed V), claim S G M seen x ns = .ok r → (r.trace, r.seen) = performAll S G seen x.ces
  | seen, .text s, ns, r, h => by
    have : (r.trace, r.seen) = ([], seen) := by
      unfold claim at h
      split at h <;> first | (cases h; rfl) | skip
      all_goals simp_all
    rw [this]; simp only [Out.ces, performAll]
  | seen, .el ns0 tag ⟨d, ce⟩ kids, ns, r, h => by
    match ns with
    | .element ns' n' as' ls' cs' :: rest =>
      cases ce with
      | some c =>
        simp only [claim] at h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        split at h
        · cases h
          have := claimL_trace M _ kids cs' k hk
          simp only [Out.ces, Option.toList, List.cons_append, List.nil_append, performAll, ← this]
        · cases h
      | none =>
        simp only [claim] at h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        split at h
        · cases h
          have := claimL_trace M _ kids cs' k hk
          simp only [Out.ces, Option.toList, List.nil_append, ← this]
        · cases h
    | [] => simp only [claim] at h; cases h
    | .text _ :: _ => simp only [claim] at h; cases h
    | .comment _ :: _ => simp only [claim] at h; cases h
    | .raw _ :: _ => simp only [claim] at h; cases h
  | seen, .slotEl name kids, ns, r, h => by
    simp only [claim] at h
    cases h
    exact fresh_trace S G M seen (.slotEl name kids)
  | seen, .block b kids, ns, r, h => by
    simp only [claim] at h
    simp only [Out.ces]
    exact claimBlock_trace (freshL_trace S G M seen kids) (fun ns r => claimL_trace M seen kids ns r) h
  | seen, .inst _ kids, ns, r, h => by
    simp only [claim] at h
    simp only [Out.ces]
    exact claimBlock_trace (freshL_trace S G M seen kids) (fun ns r => claimL_trace M seen kids ns r) h
/-- **Hydration performs the calls of a client mount** (ce.data.hydration), whatever nodes `ns` the server
    rendered. -/
theorem claimL_trace (M : Markers) : ∀ (seen : List String) (xs : List (Out V)) (ns : List (DNode (Lis V)))
    (r : Claimed V), claimL S G M seen xs ns = .ok r → (r.trace, r.seen) = performAll S G seen (Out.cesL xs)
  | _, [], ns, r, h => by simp only [claimL] at h; cases h; simp only [Out.cesL, performAll]
  | seen, x :: xs, ns, r, h => by
    simp only [claimL] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    cases h
    have h1 := claim_trace M seen x ns a ha
    have h2 := claimL_trace M a.seen xs a.left b hb
    simp only [Out.cesL, performAll_append, ← h1, ← h2]
end

/-! ## One custom element -/

/-- The calls of `ceRun` on a custom element whose key is not defined leave the keys seen as they are. -/
theorem ceRun_at (D : DOracle V) (key : String) (d : Bool) (st : List String) :
    ∀ (m : DataMemo) (l : List (String × V)),
      (ceRun D key d st m l).1.map (·.1) = l.map (·.1) ∧
      ∀ (i : Nat) (n : String) (v : V), l[i]? = some (n, v) →
        ∃ m' : DataMemo, (d = false → m'.seen = m.seen) ∧
          (ceRun D key d st m l).1[i]? = some (n, (setCEData D key d st m' n v).1)
  | m, [] => ⟨rfl, fun i n v h => by simp at h⟩
  | m, (n0, v0) :: l => by
    have ih := ceRun_at D key d st (setCEData D key d st m n0 v0).2 l
    refine ⟨by simp only [ceRun, List.map_cons, ih.1], fun i n v h => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨m, fun _ => rfl, by simp [ceRun]⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      obtain ⟨m', hs, he⟩ := ih.2 i n v h
      refine ⟨m', fun hd => (hs hd).trans ?_, by simpa [ceRun] using he⟩
      subst hd
      simp [setCEData]

/-- What SetCustomElementData does for an attribute that it did not set before on the element
    (sec-setcustomelementdata steps 3 to 7): `known` is the outcome of step 3. There is no case in which it
    does nothing. -/
def firstAct (D : DOracle V) (known : Bool) (setters : List String) (v : V) (name : String) : DataAct V :=
  if (if known then setters.contains name else decide (D.kind v = .object)) = true then .prop v
  else if D.kind v = .undef ∨ D.kind v = .null then .removeAttr
  else .setAttr (D.toStr v)

/-- The first call for a name on an element does what `firstAct` says. -/
theorem ceRun_first (D : DOracle V) (key : String) (d : Bool) (st : List String) :
    ∀ (m : DataMemo) (l : List (String × V)) (i : Nat) (n : String) (v : V), l[i]? = some (n, v) →
      (∀ p ∈ l.take i, p.1 ≠ n) → getAttr n m.last = none →
      (ceRun D key d st m l).1[i]? = some (n, firstAct D (d || m.seen.contains key) st v n)
  | _, [], _, _, _, h, _, _ => by simp at h
  | m, (n0, v0) :: l, i, n, v, h, hp, hm => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [ceRun, setCEData, ceAct, firstAct, hm]
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      have hn : n ≠ n0 := Ne.symm (hp (n0, v0) (by simp))
      have ih := ceRun_first D key d st (setCEData D key d st m n0 v0).2 l i n v h
        (fun p hq => hp p (by rw [List.take_succ_cons]; exact List.mem_cons_of_mem _ hq)) (by
          simp only [setCEData]
          split
          · rw [SvelteElements.CE.getAttr_remAttr_ne hn]; exact hm
          · rw [SvelteElements.CE.getAttr_setAttr_ne _ hn]; exact hm
          · exact hm)
      have hk : (d || (setCEData D key d st m n0 v0).2.seen.contains key) = (d || m.seen.contains key) := by
        cases d <;> simp [setCEData]
      rw [hk] at ih
      simpa [ceRun] using ih

/-- What the calls of one custom element are, for its data `c`:

* one call for each attribute of `c`, in order;
* each of them SetCustomElementData (sec-setcustomelementdata) with the value of the client: the first
  call for a name (a start tag has each name once) assigns the property, removes the attribute or sets it,
  as `firstAct` says. It never does nothing, whatever the server rendered. A key that is not defined counts as
  defined only if an earlier element found it so (`seen`);
* for an attribute named like a setter of a defined custom element, the assignment of the value to the
  property;
* for a start tag with a spread attribute, `spreadAct` of each entry of the merged object, with the value of
  the client. -/
def CallsOf (seen : List String) (c : CeData V) (q : Performed V) : Prop :=
  q.key = c.key ∧ q.acts.map (·.1) = c.calls.map (·.1) ∧
  (c.spread = false → ∀ (i : Nat) (n : String) (v : V), c.calls[i]? = some (n, v) →
    ((∀ p ∈ c.calls.take i, p.1 ≠ n) →
      q.acts[i]? = some (n, firstAct S.data (G.defined c.key || seen.contains c.key) (G.setters c.key) v n)) ∧
    (G.defined c.key = true → n ∈ G.setters c.key → q.acts[i]? = some (n, .prop v))) ∧
  (c.spread = true → q.acts = c.calls.map fun p => (p.1, spreadAct S.data (G.setters c.key) p.2 p.1))

theorem perform_calls (seen : List String) (c : CeData V) : CallsOf S G seen c (perform S G seen c).1 := by
  unfold perform
  split
  · rename_i h
    refine ⟨rfl, by simp [Function.comp_def], fun h' => ?_, fun _ => rfl⟩
    rw [h] at h'; cases h'
  · rename_i hsp
    have h := ceRun_at S.data c.key (G.defined c.key) (G.setters c.key) ⟨seen, []⟩ c.calls
    refine ⟨rfl, h.1, fun _ i n v hi => ⟨fun hp => ?_, fun hd hs => ?_⟩, fun h' => absurd h' hsp⟩
    · exact ceRun_first S.data c.key (G.defined c.key) (G.setters c.key) ⟨seen, []⟩ c.calls i n v hi hp rfl
    · obtain ⟨m, _, hm⟩ := h.2 i n v hi
      rw [hd] at hm ⊢
      rw [data_setter S.data c.key n (G.setters c.key) m v hs] at hm
      exact hm

/-- The keys that are not defined and were not seen are not seen later. -/
theorem perform_seen (seen : List String) (c : CeData V) (key : String) (hd : G.defined key = false)
    (hk : key ∉ seen) : key ∉ (perform S G seen c).2 := by
  unfold perform
  split
  · exact hk
  · have : ∀ (l : List (String × V)) (m : DataMemo), key ∉ m.seen →
        key ∉ (ceRun S.data c.key (G.defined c.key) (G.setters c.key) m l).2.seen := by
      intro l
      induction l with
      | nil => intro m h; exact h
      | cons p l ih =>
        intro m h
        simp only [ceRun]
        refine ih _ ?_
        simp only [setCEData]
        split
        · rename_i hx
          simp only [Bool.and_eq_true] at hx
          rw [List.mem_cons]
          rintro (rfl | h')
          · rw [hd] at hx; cases hx.1
          · exact h h'
        · exact h
    exact this _ _ hk

/-- The calls of all custom elements: the calls number `j` are those of the custom element number `j`. -/
theorem performAll_at : ∀ (seen : List String) (cs : List (CeData V)),
    (performAll S G seen cs).1.length = cs.length ∧
    ∀ (j : Nat) (c : CeData V), cs[j]? = some c →
      ∃ (sn : List String) (q : Performed V), (performAll S G seen cs).1[j]? = some q ∧
        CallsOf S G sn c q ∧ (∀ key, G.defined key = false → key ∉ seen → key ∉ sn)
  | _, [] => ⟨rfl, fun j c h => by simp at h⟩
  | seen, c0 :: cs => by
    have ih := performAll_at (perform S G seen c0).2 cs
    refine ⟨by simp only [performAll, List.length_cons, ih.1], fun j c h => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨seen, _, by simp [performAll], perform_calls S G seen c0, fun _ _ h => h⟩
    | succ j =>
      rw [List.getElem?_cons_succ] at h
      obtain ⟨sn, q, h1, h2, h3⟩ := ih.2 j c h
      exact ⟨sn, q, by simpa [performAll] using h1, h2,
        fun key hd hk => h3 key hd (perform_seen S G seen c0 key hd hk)⟩

/-! ## Pages -/

/-- **ce.data.hydration**: for every program, every choice of the custom element option, every registry of
    custom elements and **any** children `target` of the target (the output of the server for other values, an
    output with other attributes, nodes that do not match at all): when `hydrate` succeeds,

    * the calls on custom elements are those of `mount` with the same props;
    * there is one entry in the trace for each custom element of the page, in document order, and for
      each of them one call of SetCustomElementData for each of its attributes, in source order, with the
      value of the client (`CallsOf`), whether or not the server rendered the same attribute;
    * in particular the setter of a defined custom element is called with the value of the client.

    The attributes are those that the start tag gives (`ce_calls`). -/
theorem hydrate_data (M : Markers) (A : App) (i : Bool) (o : Opts) (fuel : Nat) (seen : List String)
    (name : String) (vals : List (String × V)) (target : List (DNode (Lis V))) (p : Page V)
    (h : hydrateApp S G M A i o fuel seen name vals target = .ok p) :
    (∃ p', mountApp S G M A i o fuel seen name vals = .ok p' ∧ p.trace = p'.trace) ∧
    ∃ os, start S .client (A.mod i o) fuel name vals none = .ok os ∧
      p.trace.length = (Out.cesL os).length ∧
      ∀ (j : Nat) (c : CeData V), (Out.cesL os)[j]? = some c →
        ∃ (sn : List String) (q : Performed V), p.trace[j]? = some q ∧ CallsOf S G sn c q ∧
          (∀ key, G.defined key = false → key ∉ seen → key ∉ sn) := by
  unfold hydrateApp at h
  obtain ⟨os, hos, h⟩ := E.bind_ok h
  have hf := congrArg Prod.fst (freshL_trace S G M seen os)
  dsimp only at hf
  have ht : p.trace = (performAll S G seen (Out.cesL os)).1 := by
    split at h
    · cases h; exact hf
    · split at h
      · rename_i r hr
        have hc := congrArg Prod.fst (claimL_trace S G M seen os _ r hr)
        split at h
        · split at h <;> (cases h; first | exact hc | exact hf)
        · cases h; exact hf
      · cases h; exact hf
  refine ⟨⟨_, by unfold mountApp; rw [hos]; rfl, ht.trans hf.symm⟩, os, hos, ?_⟩
  rw [ht]
  exact performAll_at S G seen _

/-! ## The attributes of a start tag -/

/-- The attributes of a start tag that SetCustomElementData applies to
    (sec-custom-element-data-client): all but `class`, `style`, event attributes (which are other
    constructors of `RAttr`) and `autofocus`. -/
def dataAttrs (items : List Item) : List (String × AVal) :=
  items.filterMap fun i => match i with
    | .plain (.attr n v) => if n = "autofocus" then none else some (n, v)
    | _ => none

theorem ceCalls_flatten (sc : Scope V) : ∀ (items : List Item) (cs : List (List (String × V))),
    items.any Item.isSpread = false → mapR (ceCalls S sc) items = .ok cs →
    mapR (fun p => do
      let w ← attrValue S.srv sc p.2
      pure (p.1, w)) (dataAttrs items) = .ok cs.flatten
  | [], cs, _, h => by cases h; rfl
  | i :: items, cs, hs, h => by
    obtain ⟨y, ys, hy, hys, rfl⟩ := mapR_cons h
    simp only [List.any_cons, Bool.or_eq_false_iff] at hs
    have ih := ceCalls_flatten sc items ys hs.2 hys
    match i with
    | .plain (.attr n v) =>
      by_cases hn : n = "autofocus"
      · simp only [ceCalls, hn, ite_true] at hy
        cases hy
        simpa [dataAttrs, hn] using ih
      · simp only [ceCalls, hn, ite_false] at hy
        obtain ⟨w, hw, hy⟩ := E.bind_ok hy
        cases hy
        have hd : dataAttrs (.plain (.attr n v) :: items) = (n, v) :: dataAttrs items := by
          simp [dataAttrs, hn]
        simp only [hd, mapR, hw, ih]
        rfl
    | .plain (.event _ _) | .plain (.classAttr _ _) | .plain (.styleAttr _) | .plain (.classDir _ _)
    | .plain (.styleDir _ _ _) => simp only [ceCalls] at hy; cases hy; simpa [dataAttrs] using ih
    | .spread e => cases hs.1

/-- **The attributes of the calls** (ce.data.hydration, ce.data.case): the data of a custom element whose
    start tag has no spread attribute are, in source order, its attributes other than `class`, `style`,
    `autofocus` and event attributes, under the names as they are written, with the values of their
    expressions on the client; its key is the `is` attribute or the name of the element. -/
theorem ce_calls (tag : String) (items : List Item) (sc : Scope V) (t : Tag V)
    (hc : isCE .html tag items = true) (hs : items.any Item.isSpread = false)
    (h : cliTag S .html tag items sc = .ok t) :
    ∃ c, t.ce = some c ∧ c.key = ceKey tag (isText items) ∧ c.spread = false ∧
      mapR (fun p => do
        let w ← attrValue S.srv sc p.2
        pure (p.1, w)) (dataAttrs items) = .ok c.calls := by
  unfold cliTag at h
  obtain ⟨acc, _, h⟩ := E.bind_ok h
  rw [hc, hs] at h
  simp only [ite_true] at h
  obtain ⟨cs, hcs, h⟩ := E.bind_ok h
  cases h
  exact ⟨_, rfl, rfl, rfl, ceCalls_flatten S sc items cs hs hcs⟩

/-- **Every custom element of the template has its data in the instance** (ce.data.hydration): a node that is a
    custom element without a spread attribute, wherever the template instantiates it, gives an instance whose
    first custom element data are those of `ce_calls`, followed by those of its children. With `hydrate_data`,
    each attribute of the source that SetCustomElementData applies to is performed during hydration. -/
theorem el_data (mods : String → Option Module) (call : Env V → List Node → R V (List (Out V))) (E : Env V)
    (tag : String) (items : List Item) (kids : List Node) (x : Out V)
    (hc : isCE .html tag items = true) (hs : items.any Item.isSpread = false)
    (h : node S .client mods call E (.el .html tag items kids) = .ok x) :
    ∃ c ks, nodeL S .client mods call E kids = .ok ks ∧ x.ces = c :: Out.cesL ks ∧
      c.key = ceKey tag (isText items) ∧ c.spread = false ∧
      mapR (fun p => do
        let w ← attrValue S.srv E.sc p.2
        pure (p.1, w)) (dataAttrs items) = .ok c.calls := by
  simp only [node, tagOf] at h
  obtain ⟨t, ht, h⟩ := SvelteRender.E.bind_ok h
  obtain ⟨ks, hk, h⟩ := SvelteRender.E.bind_ok h
  cases h
  obtain ⟨c, h1, h2, h3, h4⟩ := ce_calls S tag items E.sc t hc hs ht
  exact ⟨c, ks, hk, by simp only [Out.ces, h1, Option.toList, List.cons_append, List.nil_append], h2, h3, h4⟩

/-! ## The attributes of the hydrated element -/

/-- The attributes of a DOM node as Strings. -/
def strAttrs (as : List (Str × Str)) : List (String × String) :=
  as.map fun p => (String.ofList p.1, String.ofList p.2)

theorem strAttrs_apply (as : List (Str × Str)) (acts : List (String × DataAct V)) :
    strAttrs (applyActs as acts) = acts.foldl ceApply (strAttrs as) := by
  unfold strAttrs applyActs
  rw [List.map_map]
  simp [Function.comp_def]

/-- **The attributes of a hydrated custom element** (ce.data.hydration): hydration of a custom element
    claims an element of the server output, and the element then has, for every name for which a call set or
    removed the attribute, the state that the last such call gives (`lastAttrAct`), as an element that the
    client creates; the attributes `as'` that the server rendered do not matter for it. For another name,
    such as that of a prop with a setter, it keeps what the server rendered. -/
theorem hydrated_attrs (M : Markers) (seen : List String) (ns ns' : Ns) (tag : String) (n' : Str)
    (d : EData V) (c : CeData V) (kids : List (Out V)) (as' : List (Str × Str)) (ls : List (Lis V))
    (cs' rest : List (DNode (Lis V))) (r : Claimed V)
    (h : claim S G M seen (.el ns tag ⟨d, some c⟩ kids) (.element ns' n' as' ls cs' :: rest) = .ok r) :
    ∃ as ks as0 ks0, r.nodes = [.element ns' n' as d.listeners ks] ∧ r.left = rest ∧
      (fresh S G M seen (.el ns tag ⟨d, some c⟩ kids)).nodes = [.element ns tag.toList as0 d.listeners ks0] ∧
      (∀ n s, lastAttrAct n (perform S G seen c).1.acts = some s →
        getAttr n (strAttrs as) = s ∧ getAttr n (strAttrs as0) = s) ∧
      (∀ n, lastAttrAct n (perform S G seen c).1.acts = none →
        getAttr n (strAttrs as) = getAttr n (strAttrs (setAll n' as' (dAttrs d)).1)) := by
  simp only [claim] at h
  obtain ⟨k, hk, h⟩ := E.bind_ok h
  split at h
  · cases h
    refine ⟨_, _, applyActs (dAttrs d) (perform S G seen c).1.acts,
      (freshL S G M (perform S G seen c).2 kids).nodes, rfl, rfl, by simp only [fresh], fun n s hs => ?_, fun n hn => ?_⟩
    · rw [strAttrs_apply, strAttrs_apply, foldl_ceApply, foldl_ceApply, hs]
      exact ⟨rfl, rfl⟩
    · rw [strAttrs_apply, foldl_ceApply, hn]
  · cases h

/-- With distinct names, the last action on an attribute is the only one. -/
theorem lastAttrAct_only (n : String) (a : DataAct V) : ∀ acts : List (String × DataAct V),
    (acts.map (·.1)).Nodup → (n, a) ∈ acts → lastAttrAct n acts = lastAttrAct n [(n, a)]
  | [], _, h => by cases h
  | (k, b) :: rest, hd, h => by
    have hnone : ∀ l : List (String × DataAct V), n ∉ l.map (·.1) → lastAttrAct n l = none := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons p l ih =>
        intro hn
        simp only [List.map_cons, List.mem_cons, not_or] at hn
        simp [lastAttrAct, ih hn.2, Ne.symm hn.1]
    simp only [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp h with h | h
    · cases h
      simp [lastAttrAct, hnone rest hd.1]
    · have hr : n ∈ rest.map (·.1) := List.mem_map.mpr ⟨(n, a), h, rfl⟩
      have hk : k ≠ n := fun e => hd.1 (e ▸ hr)
      rw [show lastAttrAct n ((k, b) :: rest) = lastAttrAct n rest by
        simp only [lastAttrAct, hk, ite_false]; cases lastAttrAct n rest <;> rfl]
      exact lastAttrAct_only n a rest hd.2 h

/-- **An attribute of a hydrated custom element** (ce.data.hydration, ce.data.undefined-primitive,
    ce.data.defined-no-setter): when no property is assigned for it (`hp`), the element that hydration claimed
    has the attribute exactly when the value on the client is neither undefined nor null, with ToString of
    that value, whatever attributes `as'` the server rendered: one that only the server rendered is
    removed, also when the client value is undefined. -/
theorem hydrated_attr_value (M : Markers) (seen : List String) (ns ns' : Ns) (tag : String) (n' : Str)
    (d : EData V) (c : CeData V) (kids : List (Out V)) (as' : List (Str × Str)) (ls : List (Lis V))
    (cs' rest : List (DNode (Lis V))) (r : Claimed V)
    (h : claim S G M seen (.el ns tag ⟨d, some c⟩ kids) (.element ns' n' as' ls cs' :: rest) = .ok r)
    (hs : c.spread = false) (hd : (c.calls.map (·.1)).Nodup) {n : String} {v : V} (hv : (n, v) ∈ c.calls)
    (hp : (if G.defined c.key || seen.contains c.key then (G.setters c.key).contains n
      else decide (S.data.kind v = .object)) = false) :
    ∃ as ks, r.nodes = [.element ns' n' as d.listeners ks] ∧
      getAttr n (strAttrs as) =
        if S.data.kind v = .undef ∨ S.data.kind v = .null then none else some (S.data.toStr v) := by
  obtain ⟨as, ks, _, _, h1, _, _, h2, _⟩ := hydrated_attrs S G M seen ns ns' tag n' d c kids as' ls cs' rest r h
  refine ⟨as, ks, h1, ?_⟩
  obtain ⟨_, hn, hf, _⟩ := perform_calls S G seen c
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
  have hfirst : ∀ p ∈ c.calls.take i, p.1 ≠ n := by
    intro p hq he
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
    rw [List.getElem?_take] at hj
    split at hj
    · rename_i hji
      have hlt : i < (c.calls.map (·.1)).length := by
        rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hi).1
      have := (List.Nodup.getElem?_inj (i := j) (j := i) (by omega) hd).mp (by
        rw [List.getElem?_map, List.getElem?_map, hj, hi]; simp [he])
      omega
    · cases hj
  have ha := (hf hs i n v hi).1 hfirst
  have hl := lastAttrAct_only n _ _ (hn ▸ hd) (List.mem_of_getElem? ha)
  unfold firstAct at hl
  rw [hp] at hl
  by_cases hu : S.data.kind v = .undef ∨ S.data.kind v = .null
  · simp only [Bool.false_eq_true, hu, ite_true, ite_false] at hl ⊢
    exact (h2 n none (hl.trans (by simp [lastAttrAct]))).1
  · simp only [Bool.false_eq_true, hu, ite_false] at hl ⊢
    exact (h2 n (some (S.data.toStr v)) (hl.trans (by simp [lastAttrAct]))).1

end SvelteSSR.Pkg19CustomElements08
