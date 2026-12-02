/-
  Annex D.7 (SvelteSSR): the theorems of the server rendering and hydration model
  (sec-annex-d-ssr-theorems).

  * `ssr_parse`: parsing the server output gives the server tree, which, without its hydration
    markers and empty text nodes, is the DOM that the client mounts (ssr.output.markers,
    text.server.escape, attr.server.escape).
  * `hydrate_ssr`: hydrating the parsed server output of the same state gives the DOM that the
    client mounts, listeners included, by claiming the server nodes without repairing anything
    (api.hydrate.adopt, api.hydrate.interactive, sec-hydrateroot).
  * `parse_serialize`, `tokens_escText`, `tokens_startTag`, `parse_element_text`
    (`SvelteSSR/RoundTrip.lean`): the round trip and the escaping safety of HTML serialization.
-/
import SvelteSSR.Hydrate

namespace SvelteSSR

open SvelteCore

/-! ## Except -/

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem pure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem map_ok {ε α β : Type} {x : Except ε α} {f : α → β} {b : β} :
    (f <$> x) = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Functor.map, Except.map]

/-! ## Listeners do not matter to the server -/

mutual
/-- The evaluated node without listeners: what the server evaluates (event.server.omitted). -/
def dropNode {L : Type} : R L → R L
  | .text s => .text s
  | .element n as _ cs => .element n as [] (dropList cs)
  | .block m items => .block m (dropItems items)

/-- `dropNode` of each node (event.server.omitted). -/
def dropList {L : Type} : List (R L) → List (R L)
  | [] => []
  | r :: rs => dropNode r :: dropList rs

/-- `dropList` of each item (event.server.omitted). -/
def dropItems {L : Type} : List (List (R L)) → List (List (R L))
  | [] => []
  | it :: its => dropList it :: dropItems its
end

theorem dropItems_eq_map {L : Type} (items : List (List (R L))) :
    dropItems items = items.map dropList := by
  induction items with
  | nil => rfl
  | cons it its ih => simp [dropItems, ih]

mutual
theorem srvNode_drop {L L' : Type} : ∀ (r : R L), (srvNode (dropNode r) : List (DNode L')) = srvNode r
  | .text _ => rfl
  | .element n as _ cs => by simp [dropNode, srvNode, srvList_drop cs]
  | .block m items => by simp [dropNode, srvNode, srvItems_drop items]
theorem srvList_drop {L L' : Type} : ∀ (rs : List (R L)), (srvList (dropList rs) : List (DNode L')) = srvList rs
  | [] => rfl
  | r :: rs => by simp [dropList, srvList, srvNode_drop r, srvList_drop rs]
theorem srvItems_drop {L L' : Type} : ∀ (items : List (List (R L))),
    (srvItems (dropItems items) : List (DNode L')) = srvItems items
  | [] => rfl
  | it :: its => by simp [dropItems, srvItems, srvList_drop it, srvItems_drop its]
end

section Eval

variable {V S : Type} (O : SsrOracle V S)

theorem evalEach_map {Lst : Type} (f g : S → Except V (List (R Lst)))
    (F : List (R Lst) → List (R Lst)) (hfg : ∀ σ' k, f σ' = .ok k → g σ' = .ok (F k))
    (σ : S) (ctx : Option Js) (idx : Option String) :
    ∀ (xs : List V) (i : Nat) (ks : List (List (R Lst))),
      evalEach O f σ ctx idx xs i = .ok ks → evalEach O g σ ctx idx xs i = .ok (ks.map F)
  | [], _, ks, h => by simp [evalEach] at h; subst h; rfl
  | x :: xs, i, ks, h => by
    simp only [evalEach, bind_ok, pure_ok] at h
    obtain ⟨σ', h1, k, h2, ks', h3, rfl⟩ := h
    simp [evalEach, h1, hfg _ _ h2, evalEach_map f g F hfg σ ctx idx xs (i + 1) ks' h3, bind, Except.bind,
      pure, Except.pure]

theorem evalEach_forall {Lst : Type} (f : S → Except V (List (R Lst)))
    (P : List (R Lst) → Prop) (hf : ∀ σ' k, f σ' = .ok k → P k) (σ : S) (ctx : Option Js)
    (idx : Option String) :
    ∀ (xs : List V) (i : Nat) (ks : List (List (R Lst))),
      evalEach O f σ ctx idx xs i = .ok ks → ∀ k ∈ ks, P k
  | [], _, ks, h => by simp [evalEach] at h; subst h; simp
  | x :: xs, i, ks, h => by
    simp only [evalEach, bind_ok, pure_ok] at h
    obtain ⟨σ', h1, k, h2, ks', h3, rfl⟩ := h
    intro k' hk'
    simp only [List.mem_cons] at hk'
    rcases hk' with rfl | hk'
    · exact hf _ _ h2
    · exact evalEach_forall f P hf σ ctx idx xs (i + 1) ks' h3 k' hk'

mutual
/-- **The server evaluates what the client evaluates** (event.server.omitted, ssr.single-pass):
    when the client evaluation of a template node succeeds, the server evaluation succeeds with
    the same tree without listeners. -/
theorem evalNode_server : ∀ (t : T) (σ : S) (r : R (Listener V)),
    evalNode O true σ t = .ok r → evalNode O false σ t = .ok (dropNode r)
  | .run ps, σ, r, h => by
    simp only [evalNode, bind_ok, pure_ok] at h
    obtain ⟨s, h1, rfl⟩ := h
    simp [evalNode, h1, dropNode, bind, Except.bind, pure, Except.pure]
  | .element n as cs, σ, r, h => by
    simp only [evalNode, bind_ok, pure_ok] at h
    obtain ⟨a, h1, l, h2, k, h3, rfl⟩ := h
    simp [evalNode, h1, evalList_server cs σ k h3, dropNode, listenersOf, bind, Except.bind, pure,
      Except.pure]
  | .ifB t c a, σ, r, h => by
    simp only [evalNode, bind_ok] at h
    obtain ⟨v, h1, h2⟩ := h
    cases hb : O.toBoolean v
    · simp only [hb, Bool.false_eq_true, ite_false, bind_ok, pure_ok] at h2
      obtain ⟨k, h3, rfl⟩ := h2
      simp [evalNode, h1, hb, evalList_server a σ k h3, dropNode, dropItems, bind, Except.bind,
        pure, Except.pure]
    · simp only [hb, ite_true, bind_ok, pure_ok] at h2
      obtain ⟨k, h3, rfl⟩ := h2
      simp [evalNode, h1, hb, evalList_server c σ k h3, dropNode, dropItems, bind, Except.bind,
        pure, Except.pure]
  | .each e ctx idx body fb, σ, r, h => by
    simp only [evalNode, bind_ok] at h
    obtain ⟨v, h1, xs, h2, h3⟩ := h
    by_cases he : xs.isEmpty = true
    · simp only [he, ite_true, bind_ok, pure_ok] at h3
      obtain ⟨k, h4, rfl⟩ := h3
      simp [evalNode, h1, h2, he, evalList_server fb σ k h4, dropNode, dropItems, bind,
        Except.bind, pure, Except.pure]
    · simp only [he, Bool.false_eq_true, ite_false, bind_ok, pure_ok] at h3
      obtain ⟨items, h4, rfl⟩ := h3
      have := evalEach_map O (fun σ' => evalList O true σ' body) (fun σ' => evalList O false σ' body)
        dropList (fun σ' k hk => evalList_server body σ' k hk) σ ctx idx xs 0 items h4
      simp [evalNode, h1, h2, he, this, dropNode, dropItems_eq_map, bind, Except.bind, pure,
        Except.pure]
  | .key e body, σ, r, h => by
    simp only [evalNode, bind_ok, pure_ok] at h
    obtain ⟨v, h1, k, h2, rfl⟩ := h
    simp [evalNode, h1, evalList_server body σ k h2, dropNode, dropItems, bind, Except.bind, pure,
      Except.pure]
theorem evalList_server : ∀ (ts : List T) (σ : S) (rs : List (R (Listener V))),
    evalList O true σ ts = .ok rs → evalList O false σ ts = .ok (dropList rs)
  | [], σ, rs, h => by simp [evalList] at h; subst h; rfl
  | t :: ts, σ, rs, h => by
    simp only [evalList, bind_ok, pure_ok] at h
    obtain ⟨r, h1, rs', h2, rfl⟩ := h
    simp [evalList, evalNode_server t σ r h1, evalList_server ts σ rs' h2, dropList, bind,
      Except.bind, pure, Except.pure]
end

end Eval

/-! ## Admissible evaluated trees -/

/-- Whether a list of evaluated nodes starts with a text (sec-annex-d-ssr-render). -/
def headIsTextR {L : Type} : List (R L) → Bool
  | r :: _ => r.isText
  | [] => false

/-- The content of a raw text element: nothing, or one text that is empty or `rawOK` (sec-annex-d-ssr-render). -/
def rawR {L : Type} : List (R L) → Bool
  | [] => true
  | [.text s] => s.isEmpty || rawOK s
  | _ => false

/-- A block marker of the model: a comment data that starts with `[` (sec-annex-d-ssr-render). -/
def markerOK (m : Str) : Bool := commentOK m && m.head? == some '['

mutual
/-- An evaluated node whose server output the model can serialize (sec-annex-d-ssr-render). -/
def radmNode {L : Type} : R L → Bool
  | .text s => noNul s
  | .element n as _ cs =>
    safeName n && attrsOK (presentAttrs as) && decide (as.map Prod.fst).Nodup &&
      (if isVoid n then cs.isEmpty else if isRaw n then rawR cs else radmList cs)
  | .block m items => markerOK m && radmItems items

/-- A list of admissible evaluated nodes without adjacent texts (sec-annex-d-ssr-render). -/
def radmList {L : Type} : List (R L) → Bool
  | [] => true
  | r :: rs => radmNode r && radmList rs && !(r.isText && headIsTextR rs)

/-- Admissible items (sec-annex-d-ssr-render). -/
def radmItems {L : Type} : List (List (R L)) → Bool
  | [] => true
  | it :: its => radmList it && radmItems its
end

section Adm

variable {V S : Type} (O : SsrOracle V S)

theorem noNul_append (a b : Str) : noNul (a ++ b) = (noNul a && noNul b) := by
  simp [noNul]

theorem evalRun_noNul (hO : O.NoNul) (σ : S) :
    ∀ (ps : List Part) (s : Str), partsOK ps = true → evalRun O σ ps = .ok s → noNul s = true
  | [], s, _, h => by simp [evalRun] at h; subst h; rfl
  | .text t :: ps, s, hp, h => by
    simp only [partsOK, List.all_cons, Bool.and_eq_true] at hp
    simp only [evalRun, bind_ok, pure_ok] at h
    obtain ⟨r, h1, rfl⟩ := h
    rw [noNul_append]
    simp only [Bool.and_eq_true]
    exact ⟨hp.1, evalRun_noNul hO σ ps r (by simpa [partsOK] using hp.2) h1⟩
  | .expr e :: ps, s, hp, h => by
    simp only [partsOK, List.all_cons, Bool.and_eq_true] at hp
    simp only [evalRun, bind_ok, pure_ok] at h
    obtain ⟨v, -, a, h2, r, h3, rfl⟩ := h
    rw [noNul_append]
    simp only [Bool.and_eq_true]
    refine ⟨?_, evalRun_noNul hO σ ps r (by simpa [partsOK] using hp.2) h3⟩
    unfold stringify at h2
    split at h2
    · simp at h2; subst h2; rfl
    · simp only [map_ok] at h2
      obtain ⟨st, h4, rfl⟩ := h2
      exact hO v st h4

theorem attrValue_noNul (hO : O.NoNul) (σ : S) (nm : Str) (v : AttrV) (o : Option Str)
    (hv : attrVOK v = true) (h : attrValue O σ nm v = .ok o) : ∀ s, o = some s → noNul s = true := by
  intro s hs
  subst hs
  cases v with
  | bool => simp [attrValue] at h; subst h; rfl
  | text t => simp [attrValue] at h; subst h; simpa [attrVOK] using hv
  | expr e =>
    simp only [attrValue, bind_ok] at h
    obtain ⟨x, -, h2⟩ := h
    split at h2
    · simp only [pure_ok] at h2; split at h2 <;> simp_all [noNul]
    · split at h2
      · simp [pure_ok] at h2
      · simp only [bind_ok, pure_ok, Option.some.injEq] at h2
        obtain ⟨st, h3, rfl⟩ := h2
        exact hO x st h3
  | concat ps =>
    simp only [attrValue, bind_ok] at h
    obtain ⟨r, h1, h2⟩ := h
    split at h2
    · simp only [pure_ok] at h2; split at h2 <;> simp_all [noNul]
    · simp only [pure_ok, Option.some.injEq] at h2
      rw [← h2]
      exact evalRun_noNul O hO σ ps r (by simpa [attrVOK] using hv) h1

theorem evalAttrs_props (hO : O.NoNul) (σ : S) :
    ∀ (as : List TAttr) (out : List (Str × Option Str)),
      as.all (fun a => match a with | .attr _ v => attrVOK v | .event _ _ => true) = true →
      evalAttrs O σ as = .ok out →
      out.map Prod.fst = staticNames as ∧ ∀ a ∈ out, ∀ s, a.2 = some s → noNul s = true
  | [], out, _, h => by simp [evalAttrs] at h; subst h; simp [staticNames]
  | .event n e :: as, out, hv, h => by
    simp only [evalAttrs] at h
    simp only [List.all_cons] at hv
    have := evalAttrs_props hO σ as out (by simpa using hv) h
    refine ⟨?_, this.2⟩
    rw [this.1]
    simp [staticNames]
  | .attr n v :: as, out, hv, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hv
    simp only [evalAttrs, bind_ok, pure_ok] at h
    obtain ⟨o, h1, rest, h2, rfl⟩ := h
    have ih := evalAttrs_props hO σ as rest hv.2 h2
    have hn := attrValue_noNul O hO σ _ v o hv.1 h1
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, ih.1]
      simp [staticNames]
    · intro a ha s hs
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hn s hs
      · exact ih.2 a ha s hs

theorem presentAttrs_sublist : ∀ (as : List (Str × Option Str)),
    ((presentAttrs as).map Prod.fst).Sublist (as.map Prod.fst)
  | [] => List.Sublist.slnil
  | (k, some _) :: as => by
    simp only [presentAttrs, List.map_cons]
    exact (presentAttrs_sublist as).cons_cons k
  | (k, none) :: as => by
    simp only [presentAttrs, List.map_cons]
    exact (presentAttrs_sublist as).cons k

theorem mem_presentAttrs : ∀ (as : List (Str × Option Str)) (a : Str × Str),
    a ∈ presentAttrs as → (a.1, some a.2) ∈ as
  | [], a, h => by simp [presentAttrs] at h
  | (k, some s) :: as, a, h => by
    simp only [presentAttrs, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (mem_presentAttrs as a h)
  | (k, none) :: as, a, h => by
    simp only [presentAttrs] at h
    exact List.mem_cons_of_mem _ (mem_presentAttrs as a h)

theorem attrsOK_of_eval (hO : O.NoNul) (σ : S) (c : Bool) (as : List TAttr)
    (out : List (Str × Option Str)) (ha : attrsAdm c as = true) (h : evalAttrs O σ as = .ok out) :
    attrsOK (presentAttrs out) = true ∧ (out.map Prod.fst).Nodup := by
  simp only [attrsAdm, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := ha
  obtain ⟨hs, hv⟩ := evalAttrs_props O hO σ as out h3 h
  have hnd : (out.map Prod.fst).Nodup := by rw [hs]; exact h2
  refine ⟨?_, hnd⟩
  simp only [attrsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun a ha' => ⟨?_, hv _ (mem_presentAttrs out a ha') a.2 rfl⟩,
    (presentAttrs_sublist out).nodup hnd⟩
  have hm := mem_presentAttrs out a ha'
  have : a.1 ∈ staticNames as := by
    rw [← hs]; exact List.mem_map.mpr ⟨_, hm, rfl⟩
  exact List.all_eq_true.mp h1 _ this

theorem evalNode_isText (cl : Bool) (σ : S) (t : T) (r : R (Listener V))
    (h : evalNode O cl σ t = .ok r) : r.isText = t.isRun := by
  cases t with
  | run ps =>
    simp only [evalNode, bind_ok, pure_ok] at h
    obtain ⟨s, -, rfl⟩ := h; rfl
  | element n as cs =>
    simp only [evalNode, bind_ok, pure_ok] at h
    obtain ⟨_, -, _, -, _, -, rfl⟩ := h; rfl
  | ifB c a b =>
    simp only [evalNode, bind_ok] at h
    obtain ⟨v, -, h2⟩ := h
    split at h2 <;> (simp only [bind_ok, pure_ok] at h2; obtain ⟨_, -, rfl⟩ := h2; rfl)
  | each e ctx idx body fb =>
    simp only [evalNode, bind_ok] at h
    obtain ⟨v, -, xs, -, h3⟩ := h
    split at h3 <;> (simp only [bind_ok, pure_ok] at h3; obtain ⟨_, -, rfl⟩ := h3; rfl)
  | key e body =>
    simp only [evalNode, bind_ok, pure_ok] at h
    obtain ⟨_, -, _, -, rfl⟩ := h; rfl

theorem evalList_head (cl : Bool) (σ : S) (ts : List T) (rs : List (R (Listener V)))
    (h : evalList O cl σ ts = .ok rs) : headIsTextR rs = headIsRun ts := by
  cases ts with
  | nil => simp [evalList] at h; subst h; rfl
  | cons t ts =>
    simp only [evalList, bind_ok, pure_ok] at h
    obtain ⟨r, h1, rs', -, rfl⟩ := h
    exact evalNode_isText O cl σ t r h1

theorem rawR_of_eval (cl : Bool) (σ : S) (cs : List T) (kids : List (R (Listener V)))
    (hc : rawT cs = true) (h : evalList O cl σ cs = .ok kids) : rawR kids = true := by
  match cs, hc with
  | [], _ => simp [evalList] at h; subst h; rfl
  | [.run []], _ =>
    simp [evalList, evalNode, evalRun, bind, Except.bind, pure, Except.pure] at h
    subst h; rfl
  | [.run [.text s]], hc =>
    simp [evalList, evalNode, evalRun, bind, Except.bind, pure, Except.pure] at h
    subst h
    simpa [rawR, rawT] using hc

mutual
/-- Evaluation of an admissible template with an oracle without U+0000 gives an admissible
    evaluated tree. -/
theorem radm_evalNode (hO : O.NoNul) (cl : Bool) : ∀ (t : T) (σ : S) (r : R (Listener V)),
    tadmNode t = true → evalNode O cl σ t = .ok r → radmNode r = true
  | .run ps, σ, r, ht, h => by
    simp only [evalNode, bind_ok, pure_ok] at h
    obtain ⟨s, h1, rfl⟩ := h
    exact evalRun_noNul O hO σ ps s (by simpa [tadmNode] using ht) h1
  | .element n as cs, σ, r, ht, h => by
    simp only [tadmNode, Bool.and_eq_true] at ht
    obtain ⟨⟨⟨-, hs⟩, ha⟩, hc⟩ := ht
    simp only [evalNode, bind_ok, pure_ok] at h
    obtain ⟨a, h1, l, -, k, h3, rfl⟩ := h
    simp only [radmNode, Bool.and_eq_true, decide_eq_true_eq]
    obtain ⟨hA, hN⟩ := attrsOK_of_eval O hO σ _ as a ha h1
    refine ⟨⟨⟨hs, hA⟩, hN⟩, ?_⟩
    by_cases hv : isVoid (lowerS n.toList) = true
    · simp only [hv, ite_true] at hc ⊢
      have : cs = [] := by simpa using hc
      subst this
      simp [evalList] at h3; subst h3; rfl
    · simp only [hv, Bool.false_eq_true, ite_false] at hc ⊢
      by_cases hr : isRaw (lowerS n.toList) = true
      · simp only [hr, ite_true] at hc ⊢
        exact rawR_of_eval O cl σ cs k hc h3
      · simp only [hr, Bool.false_eq_true, ite_false] at hc ⊢
        exact radm_evalList hO cl cs σ k hc h3
  | .ifB t c a, σ, r, ht, h => by
    simp only [tadmNode, Bool.and_eq_true] at ht
    simp only [evalNode, bind_ok] at h
    obtain ⟨v, -, h2⟩ := h
    split at h2
    · simp only [bind_ok, pure_ok] at h2
      obtain ⟨k, h3, rfl⟩ := h2
      simp [radmNode, radmItems, markerOK, if0M, commentOK, commentCharOK,
        radm_evalList hO cl c σ k ht.1 h3]
    · simp only [bind_ok, pure_ok] at h2
      obtain ⟨k, h3, rfl⟩ := h2
      simp [radmNode, radmItems, markerOK, if1M, commentOK, commentCharOK,
        radm_evalList hO cl a σ k ht.2 h3]
  | .each e ctx idx body fb, σ, r, ht, h => by
    simp only [tadmNode, Bool.and_eq_true] at ht
    simp only [evalNode, bind_ok] at h
    obtain ⟨v, -, xs, -, h3⟩ := h
    split at h3
    · simp only [bind_ok, pure_ok] at h3
      obtain ⟨k, h4, rfl⟩ := h3
      simp [radmNode, radmItems, markerOK, elseM, commentOK, commentCharOK,
        radm_evalList hO cl fb σ k ht.2 h4]
    · simp only [bind_ok, pure_ok] at h3
      obtain ⟨items, h4, rfl⟩ := h3
      have hall := evalEach_forall O (fun σ' => evalList O cl σ' body) (fun k => radmList k = true)
        (fun σ' k hk => radm_evalList hO cl body σ' k ht.1 hk) σ ctx idx xs 0 items h4
      have : radmItems items = true := by
        clear h4
        induction items with
        | nil => rfl
        | cons it its ih =>
          simp only [radmItems, Bool.and_eq_true]
          exact ⟨hall it (by simp), ih (fun k hk => hall k (by simp [hk]))⟩
      simp [radmNode, markerOK, openM, commentOK, commentCharOK, this]
  | .key e body, σ, r, ht, h => by
    simp only [tadmNode] at ht
    simp only [evalNode, bind_ok, pure_ok] at h
    obtain ⟨_, -, k, h2, rfl⟩ := h
    simp [radmNode, radmItems, markerOK, openM, commentOK, commentCharOK,
      radm_evalList hO cl body σ k ht h2]
theorem radm_evalList (hO : O.NoNul) (cl : Bool) : ∀ (ts : List T) (σ : S)
    (rs : List (R (Listener V))), tadmList ts = true → evalList O cl σ ts = .ok rs →
    radmList rs = true
  | [], σ, rs, _, h => by simp [evalList] at h; subst h; rfl
  | t :: ts, σ, rs, ht, h => by
    simp only [tadmList, Bool.and_eq_true, Bool.not_eq_true'] at ht
    simp only [evalList, bind_ok, pure_ok] at h
    obtain ⟨r, h1, rs', h2, rfl⟩ := h
    simp only [radmList, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨radm_evalNode hO cl t σ r ht.1.1 h1, radm_evalList hO cl ts σ rs' ht.1.2 h2⟩, ?_⟩
    rw [evalNode_isText O cl σ t r h1, evalList_head O cl σ ts rs' h2]
    exact ht.2
end

end Adm

/-! ## The server tree is serializable -/

theorem headIsText_srv {L L' : Type} (rs : List (R L)) (tail : List (DNode L'))
    (h1 : headIsTextR rs = false) (h2 : headIsText tail = false) :
    headIsText (srvList rs ++ tail) = false := by
  match rs, h1 with
  | [], _ => simpa [srvList] using h2
  | .element n as ls cs :: rs', _ => simp [srvList, srvNode, headIsText, DNode.isText]
  | .block m items :: rs', _ => simp [srvList, srvNode, headIsText, DNode.isText]

theorem wfList_cons {L : Type} (t : DNode L) (ts : List (DNode L)) :
    wfList (t :: ts) = (wfNode t && wfList ts && !(t.isText && headIsText ts)) := rfl

theorem rawKids_srv {L L' : Type} (cs : List (R L)) (h : rawR cs = true) :
    rawKids (srvList cs : List (DNode L')) = true := by
  match cs, h with
  | [], _ => rfl
  | [.text s], h =>
    simp only [srvList, srvNode, List.append_nil]
    by_cases he : s.isEmpty = true
    · simp [he, rawKids]
    · simp only [rawR, he, Bool.false_or] at h
      simp [he, rawKids, h]

mutual
theorem wf_srvNode {L L' : Type} : ∀ (r : R L) (tail : List (DNode L')), radmNode r = true →
    wfList tail = true → (r.isText = true → headIsText tail = false) →
    wfList (srvNode r ++ tail) = true
  | .text s, tail, h, ht, hh => by
    simp only [srvNode]
    by_cases he : s.isEmpty = true
    · simpa [he] using ht
    · simp only [he, Bool.false_eq_true, ite_false, List.singleton_append, wfList_cons, wfNode,
        Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨⟨⟨by simp at he; simp, by simpa [radmNode] using h⟩, ht⟩, ?_⟩
      simp [DNode.isText, hh rfl]
  | .element n as ls cs, tail, h, ht, _ => by
    simp only [radmNode, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hs, ha⟩, -⟩, hc⟩ := h
    simp only [srvNode, List.singleton_append, wfList_cons, wfNode, Bool.and_eq_true,
      Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨rfl, hs⟩, ha⟩, ?_⟩, ht⟩, by simp [DNode.isText]⟩
    by_cases hv : isVoid n = true
    · simp only [hv, ite_true] at hc ⊢
      have : cs = [] := by simpa using hc
      subst this; rfl
    · simp only [hv, Bool.false_eq_true, ite_false] at hc ⊢
      by_cases hr : isRaw n = true
      · simp only [hr, ite_true] at hc ⊢
        exact rawKids_srv cs hc
      · simp only [hr, Bool.false_eq_true, ite_false] at hc ⊢
        simpa using wf_srvList cs [] hc rfl rfl
  | .block m items, tail, h, ht, _ => by
    simp only [radmNode, markerOK, Bool.and_eq_true] at h
    obtain ⟨⟨hm, -⟩, hi⟩ := h
    simp only [srvNode, List.cons_append, List.append_assoc]
    have hclose : wfList (DNode.comment closeM :: tail) = true := by
      simp [wfList_cons, wfNode, ht, closeM, commentOK, commentCharOK, DNode.isText]
    have := wf_srvItems items (DNode.comment closeM :: tail) hi hclose rfl
    simp only [wfList_cons, wfNode, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨hm, this⟩, by simp [DNode.isText]⟩
theorem wf_srvList {L L' : Type} : ∀ (rs : List (R L)) (tail : List (DNode L')),
    radmList rs = true → wfList tail = true → headIsText tail = false →
    wfList (srvList rs ++ tail) = true
  | [], tail, _, ht, _ => by simpa [srvList] using ht
  | r :: rs, tail, h, ht, hh => by
    simp only [radmList, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [srvList, List.append_assoc]
    refine wf_srvNode r _ h.1.1 (wf_srvList rs tail h.1.2 ht hh) (fun hr => ?_)
    apply headIsText_srv rs tail _ hh
    cases e : headIsTextR rs
    · rfl
    · simp [hr, e] at h
theorem wf_srvItems {L L' : Type} : ∀ (items : List (List (R L))) (tail : List (DNode L')),
    radmItems items = true → wfList tail = true → headIsText tail = false →
    wfList (srvItems items ++ tail) = true
  | [], tail, _, ht, _ => by simpa [srvItems] using ht
  | it :: its, tail, h, ht, hh => by
    simp only [radmItems, Bool.and_eq_true] at h
    simp only [srvItems, List.append_assoc, List.cons_append]
    refine wf_srvList it _ h.1 ?_ rfl
    simp only [wfList_cons, wfNode, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨by simp [sepM, commentOK, commentCharOK], wf_srvItems its tail h.2 ht hh⟩,
      by simp [DNode.isText]⟩
end

/-! ## The server tree is the client DOM, up to markers and empty texts -/

theorem normList_append {L L' : Type} (a b : List (DNode L)) :
    (normList (a ++ b) : List (DNode L')) = normList a ++ normList b := by
  induction a with
  | nil => simp [normList]
  | cons t a ih => simp [normList, ih]

mutual
theorem norm_srvNode {L L' L'' : Type} : ∀ (r : R L),
    (normList (srvNode r : List (DNode L')) : List (DNode L'')) = normList (domNode r)
  | .text s => by
    by_cases he : s.isEmpty = true
    · simp [srvNode, domNode, normList, normNode, he]
    · simp [srvNode, domNode, normList, normNode, he]
  | .element n as ls cs => by
    simp [srvNode, domNode, normList, normNode, norm_srvList cs]
  | .block m items => by
    simp [srvNode, domNode, normList_append, normList, normNode, norm_srvItems items]
theorem norm_srvList {L L' L'' : Type} : ∀ (rs : List (R L)),
    (normList (srvList rs : List (DNode L')) : List (DNode L'')) = normList (domList rs)
  | [] => by simp [srvList, domList, normList]
  | r :: rs => by
    simp [srvList, domList, normList_append, norm_srvNode r, norm_srvList rs]
theorem norm_srvItems {L L' L'' : Type} : ∀ (items : List (List (R L))),
    (normList (srvItems items : List (DNode L')) : List (DNode L'')) = normList (domItems items)
  | [] => by simp [srvItems, domItems, normList]
  | it :: its => by
    simp [srvItems, domItems, normList_append, normList, normNode, norm_srvList it,
      norm_srvItems its]
end

/-! ## Claiming the server tree -/

/-- The actions of a hydration that only adopts: claims, and the creation of the empty text
    nodes of empty text runs, which have no server output (api.hydrate.adopt, sec-annex-d-ssr-theorems). -/
def adoptOnly (log : List HAction) : Bool :=
  log.all (fun a => a == .claim || a == .createText [])

theorem lookup_cons_eq {β : Type} (k : Str) (v : β) (l : List (Str × β)) :
    ((k, v) :: l).lookup k = some v := by
  simp [List.lookup]

theorem lookup_cons_ne {β : Type} (k k' : Str) (v : β) (l : List (Str × β)) (h : k' ≠ k) :
    ((k, v) :: l).lookup k' = l.lookup k' := by
  have hne : (k' == k) = false := by simpa using h
  simp [List.lookup, hne]

theorem lookup_none_of_not_mem {β : Type} (k : Str) :
    ∀ (l : List (Str × β)), k ∉ l.map Prod.fst → l.lookup k = none
  | [], _ => rfl
  | (k', _) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [lookup_cons_ne _ _ _ _ h.1, lookup_none_of_not_mem k l h.2]

theorem lookup_present_none (k : Str) :
    ∀ (as : List (Str × Option Str)), k ∉ as.map Prod.fst → (presentAttrs as).lookup k = none
  | [], _ => rfl
  | (k', some _) :: as, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [presentAttrs]
    rw [lookup_cons_ne _ _ _ _ h.1, lookup_present_none k as h.2]
  | (k', none) :: as, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [presentAttrs]
    exact lookup_present_none k as h.2

theorem lookup_present : ∀ (as : List (Str × Option Str)), (as.map Prod.fst).Nodup →
    ∀ a ∈ as, (presentAttrs as).lookup a.1 = a.2
  | [], _, a, ha => by simp at ha
  | (k, o) :: as, hn, a, ha => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · cases o with
      | some s => simp only [presentAttrs]; exact lookup_cons_eq _ _ _
      | none => simp only [presentAttrs]; exact lookup_present_none _ as hn.1
    · have hne : a.1 ≠ k := fun e => hn.1 (e ▸ List.mem_map.mpr ⟨a, ha, rfl⟩)
      cases o with
      | some s =>
        simp only [presentAttrs]
        rw [lookup_cons_ne _ _ _ _ hne]; exact lookup_present as hn.2 a ha
      | none => simp only [presentAttrs]; exact lookup_present as hn.2 a ha

theorem repairStep_noop (el : Str) (sv : List (Str × Str)) (k : Str) (o : Option Str)
    (h : sv.lookup k = o) : repairStep el sv k o = (sv, []) := by
  subst h
  unfold repairStep
  split
  · rfl
  · cases hl : sv.lookup k <;> simp

theorem repairAttrs_self (el : Str) :
    ∀ (cl : List (Str × Option Str)) (sv : List (Str × Str)), (∀ a ∈ cl, sv.lookup a.1 = a.2) →
      repairAttrs el sv cl = (sv, [])
  | [], sv, _ => rfl
  | (k, o) :: cl, sv, h => by
    have hk : repairStep el sv k o = (sv, []) := repairStep_noop el sv k o (h (k, o) (by simp))
    simp [repairAttrs, hk, repairAttrs_self el cl sv (fun a ha => h a (by simp [ha]))]

theorem stripList_append {L : Type} (a b : List (DNode L)) :
    stripList (a ++ b) = stripList a ++ stripList b := by
  induction a with
  | nil => simp [stripList]
  | cons t a ih => simp [stripList, ih]

theorem adoptOnly_cons_claim (l : List HAction) : adoptOnly (.claim :: l) = adoptOnly l := rfl

theorem adoptOnly_append (a b : List HAction) : adoptOnly (a ++ b) = (adoptOnly a && adoptOnly b) := by
  simp [adoptOnly, List.all_append]

theorem noNul_of_rawR (s : Str) (h : (s.isEmpty || rawOK s) = true) : noNul s = true := by
  cases s with
  | nil => rfl
  | cons c s' =>
    simp only [List.isEmpty_cons, Bool.false_or, rawOK, Bool.and_eq_true] at h
    simp only [noNul, Bool.not_eq_true']
    cases e : (c :: s').contains '\x00'
    · rfl
    · exfalso
      obtain ⟨x, hx, hx2⟩ : ∃ x ∈ c :: s', x = '\x00' := by simpa using e
      have := List.all_eq_true.mp h.2 x hx
      simp [rawCharOK, hx2] at this

theorem notClose_srv {L L' : Type} (rs : List (R L)) (tail : List (DNode L'))
    (hr : radmList rs = true) (ht : notClose tail = true) : notClose (srvList rs ++ tail) = true := by
  match rs with
  | [] => simpa [srvList] using ht
  | .text s :: rs' =>
    simp only [radmList, Bool.and_eq_true, Bool.not_eq_true'] at hr
    by_cases he : s.isEmpty = true
    · simp only [srvList, srvNode, he, ite_true, List.nil_append]
      exact notClose_srv rs' tail hr.1.2 ht
    · simp [srvList, srvNode, he, notClose]
  | .element n as ls cs :: rs' => simp [srvList, srvNode, notClose]
  | .block m items :: rs' =>
    simp only [radmList, radmNode, markerOK, Bool.and_eq_true] at hr
    have hm := hr.1.1.1.2
    simp only [srvList, srvNode, List.cons_append, List.append_assoc]
    cases m with
    | nil => simp at hm
    | cons c m' =>
      have : c = '[' := by simpa using hm
      subst this
      simp [notClose]

mutual
theorem claim_srvNode {L : Type} : ∀ (r : R L) (rest : List (DNode L)), radmNode r = true →
    (r.isText = true → headIsText rest = false) →
    ∃ hd log, claimNode r (srvNode r ++ rest) = .ok (hd, rest, log) ∧
      stripList hd = domNode r ∧ adoptOnly log = true
  | .text s, rest, _, hh => by
    by_cases he : s.isEmpty = true
    · have hs : s = [] := by simpa using he
      subst hs
      have hr := hh rfl
      simp only [srvNode, List.isEmpty_nil, ite_true, List.nil_append]
      refine ⟨[.text []], [.createText []], ?_, by simp [stripList, stripNode, domNode], rfl⟩
      match rest, hr with
      | [], _ => rfl
      | .comment _ :: _, _ => rfl
      | .element _ _ _ _ :: _, _ => rfl
    · simp only [srvNode, he, Bool.false_eq_true, ite_false, List.singleton_append]
      exact ⟨[.text s], [.claim], by simp [claimNode], by simp [stripList, stripNode, domNode], rfl⟩
  | .element n as ls cs, rest, h, _ => by
    simp only [radmNode, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨-, -⟩, hnd⟩, hc⟩ := h
    have hrc : radmList cs = true := by
      by_cases hv : isVoid n = true
      · simp only [hv, ite_true] at hc
        have : cs = [] := by simpa using hc
        subst this; rfl
      · simp only [hv, Bool.false_eq_true, ite_false] at hc
        by_cases hr : isRaw n = true
        · simp only [hr, ite_true] at hc
          match cs, hc with
          | [], _ => rfl
          | [.text s], hc =>
            simp only [radmList, radmNode, headIsTextR, Bool.and_true, Bool.and_eq_true]
            exact ⟨noNul_of_rawR s (by simpa [rawR] using hc), by simp⟩
        · simpa [hr] using hc
    obtain ⟨kids, log, e1, s1, a1⟩ := claim_srvList cs [] hrc rfl
    have hrep := repairAttrs_self n as (presentAttrs as) (lookup_present as hnd)
    refine ⟨[.element n (presentAttrs as) ls kids], .claim :: log, ?_, ?_, ?_⟩
    · simp only [List.append_nil] at e1
      simp [srvNode, claimNode, e1, hrep]
    · simp [stripList, stripNode, s1, domNode]
    · rw [adoptOnly_cons_claim]; exact a1
  | .block m items, rest, h, _ => by
    simp only [radmNode, markerOK, Bool.and_eq_true] at h
    obtain ⟨⟨-, -⟩, hi⟩ := h
    obtain ⟨kids, log, h1, h2, h3⟩ := claim_srvItems items rest hi
    refine ⟨.comment m :: kids ++ [.comment closeM], .claim :: log ++ [.claim], ?_, ?_, ?_⟩
    · simp only [srvNode, List.cons_append, List.append_assoc]
      simp only [closeM] at h1 ⊢
      simp [claimNode, h1, closeM]
    · simp [stripList_append, stripList, stripNode, domNode, h2]
    · rw [List.cons_append, adoptOnly_cons_claim, adoptOnly_append, h3]; rfl
theorem claim_srvList {L : Type} : ∀ (rs : List (R L)) (rest : List (DNode L)),
    radmList rs = true → headIsText rest = false →
    ∃ hd log, claimList rs (srvList rs ++ rest) = .ok (hd, rest, log) ∧
      stripList hd = domList rs ∧ adoptOnly log = true
  | [], rest, _, _ => ⟨[], [], rfl, rfl, rfl⟩
  | r :: rs, rest, h, hh => by
    simp only [radmList, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hh' : r.isText = true → headIsText (srvList rs ++ rest) = false := by
      intro hr
      apply headIsText_srv rs rest _ hh
      cases e : headIsTextR rs
      · rfl
      · simp [hr, e] at h
    obtain ⟨a, l1, e1, s1, a1⟩ := claim_srvNode r (srvList rs ++ rest) h.1.1 hh'
    obtain ⟨b, l2, e2, s2, a2⟩ := claim_srvList rs rest h.1.2 hh
    refine ⟨a ++ b, l1 ++ l2, ?_, by simp [stripList_append, s1, s2, domList], by
      simp [adoptOnly_append, a1, a2]⟩
    simp only [srvList, List.append_assoc]
    simp [claimList, e1, e2]
theorem claim_srvItems {L : Type} : ∀ (items : List (List (R L))) (rest : List (DNode L)),
    radmItems items = true →
    ∃ hd log, claimItems items (srvItems items ++ .comment closeM :: rest) =
      .ok (hd, .comment closeM :: rest, log) ∧ stripList hd = domItems items ∧ adoptOnly log = true
  | [], rest, _ => ⟨[], [], by simp [srvItems, claimItems, closeM, notClose], rfl, rfl⟩
  | it :: its, rest, h => by
    simp only [radmItems, Bool.and_eq_true] at h
    obtain ⟨a, l1, e1, s1, a1⟩ := claim_srvList it (.comment sepM :: srvItems its ++ .comment closeM :: rest) h.1 rfl
    obtain ⟨b, l2, e2, s2, a2⟩ := claim_srvItems its rest h.2
    refine ⟨a ++ .comment sepM :: b, l1 ++ .claim :: l2, ?_, ?_, ?_⟩
    · have hnc : notClose (srvList it ++ (.comment sepM :: srvItems its ++ .comment closeM :: rest)) = true :=
        notClose_srv it _ h.1 (by simp [notClose, sepM])
      simp only [srvItems, List.append_assoc, List.cons_append] at hnc e1 ⊢
      simp only [sepM, closeM] at hnc e1 e2 ⊢
      simp [claimItems, hnc, e1, e2, sepM]
    · simp [stripList_append, stripList, stripNode, s1, s2, domItems]
    · rw [adoptOnly_append, adoptOnly_cons_claim, a1, a2]; rfl
end

/-! ## Main theorems -/

section Main

variable {V S : Type} (O : SsrOracle V S)

/-- The server renders whenever the client mounts, and the server tree is made of the evaluated
    tree of the client (event.server.omitted, ssr.single-pass). -/
theorem ssr_of_mount (σ : S) (ts : List T) (dom : List (DNode (Listener V)))
    (hm : mount O σ ts = .ok dom) :
    ∃ rs, evalList O true σ ts = .ok rs ∧ dom = domList rs ∧
      ssrTree O σ ts = .ok (.comment openM :: srvList rs ++ [.comment closeM]) := by
  simp only [mount, bind_ok, pure_ok] at hm
  obtain ⟨rs, h1, rfl⟩ := hm
  refine ⟨rs, h1, rfl, ?_⟩
  simp [ssrTree, evalList_server O ts σ rs h1, srvList_drop, bind, Except.bind, pure, Except.pure]

/-- **Server rendering round trip** (sec-annex-d-ssr-theorems; ssr.output.markers,
    text.server.escape, attr.server.escape, markup.element.server, markup.element.server-raw,
    markup.expression-tag.server): for every oracle whose ToString never yields U+0000, every
    scope and every admissible template that the client mounts as `dom`, server rendering
    succeeds, parsing its HTML text with the parsing model gives exactly the server tree, and
    the server tree without its comments (the hydration markers) and empty text nodes is the
    mounted DOM without its listeners and empty text nodes. -/
theorem ssr_parse (hO : O.NoNul) (σ : S) (ts : List T) (hts : tadmList ts = true)
    (dom : List (DNode (Listener V))) (hm : mount O σ ts = .ok dom) :
    ∃ tree body, ssrTree O σ ts = .ok tree ∧ ssrBody O σ ts = .ok body ∧
      parseHtml body = tree ∧
      (normList tree : List (DNode (Listener V))) = normList dom := by
  obtain ⟨rs, h1, rfl, h2⟩ := ssr_of_mount O σ ts dom hm
  have hr := radm_evalList O hO true ts σ rs hts h1
  have hwf : wfList (.comment openM :: srvList rs ++ [.comment closeM] : List (DNode (Listener V))) = true := by
    simp only [List.cons_append, wfList_cons, wfNode, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨by simp [openM, commentOK, commentCharOK], ?_⟩, by simp [DNode.isText]⟩
    exact wf_srvList rs _ hr (by simp [wfList, wfNode, closeM, commentOK, commentCharOK, headIsText, DNode.isText]) rfl
  refine ⟨_, _, h2, by simp [ssrBody, h2, bind, Except.bind, pure, Except.pure], parse_serialize _ hwf, ?_⟩
  simp [normList_append, normList, normNode, norm_srvList]

/-- **Hydration correctness** (sec-annex-d-ssr-theorems; sec-hydrateroot, api.hydrate.adopt,
    api.hydrate.interactive, hydrate.text.repair, hydrate.attribute.repair): under the
    hypotheses of `ssr_parse`, hydrating the parsed server output in the same scope, with or
    without `recover`, succeeds; the hydrated DOM without its hydration markers is the DOM that
    the client mounts, with the same attributes and the same listeners; and hydration only claims
    server nodes (it creates nothing but the empty text nodes of empty text runs, repairs
    nothing and removes nothing). -/
theorem hydrate_ssr (hO : O.NoNul) (σ : S) (ts : List T) (hts : tadmList ts = true)
    (dom : List (DNode (Listener V))) (hm : mount O σ ts = .ok dom) (recover : Bool) :
    ∃ body, ssrBody O σ ts = .ok body ∧
      ∃ hd log, hydrate O σ ts (parseHtml body) recover = .hydrated hd log ∧
        stripList hd = dom ∧ adoptOnly log = true := by
  obtain ⟨tree, body, h1, h2, h3, -⟩ := ssr_parse O hO σ ts hts dom hm
  obtain ⟨rs, e1, rfl, e2⟩ := ssr_of_mount O σ ts dom hm
  rw [e2] at h1
  cases h1
  have hr := radm_evalList O hO true ts σ rs hts e1
  obtain ⟨hd, log, c1, c2, c3⟩ := claim_srvList rs [.comment closeM] hr rfl
  refine ⟨body, h2, .comment openM :: hd ++ [.comment closeM], log, ?_, ?_, c3⟩
  · rw [h3]
    simp only [closeM] at c1
    simp [hydrate, findStart, openM, e1, c1, closeM]
  · simp [stripList_append, stripList, stripNode, c2]

/-- **Text repair** (hydrate.text.repair): a claimed text node gets the data of the client,
    without failure. -/
theorem claim_text_repair {L : Type} (s t : Str) (rest : List (DNode L)) :
    ∃ log, claimNode (.text s : R L) (.text t :: rest) = .ok ([.text s], rest, log) := by
  by_cases h : t = s
  · subst h; exact ⟨[.claim], by simp [claimNode]⟩
  · exact ⟨[.claim, .setText], by simp [claimNode, h]⟩

/-- **Block repair** (if.hydrate.mismatch, each.hydrate.mismatch): when the server opened the
    block with another opening marker than the client (another branch: `[0` or `[1` for an if
    block, `[` or `[!` for an each block), hydration removes the server content of the block, up
    to its matching end marker, and creates the content of the client, without failure. -/
theorem claim_block_repair {L : Type} (m m' : Str) (items : List (List (R L)))
    (rest rest' : List (DNode L)) (k : Nat) (hm : m' ≠ m) (ho : isOpen m' = true)
    (hs : skipBlock 0 rest = some (k, rest')) :
    claimNode (.block m items) (.comment m' :: rest) =
      .ok (.comment m' :: domItems items ++ [.comment closeM], rest',
        [.claim, .remove k, .createBlock]) := by
  simp [claimNode, hm, ho, hs]

/-- A comment that is not an opening marker where a block is expected is a hydration mismatch
    (sec-hydration-mismatch). -/
theorem claim_block_mismatch {L : Type} (m m' : Str) (items : List (List (R L)))
    (rest : List (DNode L)) (hm : m' ≠ m) (ho : isOpen m' = false) :
    claimNode (.block m items) (.comment m' :: rest) = .error .mismatch := by
  simp [claimNode, hm, ho]

/-! ## Attribute repair -/

theorem setAttrIn_cons (a1 a2 : Str) (sv : List (Str × Str)) (k v : Str) :
    setAttrIn ((a1, a2) :: sv) k v = (if a1 = k then (k, v) else (a1, a2)) :: setAttrIn sv k v :=
  rfl

theorem lookup_setAttrIn_other (sv : List (Str × Str)) (k k' v : Str) (h : k' ≠ k) :
    (setAttrIn sv k v).lookup k' = sv.lookup k' := by
  induction sv with
  | nil => rfl
  | cons a sv ih =>
    obtain ⟨a1, a2⟩ := a
    rw [setAttrIn_cons]
    by_cases ha : a1 = k
    · subst ha
      rw [ite_eq_left rfl, lookup_cons_ne _ _ _ _ h, lookup_cons_ne _ _ _ _ h, ih]
    · rw [ite_eq_right ha]
      by_cases hk : k' = a1
      · subst hk; rw [lookup_cons_eq, lookup_cons_eq]
      · rw [lookup_cons_ne _ _ _ _ hk, lookup_cons_ne _ _ _ _ hk, ih]

theorem lookup_setAttrIn_self (sv : List (Str × Str)) (k v : Str) (h : (sv.lookup k).isSome) :
    (setAttrIn sv k v).lookup k = some v := by
  induction sv with
  | nil => simp at h
  | cons a sv ih =>
    obtain ⟨a1, a2⟩ := a
    rw [setAttrIn_cons]
    by_cases ha : a1 = k
    · subst ha; rw [ite_eq_left rfl, lookup_cons_eq]
    · rw [ite_eq_right ha]
      have hk : k ≠ a1 := fun e => ha e.symm
      rw [lookup_cons_ne _ _ _ _ hk] at h ⊢
      exact ih h

theorem lookup_removeAttrIn (sv : List (Str × Str)) (k k' : Str) :
    (removeAttrIn sv k).lookup k' = if k' = k then none else sv.lookup k' := by
  induction sv with
  | nil => simp [removeAttrIn]
  | cons a sv ih =>
    obtain ⟨a1, a2⟩ := a
    by_cases ha : a1 = k
    · subst ha
      have e : removeAttrIn ((a1, a2) :: sv) a1 = removeAttrIn sv a1 := by simp [removeAttrIn]
      rw [e, ih]
      by_cases hk : k' = a1
      · simp [hk]
      · rw [ite_eq_right hk, ite_eq_right hk, lookup_cons_ne _ _ _ _ hk]
    · have e : removeAttrIn ((a1, a2) :: sv) k = (a1, a2) :: removeAttrIn sv k := by
        simp [removeAttrIn, ha]
      rw [e]
      by_cases hk : k' = a1
      · subst hk; rw [lookup_cons_eq, lookup_cons_eq, ite_eq_right ha]
      · rw [lookup_cons_ne _ _ _ _ hk, lookup_cons_ne _ _ _ _ hk, ih]

theorem lookup_append_other (sv : List (Str × Str)) (k k' v : Str) (h : k' ≠ k) :
    (sv ++ [(k, v)]).lookup k' = sv.lookup k' := by
  induction sv with
  | nil => rw [List.nil_append, lookup_cons_ne _ _ _ _ h]
  | cons a sv ih =>
    obtain ⟨a1, a2⟩ := a
    rw [List.cons_append]
    by_cases hk : k' = a1
    · subst hk; rw [lookup_cons_eq, lookup_cons_eq]
    · rw [lookup_cons_ne _ _ _ _ hk, lookup_cons_ne _ _ _ _ hk, ih]

theorem lookup_append_self (sv : List (Str × Str)) (k v : Str) (h : sv.lookup k = none) :
    (sv ++ [(k, v)]).lookup k = some v := by
  induction sv with
  | nil => rw [List.nil_append, lookup_cons_eq]
  | cons a sv ih =>
    obtain ⟨a1, a2⟩ := a
    rw [List.cons_append]
    by_cases hk : k = a1
    · subst hk; rw [lookup_cons_eq] at h; cases h
    · rw [lookup_cons_ne _ _ _ _ hk] at h ⊢; exact ih h

theorem repairStep_self (el : Str) (sv : List (Str × Str)) (k : Str) (o : Option Str) :
    (repairStep el sv k o).1.lookup k = if keepsServerValue el k = true then sv.lookup k else o := by
  unfold repairStep
  by_cases hkeep : keepsServerValue el k = true
  · simp [hkeep]
  · rw [ite_eq_right hkeep, ite_eq_right hkeep]
    cases o with
    | some v =>
      cases hl : sv.lookup k with
      | some v' =>
        by_cases hv : v' = v
        · subst hv; simp [hl]
        · simp only [hv, ite_false]
          exact lookup_setAttrIn_self sv k v (by simp [hl])
      | none => exact lookup_append_self sv k v hl
    | none =>
      cases hl : sv.lookup k with
      | some _ => simp [lookup_removeAttrIn]
      | none => simp [hl]

theorem repairStep_other (el : Str) (sv : List (Str × Str)) (k : Str) (o : Option Str) (k' : Str)
    (h : k' ≠ k) : (repairStep el sv k o).1.lookup k' = sv.lookup k' := by
  unfold repairStep
  split
  · rfl
  · split
    · split
      · rfl
      · exact lookup_setAttrIn_other sv k k' _ h
    · exact lookup_append_other sv k k' _ h
    · rw [lookup_removeAttrIn, ite_eq_right h]
    · rfl

/-- **Attribute repair** (hydrate.attribute.repair, attr.runtime.hydration-src,
    sec-hydration-repairs): for client attributes `cl` with pairwise distinct names (the
    evaluated attributes of an element, absent ones included as `none`) and the attributes `sv`
    of the claimed element named `el`, after `repairAttrs` each attribute of the client has the
    client state (its value, or absence), except an attribute of `keepsServerValue`, which keeps
    its server state; an attribute that the client does not render at all keeps its server
    state (Annex E). -/
theorem repairAttrs_lookup (el : Str) :
    ∀ (cl : List (Str × Option Str)) (sv : List (Str × Str)), (cl.map Prod.fst).Nodup →
      ∀ k, (repairAttrs el sv cl).1.lookup k =
        match cl.lookup k with
        | none => sv.lookup k
        | some o => if keepsServerValue el k = true then sv.lookup k else o
  | [], sv, _, k => rfl
  | (k0, o) :: cl, sv, hn, k => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have ih := repairAttrs_lookup el cl (repairStep el sv k0 o).1 hn.2 k
    have e : (repairAttrs el sv ((k0, o) :: cl)).1 =
        (repairAttrs el (repairStep el sv k0 o).1 cl).1 := rfl
    rw [e, ih]
    by_cases hk : k = k0
    · subst hk
      rw [lookup_none_of_not_mem k cl hn.1, lookup_cons_eq]
      exact repairStep_self el sv k o
    · rw [lookup_cons_ne _ _ _ _ hk]
      simp only [repairStep_other el sv k0 o k hk]

/-- **Element repair** (hydrate.attribute.repair, api.hydrate.interactive): claiming a
    server-rendered element (without children, for brevity) succeeds, keeps the server's element
    name (the static parts are not compared, sec-hydration-repairs), attaches the client
    listeners, and gives the attributes of `repairAttrs_lookup`. -/
theorem claim_element_repair {L : Type} (n n' : Str) (as : List (Str × Option Str))
    (ls ls' : List L) (as' : List (Str × Str)) (rest : List (DNode L))
    (hn : (as.map Prod.fst).Nodup) :
    ∃ attrs log, claimNode (.element n as ls [] : R L) (.element n' as' ls' [] :: rest) =
        .ok ([.element n' attrs ls []], rest, log) ∧
      ∀ k, attrs.lookup k =
        match as.lookup k with
        | none => as'.lookup k
        | some o => if keepsServerValue n' k = true then as'.lookup k else o :=
  ⟨(repairAttrs n' as' as).1, .claim :: (repairAttrs n' as' as).2,
    by simp [claimNode, claimList], repairAttrs_lookup n' as as' hn⟩

end Main

end SvelteSSR
