/-
  Annex D.3 (SvelteStatic), work package 11-bindings-01: `check` does not read the modifiers of a
  bind directive or the quotes of its value.

  `check_mapBind`: for every rewriting `f` of bind directives that satisfies `KeepsCheck`, the
  diagnostics of a component and of the component with its bind directives rewritten by `f` are
  the same list. Its instances are the theorems of bind.syntax.modifiers and of the second half of
  bind.syntax.quoted (`check_modifiers`, `check_quoted`).
-/
import SvelteStatic.Pkg11Bindings01Ctx

namespace SvelteStatic.Pkg11Bindings01

open SvelteCore Ctx

section
variable {f : Directive → Directive}

theorem storeDiags_map (x : Ctx) (n : String) :
    (mapCtx f x).storeDiags n = x.storeDiags n := by
  unfold storeDiags RefOcc.isStoreSub instanceScopeEnv
  simp only [mapCtx, isStoreSubscription_map, instanceFrame_map, effectiveRunes_map]
  rfl

theorem storeNames_map (x : Ctx) : (mapCtx f x).storeNames = x.storeNames := by
  unfold storeNames RefOcc.isStoreSub
  simp only [mapCtx, isStoreSubscription_map]

theorem checkStores_map (x : Ctx) : (mapCtx f x).checkStores = x.checkStores := by
  unfold checkStores
  rw [storeNames_map]
  congr 1
  funext n
  exact storeDiags_map x n

theorem checkDuplicates_map (x : Ctx) : (mapCtx f x).checkDuplicates = x.checkDuplicates := by
  unfold checkDuplicates
  simp only [mapCtx, instanceFrame_map]
  rw [flatMap_visits (g' := fun v => (v.env.head?.elim [] frameDuplicates).map
    (fun b => diag .declaration_duplicate b.span)) (fun _ => rfl)]
  simp only [mapBind, fragDecls_map]
  rfl

theorem checkDollarSnippets_map (x : Ctx) :
    (mapCtx f x).checkDollarSnippets = x.checkDollarSnippets := by
  unfold checkDollarSnippets RefOcc.isStoreSub
  simp only [storeNames_map, storeDiags_map]
  simp only [mapCtx, isStoreSubscription_map]
  simp only [mapBind, fragDecls_map]

/-- The root of a member chain depends on the syntax oracle only. -/
theorem memberRoot_syn (x y : Ctx) (h : x.syn = y.syn) : ∀ (n : Nat) (e : Js),
    e.text.length ≤ n → x.memberRoot e = y.memberRoot e := by
  intro n
  induction n with
  | zero =>
    intro e he
    unfold memberRoot
    rw [h]
    cases y.syn.shape e <;> simp only [] <;>
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ n ih =>
    intro e he
    unfold memberRoot
    rw [h]
    cases y.syn.shape e <;> simp only [] <;>
      (split
       · rename_i hl; exact ih _ (by omega)
       · rfl)

theorem memberRoot_map (x : Ctx) (e : Js) : (mapCtx f x).memberRoot e = x.memberRoot e :=
  memberRoot_syn (mapCtx f x) x rfl _ e (Nat.le_refl _)

theorem beq_bind (k : DirectiveKind) : (k == .bind) = decide (k = .bind) := by cases k <;> rfl

theorem bindingRune_map (syn : JsSyntax) (c : Component) (b : Binding) :
    bindingRune syn (mapBind f c) b = bindingRune syn c b := rfl

/-- The binding target of a rewritten directive is the binding target of the directive
    (sec-bind-directive-syntax). -/
theorem bindTarget_map (hk : KeepsCheck f) (x : Ctx) (d : Directive) (hd : d.kind = .bind) :
    (mapCtx f x).bindTarget (f d) = x.bindTarget d := by
  have h1 := hk.isNone d hd
  have h2 := hk.single d hd
  have h3 := hk.text d hd
  unfold bindTarget
  rw [h2]
  cases d.value.bind (·.singleExpression?) with
  | some e =>
    simp only [memberRoot_map]
    rfl
  | none =>
    simp only [hk.name d hd, hk.nameSpan d hd]
    revert h1 h3
    cases (f d).value <;> cases d.value <;> simp_all

/-- An occurrence of a bind directive with the directive and its element rewritten. -/
def mapOcc (f : Directive → Directive) (b : BindOcc) : BindOcc :=
  { b with d := f b.d, element := mapElement f b.element }

theorem binds_map (hk : KeepsName f) (x : Ctx) :
    (mapCtx f x).binds = x.binds.map (mapOcc f) := by
  unfold binds
  simp only [mapCtx, List.map_flatMap]
  refine flatMap_visits (fun v => ?_) x.visits
  refine flatMap_nodes (fun n => ?_) v.nodes
  cases n with
  | element e =>
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    simp only [mapNode, mapElement, List.filterMap_map, List.map_filterMap]
    congr 1
    funext a
    cases a with
    | directive d =>
      by_cases hd : d.kind = .bind
      · simp only [Function.comp, mapItem, hd, ite_true, hk.kind d hd]
        rfl
      · have hb : (d.kind == DirectiveKind.bind) = false := by rw [beq_bind]; exact decide_eq_false hd
        simp only [Function.comp, mapItem, hd, ite_false, hb]
        rfl
    | _ => rfl
  | _ => rfl

theorem binds_kind (x : Ctx) (b : BindOcc) (h : b ∈ x.binds) : b.d.kind = .bind := by
  unfold binds at h
  simp only [List.mem_flatMap] at h
  obtain ⟨v, _, n, _, h⟩ := h
  cases n with
  | element e =>
    simp only [List.mem_filterMap] at h
    obtain ⟨a, _, h⟩ := h
    cases a with
    | directive d =>
      simp only at h
      split at h
      · rename_i hd
        cases h
        rw [beq_bind] at hd
        exact of_decide_eq_true hd
      · cases h
    | _ => cases h
  | _ => simp at h

theorem flatMap_congr' {α β : Type} {g g' : α → List β} :
    ∀ (l : List α), (∀ a ∈ l, g a = g' a) → l.flatMap g = l.flatMap g'
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      flatMap_congr' l (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem any_congr' {α : Type} {g g' : α → Bool} :
    ∀ (l : List α), (∀ a ∈ l, g a = g' a) → l.any g = l.any g'
  | [], _ => rfl
  | a :: l, h => by
    rw [List.any_cons, List.any_cons, h a (List.mem_cons_self ..),
      any_congr' l (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem filterMap_congr' {α β : Type} {g g' : α → Option β} :
    ∀ (l : List α), (∀ a ∈ l, g a = g' a) → l.filterMap g = l.filterMap g'
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (List.mem_cons_self ..),
      filterMap_congr' l (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem reassigned_map (hk : KeepsCheck f) (x : Ctx) (b : Binding) :
    (mapCtx f x).reassigned b = x.reassigned b := by
  unfold reassigned
  rw [binds_map hk.toKeepsName, List.any_map]
  congr 1
  refine any_congr' _ (fun bo hb => ?_)
  simp only [Function.comp, mapOcc, bindTarget_map hk x bo.d (binds_kind x bo hb)]

theorem assignCode_map (x : Ctx) (bind : Bool) (b : Binding) :
    (mapCtx f x).assignCode bind b = x.assignCode bind b := rfl

theorem checkBinds_map (hk : KeepsCheck f) (x : Ctx) :
    (mapCtx f x).checkBinds = x.checkBinds := by
  unfold checkBinds
  rw [binds_map hk.toKeepsName, List.flatMap_map]
  refine flatMap_congr' _ (fun bo hb => ?_)
  have hd := binds_kind x bo hb
  simp only [mapOcc, bindTarget_map hk x bo.d hd, hk.name _ hd, hk.span _ hd]
  simp only [mapCtx, isStoreSubscription_map]
  rfl

theorem checkAwait_map (hk : KeepsCheck f) (x : Ctx) :
    (mapCtx f x).checkAwait = x.checkAwait := by
  have hb : ∀ g : Js → Option Span,
      (mapCtx f x).binds.filterMap (fun b => (b.d.value.bind (·.singleExpression?)).bind g) =
      x.binds.filterMap (fun b => (b.d.value.bind (·.singleExpression?)).bind g) := by
    intro g
    rw [binds_map hk.toKeepsName, List.filterMap_map]
    refine filterMap_congr' _ (fun bo hb => ?_)
    simp only [Function.comp, mapOcc, hk.single _ (binds_kind x bo hb)]
  unfold checkAwait
  simp only [hb]
  rfl

theorem filterMap_visits {β : Type} {g : Node → Option β} (h : ∀ n, g (mapNode f n) = g n)
    (x : Ctx) : (mapCtx f x).visits.flatMap (fun v => v.nodes.filterMap g) =
      x.visits.flatMap (fun v => v.nodes.filterMap g) :=
  flatMap_visits (fun v => filterMap_nodes h v.nodes) x.visits

theorem checkImportsExports_map (hk : KeepsCheck f) (x : Ctx) :
    (mapCtx f x).checkImportsExports = x.checkImportsExports := by
  have h2 : moduleSnippetFrame (mapCtx f x).syn (mapCtx f x).st (mapCtx f x).c =
      moduleSnippetFrame x.syn x.st x.c := moduleSnippetFrame_map hk _ _ _
  unfold checkImportsExports
  simp only [h2, reassigned_map hk]
  refine congrArg (· ++ _) (congrArg (· ++ _) (congrArg (_ ++ ·) ?_))
  refine congrArg (List.flatMap · _) (funext fun it => ?_)
  cases it with
  | exportNamed specs src code =>
    cases src with
    | some _ => rfl
    | none =>
      refine congrArg (List.filterMap · _) (funext fun sp => ?_)
      rw [show moduleFrame (mapCtx f x).c = moduleFrame x.c from rfl]
      split
      · rfl
      · split
        · rfl
        · rw [filterMap_visits (f := f) (fun n => by
            cases n with
            | snippetBlock b => cases b; rfl
            | _ => rfl)]
  | _ => rfl

theorem checkMode_map (hk : KeepsCheck f) (x : Ctx) : (mapCtx f x).checkMode = x.checkMode := by
  unfold checkMode
  simp only [mapCtx, isUnmarked_map hk]
  rfl

theorem runeRefs_map (x : Ctx) : (mapCtx f x).runeRefs = x.runeRefs := by
  unfold runeRefs RefOcc.isRune RefOcc.isStoreSub
  simp only [mapCtx, isStoreSubscription_map, effectiveRunes_map]
  rfl

theorem attributes_map (e : Element) :
    (mapElement f e).attributes = e.attributes.map (mapItem f) := by cases e; rfl

theorem options_any {g : AttrItem → Bool} (h : ItemInv f g) (l : List Element) :
    (l.map (mapElement f)).any (fun e => e.attributes.any g) =
      l.any (fun e => e.attributes.any g) := by
  rw [List.any_map]
  congr 1
  funext e
  simp only [Function.comp, attributes_map, any_inv h]

theorem options_filterMap {β : Type} {g : AttrItem → Option β} (h : ItemInv f g)
    (l : List Element) : (l.map (mapElement f)).flatMap (fun e => e.attributes.filterMap g) =
      l.flatMap (fun e => e.attributes.filterMap g) := by
  rw [List.flatMap_map]
  congr 1
  funext e
  simp only [attributes_map, filterMap_inv h]

theorem options_flatMap {β : Type} {g : AttrItem → List β} (h : ItemInv f g)
    (l : List Element) : (l.map (mapElement f)).flatMap (fun e => e.attributes.flatMap g) =
      l.flatMap (fun e => e.attributes.flatMap g) := by
  rw [List.flatMap_map]
  congr 1
  funext e
  simp only [attributes_map, flatMap_inv h]

theorem elements_visits {g : Node → Option Element}
    (h : ∀ n, g (mapNode f n) = (g n).map (mapElement f)) (vs : List FragVisit) :
    (vs.map (mapVisit f)).flatMap (fun v => v.nodes.filterMap g) =
      (vs.flatMap (fun v => v.nodes.filterMap g)).map (mapElement f) := by
  rw [List.map_flatMap]
  refine flatMap_visits (fun v => ?_) vs
  rw [List.map_filterMap]
  exact filterMap_nodes h v.nodes

theorem runeDiags_map (x : Ctx) (r : RefOcc) : (mapCtx f x).runeDiags r = x.runeDiags r := by
  have hp : ∀ fo ru p, (mapCtx f x).placementCode fo ru p = x.placementCode fo ru p := by
    intro fo ru p
    cases ru with
    | host =>
      unfold placementCode mapCtx mapBind
      dsimp only
      rw [options_any (f := f) (item_inv (fun _ _ => rfl))]
    | _ => rfl
  have hc : ∀ site n sp aw rest,
      (mapCtx f x).callDiags r site n sp aw rest = x.callDiags r site n sp aw rest := by
    intros
    unfold callDiags
    simp only [hp]
    rfl
  have hw : ∀ (steps : List RefStep) (site : RefSite) (sp : Span) (n : String),
      runeDiags.walk (mapCtx f x) r site sp n steps = runeDiags.walk x r site sp n steps := by
    intro steps site sp
    induction steps with
    | nil => intro n; simp only [runeDiags.walk]
    | cons s rest ih =>
      intro n
      cases s <;> simp only [runeDiags.walk, hc, ih]
  unfold runeDiags
  exact hw _ _ _ _

theorem checkRunes_map (x : Ctx) : (mapCtx f x).checkRunes = x.checkRunes := by
  unfold checkRunes
  simp only [runeRefs_map]
  congr 1
  · congr 1
    congr 1
    congr 1
    funext r
    exact runeDiags_map x r
  · refine flatMap_visits (fun v => flatMap_nodes (fun n => ?_) v.nodes) x.visits
    cases n with
    | eachBlock b => cases b; rfl
    | _ => rfl

theorem checkProps_map (x : Ctx) : (mapCtx f x).checkProps = x.checkProps := by
  unfold checkProps instanceScopeEnv
  simp only [mapCtx, instanceFrame_map]
  rfl

theorem checkNonReactive_map (hk : KeepsCheck f) (x : Ctx) :
    (mapCtx f x).checkNonReactive = x.checkNonReactive := by
  unfold checkNonReactive
  simp only [reassigned_map hk]
  simp only [mapCtx, instanceFrame_map]
  rfl

theorem checkAttributeDuplicates_map (hk : KeepsName f) (x : Ctx) :
    (mapCtx f x).checkAttributeDuplicates = x.checkAttributeDuplicates := by
  have he : ∀ e : Element, (mapElement f e).attributes.filterMap attrKey =
      e.attributes.filterMap attrKey := by
    intro e
    cases e
    refine filterMap_inv (item_inv (fun d hd => ?_)) _
    simp only [attrKey, hk.kind d hd, hd, hk.name d hd, hk.span d hd]
  unfold checkAttributeDuplicates
  simp only [mapCtx, mapBind]
  rw [elements_visits (fun n => by cases n <;> rfl)]
  simp only [← List.map_append, List.flatMap_map, he]

theorem checkOptionsElement_map (hk : KeepsElement f) (x : Ctx) :
    (mapCtx f x).checkOptionsElement = x.checkOptionsElement := by
  unfold checkOptionsElement
  simp only [mapCtx, mapBind]
  rw [options_flatMap (f := f) (item_inv (fun d hd => by simp only [hk.span d hd, hk.name d hd, hk.invalid d hd]))]
  rfl

theorem checkScriptWarnings_map (x : Ctx) :
    (mapCtx f x).checkScriptWarnings = x.checkScriptWarnings := by
  unfold checkScriptWarnings
  simp only [mapCtx, mapBind, ← List.map_take]
  rw [options_filterMap (f := f) (item_inv (fun _ _ => rfl))]
  rfl

end

end SvelteStatic.Pkg11Bindings01
