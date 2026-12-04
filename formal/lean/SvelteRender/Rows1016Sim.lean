/-
  Annex D.6 (SvelteRender), rows 10, 14, 15 and 16 (sec-annex-d-render-rows-1016): the update
  machine of `SvelteRender/Rows1016Machine.lean` simulates the instance tree.

  `corrN` relates an effect of the machine to an effect of the instance tree: the same instance,
  statement and kind for a user effect, whose status is `dirty` exactly when it has not run and
  which holds a teardown exactly when it has run and returns one; the same slot, alternatives and
  key (the key that the last run of the block effect read) for a block effect, whose [[Context]]
  gives, through the [[Parent]] links of the store, the chain of [[Contexts]] that the instance
  tree carries, whose branch in [[Branches]] is that of the key when the key selects an
  alternative, and whose branch effects correspond. `curN` is the invariant of the statuses: a
  block effect whose status is clean has read the current value of its source.

  * `inst_sim`: the instantiation of the machine (InstantiateComponent with the store,
    GetContextMap by walking the links) logs the events of `inst` and creates effects that
    correspond to those of `inst`, all clean and current;
  * `trav_sim`: the traversal of a flush (status checks, the runs of the dirty block effects,
    UpdateBranchSlot with the key read) logs the events of `updL` with the current values of the
    sources, and leaves effects that correspond to those of `updL`, all clean and current;
  * `runL_sim`: RunUserEffects logs the events of `flushL`;
  * `mark_corr`, `mark_cur`: MarkReactions keeps the correspondence and the invariant of the
    statuses after a change of a source.
-/
import SvelteRender.Rows1016Store

namespace SvelteRender.Upd

open SvelteRender.Comp

set_option linter.unusedSectionVars false

variable {K V : Type}

/-! ## The correspondence -/

mutual
/-- An effect of the machine corresponds to an effect of the instance tree
    (sec-reactivity-effect-records). -/
def corrN (store : Store K V) : MNode K V → Eff K V → Prop
  | .user c r k d ran td, .user c' r' k' ran' =>
    c = c' ∧ r = r' ∧ k = k' ∧ ran = ran' ∧ d = !ran ∧ td = (ran && k.teardown)
  | .block s c ctx alts _ key bkey kids, .slot s' c' ch alts' key' br =>
    s = s' ∧ c = c' ∧ alts = alts' ∧ key = key' ∧ CtxOk store ctx ∧ chainOpt store ctx = ch ∧
      bkey = (if hasAlt alts key then key else none) ∧ (hasAlt alts key = false → kids = []) ∧
      corrL store kids br
  | _, _ => False

/-- `corrN` of the children, in order of [[Children]] (sec-reactivity-effect-records). -/
def corrL (store : Store K V) : List (MNode K V) → List (Eff K V) → Prop
  | [], [] => True
  | n :: ns, e :: es => corrN store n e ∧ corrL store ns es
  | _, _ => False
end

mutual
/-- The invariant of the statuses: a block effect whose status is clean has read the current value
    of its source (sec-markreactions: a change of the source marks it `dirty`). -/
def curN (src : Nat → Option Nat) : MNode K V → Prop
  | .user .. => True
  | .block s _ _ _ d key _ kids => (d = false → key = src s) ∧ curL src kids

/-- `curN` of the children (sec-markreactions). -/
def curL (src : Nat → Option Nat) : List (MNode K V) → Prop
  | [] => True
  | n :: ns => curN src n ∧ curL src ns
end

mutual
/-- After a run or a traversal: every block effect is clean (sec-runeffect step 5) and has read the
    current value of its source (sec-updatebranchslot, sec-traverseeffecttree step 2.e). -/
def okN (src : Nat → Option Nat) : MNode K V → Prop
  | .user .. => True
  | .block s _ _ _ d key _ kids => d = false ∧ key = src s ∧ okL src kids

/-- `okN` of the children (sec-traverseeffecttree step 2). -/
def okL (src : Nat → Option Nat) : List (MNode K V) → Prop
  | [] => True
  | n :: ns => okN src n ∧ okL src ns
end

mutual
theorem okN_cur (src : Nat → Option Nat) : ∀ (n : MNode K V), okN src n → curN src n
  | .user .., _ => trivial
  | .block _ _ _ _ _ _ _ kids, ⟨_, h2, h3⟩ => ⟨fun _ => h2, okL_cur src kids h3⟩

theorem okL_cur (src : Nat → Option Nat) : ∀ (ns : List (MNode K V)), okL src ns → curL src ns
  | [], _ => trivial
  | n :: ns, ⟨h1, h2⟩ => ⟨okN_cur src n h1, okL_cur src ns h2⟩
end

theorem corrL_append {store : Store K V} : ∀ {ns ms : List (MNode K V)} {es fs : List (Eff K V)},
    corrL store ns es → corrL store ms fs → corrL store (ns ++ ms) (es ++ fs)
  | [], _, [], _, _, h => h
  | [], _, _ :: _, _, h, _ => by simp [corrL] at h
  | _ :: _, _, [], _, h, _ => by simp [corrL] at h
  | n :: ns, _, e :: es, _, ⟨h1, h2⟩, h => ⟨h1, corrL_append h2 h⟩

theorem okL_append {src : Nat → Option Nat} : ∀ {ns ms : List (MNode K V)},
    okL src ns → okL src ms → okL src (ns ++ ms)
  | [], _, _, h => h
  | _ :: _, _, ⟨h1, h2⟩, h => ⟨h1, okL_append h2 h⟩

theorem corrL_nil_left {store : Store K V} : ∀ {es : List (Eff K V)}, corrL store [] es → es = []
  | [], _ => rfl
  | _ :: _, h => by simp [corrL] at h

mutual
/-- The correspondence does not depend on the records added to the store, nor on later changes of
    records that are not those of the contexts of the effects. -/
theorem corrN_ext {store store' : Store K V} (hx : Ext store store') :
    ∀ (n : MNode K V) (e : Eff K V), corrN store n e → corrN store' n e
  | .user .., .user .., h => h
  | .block _ _ ctx _ _ _ _ kids, .slot _ _ _ _ _ br, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    ⟨h1, h2, h3, h4, h5.ext hx, by rw [chainOpt_ext hx h5]; exact h6, h7, h8, corrL_ext hx kids br h9⟩
  | .user .., .slot .., h => by simp [corrN] at h
  | .block .., .user .., h => by simp [corrN] at h

theorem corrL_ext {store store' : Store K V} (hx : Ext store store') :
    ∀ (ns : List (MNode K V)) (es : List (Eff K V)), corrL store ns es → corrL store' ns es
  | [], [], h => h
  | n :: ns, e :: es, ⟨h1, h2⟩ => ⟨corrN_ext hx n e h1, corrL_ext hx ns es h2⟩
  | [], _ :: _, h => by simp [corrL] at h
  | _ :: _, [], h => by simp [corrL] at h
end

/-! ## Destruction -/

mutual
/-- **DestroyEffect runs the teardowns of the instance tree** (sec-destroyeffect,
    sec-destroyeffectchildren): for corresponding effects, the teardowns that the destruction of
    the machine calls are those of `tdE`. -/
theorem destroyN_corr {store : Store K V} :
    ∀ (n : MNode K V) (e : Eff K V), corrN store n e → destroyN n = tdE e
  | .user c r k d ran td, .user .., ⟨h1, h2, h3, h4, _, h6⟩ => by
    subst h1 h2 h3 h4 h6; simp [destroyN, tdE]
  | .block _ _ _ _ _ _ _ kids, .slot _ _ _ _ _ br, ⟨_, _, _, _, _, _, _, _, h9⟩ => by
    simp only [destroyN, tdE]; exact destroyL_corr kids br h9
  | .user .., .slot .., h => by simp [corrN] at h
  | .block .., .user .., h => by simp [corrN] at h

theorem destroyL_corr {store : Store K V} :
    ∀ (ns : List (MNode K V)) (es : List (Eff K V)), corrL store ns es → destroyL ns = tdL es
  | [], [], _ => rfl
  | n :: ns, e :: es, ⟨h1, h2⟩ => by
    simp only [destroyL, tdL, destroyN_corr n e h1, destroyL_corr ns es h2]
  | [], _ :: _, h => by simp [corrL] at h
  | _ :: _, [], h => by simp [corrL] at h
end

/-! ## MarkReactions -/

mutual
theorem markN_corr {store : Store K V} (i : Nat) :
    ∀ (n : MNode K V) (e : Eff K V), corrN store n e → corrN store (markN i n) e
  | .user .., .user .., h => h
  | .block _ _ _ _ _ _ _ kids, .slot _ _ _ _ _ br, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
    simp only [markN]
    refine ⟨h1, h2, h3, h4, h5, h6, h7, fun h => ?_, markL_corr i kids br h9⟩
    rw [h8 h]; rfl
  | .user .., .slot .., h => by simp [corrN] at h
  | .block .., .user .., h => by simp [corrN] at h

theorem markL_corr {store : Store K V} (i : Nat) :
    ∀ (ns : List (MNode K V)) (es : List (Eff K V)), corrL store ns es → corrL store (markL i ns) es
  | [], [], h => h
  | n :: ns, e :: es, ⟨h1, h2⟩ => ⟨markN_corr i n e h1, markL_corr i ns es h2⟩
  | [], _ :: _, h => by simp [corrL] at h
  | _ :: _, [], h => by simp [corrL] at h
end

mutual
/-- **MarkReactions keeps the invariant of the statuses** (sec-markreactions, sec-internalset):
    after the source `i` changes, a block effect that is still clean does not depend on it, so it
    has read the current value of its source. -/
theorem markN_cur (src : Nat → Option Nat) (i : Nat) (v : Option Nat) :
    ∀ (n : MNode K V), curN src n →
      curN (fun j => if j = i then v else src j) (markN i n)
  | .user .., _ => trivial
  | .block s _ _ _ d _ _ kids, ⟨h1, h2⟩ => by
    simp only [markN, curN]
    refine ⟨fun hd => ?_, markL_cur src i v kids h2⟩
    have hs : s ≠ i := by intro h; subst h; simp at hd
    have hd' : d = false := by cases d <;> simp_all
    simp [hs, h1 hd']

theorem markL_cur (src : Nat → Option Nat) (i : Nat) (v : Option Nat) :
    ∀ (ns : List (MNode K V)), curL src ns →
      curL (fun j => if j = i then v else src j) (markL i ns)
  | [], _ => trivial
  | n :: ns, ⟨h1, h2⟩ => ⟨markN_cur src i v n h1, markL_cur src i v ns h2⟩
end

/-! ## RunUserEffects -/

mutual
/-- **RunUserEffects runs the callbacks of `flushL`** (sec-runusereffects, sec-runeffect): for
    corresponding effects, the user effects whose status is `dirty` are those that have not run;
    they run in tree order, and the effects after the runs correspond to those of `flushL`. -/
theorem runN_sim {store : Store K V} (src : Nat → Option Nat) :
    ∀ (n : MNode K V) (e : Eff K V), corrN store n e →
      (runN n).1 = (flushE e).1 ∧ corrN store (runN n).2 (flushE e).2 ∧
      (okN src n → okN src (runN n).2)
  | .user c r k d ran td, .user .., ⟨h1, h2, h3, h4, h5, h6⟩ => by
    subst h1 h2 h3 h4 h5 h6
    cases ran <;> simp [runN, flushE, corrN, okN]
  | .block s c ctx alts d key bkey kids, .slot _ _ _ _ _ br, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
    obtain ⟨a1, a2, a3⟩ := runL_sim (store := store) src kids br h9
    simp only [runN, flushE]
    refine ⟨a1, ⟨h1, h2, h3, h4, h5, h6, h7, fun h => ?_, a2⟩, fun ⟨o1, o2, o3⟩ => ⟨o1, o2, a3 o3⟩⟩
    rw [h8 h]; rfl
  | .user .., .slot .., h => by simp [corrN] at h
  | .block .., .user .., h => by simp [corrN] at h

theorem runL_sim {store : Store K V} (src : Nat → Option Nat) :
    ∀ (ns : List (MNode K V)) (es : List (Eff K V)), corrL store ns es →
      (runL ns).1 = (flushL es).1 ∧ corrL store (runL ns).2 (flushL es).2 ∧
      (okL src ns → okL src (runL ns).2)
  | [], [], _ => ⟨rfl, trivial, fun _ => trivial⟩
  | n :: ns, e :: es, ⟨h1, h2⟩ => by
    obtain ⟨a1, a2, a3⟩ := runN_sim src n e h1
    obtain ⟨b1, b2, b3⟩ := runL_sim src ns es h2
    simp only [runL, flushL]
    exact ⟨by rw [a1, b1], ⟨a2, b2⟩, fun ⟨o1, o2⟩ => ⟨a3 o1, b3 o2⟩⟩
  | [], _ :: _, h => by simp [corrL] at h
  | _ :: _, [], h => by simp [corrL] at h
end

/-! ## The instance script -/

section script
variable [DecidableEq K]

/-- GetContextMap on the record at `i` of a context whose parent chain gives the inherited map
    `inh` (sec-getcontextmap): the map of the instance tree (`ctxMap inh own`), which becomes the
    [[Contexts]] of the record. -/
theorem getMap_eq {store : Store K V} {i : Nat} {par : Option Nat} {own : Option (CMap K V)}
    {inh : CMap K V} (h : store[i]? = some ⟨par, own⟩) (hi : nearestOpt store par = inh) :
    getMap store i = (store.set i ⟨par, some (ctxMap inh own)⟩, ctxMap inh own) := by
  unfold getMap
  rw [h]
  cases own with
  | some m => simp only [ctxMap]; rw [set_self h]
  | none => simp only [ctxMap, hi]

theorem len_of_get {store : Store K V} {i : Nat} {rec : CRec K V} (h : store[i]? = some rec) :
    i < store.length := by
  rcases Nat.lt_or_ge i store.length with h' | h'
  · exact h'
  · rw [List.getElem?_eq_none h'] at h; cases h

theorem nearestOpt_set {store : Store K V} {i : Nat} (rec : CRec K V) {par : Option Nat}
    (hp : ∀ j, par = some j → j < i) : nearestOpt (store.set i rec) par = nearestOpt store par := by
  cases par with
  | none => rfl
  | some j =>
    exact nearest_agree j (fun k hk => set_getElem?_ne rec (by have := hp j rfl; omega))

/-- One statement of the instance script on the machine (sec-instantiatecomponent step 4.a) is
    `stepStmt` of the instance tree on the record of the instance. -/
theorem stmtM_eq (c : Path) (i r : Nat) {store : Store K V} {par : Option Nat} {own : Option (CMap K V)}
    {inh : CMap K V} (h : store[i]? = some ⟨par, own⟩) (hi : nearestOpt store par = inh) (s : Stmt K V) :
    (stmtM c i r store s).1 = store.set i ⟨par, (stepStmt c inh r own s).1⟩ ∧
    (stmtM c i r store s).2.1 = (stepStmt c inh r own s).2.1 ∧
    ∀ st' : Store K V, corrL st' (stmtM c i r store s).2.2 (stepStmt c inh r own s).2.2 := by
  have hg := getMap_eq h hi
  have hl := len_of_get h
  cases s with
  | set k v =>
    simp only [stmtM, stepStmt, hg, putMap, set_getElem?_eq _ hl, List.set_set]
    exact ⟨trivial, trivial, fun _ => trivial⟩
  | get k => simp [stmtM, stepStmt, hg, corrL]
  | has k => simp [stmtM, stepStmt, hg, corrL]
  | all => simp [stmtM, stepStmt, hg, corrL]
  | log => simp [stmtM, stepStmt, set_self h, corrL]
  | pre => simp [stmtM, stepStmt, set_self h, corrL]
  | onMount cl => simp [stmtM, stepStmt, set_self h, corrL, corrN]
  | onDestroy => simp [stmtM, stepStmt, set_self h, corrL, corrN]
  | effect td => simp [stmtM, stepStmt, set_self h, corrL, corrN]

/-- The instance script on the machine is `runScript` of the instance tree on the record of the
    instance (sec-instantiatecomponent step 4.a, sec-getcontextmap, sec-setcontext). -/
theorem scriptM_eq (c : Path) (i : Nat) {par : Option Nat} {inh : CMap K V}
    (hp : ∀ j, par = some j → j < i) :
    ∀ (S : List (Stmt K V)) (r : Nat) (store : Store K V) (own : Option (CMap K V)),
      store[i]? = some ⟨par, own⟩ → nearestOpt store par = inh →
      (scriptM c i r store S).1 = store.set i ⟨par, (runScript c inh r own S).1⟩ ∧
      (scriptM c i r store S).2.1 = (runScript c inh r own S).2.1 ∧
      ∀ st' : Store K V, corrL st' (scriptM c i r store S).2.2 (runScript c inh r own S).2.2
  | [], r, store, own, h, _ => by simp [scriptM, runScript, set_self h, corrL]
  | s :: ss, r, store, own, h, hi => by
    obtain ⟨a1, a2, a3⟩ := stmtM_eq c i r h hi s
    have hl := len_of_get h
    have h' : (stmtM c i r store s).1[i]? = some ⟨par, (stepStmt c inh r own s).1⟩ := by
      rw [a1, set_getElem?_eq _ hl]
    have hi' : nearestOpt (stmtM c i r store s).1 par = inh := by rw [a1, nearestOpt_set _ hp, hi]
    obtain ⟨b1, b2, b3⟩ := scriptM_eq c i hp ss (r + 1) _ _ h' hi'
    simp only [scriptM, runScript]
    exact ⟨by rw [b1, a1, List.set_set], by rw [a2, b2], fun st' => corrL_append (a3 st') (b3 st')⟩

theorem stmtM_ok (src : Nat → Option Nat) (c : Path) (i r : Nat) (store : Store K V) :
    ∀ (s : Stmt K V), okL src (stmtM c i r store s).2.2
  | .set .. | .get .. | .has .. | .all | .log | .pre => trivial
  | .onMount _ | .onDestroy | .effect _ => ⟨trivial, trivial⟩

theorem scriptM_ok (src : Nat → Option Nat) (c : Path) (i : Nat) :
    ∀ (S : List (Stmt K V)) (r : Nat) (store : Store K V), okL src (scriptM c i r store S).2.2
  | [], _, _ => trivial
  | s :: ss, r, store => okL_append (stmtM_ok src c i r store s) (scriptM_ok src c i ss (r + 1) _)

end script

/-! ## Instantiation -/

section inst
variable [DecidableEq K]

/-- The outcome of an instantiation (sec-instantiatecomponent) or a traversal
    (sec-traverseeffecttree) of the machine from the store `store`
    (`x`: the new store, the events and the effects) agrees with that of the instance tree (`y`):
    the same events, corresponding effects, a store that extends `store` and keeps its links going
    down, and effects that are all clean and current. -/
structure Sim3 (src : Nat → Option Nat) (store : Store K V) (x : Store K V × List (Ev K V) × List (MNode K V))
    (y : List (Ev K V) × List (Eff K V)) : Prop where
  ev : x.2.1 = y.1
  corr : corrL x.1 x.2.2 y.2
  ext : Ext store x.1
  wf : WF x.1
  ok : okL src x.2.2

theorem selM_none (src : Nat → Option Nat) (cur : Option Nat) (p : Path) (key : Option Nat) :
    ∀ (alts : List (Tmpl K V)) (i : Nat) (store : Store K V),
      (∀ a, key = some a → a < i ∨ i + alts.length ≤ a) → selM src cur p key i alts store = (store, [], [])
  | [], _, _, _ => rfl
  | t :: ts, i, store, h => by
    simp only [selM]
    have hne : key ≠ some i := by
      intro hk; rcases h i hk with h' | h' <;> simp at h' <;> omega
    rw [ite_eq_right hne]
    exact selM_none src cur p key ts (i + 1) store (fun a ha => by
      rcases h a ha with h' | h'
      · left; omega
      · right; simp at h'; omega)

theorem selM_none0 (src : Nat → Option Nat) (cur : Option Nat) (p : Path) (key : Option Nat) (alts : List (Tmpl K V))
    (store : Store K V) (h : hasAlt alts key = false) : selM src cur p key 0 alts store = (store, [], []) := by
  apply selM_none
  intro a ha; subst ha; right; simp [hasAlt] at h; omega

mutual
/-- **The instantiation of the machine is that of the instance tree** (sec-instantiatecomponent,
    sec-createbranchslot, sec-updatebranchslot step 3, sec-getcontextmap): from any store whose
    links go down and any current context, InstantiateComponent on the machine logs the events of
    `inst` for the chain of the current context, and creates effects that correspond to those of
    `inst`. -/
theorem inst_sim (src : Nat → Option Nat) : ∀ (t : Tmpl K V) (cur : Option Nat) (p : Path) (store : Store K V),
    WF store → CtxOk store cur →
      Sim3 src store (instM src cur p t store) (inst src (chainOpt store cur) p t)
  | .comp S b, cur, p, store, hw, hc => by
    have hp : ∀ j, cur = some j → j < store.length := by
      intro j hj; subst hj; exact hc
    have hg1 : (store ++ [⟨cur, none⟩] : Store K V)[store.length]? = some ⟨cur, none⟩ := by simp
    have hi : nearestOpt (store ++ [⟨cur, none⟩]) cur = inherit (chainOpt store cur) := by
      rw [← nearestOpt_chain]
      cases cur with
      | none => rfl
      | some j => exact nearest_agree j (fun k hk => List.getElem?_append_left (by have := hp j rfl; omega))
    obtain ⟨a1, a2, a3⟩ := scriptM_eq p store.length hp S 0 _ none hg1 hi
    have hw1 : WF (store ++ [⟨cur, none⟩]) := wf_append hw hp
    obtain ⟨own, hown⟩ : ∃ o, (runScript p (inherit (chainOpt store cur)) 0 none S).1 = o := ⟨_, rfl⟩
    obtain ⟨store2, hs2⟩ : ∃ s2, (store ++ [⟨cur, none⟩] : Store K V).set store.length ⟨cur, own⟩ = s2 :=
      ⟨_, rfl⟩
    rw [hown, hs2] at a1
    have hl2 : store.length < store2.length := by rw [← hs2]; simp
    have hw2 : WF store2 := by rw [← hs2]; exact wf_set hw1 hp
    have hx2 : Ext store store2 := by rw [← hs2]; exact ext_set _ (Ext.append store _) (Nat.le_refl _)
    have hg2 : store2[store.length]? = some ⟨cur, own⟩ := by rw [← hs2]; exact set_getElem?_eq _ (by simp)
    have hch : chainOpt store2 (some store.length) = own :: chainOpt store cur := by
      show chainOf store2 store.length = _
      rw [chainOf_rec hg2 hp, chainOpt_ext hx2 hc]
    have ih := instL_sim src b (some store.length) p 0 store2 hw2 hl2
    rw [hch, ← hown] at ih
    simp only [instM, inst]
    rw [a1]
    refine ⟨by rw [a2, ih.ev], corrL_append ih.corr (a3 _), hx2.trans ih.ext, ih.wf,
      okL_append ih.ok (scriptM_ok src p store.length S 0 _)⟩
  | .slot s alts, cur, p, store, hw, hc => by
    have ih := selM_sim src alts cur p (src s) 0 store hw hc
    simp only [instM, inst]
    refine ⟨ih.ev, ⟨⟨rfl, rfl, rfl, rfl, hc.ext ih.ext, chainOpt_ext ih.ext hc, rfl, fun h => ?_, ih.corr⟩,
      trivial⟩, ih.ext, ih.wf, ⟨⟨rfl, rfl, ih.ok⟩, trivial⟩⟩
    rw [selM_none0 src cur p (src s) alts store h]

theorem instL_sim (src : Nat → Option Nat) : ∀ (b : List (Tmpl K V)) (cur : Option Nat) (p : Path) (i : Nat) (store : Store K V),
    WF store → CtxOk store cur →
      Sim3 src store (instLM src cur p i b store) (instL src (chainOpt store cur) p i b)
  | [], _, _, _, store, hw, _ => ⟨rfl, trivial, Ext.refl _, hw, trivial⟩
  | t :: ts, cur, p, i, store, hw, hc => by
    have h1 := inst_sim src t cur (p ++ [i]) store hw hc
    have h2 := instL_sim src ts cur p (i + 1) _ h1.wf (hc.ext h1.ext)
    rw [chainOpt_ext h1.ext hc] at h2
    simp only [instLM, instL]
    exact ⟨by rw [h1.ev, h2.ev], corrL_append (corrL_ext h2.ext _ _ h1.corr) h2.corr,
      h1.ext.trans h2.ext, h2.wf, okL_append h1.ok h2.ok⟩

theorem selM_sim (src : Nat → Option Nat) : ∀ (alts : List (Tmpl K V)) (cur : Option Nat) (p : Path) (key : Option Nat) (i : Nat)
    (store : Store K V), WF store → CtxOk store cur →
      Sim3 src store (selM src cur p key i alts store) (instSel src (chainOpt store cur) p key i alts)
  | [], _, _, _, _, store, hw, _ => ⟨rfl, trivial, Ext.refl _, hw, trivial⟩
  | t :: ts, cur, p, key, i, store, hw, hc => by
    simp only [selM, instSel]
    split
    · exact inst_sim src t cur (p ++ [i]) store hw hc
    · exact selM_sim src ts cur p key (i + 1) store hw hc
end

end inst

/-! ## The traversal of a flush -/

section trav
variable [DecidableEq K]

theorem keeps_some {bkey key : Option Nat} (h : keeps bkey key = true) : ∃ a, bkey = some a ∧ key = some a := by
  cases bkey with
  | none => simp [keeps] at h
  | some a => simp [keeps] at h; exact ⟨a, rfl, h⟩

theorem hasAlt_some {alts : List (Tmpl K V)} {key : Option Nat} (h : hasAlt alts key = true) :
    ∃ a, key = some a ∧ a < alts.length := by
  cases key with
  | none => simp [hasAlt] at h
  | some a => simp [hasAlt] at h; exact ⟨a, rfl, h⟩

/-- Step 4 of UpdateBranchSlot on the machine destroys what `destroyBranch` of the instance tree
    destroys (sec-updatebranchslot, sec-destroyeffect). -/
theorem destroyBr_corr {store : Store K V} (c : Path) (alts : List (Tmpl K V)) (key bkey : Option Nat)
    (kids : List (MNode K V)) (br : List (Eff K V))
    (h7 : bkey = (if hasAlt alts key then key else none)) (h9 : corrL store kids br) :
    destroyBr c bkey kids = destroyBranch c alts key br := by
  cases hk : hasAlt alts key with
  | true =>
    obtain ⟨a, rfl, ha⟩ := hasAlt_some hk
    rw [hk] at h7; simp only [ite_true] at h7; subst h7
    simp [destroyBr, destroyBranch, hk, destroyL_corr kids br h9]
  | false =>
    rw [hk] at h7; simp only [Bool.false_eq_true, ite_false] at h7; subst h7
    cases key with
    | none => simp [destroyBr, destroyBranch, destroyL_corr kids br h9]
    | some a => simp [destroyBr, destroyBranch, hk, destroyL_corr kids br h9]

/-- The outcome of the traversal of one effect (sec-traverseeffecttree step 2, as `Sim3`). -/
structure Sim1 (src : Nat → Option Nat) (store : Store K V) (x : Store K V × List (Ev K V) × MNode K V)
    (y : List (Ev K V) × Eff K V) : Prop where
  ev : x.2.1 = y.1
  corr : corrN x.1 x.2.2 y.2
  ext : Ext store x.1
  wf : WF x.1
  ok : okN src x.2.2

mutual
/-- **The traversal of a flush is the update of the instance tree** (sec-traverseeffecttree,
    sec-isdirty, sec-runeffect, sec-updatebranchslot, sec-destroyeffect): for corresponding effects
    whose statuses meet the invariant, the traversal with the current values of the sources logs
    the events of `updE` with those values (the instances of the new branches, then the removal of
    the old branches and their teardowns), and leaves corresponding effects, all clean and
    current. A block effect whose status is clean has read the current value (`curN`), so
    `updE` keeps its branch; a dirty one runs, and keeps its branch exactly when the key read is
    that of the branch. -/
theorem trav_sim (src : Nat → Option Nat) : ∀ (n : MNode K V) (e : Eff K V) (store : Store K V),
    WF store → corrN store n e → curN src n → Sim1 src store (travN src n store) (updE src e)
  | .user c r k d ran td, .user .., store, hw, hc, _ => by
    simp only [travN, updE]
    exact ⟨rfl, hc, Ext.refl _, hw, trivial⟩
  | .block s c ctx alts d key bkey kids, .slot s' c' ch alts' key' br, store, hw, hc, hcur => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
    subst h1 h2 h3 h4
    obtain ⟨hc1, hc2⟩ := hcur
    cases d with
    | false =>
      have hk : key = src s := hc1 rfl
      have ih := travL_sim src kids br store hw h9 hc2
      simp only [travN, updE, Bool.false_eq_true, ite_false]
      rw [ite_eq_left hk.symm]
      exact ⟨ih.ev, ⟨rfl, rfl, rfl, rfl, h5.ext ih.ext, by rw [chainOpt_ext ih.ext h5]; exact h6, h7,
        fun h => by have hk := h8 h; subst hk; rfl, ih.corr⟩,
        ih.ext, ih.wf, ⟨rfl, hk, ih.ok⟩⟩
    | true =>
      simp only [travN, ite_true]
      by_cases hkp : keeps bkey (src s) = true
      · obtain ⟨a, hb, hsa⟩ := keeps_some hkp
        have hka : key = some a := by
          cases hh : hasAlt alts key with
          | true => rw [hh] at h7; simp at h7; rw [← h7, hb]
          | false => rw [hh] at h7; simp at h7; rw [h7] at hb; cases hb
        have ih := travL_sim src kids br store hw h9 hc2
        rw [ite_eq_left hkp]
        simp only [updE]
        rw [ite_eq_left (by rw [hsa, hka])]
        refine ⟨ih.ev, ⟨rfl, rfl, rfl, by rw [hsa, hka], h5.ext ih.ext, by rw [chainOpt_ext ih.ext h5]; exact h6,
          by rw [hsa, ← hka]; exact h7, fun h => ?_, ih.corr⟩, ih.ext, ih.wf, ⟨rfl, rfl, ih.ok⟩⟩
        rw [hsa, ← hka] at h; have hk := h8 h; subst hk; rfl
      · rw [ite_eq_right hkp]
        by_cases hsk : src s = key
        · -- the key read selects the same alternative, which has no branch: nothing happens
          have hna : hasAlt alts key = false := by
            cases hh : hasAlt alts key with
            | false => rfl
            | true =>
              obtain ⟨a, ha, _⟩ := hasAlt_some hh
              rw [hh] at h7; simp at h7; rw [h7, ha] at hkp; rw [hsk, ha] at hkp; simp [keeps] at hkp
          have hk0 : kids = [] := h8 hna
          subst hk0
          have hb0 : br = [] := corrL_nil_left h9
          subst hb0
          have hb : bkey = none := by rw [h7, hna]; rfl
          subst hb
          simp only [updE]
          rw [ite_eq_left hsk]
          rw [selM_none0 src ctx c (src s) alts store (by rw [hsk]; exact hna)]
          simp only [destroyBr, destroyL, updL, List.append_nil]
          exact ⟨rfl, ⟨rfl, rfl, rfl, hsk, h5, h6, by rw [hsk]; rfl, fun _ => rfl, trivial⟩,
            Ext.refl _, hw, ⟨rfl, rfl, trivial⟩⟩
        · have ih := selM_sim src alts ctx c (src s) 0 store hw h5
          rw [h6] at ih
          simp only [updE]
          rw [ite_eq_right hsk]
          refine ⟨by rw [ih.ev, destroyBr_corr c alts key bkey kids br h7 h9], ⟨rfl, rfl, rfl, rfl,
            h5.ext ih.ext, by rw [chainOpt_ext ih.ext h5]; exact h6, rfl, fun h => ?_, ih.corr⟩,
            ih.ext, ih.wf, ⟨rfl, rfl, ih.ok⟩⟩
          have := selM_none0 src ctx c (src s) alts store h
          rw [this]
  | .user .., .slot .., _, _, h, _ => by simp [corrN] at h
  | .block .., .user .., _, _, h, _ => by simp [corrN] at h

/-- `trav_sim` for the children, in order (sec-traverseeffecttree step 2). -/
theorem travL_sim (src : Nat → Option Nat) : ∀ (ns : List (MNode K V)) (es : List (Eff K V)) (store : Store K V),
    WF store → corrL store ns es → curL src ns → Sim3 src store (travL src ns store) (updL src es)
  | [], [], store, hw, _, _ => ⟨rfl, trivial, Ext.refl _, hw, trivial⟩
  | n :: ns, e :: es, store, hw, ⟨h1, h2⟩, ⟨c1, c2⟩ => by
    have a := trav_sim src n e store hw h1 c1
    have b := travL_sim src ns es _ a.wf (corrL_ext a.ext ns es h2) c2
    simp only [travL, updL]
    exact ⟨by rw [a.ev, b.ev], ⟨corrN_ext b.ext _ _ a.corr, b.corr⟩, a.ext.trans b.ext, b.wf, ⟨a.ok, b.ok⟩⟩
  | [], _ :: _, _, _, h, _ => by simp [corrL] at h
  | _ :: _, [], _, _, h, _ => by simp [corrL] at h
end

end trav

end SvelteRender.Upd
