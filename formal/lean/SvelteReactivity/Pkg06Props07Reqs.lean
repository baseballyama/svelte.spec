/-
  Annex D.1, package 06-props-07: reads of the rest object and of the identifier-form object, assignments to their properties, and assignments to the
  binding.

  Requirement ids: props.rest.reactive, props.rest.readonly, props.rest.reassign (sec-props-rest, sec-createrestprops, sec-props-rune-client).

  * `rest_same_run`: a reaction that reads a visible key through the object is the reaction that reads it from the props object; `hidden_same_run`: a hidden key
    adds nothing; `rest_attribute_live`, `rest_spread_live`, `rest_mount_live`, `rest_keys_live`, `rest_spread_keys_live`, `rest_state_live`, `rest_bind_live`: what the reaction depends on;
    `rest_state_updates`, `rest_property_updates`, `rest_removal_updates`, `rest_keys_update`: a change reaches it; `rest_read_after`: a read sees the state at the time of the read;
  * `assign_throws`, `write_throws`, `assign_updates_nothing`: an assignment to a property;
  * `assignVar_only`, `assigned_read`, `reassign_updates_nothing`, `reassign_flush`, `variable_no_dependency`, `reader_not_updated`: an assignment to the binding.

  Clause references: sec-props-rest, sec-createrestprops, sec-component-props-layers, sec-get, sec-set, sec-flush.
-/
import SvelteReactivity.Pkg06Props07Contents

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg06Props07

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg15Components04 SvelteReactivity.Pkg04State05
open SvelteCore (AttrItem Attribute)

variable {P : Type} [DecidableEq P]

/-! ### Reads -/

/-- **Reading a property of the object reads the props object** (props.rest.reactive). A reaction of any kind that performs any code, then reads the visible key `key` through the object, then performs any code that
  depends on the value, is the same function as the one that reads the key from the props object. So it has the same dependencies, values, and effects in every state: props.read.reactive
  applies as it is, for every kind of attribute, spread attribute and binding, and for a state proxy passed to `mount`. -/
theorem rest_same_run {α : Type} (Q : PropsObj P) (reserved : List String) (t : Target) (dev : Bool) {key : PKey} (hk : Visible reserved t key) (kind : RK)
    (before : M P α) (rest : α → XJ P → M P Unit) :
    react kind (M.bind before (fun a => M.bind ((restOf Q reserved t dev).get key) (rest a))) = react kind (M.bind before (fun a => M.bind (Q.get key) (rest a))) := by
  rw [(rest_exposes Q reserved t dev hk).1]

/-- **A hidden key adds no dependency** (props.rest.reactive, props.rest.contents): the reaction is the one that has `undefined` instead of the read. -/
theorem hidden_same_run {α : Type} (Q : PropsObj P) (reserved : List String) (t : Target) (dev : Bool) {key : PKey} (hk : ¬ Visible reserved t key) (kind : RK)
    (before : M P α) (rest : α → XJ P → M P Unit) :
    react kind (M.bind before (fun a => M.bind ((restOf Q reserved t dev).get key) (rest a))) = react kind (M.bind before (fun a => rest a .undef)) := by
  rw [(rest_hides Q reserved t dev hk).1]; rfl

/-- **An attribute whose value depends on state** (props.rest.reactive). Let a component element have the attribute `a` as the last definition of its name, and let the object expose the name. At every read, `rest[name]` has
  the value of the attribute at that moment, and an effect that reads it, at any point of its function, depends on every source that the expressions of the attribute read then. -/
theorem rest_attribute_live {α : Type} (E : Env P) (I : Host P) (pre post : List AttrItem) (a : Attribute) (content : List (Entry P)) (hg : Gives pre a post content)
    (ho : attrOnce I a.value = false) (σ σ' : Nat → SV P) (h0 h0' : H P) (L : List (Entry P)) (g : Graph (SV P)) (hv : g.variant = .spec)
    (hcr : To g.srcEquals (createProps I (pre ++ .attribute a :: post) content) σ h0 L σ' h0') (reserved : List String) (t : Target) (dev : Bool)
    (hk : Visible reserved t (keyOf a.name)) :
    (restOf (objOf E L) reserved t dev).get (keyOf a.name) = attrVal I a.value ∧
    ∀ (e : Nat) (k : RK) (before : M P α) (rest : XJ P → M P Unit),
      g.eff e = react k (M.bind before (fun _ => M.bind ((restOf (objOf E L) reserved t dev).get (keyOf a.name)) rest)) →
      ∀ (st : St (SV P)) (h : H P), st.src.val cell = .mem h → ∀ {b : α} {σ1 : Nat → SV P} {h1 : H P}, To g.srcEquals before st.src.val (startRun k h) b σ1 h1 →
        ∀ s ∈ reads g.srcEquals (attrVal I a.value) σ1 h1, Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
  have hget := (rest_exposes (objOf E L) reserved t dev hk).1
  refine ⟨hget.trans (attribute_prop E I pre post a content hg ho g.srcEquals σ σ' h0 h0' L hcr), fun e k before rest hge st h hc b σ1 h1 hp s hs => ?_⟩
  rw [hget] at hge
  exact attribute_live E I pre post a content hg ho σ σ' h0 h0' L g hv hcr e k before rest hge st h hc hp hs

/-- **A spread attribute of reactive state** (props.rest.reactive). An effect that reads the visible key `key` through the object, when the spread attribute gives a state proxy and no later layer has the key, depends on
  what the expression of the spread attribute reads, and on the source of the key in the state proxy, also when the proxy does not have the key: so on a property that it acquires later. -/
theorem rest_spread_live {α : Type} (E : Env P) (A B : List (Entry P)) (o : M P (XJ P)) (key : PKey) (reserved : List String) (t : Target) (dev : Bool) (hk : Visible reserved t key)
    (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat) (k : RK) (before : M P α) (rest : XJ P → M P Unit)
    (hge : g.eff e = react k (M.bind before (fun _ => M.bind ((restOf (objOf E (A ++ .spread o :: B)) reserved t dev).get key) rest)))
    (st : St (SV P)) (h : H P) (hc : st.src.val cell = .mem h) {b : α} {σ1 : Nat → SV P} {h1 : H P} (hp : To g.srcEquals before st.src.val (startRun k h) b σ1 h1)
    {σ2 σ3 : Nat → SV P} {h2 h3 : H P} (hB : Lacks E g.srcEquals key B.reverse σ1 h1 σ2 h2) {x : XJ P} {i : Nat} (ho : To g.srcEquals o σ2 h2 x σ3 h3) (hx : proxyOf E x = some i)
    {r : PR P} (hr : prxAt h3 i = some r) (hrx : inReaction h3 = true) (ht : Trackable E h3 r key) (hno : NotOwn h3 r key) (hf : Fresh h3 σ3) :
    (∀ s ∈ reads g.srcEquals o σ2 h2, Sig.src s ∈ sigs ((runEff g e st).effDeps e)) ∧
    ∃ s h' r' c, To g.srcEquals (vHas E x key) σ3 h3 c σ3 h' ∧ prxAt h' i = some r' ∧ srcOf r'.sources key = some s ∧ Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
  rw [(rest_exposes _ reserved t dev hk).1] at hge
  exact spread_live E A B o key g hv e k before rest hge st h hc hp hB ho hx hr hrx ht hno hf

/-- **A state proxy passed to `mount`** (props.rest.reactive): an effect that reads the visible key `key` through the object depends on the source of the key in the state proxy, whether it has the property or not. -/
theorem rest_mount_live {α : Type} (E : Env P) (i : Nat) (key : PKey) (reserved : List String) (t : Target) (dev : Bool) (hk : Visible reserved t key) (g : Graph (SV P)) (hv : g.variant = .spec)
    (e : Nat) (k : RK) (before : M P α) (rest : XJ P → M P Unit) (hge : g.eff e = react k (M.bind before (fun _ => M.bind ((restOf (objProps E (.prx i)) reserved t dev).get key) rest)))
    (st : St (SV P)) (h : H P) (hc : st.src.val cell = .mem h) {b : α} {σ1 : Nat → SV P} {h1 : H P} (hp : To g.srcEquals before st.src.val (startRun k h) b σ1 h1) {r : PR P}
    (hr : prxAt h1 i = some r) (ht : Trackable E h1 r key) (hno : NotOwn h1 r key) (hf : Fresh h1 σ1) :
    ∃ s v h' r', To g.srcEquals ((objProps E (.prx i)).get key) σ1 h1 v σ1 h' ∧ prxAt h' i = some r' ∧ srcOf r'.sources key = some s ∧ Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
  rw [(rest_exposes _ reserved t dev hk).1] at hge
  exact mount_live E i key g hv e k before rest hge st h hc hp hr ht hno hf

/-- **An attribute whose value depends on state, whatever the implementation evaluates once** (props.rest.reactive). `rest_attribute_live` assumes that the attribute is not evaluated once. Here the implementation chooses, under the
  condition of sec-attributepropdefinition (`OnceSound`), and the attribute is one of which some evaluation reads a source: the conclusion is the same. -/
theorem rest_state_live {α : Type} (E : Env P) (I : Host P) (pre post : List AttrItem) (a : Attribute) (content : List (Entry P)) (hg : Gives pre a post content) (g : Graph (SV P)) (hv : g.variant = .spec)
    (hI : OnceSound g.srcEquals I) {σs : Nat → SV P} {hs : H P} (hr : reads g.srcEquals (attrVal I a.value) σs hs ≠ []) (σ σ' : Nat → SV P) (h0 h0' : H P) (L : List (Entry P))
    (hcr : To g.srcEquals (createProps I (pre ++ .attribute a :: post) content) σ h0 L σ' h0') (reserved : List String) (t : Target) (dev : Bool) (hk : Visible reserved t (keyOf a.name)) :
    (restOf (objOf E L) reserved t dev).get (keyOf a.name) = attrVal I a.value ∧
    ∀ (e : Nat) (k : RK) (before : M P α) (rest : XJ P → M P Unit),
      g.eff e = react k (M.bind before (fun _ => M.bind ((restOf (objOf E L) reserved t dev).get (keyOf a.name)) rest)) →
      ∀ (st : St (SV P)) (h : H P), st.src.val cell = .mem h → ∀ (b : α) (σ1 : Nat → SV P) (h1 : H P), To g.srcEquals before st.src.val (startRun k h) b σ1 h1 →
        ∀ s ∈ reads g.srcEquals (attrVal I a.value) σ1 h1, Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
  rw [(rest_exposes (objOf E L) reserved t dev hk).1]
  exact attribute_state_live E I pre post a content hg g hv hI hr σ σ' h0 h0' L hcr

/-- **A prop passed with `bind:`** (props.rest.reactive, props.rest.contents). `rest[name]` evaluates the bound expression at every read, and an effect that reads it depends on every source that this evaluation reads. -/
theorem rest_bind_live {α : Type} (E : Env P) (I : Host P) (pre post : List AttrItem) (d : SvelteCore.Directive) (hd : d.kind = .bind) (ht : d.name ≠ "this") (hp : ∀ i ∈ post, NoBind d.name i)
    (content : List (Entry P)) (hcon : ∀ l ∈ content, ∃ k' d', l = .prop k' d' ∧ k' ≠ keyOf d.name)
    (σ σ' : Nat → SV P) (h0 h0' : H P) (L : List (Entry P)) (g : Graph (SV P)) (hv : g.variant = .spec) (hcr : To g.srcEquals (createProps I (pre ++ .directive d :: post) content) σ h0 L σ' h0')
    (reserved : List String) (t : Target) (dev : Bool) (hk : Visible reserved t (keyOf d.name)) :
    (restOf (objOf E L) reserved t dev).get (keyOf d.name) = I.bget (bindExpr d) ∧
    ∀ (e : Nat) (k : RK) (before : M P α) (rest : XJ P → M P Unit),
      g.eff e = react k (M.bind before (fun _ => M.bind ((restOf (objOf E L) reserved t dev).get (keyOf d.name)) rest)) →
      ∀ (st : St (SV P)) (h : H P), st.src.val cell = .mem h → ∀ {b : α} {σ1 : Nat → SV P} {h1 : H P}, To g.srcEquals before st.src.val (startRun k h) b σ1 h1 →
        ∀ s ∈ reads g.srcEquals (I.bget (bindExpr d)) σ1 h1, Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
  have hget : (restOf (objOf E L) reserved t dev).get (keyOf d.name) = I.bget (bindExpr d) := by
    refine (rest_exposes (objOf E L) reserved t dev hk).1.trans ?_
    rw [create_evaluates_only, To.bind_iff] at hcr
    obtain ⟨vs, _, _, _, hcr⟩ := hcr
    obtain ⟨rfl, _⟩ := To.pure_iff.mp hcr
    simp only [List.filterMap_append, List.filterMap_cons, bindEntry, hd, ht, ne_eq, not_false_eq_true, and_self, ite_true]
    rw [← List.append_assoc, List.append_assoc, List.cons_append]
    refine propsGet_last E _ _ _ ⟨I.bget (bindExpr d), some (I.bset (bindExpr d))⟩ fun l hl => ?_
    exact (List.mem_append.mp hl).elim (binds_other I d.name post hp l) (hcon l)
  refine ⟨hget, fun e k before rest hge st h hc b σ1 h1 hp s hs => ?_⟩
  rw [hget] at hge
  exact reads_are_deps g hv e k before (fun _ => I.bget (bindExpr d)) rest hge st h hc hp hs

/-- **`Object.keys(rest)`** (props.rest.reactive): an effect that lists the keys depends on everything that listing the own keys of the props object reads, for example on [[Version]] of a state proxy
  that is spread (`keys_live`), so a key that is added or removed updates it. -/
theorem rest_keys_live {α : Type} (Q : PropsObj P) (reserved : List String) (t : Target) (dev : Bool) (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat) (k : RK) (before : M P α)
    (rest : List PKey → M P Unit) (hge : g.eff e = react k (M.bind before (fun _ => M.bind (objectKeys (restOf Q reserved t dev)) rest)))
    (st : St (SV P)) (h : H P) (hc : st.src.val cell = .mem h) {b : α} {σ1 : Nat → SV P} {h1 : H P} (hp : To g.srcEquals before st.src.val (startRun k h) b σ1 h1) :
    ∀ s ∈ reads g.srcEquals Q.keys σ1 h1, Sig.src s ∈ sigs ((runEff g e st).effDeps e) := fun _ hs =>
  reads_are_deps g hv e k before (fun _ => objectKeys (restOf Q reserved t dev)) rest hge st h hc hp (reads_bind_left _ (reads_bind_left _ hs))

/-- **`Object.keys(rest)` with a spread attribute of reactive state** (props.rest.reactive): the effect depends on [[Version]] of the state proxy, which the addition and the removal of a property change. -/
theorem rest_spread_keys_live {α : Type} (E : Env P) (A B : List (Entry P)) (o : M P (XJ P)) (reserved : List String) (t : Target) (dev : Bool) (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat) (k : RK)
    (before : M P α) (rest : List PKey → M P Unit) (hge : g.eff e = react k (M.bind before (fun _ => M.bind (objectKeys (restOf (objOf E (A ++ .spread o :: B)) reserved t dev)) rest)))
    (st : St (SV P)) (h : H P) (hc : st.src.val cell = .mem h) {b : α} {σ1 : Nat → SV P} {h1 : H P} (hp : To g.srcEquals before st.src.val (startRun k h) b σ1 h1)
    {σ2 σ3 : Nat → SV P} {h2 h3 : H P} {ks : List PKey} (hA : To g.srcEquals (keysAll E A) σ1 h1 ks σ2 h2) {x : XJ P} {i : Nat} (ho : To g.srcEquals o σ2 h2 x σ3 h3) (hx : proxyOf E x = some i)
    {r : PR P} (hr : prxAt h3 i = some r) (hu : h3.untrack = false) (hn : r.version ∉ h3.owned) : Sig.src r.version ∈ sigs ((runEff g e st).effDeps e) := by
  unfold objectKeys at hge
  rw [show (restOf (objOf E (A ++ .spread o :: B)) reserved t dev).keys = M.bind (propsKeys E (A ++ .spread o :: B)) (fun ks => M.pure (ks.filter (fun k => !decide (k ∈ hidden reserved t)))) from rfl,
    M_bind_assoc, M_bind_assoc] at hge
  exact keys_live E A B o g hv e k before _ hge st h hc hp hA ho hx hr hu hn

/-- **A change of a state variable of the parent updates the reader** (props.rest.reactive). In every reachable state, let the effect `e` of the child depend on the state variable `x`, as it does after it read, through the
  object, a prop whose attribute reads `x` (`rest_attribute_live`, `rest_spread_live`); let the parent assign `x` outside reactions, and let the stored value differ. Then `e` is scheduled, and after the flush, if
  it completes, `e` has run with the current values, while the instance of the child, `S`, is kept (`update_reaches` of package 15-components-04 says the same for every other operation that changes a source, such as
  the assignment, addition or removal of a property of a state proxy). -/
theorem rest_state_updates {S : Nat → Prop} {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hS : Up g S) (E : Env P) {st : St (SV P)} (hx : SReach g st) (hk : Kept S st) {h : H P}
    (hm : st.src.val cell = .mem h) (x e : Nat) (raw : Bool) (v : XJ P) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hd : Sig.src x ∈ sigs (st.effDeps e)) (hlt : x < h.nsrc)
    (hne : if raw = true then g.srcEquals x (.js v) (st.src.val x) = false ∧ (st.src.val x = .unset → M.initOf h.inits x ≠ .js v) else NewValue g.srcEquals E (endRun h) st.src.val x v) :
    e ∈ (topRun g (top (setVar E x raw v)) st).sched ∧ Kept S (topRun g (top (setVar E x raw v)) st) ∧
    ∀ n st', flush g n (topRun g (top (setVar E x raw v)) st) = .ok st' →
      (Kept S st' ∧ ∃ L, st'.ev = st.ev ++ L ∧ Away S L) ∧
      (st'.live e = true → e ∉ st'.held → st'.susp e = false → e ∉ st'.failed →
        st'.effStatus e = .clean ∧ ∀ d ∈ st'.effDeps e, d.val = trueVal g st'.src d.sig) :=
  update_reaches hgr hrm hS hx hk hm _ x e he hl hh hd (setVar_reads g.srcEquals E x raw v st.src.val (endRun h) rfl hlt hne)

/-- **The same for a property of a state proxy that the parent passes with a spread attribute, or that is the props object of `mount`** (props.rest.reactive): an assignment of the property, also one that adds it. -/
theorem rest_property_updates {S : Nat → Prop} {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hS : Up g S) (E : Env P) {st : St (SV P)} (hx : SReach g st) (hk : Kept S st) {h : H P}
    (hm : st.src.val cell = .mem h) (i : Nat) (r : PR P) (key : PKey) (v : XJ P) (s e : Nat) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hd : Sig.src s ∈ sigs (st.effDeps e))
    (hr : prxAt h i = some r) (hs : srcOf r.sources key = some s) (ha : ¬ (r.isArray = true ∧ key = PKey.length)) (hlt : s < h.nsrc) (hne : NewValue g.srcEquals E (endRun h) st.src.val s v) :
    e ∈ (topRun g (top (pset E i key v)) st).sched ∧ Kept S (topRun g (top (pset E i key v)) st) ∧
    ∀ n st', flush g n (topRun g (top (pset E i key v)) st) = .ok st' →
      (Kept S st' ∧ ∃ L, st'.ev = st.ev ++ L ∧ Away S L) ∧
      (st'.live e = true → e ∉ st'.held → st'.susp e = false → e ∉ st'.failed →
        st'.effStatus e = .clean ∧ ∀ d ∈ st'.effDeps e, d.val = trueVal g st'.src d.sig) :=
  update_reaches hgr hrm hS hx hk hm _ s e he hl hh hd (pset_reads g.srcEquals E i r key v s st.src.val (endRun h) hr hs ha rfl hlt hne)

/-- **The removal of a property of such a state proxy updates the reader of the property** (props.rest.reactive). -/
theorem rest_removal_updates {S : Nat → Prop} {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hS : Up g S) (E : Env P) {st : St (SV P)} (hx : SReach g st) (hk : Kept S st) {h : H P}
    (hm : st.src.val cell = .mem h) (i : Nat) (r : PR P) (key : PKey) (s e : Nat) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hd : Sig.src s ∈ sigs (st.effDeps e))
    (hr : prxAt h i = some r) (hs : srcOf r.sources key = some s) (hlt : s < h.nsrc) (hne : g.srcEquals s .missing (st.src.val s) = false) (hun : st.src.val s = .unset → M.initOf h.inits s ≠ .missing) :
    e ∈ (topRun g (top (M.bind (pdelete E i key) (fun _ => M.pure ()))) st).sched ∧ Kept S (topRun g (top (M.bind (pdelete E i key) (fun _ => M.pure ()))) st) ∧
    ∀ n st', flush g n (topRun g (top (M.bind (pdelete E i key) (fun _ => M.pure ()))) st) = .ok st' →
      (Kept S st' ∧ ∃ L, st'.ev = st.ev ++ L ∧ Away S L) ∧
      (st'.live e = true → e ∉ st'.held → st'.susp e = false → e ∉ st'.failed →
        st'.effStatus e = .clean ∧ ∀ d ∈ st'.effDeps e, d.val = trueVal g st'.src d.sig) :=
  update_reaches hgr hrm hS hx hk hm _ s e he hl hh hd (bind_changes g.srcEquals (pdelete_reads g.srcEquals E i r key s st.src.val (endRun h) hr hs rfl hlt hne hun))

/-- **A property that is added or removed updates the reader of the keys** (props.rest.reactive, props.rest.contents): an effect that depends on [[Version]] of the state proxy, as `Object.keys(rest)` does (`rest_spread_keys_live`), is scheduled by an
  assignment of a key that the proxy does not have, and by the removal of a key that it has, also when no reader has read that key. -/
theorem rest_keys_update {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) {S : Nat → Prop} (hS : Up g S) (E : Env P) {st : St (SV P)} (hx : SReach g st) (hk : Kept S st) {h : H P} (hm : st.src.val cell = .mem h) (i : Nat) (r : PR P)
    (key : PKey) (e : Nat) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hd : Sig.src r.version ∈ sigs (st.effDeps e)) (hr : prxAt h i = some r) (hlt : r.version < h.nsrc)
    (hve : ∀ n v, g.srcEquals r.version (.ver n) v = true → v = .ver n) :
    (∀ v, ¬ (r.isArray = true ∧ key = PKey.length) → (∀ s, srcOf r.sources key = some s → M.resolve (endRun h) s (st.src.val s) = .missing) → tGop E h.objs r.target key = none →
      inhIgnored E h.objs r.target key = false → e ∈ (topRun g (top (pset E i key v)) st).sched) ∧
    ((srcOf r.sources key).isSome = true ∨ tHas E h.objs r.target key = true → e ∈ (topRun g (top (M.bind (pdelete E i key) (fun _ => M.pure ()))) st).sched) :=
  ⟨fun v ha hp ht hi => (update_reaches hgr hrm hS hx hk hm _ r.version e he hl hh hd (padd_key_version E g.srcEquals i r key v st.src.val (endRun h) hr ha rfl hp ht hi hlt hve)).1,
   fun hq => (update_reaches hgr hrm hS hx hk hm _ r.version e he hl hh hd (bind_changes g.srcEquals (pdelete_version E g.srcEquals i r key st.src.val (endRun h) hr rfl hq hlt hve))).1⟩

/-- **A read is made at the time of the read** (props.rest.reactive): after any operation `op`, flushed or not, `rest[name]` gives what the attribute gives in the state that `op` left. -/
theorem rest_read_after {α : Type} (E : Env P) (I : Host P) (pre post : List AttrItem) (a : Attribute) (content : List (Entry P)) (hg : Gives pre a post content) (ho : attrOnce I a.value = false)
    {eq : Nat → SV P → SV P → Bool} {σ0 σ0' : Nat → SV P} {h0 h0' : H P} {L : List (Entry P)} (hcr : To eq (createProps I (pre ++ .attribute a :: post) content) σ0 h0 L σ0' h0')
    (reserved : List String) (t : Target) (dev : Bool) (hk : Visible reserved t (keyOf a.name)) (op : M P α) {σ σ1 σ2 : Nat → SV P} {h h1 h2 : H P} {u : α} (hop : To eq op σ h u σ1 h1) (v : XJ P) :
    To eq (M.bind op (fun _ => (restOf (objOf E L) reserved t dev).get (keyOf a.name))) σ h v σ2 h2 ↔ To eq (attrVal I a.value) σ1 h1 v σ2 h2 := by
  rw [(rest_exposes (objOf E L) reserved t dev hk).1, show (objOf E L).get (keyOf a.name) = attrVal I a.value from attribute_prop E I pre post a content hg ho eq σ0 σ0' h0 h0' L hcr, To.bind_iff]
  constructor
  · rintro ⟨u', σ3, h3, h4, h5⟩
    obtain ⟨rfl, rfl, rfl⟩ := hop.unique h4
    exact h5
  · exact fun h5 => ⟨u, σ1, h1, hop, h5⟩

/-! ### Assignments to a property -/

/-- The exception of an assignment to a property of the object (props.rest.readonly). -/
def readonlyErr (dev : Bool) : Err := if dev then .rt "props_rest_readonly" else .typeError

/-- **An assignment to a property throws, and changes nothing** (props.rest.readonly). For every props object, also one whose property has a setter (`bind:`), every key, visible or not, that the props object has or does not
  have, and every value: in development mode the runtime error `props_rest_readonly` is thrown; in production mode [[Set]] returns false, and the assignment throws a TypeError. The memory is the one before the
  assignment, and no operation is performed on a source. -/
theorem assign_throws (Q : PropsObj P) (reserved : List String) (t : Target) (dev : Bool) (k : PKey) (v : XJ P) (h : H P) :
    (dev = false → (restOf Q reserved t dev).set k v h = .ret (.ok false h)) ∧ write (restOf Q reserved t dev) k (.assign v) h = .ret (.err (readonlyErr dev) h) := by
  cases dev <;> exact ⟨by simp [restOf, createRest, restSet, M.pure], rfl⟩

/-- **An update expression or a compound assignment throws too** (props.rest.readonly): after the read of the property and the computation of the new value, with the state that they left; it never completes. -/
theorem write_throws (Q : PropsObj P) (reserved : List String) (t : Target) (dev : Bool) (k : PKey) {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {h : H P} :
    (∀ u σ' h', ¬ To eq (write (restOf Q reserved t dev) k u) σ h () σ' h') ∧
    ∀ (f : XJ P → M P (XJ P)) (old v : XJ P) (σ1 σ2 : Nat → SV P) (h1 h2 : H P), To eq ((restOf Q reserved t dev).get k) σ h old σ1 h1 → To eq (f old) σ1 h1 v σ2 h2 →
      ((write (restOf Q reserved t dev) k (.update f) h).exec eq σ).1 = .err (readonlyErr dev) h2 ∧ ((write (restOf Q reserved t dev) k (.update f) h).exec eq σ).2.2 = σ2 := by
  have hput : ∀ v h, putValue (restOf Q reserved t dev) k v h = .ret (.err (readonlyErr dev) h) := fun v h => (assign_throws Q reserved t dev k v h).2
  constructor
  · intro u σ' h' hw
    cases u with
    | assign v => have := hw.1; simp only [write, hput, Prg.exec] at this; cases this
    | update f =>
      obtain ⟨_, _, _, _, hw⟩ := To.bind_iff.mp hw
      obtain ⟨_, _, _, _, hw⟩ := To.bind_iff.mp hw
      have := hw.1; simp only [hput, Prg.exec] at this; cases this
  · intro f old v σ1 σ2 h1 h2 hr hf
    obtain ⟨r1, r2⟩ := hr
    obtain ⟨f1, f2⟩ := hf
    have e1 : ((write (restOf Q reserved t dev) k (.update f) h).exec eq σ).1 = ((M.bind (f old) (putValue (restOf Q reserved t dev) k) h1).exec eq σ1).1 ∧
        ((write (restOf Q reserved t dev) k (.update f) h).exec eq σ).2.2 = ((M.bind (f old) (putValue (restOf Q reserved t dev) k) h1).exec eq σ1).2.2 := by
      unfold write
      constructor
      · conv => lhs; unfold M.bind
        rw [Prg.exec_bind, r1, r2]
        rfl
      · conv => lhs; unfold M.bind
        rw [Prg.exec_bind, r1, r2]
        rfl
    rw [e1.1, e1.2]
    unfold M.bind
    rw [Prg.exec_bind, f1, f2]
    simp only [hput, Prg.exec, and_self]

/-- **An assignment to a property updates nothing** (props.rest.readonly). On the machine, in every state, an event handler that assigns a property of the object leaves every source of the program, so also the variable that a `bind:` directive
  binds, with its value, every derived with its status, and every effect with its status and its place in the schedule. (The memory cell is not a source of a program.) -/
theorem assign_updates_nothing (g : Graph (SV P)) (Q : PropsObj P) (reserved : List String) (t : Target) (dev : Bool) (k : PKey) (v : XJ P) {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h) :
    (∀ s, s ≠ cell → (topRun g (top (write (restOf Q reserved t dev) k (.assign v))) st).src.val s = st.src.val s) ∧
    (∀ j, ¬ DependsOn st.ds (.src cell) j → (topRun g (top (write (restOf Q reserved t dev) k (.assign v))) st).ds.status j = st.ds.status j) ∧
    (∀ e, ¬ EffDependsOn st (.src cell) e → (topRun g (top (write (restOf Q reserved t dev) k (.assign v))) st).effStatus e = st.effStatus e ∧
      (e ∈ (topRun g (top (write (restOf Q reserved t dev) k (.assign v))) st).sched ↔ e ∈ st.sched)) :=
  Pkg06Props06.no_set_machine _ hm (by rw [(assign_throws Q reserved t dev k v _).2]; rfl)

/-! ### Assignments to the binding -/

/-- **An assignment to the binding changes only the variable** (props.rest.reassign). It completes, performs no operation on a source, and leaves the memory as it was except for the slot of the variable `b`: every other object, every
  state proxy, and every source of the program, so all that the props object reads, are unchanged. -/
theorem assignVar_only (b : Nat) (v : Val P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    ∃ os, (assignVar b v h).exec eq σ = (.ok () { h with objs := os }, [], σ) ∧ os.length = h.objs.length ∧ ∀ i, i ≠ b → os[i]? = h.objs[i]? :=
  ⟨lset h.objs b (slotOf v), rfl, lset_length _ _ _, fun _ hi => lset_getElem?_ne _ _ _ _ hi⟩

theorem slotVal_slotOf (v : Val P) : slotVal (some (slotOf v)) = v := by
  cases v <;> simp [slotVal, slotOf, propOf]

/-- **The next read of the variable gives the assigned value** (props.rest.reassign), and before every assignment it gives the object that the declaration created. -/
theorem assigned_read (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    (∃ b h', To eq declareVar σ h b σ h' ∧ b < h'.objs.length ∧ To eq (readVar b) σ h' .rest σ h') ∧
    ∀ b v, b < h.objs.length → ∃ h', To eq (assignVar b v) σ h () σ h' ∧ To eq (readVar b) σ h' v σ h' := by
  refine ⟨⟨h.objs.length, { h with objs := h.objs ++ [.ord false [] 0] }, ⟨rfl, rfl⟩, by simp, ?_, rfl⟩, fun b v hb => ⟨_, ⟨rfl, rfl⟩, ?_, rfl⟩⟩
  · simp [readVar, Prg.exec, slotVal, propOf]
  · simp only [readVar, Prg.exec]
    rw [lset_self _ _ _ _ (List.getElem?_eq_getElem hb), slotVal_slotOf]

/-- **An assignment to the binding is not reactive** (props.rest.reassign). On the machine, in every state, an event handler that assigns the variable leaves every source of the program with its value, every derived with its status, and
  every effect, also one that reads the variable or evaluates a template expression that reads it, with its status and its place in the schedule. -/
theorem reassign_updates_nothing (g : Graph (SV P)) (b : Nat) (v : Val P) {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h) :
    (∀ s, s ≠ cell → (topRun g (top (assignVar b v)) st).src.val s = st.src.val s) ∧
    (∀ j, ¬ DependsOn st.ds (.src cell) j → (topRun g (top (assignVar b v)) st).ds.status j = st.ds.status j) ∧
    (∀ e, ¬ EffDependsOn st (.src cell) e → (topRun g (top (assignVar b v)) st).effStatus e = st.effStatus e ∧
      (e ∈ (topRun g (top (assignVar b v)) st).sched ↔ e ∈ st.sched)) :=
  Pkg06Props06.no_set_machine _ hm rfl

/-- **No effect runs in the flush after it** (props.rest.reassign): when nothing was scheduled before the assignment, the flush ends at once, and the events of the machine, the runs of effects among them, are those before the
  assignment. -/
theorem reassign_flush (g : Graph (SV P)) (b : Nat) (v : Val P) {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h) (hc : ∀ e, ¬ EffDependsOn st (.src cell) e) (hs : st.sched = []) (n : Nat) :
    ∃ st', flush g n (topRun g (top (assignVar b v)) st) = .ok st' ∧ st'.ev = st.ev := by
  have h1 : (topRun g (top (assignVar b v)) st).sched = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro e he
    have := ((reassign_updates_nothing g b v hm).2.2 e (hc e)).2.mp he
    rw [hs] at this; cases this
  have h2 : (topRun g (top (assignVar b v)) st).ev = st.ev := by
    rw [top_acts _ st h hm]
    exact (set_life g st cell _).2.2.2.2.2.2.1
  unfold flush
  cases n <;> simp [flushLoop, h1, h2]

/-- **A read of the variable is not a dependency** (props.rest.reassign): an effect that reads the variable `b` at the start of its function has the dependencies that the rest of the function gives it with the value that the variable has. -/
theorem variable_no_dependency (g : Graph (SV P)) (hv : g.variant = .spec) (e e' : Nat) (k : RK) (b : Nat) (rest : Val P → M P Unit) {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h)
    (hge : g.eff e = react k (M.bind (readVar b) rest)) (hge' : g.eff e' = react k (rest (slotVal h.objs[b]?))) :
    sigs ((runEff g e st).effDeps e) = sigs ((runEff g e' st).effDeps e') := by
  rw [react_run_deps g hv e k _ hge st h hm, react_run_deps g hv e' k _ hge' st h hm]
  rfl

theorem of_mem_addSigs : ∀ (acc l : List Sig) (x : Sig), x ∈ addSigs acc l → x ∈ acc ∨ x ∈ l
  | _, [], _, h => .inl h
  | acc, s :: l, x, h => by
    unfold addSigs at h
    rcases of_mem_addSigs _ l x h with h | h
    · split at h
      · exact .inl h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp h)))
    · exact .inr (List.mem_cons_of_mem _ h)

/-- **A reaction that read the variable is not updated by an assignment to it** (props.rest.reassign). Let an effect, or the reaction of a template expression, read the variable `b` and then do anything with its value, and let its last run be the one from a
  state `st0`. In every state `st` in which it still has the dependencies of that run, an assignment of any value to `b` leaves its status and its place in the schedule. The only condition is that what the function reads after the variable does not include
  the memory cell of the model, which is not a source of a program: so no hypothesis says that the variable is not a dependency. -/
theorem reader_not_updated (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat) (k : RK) (b : Nat) (rest : Val P → M P Unit) (hge : g.eff e = react k (M.bind (readVar b) rest)) {st0 : St (SV P)} {h0 : H P}
    (hm0 : st0.src.val cell = .mem h0) (hcell : cell ∉ reads g.srcEquals (rest (slotVal h0.objs[b]?)) st0.src.val (startRun k h0)) {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h)
    (hdeps : sigs (st.effDeps e) = sigs ((runEff g e st0).effDeps e)) (v : Val P) :
    (topRun g (top (assignVar b v)) st).effStatus e = st.effStatus e ∧ (e ∈ (topRun g (top (assignVar b v)) st).sched ↔ e ∈ st.sched) := by
  refine (reassign_updates_nothing g b v hm).2.2 e ?_
  rintro ⟨d, hd, hs⟩
  have hin : d.sig ∈ sigs ((runEff g e st0).effDeps e) := by rw [← hdeps]; exact List.mem_map_of_mem hd
  rw [react_run_deps g hv e k _ hge st0 h0 hm0] at hin
  rcases of_mem_addSigs _ _ _ hin with hin | hin
  · cases hin
  · obtain ⟨s, h1, h2⟩ := List.mem_map.mp hin
    rcases hs with hs | ⟨j, hs, _⟩
    · rw [hs] at h2; cases h2; exact hcell h1
    · rw [hs] at h2; cases h2

end SvelteReactivity.Pkg06Props07
