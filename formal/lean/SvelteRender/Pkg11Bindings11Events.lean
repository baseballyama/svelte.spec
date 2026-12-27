/-
  Annex D.6 (SvelteRender), work package 11-bindings-11: the calls of [[Set]] after an event (bind.runtime.set-untracked), the handler of an event attribute on the same
  element (bind.runtime.handler-order-direct), and the check of the development mode (bind.dev.non-reactive).
-/
import SvelteRender.Pkg11Bindings11Reqs

namespace SvelteRender.Pkg11Bindings11

open SvelteReactivity (Sig Dep fset)
open SvelteReactivity.Values
open SvelteReactivity.Pkg05DerivedEffects02

set_option linter.unusedSectionVars false

variable {P : Type} [DecidableEq P] {S : Sys P}

/-! ## Outside of any reaction -/

/-- The page `g` as it is inside the reaction `m` with the run record `r`. -/
def G.within (g : G P) (m : Mode) (r : Run P) : G P := { g with active := m, run := r }

theorem callLis_within (call : Call P → G P → G P × Cmp P) (e : Nat) (l : Lis) (g : G P) (m : Mode) (r : Run P) :
    callLis S call e l (g.within m r) = (callLis S call e l g).within m r := by
  unfold callLis
  split
  · split <;> rfl
  · split <;> rfl

/-- bind.runtime.set-untracked: an event dispatched while something runs, the function of an effect, of a block effect or of a derived (`m`) that has made some reads (`r`), has
  the same effect as outside of any reaction, with the same completion; so what a setter called for it does does not depend on what is running, and is allowed
  whenever it is allowed there. -/
theorem fire_within (n : Nat) (e : Nat) (t : String) (g : G P) (m : Mode) (r : Run P) :
    callN S n (.fire e t) (g.within m r) = (((callN S n (.fire e t) g).1).within m r, (callN S n (.fire e t) g).2) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [callN]
    rw [show (g.within m r).listeners e t = g.listeners e t from rfl]
    congr 1
    generalize g.listeners e t = ls
    induction ls generalizing g with
    | nil => rfl
    | cons l ls ih => rw [List.foldl_cons, List.foldl_cons, callLis_within, ih]

/-- bind.runtime.set-untracked: whatever runs when an event is dispatched, every `$effect.tracking()` that is evaluated during the dispatch, in a setter of a binding or in a
  handler, is false, and the dispatch adds no read to the record of what runs. -/
theorem fire_untracked (n : Nat) (e : Nat) (t : String) (g : G P) :
    (callN S n (.fire e t) g).1.run = g.run ∧ (callN S n (.fire e t) g).1.active = g.active ∧
      ∃ l, (callN S n (.fire e t) g).1.log = g.log ++ l ∧ ∀ b, .tracking b ∈ l → b = false := by
  obtain ⟨h1, l, h2, h3⟩ := (callN_ok (S := S) n).fire e t g
  exact ⟨h1, h2.active, l, h2.log, h3⟩

/-- The signals that the listeners read are not dependencies: the reads that an effect has recorded after a program that dispatches an event and goes on with `k` are
  those of `k` from there. (bind.runtime.set-untracked) -/
theorem fire_reads (n : Nat) (e : Nat) (t : String) (k : Cmd P) (g : G P) :
    ∃ g', g'.run = g.run ∧ exec S (callN S n) (.fire e t k) g = exec S (callN S n) k g' :=
  ⟨(callN S n (.fire e t) g).1, (fire_untracked n e t g).1, rfl⟩

/-- An effect of the program that only dispatches events, whatever their listeners read and write, has no dependency, and no later flush runs it again.
  (bind.runtime.set-untracked) -/
theorem fire_effect (n : Nat) {i : Nat} {b : Bool} {fs : List (Nat × String)} {v : JV P}
    (hi : S.effs[i]? = some (b, fs.foldr (fun x k => .fire x.1 x.2 k) (.ret v))) (g : G P) :
    (runE S (callN S n) (.prog i) g).1.deps (.prog i) = [] ∧
      ∀ g', g'.ran (.prog i) = true → g'.deps (.prog i) = [] → visit S (callN S n) g' (.prog i) = g' := by
  constructor
  · simp only [runE, body, hi, eset, ite_true]
    have key : ∀ (fs : List (Nat × String)) (g : G P), g.run.acc = [] → (exec S (callN S n) (fs.foldr (fun x k => .fire x.1 x.2 k) (.ret v)) g).1.run.acc = [] := by
      intro fs
      induction fs with
      | nil => intro g h; exact h
      | cons x fs ih =>
        intro g h
        show (exec S (callN S n) _ (callN S n (.fire x.1 x.2) g).1).1.run.acc = []
        exact ih _ (by rw [(fire_untracked n x.1 x.2 g).1]; exact h)
    exact key fs _ rfl
  · intro g' h1 h2
    exact visit_idle _ h1 (by rw [h2]; simp)

/-! ## The assignment of a binding -/

/-- What a listener does for the binding of a state variable `x`, in any reaction (`g.active`): [[Set]] is called with what it reads from the element, no exception is thrown, and `x`
  holds that value (as CreateStateProxy gives it), or keeps a value that StrictEquals does not distinguish from it. (bind.runtime.set-untracked, bind.runtime.handler-order-direct) -/
theorem listener_assigns (call : Call P → G P → G P × Cmp P) {e i j : Nat} {b : Bind P} (hb : S.bindAt e i = some b) (ht : b.target = .expr (.var j)) (g : G P) :
    let v := b.kind.read S e g
    let w := (proxify v g.st {}).2.1
    (callLis S call e (.bind i) g).log = g.log ++ [.set e i v] ∧
      ((callLis S call e (.bind i) g).st.d.sval j = w ∨ jsEq S.N.toPrimOracle w ((callLis S call e (.bind i) g).st.d.sval j) = true) := by
  have hr : b.kind.read S e { g with active := .none, run := {} } = b.kind.read S e g := by
    cases b with
    | mk k _ _ => cases k <;> rfl
  have h1 : callLis S call e (.bind i) g = (outside (fun g => bSet S call e i b (b.kind.read S e g) g) g).1 := by
    unfold callLis; simp only [hb]
  have h2 : ∀ (v : JV P) (g : G P), g.active = .none → g.run = {} →
      (bSet S call e i b v g).1.log = g.log ++ [.set e i v] ∧
      (bSet S call e i b v g).1.st = writeSrc S.N .none j (proxify v g.st {}).2.1 (proxify v g.st {}).1 := by
    intro v g ha hr
    obtain ⟨st, active, run⟩ := g
    simp only at ha hr
    subst ha hr
    unfold bSet Sys.setC
    rw [ht]
    exact ⟨rfl, rfl⟩
  intro v w
  obtain ⟨h3, h4⟩ := h2 (b.kind.read S e { g with active := .none, run := {} }) { g with active := .none, run := {} } rfl rfl
  rw [hr] at h3 h4
  have h5 : (callLis S call e (.bind i) g).log = g.log ++ [.set e i v] := by
    rw [h1]; show (bSet S call e i b (b.kind.read S e { g with active := .none, run := {} }) { g with active := .none, run := {} }).1.log = _
    rw [hr]; exact h3
  have h6 : (callLis S call e (.bind i) g).st = writeSrc S.N .none j w (proxify v g.st {}).1 := by
    rw [h1]; show (bSet S call e i b (b.kind.read S e { g with active := .none, run := {} }) { g with active := .none, run := {} }).1.st = _
    rw [hr]; exact h4
  refine ⟨h5, ?_⟩
  rw [h6]
  show (SvelteReactivity.XM.setS (store S.N) j w _).sval j = w ∨ jsEq _ w ((SvelteReactivity.XM.setS (store S.N) j w _).sval j) = true
  unfold SvelteReactivity.XM.setS
  split
  · rename_i h
    right
    simpa [store, SvelteReactivity.XM.XGraph.srcEquals] using h
  · left; simp [fset]

/-! ## Handlers -/

theorem filterMap_split {t : String} : ∀ (l : List (String × Lis)), (∀ a t' h b, l = a ++ (t', .on h) :: b → ∀ t'' i, (t'', Lis.bind i) ∉ b) →
    ∃ (bs hs : List Nat), l.filterMap (fun x => if x.1 = t then some x.2 else none) = bs.map Lis.bind ++ hs.map Lis.on
  | [], _ => ⟨[], [], rfl⟩
  | (t', .bind i) :: l, h => by
    obtain ⟨bs, hs, h1⟩ := filterMap_split (t := t) l fun a t'' k b he => h ((t', .bind i) :: a) t'' k b (by rw [he]; rfl)
    by_cases ht : t' = t
    · exact ⟨i :: bs, hs, by simp [ht, h1]⟩
    · exact ⟨bs, hs, by simp [ht, h1]⟩
  | (t', .on k) :: l, h => by
    have hn := h [] t' k l rfl
    have : ∀ l : List (String × Lis), (∀ t'' i, (t'', Lis.bind i) ∉ l) → ∃ hs : List Nat, l.filterMap (fun x => if x.1 = t then some x.2 else none) = hs.map Lis.on := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons x l ih =>
        intro hl
        obtain ⟨hs, h1⟩ := ih fun t'' i hm => hl t'' i (List.mem_cons_of_mem _ hm)
        obtain ⟨t1, y⟩ := x
        cases y with
        | bind i => exact absurd List.mem_cons_self (hl t1 i)
        | on k' =>
          by_cases ht : t1 = t
          · exact ⟨k' :: hs, by simp [ht, h1]⟩
          · exact ⟨hs, by simp [ht, h1]⟩
    obtain ⟨hs, h1⟩ := this l hn
    by_cases ht : t' = t
    · exact ⟨[], k :: hs, by simp [ht, h1]⟩
    · exact ⟨[], hs, by simp [ht, h1]⟩

theorem listeners_sublist (t : String) : ∀ l : List (String × Lis),
    ((l.filterMap (fun x => if x.1 = t then some x.2 else none)).filterMap (fun x => match x with | .bind i => some i | .on _ => none)).Sublist (bindsOf l)
  | [] => List.Sublist.refl _
  | (t', y) :: l => by
    have ih := listeners_sublist t l
    unfold bindsOf at ih ⊢
    cases y with
    | on k => by_cases ht : t' = t <;> simpa [ht] using ih
    | bind i =>
      by_cases ht : t' = t
      · simpa [ht] using ih
      · simpa [ht] using ih.trans (List.sublist_cons_self _ _)

/-- bind.runtime.handler-order-direct: on every page, whatever the order of the items in the start tag and whatever waited for the script, the listeners of an element for the type
  of an event are those of bindings, then those of event attributes; and if there is one of an event attribute, every binding of the element that listens to
  this type is among the former. So the dispatch runs all of these bindings, and the handlers from the state that they left. -/
theorem handler_order (n : Nat) (ops : List (Op P)) (e : Nat) (t : String) :
    ∃ (bs hs : List Nat), (run S n ops).listeners e t = bs.map .bind ++ hs.map .on ∧
      (hs ≠ [] → ∀ i b, S.bindAt e i = some b → b.kind.event = some t → i ∈ bs) ∧
      ∀ m, (callN S (m + 1) (.fire e t) (run S n ops)).1 =
        (hs.map Lis.on).foldl (fun g l => callLis S (callN S m) e l g) ((bs.map Lis.bind).foldl (fun g l => callLis S (callN S m) e l g) (run S n ops)) := by
  have h := run_inv S n ops
  obtain ⟨bs, hs, h1⟩ := filterMap_split (t := t) ((run S n ops).lis e) (h.lisOrd e)
  refine ⟨bs, hs, h1, fun hne i b hb ht => ?_, fun m => ?_⟩
  · obtain ⟨k, hs, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hm : (t, Lis.on k) ∈ (run S n ops).lis e := mem_listeners.1 (by rw [show (run S n ops).listeners e t = _ from h1]; simp)
    obtain ⟨el, he, hi, _⟩ := mem_binds hb
    have hs : Ev.setup e i ∈ (run S n ops).log :=
      h.lisOn e t k hm (.bind e i) (by simp only [Sys.before, he, Option.map_some, Option.getD_some]; exact List.mem_map_of_mem hi)
    have := mem_listeners.2 (h.lisHas e i b t hs hb ht)
    rw [show (run S n ops).listeners e t = _ from h1, List.mem_append] at this
    rcases this with h2 | h2
    · obtain ⟨_, h3, h4⟩ := List.mem_map.1 h2; cases h4; exact h3
    · obtain ⟨_, _, h4⟩ := List.mem_map.1 h2; cases h4
  · show ((run S n ops).listeners e t).foldl _ _ = _
    rw [show (run S n ops).listeners e t = _ from h1, List.foldl_append]

/-- bind.runtime.handler-order-direct for one binding of a state variable `x` and any event attributes, of any type of event: when the handlers run, the call of [[Set]] is in the log, and
  `x` holds the value that the binding read from the element (or one that StrictEquals does not distinguish from it). -/
theorem handler_sees (n : Nat) (ops : List (Op P)) {e i j : Nat} {b : Bind P} {t : String} (hb : S.bindAt e i = some b) (ht : b.target = .expr (.var j))
    (hev : b.kind.event = some t) (hone : ∀ i' b', S.bindAt e i' = some b' → b'.kind.event = some t → i' = i)
    {k : Nat} (hk : (t, .on k) ∈ (run S n ops).lis e) (m : Nat) :
    ∃ (g1 : G P) (hs : List Nat), hs ≠ [] ∧ (callN S (m + 1) (.fire e t) (run S n ops)).1 = (hs.map Lis.on).foldl (fun g l => callLis S (callN S m) e l g) g1 ∧
      let v := b.kind.read S e (run S n ops)
      let w := (proxify v (run S n ops).st {}).2.1
      g1.log = (run S n ops).log ++ [.set e i v] ∧ (g1.st.d.sval j = w ∨ jsEq S.N.toPrimOracle w (g1.st.d.sval j) = true) := by
  have h := run_inv S n ops
  obtain ⟨bs, hs, h1, h2, h3⟩ := handler_order (S := S) n ops e t
  have hne : hs ≠ [] := by
    rintro rfl
    have := mem_listeners.2 hk
    rw [h1] at this
    simp at this
  have hi := h2 hne i b hb hev
  -- a binding is set up once, so it is in the list once
  have hall : ∀ x ∈ bs, x = i := by
    intro x hx
    have hm : (t, Lis.bind x) ∈ (run S n ops).lis e := mem_listeners.1 (by rw [h1]; exact List.mem_append_left _ (List.mem_map_of_mem hx))
    obtain ⟨b', hb', hev'⟩ := h.lisKind e t x hm
    exact hone x b' hb' hev'
  have hnd : bs.Nodup := by
    have h4 := listeners_sublist t ((run S n ops).lis e)
    rw [show ((run S n ops).lis e).filterMap (fun x => if x.1 = t then some x.2 else none) = _ from h1, List.filterMap_append, List.filterMap_map] at h4
    have h5 := ((List.sublist_append_left _ _).trans h4).nodup (h.lisNodup e)
    simpa [Function.comp_def] using h5
  have hbs : bs = [i] := by
    cases bs with
    | nil => cases hi
    | cons a bs =>
      have ha := hall a List.mem_cons_self
      cases bs with
      | nil => rw [ha]
      | cons c bs =>
        have hc := hall c (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [List.nodup_cons] at hnd
        exact absurd (by rw [ha, hc]; exact List.mem_cons_self) hnd.1
  subst hbs
  exact ⟨_, hs, hne, h3 m, listener_assigns (S := S) _ hb ht _⟩

/-! ## CheckBindingReactivity -/

/-- bind.dev.non-reactive, for which directives the check is made: in development mode and runes mode, not ignored, for an assignment to a member expression whose innermost object
  is no store subscription; for `bind:this` on an element, only inside an if, each, await or key block. -/
theorem checked_iff (el : Elem P) (b : Bind P) : S.checked el b = true ↔
    S.dev = true ∧ S.runes = true ∧ b.ignored = false ∧ (∃ o k, b.target = .expr (.mem o k) ∧ (Expr.mem o k).storeRoot = false) ∧
      (b.kind = .this → el.comp = true ∨ ∃ x ∈ el.path, x = .ifB ∨ x = .eachB ∨ x = .awaitB ∨ x = .keyB) := by
  have h1 : ∀ x : Enc, x.isBlock = true ↔ (x = .ifB ∨ x = .eachB ∨ x = .awaitB ∨ x = .keyB) := by intro x; cases x <;> simp [Enc.isBlock]
  have h2 : b.target.member = true ↔ ∃ o k, b.target = .expr (.mem o k) ∧ (Expr.mem o k).storeRoot = false := by
    unfold Target.member
    split
    · rename_i o k h
      rw [h]
      constructor
      · intro h; exact ⟨o, k, rfl, by simpa using h⟩
      · rintro ⟨o', k', h, h'⟩; cases h; simpa using h'
    · rename_i h
      constructor
      · intro h; cases h
      · rintro ⟨o, k, h', _⟩; exact absurd h' (h o k)
  unfold Sys.checked
  rw [Bool.and_eq_true, h2]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, List.any_eq_true, h1, ne_eq]
  constructor
  · rintro ⟨⟨⟨⟨a, b'⟩, c⟩, d⟩, f⟩
    refine ⟨a, b', c, f, fun hk => ?_⟩
    rcases d with (d | d) | d
    · exact absurd hk d
    · exact .inl d
    · exact .inr d
  · rintro ⟨a, b', c, f, d⟩
    refine ⟨⟨⟨⟨a, b'⟩, c⟩, ?_⟩, f⟩
    by_cases hk : b.kind = .this
    · rcases d hk with d | d
      · exact .inl (.inr d)
      · exact .inr d
    · exact .inl (.inl hk)

/-- bind.dev.non-reactive: on every page, the warning is emitted only for a directive for which the check is made, and at most once for it. -/
theorem warn_once (n : Nat) (ops : List (Op P)) {e i : Nat} {pre post : List (Ev P)} (h : (run S n ops).log = pre ++ .warn e i :: post) :
    (∃ el b, S.els[e]? = some el ∧ el.bindAt i = some b ∧ S.checked el b = true) ∧ .warn e i ∉ pre ∧ .warn e i ∉ post := by
  have ho : Ord S (pre ++ .warn e i :: post) := h ▸ (run_inv S n ops).ord
  obtain ⟨h1, h2⟩ := ho pre _ post rfl
  refine ⟨h2, h1, fun hm => ?_⟩
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  exact (ho (pre ++ .warn e i :: a) (.warn e i) b (by simp)).1 (by simp)

/-- The check of a directive is made: if the instantiation has not failed, its effect exists as soon as the steps that the expression reads have completed. (bind.dev.non-reactive) -/
theorem check_made (n : Nat) (ops : List (Op P)) {e i : Nat} (ht : .check e i ∈ S.plan) (hd : (run S n ops).dead = false)
    (hn : S.need (.check e i) ≤ (run S n ops).done) : .check e i ∈ (run S n ops).effs := by
  have h := run_inv S n ops
  rcases h.all hd _ ht with h1 | h1
  · rw [List.append_nil] at h1
    exact absurd hn (Nat.not_le_of_lt (h.waits _ h1))
  · exact h1

theorem fr_warn {g g' : G P} {l : List (Ev P)} (h : Fr g g' l) {e i : Nat} : .warn e i ∈ g'.log ↔ .warn e i ∈ g.log := by
  rw [h.log, List.mem_append]
  exact ⟨fun h1 => h1.elim id fun h2 => (h.inner _ h2).elim, .inl⟩

/-- bind.dev.non-reactive, what a run of the check does for `o[k]`, when `o` and `k` evaluate to `obj` and `key` and the read of `obj[key]` does not throw: a warning is added exactly if
  none was emitted for the directive before, `o` reads no store value indirectly, and the read has no dependency; and the dependencies that the check itself
  records are those of `o` and `k`, not those of the read. (sec-checkbindingreactivity) -/
theorem check_warns (n : Nat) {e i : Nat} {o k : Expr P} {g : G P} (hw : .warn e i ∉ g.log) (hw2 : (e, i) ∉ g.warned) {obj key v : JV P} {g1 g2 g3 : G P}
    (ho : exec S (callN S n) (o.get S.K S.ix) g = (g1, .ok obj)) (hk : exec S (callN S n) (k.get S.K S.ix) g1 = (g2, .ok key))
    (hd : doAct S (callN S n) (.prop obj (S.K key)) { g2 with run := {} } = (g3, .ok v)) :
    (.warn e i ∈ (checkBody S (callN S n) e i o k g).1.log ↔ o.viaStore = false ∧ g3.run.acc = []) ∧
      (checkBody S (callN S n) e i o k g).1.run = g2.run := by
  obtain ⟨_, f1⟩ := exec_fr (S := S) (callN_ok n) (o.get S.K S.ix) g
  obtain ⟨_, f2⟩ := exec_fr (S := S) (callN_ok n) (k.get S.K S.ix) g1
  obtain ⟨_, f3⟩ := doAct_fr (S := S) (callN_ok n) (.prop obj (S.K key)) { g2 with run := {} }
  rw [ho] at f1; rw [hk] at f2; rw [hd] at f3
  have w2 : .warn e i ∉ g2.log := fun h => hw ((fr_warn f1).1 ((fr_warn f2).1 h))
  have w3 : .warn e i ∉ g3.log := fun h => w2 ((fr_warn f3).1 h)
  unfold checkBody
  rw [ite_eq_right hw2]
  simp only [ho, hk]
  by_cases hs : o.viaStore = true
  · simp [hs, w2]
  · simp only [hs, hd]
    cases ha : g3.run.acc with
    | nil => simp [G.note]
    | cons x l => simp [w3]

/-- A property of an ordinary object is no dependency: the check warns for it. (bind.dev.non-reactive, Annex E) -/
theorem read_plain (call : Call P → G P → G P × Cmp P) {a : Nat} {key : String} {g : G P} {ps : List (String × JV P)} (ha : S.acc a key = none)
    (h : g.st.heap[a]? = some (.plain ps)) : doAct S call (.prop (.obj a) key) { g with run := {} } = ({ g with run := {} }, .ok ((ps.lookup key).getD .undef)) := by
  simp [doAct, ha, prim, step, h]

/-- A property of a state proxy is one, in an effect: the check does not warn for it. (bind.dev.non-reactive, Annex E) -/
theorem read_proxy (call : Call P → G P → G P × Cmp P) {a ver s : Nat} {keys : List String} {key : String} {g : G P} (ha : S.acc a key = none)
    (h : g.st.heap[a]? = some (.proxy ver keys)) (hk : propSrc ver keys key = some s) (hm : g.active = .effect) :
    ∃ g', doAct S call (.prop (.obj a) key) { g with run := {} } = (g', .ok (g.st.d.sval s)) ∧ g'.run.acc.map (·.sig) = [.src s] := by
  refine ⟨_, by simp only [doAct, ha, Option.isSome_none, Bool.false_eq_true, ite_false, prim, step, h, hk, readSig]; rfl, ?_⟩
  simp [note, hm, Run.owns, SvelteReactivity.XM.recordX, SvelteReactivity.lookup]

/-- The check is made when the binding is set up: if the instantiation has not failed, the task of a checked directive runs CheckBindingReactivity at once, in an effect with a run record of
  its own; what the check logs is in the log, and the reads that it recorded are the dependencies of the effect. `check_warns` says what the check does. (bind.dev.non-reactive) -/
theorem check_first (n : Nat) {e i : Nat} {kd : Kind} {ig : Bool} {o k : Expr P} {g : G P} (hb : S.bindAt e i = some ⟨kd, .expr (.mem o k), ig⟩) (hd : g.dead = false) :
    let q := checkBody S (callN S n) e i o k { g with effs := g.effs ++ [.check e i], active := .effect, run := {} }
    (runTask S (callN S n) (.check e i) g).log = q.1.log ∧ (runTask S (callN S n) (.check e i) g).ran (.check e i) = true ∧
      (runTask S (callN S n) (.check e i) g).deps (.check e i) = q.1.run.acc := by
  intro q
  have key : runTask S (callN S n) (.check e i) g = newEffect S (callN S n) (.check e i) g := by unfold runTask; rw [ite_eq_right (by simp [hd])]
  rw [key]
  unfold newEffect runE
  simp only [body, hb]
  split <;> exact ⟨rfl, by simp [eset], by simp only [eset, ite_true]; rfl⟩

/-- [[Get]] of a binding to a state variable gives the value that the variable has then, in any reaction; so after a step of the script it is the one that the code of the step left.
  (bind.runtime.after-blockers) -/
theorem get_var (call : Call P → G P → G P × Cmp P) {e i j : Nat} {b : Bind P} (ht : b.target = .expr (.var j)) (g : G P) :
    (bGet S call e i b g).2 = .ok (g.st.d.sval j) := by
  unfold bGet Sys.getC
  rw [ht]
  rfl

/-- The check happens again when a signal that `o` or `k` read has changed: the visit of its effect runs it, and its dependencies are then the reads that `check_warns` speaks of.
  (sec-checkbindingreactivity) -/
theorem check_again (n : Nat) {e i : Nat} {kd : Kind} {ig : Bool} {o k : Expr P} {g : G P} (hb : S.bindAt e i = some ⟨kd, .expr (.mem o k), ig⟩)
    (hr : g.ran (.check e i) = true) {st : St P} (hc : checkDeps (upd S.graph) (g.deps (.check e i)) g.st = (true, st)) :
    (visit S (callN S n) g (.check e i)).log = (checkBody S (callN S n) e i o k { g with st := st, active := .effect, run := {} }).1.log ∧
      (visit S (callN S n) g (.check e i)).deps (.check e i) = (checkBody S (callN S n) e i o k { g with st := st, active := .effect, run := {} }).1.run.acc := by
  unfold visit
  simp only [hr, ite_true, hc]
  simp only [runE, body, hb, eset, ite_true]
  exact ⟨rfl, rfl⟩

end SvelteRender.Pkg11Bindings11
