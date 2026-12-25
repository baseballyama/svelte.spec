/-
  Annex D.6 (SvelteRender), work package 12-events-02: which function a handler call calls.

  `handler_this`, `delegate_this` and `spread_this` (`Pkg12Events02Reqs.lean`) say what a function of user
  code receives. The theorems here relate the function itself to the operations that made the page:

  * `attribute_value` (event.handler.this-and-arguments): it is the value of the handler expression that
    the attribute was attached with;
  * `spread_value` (event.spread.this-and-arguments): it is the value that the key of the merged object
    has at the dispatch, which is the one that the last ApplySpreadEventHandler gave it (`merged_last`);
  * `delegate_value` (event.delegate.this): the same for a delegated handler.

  `managed_later_done` completes `managed_later` (event.delegate.managed-boundary): the listener before it
  has run every delegated handler that it had to run.
-/
import SvelteRender.Pkg12Events02Reqs

namespace SvelteRender.Pkg12Events02

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01

variable {U : Type}

/-- The value of a handler expression at the dispatch (sec-createhandlerfunction). -/
def exprValue (F : Fns U) : HExpr U → Val U
  | .func u => .fn u
  | .expr e => F.read e

/-- What the function `h.fn` of a handler is, by its source: the handler function made from the
    expression with which one of the operations `P` attached the attribute (sec-attacheventattribute). -/
def AttrFn (P : POp U → Prop) (h : H U) : Prop := match h.src with
  | .attr x n => ∃ e, P (.attr x n e) ∧ h.fn = createHandlerFunction e
  | .special x n => ∃ e, P (.special x n e) ∧ h.fn = createHandlerFunction e
  | .spread _ _ | .user => True

/-- The managed listener of a key of a merged object reads its current value
    (sec-applyspreadeventhandler step 5). -/
def LisFn (P : POp U → Prop) : Lis (H U) → Prop
  | .managed _ _ h => AttrFn P h ∧ ∀ x k, h.src = .spread x k → h.fn = .current x k
  | _ => True

/-- The delegated handler of a key of a merged object is its current value
    (sec-applyspreadeventhandler step 4). -/
def DelFn (P : POp U → Prop) (m : Nat → String → Val U) (h : H U) : Prop :=
  AttrFn P h ∧ ∀ x k, h.src = .spread x k → h.fn = .value (m x k)

/-- An element, which can have delegated handlers (sec-setdelegatedhandler). -/
def IsElement (d : Doc (H U)) (x : Nat) : Prop := 2 ≤ x ∧ x < d.size ∧ (d.nd x).host = none

/-- The invariant of a page made by operations that satisfy `P`: every handler has the function that its
    source gives (sec-attacheventattribute, sec-applyspreadeventhandler). -/
structure VInv (P : POp U → Prop) (D : Page U) : Prop where
  inv : PInv D
  lis : ∀ y, ∀ l ∈ D.ls y, LisFn P l.lis
  del : ∀ y, ∀ p ∈ (D.doc.nd y).dels, DelFn P D.merged p.2 ∧ IsElement D.doc y

variable {P : POp U → Prop}

theorem addRootsP_fn : ∀ (ts : List String) (ls : List (PLis U)), (∀ l ∈ ls, LisFn P l.lis) →
    ∀ l ∈ ts.foldl addRootP ls, LisFn P l.lis
  | [], _, h => h
  | t :: ts, ls, h => by
    refine addRootsP_fn ts _ (fun l hl => ?_)
    unfold addRootP at hl
    split at hl
    · exact h l hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact h l hl
      · simp only [List.mem_singleton] at hl; subst hl; trivial

theorem listenLs_fn {roots : List Nat} {ls : Nat → List (PLis U)} (ts : List String)
    (h : ∀ y, ∀ l ∈ ls y, LisFn P l.lis) : ∀ y, ∀ l ∈ listenLs roots ls ts y, LisFn P l.lis := by
  intro y
  unfold listenLs
  split
  · exact addRootsP_fn ts _ (h y)
  · exact h y

theorem VInv.regLs {D : Page U} (h : VInv P D) (t : String) :
    ∀ y, ∀ l ∈ (D.register t).ls y, LisFn P l.lis := by
  simp only [Page.register]
  split
  · exact h.lis
  · exact listenLs_fn [t] h.lis

theorem isElement_reg {d : Doc (H U)} {t : String} {y : Nat} (h : IsElement d y) :
    IsElement (d.register t) y := by
  obtain ⟨_, h2, _, _, _, h6, _⟩ := register_nd d t y
  unfold IsElement
  rw [h2, h6]; exact h

theorem VInv.register {D : Page U} (h : VInv P D) (t : String) : VInv P (D.register t) := by
  refine ⟨h.inv.register t, h.regLs t, fun y p hp => ?_⟩
  rw [show ((D.register t).doc.nd y).dels = (D.doc.nd y).dels from (register_nd D.doc t y).2.2.1] at hp
  exact ⟨(h.del y p hp).1, isElement_reg (h.del y p hp).2⟩

theorem mem_setDel' {W : Type} {dels : List (String × W)} {t : String} {h : Option W} {p : String × W}
    (hp : p ∈ setDel dels t h) : (p ∈ dels ∧ p.1 ≠ t) ∨ ∃ g, h = some g ∧ p = (t, g) := by
  unfold setDel at hp
  rcases List.mem_append.mp hp with hp | hp
  · cases h with
    | none => cases hp
    | some g => simp only [List.mem_singleton] at hp; exact .inr ⟨g, rfl, hp⟩
  · have := List.mem_filter.mp hp
    exact .inl ⟨this.1, by simpa using this.2⟩

/-- SetDelegatedHandler, when the merged objects have changed only for keys of `x` of the type `t`
    (sec-setdelegatedhandler step 1: the previous handler is replaced). -/
theorem VInv.setDelegated {D : Page U} {m : Nat → String → Val U} (h : VInv P D) (x : Nat) (t : String)
    (g : Option (H U)) (hg : ∀ k, g = some k → DelOK x t k ∧ DelFn P m k)
    (hm : ∀ y k, m y k ≠ D.merged y k → y = x ∧ (eventAttributeTarget k).type = t) :
    VInv P (({ D with merged := m } : Page U).setDelegated x t g) := by
  have h1 : PInv ({ D with merged := m } : Page U) := ⟨h.inv.doc, h.inv.sync, h.inv.lis, h.inv.del⟩
  -- an earlier delegated handler that is kept
  have keep : ∀ y, ∀ p ∈ (D.doc.nd y).dels, (y = x → p.1 ≠ t) → DelFn P m p.2 := by
    intro y p hp hne
    obtain ⟨⟨a, b⟩, _⟩ := h.del y p hp
    refine ⟨a, fun z k hs => ?_⟩
    rw [b z k hs]
    by_cases hz : m z k = D.merged z k
    · rw [hz]
    · obtain ⟨rfl, ht⟩ := hm z k hz
      have hd := h.inv.del y p hp
      simp only [DelOK, hs] at hd
      obtain ⟨rfl, ht', _⟩ := hd
      rw [ht'] at ht
      exact absurd ht (hne rfl)
  refine ⟨h1.setDelegated x t g (fun k hk => (hg k hk).1), ?_, ?_⟩
  · unfold Page.setDelegated
    split
    · exact h.regLs t
    · exact h.lis
  · unfold Page.setDelegated
    split
    · rename_i ho
      simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at ho
      intro y p hp
      let d1 := D.doc.upd x fun n => { n with dels := setDel n.dels t g }
      have hp' : p ∈ (d1.nd y).dels := by rw [← (register_nd d1 t y).2.2.1]; exact hp
      by_cases e : y = x
      · subst e
        have hel : IsElement d1 y := ⟨ho.1.1, ho.1.2, by simp only [d1, upd_self]; exact ho.2⟩
        refine ⟨?_, isElement_reg hel⟩
        simp only [d1, upd_self] at hp'
        rcases mem_setDel' hp' with ⟨a, b⟩ | ⟨k, rfl, rfl⟩
        · exact keep y p a (fun _ => b)
        · exact (hg k rfl).2
      · have hn : d1.nd y = D.doc.nd y := upd_other _ _ e
        rw [hn] at hp'
        refine ⟨keep y p hp' (fun k => absurd k e), isElement_reg (d := d1) ?_⟩
        obtain ⟨a, b, c⟩ := (h.del y p hp').2
        exact ⟨a, b, by rw [hn]; exact c⟩
    · rename_i ho
      intro y p hp
      refine ⟨keep y p hp (fun e => ?_), (h.del y p hp).2⟩
      subst e
      obtain ⟨a, b, c⟩ := (h.del y p hp).2
      exact absurd (by simp [Op.ok, a, b, c]) ho

/-- An operation that changes only the listeners of the node `x` (sec-addmanagedlistener). -/
theorem VInv.updListeners {D : Page U} (h : VInv P D) (x : Nat)
    (f : List (Lis (H U)) → List (Lis (H U))) (g : List (PLis U) → List (PLis U))
    (hi : PInv { D with doc := D.doc.upd x fun n => { n with listeners := f n.listeners }, ls := updLs D.ls x g })
    (hok : ∀ l ∈ g (D.ls x), LisFn P l.lis) :
    VInv P { D with doc := D.doc.upd x fun n => { n with listeners := f n.listeners }, ls := updLs D.ls x g } := by
  refine ⟨hi, fun y l hl => ?_, fun y p hp => ?_⟩
  · by_cases e : y = x
    · subst e; simp only [updLs, ite_true] at hl; exact hok l hl
    · simp only [updLs, e, ite_false] at hl; exact h.lis y l hl
  · have hn : ((D.doc.upd x fun n => { n with listeners := f n.listeners }).nd y).dels = (D.doc.nd y).dels ∧
        ((D.doc.upd x fun n => { n with listeners := f n.listeners }).nd y).host = (D.doc.nd y).host := by
      by_cases e : y = x
      · subst e; simp [upd_self]
      · simp [upd_other _ _ e]
    rw [hn.1] at hp
    obtain ⟨a, b, c, d⟩ := h.del y p hp
    exact ⟨a, b, c, by rw [hn.2]; exact d⟩

theorem VInv.addListener {D : Page U} (h : VInv P D) (m : Bool) (x : Nat) (t : String) (c : Bool)
    (p : Option Bool) (k : H U) (hk : LisOK x ⟨if m then .managed t c k else .native t c k, p⟩)
    (hf : LisFn P (if m then .managed t c k else .native t c k)) :
    VInv P (D.addListener m x t c p k) := by
  have hi := h.inv.addListener m x t c p k hk
  unfold Page.addListener at hi ⊢
  split
  · rename_i hx
    rw [ite_eq_left hx] at hi
    have hok : ∀ l ∈ D.ls x ++ [⟨if m then .managed t c k else .native t c k, p⟩], LisFn P l.lis := by
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact h.lis x l hl
      · simp only [List.mem_singleton] at hl; subst hl; exact hf
    cases m
    · exact h.updListeners x (fun ls => ls ++ [Lis.native t c k]) (fun ls => ls ++ [(⟨.native t c k, p⟩ : PLis U)]) hi hok
    · exact h.updListeners x (fun ls => ls ++ [Lis.managed t c k]) (fun ls => ls ++ [(⟨.managed t c k, p⟩ : PLis U)]) hi hok
  · exact h

theorem VInv.removeSpread {D : Page U} (h : VInv P D) (x : Nat) (key : String) :
    VInv P (D.removeSpread x key) := by
  have hi := h.inv.removeSpread x key
  unfold Page.removeSpread at hi ⊢
  split
  · rename_i hx
    rw [ite_eq_left hx] at hi
    exact h.updListeners x (·.filter (fun l => !isSpreadLis x key l))
      (·.filter (fun l => !isSpreadLis x key l.lis)) hi (fun l hl => h.lis x l (List.mem_filter.mp hl).1)
  · exact h

theorem VInv.attach {D : Page U} (h : VInv P D) (r : Bool) (x : Nat) (name : String) (e : HExpr U)
    (hP : P (if r then .attr x name e else .special x name e)) : VInv P (D.attach r x name e) := by
  unfold Page.attach
  split
  · exact h
  · simp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨hr, h1⟩, h2⟩ := hc
      subst hr
      refine h.setDelegated (m := D.merged) x _ _ (fun k hk => ?_) (fun _ _ k => absurd rfl k)
      cases hk
      exact ⟨⟨rfl, by rw [← h1], h2⟩, ⟨e, hP, rfl⟩, fun _ _ k => by cases k⟩
    · rename_i hc
      refine h.addListener true x _ _ _ _ ?_ ?_
      · cases r with
        | false => exact ⟨rfl, rfl, rfl⟩
        | true =>
          refine ⟨rfl, rfl, ?_, rfl⟩
          cases h1 : (eventAttributeTarget name).capture <;>
            cases h2 : isDelegatedEventType (eventAttributeTarget name).type <;> simp_all
      · cases r with
        | false => exact ⟨⟨e, hP, rfl⟩, fun _ _ k => by cases k⟩
        | true => exact ⟨⟨e, hP, rfl⟩, fun _ _ k => by cases k⟩

theorem VInv.applySpread {D : Page U} (h : VInv P D) (x : Nat) (key : String) (v : Val U) :
    VInv P (D.applySpread x key v) := by
  unfold Page.applySpread
  split
  · exact h
  · simp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      refine h.setDelegated x _ _ (fun k hk => ?_) (fun y k hk => ?_)
      · split at hk
        · cases hk
        · cases hk
          refine ⟨⟨rfl, by rw [← hc.1], hc.2⟩, trivial, fun z k hk => ?_⟩
          cases hk; simp
      · by_cases e : y = x ∧ k = key
        · obtain ⟨rfl, rfl⟩ := e; exact ⟨rfl, rfl⟩
        · simp [e] at hk
    · rename_i hc
      have h1 : VInv P { D with merged := fun y k => if y = x ∧ k = key then v else D.merged y k } := by
        refine ⟨⟨h.inv.doc, h.inv.sync, h.inv.lis, h.inv.del⟩, h.lis, fun y p hp => ?_⟩
        obtain ⟨⟨a, b⟩, c⟩ := h.del y p hp
        refine ⟨⟨a, fun z k hs => ?_⟩, c⟩
        rw [b z k hs]
        by_cases e : z = x ∧ k = key
        · obtain ⟨rfl, rfl⟩ := e
          have hd := h.inv.del y p hp
          simp only [DelOK, hs] at hd
          obtain ⟨_, h2, h3⟩ := hd
          rw [h2] at hc; simp [h3] at hc
        · simp [e]
      split
      · split
        · exact h1
        · exact h1.removeSpread x key
      · split
        · exact h1
        · refine h1.addListener true x _ _ _ _ ⟨rfl, rfl, ?_, rfl⟩ ⟨trivial, fun _ _ k => by cases k; rfl⟩
          cases h3 : (eventAttributeTarget key).capture <;>
            cases h4 : isDelegatedEventType (eventAttributeTarget key).type <;> simp_all

/-- An operation that keeps the listeners, the delegated handlers of the existing nodes and the merged
    objects. -/
theorem VInv.keep {D D' : Page U} (h : VInv P D) (hi : PInv D') (hm : D'.merged = D.merged)
    (hl : ∀ y, ∀ l ∈ D'.ls y, LisFn P l.lis)
    (hd : ∀ y, ∀ p ∈ (D'.doc.nd y).dels, p ∈ (D.doc.nd y).dels ∧
      (D'.doc.nd y).host = (D.doc.nd y).host ∧ D.doc.size ≤ D'.doc.size) : VInv P D' := by
  refine ⟨hi, hl, fun y p hp => ?_⟩
  obtain ⟨a, b, c⟩ := hd y p hp
  obtain ⟨d, e, f, g⟩ := h.del y p a
  exact ⟨by rw [hm]; exact d, e, Nat.lt_of_lt_of_le f c, by rw [b]; exact g⟩

theorem VInv.step {D : Page U} (h : VInv P D) (o : POp U) (hP : P o) : VInv P (pstep D o) := by
  have hi := h.inv.step o
  have hupd : ∀ (x : Nat) (f : Nd (H U) → Nd (H U)), (∀ n, (f n).dels = n.dels ∧ (f n).host = n.host) →
      ∀ y, ∀ p ∈ ((D.doc.upd x f).nd y).dels, p ∈ (D.doc.nd y).dels ∧
        ((D.doc.upd x f).nd y).host = (D.doc.nd y).host ∧ D.doc.size ≤ (D.doc.upd x f).size := by
    intro x f hf y p hp
    by_cases e : y = x
    · subst e; rw [upd_self] at hp ⊢; exact ⟨(hf _).1 ▸ hp, (hf _).2, Nat.le_refl _⟩
    · rw [upd_other _ _ e] at hp ⊢; exact ⟨hp, rfl, Nat.le_refl _⟩
  have hnew : ∀ y, ∀ l ∈ updLs D.ls D.doc.size (fun _ => []) y, LisFn P l.lis := by
    intro y l hl
    unfold updLs at hl
    split at hl
    · cases hl
    · exact h.lis y l hl
  have hsame : ∀ y, ∀ p ∈ (D.doc.nd y).dels, p ∈ (D.doc.nd y).dels ∧
      (D.doc.nd y).host = (D.doc.nd y).host ∧ D.doc.size ≤ D.doc.size :=
    fun _ _ hp => ⟨hp, rfl, Nat.le_refl _⟩
  cases o with
  | create =>
    refine h.keep hi rfl hnew (fun y p hp => ?_)
    simp only [pstep, Page.move, Pkg12Events01.step, Op.ok, ite_true, Op.run] at hp ⊢
    split at hp
    · cases hp
    · rename_i e; simp only [e, ite_false]; exact ⟨hp, trivial, by omega⟩
  | attachShadow a c =>
    simp only [pstep] at hi ⊢
    split
    · rename_i ho
      rw [ite_eq_left ho] at hi
      refine h.keep hi rfl hnew (fun y p hp => ?_)
      simp only [Page.move, step_ok ho, Op.run] at hp ⊢
      split at hp
      · cases hp
      · rename_i e; simp only [e, ite_false]; exact ⟨hp, trivial, by omega⟩
    · exact h
  | insert x p =>
    refine h.keep hi rfl h.lis ?_
    simp only [pstep, Page.move]; unfold Pkg12Events01.step; split
    · exact hupd x (fun n => { n with parent := some p }) (fun _ => ⟨rfl, rfl⟩)
    · exact hsame
  | remove x =>
    refine h.keep hi rfl h.lis ?_
    simp only [pstep, Page.move]; unfold Pkg12Events01.step; split
    · exact hupd x (fun n => { n with parent := none }) (fun _ => ⟨rfl, rfl⟩)
    · exact hsame
  | disable x b =>
    refine h.keep hi rfl h.lis ?_
    simp only [pstep, Page.move]; unfold Pkg12Events01.step; split
    · exact hupd x (fun n => { n with disabled := b }) (fun _ => ⟨rfl, rfl⟩)
    · exact hsame
  | register t => exact h.register t
  | mount r =>
    simp only [pstep] at hi ⊢
    split
    · rename_i ho
      rw [ite_eq_left ho] at hi
      refine h.keep hi rfl (listenLs_fn _ h.lis) (fun y p hp => ?_)
      simp only [Page.move, step_ok ho, Op.run] at hp ⊢
      obtain ⟨_, a, b, _⟩ := listen_nd ({ D.doc with roots := r :: D.doc.roots } : Doc (H U)) D.doc.registered y
      rw [b] at hp
      exact ⟨hp, a, Nat.le_refl _⟩
    · exact h
  | unmount r =>
    simp only [pstep] at hi ⊢
    split
    · rename_i ho
      rw [ite_eq_left ho] at hi
      refine h.keep hi rfl (fun y l hl => ?_) (fun y p hp => ?_)
      · simp only [unlistenLs] at hl
        split at hl
        · exact h.lis y l hl
        · exact h.lis y l (List.mem_filter.mp hl).1
      · simp only [Page.move, step_ok ho, Op.run] at hp ⊢
        split at hp
        · rename_i e; simp only [e, ite_true]; exact ⟨hp, trivial, Nat.le_refl _⟩
        · rename_i e; simp only [e]; exact ⟨hp, rfl, Nat.le_refl _⟩
    · exact h
  | attr x name e => exact h.attach true x name e hP
  | special x name e => exact h.attach false x name e hP
  | spread x key v => exact h.applySpread x key v
  | on x t c p u => exact h.addListener true x t c p _ trivial ⟨trivial, fun _ _ k => by cases k⟩
  | listen x t c p u => exact h.addListener false x t c p _ rfl trivial

/-- The page that the operations `os` make satisfies the invariant for `os`. -/
theorem vinv_of (os : List (POp U)) : VInv (· ∈ os) (os.foldl pstep Page.init) := by
  suffices ∀ (l : List (POp U)) (D : Page U), (∀ o ∈ l, o ∈ os) → VInv (· ∈ os) D →
      VInv (· ∈ os) (l.foldl pstep D) from
    this os _ (fun _ h => h) ⟨PInv.init, by simp [Page.init], by simp [Page.init, Doc.init]⟩
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons o l ih =>
    exact fun D hl h => ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (h.step o (hl o (by simp)))

/-- The value that the last ApplySpreadEventHandler for a key gave it, undefined without one
    (sec-applyspreadeventhandler). -/
def lastSpread (x : Nat) (key : String) (w : Val U) : List (POp U) → Val U
  | [] => w
  | .spread y k v :: os => lastSpread x key (if y = x ∧ k = key then v else w) os
  | _ :: os => lastSpread x key w os

/-- **The merged object has for an event handler key the value of its last update**
    (sec-applyspreadeventhandler, event.spread.this-and-arguments). -/
theorem merged_last (os : List (POp U)) (x : Nat) (key : String) (hk : startsWithOn key = true) :
    (os.foldl pstep Page.init).merged x key = lastSpread x key .nullish os := by
  suffices ∀ (os : List (POp U)) (D : Page U),
      (os.foldl pstep D).merged x key = lastSpread x key (D.merged x key) os from this os Page.init
  intro os
  induction os with
  | nil => exact fun _ => rfl
  | cons o os ih =>
    intro D
    rw [List.foldl_cons, ih]
    have hset : ∀ (D : Page U) y t g, (D.setDelegated y t g).merged = D.merged := by
      intro D y t g; unfold Page.setDelegated; split <;> rfl
    have hadd : ∀ (D : Page U) m y t c p g, (D.addListener m y t c p g).merged = D.merged := by
      intro D m y t c p g; unfold Page.addListener; split <;> rfl
    have hrem : ∀ (D : Page U) y k, (D.removeSpread y k).merged = D.merged := by
      intro D y k; unfold Page.removeSpread; split <;> rfl
    have hatt : ∀ (D : Page U) r y n e, (D.attach r y n e).merged = D.merged := by
      intro D r y n e; unfold Page.attach; split
      · rfl
      · simp only; split
        · exact hset ..
        · exact hadd ..
    cases o with
    | spread y k v =>
      simp only [lastSpread, pstep]
      congr 1
      unfold Page.applySpread
      split
      · rename_i hn
        have : ¬ (y = x ∧ k = key) := by rintro ⟨_, rfl⟩; simp [hk] at hn
        rw [ite_eq_right this]
      · have hcomm : (x = y ∧ key = k) ↔ (y = x ∧ k = key) := by constructor <;> (rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
        simp only
        split
        · rw [hset]; simp only [hcomm]
        · split
          · split
            · simp only [hcomm]
            · rw [hrem]; simp only [hcomm]
          · split
            · simp only [hcomm]
            · rw [hadd]; simp only [hcomm]
    | attr y n e => simp only [lastSpread, pstep, hatt]
    | special y n e => simp only [lastSpread, pstep, hatt]
    | on y t c p u => simp only [lastSpread, pstep, hadd]
    | listen y t c p u => simp only [lastSpread, pstep, hadd]
    | attachShadow a c => simp only [lastSpread, pstep]; split <;> rfl
    | mount r => simp only [lastSpread, pstep]; split <;> rfl
    | unmount r => simp only [lastSpread, pstep]; split <;> rfl
    | _ => rfl

/-- The function that a handler function calls: the value of the expression from which it was made. -/
theorem called_of_expr {m : Nat → String → Val U} {F : Fns U} {e : HExpr U} {this : JV} {args : List JV}
    {u : U} (h : callFn m F.read (createHandlerFunction e) this args = .called u this args) :
    exprValue F e = .fn u := by
  have hv : ∀ v : Val U, callVal v this args = .called u this args → v = .fn u := by
    intro v h; cases v <;> simp only [callVal] at h <;> cases h; rfl
  cases e with
  | func w => exact hv _ h
  | expr n =>
    simp only [createHandlerFunction, callFn] at h
    split at h
    · cases h
    · exact hv _ h

theorem called_of_value {m : Nat → String → Val U} {r : Nat → Val U} {v : Val U} {this : JV}
    {args : List JV} {u : U} (h : callFn m r (.value v) this args = .called u this args) : v = .fn u := by
  cases v <;> simp only [callFn, callVal] at h <;> cases h; rfl

section

variable (os : List (POp U)) (F : Fns U) (top : List Nat) (ty : String)
  (composed bubbles cancelable : Bool) (t : Nat) (s : Slots)

/-- The handler of a call, with what its source says about its function. -/
theorem call_fn : ∀ o ∈ ((os.foldl pstep Page.init).run F top ty composed bubbles cancelable t s).calls,
    ∃ h : H U, o.src = h.src ∧ AttrFn (· ∈ os) h ∧
      (∀ x k, h.src = .spread x k → h.fn = .value ((os.foldl pstep Page.init).merged x k) ∨
        h.fn = .current x k) ∧
      ∃ this args, callFn (os.foldl pstep Page.init).merged F.read h.fn this args = .called o.fn this args := by
  intro o ho
  have hv := vinv_of os
  obtain ⟨_, l, hl, _, _, g, x, a1, _, _, a4, hor⟩ :=
    calls_from ⟨os, rfl⟩ F top ty composed bubbles cancelable t s o ho
  refine ⟨g, a1, ?_, ?_, _, _, a4⟩ <;> rcases hor with ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ | ⟨_, _, _, hd⟩
  · have := hv.inv.lis _ l hl
    simp only [LisOK, e] at this
    simp only [AttrFn, this]
  · have := hv.lis _ l hl; rw [e] at this; exact this.1
  · exact (hv.del x _ (mem_of_lookup hd)).1.1
  · intro y k hs
    have := hv.inv.lis _ l hl
    simp only [LisOK, e] at this
    rw [this] at hs; cases hs
  · intro y k hs
    have := hv.lis _ l hl; rw [e] at this; exact .inr (this.2 y k hs)
  · intro y k hs; exact .inl ((hv.del x _ (mem_of_lookup hd)).1.2 y k hs)

/-- **The function called for an event attribute is its handler value** (event.handler.this-and-arguments):
    the page was made by an operation that attached the attribute `name` to `x` with a handler expression
    whose value at the dispatch is the function called. With `handler_this`, that function is called with
    `x` as the this value and the event as its only argument. -/
theorem attribute_value :
    ∀ o ∈ ((os.foldl pstep Page.init).run F top ty composed bubbles cancelable t s).calls, ∀ x name,
      (o.src = .attr x name → ∃ e, POp.attr x name e ∈ os ∧ exprValue F e = .fn o.fn) ∧
      (o.src = .special x name → ∃ e, POp.special x name e ∈ os ∧ exprValue F e = .fn o.fn) := by
  intro o ho x name
  obtain ⟨h, a1, a2, _, this, args, a4⟩ := call_fn os F top ty composed bubbles cancelable t s o ho
  constructor <;>
    · intro hs
      rw [a1] at hs
      simp only [AttrFn, hs] at a2
      obtain ⟨e, he, hf⟩ := a2
      rw [hf] at a4
      exact ⟨e, he, called_of_expr a4⟩

/-- **The function called for a spread event handler is the value that its key has at the dispatch**
    (event.spread.this-and-arguments), delegated or run by a managed listener; that is the value of the
    last update of the key (`merged_last`). -/
theorem spread_value :
    ∀ o ∈ ((os.foldl pstep Page.init).run F top ty composed bubbles cancelable t s).calls, ∀ x key,
      o.src = .spread x key → (os.foldl pstep Page.init).merged x key = .fn o.fn := by
  intro o ho x key hs
  obtain ⟨h, a1, _, a3, this, args, a4⟩ := call_fn os F top ty composed bubbles cancelable t s o ho
  rw [a1] at hs
  rcases a3 x key hs with e | e <;> rw [e] at a4
  · exact called_of_value a4
  · exact called_of_value (m := (os.foldl pstep Page.init).merged) (r := F.read) a4

/-- **A delegated handler that is called is an event attribute or a key of a merged object of the element
    that is the this value, and the function called is its value** (event.delegate.this). -/
theorem delegate_value :
    ∀ o ∈ ((os.foldl pstep Page.init).run F top ty composed bubbles cancelable t s).calls,
      o.kind = .delegated → ∃ x name, o.this = .node x ∧ o.args = [.event] ∧
        eventAttributeTarget name = ⟨ty, false⟩ ∧
        ((∃ e, POp.attr x name e ∈ os ∧ exprValue F e = .fn o.fn) ∨
          (os.foldl pstep Page.init).merged x name = .fn o.fn) := by
  intro o ho hk
  have hr : PReach (os.foldl pstep (Page.init : Page U)) := ⟨os, rfl⟩
  have hcf := calls_from hr F top ty composed bubbles cancelable t s o ho
  obtain ⟨h1, h2, h3, h4, _⟩ := call_site (preach_inv hr) hcf
  have ha := (every_call hr F top ty composed bubbles cancelable t s o ho).2
  have hc : o.capture = false := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hor⟩ := hcf
    rcases hor with ⟨_, ⟨e, _⟩ | ⟨e, _⟩⟩ | ⟨_, e, _⟩
    · rw [hk] at e; cases e
    · rw [hk] at e; cases e
    · exact e
  cases hs : o.src with
  | attr x n =>
    obtain ⟨a, b, _⟩ := h1 x n hs
    exact ⟨x, n, a, ha, by rw [b, hc], .inl ((attribute_value os F top ty composed bubbles cancelable t s o ho x n).1 hs)⟩
  | special x n => have := (h2 x n hs).2.2.1; rw [hk] at this; cases this
  | spread x k =>
    obtain ⟨a, b, _⟩ := h3 x k hs
    exact ⟨x, k, a, ha, by rw [b, hc], .inr (spread_value os F top ty composed bubbles cancelable t s o ho x k hs)⟩
  | user => exact absurd hk (h4 hs).2

end

/-! ## event.delegate.managed-boundary: a later managed listener -/

/-- **Nothing is left for a later managed listener** (event.delegate.managed-boundary), for a new Event
    object: when a listener of the node `b`, not the global document or the Window, has performed
    DispatchDelegated and propagation is not stopped, every delegated handler of a node between the target
    and `b` that `b` sees, and that runs at all, has been called. So `managed_later`, by which a later
    managed listener runs no delegated handler, leaves out none. -/
theorem managed_later_done {V : Type} (E : Env V) (h : PathOK E.path) {bubbles : Bool} {j b : Nat}
    {l1 l2 : List (Lis V)} {l : Lis V} (hi : Invoked E bubbles {} j b l1 l l2)
    (hf : ∃ l ∈ l1, isBoundary E.type l) (hb : isGlobal b = false)
    (hs : (reached E bubbles {} j b l1).stop = false) :
    ∀ i x, cstart E.path j ≤ i → i < j → (nodesOf E.path)[i]? = some x → Runs E x →
      Called (reached E bubbles {} j b l1).log x := by
  have hj := hi.entry
  have hq : NoStop E.quiet := fun _ _ => ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨hns, hc⟩ := before_done E h bubbles hj hb hi.go
  have hfl := before_flags E h bubbles {} j
  have hlog : ∀ x ∈ (before E bubbles {} j).log, ¬ Stops E.fx x := by
    intro x hx hst
    have := hfl.1
    rw [hi.go] at this
    have hx' := List.any_eq_false.mp this.symm x hx
    simp only [stopsB, Bool.or_eq_true] at hx'
    exact hx' hst
  have hweak : CInv E.quiet Clean (before E bubbles {} j) := by
    refine ⟨hns, hc.imp (fun e a ha => ?_) id⟩
    rw [e] at ha; cases ha
  have hdone := (foldL_done E.quiet h hq hj hb l1 _
    (fun x hx => by show x ∈ (E.nd b).listeners; rw [hi.lis]; simp [hx]) hweak).2 hf
  have hsim : Sim E (reached E bubbles {} j b l1)
      (l1.foldl (invokeI E.quiet j b false) (before E bubbles {} j)) :=
    fold_sim E _ _ (invokeI_grow E h hj false) (invokeI_grow E.quiet h hj false)
      (fun st l h1 h2 => invokeI_sim E j b false h1 h2 l) l1 _ _ (.inl ⟨rfl, hns, hlog⟩)
  rcases hsim with ⟨e, _⟩ | ⟨p, c, q, q', e, _, hcs, _⟩
  · rw [e] at hdone; exact hdone
  · exfalso
    have := (reached_stopper E h bubbles {} hj l1).1.1
    rw [hs, e] at this
    have hs' : stopsB E.fx c = true := by simp only [stopsB, Bool.or_eq_true]; exact hcs
    simp [hs'] at this

/-- `managed_later_done` on a page (event.delegate.managed-boundary). -/
theorem page_managed_later_done {D : Page U} (h : PReach D) (F : Fns U) (ty : String)
    (composed bubbles : Bool) (t : Nat) {j b : Nat} {l1 l2 : List (Lis (H U))} {l : Lis (H U)}
    (hi : Invoked (D.doc.env (effOf D.merged F) ty composed t) bubbles {} j b l1 l l2)
    (hf : ∃ l ∈ l1, isBoundary ty l) (hb : isGlobal b = false)
    (hs : (reached (D.doc.env (effOf D.merged F) ty composed t) bubbles {} j b l1).stop = false) :
    let E := D.doc.env (effOf D.merged F) ty composed t
    ∀ i x, cstart E.path j ≤ i → i < j → (nodesOf E.path)[i]? = some x → Runs E x →
      Called (reached E bubbles {} j b l1).log x :=
  managed_later_done _ (eventPath_ok (preach_inv h).doc composed t) hi hf hb hs

end SvelteRender.Pkg12Events02
