/-
  Annex D.6 (SvelteRender), work package 11-bindings-11: the requirements on the order of the setup and on the value that a binding observes there:
  bind.runtime.after-attributes, bind.runtime.spread, bind.runtime.after-blockers.
-/
import SvelteRender.Pkg11Bindings11Reach

namespace SvelteRender.Pkg11Bindings11

open SvelteReactivity (Sig Dep fset)
open SvelteReactivity.Values
open SvelteReactivity.Pkg05DerivedEffects02

set_option linter.unusedSectionVars false

variable {P : Type} [DecidableEq P] {S : Sys P}

/-! ## What the log says about a binding -/

/-- An entry that the binding `i` of element `e` makes. -/
def Ev.OfBinding (e i : Nat) : Ev P → Prop
  | .setup e' i' | .get e' i' _ | .set e' i' _ | .bound e' i' _ _ => e' = e ∧ i' = i
  | _ => False

theorem Ord.prefix {pre post : List (Ev P)} (h : Ord S (pre ++ post)) : Ord S pre := by
  intro a x b he
  exact h a x (b ++ post) (by rw [he]; simp)

/-- Everything that a binding does comes after the start of its setup, or is it. -/
theorem of_binding {e i : Nat} {pre post : List (Ev P)} {x : Ev P} (h : Ord S (pre ++ x :: post)) (hx : x.OfBinding e i) :
    .attrs e ∈ pre ∧ ∀ k, k < S.need (.bind e i) → .step k ∈ pre := by
  have key : .setup e i ∈ pre → .attrs e ∈ pre ∧ ∀ k, k < S.need (.bind e i) → .step k ∈ pre := by
    intro hs
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hs
    have := h.prefix a (.setup e i) b rfl
    exact ⟨List.mem_append_left _ this.1, fun k hk => List.mem_append_left _ (this.2 k hk)⟩
  have ho := h pre x post rfl
  cases x <;> simp only [Ev.OfBinding] at hx
  · obtain ⟨rfl, rfl⟩ := hx; exact ho
  · obtain ⟨rfl, rfl⟩ := hx; exact key ho.1
  · obtain ⟨rfl, rfl⟩ := hx; exact key ho
  · obtain ⟨rfl, rfl⟩ := hx; exact key ho

/-- bind.runtime.after-attributes: on every page, whatever the items of the start tag and their order, the steps of the script and what happened since, everything that a
  binding does (the start of its setup, its calls of [[Get]] and [[Set]], the end of its setup) comes after all the attributes of its element, spread
  attributes included, have been applied. `attributes_first` says what this gives the binding to observe. -/
theorem after_attributes (n : Nat) (ops : List (Op P)) {e i : Nat} {pre post : List (Ev P)} {x : Ev P}
    (h : (run S n ops).log = pre ++ x :: post) (hx : x.OfBinding e i) : .attrs e ∈ pre :=
  (of_binding (h ▸ (run_inv S n ops).ord) hx).1

/-- The bindings are set up: if the instantiation has not failed, each binding of an element whose steps have completed has been set up, and nothing that has not
  waited longer than it needs. (bind.runtime.after-attributes, bind.runtime.after-blockers) -/
theorem set_up (n : Nat) (ops : List (Op P)) {e i : Nat} (ht : .bind e i ∈ S.plan) (hd : (run S n ops).dead = false)
    (hn : S.need (.bind e i) ≤ (run S n ops).done) : .setup e i ∈ (run S n ops).log := by
  have h := run_inv S n ops
  rcases h.all hd _ ht with h1 | h1
  · rw [List.append_nil] at h1
    exact absurd hn (Nat.not_le_of_lt (h.waits _ h1))
  · exact h1

/-- bind.runtime.after-blockers: on every page, everything that a binding does, of whatever kind (`bind:this` too) and with whatever target (a function binding too), comes
  after the completion of each step of the instance script that declares or assigns a variable that the target reads. -/
theorem after_blockers (n : Nat) (ops : List (Op P)) {e i : Nat} {b : Bind P} (hb : S.bindAt e i = some b) {k : Nat} {s : List Sig × Cmd P}
    (hk : S.steps[k]? = some s) {x : Sig} (h1 : x ∈ s.1) (h2 : x ∈ b.target.names) {pre post : List (Ev P)} {y : Ev P}
    (h : (run S n ops).log = pre ++ y :: post) (hy : y.OfBinding e i) : .step k ∈ pre := by
  refine (of_binding (h ▸ (run_inv S n ops).ord) hy).2 k (lt_needOf hk h1 ?_)
  simp only [Sys.taskNames, hb, Option.map_some, Option.getD_some]
  exact List.mem_append_right _ h2

/-- The entry `step k` follows the code of the step: what waited for it starts from the state that the code left. (sec-async-script) -/
theorem settle_eq (call : Call P → G P → G P × Cmp P) (c : Cmd P) (g : G P) (hd : (orDie (exec S call c g)).dead = false) :
    settle S call c g = drain S call (({ orDie (exec S call c g) with done := (orDie (exec S call c g)).done + 1 } : G P).note (.step (orDie (exec S call c g)).done)) := by
  unfold settle; simp only; rw [ite_eq_right (by simp [hd])]

/-! ## The merged attributes -/

section
variable {call : Call P → G P → G P × Cmp P} (hc : CallOK call)

include hc

theorem readKeys_fr (o : JV P) : ∀ (ks : List String) (next : List (String × JV P)) (g : G P), ∃ l, Fr g (readKeys S call o ks next g).1 l
  | [], _, g => ⟨_, .refl g⟩
  | k :: ks, next, g => by
    obtain ⟨l, h1⟩ := doAct_fr (S := S) hc (.prop o k) g
    unfold readKeys
    simp only
    split
    · obtain ⟨m, h2⟩ := readKeys_fr o ks (putProp next k _) (doAct S call (.prop o k) g).1; exact ⟨_, h1.trans h2⟩
    · exact ⟨_, h1⟩

theorem merge_fr : ∀ (is : List (Item P)) (next : List (String × JV P)) (g : G P), ∃ l, Fr g (merge S call is next g).1 l
  | [], _, g => ⟨_, .refl g⟩
  | .attr n _ v :: is, next, g => by
    obtain ⟨l, h1⟩ := exec_fr (S := S) hc v g
    unfold merge
    simp only
    split
    · obtain ⟨m, h2⟩ := merge_fr is (putProp next n _) (exec S call v g).1; exact ⟨_, h1.trans h2⟩
    · exact ⟨_, h1⟩
  | .spread _ v :: is, next, g => by
    obtain ⟨l, h1⟩ := exec_fr (S := S) hc v g
    unfold merge
    simp only
    split
    · rename_i o _
      obtain ⟨m, h2⟩ := readKeys_fr (S := S) hc o (ownKeys (exec S call v g).1 o) next (exec S call v g).1
      split
      · obtain ⟨p, h3⟩ := merge_fr is _ (readKeys S call o (ownKeys (exec S call v g).1 o) next (exec S call v g).1).1
        exact ⟨_, (h1.trans h2).trans h3⟩
      · exact ⟨_, h1.trans h2⟩
    · exact ⟨_, h1⟩
  | .on _ _ :: is, next, g => by unfold merge; exact merge_fr is next g
  | .bind _ :: is, next, g => by unfold merge; exact merge_fr is next g

end

theorem readKeys_nodup (call : Call P → G P → G P × Cmp P) (o : JV P) : ∀ (ks : List String) (next : List (String × JV P)) (g : G P) (m : List (String × JV P)),
    (next.map (·.1)).Nodup → (readKeys S call o ks next g).2 = .ok m → (m.map (·.1)).Nodup
  | [], next, g, m, h, he => by simp only [readKeys, Except.ok.injEq] at he; exact he ▸ h
  | k :: ks, next, g, m, h, he => by
    unfold readKeys at he
    simp only at he
    split at he
    · exact readKeys_nodup call o ks _ _ m (keys_putProp _ _ _ h) he
    · cases he

theorem merge_nodup (call : Call P → G P → G P × Cmp P) : ∀ (is : List (Item P)) (next : List (String × JV P)) (g : G P) (m : List (String × JV P)),
    (next.map (·.1)).Nodup → (merge S call is next g).2 = .ok m → (m.map (·.1)).Nodup
  | [], next, g, m, h, he => by simp only [merge, Except.ok.injEq] at he; exact he ▸ h
  | .attr n _ v :: is, next, g, m, h, he => by
    unfold merge at he
    simp only at he
    split at he
    · exact merge_nodup call is _ _ m (keys_putProp _ _ _ h) he
    · cases he
  | .spread _ v :: is, next, g, m, h, he => by
    unfold merge at he
    simp only at he
    split at he
    · split at he
      · rename_i hr; exact merge_nodup call is _ _ m (readKeys_nodup call _ _ _ _ _ h hr) he
      · cases he
    · cases he
  | .on _ _ :: is, next, g, m, h, he => by unfold merge at he; exact merge_nodup call is next g m h he
  | .bind _ :: is, next, g, m, h, he => by unfold merge at he; exact merge_nodup call is next g m h he

theorem lookup_of_nodup : ∀ {l : List (String × JV P)}, (l.map (·.1)).Nodup → ∀ x ∈ l, l.lookup x.1 = some x.2
  | [], _, _, h => by cases h
  | (a, b) :: l, hn, x, hx => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [List.lookup]
    · have : (x.1 == a) = false := by
        simp only [beq_eq_false_iff_ne]; intro hxa; exact hn.1 (hxa ▸ List.mem_map_of_mem (f := (·.1)) hx)
      simp only [List.lookup, this]
      exact lookup_of_nodup hn.2 x hx

theorem mem_of_lookup {l : List (String × JV P)} {k : String} {v : JV P} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    simp only [List.lookup] at h
    split at h
    · rename_i he; cases h; rw [show k = a by simpa using he]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-! ## The application of the merged attributes -/

theorem elPut_plain {e e' : Nat} {p : String} {v : JV P} {g : G P} {ps : List (String × JV P)} (h : g.st.heap[e]? = some (.plain ps)) :
    ∃ qs : List (String × JV P), (elPut S e' p v g).st.heap[e]? = some (.plain qs) := by
  unfold elPut
  split
  · exact PL.put _ _ rfl e ps h
  · exact ⟨ps, h⟩

theorem applyKey_plain {e : Nat} {prev : List (String × JV P)} {x : String × JV P} {g : G P} {ps : List (String × JV P)} (h : g.st.heap[e]? = some (.plain ps)) :
    ∃ qs : List (String × JV P), (applyKey S e prev g x).st.heap[e]? = some (.plain qs) := by
  unfold applyKey
  split
  · exact ⟨ps, h⟩
  · exact elPut_plain h

theorem applyKey_get {e : Nat} {prev : List (String × JV P)} {x : String × JV P} {g : G P} {ps : List (String × JV P)} (h : g.st.heap[e]? = some (.plain ps)) (k : String) :
    elGet (applyKey S e prev g x) e k = if k = x.1 ∧ prev.lookup x.1 ≠ some x.2 then S.conv k x.2 else elGet g e k := by
  unfold applyKey
  split
  · rename_i h1; rw [ite_eq_right (by simp [h1])]
  · rename_i h1
    show elGet (elPut S e x.1 x.2 g) e k = _
    rw [elGet_elPut h]
    by_cases hk : k = x.1
    · subst hk; simp [h1]
    · simp [hk]

/-- A key that is not applied keeps its property. -/
theorem applyKeys_other {e : Nat} {prev : List (String × JV P)} {k : String} : ∀ (l : List (String × JV P)) (g : G P) {ps : List (String × JV P)},
    g.st.heap[e]? = some (.plain ps) → k ∉ l.map (·.1) → elGet (l.foldl (applyKey S e prev) g) e k = elGet g e k
  | [], _, _, _, _ => rfl
  | x :: l, g, ps, h, hk => by
    rw [List.map_cons, List.mem_cons, not_or] at hk
    obtain ⟨qs, h1⟩ := applyKey_plain (S := S) (prev := prev) (x := x) h
    rw [List.foldl_cons, applyKeys_other l _ h1 hk.2, applyKey_get h, ite_eq_right (fun h => hk.1 h.1)]

/-- A key that is applied: its property is set to its value, unless that is the previous one (sec-applyspreadattributes step 6.c). -/
theorem applyKeys_get {e : Nat} {prev : List (String × JV P)} {k : String} {v : JV P} : ∀ (l : List (String × JV P)) (g : G P) {ps : List (String × JV P)},
    g.st.heap[e]? = some (.plain ps) → k ∈ l.map (·.1) → (∀ x ∈ l, x.1 = k → x.2 = v) →
    elGet (l.foldl (applyKey S e prev) g) e k = if prev.lookup k = some v then elGet g e k else S.conv k v
  | [], _, _, _, hk, _ => by cases hk
  | x :: l, g, ps, h, hk, hv => by
    obtain ⟨qs, h1⟩ := applyKey_plain (S := S) (prev := prev) (x := x) h
    rw [List.foldl_cons]
    have hg := applyKey_get (S := S) (prev := prev) (x := x) h k
    by_cases hx : x.1 = k
    · have h2 := hv x List.mem_cons_self hx
      have hg' : elGet (applyKey S e prev g x) e k = if prev.lookup k = some v then elGet g e k else S.conv k v := by
        rw [hg, hx, h2]; by_cases hp : prev.lookup k = some v <;> simp [hp]
      by_cases hl : k ∈ l.map (·.1)
      · rw [applyKeys_get l _ h1 hl (fun y hy => hv y (List.mem_cons_of_mem _ hy)), hg']
        by_cases hp : prev.lookup k = some v <;> simp [hp]
      · rw [applyKeys_other l _ h1 hl, hg']
    · have hl : k ∈ l.map (·.1) := by
        rcases List.mem_cons.1 (List.map_cons ▸ hk) with hk | hk
        · exact absurd hk.symm hx
        · exact hk
      rw [applyKeys_get l _ h1 hl (fun y hy => hv y (List.mem_cons_of_mem _ hy)), show elGet (applyKey S e prev g x) e k = elGet g e k by rw [hg, ite_eq_right (fun h => hx h.1.symm)]]

/-- The application writes only the element, and its entries are those of the properties. -/
theorem applyKeys_rest {e : Nat} {prev : List (String × JV P)} : ∀ (l : List (String × JV P)) (g : G P),
    (l.foldl (applyKey S e prev) g).st.d = g.st.d ∧ (l.foldl (applyKey S e prev) g).prev = g.prev ∧
      ∃ m, (l.foldl (applyKey S e prev) g).log = g.log ++ m ∧ ∀ y ∈ m, ∃ p v, y = .attr e p v
  | [], g => ⟨rfl, rfl, [], by simp, by simp⟩
  | x :: l, g => by
    obtain ⟨h1, h2, m, h3, h4⟩ := applyKeys_rest (e := e) (prev := prev) l (applyKey S e prev g x)
    have key : (applyKey S e prev g x).st.d = g.st.d ∧ (applyKey S e prev g x).prev = g.prev ∧
        ∃ m, (applyKey S e prev g x).log = g.log ++ m ∧ ∀ y ∈ m, ∃ p v, y = .attr e p v := by
      unfold applyKey
      split
      · exact ⟨rfl, rfl, [], by simp, by simp⟩
      · unfold elPut
        split
        · exact ⟨rfl, rfl, [.attr e x.1 x.2], rfl, by simp⟩
        · exact ⟨rfl, rfl, [.attr e x.1 x.2], rfl, by simp⟩
    obtain ⟨k1, k2, m', k3, k4⟩ := key
    rw [List.foldl_cons]
    refine ⟨h1.trans k1, h2.trans k2, m' ++ m, by rw [h3, k3, List.append_assoc], fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact k4 y hy
    · exact h4 y hy

/-- What an application of the attributes of an element leaves: `next` are the merged attributes, `a` the state after their evaluation, `prev` the merged attributes
  before, `r` the state afterwards. A key of `next` has its value, converted by the property, unless the value is the previous one; a key that is gone is
  set to `undefined`; no other property changes; no source and no derived changes, and no [[Set]] is called. -/
structure Applied (S : Sys P) (e : Nat) (prev next : List (String × JV P)) (a r : G P) : Prop where
  now : r.prev e = next
  keys : ∀ k v, next.lookup k = some v → elGet r e k = if prev.lookup k = some v then elGet a e k else S.conv k v
  gone : ∀ k v, next.lookup k = none → prev.lookup k = some v → elGet r e k = if v = .undef then elGet a e k else S.conv k .undef
  other : ∀ k, next.lookup k = none → prev.lookup k = none → elGet r e k = elGet a e k
  state : r.st.d = a.st.d
  log : ∃ m, r.log = a.log ++ m ++ [.attrs e] ∧ ∀ y ∈ m, ∃ p v, y = .attr e p v

theorem keys_withRemoved {prev next : List (String × JV P)} {k : String} :
    k ∈ (withRemoved prev next).map (·.1) ↔ (next.lookup k).isSome ∨ (next.lookup k = none ∧ (prev.lookup k).isSome) := by
  have hm : ∀ l : List (String × JV P), k ∈ l.map (·.1) ↔ (l.lookup k).isSome := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨a, b⟩ := x
      simp only [List.map_cons, List.mem_cons, List.lookup, ih]
      by_cases h : k = a
      · subst h; simp
      · have : (k == a) = false := by simpa using h
        simp [h, this]
  have h1 := hm next
  have h2 := hm prev
  unfold withRemoved
  rw [List.map_append, List.mem_append, h1]
  refine or_congr Iff.rfl ?_
  rw [List.map_map, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
    exact ⟨by simpa using hx2, h2.1 (List.mem_map.2 ⟨x, hx1, rfl⟩)⟩
  · rintro ⟨h3, h4⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (h2.2 h4)
    exact ⟨x, List.mem_filter.2 ⟨hx, by simp [h3]⟩, rfl⟩

theorem vals_withRemoved {prev next : List (String × JV P)} (hn : (next.map (·.1)).Nodup) {k : String} {x : String × JV P} (hx : x ∈ withRemoved prev next) (hk : x.1 = k) :
    x.2 = (next.lookup k).getD .undef := by
  subst hk
  rcases List.mem_append.1 hx with hx | hx
  · rw [lookup_of_nodup hn x hx]; rfl
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have := (List.mem_filter.1 hy).2
    simp only [Option.isNone_iff_eq_none] at this
    simp [this]

/-- The effect of the attributes of an element: when no expression throws, the merged attributes are applied. (sec-applyspreadattributes) -/
theorem attrs_apply {call : Call P → G P → G P × Cmp P} (hc : CallOK call) (e : Nat) (el : Elem P) (g : G P)
    {ps : List (String × JV P)} (hp : g.st.heap[e]? = some (.plain ps)) {u : JV P} (hr : (attrsBody S call e el g).2 = .ok u) :
    ∃ next, (merge S call el.items [] g).2 = .ok next ∧ Applied S e (g.prev e) next (merge S call el.items [] g).1 (attrsBody S call e el g).1 := by
  obtain ⟨l, hf⟩ := merge_fr (S := S) hc el.items [] g
  obtain ⟨qs, hq⟩ := hf.heap e ps hp
  unfold attrsBody at hr ⊢
  simp only at hr ⊢
  split at hr
  · cases hr
  · rename_i next hm
    have hn := merge_nodup call el.items [] g next (by simp) hm
    refine ⟨next, hm, ?_⟩
    rw [hf.prev]
    obtain ⟨h1, _, m, h3, h4⟩ := applyKeys_rest (S := S) (e := e) (prev := g.prev e) (withRemoved (g.prev e) next) (merge S call el.items [] g).1
    refine ⟨by show fset _ e next e = next; simp [fset], fun k v hk => ?_, fun k v h5 h6 => ?_, fun k h5 h6 => ?_, h1, m, ?_, h4⟩
    · show elGet ((withRemoved (g.prev e) next).foldl (applyKey S e (g.prev e)) _) e k = _
      exact applyKeys_get _ _ hq (keys_withRemoved.2 (.inl (by simp [hk]))) fun x hx hxk => by rw [vals_withRemoved hn hx hxk, hk]; rfl
    · show elGet ((withRemoved (g.prev e) next).foldl (applyKey S e (g.prev e)) _) e k = _
      rw [applyKeys_get (v := .undef) _ _ hq (keys_withRemoved.2 (.inr ⟨h5, by simp [h6]⟩)) fun x hx hxk => by rw [vals_withRemoved hn hx hxk, h5]; rfl, h6]
      simp
    · show elGet ((withRemoved (g.prev e) next).foldl (applyKey S e (g.prev e)) _) e k = _
      exact applyKeys_other _ _ hq (by rw [keys_withRemoved, h5, h6]; simp)
    · show ((withRemoved (g.prev e) next).foldl (applyKey S e (g.prev e)) _).log ++ [_] = _
      rw [h3]

/-! ## The first application, and the bound value -/

/-- bind.runtime.after-attributes, what a binding observes: when the attributes of an element are applied for the first time on a page and no expression throws, every key of
  the merged attributes and spread attributes has its value on the element (`type` from a spread attribute, say). -/
theorem attributes_first (n : Nat) {ts : List Task} {g : G P} (h : Inv S ts g) {e : Nat} {el : Elem P} (he : S.els[e]? = some el) (hf : .attrs e ∉ g.log)
    (hd : (newEffect S (callN S n) (.attrs e) g).dead = false) :
    ∃ next, (merge S (callN S n) el.items [] { ({ g with effs := g.effs ++ [.attrs e] } : G P) with active := .effect, run := {} }).2 = .ok next ∧
      ∀ k v, next.lookup k = some v → elGet (newEffect S (callN S n) (.attrs e) g) e k = S.conv k v := by
  obtain ⟨ps, hp⟩ := h.els e el he
  have hprev : g.prev e = [] := (h.prev e).resolve_right hf
  have key : ∀ q : G P × Cmp P, q = attrsBody S (callN S n) e el { ({ g with effs := g.effs ++ [.attrs e] } : G P) with active := .effect, run := {} } →
      (newEffect S (callN S n) (.attrs e) g).st = q.1.st ∧ ∃ v, q.2 = .ok v := by
    rintro q rfl
    unfold newEffect runE at hd ⊢
    simp only [body, he] at hd ⊢
    split at hd
    · rename_i v hv; exact ⟨rfl, v, hv⟩
    · simp at hd
  obtain ⟨k1, v, k2⟩ := key _ rfl
  obtain ⟨next, h1, h2⟩ := attrs_apply (S := S) (callN_ok n) e el { ({ g with effs := g.effs ++ [.attrs e] } : G P) with active := .effect, run := {} } hp k2
  refine ⟨next, h1, fun k v hk => ?_⟩
  have := h2.keys k v hk
  rw [show ({ ({ g with effs := g.effs ++ [.attrs e] } : G P) with active := .effect, run := {} } : G P).prev e = [] from hprev] at this
  unfold elGet at this ⊢
  rw [k1]; simpa using this

/-- bind.runtime.spread, the setup: on every page, when the setup of a two-way binding ends, the property of the element is the bound value, that is what [[Get]] gave just before
  (`Shown`: as the property converts it; for `bind:value`, also a number that the text gives), whatever the attributes and spread attributes of the element provide
  and wherever they are in the start tag; and they were applied before. -/
theorem spread_bound_wins (n : Nat) (ops : List (Op P)) {e i : Nat} {b : Bind P} (hb : S.bindAt e i = some b) (h2 : b.kind.twoWay = true)
    {pre post : List (Ev P)} {v t : JV P} (h : (run S n ops).log = pre ++ .bound e i v t :: post) :
    .attrs e ∈ pre ∧ ∃ a got, pre = a ++ [.get e i (.ok got)] ∧ Shown S b.kind got v t := by
  have ho : Ord S (pre ++ .bound e i v t :: post) := h ▸ (run_inv S n ops).ord
  exact ⟨(of_binding ho ⟨rfl, rfl⟩).1, (ho pre _ post rfl).2 b hb h2⟩

/-- bind.runtime.spread, later: when the effect of the attributes runs again on a page and no expression throws, a property that the merged attributes provide with another value
  than before takes this value, one with the same value is left (sec-applyspreadattributes step 6.c), and after the expressions have been evaluated no
  source or derived changes and no [[Set]] is called: the bound value is not assigned. (`Applied`) -/
theorem spread_again (n : Nat) (ops : List (Op P)) {e : Nat} {el : Elem P} (he : S.els[e]? = some el) (st : St P) (hst : PL (run S n ops).st st) {u : JV P}
    (hr : (runE S (callN S n) (.attrs e) { run S n ops with st := st }).2 = .ok u) :
    ∃ next a, merge S (callN S n) el.items [] { run S n ops with st := st, active := .effect, run := {} } = (a, .ok next) ∧
      Applied S e ((run S n ops).prev e) next a (runE S (callN S n) (.attrs e) { run S n ops with st := st }).1 := by
  obtain ⟨ps, hp⟩ := (run_inv S n ops).els e el he
  obtain ⟨qs, hq⟩ := hst e ps hp
  simp only [runE, body, he] at hr ⊢
  obtain ⟨next, h1, h2⟩ := attrs_apply (S := S) (callN_ok n) e el { run S n ops with st := st, active := .effect, run := {} } hq hr
  exact ⟨next, _, Prod.ext rfl h1, h2.now, h2.keys, h2.gone, h2.other, h2.state, h2.log⟩

/-- An effect whose dependencies are sources with the versions that it saw does not run in a flush, so the binding effect does not write the bound value over that of the
  spread attribute. (sec-isdirty, bind.runtime.spread) -/
theorem visit_idle (call : Call P → G P → G P × Cmp P) {g : G P} {id : EId} (hr : g.ran id = true)
    (hd : ∀ d ∈ g.deps id, (∃ j, d.sig = .src j) ∧ g.st.d.curVer d.sig = d.ver) : visit S call g id = g := by
  have key : ∀ l : List (Dep (Cmp P)), (∀ d ∈ l, (∃ j, d.sig = .src j) ∧ g.st.d.curVer d.sig = d.ver) → checkDeps (upd S.graph) l g.st = (false, g.st) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons d l ih =>
      intro h
      obtain ⟨⟨j, hj⟩, hv⟩ := h d List.mem_cons_self
      have hb : bring (upd S.graph) d.sig g.st = g.st := by rw [hj]; rfl
      unfold checkDeps
      simp only [hb, hv, ite_true]
      exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
  unfold visit
  rw [hr]
  simp only [ite_true, key _ hd]
  simp

end SvelteRender.Pkg11Bindings11
