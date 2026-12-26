/-
  Annex D.1, package 07-reactivity-07: the requirements that speak of components and their DOM.

  reactivity.effect.pre-during-init, reactivity.effect.pre-sees-old-dom, reactivity.inv.effect-order.
-/
import SvelteReactivity.Pkg07Reactivity07Order3

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type}

/-- User code sets no text of the template itself. -/
theorem UFn.quiet (n : Nat) : ∀ (f : UFn V X), f.toFn.Quiet n
  | .ret _ => trivial
  | .read _ k => fun r => (k r).quiet n
  | .readU _ k => fun r => (k r).quiet n
  | .write _ _ next => next.quiet n
  | .say _ next => next.quiet n
  | .look _ k => fun r => (k r).quiet n
  | .effect _ _ _ next => next.quiet n

variable [Inhabited V] [DecidableEq V] {g : XGraph V X Unit}

/-- User code creates and changes no element. -/
theorem UFn.els : ∀ (f : UFn V X) (e : Nat) (r : Run V X) (s : St V X), (exec g f.toFn e r s).1.els = s.els
  | .ret _, _, _, _ => rfl
  | .read _ k, e, _, _ => (k _).els e _ _
  | .readU _ k, e, _, _ => (k _).els e _ _
  | .write i v next, e, r, s => (next.els e _ _).trans (write_els _ _ _ _)
  | .say _ next, e, _, _ => next.els e _ _
  | .look _ k, e, _, _ => (k _).els e _ _
  | .effect p nm body next, e, r, s => by
    show (exec g (.spawn (ukind p) nm body.toFn next.toFn) e r s).1.els = _
    rw [exec_spawn]
    split
    · exact next.els e r s
    · split
      · exact (next.els e _ _).trans (enlist_els _ _)
      · refine (next.els e _ _).trans ?_
        exact (finish_els _ _ _).trans (body.els _ _ _)

/-- **The top-level `$effect.pre`s of a component run while its script runs** ([[ref:reactivity.effect.pre-during-init]]). The
  function of a branch that instantiates the component (`compile`) comes to the state `s'` before it creates the elements of the
  template: there each `$effect.pre` of the script has been created and its function has been called, and no element has
  been created or changed. -/
theorem component_pres (hg : g.Acyclic) (els : List (Nat × Sig)) (items : Items V X) (tn : Nat) (users : List (Nat × UFn V X)) :
    ∀ (pres : List (Nat × UFn V X)) (e : Nat) (r : Run V X) (s : St V X), WF s → Live s e → (s.effs e).kind = .branch →
    ∃ r' s', exec g (toFn (compile (.mk pres els items tn users))) e r s = exec g (toFn (compile (.mk [] els items tn users))) e r' s' ∧
      Go g (· = e) s s' ∧ s'.els = s.els ∧ ∀ p ∈ pres, ∃ v, s.next ≤ v ∧ v < s'.next ∧ (s'.effs v).kind = .pre ∧ (s'.effs v).nm = p.1 ∧
        (s'.effs v).parent = some e ∧ (s'.effs v).fn = p.2.toFn ∧ RunIn v s s' := by
  intro pres
  induction pres with
  | nil => exact fun e r s w _ _ => ⟨r, s, rfl, Go.refl w, rfl, fun _ h => nomatch h⟩
  | cons p pres ih =>
    intro e r s w he hk
    have hb : (s.effs e).kind ≠ .block := by rw [hk]; decide
    have e1 : exec g (toFn (compile (.mk (p :: pres) els items tn users))) e r s =
        exec g (.spawn .pre p.1 p.2.toFn (toFn (compile (.mk pres els items tn users)))) e r s := by
      simp [compile, scriptOps, toFn, ukind]
    rw [e1, exec_spawn, ite_eq_right hb, ite_eq_right (by decide)]
    dsimp only
    have h1 := child_go (kd := .pre) (nm := p.1) (exec_go hg p.2.toFn) (by decide) w he (cnt_new w he hb) (fun _ => Nat.le_refl _)
    have g1 := start_go (g := g) (kd := .pre) (nm := p.1) (body := p.2.toFn) (by decide) w he (cnt_new w he hb) (fun _ => Nat.le_refl _)
    have hl : Live (begin s.next (create .pre p.1 p.2.toFn e (s.effs e).cnt s)) s.next := by
      refine ⟨Nat.lt_succ_self _, ?_⟩
      rw [begin_self]; exact (create_live he.1).2
    have g2 := exec_go hg p.2.toFn s.next (Run.new (create .pre p.1 p.2.toFn e (s.effs e).cnt s)) _ g1.2 hl
    have g3 := (soft_finish (g := g) (E := (· = s.next)) _ s.next (exec g p.2.toFn s.next (Run.new (create .pre p.1 p.2.toFn e (s.effs e).cnt s))
      (begin s.next (create .pre p.1 p.2.toFn e (s.effs e).cnt s))).2 rfl (g2.live hl).1).go g2.2
    have g4 := g2.seq g1.2 g3 hl
    have st := g4.1.stat s.next hl.1
    have hbg : (begin s.next (create .pre p.1 p.2.toFn e (s.effs e).cnt s)).effs s.next = _ := begin_self _ _
    rw [create_new he.1] at hbg
    rw [hbg] at st
    have hlog : RunIn s.next s (child g .pre p.1 p.2.toFn e (s.effs e).cnt s).1 := by
      obtain ⟨l, x, _⟩ := g4.1.log
      refine ⟨Ev.run s.next :: l, Eq.trans x ?_, List.mem_cons_self⟩
      show (s.log ++ [Ev.run s.next]) ++ l = _
      rw [List.append_assoc]; rfl
    have hels : (child g .pre p.1 p.2.toFn e (s.effs e).cnt s).1.els = s.els := (finish_els _ _ _).trans (p.2.els _ _ _)
    have hnx : s.next < (child g .pre p.1 p.2.toFn e (s.effs e).cnt s).1.next := Nat.lt_of_lt_of_le hl.1 g4.1.next
    have st : SameS _ ((child g .pre p.1 p.2.toFn e (s.effs e).cnt s).1.effs s.next) := st
    generalize (child g .pre p.1 p.2.toFn e (s.effs e).cnt s).1 = s1 at h1 st hlog hels hnx ⊢
    obtain ⟨r', s', a, b, c, d⟩ := ih e _ s1 h1.2 (h1.live he) ((h1.1.stat e he.1).kind.trans hk)
    refine ⟨r', s', a, h1.seq w b he, c.trans hels, fun q hq => ?_⟩
    have ext : ∀ v, RunIn v s s1 → RunIn v s s' := by
      rintro v ⟨l, x, y⟩
      obtain ⟨l', x', _⟩ := b.1.log
      exact ⟨l ++ l', by rw [x', x, List.append_assoc], List.mem_append_left _ y⟩
    rcases List.mem_cons.mp hq with hq | hq
    · subst hq
      have st2 := st.trans (b.1.stat s.next hnx)
      exact ⟨s.next, Nat.le_refl _, Nat.lt_of_lt_of_le hnx b.1.next, st2.kind, st2.nm, st2.parent, st2.fn, ext _ hlog⟩
    · obtain ⟨v, v1, v2, v3, v4, v5, v6, l, x, y⟩ := d q hq
      obtain ⟨l0, x0, _⟩ := h1.1.log
      exact ⟨v, Nat.le_trans h1.1.next v1, v2, v3, v4, v5, v6, l0 ++ l, by rw [x, x0, List.append_assoc], List.mem_append_right _ y⟩

/-! ### Requirement pre-sees-old-dom -/

theorem sib_prec {s : St V X} (w : WF s) {o a b : Nat} (ha : a < s.next) (hb : b < s.next) (hpa : (s.effs a).parent = some o)
    (hpb : (s.effs b).parent = some o) : Prec (s.effs a).path (s.effs b).path ↔ (s.effs a).key < (s.effs b).key := by
  rw [(w.par a ha o hpa).2.1, (w.par b hb o hpb).2.1]
  constructor
  · intro h
    rcases Nat.lt_trichotomy (s.effs a).key (s.effs b).key with h' | h' | h'
    · exact h'
    · rw [h'] at h; exact absurd h (Prec.irrefl _)
    · exact absurd h (Left.sib (s.effs o).path [] [] h').prec.asymm
  · exact fun h => (Left.sib (s.effs o).path [] [] h).prec

theorem effOps_script (pre : Bool) (l : List (Nat × UFn V X)) :
    effOps (scriptOps pre l) = l.map (fun p => (ukind pre, p.1, p.2.toFn)) := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [scriptOps, List.map_cons, effOps] at ih ⊢; rw [ih]

theorem effOps_els (l : List (Nat × Sig)) : effOps (l.map (fun p => (TOp.elem p.1 default : TOp V X))) = [] := by
  induction l with
  | nil => rfl
  | cons p l ih => simpa [effOps] using ih

/-- The template effect of a component, if its template has an expression. -/
def tplOp (els : List (Nat × Sig)) (tn : Nat) : List (Kd × Nat × Fn V X) := if els.isEmpty then [] else [(.render, tn, tplFn els)]

/-- The effects of a component, in the order of their creation: the `$effect.pre`s of the script, the effects of the child
  components and blocks of the template, the template effect, the `$effect`s of the script. -/
theorem effOps_comp (pres : List (Nat × UFn V X)) (els : List (Nat × Sig)) (items : Items V X) (tn : Nat) (users : List (Nat × UFn V X)) :
    effOps (compile (.mk pres els items tn users)) = pres.map (fun p => (.pre, p.1, p.2.toFn)) ++ (effOps (compileItems items) ++
      (tplOp els tn ++ users.map (fun p => (.user, p.1, p.2.toFn)))) := by
  have h : effOps (if els.isEmpty then ([] : List (TOp V X)) else [.eff .render tn (tplFn els)]) = tplOp els tn := by
    unfold tplOp; split <;> rfl
  rw [compile, effOps_append, effOps_append, effOps_append, effOps_append, effOps_script, effOps_script, effOps_els, h]
  rfl

/-- The branch states of a batch keep the order of the components at every visit. -/
theorem visit_blt (hg : g.Acyclic) (n : Nat) {r : St V X} (i : RJ g r) (hd : BLT r) {e : Nat} {se : St V X} (h : (e, se) ∈ rtrace g n r) : BLT se := by
  obtain ⟨ti, _⟩ := rtrav_go hg n i
  exact (trav_blt hg n [0] _ ti (round_blt hg n i hd).1).2 e se h

/-- **A pre effect sees the DOM of its component as it was before the traversal** ([[ref:reactivity.effect.pre-sees-old-dom]]). The
  branch `o`, which exists at the start of the traversal, instantiates a component: its function is that of a template (`A`, `B`
  are what is around the component there: `compile` puts a child component into the branch of its parent). `e` is one of the
  effects of the top-level `$effect.pre`s of the component (or an effect before them), visited in the state `se`. Then:
  * the elements named `n` of the branch have the texts that they had at the start of the traversal (if `A` has not set texts
    with that name: a name stands for one element of one component);
  * the effects of the component that come after its `$effect.pre`s (its template effect, its blocks, those of its child
    components) are not visited before `e`. -/
theorem pre_sees_old (hg : g.Acyclic) (n : Nat) {r : St V X} (i : RJ g r) (hd : BLT r) {o : Nat} (ho : o < r.next) (hk : (r.effs o).kind = .branch)
    {A B : List (TOp V X)} {pres : List (Nat × UFn V X)} {els : List (Nat × Sig)} {items : Items V X} {tn : Nat} {users : List (Nat × UFn V X)}
    (hf : (r.effs o).fn = toFn (A ++ (compile (.mk pres els items tn users) ++ B)))
    {e : Nat} {se : St V X} {l1 l2 : List (Nat × St V X)} (h : rtrace g n r = l1 ++ (e, se) :: l2) (hp : (se.effs e).parent = some o)
    (hke : (se.effs e).key < (effOps A).length + pres.length) :
    (∀ m, (∀ q ∈ effOps A, q.2.2.Quiet m) → txt se o m = txt r o m) ∧
    ∀ t < se.next, (se.effs t).parent = some o → (effOps A).length + pres.length ≤ (se.effs t).key → ∀ st, (t, st) ∉ l1 := by
  obtain ⟨ti, _⟩ := rtrav_go hg n i
  have hm : (e, se) ∈ trace g n ([0], resolve r) := by
    show _ ∈ rtrace g n r
    rw [h]; exact List.mem_append_right _ List.mem_cons_self
  have m := resolve_mk i
  have ho' : o < (resolve r).next := by rw [m.next]; exact ho
  have st := trace_stat hg ti hm
  have so := (st.2.2.2 o ho').1
  have ko : (se.effs o).kind = .branch := so.kind.trans ((m.same o).kind.trans hk)
  have fo : (se.effs o).fn = toFn (A ++ (compile (.mk pres els items tn users) ++ B)) := so.fn.trans ((m.same o).fn.trans hf)
  have hos : o < se.next := Nat.lt_of_lt_of_le ho' st.2.2.1
  have blt := visit_blt hg n i hd hm o hos ko _ fo
  constructor
  · intro a hA
    have := trace_txt hg (o := o) (n := a) n [0] (resolve r) ti e se hm ho' (fun so' hs hR => ?_) (fun t ht hpt hq hprec => ?_)
    · rw [this]; exact txt_of (by rw [resolve_eq i]) o a
    · have s2 := trace_stat hg ti hs
      exact hR.2.1 ((s2.2.2.2 o ho').1.kind.trans ((m.same o).kind.trans hk))
    · have hlt := (sib_prec st.1 ht st.2.1 hpt hp).mp hprec
      have hb := blt t ht hpt
      rw [effOps_append] at hb
      by_cases hka : (se.effs t).key < (effOps A).length
      · rw [List.getElem?_append_left hka] at hb
        exact hq (hA _ (List.mem_of_getElem? hb))
      · rw [List.getElem?_append_right (by omega), effOps_append, effOps_comp, List.append_assoc, List.getElem?_append_left (by simp; omega)] at hb
        obtain ⟨p, _, hp'⟩ := List.mem_map.mp (List.mem_of_getElem? hb)
        injection hp' with _ hp'
        injection hp' with _ hp'
        rw [← hp'] at hq
        exact hq (p.2.quiet a)
  · intro t ht hpt hkt st' hin
    have ho2 := trace_order hg n [0] _ ti
    have h : trace g n ([0], resolve r) = l1 ++ (e, se) :: l2 := h
    have m2 : (t, st') ∈ trace g n ([0], resolve r) := by rw [h]; exact List.mem_append_left _ hin
    rw [h] at ho2
    have hh := (List.pairwise_append.mp ho2).2.2 _ hin _ List.mem_cons_self
    obtain ⟨_, _, _, _, n1, p1⟩ := trace_fin hg ti hm
    obtain ⟨_, _, _, _, n2, p2⟩ := trace_fin hg ti m2
    have s2 := (trace_stat hg ti m2).2.1
    dsimp only at hh
    rw [← ((p2 t (Nat.lt_of_lt_of_le s2 n2)).2 s2).path, ((p1 t (Nat.lt_of_lt_of_le ht n1)).2 ht).path] at hh
    have := (sib_prec st.1 ht st.2.1 hpt hp).mp hh
    omega

/-- What an effect reads from the document (`look`, the text of the element with a name): the text of `txt`, if the name stands
  for an element of the branch `o` that is in the document. -/
theorem look_txt {s : St V X} {o n : Nat} (h : ∀ x ∈ s.els, x.lab = n → x.own = o) (hv : visible s o = true) : look s n = (txt s o n).head? := by
  unfold look txt
  generalize s.els = l at h
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.find?_cons, List.filter_cons]
    have ih := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases hx : x.lab = n
    · have ho := h x List.mem_cons_self hx
      simp [hx, ho, hv]
    · have h1 : (x.lab == n) = false := by simpa using hx
      rw [h1, Bool.false_and, Bool.and_false]
      exact ih

/-! ### Requirement inv.effect-order: child components first -/

/-- **The effects of a child component come before the top-level effects of its parent** ([[ref:reactivity.inv.effect-order]]). The
  branch `o` instantiates a component, `c` is an effect that the child components and blocks of its template create there, and `u` is
  one of the effects of its top-level `$effect`s. Then every effect `x` below `c` (and `c` itself), so every effect of a child
  component, comes before `u` in tree order, in which `user_order` runs the user effects; and the records of `c` and `u` are
  those that the template says. -/
theorem children_first {s : St V X} (w : WF s) (hd : BLT s) {o : Nat} (ho : o < s.next) (hk : (s.effs o).kind = .branch)
    {A B : List (TOp V X)} {pres : List (Nat × UFn V X)} {els : List (Nat × Sig)} {items : Items V X} {tn : Nat} {users : List (Nat × UFn V X)}
    (hf : (s.effs o).fn = toFn (A ++ (compile (.mk pres els items tn users) ++ B)))
    {c u x j k : Nat} (hc : c < s.next) (hu : u < s.next) (hpc : (s.effs c).parent = some o) (hpu : (s.effs u).parent = some o)
    (hj : (s.effs c).key = (effOps A).length + (pres.length + j)) (hj' : j < (effOps (compileItems items)).length)
    (hk' : (s.effs u).key = (effOps A).length + (pres.length + ((effOps (compileItems items)).length + ((tplOp (V := V) (X := X) els tn).length + k))))
    (hku : k < users.length) (hx : x < s.next) (ha : Anc s c x) :
    Prec (s.effs x).path (s.effs u).path ∧ (effOps (compileItems items))[j]? = some ((s.effs c).kind, (s.effs c).nm, (s.effs c).fn) ∧
      (users[k]?).map (fun p => (Kd.user, p.1, p.2.toFn)) = some ((s.effs u).kind, (s.effs u).nm, (s.effs u).fn) := by
  have hb := hd o ho hk _ hf
  have b1 := hb c hc hpc
  have b2 := hb u hu hpu
  rw [effOps_append, effOps_append, effOps_comp] at b1 b2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q, hq, _⟩ := ha.path w hx
    rw [hq, (w.par c hc o hpc).2.1, (w.par u hu o hpu).2.1, List.append_assoc]
    exact (Left.sib (s.effs o).path q [] (by omega)).prec
  · rw [hj, List.getElem?_append_right (by omega), List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_right (by simp only [List.length_map]; omega),
      List.getElem?_append_left (by simp only [List.length_map]; omega)] at b1
    rw [← b1]; congr 1; simp only [List.length_map]; omega
  · rw [hk', List.getElem?_append_right (by omega), List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_right (by simp only [List.length_map]; omega), List.getElem?_append_right (by simp only [List.length_map]; omega),
      List.getElem?_append_right (by simp only [List.length_map]; omega)] at b2
    rw [← b2, List.getElem?_map]
    congr 2
    simp only [List.length_map]; omega

end SvelteReactivity.Pkg07Reactivity07
