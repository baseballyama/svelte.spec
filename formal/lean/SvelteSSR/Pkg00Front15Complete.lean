/-
  Annex D.7 (SvelteSSR), work package 00-front-15: the renderer renders everything that the document specifies
  (`exec_complete`): a step to which `Spec` gives a result ends with that result, for every bound that is large enough.
  So `Spec` gives a component at most one HTML text (`Pkg00Front15Profile.lean`).
-/
import SvelteSSR.Pkg00Front15Sound

namespace SvelteSSR.Pkg00Front15

open SvelteCore SvelteRender SvelteSSR
open SvelteSSR.Pkg11Bindings04 (BItem BExpr BCtx Start Sel childSel)

set_option autoImplicit false

variable {V σ : Type} {P : Prog} {H : Host V σ} {M : Markers} [OkMarkers M]

/-- From some bound on, the renderer ends the step `j` in the state `w` with the result `res` and the state `w'`. -/
def Ends (P : Prog) (H : Host V σ) (M : Markers) (sel : Option (Sel V)) (j : Job V) (w : World σ) (res : Res V)
    (w' : World σ) : Prop :=
  ∃ N, ∀ n, N ≤ n → ∀ m : Mem V σ, m.w = w → m.sel = sel → Meets H.plain m (exec P H M n j m) res w'

omit [OkMarkers M] in
theorem ends0 {sel : Option (Sel V)} {j : Job V} {w : World σ} {res : Res V} {w' : World σ}
    (h : ∀ rec (m : Mem V σ), m.w = w → m.sel = sel → Meets H.plain m (step P H M rec j m) res w') :
    Ends P H M sel j w res w' :=
  ⟨1, fun n hn m hw hs => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact h _ m hw hs⟩

/-- What a step may assume of a nested step. -/
def Sub (H : Host V σ) (rec : Job V → Mem V σ → Ret V σ) (sel : Option (Sel V)) (j : Job V) (w : World σ) (res : Res V)
    (w' : World σ) : Prop := ∀ m : Mem V σ, m.w = w → m.sel = sel → Meets H.plain m (rec j m) res w'

omit [OkMarkers M] in
theorem ends1 {sel sel1 : Option (Sel V)} {j j1 : Job V} {w w1 : World σ} {res r1 : Res V} {w' w1' : World σ}
    (i : Ends P H M sel1 j1 w1 r1 w1')
    (h : ∀ rec, Sub H rec sel1 j1 w1 r1 w1' → ∀ m : Mem V σ, m.w = w → m.sel = sel →
      Meets H.plain m (step P H M rec j m) res w') : Ends P H M sel j w res w' := by
  obtain ⟨N, i⟩ := i
  refine ⟨N + 1, fun n hn m hw hs => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact h _ (i n (by omega)) m hw hs

omit [OkMarkers M] in
theorem ends2 {sel sel1 sel2 : Option (Sel V)} {j j1 j2 : Job V} {w w1 w2 : World σ} {res r1 r2 : Res V}
    {w' w1' w2' : World σ} (i : Ends P H M sel1 j1 w1 r1 w1') (i' : Ends P H M sel2 j2 w2 r2 w2')
    (h : ∀ rec, Sub H rec sel1 j1 w1 r1 w1' → Sub H rec sel2 j2 w2 r2 w2' → ∀ m : Mem V σ, m.w = w → m.sel = sel →
      Meets H.plain m (step P H M rec j m) res w') : Ends P H M sel j w res w' := by
  obtain ⟨N, i⟩ := i
  obtain ⟨N', i'⟩ := i'
  refine ⟨N + N' + 1, fun n hn m hw hs => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact h _ (i n (by omega)) (i' n (by omega)) m hw hs

theorem Tr.meetsI {pl : Str → Str} {m1 m : Mem V σ} {T : Ret V σ → Ret V σ} (h : Tr pl m1 m T id) {r : Ret V σ}
    {res : Res V} {w' : World σ} (hr : Meets pl m1 r res w') : Meets pl m (T r) res w' :=
  Res.map_id res ▸ h.meets hr

theorem Meets.done {pl : Str → Str} {m m' : Mem V σ} {w w' : World σ} {o : Out} (g : Good pl { m with w := w } m' o)
    (h : m'.w = w') : Meets pl m (done m') (.ok o) w' := ⟨h, g.world⟩

/-- A block. -/
theorem Sub.block {rec : Job V → Mem V σ → Ret V σ} {sel : Option (Sel V)} {j : Job V} {w w' : World σ} {res : Res V}
    (h : Sub H rec sel j w res w') {m : Mem V σ} (b : Branch) (hs : m.sel = sel) :
    Meets H.plain m (block M b { m with w := w } (rec j)) res w' :=
  (tr_block H.plain m w (M.opening b) M.close).meetsI (h _ (mark_w _ _) ((mark_sel _ _).trans hs))

/-- A nested step without anything around it. -/
theorem Sub.here {rec : Job V → Mem V σ → Ret V σ} {sel : Option (Sel V)} {j : Job V} {w w' : World σ} {res : Res V}
    (h : Sub H rec sel j w res w') {m : Mem V σ} (hs : m.sel = sel) : Meets H.plain m (rec j { m with w := w }) res w' :=
  (tr_id H.plain m w).meetsI (h { m with w := w } rfl hs)

/-- A second step after one that ended with the output `a`. -/
theorem Meets.app {pl : Str → Str} {m m1 : Mem V σ} {r : Ret V σ} {a : Out} {res : Res V} {w' : World σ}
    (g : Good pl m m1 a) (h : Meets pl m1 r res w') : Meets pl m r (res.map a.app) w' :=
  Tr.meets (T := id) ⟨fun _ _ => rfl, fun _ _ g' => ⟨_, rfl, rfl, g.trans g'⟩⟩ h

theorem mjo {α : Type} {x : Mo σ V α} {m m0 : Mem V σ} {f : α → Mem V σ → Ret V σ} {a : α} {s : σ} {pl : Str → Str}
    {res : Res V} {w' : World σ} (h : x m.w.st = (.ok a, s)) (k : Meets pl m0 (f a (m.put s)) res w') :
    Meets pl m0 (js x m f) res w' := by rw [js_ok h]; exact k

theorem mje {α : Type} {x : Mo σ V α} {m m0 : Mem V σ} {f : α → Mem V σ → Ret V σ} {v : V} {s : σ} {pl : Str → Str}
    (h : x m.w.st = (.error (.js v), s)) : Meets pl m0 (js x m f) (.throw v) (m.w.put s) := by
  rw [js_err h]; exact ⟨rfl, rfl⟩

theorem boundary_step {rec : Job V → Mem V σ → Ret V σ} {own : Nat} {sc : Scope V} {p f : SProp} {ks : List Nd} {m : Mem V σ}
    {fv pv : Option V} {s s' : σ} (h : sprop H own sc f m.w.st = (.ok fv, s)) (h' : sprop H own sc p s = (.ok pv, s'))
    {res : Res V} {w' : World σ} (i : Sub H rec m.sel (inner H own sc ks pv) (m.w.put s') res w') :
    ∃ m1 : Mem V σ, m1.w = w' ∧ (match res with
      | .ok o => Good H.plain m m1 o ∧
        step P H M rec (.node own sc (.boundary p f ks)) m = done (m1.mark M.close)
      | .throw e => step P H M rec (.node own sc (.boundary p f ks)) m = (match handler H fv with
        | none => (some (.js e), { m with w := w' })
        | some (g, tr) => js (tr e) { m with w := w' } fun u m =>
          block M .boundaryFailed m (rec (.call g [u, H.S.noop])))) := by
  have k := i (({ m with w := m.w.put s' } : Mem V σ).mark (M.opening .boundary)) (mark_w _ _) (mark_sel _ _)
  have e : step P H M rec (.node own sc (.boundary p f ks)) m = match rec (inner H own sc ks pv)
        (({ m with w := m.w.put s' } : Mem V σ).mark (M.opening .boundary)) with
      | (none, m1) => done (m1.mark M.close)
      | (some (.js e), m1) => match handler H fv with
        | none => (some (.js e), { m with w := m1.w })
        | some (g, tr) => js (tr e) { m with w := m1.w } fun u m => block M .boundaryFailed m (rec (.call g [u, H.S.noop]))
      | (some e, m1) => (some e, m1) := by
    unfold step node
    simp only []
    rw [js_ok h, js_ok (m := m.put s) h']
    rfl
  rw [e]
  cases res with
  | ok o =>
    obtain ⟨k1, k2, g⟩ := k.ok
    refine ⟨_, k2, Good.markL g |>.world, ?_⟩
    rw [k1]
  | throw u =>
    obtain ⟨k1, k2⟩ := k.throw
    refine ⟨_, k2, ?_⟩
    rw [k1]
    simp only [k2]

/-- **What is specified is rendered** (conformance.profile.ssr): if `Spec` gives the result `res` for a step, the renderer
    ends that step with `res` for every bound from some number on, whatever the markers (comments that can be written) and the text before it are. -/
theorem exec_complete {sel : Option (Sel V)} {j : Job V} {w : World σ} {res : Res V} {w' : World σ}
    (h : Spec P H sel j w res w') : Ends P H M sel j w res w' := by
  induction h with
  | frag_throw h => exact ends0 fun rec m hw hs => by subst hw hs; exact mje h
  | frag h _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    refine mjo h ?_
    rw [hoist_order]
    exact i.here hs
  | nil => exact ends0 fun rec m hw hs => .done (w := m.w) (Good.refl _ _) hw
  | cons_throw _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    obtain ⟨k, k2⟩ := (i m hw hs).throw
    show Meets _ m (next (rec _ m) _) _ _
    rw [k]
    exact ⟨k2, rfl⟩
  | cons _ _ ih ih' =>
    refine ends2 ih ih' fun rec i i' m hw hs => ?_
    obtain ⟨k, k2, g⟩ := (i m hw hs).ok
    show Meets _ m (next (rec _ m) _) _ _
    rw [k]
    exact Meets.app g (i' _ k2 (g.sel.trans hs))
  | @quiet sel own sc n w h =>
    refine ends0 fun rec m hw hs => ?_
    cases n <;> first | exact .done (w := m.w) (Good.refl _ _) hw | cases h
  | text_throw h => exact ends0 fun rec m hw hs => by subst hw hs; exact mje h
  | text h =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    exact mjo h <| .done (w := m.w.put _) (good_emit (adds_txt _ _ _)) rfl
  | comment => exact ends0 fun rec m hw hs => .done (w := m.w) (good_comment _ _ _) ((mark_w _ _).trans hw)
  | html_throw h => exact ends0 fun rec m hw hs => by subst hw hs; exact mje h
  | html h =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    refine mjo h <| .done (w := m.w.put _) (Good.markL ((good_markup _).markR M.close)) ?_
    simp only [mark_w, Mem.markup, Mem.emit]; rfl
  | elem _ ih => exact ends1 ih fun rec i m hw hs => by subst hw; exact i.here hs
  | dyn_throw h => exact ends0 fun rec m hw hs => by subst hw hs; exact mje h
  | dyn_none h hv =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    refine mjo h ?_
    simp only [hv, Bool.false_eq_true, ite_false]
    exact .done (w := m.w.put _) (Good.markL (good_mark _ _ M.close)) (by simp only [mark_w]; rfl)
  | dyn_tag h hv h' =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    refine mjo h ?_
    simp only [hv, ite_true]
    exact mje (m := m.put _) h'
  | dyn h hv h' _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    refine mjo h ?_
    simp only [hv, ite_true]
    exact mjo (m := m.put _) h' <| i.block _ hs
  | tag_throw h => exact ends0 fun rec m hw hs => by subst hw hs; exact mje h
  | void h hk =>
    refine ends0 fun rec m hw hs => ?_
    subst hw hs
    refine mjo h ?_
    simp only [hk]
    refine .done (w := m.w.put _) (good_void _ _ _ (kids_void.mpr hk)) ?_
    rw [element_emit]; rfl
  | given h hk =>
    refine ends0 fun rec m hw hs => ?_
    subst hw hs
    refine mjo h ?_
    simp only [hk]
    refine .done (w := m.w.put _) (good_given H.plain _ _ _ _ (not_void (by rw [hk]; exact nofun))) ?_
    rw [element_emit]; rfl
  | parts_throw h hk h' =>
    refine ends0 fun rec m hw hs => ?_
    subst hw hs
    refine mjo h ?_
    simp only [hk]
    exact mje (m := m.put _) h'
  | parts h hk h' =>
    refine ends0 fun rec m hw hs => ?_
    subst hw hs
    refine mjo h ?_
    simp only [hk]
    refine mjo (m := m.put _) h' ?_
    refine .done (w := (m.w.put _).put _) (good_text _ _ _ _ (not_void (by rw [hk]; exact nofun))) ?_
    rw [element_emit]; rfl
  | @plain sel own sc ns name d items hash kids w t s r w' h hk _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw hs
    refine mjo h ?_
    simp only [hk]
    exact (tr_plain H.plain m (m.w.put s) ns name.toList _ (not_void (by rw [hk]; exact nofun))).meets (i _ rfl rfl)
  | @nodes sel own sc ns name d items hash kids w t s r w' h hk _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw hs
    refine mjo h ?_
    simp only [hk]
    exact (tr_nodes H.plain m (m.w.put s) (childSel H.S name t m.sel) ns name.toList _ (kids_nodes hk)).meets (i _ rfl rfl)
  | if_throw h => exact ends0 fun rec m hw hs => by subst hw hs; exact mje h
  | if_true h hv _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    refine mjo h ?_
    simp only [hv, ite_true]
    exact i.block _ hs
  | if_false h hv _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    refine mjo h ?_
    simp only [hv, Bool.false_eq_true, ite_false]
    exact i.block _ hs
  | each_throw h => exact ends0 fun rec m hw hs => by subst hw hs; exact mje h
  | each_list h h' =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    refine mjo h ?_
    exact mje (m := m.put _) h'
  | each_else h h' _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    refine mjo h ?_
    exact mjo (m := m.put _) h' <| i.block _ hs
  | each h h' _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    refine mjo h ?_
    exact mjo (m := m.put _) h' <| i.block _ hs
  | rows_nil => exact ends0 fun rec m hw hs => .done (w := m.w) (Good.refl _ _) hw
  | rows_bind h => exact ends0 fun rec m hw hs => by subst hw hs; exact mje h
  | @rows_throw sel own sc c i b x xs j w sc' s v w' h _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    refine mjo h ?_
    obtain ⟨k, k2⟩ := (i (m.put s) rfl hs).throw
    rw [k]
    exact ⟨k2, rfl⟩
  | @rows sel own sc c i b x xs j w sc' s a w1 r w2 h _ _ ih ih' =>
    refine ends2 ih ih' fun rec i i' m hw hs => ?_
    subst hw
    refine mjo h ?_
    obtain ⟨k, k2, g⟩ := (i (m.put s) rfl hs).ok
    rw [k]
    have g := (Good.world g).markR M.sep
    exact Meets.app g (i' _ ((mark_w _ _).trans k2) (g.sel.trans hs))
  | key _ ih => exact ends1 ih fun rec i m hw hs => by subst hw; exact i.block _ hs
  | await_throw h => exact ends0 fun rec m hw hs => by subst hw hs; exact mje h
  | await_call h hv h' =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    refine mjo h ?_
    simp only [hv, ite_true]
    exact mje (m := m.put _) h'
  | await_pending h hv h' _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    refine mjo h ?_
    simp only [hv, ite_true]
    exact mjo (m := m.put _) h' <| i.block _ hs
  | await_bind h hv h' =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    refine mjo h ?_
    simp only [hv, Bool.false_eq_true, ite_false]
    exact mje (m := m.put _) h'
  | await_then h hv h' _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    refine mjo h ?_
    simp only [hv, Bool.false_eq_true, ite_false]
    exact mjo (m := m.put _) h' <| i.block _ hs
  | debug_throw h => exact ends0 fun rec m hw hs => by subst hw hs; exact mje h
  | debug_log h h' =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    refine mjo h ?_
    exact mje (m := m.put _) h'
  | debug h h' =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    refine mjo h ?_
    exact mjo (m := m.put _) h' <| .done (w := (m.w.put _).put _) (Good.refl _ _) rfl
  | render_throw h => exact ends0 fun rec m hw hs => by subst hw hs; exact mje h
  | render_none h =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    exact mjo h <| .done (w := m.w.put _) (good_mark _ _ _) (mark_w _ _)
  | render h _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    exact mjo h <| i.block _ hs
  | call_bind hv hd h =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    unfold step
    simp only [hv, hd]
    exact mje h
  | call hv hd h _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    unfold step
    simp only [hv, hd]
    exact mjo h <| i.here hs
  | raw_throw hv hf h =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    unfold step
    simp only [hv, hf]
    exact mje h
  | raw hv hf h =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    unfold step
    simp only [hv, hf]
    refine mjo h <| .done (w := m.w.put _) (Good.markL ((good_markup _).markR M.close)) ?_
    simp only [mark_w, Mem.markup, Mem.emit]; rfl
  | call_not hv hf =>
    refine ends0 fun rec m hw hs => ?_
    unfold step
    simp only [hv, hf]
    exact ⟨hw, rfl⟩
  | comp_name h => exact ends0 fun rec m hw hs => by subst hw hs; exact mje h
  | comp_none h =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    exact mjo h <| .done (w := m.w.put _) (good_mark _ _ _) (mark_w _ _)
  | comp_props h h' =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    refine mjo h ?_
    exact mje (m := m.put _) h'
  | comp h h' _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    refine mjo h ?_
    exact mjo (m := m.put _) h' <| i.block _ hs
  | slot_throw h => exact ends0 fun rec m hw hs => by subst hw hs; exact mje h
  | slot h hc _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    refine mjo h ?_
    simp only [hc]
    exact i.block _ hs
  | slot_none h hc _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    refine mjo h ?_
    simp only [hc]
    exact i.block _ hs
  | wrap_throw h => exact ends0 fun rec m hw hs => by subst hw hs; exact mje h
  | @wrap sel own sc g ps ks w ds s r w' h _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw hs
    exact mjo h <| (tr_wrap H.plain m (m.w.put s) g ds).meets (i _ rfl rfl)
  | script_throw hd h =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    unfold step
    simp only [hd]
    exact mje (m := { m with w := m.w.enter _ _ }) h
  | @inst_throw sel cid ps own psc bs w d sc s v w' hd h _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    unfold step
    simp only [hd]
    refine mjo (m := { m with w := m.w.enter cid d.css.isSome }) h ?_
    obtain ⟨k, k2⟩ := (i (({ m with w := m.w.enter cid d.css.isSome } : Mem V σ).put s) rfl hs).throw
    rw [k]
    exact ⟨k2, rfl⟩
  | @after_throw sel cid ps own psc bs w d sc s o w' v s' hd h _ h' ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    unfold step
    simp only [hd]
    refine mjo (m := { m with w := m.w.enter cid d.css.isSome }) h ?_
    obtain ⟨k, k2, g⟩ := (i (({ m with w := m.w.enter cid d.css.isSome } : Mem V σ).put s) rfl hs).ok
    rw [k]
    subst k2
    simp only [next]
    exact mje h'
  | @inst sel cid ps own psc bs w d sc s o w' on s' hd h _ h' ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    unfold step
    simp only [hd]
    refine mjo (m := { m with w := m.w.enter cid d.css.isSome }) h ?_
    obtain ⟨k, k2, g⟩ := (i (({ m with w := m.w.enter cid d.css.isSome } : Mem V σ).put s) rfl hs).ok
    rw [k]
    subst k2
    simp only [next]
    refine mjo h' ?_
    exact ⟨rfl, ⟨g.sel, g.rc, g.out, g.head, g.title⟩⟩
  | @tmpl_throw sel own sc b w v w' _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    obtain ⟨k, k2⟩ := (i { m with w := m.w.fresh own } rfl hs).throw
    unfold step
    simp only []
    rw [k]
    exact ⟨k2, rfl⟩
  | @tmpl sel own sc b w o w' _ hd ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw
    obtain ⟨k, k2, g⟩ := (i { m with w := m.w.fresh own } rfl hs).ok
    unfold step
    simp only []
    rw [k]
    simp only [next, k2, List.contains_iff_mem, hd, ite_false]
    exact .done (w := m.w.fresh own) g k2
  | @again sel own sc b w o w1 r w2 _ hd _ ih ih' =>
    refine ends2 ih ih' fun rec i i' m hw hs => ?_
    subst hw
    obtain ⟨k, k2, g⟩ := (i { m with w := m.w.fresh own } rfl hs).ok
    unfold step
    simp only []
    rw [k]
    simp only [next, k2, List.contains_iff_mem, hd, ite_true]
    exact i'.here hs
  | failed_throw h => exact ends0 fun rec m hw hs => by subst hw hs; exact mje h
  | pending_throw h h' =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    refine mjo h ?_
    exact mje (m := m.put _) h'
  | boundary h h' _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw hs
    obtain ⟨m1, k1, g, k⟩ := boundary_step (P := P) (M := M) h h' i
    rw [k]
    exact .done (w := m.w) (g.markR _) ((mark_w _ _).trans k1)
  | rethrow h h' _ hh ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw hs
    obtain ⟨m1, k1, k⟩ := boundary_step (P := P) (M := M) h h' i
    simp only [hh] at k
    rw [k]
    exact ⟨rfl, rfl⟩
  | @transform_throw sel own sc p f ks w fv s pv s' e w' g tr u s2 h h' _ hh h2 ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    subst hw hs
    obtain ⟨m1, k1, k⟩ := boundary_step (P := P) (M := M) h h' i
    simp only [hh] at k
    rw [k]
    exact mje (m := { m with w := w' }) h2
  | @failed sel own sc p f ks w fv s pv s' e w' g tr u s2 r w2 h h' _ hh h2 _ ih ih' =>
    refine ends2 ih ih' fun rec i i' m hw hs => ?_
    subst hw hs
    obtain ⟨m1, k1, k⟩ := boundary_step (P := P) (M := M) h h' i
    simp only [hh] at k
    rw [k]
    exact mjo (m := { m with w := w' }) h2 <| i'.block _ rfl
  | head _ ih =>
    refine ends1 ih fun rec i m hw hs => ?_
    exact (tr_head H.plain m _ _).meets (i _ hw rfl)
  | title_throw h => exact ends0 fun rec m hw hs => by subst hw hs; exact mje h
  | title h =>
    refine ends0 fun rec m hw hs => ?_
    subst hw
    exact mjo h <| .done (w := m.w) ⟨rfl, rfl, ⟨[], adds_nil _ _, (List.append_nil _).symm⟩,
      ⟨[], adds_nil _ _, (List.append_nil _).symm⟩, rfl⟩ rfl

end SvelteSSR.Pkg00Front15
