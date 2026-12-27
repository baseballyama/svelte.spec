/-
  Annex D.7 (SvelteSSR), work package 00-front-15: the object that `render` of `svelte/server` returns
  (conformance.profile.ssr, sec-render, sec-render-result, sec-rendercomponent, sec-ssr-output).

  * `render_profile`: the `body` and the `head` of a result, read or awaited, are the HTML that `Spec` gives for the
    component and for the content of its `svelte:head` elements;
  * `render_total`: a component to which `Spec` gives an output has such a result;
  * `render_throws`, `render_await_invalid`, `render_error`: when a render fails, and with which exception;
  * `spec_det`: `Spec` gives a component at most one output.
-/
import SvelteSSR.Pkg00Front15Complete

namespace SvelteSSR.Pkg00Front15

open SvelteCore SvelteRender SvelteSSR
open SvelteSSR.Pkg11Bindings04 (BItem BExpr BCtx Start Sel childSel)

set_option autoImplicit false

variable {V σ T : Type}

/-! ## The object of `render` -/

/-- The title element of the head (svelte-head.title.server), none if no title element is rendered. -/
def titleN : Option Str → List N
  | none => []
  | some t => [.element .html "title".toList [] [] (txt t)]

/-- The `style` elements of the components with injected styles that were rendered (css.injected.server). -/
def styleN (P : Prog) (cids : List Nat) : List N :=
  cids.map fun c => .element .html "style".toList [] [] (txt (cssOf P c))

/-- The specified step of a render: an instance of the root component in a new state (sec-rendercomponent step 5). -/
def Renders (P : Prog) (H : Host V σ) (init : σ) (cid : Nat) (ps : List (String × V)) (r : Res V) (w : World σ) : Prop :=
  Spec P H none (.inst cid ps 0 [] []) { st := init } r w

/-- `res` is the result that the document specifies for the output `out` (sec-rendercomponent steps 12 to 14, ssr.output.body,
    ssr.output.order, ssr.output.markers): the text of `body` is the HTML of the nodes of the template, and the text of `head`
    is the script of the hydratable values, the HTML of the head content, of the last title, and of the styles; the
    implementation may add comments. -/
structure Is (P : Prog) (out : Out) (w : World σ) (script : Option (String × String)) (res : Api.RenderResult) : Prop where
  body : ∃ ys, Marks out.nodes ys ∧ res.body.toList = serL ys
  head : ∃ ys, Marks (out.heads ++ titleN out.title ++ styleN P w.styles) ys ∧
    res.head.toList = ((script.map (·.1)).getD "").toList ++ serL ys

/-- The property of the render result for a mode: what reading `head` and `body` uses, or what awaiting it gives. -/
def at_ {E : Type} (r : Api.ResultObj E) : Api.Mode → Except (Api.Exc E) Api.RenderResult
  | .sync => r.sync
  | .async => r.awaited

/-- The script of the hydratable values of a render (sec-rendercomponent step 7): only in an awaited render. -/
def scriptOf (Y : Api.Hydr T) (t : T) : Api.Mode → Except String (Option (String × String))
  | .sync => .ok none
  | .async => Y.serialize t

theorem serL_title (t : Option Str) : serL (titleN t) = titleOf [] t := by
  cases t with
  | none => rfl
  | some t =>
    have h : voidIn .html "title".toList = false := by decide
    have h' : rawIn .html "title".toList = false := by decide
    have h'' : dropsLF .html "title".toList = false := by decide
    simp only [titleN, serL, ser, h, h', guard, h'', serL_txt, titleOf]
    simp [openTag, closeTag, serAttrs]

theorem serL_styles (P : Prog) (cs : List Nat) :
    serL (styleN P cs) = (String.join (cs.map fun c => String.ofList (styleTag (cssOf P c)))).toList := by
  have h : voidIn .html "style".toList = false := by decide
  have h' : rawIn .html "style".toList = true := by decide
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [styleN, List.map_cons, serL, ser, h, h', rawText_txt, ite_true] at ih ⊢
    rw [ih]
    simp [String.join_cons, styleTag, openTag, closeTag, serAttrs]

variable (P : Prog) (M : Markers) (Hm : Api.Mode → Host V σ) (S0 : Start0 V σ T) (Y : Api.Hydr T)

theorem firstThrow_none {E : Type} : ∀ cs : List (Option E), Api.firstThrow cs = none ↔ ∀ c ∈ cs, c = none
  | [] => by simp [Api.firstThrow]
  | none :: cs => by simp [Api.firstThrow, firstThrow_none cs]
  | some e :: cs => by simp [Api.firstThrow]

theorem completion_eq (fuel cid : Nat) (ps : List (String × V)) (mo : Api.Mode) {m : Mem V σ}
    (h : content P M Hm S0 fuel cid ps mo = (none, m)) :
    ∃ r, (component P M Hm S0 fuel cid ps).run mo = .ok r ∧ r.hydratables = S0.table m.w.st ∧
      r.head = [String.ofList m.head] ∧ r.title = String.ofList m.title ∧
      r.body = [String.ofList (serL [.comment (M.opening .root)] ++ m.out ++ serL [.comment M.close])] ∧
      r.styles = (m.w.styles.map fun c => String.ofList (styleTag (cssOf P c))) ∧
      Api.completion Y (component P M Hm S0 fuel cid ps) mo =
        if mo = .sync ∧ S0.started m.w.st = true then .error (.svelte "await_invalid")
        else match scriptOf Y (S0.table m.w.st) mo with
          | .ok sc => .ok (r, sc)
          | .error c => .error (.svelte c) := by
  refine ⟨{
    head := [String.ofList m.head]
    body := [String.ofList (serL [.comment (M.opening .root)] ++ m.out ++ serL [.comment M.close])]
    title := String.ofList m.title
    styles := m.w.styles.map fun c => String.ofList (styleTag (cssOf P c))
    hydratables := S0.table m.w.st }, by simp only [component, h], rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases mo <;> simp only [Api.completion, component, h, scriptOf]
  · split <;> simp_all
  · simp
    cases Y.serialize (S0.table m.w.st) <;> rfl

/-- The result that the renderer makes of its buffers is the specified one. -/
theorem is_result [hM : OkMarkers M] {o : Api.RenderOpts} {m : Mem V σ} {out : Out} {w : World σ} (g : Good (Hm .sync).plain { w := w } m out)
    {r : Api.RunOut T} (h1 : r.head = [String.ofList m.head]) (h2 : r.title = String.ofList m.title)
    (h3 : r.body = [String.ofList (serL [.comment (M.opening .root)] ++ m.out ++ serL [.comment M.close])])
    (h4 : r.styles = (m.w.styles.map fun c => String.ofList (styleTag (cssOf P c)))) (sc : Option (String × String)) :
    Is P out m.w sc (Api.resultOf Y o r sc) := by
  obtain ⟨s, ⟨ys, k1, rfl⟩, k2⟩ := g.out
  obtain ⟨t, ⟨zs, k3, rfl⟩, k4⟩ := g.head
  have k2 : m.out = serL ys := k2
  have k4 : m.head = serL zs := k4
  have k5 : m.title = titleOf [] out.title := g.title
  constructor
  · refine ⟨.comment (M.opening .root) :: (ys ++ [.comment M.close]), .extra _ (hM.opening _) ?_, ?_⟩
    · simpa using k1.append (Marks.extra M.close hM.close .nil)
    · simp [Api.resultOf, h3, k2, serL, serL_append]
  · refine ⟨zs ++ titleN out.title ++ styleN P m.w.styles, (k3.append (Marks.refl _)).append (Marks.refl _), ?_⟩
    simp only [Api.resultOf, h1, h2, h4, k4, k5, serL_append, serL_title, serL_styles]
    simp

/-- Outside escapable raw text, `Good` does not depend on the text that markup shows. -/
theorem Good.anyPlain {pl pl' : Str → Str} {m m' : Mem V σ} {o : Out} (g : Good pl m m' o) (h : m.rc = false) :
    Good pl' m m' o := by
  obtain ⟨s, k, e⟩ := g.out
  exact ⟨g.sel, g.rc, ⟨s, by rw [h] at k ⊢; exact k, e⟩, g.head, g.title⟩

/-- `render` returns a render result, unless the `csp` option is invalid (sec-render, api.render.csp-invalid). -/
theorem render_returns (fuel cid : Nat) (ps : List (String × V)) (o : Api.RenderOpts)
    (hc : ¬(o.cspHash = true ∧ o.cspNonce = true)) :
    ∃ obj, render P M Hm S0 Y fuel cid ps o = .ok obj ∧
      ∀ mo, at_ obj mo = (Api.renderComponent Y (component P M Hm S0 fuel cid ps) o mo).1 := by
  refine ⟨_, by unfold render Api.renderApi; rw [ite_eq_right hc], fun mo => ?_⟩
  cases mo <;> rfl

/-- **The object that `render` returns** (conformance.profile.ssr): for every program with any constructs of the template
    language, every JavaScript code, choice of markers that hydration can use (`Markers.Spec`), component, props and options, a call of `render` returns an object; if
    reading it (mode sync) or awaiting it (mode async) gives a result, then the document specifies an output for the component
    (`Renders`), the `body` of the result is the HTML of its nodes, and the `head` is the HTML of the content of the
    `svelte:head` elements that were rendered, with the last title, the injected styles and the script of the hydratable
    values at their places (`Is`); no `onDestroy` callback threw, and a result that is read was given without asynchronous work. -/
theorem render_profile (hM : M.Spec) (fuel cid : Nat) (ps : List (String × V)) (o : Api.RenderOpts) {obj : Api.ResultObj (Err V)}
    (h : render P M Hm S0 Y fuel cid ps o = .ok obj) (mo : Api.Mode) {res : Api.RenderResult} (hr : at_ obj mo = .ok res) :
    ∃ out w sc, Renders P (Hm mo) S0.init cid ps (.ok out) w ∧ (∀ c ∈ S0.callbacks w.st, c = none) ∧
      (mo = .sync → S0.started w.st = false) ∧ scriptOf Y (S0.table w.st) mo = .ok sc ∧ Is P out w sc res := by
  have := okMarkers hM
  have hc : ¬(o.cspHash = true ∧ o.cspNonce = true) := by
    intro hc; unfold render Api.renderApi at h; rw [ite_eq_left hc] at h; cases h
  obtain ⟨obj', h1, h2⟩ := render_returns P M Hm S0 Y fuel cid ps o hc
  cases h1.symm.trans h
  rw [h2 mo] at hr
  obtain ⟨p, k1, k2, k3⟩ := Api.renderComponent_ok Y (component P M Hm S0 fuel cid ps) o mo res _ (Prod.ext hr rfl)
  cases e : content P M Hm S0 fuel cid ps mo with
  | mk x m =>
    cases x with
    | some x =>
      simp only [Api.completion, component, e] at k1
      split at k1 <;> cases k1
    | none =>
      obtain ⟨r, r1, r2, r3, r4, r5, r6, r7⟩ := completion_eq P M Hm S0 Y fuel cid ps mo e
      rw [r7] at k1
      split at k1
      · cases k1
      rename_i hst
      rcases exec_sound P (Hm mo) M fuel (.inst cid ps 0 [] []) { w := { st := S0.init } } with ⟨s, hs⟩ | ⟨out, s1, s2⟩
      · rw [show exec P (Hm mo) M fuel (.inst cid ps 0 [] []) { w := { st := S0.init } } = (none, m) from e] at hs
        cases hs
      · rw [show exec P (Hm mo) M fuel (.inst cid ps 0 [] []) { w := { st := S0.init } } = (none, m) from e] at s1 s2
        cases out with
        | throw v => exact s2.2.elim
        | ok out =>
          cases e2 : scriptOf Y (S0.table m.w.st) mo with
          | error c => rw [e2] at k1; cases k1
          | ok sc =>
            rw [e2] at k1
            cases k1
            refine ⟨out, m.w, sc, s1, ?_, fun hm => by simpa [hm] using hst, e2, ?_⟩
            · have := (firstThrow_none _).mp k2
              simp only [component, e, List.mem_map] at this
              intro c hc
              have := this _ ⟨c, hc, rfl⟩
              cases c with
              | none => rfl
              | some c => cases this
            · rw [k3]
              exact is_result P M Hm Y (s2.2.anyPlain rfl) r3 r4 r5 r6 sc

/-- **Every specified output is produced** (conformance.profile.ssr): if the document specifies an output for a component, the
    options are valid, no `onDestroy` callback throws, a render that is read starts no asynchronous work, and the hydratable values can be serialized, then from some bound on, the
    object that `render` returns has the result of that output, read or awaited. -/
theorem render_total (hM : M.Spec) (cid : Nat) (ps : List (String × V)) (o : Api.RenderOpts) (mo : Api.Mode) {out : Out} {w : World σ}
    {sc : Option (String × String)} (hc : ¬(o.cspHash = true ∧ o.cspNonce = true))
    (hp : (o.idPrefix.map Api.hasDashDash).getD false = false) (h : Renders P (Hm mo) S0.init cid ps (.ok out) w)
    (hd : ∀ c ∈ S0.callbacks w.st, c = none) (ha : mo = .sync → S0.started w.st = false) (hy : scriptOf Y (S0.table w.st) mo = .ok sc) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ obj res, render P M Hm S0 Y fuel cid ps o = .ok obj ∧ at_ obj mo = .ok res ∧
      Is P out w sc res := by
  have := okMarkers hM
  obtain ⟨N, hN⟩ := exec_complete (M := M) h
  refine ⟨N, fun fuel hf => ?_⟩
  obtain ⟨obj, h1, h2⟩ := render_returns P M Hm S0 Y fuel cid ps o hc
  obtain ⟨k1, k2, g⟩ := (hN fuel hf { w := { st := S0.init } } rfl rfl).ok
  revert k1 k2 g
  generalize e : exec P (Hm mo) M fuel (.inst cid ps 0 [] []) { w := { st := S0.init } } = r
  intro k1 k2 g
  rw [k1] at e
  obtain ⟨r', r1, r2, r3, r4, r5, r6, r7⟩ := completion_eq P M Hm S0 Y fuel cid ps mo e
  subst k2
  rw [hy, ite_eq_right (by rintro ⟨hm, hs⟩; rw [ha hm] at hs; cases hs)] at r7
  refine ⟨obj, Api.resultOf Y o r' sc, h1, ?_, is_result P M Hm Y
    (g.anyPlain rfl) r3 r4 r5 r6 sc⟩
  rw [h2 mo]
  have hcb : Api.firstThrow ((component P M Hm S0 fuel cid ps).callbacks mo) = none := by
    rw [firstThrow_none]
    simp only [component, show content P M Hm S0 fuel cid ps mo = _ from e, List.mem_map]
    rintro _ ⟨c, hc, rfl⟩
    rw [hd c hc]; rfl
  simp only [Api.renderComponent, hp, Bool.false_eq_true, ite_false, r7, Api.finish, hcb]

/-- A component whose rendering throws fails with that exception (api.render.throw), read or awaited, from some bound on. -/
theorem render_throws (hM : M.Spec) (cid : Nat) (ps : List (String × V)) (o : Api.RenderOpts) (mo : Api.Mode) {v : V} {w : World σ}
    (hc : ¬(o.cspHash = true ∧ o.cspNonce = true)) (hp : (o.idPrefix.map Api.hasDashDash).getD false = false)
    (ha : mo = .sync → S0.started w.st = false) (h : Renders P (Hm mo) S0.init cid ps (.throw v) w) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ obj, render P M Hm S0 Y fuel cid ps o = .ok obj ∧ at_ obj mo = .error (.user (.js v)) := by
  have := okMarkers hM
  obtain ⟨N, hN⟩ := exec_complete (M := M) h
  refine ⟨N, fun fuel hf => ?_⟩
  obtain ⟨obj, h1, h2⟩ := render_returns P M Hm S0 Y fuel cid ps o hc
  obtain ⟨k1, k2⟩ := (hN fuel hf { w := { st := S0.init } } rfl rfl).throw
  refine ⟨obj, h1, ?_⟩
  rw [h2 mo]
  have hr : (component P M Hm S0 fuel cid ps).run mo = .error (.user (.js v)) := by
    simp only [component, content]; rw [k1]
  have hs : mo = .sync → (component P M Hm S0 fuel cid ps).started mo = false := by
    intro hm
    simp only [component, content]
    rw [k2]
    exact ha hm
  rw [Api.render_throw Y _ o mo _ hp (fun ⟨a, b⟩ => by rw [hs a] at b; cases b) hr]

/-- In mode sync, asynchronous work outside a boundary with a `pending` snippet makes the render fail with `await_invalid`
    (async.ssr.sync-invalid), whether or not a boundary handled the exception of the `await` expression. -/
theorem render_await_invalid (hM : M.Spec) (cid : Nat) (ps : List (String × V)) (o : Api.RenderOpts) {r : Res V} {w : World σ}
    (hc : ¬(o.cspHash = true ∧ o.cspNonce = true)) (hp : (o.idPrefix.map Api.hasDashDash).getD false = false)
    (h : Renders P (Hm .sync) S0.init cid ps r w) (hs : S0.started w.st = true) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ obj, render P M Hm S0 Y fuel cid ps o = .ok obj ∧
      obj.sync = .error (.svelte "await_invalid") := by
  have := okMarkers hM
  obtain ⟨N, hN⟩ := exec_complete (M := M) h
  refine ⟨N, fun fuel hf => ?_⟩
  obtain ⟨obj, h1, h2⟩ := render_returns P M Hm S0 Y fuel cid ps o hc
  refine ⟨obj, h1, ?_⟩
  have hw : (content P M Hm S0 fuel cid ps .sync).2.w = w := by
    cases r with
    | ok out => exact (hN fuel hf { w := { st := S0.init } } rfl rfl).ok.2.1
    | throw v => exact (hN fuel hf { w := { st := S0.init } } rfl rfl).throw.2
  have hs' : (component P M Hm S0 fuel cid ps).started .sync = true := by
    simp only [component]; rw [hw]; exact hs
  have h3 := h2 .sync
  simp only [at_] at h3
  rw [h3]
  simp [Api.renderComponent, hp, Api.completion, hs', Api.finish]

/-- The exceptions of a render (api.render.throw, ssr.render.ondestroy-throw): a JavaScript value is the exception that the
    document specifies for the rendering of the component, or that of an `onDestroy` callback after a rendering that ended
    normally. -/
theorem render_error (hM : M.Spec) (fuel cid : Nat) (ps : List (String × V)) (o : Api.RenderOpts) {obj : Api.ResultObj (Err V)}
    (h : render P M Hm S0 Y fuel cid ps o = .ok obj) (mo : Api.Mode) {v : V} (hr : at_ obj mo = .error (.user (.js v))) :
    ∃ w, Renders P (Hm mo) S0.init cid ps (.throw v) w ∨
      ∃ out, Renders P (Hm mo) S0.init cid ps (.ok out) w ∧ some v ∈ S0.callbacks w.st := by
  have := okMarkers hM
  have hc : ¬(o.cspHash = true ∧ o.cspNonce = true) := by
    intro hc; unfold render Api.renderApi at h; rw [ite_eq_left hc] at h; cases h
  obtain ⟨obj', h1, h2⟩ := render_returns P M Hm S0 Y fuel cid ps o hc
  cases h1.symm.trans h
  rw [h2 mo] at hr
  have hx := exec_sound P (Hm mo) M fuel (.inst cid ps 0 [] []) { w := { st := S0.init } }
  cases e : content P M Hm S0 fuel cid ps mo with
  | mk x m =>
    rw [show exec P (Hm mo) M fuel (.inst cid ps 0 [] []) { w := { st := S0.init } } = (x, m) from e] at hx
    unfold Api.renderComponent at hr
    split at hr
    · cases hr
    · cases x with
      | some x =>
        have hr' : x = .js v := by
          simp only [Api.completion, component, e, Api.finish] at hr
          by_cases hs : mo = .sync ∧ S0.started m.w.st = true
          · rw [ite_eq_left hs] at hr; cases hr
          · rw [ite_eq_right hs] at hr; cases hr; rfl
        subst hr'
        rcases hx with ⟨s, hs⟩ | ⟨r, s1, s2⟩
        · cases hs
        · cases r with
          | ok out => exact s2.2.elim
          | throw u => cases s2.2; exact ⟨m.w, .inl s1⟩
      | none =>
        obtain ⟨r, r1, r2, r3, r4, r5, r6, r7⟩ := completion_eq P M Hm S0 Y fuel cid ps mo e
        rw [r7] at hr
        split at hr
        · simp [Api.finish] at hr
        cases e2 : scriptOf Y (S0.table m.w.st) mo with
        | error c => rw [e2] at hr; simp [Api.finish] at hr
        | ok sc =>
          rw [e2] at hr
          simp only [Api.finish] at hr
          split at hr
          · rename_i u hu
            cases hr
            rcases hx with ⟨s, hs⟩ | ⟨r, s1, s2⟩
            · cases hs
            · cases r with
              | throw u => exact s2.2.elim
              | ok out =>
                refine ⟨m.w, .inr ⟨out, s1, ?_⟩⟩
                simp only [component, e] at hu
                revert hu
                generalize S0.callbacks m.w.st = cs
                intro hu
                induction cs with
                | nil => cases hu
                | cons c cs ih =>
                  cases c with
                  | none => exact List.mem_cons_of_mem _ (ih hu)
                  | some c => cases hu; exact List.mem_cons_self
          · cases hr

/-! ## At most one output -/

/-- The document specifies at most one result for a step, so the HTML of a component is determined up to the comments that the
    implementation adds. -/
theorem spec_det {P : Prog} {H : Host V σ} {sel : Option (Sel V)} {j : Job V} {w : World σ} {r : Res V} {w1 : World σ}
    (h : Spec P H sel j w r w1) : ∀ {r2 : Res V} {w2 : World σ}, Spec P H sel j w r2 w2 → r = r2 ∧ w1 = w2 := by
  induction h <;> intro r2 w2 h2 <;> cases h2 <;> grind [isQuiet]

end SvelteSSR.Pkg00Front15
