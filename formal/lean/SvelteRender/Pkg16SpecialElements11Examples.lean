/-
  Annex D.6 (SvelteRender), work package 16-special-elements-11: the hypotheses of the theorems of
  `Pkg16SpecialElements11Reqs` can hold: each example applies one of them to a concrete program or state.
-/
import SvelteRender.Pkg16SpecialElements11Reqs

namespace SvelteRender.Pkg16SpecialElements11.Examples

instance : Vals Nat := ⟨0, inferInstance⟩

/-- Every source is 1. -/
def one : Env Nat := fun _ => 1
/-- Every source is 0. -/
def zero : Env Nat := fun _ => 0
def cfg : Cfg Nat String := ⟨false, (· ≠ 0), "TypeError"⟩
def acfg : Cfg Nat String := ⟨true, (· ≠ 0), "TypeError"⟩

/-- `{f()}`, where `f` reads source 0 and throws when it is 1. -/
def boom : Ex Nat String := .read (.src 0) fun v => if v = 1 then .throw "boom" else .ret v
/-- It reads the derived that was declared last. -/
def der : Ex Nat String := .read (.der 0) .ret
/-- It reads source 1, then the derived. -/
def both : Ex Nat String := .read (.src 1) fun _ => .read (.der 0) .ret

def off : Env Nat → PV := fun _ => .falsy
def on : Env Nat → PV := fun _ => .fn "f"
/-- A boundary with `onerror`. -/
def B1 : B Nat := ⟨0, on, off⟩
/-- A boundary with falsy `onerror` and `failed`. -/
def B0 : B Nat := ⟨1, off, off⟩
def s0 : St Nat String := St.init
/-- What an effect read when the sources were 0. -/
def was : Seen Nat := [(.src 0, some 0)]
def noAttrs : Attrs Nat := ⟨none, none, none⟩

/-! ## Content and properties -/

/-- A boundary around a text. -/
def quiet : List (Tm Nat String) := [.bnd ⟨some on, none, none⟩ [] [.text boom, .elem "p" none [.lit "a"]], .lit "b"]

example : Quiet (run cfg 9 zero (lowerL quiet) [.set zero]).st.log := rfl
example : (run cfg 9 zero (lowerL quiet) [.set one]).outs = [.ok, .ok] := rfl
example : (run cfg 9 zero (stripL (lowerL quiet)) [.set one]).outs = [.flushThrew "boom", .ok] := rfl

example : callOnerror cfg one B1 "x" [] s0 = (s0.emit (.onerror 0 "f" "x"), none) := rfl

/-- `snippet_pending`: content with an await expression in async mode. -/
example : mkL acfg one [.wait] [] [B0] none s0 = (s0, .ok [.wait]) ∧ waitsL [(.wait : Inst Nat String)] = true ∧
    mkL acfg one [.lit "p"] [] [B0] none s0 = ({ s0 with nid := 1 }, .ok [.lit 0 "p"]) := ⟨rfl, rfl, rfl⟩

/-- `snippet_failed_server`. -/
example : srvN cfg one toString id (some (· ++ "!"))
    (lower (.bnd ⟨none, some off, none⟩ [] ([.text boom] ++ .snip "failed" [.err] :: []))) [] none = .ok [.text "boom!"] :=
  snippet_failed_server cfg one toString id (by decide) ⟨none, some off, none⟩ [] _ [] none "boom" rfl rfl

example : mkL cfg one [.wait] [] [⟨0, on, off⟩] none { s0 with nb := 1 } = ({ s0 with nb := 1 }, .ok [.wait]) := rfl

/-! ## Which boundary takes an exception -/

/-- `catch_render`, through an element and a boundary that is not able. -/
example : ∃ s i, mkN cfg one (.bnd on off [] off [] [.elem "p" none [.lit "a", .bnd off off [] off [] [.text boom]]]) [] [] none s0 = (s, .ok i) :=
  ⟨_, _, catch_render cfg one rfl
    (.mk (pre := []) rfl (.elem (.mk (pre := [_]) rfl (.bnd rfl (.mk (pre := []) rfl .here)))))
    (create_text cfg ⟨_, rfl⟩ _ _)⟩

/-- `catch_update`, through a boundary that is not able. -/
example : ∃ s, stepN cfg one .render (.bnd B1 [] .content [.lit 0 "a", .bnd B0 [] .content [.text 1 boom was 0] []] []) [] [] s0 =
    (.bnd B1 [] (.hold "boom" .falsy) [] [], s, none) :=
  ⟨_, catch_update cfg one rfl (.mk (pre := [_]) rfl (.content rfl (.mk (pre := []) rfl .here)))
    (rerun_text cfg (.inr ⟨_, rfl, rfl⟩) ⟨_, rfl⟩ _ _ _)⟩

/-- `pending_update`: the boundary of the pending snippet is able, and does not take the exception. -/
example : ∃ s, stepN acfg one .render (.bnd B1 [] .content [.bnd ⟨1, on, off⟩ [] .pending [.wait] [.text 1 boom was 0]] []) [] [] s0 =
    (.bnd B1 [] (.hold "boom" .falsy) [] [], s, none) :=
  ⟨_, pending_update acfg one rfl (.mk (pre := []) rfl .here) rfl (.mk (pre := []) rfl .here)
    (rerun_text acfg (.inr ⟨_, rfl, rfl⟩) ⟨_, rfl⟩ _ _ _)⟩

/-- `pending_create`. -/
example : ∃ s i, mkN acfg one (.bnd on off [] (fun _ => .fn "p") [.snip "p" [.text boom]] [.wait]) [] [] none s0 = (s, .ok i) :=
  ⟨_, _, pending_create acfg one rfl rfl rfl rfl rfl (.mk (pre := []) rfl .here) (create_text acfg ⟨_, rfl⟩ _ _)⟩

/-- `catch_effect`: the first run of an effect. -/
example : ∃ s, stepN cfg one .effects (.bnd B1 [] .content [.comp ([] ++ .effect boom none :: []) [.lit 0 "a"]] []) [] [] s0 =
    (.bnd B1 [] (.hold "boom" .falsy) [] [], s, none) :=
  ⟨_, catch_effect cfg one rfl (.mk (pre := []) rfl .here) rfl rfl (.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩⟩

/-- `catch_pre_create`. -/
example : ∃ s i, mkN cfg one (.bnd on off [] off [] [.comp ([.run (.ret 1)] ++ .pre boom :: []) []]) [] [] none s0 = (s, .ok i) :=
  ⟨_, _, catch_pre_create cfg one rfl (.mk (pre := []) rfl .here) rfl ⟨_, rfl⟩⟩

/-- `catch_pre_update`. -/
example : ∃ s, stepN cfg one .render (.bnd B1 [] .content [.comp ([] ++ .pre boom was :: []) []] []) [] [] s0 =
    (.bnd B1 [] (.hold "boom" .falsy) [] [], s, none) :=
  ⟨_, catch_pre_update cfg one rfl (.mk (pre := []) rfl .here) rfl (.inr ⟨_, rfl, rfl⟩) ⟨_, rfl⟩⟩

/-- `mount_handled`: both of its cases, taken and not taken. -/
example : ∃ s, (mount cfg one 9 [.bnd on off [] off [] [.text boom]]).st.log = [] ++ .threw .text "boom" [⟨0, on, off⟩] :: s ∧ s ≠ [] :=
  ⟨_, rfl, by simp⟩
example : (mount cfg one 9 [.text boom]).st.log = [] ++ .threw .text "boom" [] :: [] := rfl

/-- `no_handler_mount`. -/
example : (mount cfg one 9 [.bnd off off [] off [] [.text boom]]).outs = [.mountThrew "boom"] :=
  (no_handler_mount cfg one 9 (.mk (pre := []) rfl (.bnd rfl (.mk (pre := []) rfl .here))) (create_text cfg ⟨_, rfl⟩ _ _)).1

/-- `no_handler_next`. -/
example : ∃ s, stepN cfg one .render (.bnd B1 [] .content ([] ++ .bnd B0 [] .content [.text 1 boom was 0] [] :: []) []) [] [] s0 =
    (.bnd B1 [] (.hold "boom" .falsy) [] [], s, none) :=
  ⟨_, no_handler_next cfg one rfl rfl rfl (.mk (pre := []) rfl .here) (rerun_text cfg (.inr ⟨_, rfl, rfl⟩) ⟨_, rfl⟩ _ _ _)⟩

/-- A page with a boundary that is not able. -/
def page : Page Nat String := ⟨[.bnd B0 [] .content [.text 1 boom was 0] []], s0, zero, [.ok]⟩

/-- `step_handled`, `no_handler_flush`, `no_handler_update`: the page has not ended, and the update throws. -/
example : page.over = false := rfl
example : (page.step cfg 9 (.set one)).outs = [.flushThrew "boom", .ok] :=
  (no_handler_flush cfg 8 rfl rfl (.mk (pre := []) rfl (.content rfl (.mk (pre := []) rfl .here)))
    (rerun_text cfg (.inr ⟨_, rfl, rfl⟩) ⟨_, rfl⟩ _ _ _)).1
/-- The document after it is the one before. -/
example : domL toString id (page.step cfg 9 (.set one)).kids = [.text 1 "0"] := rfl
/-- `DCut`: the text before the failing one is updated; the failing one, the text after it and the element are as before. -/
def show0 : Ex Nat String := .read (.src 0) .ret
def page1 : Page Nat String := ⟨[.elem 7 "p" none [.bnd B0 [] .content [.text 1 show0 was 0, .text 2 boom was 0, .text 3 show0 was 0] []]], s0, zero, [.ok]⟩
example : domL toString id page1.kids = [.elem 7 "p" [.text 1 "0", .text 2 "0", .text 3 "0"]] := rfl
example : domL toString id (page1.step cfg 9 (.set one)).kids = [.elem 7 "p" [.text 1 "1", .text 2 "0", .text 3 "0"]] := rfl
example : ∃ ph k0 s1, Rounds cfg one page1.kids page1.st k0 s1 ∧
    DCut (Doms toString id (Done cfg one ph)) (domL toString id k0) (domL toString id (page1.step cfg 9 (.set one)).kids) :=
  let ⟨ph, k0, s1, h1, _, h2⟩ := no_handler_update cfg 9 (p := page1) (env := one) (x := "boom") rfl rfl
  ⟨ph, k0, s1, h1, h2 _ _⟩
/-- `DCut` excludes a document without the content of the boundary. -/
example : ¬ DCut Eq [.text 1 "0"] [] := fun h => by simpa using h.eq
example : (page.step cfg 9 (.set one)).st.log = page.st.log ++ ([] ++ .threw .text "boom" [B0] :: []) := rfl

/-! ## Deriveds of outside -/

/-- A derived whose owner has completed its first run, with no boundary around it. -/
def D0 : D Nat String := ⟨0, boom, [], true⟩
/-- The derived was evaluated when the sources were 0. -/
def s1 : St Nat String := s0.put 0 ⟨.ok 0, was⟩

/-- `outside_check`, `outside_text`: the boundary is able, and keeps its content. -/
example : ∃ e, e.val = "boom" ∧ catches one B1 0 e = none ∧
    stepN cfg one .render (.bnd B1 [] .content ([] ++ .text 1 der [(.der 0, some 0)] 0 :: []) []) [D0] [] s1 =
      (.bnd B1 [] .content ([] ++ .text 1 der [(.der 0, some 0)] 0 :: []) [], (touch one [D0] 0 s1).1, some e) :=
  outside_text (S := []) (e' := .up "boom") cfg one (show OkScope [] [D0] by simp [OkScope, D0]) rfl rfl

/-- `outside_uncaught`. -/
example : ∃ s, react one .text ([] ++ D0 :: []) [B1] der (some [(.der 0, some 0)]) s1 = (s, .error (.out "boom")) :=
  outside_uncaught one rfl (by intro m hm; cases hm; rfl) rfl (by simp [D0]) rfl _ _ _

/-- A derived whose owner is in the able boundary `B2`. -/
def B2 : B Nat := ⟨2, on, off⟩
def D2 : D Nat String := ⟨0, boom, [B2], true⟩
/-- `outside_not_handled`, `outside_taken`: the text is in an element in the able boundary `B1`, which is in `B2`. -/
def reader : Inst Nat String := .text 1 der [(.der 0, some 0)] 0
example : ∃ s2 m, stepN cfg one .render (.bnd B1 [] .content [.elem 4 "p" none [reader]] []) [D2] [B2] s1 =
    (.bnd B1 [] .content m [], s2, some (.to 0 "boom")) :=
  have ⟨s2, h⟩ := outside_route one (ds0 := []) (ds := []) (d := D2) (l0 := []) (r := []) (v := some 0) (s := s1) rfl rfl
    (.inr ⟨_, rfl, rfl⟩) rfl rfl .text [B1, B2] der
  have ⟨m, h'⟩ := outside_not_handled cfg one (ftbl := []) (alt := []) (stk := D2.stk) ⟨[], rfl⟩
    (.mk (pre := []) rfl (.elem rfl (.mk (pre := []) rfl .here))) (visit_text cfg h 1 0)
  ⟨s2, m, h'⟩
example : ∃ s2, stepN cfg one .render (.bnd B2 [] .content [.bnd B1 [] .content [reader] []] []) [D2] [] s1 =
    (.bnd B2 [] (.hold "boom" .falsy) [] [], s2, none) :=
  have ⟨_, h⟩ := outside_route one (ds0 := []) (ds := []) (d := D2) (l0 := []) (r := []) (v := some 0) (s := s1) rfl rfl
    (.inr ⟨_, rfl, rfl⟩) rfl rfl .text [B1, B2] der
  ⟨_, outside_taken cfg one (inner := []) (by simp) rfl
    (.mk (pre := []) rfl (.content rfl (.mk (pre := []) rfl .here))) (visit_text cfg h 1 0)⟩

/-- `outside_flush`. -/
example : (Page.step cfg 9 ⟨[.comp [.derived 0 boom] [.bnd B1 [] .content [.text 1 der [(.der 0, some 0)] 0] []]], s1, zero, [.ok]⟩ (.set one)).outs =
    [.flushThrew "boom", .ok] := rfl
example : ∃ s, WkL cfg one .render (.out "boom") [.bnd B1 [] .content [.text 1 der [(.der 0, some 0)] 0] []] [D0] [] s1
      ⟨.text 1 der [(.der 0, some 0)] 0, [D0], [B1], s1⟩ ∧
    Fails cfg one .render (.out "boom") ⟨.text 1 der [(.der 0, some 0)] 0, [D0], [B1], s1⟩ s :=
  ⟨_, .mk (pre := []) rfl (.content rfl (.mk (pre := []) rfl .here)), _, rfl⟩

/-- `outside_known_dirty`: the same derived, read after a source that changed. -/
example : ∃ s, stepN cfg one .render (.bnd B1 [] .content [.text 1 both [(.src 1, some 0), (.der 0, some 0)] 0] []) [D0] [] s1 =
    (.bnd B1 [] (.hold "boom" .falsy) [] [], s, none) :=
  ⟨_, outside_known_dirty cfg one rfl (.mk (pre := []) rfl .here) rfl ⟨_, rfl⟩⟩

/-- `outside_owner`: a derived with an able boundary around its owner. -/
example : ∃ s, evalD one (readSig one (touch one [])) ⟨0, boom, [B0, B1], true⟩ s0 = (s, .error (.to 0 "boom")) :=
  ⟨_, (outside_owner one rfl rfl).1 [B0] B1 [] rfl (by decide) rfl⟩

/-! ## Code outside the rendering process -/

/-- An element with an event handler that throws, in an able boundary. -/
def page2 : Page Nat String := ⟨[.bnd B1 [] .content [.elem 3 "button" (some boom) []] []], s0, one, [.ok]⟩

/-- `not_caught`, `not_caught_unchanged`, for an event handler. -/
example : (page2.step cfg 9 (.code (.node 3))).outs = [.reported "boom", .ok] :=
  (not_caught cfg 9 rfl (.mk (pre := []) rfl (.content rfl (.mk (pre := []) rfl .here))) (handler_fails cfg ⟨_, rfl⟩ _ _ _ _)).1
example : (page2.step cfg 9 (.code (.node 3))).st.log = page2.st.log ++ [] := rfl

/-- The same for a timer. -/
example : (Page.step cfg 9 ⟨[.bnd B1 [] .content [.comp ([] ++ .later 4 boom :: []) []] []], s0, one, [.ok]⟩ (.code (.timer 4))).outs =
    [.reported "boom", .ok] :=
  (not_caught cfg 9 rfl (.mk (pre := []) rfl (.content rfl (.mk (pre := []) rfl .here))) (timer_fails cfg rfl ⟨_, rfl⟩ _)).1

end SvelteRender.Pkg16SpecialElements11.Examples
