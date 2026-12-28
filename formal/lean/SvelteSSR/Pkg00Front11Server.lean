/-
  Annex D.7 (SvelteSSR), work package 00-front-11: the HTML text of a component (conformance.profile.ssr,
  conformance.profile.hydration).

  `server_html`: the HTML parser makes of the text of `render` the nodes of the server output, which are, but
  for comments and empty texts, the DOM that `mount` makes of the component with the same props. `hydrate_html`:
  a component that is hydrated on a target whose HTML is that text behaves as a mounted one.
-/
import SvelteSSR.Pkg00Front11Hydrate

namespace SvelteSSR.Pkg00Front11

open SvelteSSR SvelteRender

set_option autoImplicit false

/-! ## Values without U+0000 -/

/-- The value has no U+0000, which no HTML text can express (sec-annex-d-ssr-simplifications). -/
def Val.clean : Val → Bool
  | .str s => noNul s.toList
  | _ => true

/-- The literals of an expression are `clean`. -/
def Exp.clean : Exp → Bool
  | .lit v => v.clean
  | .var _ => true
  | .add a b | .cat a b | .eq a b => a.clean && b.clean
  | .cond c a b => c.clean && a.clean && b.clean
  | .un _ e => e.clean

/-- The literals of an expression in a scope are `clean`. -/
def CE.clean : CE → Bool
  | .lit v => v.clean
  | .get _ => true
  | .memo e | .prop e | .nth e _ | .un _ e => e.clean
  | .add a b | .cat a b | .eq a b => a.clean && b.clean
  | .cond c a b => c.clean && a.clean && b.clean

/-- Every source has a `clean` value. -/
def CleanS (S : Store) : Prop := ∀ s, (S.val s).clean = true

/-- Every expression of the scope is `clean`. -/
def CleanE (env : Env) : Prop := ∀ e ∈ env, e.clean = true

theorem noNul_append (a b : Str) : noNul (a ++ b) = (noNul a && noNul b) := by
  simp only [noNul, List.contains_eq_mem, List.mem_append, Bool.decide_or, Bool.not_or]

theorem noNul_iff (a : Str) : noNul a = true ↔ '\x00' ∉ a := by simp [noNul]

theorem noNul_nat (n : Nat) : noNul (toString n).toList = true := by
  rw [noNul_iff, Nat.toString_eq_repr, Nat.toList_repr]
  intro h
  have := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) h
  simp at this

theorem noNul_text {v : Val} (h : v.clean = true) : noNul v.text.toList = true := by
  cases v with
  | undef => rfl
  | bool b => cases b <;> decide
  | num n => exact noNul_nat n
  | str s => exact h
  | list xs =>
    simp only [Val.text]
    induction xs with
    | nil => decide
    | cons x xs ih =>
      cases xs with
      | nil => simpa using noNul_nat x
      | cons y ys =>
        rw [List.map_cons, List.map_cons, String.intercalate_cons_cons]
        rw [String.toList_append, String.toList_append, noNul_append, noNul_append, noNul_nat]
        rw [List.map_cons] at ih
        rw [ih rfl]; decide

theorem eval_cleanV {S : Store} (hS : CleanS S) : ∀ {e : CE}, e.clean = true → (e.eval S).clean = true
  | .lit _, h => h
  | .get s, _ => hS s
  | .memo e, h => eval_cleanV hS (e := e) h
  | .prop e, h => eval_cleanV hS (e := e) h
  | .nth e i, _ => by simp only [CE.eval, Val.nth]; split <;> rfl
  | .un f _, _ => by cases f <;> rfl
  | .add a b, _ => by simp only [CE.eval, Val.add]; split <;> rfl
  | .cat a b, h => by
    simp only [CE.clean, Bool.and_eq_true] at h
    simp only [CE.eval, Val.clean, String.toList_append, noNul_append, noNul_text (eval_cleanV hS h.1),
      noNul_text (eval_cleanV hS h.2), Bool.and_self]
  | .eq _ _, _ => rfl
  | .cond c a b, h => by
    simp only [CE.clean, Bool.and_eq_true] at h
    simp only [CE.eval]
    split
    · exact eval_cleanV hS h.1.2
    · exact eval_cleanV hS h.2

theorem close_clean {env : Env} (h : CleanE env) : ∀ {e : Exp}, e.clean = true → (e.close env).clean = true
  | .lit _, h' => h'
  | .var i, _ => by
    simp only [Exp.close]
    cases hi : env[i]? with
    | none => rfl
    | some e => exact h e (List.mem_of_getElem? hi)
  | .add a b, h' | .cat a b, h' | .eq a b, h' => by
    simp only [Exp.clean, Bool.and_eq_true] at h'
    simp only [Exp.close, CE.clean, close_clean h h'.1, close_clean h h'.2, Bool.and_self]
  | .cond c a b, h' => by
    simp only [Exp.clean, Bool.and_eq_true] at h'
    simp only [Exp.close, CE.clean, close_clean h h'.1.1, close_clean h h'.1.2, close_clean h h'.2, Bool.and_self]
  | .un _ e, h' => close_clean h (e := e) h'

theorem cleanE_snoc {env : Env} (h : CleanE env) {e : CE} (he : e.clean = true) : CleanE (env ++ [e]) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · cases List.mem_singleton.mp hx; exact he

theorem cleanS_put {S : Store} (h : CleanS S) (s : Src) {v : Val} (hv : v.clean = true) : CleanS (S.put s v) := by
  intro x
  simp only [Store.put]
  split
  · exact hv
  · exact h x

/-! ## The components whose HTML the model can write -/

/-- The first values and the deriveds of a script are `clean`. -/
def Stmt.good : Stmt → Bool
  | .state e | .derived e => e.clean
  | _ => true

/-- The node is a text. -/
def Tm.isText : Tm → Bool
  | .text _ => true
  | _ => false

mutual
/-- What the serialization needs (sec-annex-d-ssr-parse): elements that the parser does not move, with
    different valid attribute names, no content in a void element, no raw text elements, no text next to a
    text (the parser joins them; a text of a template is one text run), and no U+0000. An element of
    `<svelte:element>` is left out, because its name is a value. -/
def Tm.good : Tm → Bool
  | .text e => e.clean
  | .el .item _ _ _ => false
  | .el (.lit tag) as _ kids =>
    safeName tag.toList && !rawIn .html tag.toList && (!voidIn .html tag.toList || kids.isEmpty) &&
      as.all (fun a => attrNameOK a.1.toList && a.2.clean) && decide (as.map fun a => a.1.toList).Nodup && goodL kids
  | .ifb c a b => c.clean && goodL a && goodL b
  | .each _ c body => c.clean && goodL body
  | .comp props script body => props.all (·.1.clean) && script.all Stmt.good && goodL body

/-- `Tm.good` of a fragment. -/
def goodL : List Tm → Bool
  | [] => true
  | t :: ts => t.good && goodL ts && !(t.isText && (match ts with | u :: _ => u.isText | [] => false))
end

/-- The component and its props can be written as HTML. -/
def App.good (p : App) : Bool := p.tm.good

/-! ## Lists that the parser reads back -/

theorem wf_append : ∀ (a b : List (DNode Unit)), wfList .html a = true → wfList .html b = true →
    (headIsText b = false ∨ ∀ n, a.getLast? = some n → n.isText = false) → wfList .html (a ++ b) = true
  | [], b, _, hb, _ => hb
  | [n], b, ha, hb, h => by
    simp only [wfList, Bool.and_true, Bool.and_eq_true] at ha
    simp only [List.singleton_append, wfList, ha.1, hb, Bool.true_and]
    rcases h with h | h
    · simp [h]
    · simp [h n rfl]
  | n :: m :: a, b, ha, hb, h => by
    rw [wfList] at ha
    simp only [Bool.and_eq_true] at ha
    have := wf_append (m :: a) b ha.1.2 hb (h.imp id fun h n' hn' => h n' (by simpa using hn'))
    rw [List.cons_append, wfList, this]
    simp only [ha.1.1, Bool.true_and]
    simpa [headIsText] using ha.2

theorem wf_comment {m : Str} (hm : commentOK m = true) {b : List (DNode Unit)} (hb : wfList .html b = true) :
    wfList .html (.comment m :: b) = true := by
  simp [wfList, wfNode, hm, hb, DNode.isText]

theorem wf_before {m : Str} (hm : commentOK m = true) {a b : List (DNode Unit)} (ha : wfList .html a = true)
    (hb : wfList .html b = true) : wfList .html (a ++ .comment m :: b) = true :=
  wf_append a _ ha (wf_comment hm hb) (.inl rfl)

theorem blk1_wf {M : Markers} (hM : M.OK) (b : Branch) {ns : List (DNode Unit)} (h : wfList .html ns = true) :
    wfList .html (blk1 M b ns) = true :=
  wf_comment (hM.opening_ok b) (wf_before hM.sep_ok h (wf_comment hM.close_ok rfl))

theorem rootOut_wf {M : Markers} (hM : M.OK) (b : Branch) {ns : List (DNode Unit)} (h : wfList .html ns = true) :
    wfList .html (rootOut M b ns) = true :=
  wf_comment (hM.opening_ok b) (wf_before hM.close_ok h rfl)

theorem last_block (l : List (DNode Unit)) (m : Str) : ∀ n, (l ++ [DNode.comment m]).getLast? = some n → n.isText = false := by
  intro n hn
  rw [List.getLast?_append] at hn
  cases hn; rfl

theorem attrs_wf {f : String × Exp → Val} : ∀ {as : List (String × Exp)}, as.all (fun a => attrNameOK a.1.toList && a.2.clean) = true →
    (as.map fun a => a.1.toList).Nodup → (∀ a ∈ as, (f a).clean = true) →
      attrsOKIn .html (attrsDom (as.map fun a => (a.1, f a))) = true := by
  intro as h1 h2 h3
  simp only [attrsOKIn, attrsOK, Bool.and_eq_true, decide_eq_true_eq]
  have hsub : ∀ {as : List (String × Exp)}, ((attrsDom (as.map fun a => (a.1, f a))).map Prod.fst).Sublist (as.map fun a => a.1.toList) := by
    intro as
    induction as with
    | nil => exact .slnil
    | cons a as ih =>
      simp only [attrsDom, List.map_cons, List.filterMap_cons] at ih ⊢
      split
      · exact ih.cons _
      · rename_i b hb
        split at hb
        · cases hb
        · cases hb; exact ih.cons_cons _
  have hmem : ∀ b ∈ attrsDom (as.map fun a => (a.1, f a)), attrNameOK b.1 = true ∧ noNul b.2 = true := by
    intro b hb
    simp only [attrsDom, List.filterMap_map, List.mem_filterMap, Function.comp] at hb
    obtain ⟨a, ha, hb⟩ := hb
    split at hb
    · cases hb
    · cases hb
      have := List.all_eq_true.mp h1 a ha
      simp only [Bool.and_eq_true] at this
      exact ⟨this.1, noNul_text (h3 a ha)⟩
  refine ⟨⟨List.all_eq_true.mpr fun b hb => ?_, hsub.nodup h2⟩, List.all_eq_true.mpr fun b _ => ?_⟩
  · simp [hmem b hb]
  · rfl

theorem runScript_clean {L : Path} : ∀ {ss : List Stmt} {j : Nat} {env : Env} {S : Store}, ss.all Stmt.good = true →
    CleanE env → CleanS S → CleanS (runScript L j env ss S).S ∧ CleanE (scriptEnv L env ss)
  | [], _, _, _, _, he, hS => ⟨hS, he⟩
  | s :: ss, j, env, S, h, he, hS => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have go : ∀ S', CleanS S' → CleanE (s.bind L env) →
        CleanS (runScript L (j + 1) (s.bind L env) ss S').S ∧ CleanE (scriptEnv L (s.bind L env) ss) :=
      fun S' h' he' => runScript_clean h.2 he' h'
    cases s with
    | state e =>
      exact go _ (cleanS_put hS _ (eval_cleanV hS (close_clean he h.1))) (cleanE_snoc he rfl)
    | derived e => exact go S hS (cleanE_snoc he (close_clean he h.1))
    | log l e => exact go S hS he
    | eff k l fn td => cases k <;> exact go S hS he

theorem propEnv_clean {env : Env} (he : CleanE env) {ps : List (Exp × Bool)} (h : ps.all (·.1.clean) = true) :
    CleanE (propEnv env ps) := by
  intro e hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have := close_clean he (List.all_eq_true.mp h p hp)
  split <;> exact this

theorem itemOf_clean (keyed : Bool) {e : CE} (h : e.clean = true) (k : Nat) : (itemOf keyed e k).clean = true := by
  cases keyed
  · exact h
  · rfl

theorem srvKeys_wf {M : Markers} (hM : M.OK) {f : Nat → Store → Store × List (DNode Unit)}
    (hf : ∀ k S, CleanS S → wfList .html (f k S).2 = true ∧ CleanS (f k S).1) : ∀ (ks : List Nat) (S : Store), CleanS S →
    wfList .html (itemsOut M (srvKeys f ks S).2) = true ∧ CleanS (srvKeys f ks S).1
  | [], S, hS => ⟨rfl, hS⟩
  | k :: ks, S, hS => by
    obtain ⟨h1, h2⟩ := hf k S hS
    obtain ⟨g1, g2⟩ := srvKeys_wf hM hf ks _ h2
    exact ⟨wf_before hM.sep_ok h1 g1, g2⟩

theorem not_empty {s : String} (h : s ≠ "") : s.toList ≠ [] := by
  intro h'
  exact h (String.toList_inj.mp (by simpa using h'))

mutual
theorem srv_wf {M : Markers} (hM : M.OK) : ∀ (t : Tm) (L : Path) (env : Env) (S : Store), t.good = true →
    CleanE env → CleanS S → (wfList .html (srv M t L env S).2 = true ∧ CleanS (srv M t L env S).1) ∧
      (t.isText = false → (∀ n, (srv M t L env S).2.getLast? = some n → n.isText = false) ∧
        ∀ rest, headIsText ((srv M t L env S).2 ++ rest) = false)
  | .text e, L, env, S, h, he, hS => by
    refine ⟨⟨?_, hS⟩, by simp [Tm.isText]⟩
    simp only [srv]
    split
    · rfl
    · rename_i hv
      have := noNul_text (eval_cleanV hS (close_clean he h))
      simp [wfList, wfNode, headIsText, not_empty hv, this]
  | .el .item _ _ _, _, _, _, h, _, _ => by simp [Tm.good] at h
  | .el (.lit tag) as click kids, L, env, S, h, he, hS => by
    simp only [Tm.good, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    obtain ⟨g1, g2⟩ := srvL_wf hM kids L 0 env S h6 he hS
    refine ⟨⟨?_, g2⟩, fun _ => ⟨?_, fun _ => rfl⟩⟩
    · have ha := attrs_wf (f := fun a => (a.2.close env).eval S) h4 h5 fun a ha => by
        have := List.all_eq_true.mp h4 a ha
        simp only [Bool.and_eq_true] at this
        exact eval_cleanV hS (close_clean he this.2)
      have h2 : rawIn .html tag.toList = false := by simpa using h2
      simp only [srv, TagName.name, wfList, wfNode, elemOK, h1, ha, h2, List.isEmpty_nil, Bool.true_and, headIsText, Bool.and_false,
        Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false]
      split
      · rename_i hv
        have : kids = [] := by simpa [hv] using h3
        subst this; rfl
      · exact g1
    · intro n hn
      simp only [srv, List.getLast?_singleton, Option.some.injEq] at hn
      subst hn; rfl
  | .ifb c a b, L, env, S, h, he, hS => by
    simp only [Tm.good, Bool.and_eq_true] at h
    simp only [srv]
    split
    · obtain ⟨g1, g2⟩ := srvL_wf hM a (L ++ [0]) 0 env S h.1.2 he hS
      exact ⟨⟨blk1_wf hM _ g1, g2⟩, fun _ => ⟨by
        intro n hn; exact last_block (.comment (M.opening .ifT) :: _ ++ [.comment M.sep]) M.close n (by simpa [blk1] using hn), fun _ => rfl⟩⟩
    · obtain ⟨g1, g2⟩ := srvL_wf hM b (L ++ [1]) 0 env S h.2 he hS
      exact ⟨⟨blk1_wf hM _ g1, g2⟩, fun _ => ⟨by
        intro n hn; exact last_block (.comment (M.opening .ifF) :: _ ++ [.comment M.sep]) M.close n (by simpa [blk1] using hn), fun _ => rfl⟩⟩
  | .each keyed c body, L, env, S, h, he, hS => by
    simp only [Tm.good, Bool.and_eq_true] at h
    have hc := close_clean he h.1
    obtain ⟨g1, g2⟩ := srvKeys_wf hM (f := fun k S => srvL M body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]) S)
      (fun k S hS => srvL_wf hM body _ 0 _ S h.2 (cleanE_snoc he (itemOf_clean keyed hc k)) hS)
      (keysOf keyed ((c.close env).eval S)) S hS
    refine ⟨⟨rootOut_wf hM _ g1, g2⟩, fun _ => ⟨?_, fun _ => rfl⟩⟩
    intro n hn
    exact last_block (.comment (M.opening .each) :: _) M.close n (by simpa [srv, rootOut] using hn)
  | .comp props script body, L, env, S, h, he, hS => by
    simp only [Tm.good, Bool.and_eq_true] at h
    obtain ⟨s1, s2⟩ := runScript_clean (L := L) (j := 0) h.1.2 (propEnv_clean he h.1.1) hS
    obtain ⟨g1, g2⟩ := srvL_wf hM body L 0 _ _ h.2 s2 s1
    refine ⟨⟨blk1_wf hM _ g1, g2⟩, fun _ => ⟨?_, fun _ => rfl⟩⟩
    intro n hn
    exact last_block (.comment (M.opening .comp) :: _ ++ [.comment M.sep]) M.close n (by simpa [srv, blk1] using hn)

theorem srvL_wf {M : Markers} (hM : M.OK) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Store), goodL ts = true →
    CleanE env → CleanS S → wfList .html (srvL M ts L i env S).2 = true ∧ CleanS (srvL M ts L i env S).1
  | [], _, _, _, _, _, _, hS => ⟨rfl, hS⟩
  | [t], L, i, env, S, h, he, hS => by
    simp only [goodL, Bool.and_eq_true] at h
    have := (srv_wf hM t (L ++ [i]) env S h.1.1 he hS).1
    simpa [srvL] using this
  | t :: u :: ts, L, i, env, S, h, he, hS => by
    rw [goodL] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2⟩, a3⟩ := srv_wf hM t (L ++ [i]) env S h.1.1 he hS
    obtain ⟨b1, b2⟩ := srvL_wf hM (u :: ts) L (i + 1) env _ h.1.2 he a2
    rw [srvL]
    refine ⟨wf_append _ _ a1 b1 ?_, b2⟩
    cases ht : t.isText with
    | false => exact .inr (a3 ht).1
    | true =>
      have hu : u.isText = false := by simpa [ht] using h.2
      left
      have hu' : (u.good && goodL ts && _) = true := h.1.2
      simp only [Bool.and_eq_true] at hu'
      rw [srvL]
      exact ((srv_wf hM u (L ++ [i + 1]) env _ hu'.1.1 he a2).2 hu).2 _
end

/-! ## The server output and the DOM of the client -/

mutual
/-- Without empty texts, which HTML text cannot express (text.server.empty). -/
def trimN : DNode Unit → List (DNode Unit)
  | .text d => if d = [] then [] else [.text d]
  | .element ns n as ls cs => [.element ns n as ls (trimL cs)]
  | .comment d => [.comment d]
  | .raw h => [.raw h]

/-- `trimN` of a list. -/
def trimL : List (DNode Unit) → List (DNode Unit)
  | [] => []
  | n :: ns => trimN n ++ trimL ns
end

theorem trimL_append (a b : List (DNode Unit)) : trimL (a ++ b) = trimL a ++ trimL b := by
  induction a with
  | nil => rfl
  | cons n a ih => simp [trimL, ih]

theorem strip_items (M : Markers) (xs : List (List (DNode Unit))) : stripList (itemsOut M xs) = xs.flatMap stripList := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [itemsOut, stripList_append, stripList, stripNode, ih]

theorem srvKeys_dom {f : Nat → Store → Store × List (DNode Unit)} {g : Nat → Store → Made Node}
    (hf : ∀ k S, stripList (f k S).2 = trimL (stripList (domN (g k S).2.2)) ∧ (f k S).1 = (g k S).1) :
    ∀ (ks : List Nat) (S : Store), (srvKeys f ks S).2.flatMap stripList = trimL (stripList (domL (forKeys g ks S).2.2)) ∧
      (srvKeys f ks S).1 = (forKeys g ks S).1
  | [], S => ⟨rfl, rfl⟩
  | k :: ks, S => by
    obtain ⟨h1, h2⟩ := hf k S
    obtain ⟨g1, g2⟩ := srvKeys_dom hf ks (g k S).1
    simp only [srvKeys, forKeys, List.flatMap_cons, h1, h2, g1, g2, domL, stripList_append, trimL_append, and_self]

mutual
/-- The server renders the DOM that `mount` creates, but for comments and empty texts. -/
theorem srv_dom (M : Markers) : ∀ (t : Tm) (L : Path) (env : Env) (S : Store),
    stripList (srv M t L env S).2 = trimL (stripList (domN (inst t L env S).2.2)) ∧ (srv M t L env S).1 = (inst t L env S).1
  | .text e, L, env, S => by
    refine ⟨?_, rfl⟩
    simp only [srv, inst, domN, stripList, stripNode, List.append_nil, trimL, trimN]
    by_cases h : ((e.close env).eval S).text = ""
    · simp [h, stripList]
    · simp [h, not_empty h, stripList, stripNode]
  | .el tag as click kids, L, env, S => by
    obtain ⟨h1, h2⟩ := srvL_dom M kids L 0 env S
    refine ⟨?_, h2⟩
    simp [srv, inst, domN, stripList, stripNode, trimL, trimN, h1, newAttrs, Function.comp_def]
  | .ifb c a b, L, env, S => by
    simp only [srv, inst]
    split
    · obtain ⟨h1, h2⟩ := srvL_dom M a (L ++ [0]) 0 env S
      exact ⟨by simp [blk1, domN, stripList, stripNode, stripList_append, h1], h2⟩
    · obtain ⟨h1, h2⟩ := srvL_dom M b (L ++ [1]) 0 env S
      exact ⟨by simp [blk1, domN, stripList, stripNode, stripList_append, h1], h2⟩
  | .each keyed c body, L, env, S => by
    obtain ⟨h1, h2⟩ := srvKeys_dom (f := fun k S => srvL M body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]) S)
      (g := fun k S =>
        let r := instL body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]) S
        (r.1, r.2.1, Node.item true [] k r.2.2))
      (fun k S => by
        obtain ⟨h1, h2⟩ := srvL_dom M body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]) S
        exact ⟨by simp [domN, h1], h2⟩)
      (keysOf keyed ((c.close env).eval S)) S
    exact ⟨by simp [srv, inst, rootOut, domN, stripList, stripNode, stripList_append, strip_items, h1], h2⟩
  | .comp props script body, L, env, S => by
    obtain ⟨h1, h2⟩ := srvL_dom M body L 0 (scriptEnv L (propEnv env props) script)
      (runScript L 0 (propEnv env props) script S).S
    exact ⟨by simp [srv, inst, blk1, domN, stripList, stripNode, stripList_append, h1], h2⟩

theorem srvL_dom (M : Markers) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Store),
    stripList (srvL M ts L i env S).2 = trimL (stripList (domL (instL ts L i env S).2.2)) ∧
      (srvL M ts L i env S).1 = (instL ts L i env S).1
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | t :: ts, L, i, env, S => by
    obtain ⟨h1, h2⟩ := srv_dom M t (L ++ [i]) env S
    obtain ⟨g1, g2⟩ := srvL_dom M ts L (i + 1) env (inst t (L ++ [i]) env S).1
    simp only [srvL, instL, domL, stripList_append, trimL_append, h1, h2, g1, g2, and_self]
end

/-- **The HTML of a component** (conformance.profile.ssr): the HTML parser makes of the text of `render` exactly
    the nodes of the server output; without comments these are the DOM of the component for the first values of
    its sources, which is the DOM after `mount` with the same props, without empty texts. -/
theorem server_html {M : Markers} (hM : M.OK) {p : App} (h : p.good = true) :
    parseHtml (render M p) = bodyNodes M p ∧
      stripList (bodyNodes M p) = trimL (p.view (mountApp p).1.S) ∧
      stripList (bodyNodes M p) = trimL (stripList (mountApp p).1.dom) := by
  have hw := (srv_wf hM p.tm [] [] .empty h (fun _ h => by cases h) (fun _ => rfl)).1.1
  have hd : stripList (bodyNodes M p) = trimL (stripList (mountApp p).1.dom) := by
    simp only [bodyNodes, rootOut, stripList, stripNode, List.cons_append, List.nil_append, stripList_append, List.append_nil,
      (srv_dom M p.tm [] [] .empty).1]
    simp [mountApp, St.dom]
  exact ⟨parse_serialize _ (rootOut_wf hM _ hw), by rw [hd, client_mount], hd⟩

/-- **`hydrate` on a target that contains the HTML of `render`** (conformance.profile.hydration): from then on the
    component behaves as if it had been mounted: for all events, writes and flushes the same side effects in the
    same order and the same DOM, but for comments. -/
theorem hydrate_html {M : Markers} (hM : M.OK) {p : App} (h : p.good = true) (ops : List Op) :
    ∃ r, runHydrate M p (parseHtml (render M p)) ops = some r ∧ plain r.2 = plain (runClient p ops).2 := by
  obtain ⟨r, h1, -, h2⟩ := hydrate_runs M p [] [] (fun _ h => by cases h) ops
  rw [(server_html hM h).1]
  refine ⟨r, by simpa using h1, h2.trans ?_⟩
  simp [stripList]

end SvelteSSR.Pkg00Front11
