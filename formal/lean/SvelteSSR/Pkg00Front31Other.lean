/-
  Annex D.7 (SvelteSSR), work package 00-front-31: `hydrate` succeeds on the output that `render` gives for other props
  (hydrate.text.repair, hydrate.attribute.repair, if.hydrate.mismatch, each.hydrate.count, conformance.profile.hydration).

  * `App.steady`: a condition on the source alone: no `{@html}`, only constant element names, no `<svelte:head>` in a branch or an item, and no text next
    to another text (which can only stand on the two sides of a `<svelte:head>` or another element without nodes in the page);
  * `other_server`: for any scope, store and place of the client, and any other ones of the server, `repair` claims exactly the server
    output of the same template: another text, attribute, branch or number of items is no mismatch;
  * `run_other`: so `hydrateRun` on the output of `render` for any other values of the props, also with other initial values in the script, gives nothing up and
    makes the instance of `mount`.
-/
import SvelteSSR.Pkg00Front31Run

namespace SvelteSSR.Pkg00Front31

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front11 (App Tm Path Env Exp CE propEnv scriptEnv itemOf keysOf closeOn Stmt srvLeaf inTag live_comment head_comment)
open SvelteSSR.Pkg00Front22 (Nd Rec Sto Mk Made Blk mapL markM same_mark newRec newAs runSc putVar mkKeys inst instL srv srvL srvKeys srvAs)
open SvelteSSR.Pkg00Front24 (NN NCur AOut claimM adopt adoptText glue opens between rootAt Claims Stop plain_cons claimM_plain ends_plain claims_between stop_com)
open SvelteSSR.Pkg00Front28 (repair repairL repairI repairRoot shut skipTo make other treeOf item_close isItem open_close)

set_option autoImplicit false

/-! ## The condition -/

/-- The expression is not an `{@html}` tag. -/
def noHtml : Exp → Bool
  | .un (.html _) _ => false
  | _ => true

mutual
/-- No `{@html}` tag, no name of an element that depends on a value, and no `<svelte:head>`. -/
def mildN : Tm → Bool
  | .text e => noHtml e
  | .el (.lit s) _ _ kids => decide (s.name ≠ headTag) && mildL kids
  | .el (.item _) _ _ _ => false
  | .ifb _ a b => mildL a && mildL b
  | .each _ _ body => mildL body
  | .comp props _ body => props.all (fun p => noHtml p.1) && mildL body

/-- `mildN` of each node. -/
def mildL : List Tm → Bool
  | [] => true
  | t :: ts => mildN t && mildL ts
end

/-- The first node of the page after the place is no text; `g` says whether one can come after the nodes. -/
def stopS (g : Bool) : List Tm → Bool
  | [] => !g
  | .text _ :: _ => false
  | .el (.lit s) _ _ kids :: ts => if s.name = headTag then stopS g ts else if special s.name.toList then kids.isEmpty && stopS g ts else true
  | .el (.item _) _ _ _ :: _ => false
  | _ => true

mutual
/-- The differences between any two instances of the node can be repaired; `g` says whether a text can come after it. -/
def steadyN (g : Bool) : Tm → Bool
  | .text e => noHtml e && !g
  | .el (.lit s) _ _ kids => steadyL (decide (s.name ≠ headTag) && special s.name.toList && g) kids
  | .el (.item _) _ _ _ => false
  | .ifb _ a b => mildL a && mildL b && steadyL false a && steadyL false b
  | .each _ _ body => mildL body && steadyL false body
  | .comp props _ body => props.all (fun p => noHtml p.1) && steadyL false body

/-- `steadyN` of each node. -/
def steadyL (g : Bool) : List Tm → Bool
  | [] => true
  | t :: ts => steadyN (!stopS g ts) t && steadyL g ts
end

/-- The condition for a component. -/
def _root_.SvelteSSR.Pkg00Front11.App.steady (p : App) : Bool := steadyL false p.body

/-! ## Scopes -/

/-- No variable of the scope stands for an `{@html}` tag. -/
def EnvOK (env : Env) : Prop := ∀ x ∈ env, Pkg00Front24.isHtml x = false

theorem env_nil : EnvOK [] := fun _ h => by cases h

theorem env_add {env : Env} (h : EnvOK env) {x : CE} (hx : Pkg00Front24.isHtml x = false) : EnvOK (env ++ [x]) := fun y hy => by
  rcases List.mem_append.mp hy with hy | hy
  · exact h y hy
  · rw [List.mem_singleton.mp hy]; exact hx

theorem close_html {env : Env} (h : EnvOK env) {e : Exp} (he : noHtml e = true) : Pkg00Front24.isHtml (e.close env) = false := by
  cases e with
  | var i =>
    simp only [Exp.close]
    cases hv : env[i]? with
    | none => rfl
    | some x => exact h x (List.mem_of_getElem? hv)
  | un f e => cases f <;> first | rfl | cases he
  | _ => rfl

theorem env_props {env : Env} (h : EnvOK env) {ps : List (Exp × Bool)} (hp : ps.all (fun p => noHtml p.1) = true) : EnvOK (propEnv env ps) := fun x hx => by
  obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hx
  split
  · exact close_html h (List.all_eq_true.mp hp p hm)
  · rfl

theorem env_script (L : Path) : ∀ (sc : List Stmt) {env : Env}, EnvOK env → EnvOK (scriptEnv L env sc)
  | [], _, h => h
  | s :: sc, env, h => by
    show EnvOK (scriptEnv L (s.bind L env) sc)
    refine env_script L sc ?_
    cases s with
    | state e => exact env_add h rfl
    | derived e => exact env_add h rfl
    | _ => exact h

theorem env_item {env : Env} (h : EnvOK env) (L : Path) (keyed : Bool) (e : CE) (k : Nat) : EnvOK (env ++ [itemOf L keyed e k]) :=
  env_add h (by unfold itemOf; split <;> rfl)

/-! ## Where a text can follow -/

/-- What `glue` says does not depend on values. -/
theorem glue_same {env env' : Env} (h : EnvOK env) (h' : EnvOK env') : ∀ (ts : List Tm) (g b : Bool), steadyL b ts = true → glueT env g ts = glueT env' g ts
  | [], _, _, _ => rfl
  | t :: ts, g, b, hs => by
    simp only [steadyL, Bool.and_eq_true] at hs
    cases t with
    | text e =>
      simp only [steadyN, Bool.and_eq_true] at hs
      simp only [glueT, close_html h hs.1.1, close_html h' hs.1.1]
    | el tag as click kids =>
      cases tag with
      | lit s => simp only [glueT, Pkg00Front11.TagName.name, glue_same h h' ts g b hs.2]; rfl
      | item ns => cases hs.1
    | ifb c x y => rfl
    | each k c x => rfl
    | comp ps sc x => rfl

theorem stop_glue (env : Env) : ∀ (ts : List Tm) (g b : Bool), (b = false → g = false) → stopS b ts = true → glueT env g ts = false
  | [], g, b, hb, hs => by simp only [stopS, Bool.not_eq_true'] at hs; exact hb hs
  | t :: ts, g, b, hb, hs => by
    cases t with
    | text e => cases hs
    | el tag as click kids =>
      cases tag with
      | lit s =>
        simp only [stopS] at hs
        show (if s.name = headTag then glueT env g ts else if special s.name.toList then !kids.isEmpty || glueT env g ts else false) = false
        split
        · rename_i h; rw [ite_eq_left h] at hs; exact stop_glue env ts g b hb hs
        · rename_i h
          rw [ite_eq_right h] at hs
          split
          · rename_i h2
            rw [ite_eq_left h2, Bool.and_eq_true] at hs
            rw [stop_glue env ts g b hb hs.2, hs.1]; rfl
          · rfl
      | item ns => cases hs
    | ifb c x y => rfl
    | each k c x => rfl
    | comp ps sc x => rfl

/-! ## The nodes of the server that a repair removes -/

/-- `skipTo` goes over these nodes. -/
def Skips (M : Markers) (xs : List (DNode Unit)) : Prop := ∀ (ns : List NN) (rest : List (DNode Unit)), Pkg00Front24.plainL ns = xs ++ rest → ∃ l, Pkg00Front24.plainL l = rest ∧ ∀ k, skipTo M k ns = skipTo M k l

theorem skips_nil (M : Markers) : Skips M [] := fun ns _ h => ⟨ns, h, fun _ => rfl⟩

theorem skips_append {M : Markers} {a b : List (DNode Unit)} (h : Skips M a) (h' : Skips M b) : Skips M (a ++ b) := fun ns rest hn => by
  obtain ⟨l, h1, h2⟩ := h ns (b ++ rest) (by rw [hn, List.append_assoc])
  obtain ⟨l', h3, h4⟩ := h' l rest h1
  exact ⟨l', h3, fun k => (h2 k).trans (h4 k)⟩

theorem skips_node (M : Markers) {x : DNode Unit} (hx : ∀ d, x ≠ .comment d) : Skips M [x] := fun ns rest hn => by
  obtain ⟨n, l, rfl, h1, h2⟩ := plain_cons hn
  refine ⟨l, h2, fun k => ?_⟩
  cases n with
  | text i d => simp only [skipTo]
  | el i ns n as cs => simp only [skipTo]
  | com i d => exact absurd h1.symm (hx d)

theorem skips_sep {M : Markers} (hM : M.OK) : Skips M [.comment M.sep] := fun ns rest hn => by
  obtain ⟨n, l, rfl, h1, h2⟩ := plain_cons hn
  refine ⟨l, h2, fun k => ?_⟩
  cases n with
  | com i d =>
    simp only [NN.plain, DNode.comment.injEq] at h1
    subst h1
    simp only [skipTo, ite_eq_right hM.sep_ne_close, hM.sep_not_open, Bool.false_eq_true, ite_false]
  | text i d => cases h1
  | el i ns n as cs => cases h1

theorem skips_block {M : Markers} (hM : M.OK) (b : Branch) {xs : List (DNode Unit)} (h : Skips M xs) : Skips M (.comment (M.opening b) :: (xs ++ [.comment M.close])) := fun ns rest hn => by
  obtain ⟨n, l, rfl, h1, h2⟩ := plain_cons hn
  obtain ⟨l1, h3, h4⟩ := h l (.comment M.close :: rest) (by rw [h2]; simp)
  obtain ⟨m, l2, rfl, h5, h6⟩ := plain_cons h3
  refine ⟨l2, h6, fun k => ?_⟩
  cases n with
  | com i d =>
    simp only [NN.plain, DNode.comment.injEq] at h1
    subst h1
    simp only [skipTo, ite_eq_right (Ne.symm (open_close hM b)), hM.opening_isOpen, ite_true, h4]
    cases m with
    | com i d => simp only [NN.plain, DNode.comment.injEq] at h5; subst h5; simp only [skipTo, ite_true]
    | text i d => cases h5
    | el i ns n as cs => cases h5
  | text i d => cases h1
  | el i ns n as cs => cases h1

theorem leaf_text (M : Markers) {e : CE} (h : Pkg00Front24.isHtml e = false) (v : String) : srvLeaf M e v = if v = "" then [] else [.text v.toList] := by
  unfold srvLeaf; split
  · cases h
  · rfl

theorem live_text (v : String) : liveL true (if v = "" then [] else [.text v.toList] : List (DNode Unit)) = (if v = "" then [] else [.text v.toList]) := by
  split <;> rfl

theorem live_block (b : Str) (xs : List (DNode Unit)) (ms : List Str) :
    liveL true (.comment b :: (xs ++ ms.map .comment)) = .comment b :: (liveL true xs ++ ms.map .comment) := by
  simp only [live_comment, liveL_append, live_comments]

theorem pieces_block (b : Str) (xs : List (DNode Unit)) (ms : List Str) : piecesL true (.comment b :: (xs ++ ms.map .comment)) = piecesL true xs := by
  simp only [head_comment, headL_append, head_comments, List.append_nil]

theorem skips_blk1 {M : Markers} (hM : M.OK) (b : Branch) {xs : List (DNode Unit)} (h : Skips M (liveL true xs)) : Skips M (liveL true (blk1 M b xs)) := by
  rw [show blk1 M b xs = .comment (M.opening b) :: (xs ++ [M.sep, M.close].map .comment) from rfl, live_block]
  have := skips_block hM b (skips_append h (skips_sep hM))
  simpa using this

theorem skips_keys {M : Markers} (hM : M.OK) {f : Nat → Sto → Sto × List (DNode Unit)} (hf : ∀ k S, Skips M (liveL true (f k S).2) ∧ piecesL true (f k S).2 = []) :
    ∀ (ks : List Nat) (S : Sto), Skips M (liveL true (itemsOut M (srvKeys f ks S).2)) ∧ piecesL true (itemsOut M (srvKeys f ks S).2) = []
  | [], _ => ⟨skips_nil M, rfl⟩
  | k :: ks, S => by
    obtain ⟨h1, h2⟩ := skips_keys hM hf ks (f k S).1
    simp only [srvKeys, itemsOut, liveL_append, live_comment, headL_append, head_comment, (hf k S).2, h2, List.append_nil]
    exact ⟨skips_append (hf k S).1 (skips_append (a := [_]) (skips_sep hM) h1), trivial⟩

mutual
/-- **The server output of a branch or an item can be removed** (sec-hydration-repairs): `skipTo` goes over it, and it has nothing in `document.head`. -/
theorem skips_srv {M : Markers} (hM : M.OK) : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto), mildN t = true → EnvOK env →
    Skips M (liveL true (srv M t L env S).2) ∧ piecesL true (srv M t L env S).2 = []
  | .text e, L, env, S, h, he => by
    simp only [mildN] at h
    simp only [srv, leaf_text M (close_html he h)]
    rw [live_text]
    split
    · exact ⟨skips_nil M, rfl⟩
    · exact ⟨skips_node M (fun _ h => by cases h), rfl⟩
  | .el (.lit s) as click kids, L, env, S, h, he => by
    simp only [mildN, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := skips_srvL hM kids L 0 env (newAs env as S).1 h.2 he
    have hn : s.name.toList ≠ headTag.toList := fun hh => h.1 (String.toList_inj.mp hh)
    simp only [srv, Pkg00Front11.TagName.name, inTag, h.1, ite_false, liveL, liveN, piecesL, piecesN, hn, List.append_nil, h2, and_true]
    split
    · exact h1
    · exact skips_node M (fun _ h => by cases h)
  | .el (.item _) _ _ _, _, _, _, h, _ => by cases h
  | .ifb c a b, L, env, S, h, he => by
    simp only [mildN, Bool.and_eq_true] at h
    simp only [srv]
    split
    · obtain ⟨h1, h2⟩ := skips_srvL hM a (L ++ [0]) 0 env (newRec "" (c.close env) S).1 h.1 he
      exact ⟨skips_blk1 hM .ifT h1, (pieces_block _ _ [M.sep, M.close]).trans h2⟩
    · obtain ⟨h1, h2⟩ := skips_srvL hM b (L ++ [1]) 0 env (newRec "" (c.close env) S).1 h.2 he
      exact ⟨skips_blk1 hM .ifF h1, (pieces_block _ _ [M.sep, M.close]).trans h2⟩
  | .each keyed c body, L, env, S, h, he => by
    simp only [mildN] at h
    have := skips_keys hM (f := fun k S' => srvL M body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k])
        (putVar ((Blk.each keyed body).var L (c.close env) k) (newRec "" (c.close env) S).2.v k S').1)
      (fun k S' => skips_srvL hM body _ 0 _ _ h (env_item he L keyed _ k)) (keysOf keyed (newRec "" (c.close env) S).2.v.v) (newRec "" (c.close env) S).1
    simp only [srv]
    refine ⟨?_, (pieces_block _ _ [M.close]).trans this.2⟩
    rw [show ∀ xs : List (DNode Unit), rootOut M .each xs = .comment (M.opening .each) :: (xs ++ [M.close].map .comment) from fun _ => rfl, live_block]
    exact skips_block hM .each this.1
  | .comp props script body, L, env, S, h, he => by
    simp only [mildN, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := skips_srvL hM body L 0 _ (runSc L 0 (propEnv env props) script S).S h.2 (env_script L script (env_props he h.1))
    simp only [srv]
    exact ⟨skips_blk1 hM .comp h1, (pieces_block _ _ [M.sep, M.close]).trans h2⟩

theorem skips_srvL {M : Markers} (hM : M.OK) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto), mildL ts = true → EnvOK env →
    Skips M (liveL true (srvL M ts L i env S).2) ∧ piecesL true (srvL M ts L i env S).2 = []
  | [], _, _, _, _, _, _ => ⟨skips_nil M, rfl⟩
  | t :: ts, L, i, env, S, h, he => by
    simp only [mildL, Bool.and_eq_true] at h
    obtain ⟨a1, a2⟩ := skips_srv hM t (L ++ [i]) env S h.1 he
    obtain ⟨b1, b2⟩ := skips_srvL hM ts L (i + 1) env (srv M t (L ++ [i]) env S).1 h.2 he
    simp only [srvL, liveL_append, headL_append, a2, b2, List.append_nil]
    exact ⟨skips_append a1 b1, trivial⟩
end

/-! ## What is repaired -/

/-- **Another text** (hydrate.text.repair): the text of the client takes the place of any text of the server. -/
theorem other_text (M : Markers) {r : Rec} {e : CE} (h : Pkg00Front24.isHtml r.e = false) (h' : Pkg00Front24.isHtml e = false) (v : String) :
    Claims false (repair M false (.text r)) (srvLeaf M e v) := by
  intro c rest hs hg h1 h2
  rw [leaf_text M h'] at h1 h2
  rw [live_text] at h1
  have hp : piecesL true (if v = "" then [] else [.text v.toList] : List (DNode Unit)) = [] := by split <;> rfl
  rw [hp, List.nil_append] at h2
  have ha : repair M false (.text r) c = some (adoptText false r.v.v.text.toList c) := by
    simp only [repair, adopt]
    split
    · rename_i he; rw [he] at h; cases h
    · rfl
  rw [ha]
  refine ⟨_, rfl, ?_⟩
  unfold adoptText
  split at h1
  · split
    · rename_i i d rs hc
      rw [hc] at h1
      exact absurd h1.symm (hg rfl _ _)
    · exact ⟨h1, h2⟩
  · obtain ⟨n, ns', hc, p1, p2⟩ := plain_cons h1
    cases n with
    | text i d => simp only [hc, Bool.false_and, Bool.false_eq_true, ite_false]; exact ⟨p2, h2⟩
    | com i d => cases p1
    | el i ns n as cs => cases p1

/-- **Other attributes** (hydrate.attribute.repair): the element of the server is claimed, whatever attributes it has. -/
theorem other_el (M : Markers) (g : Bool) (tag : EName) (rs : List Rec) (click : List (Hnd (List Pkg00Front11.CAct))) (kids : List Nd) (as : List (Str × Str))
    {out : List (DNode Unit)} (h : Claims (decide (tag.name ≠ headTag) && special tag.name.toList && g) (repairL M (decide (tag.name ≠ headTag) && special tag.name.toList && g) kids) out) :
    Claims g (repair M g (.el tag rs click kids)) [.element tag.ns tag.name.toList as [] (inTag M tag out)] := by
  intro c rest hs hg h1 h2
  by_cases ht : tag.name = headTag
  · have hf : (decide (tag.name ≠ headTag) && special tag.name.toList && g) = false := by simp [ht]
    rw [hf] at h
    have hb := claims_between (g := false) (m := M.opening .head) (ms := [M.close]) h (by simp)
    simp only [ht, inTag, ite_true, liveL, liveN, piecesL, piecesN, List.append_nil, List.nil_append] at h1 h2
    have hr : rootOut M .head out = .comment (M.opening .head) :: (out ++ [M.close].map .comment) := by simp [rootOut]
    rw [hr] at h2
    cases hc : c.heads with
    | nil => rw [hc] at h2; simp at h2
    | cons p ps =>
      rw [hc] at h2
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h2
      obtain ⟨o, b1, b2, b3⟩ := hb ⟨p, ps⟩ [] hs (fun _ => fun _ _ h => by cases h) (by simpa using h2.1) h2.2
      have he : o.rest.here = [] := by cases hq : o.rest.here with
        | nil => rfl
        | cons a b => rw [hq] at b2; simp [Pkg00Front24.plainL] at b2
      refine ⟨_, by simp only [repair, ht, ite_true, hc, b1, he, List.isEmpty_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
      exact ⟨h1, b3⟩
  · have ht' : tag.name.toList ≠ headTag.toList := fun hh => ht (String.toList_inj.mp hh)
    by_cases hs' : special tag.name.toList = true
    · have hf : (decide (tag.name ≠ headTag) && special tag.name.toList && g) = g := by simp [ht, hs']
      rw [hf] at h
      simp only [inTag, ht, ite_false, liveL, liveN, piecesL, piecesN, ht', hs', ite_true, List.append_nil] at h1 h2
      obtain ⟨o, b1, b2⟩ := h c rest hs hg h1 h2
      exact ⟨o, by simp only [repair, ht, hs', ite_true, ite_false, b1], b2⟩
    · have hf : (decide (tag.name ≠ headTag) && special tag.name.toList && g) = false := by simp [hs']
      rw [hf] at h
      simp only [inTag, ht, ite_false, liveL, liveN, piecesL, piecesN, ht', hs', Bool.false_eq_true, List.append_nil, List.cons_append, List.nil_append] at h1 h2
      obtain ⟨n, ns', hc, p1, p2⟩ := plain_cons h1
      cases n with
      | el i ns n sv cs =>
        simp only [NN.plain, DNode.element.injEq] at p1
        obtain ⟨e1, e2, -, -, e3⟩ := p1
        obtain ⟨o, b1, b2, b3⟩ := h ⟨cs, c.heads⟩ [] hs (fun _ => fun _ _ h => by cases h) (by simpa using e3) h2
        have he : o.rest.here = [] := by cases hq : o.rest.here with
          | nil => rfl
          | cons a b => rw [hq] at b2; simp [Pkg00Front24.plainL] at b2
        refine ⟨_, by simp only [repair, ht, hs', hc, e1, e2, b1, he, List.isEmpty_nil, Bool.false_eq_true, ite_true, ite_false, and_self, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
        exact ⟨p2, b3⟩
      | com i d => cases p1
      | text i d => cases p1

/-- An item, or the content of a branch, for the content of any other one. -/
theorem other_item (M : Markers) (g : Bool) (k born : Nat) (hh : Bool) {kids : List Nd} {out : List (DNode Unit)} (h : Claims false (repairL M false kids) out) :
    Claims true (repair M g (.item k born true hh kids)) (out ++ [.comment M.sep]) := by
  intro c rest hs _ h1 h2
  simp only [liveL_append, headL_append, liveL, liveN, piecesL, piecesN, List.append_nil, List.append_assoc] at h1 h2
  obtain ⟨o, b1, b2, b3⟩ := h c _ hs (fun _ => stop_com _ _) h1 h2
  obtain ⟨q, d1, d2⟩ := claimM_plain b2
  refine ⟨_, by simp only [repair, ite_true, b1, d1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
  exact ⟨d2, b3⟩

/-- **Another branch of an `{#if}` block** (if.hydrate.mismatch): `t` is the branch of the client, `t'` that of the server, whose content can be skipped. -/
theorem other_if {M : Markers} (hM : M.OK) (g t t' : Bool) (r : Rec) (a b : List Tm) (L : Path) (env : Env) (born born' : Nat) {kids : List Nd} {out : List (DNode Unit)}
    (h : t = t' → Claims false (repairL M false kids) out) (hk : Skips M (liveL true out) ∧ piecesL true out = []) :
    Claims g (repair M g (.blk (.ifb a b) L env born false r [.item (if t then 0 else 1) born' true false kids])) (blk1 M (if t' then .ifT else .ifF) out) := by
  have ho : opens M (.ifb a b) [Nd.item (if t then 0 else 1) born' true false kids] = M.opening (if t then .ifT else .ifF) := by cases t <;> rfl
  have ho' : other M (.ifb a b) [Nd.item (if t then 0 else 1) born' true false kids] = some (M.opening (if t then .ifF else .ifT)) := by cases t <;> rfl
  intro c rest hs hg h1 h2
  simp only [repair, ho, ho', Option.bind_some]
  by_cases hb : t = t'
  · subst hb
    have h3 := other_item M (glue false []) (if t then 0 else 1) born' false (h rfl)
    have h4 : Claims false (repairL M false [.item (if t then 0 else 1) born' true false kids]) (out ++ [.comment M.sep]) := by
      intro c rest hs hg e1 e2
      obtain ⟨x, a1, a2, a3⟩ := h3 c rest hs (fun hh => by cases hh) e1 e2
      refine ⟨_, by simp only [repairL, a1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
      exact ⟨a2, a3⟩
    obtain ⟨o, b1, b2⟩ := claims_between (g := g) (m := M.opening (if t then .ifT else .ifF)) (ms := [M.close]) h4 (by simp) c rest hs hg
      (by rw [h1]; simp [blk1]) (by rw [h2]; simp [blk1])
    rw [b1]
    exact ⟨o, rfl, b2⟩
  · have hbr : (if t' then Branch.ifT else .ifF) = if t then .ifF else .ifT := by cases t <;> cases t' <;> first | rfl | exact absurd rfl hb
    have hne : (if t then Branch.ifF else .ifT) ≠ if t then .ifT else .ifF := by cases t <;> simp
    rw [hbr] at h1 h2
    rw [show blk1 M (if t then .ifF else .ifT) out = .comment (M.opening (if t then .ifF else .ifT)) :: (out ++ [M.sep, M.close].map .comment) from rfl] at h1 h2
    rw [live_block] at h1
    rw [pieces_block, hk.2, List.nil_append] at h2
    obtain ⟨o, a1, a2⟩ := claimM_plain h1
    have hn : claimM (M.opening (if t then .ifT else .ifF)) c.here = none := mark_other hM hne (by rw [a1]; rfl)
    obtain ⟨l, k1, k2⟩ := skips_append hk.1 (skips_sep hM) o.2 (.comment M.close :: rest) (by rw [a2]; simp)
    obtain ⟨n, l', rfl, p1, p2⟩ := plain_cons k1
    have hc : ∃ i, n = .com i M.close := by
      cases n with
      | com i d => simp only [NN.plain, DNode.comment.injEq] at p1; subst p1; exact ⟨i, rfl⟩
      | text i d => cases p1
      | el i ns n as cs => cases p1
    obtain ⟨i, rfl⟩ := hc
    have hsk : skipTo M 0 o.2 = some (.com i M.close :: l') := by rw [k2 0]; simp [skipTo]
    have hcl : claimM M.close (.com i M.close :: l') = some (.com i M.close, l') := by simp [claimM]
    refine ⟨_, by simp only [between, hn, shut, a1, make, hsk, hcl, Option.bind_eq_bind, Option.bind_none, Option.orElse_none, Option.bind_some, Option.pure_def]; rfl, ?_⟩
    exact ⟨p2, h2⟩

/-- **Other items of an `{#each}` block** (each.hydrate.count): the first items are claimed, whatever they were on the server; the others are created or removed. -/
theorem other_items {M : Markers} (hM : M.OK) {mk : Nat → Sto → Made Nd} {f : Nat → Sto → Sto × List (DNode Unit)}
    (hf : ∀ k S k' S', Claims true (repair M false (mk k S).n) ((f k' S').2 ++ [.comment M.sep])) (hi : ∀ k S, isItem (mk k S).n = true)
    (hk : ∀ k S, Skips M (liveL true (f k S).2) ∧ piecesL true (f k S).2 = []) :
    ∀ (ks ks' : List Nat) (S S' : Sto) (c : NCur) (rest : List (DNode Unit)), Pkg00Front24.plainL c.here = liveL true (itemsOut M (srvKeys f ks' S').2) ++ .comment M.close :: rest →
      ∃ o i l, repairI M (mkKeys mk ks S).n c = some o ∧ skipTo M 0 o.rest.here = some (.com i M.close :: l) ∧ Pkg00Front24.plainL l = rest ∧ o.rest.heads.map Pkg00Front24.plainL = c.heads.map Pkg00Front24.plainL
  | [], ks', S, S', c, rest, h => by
    obtain ⟨l, h1, h2⟩ := (skips_keys hM hk ks' S').1 c.here _ h
    obtain ⟨n, l', rfl, p1, p2⟩ := plain_cons h1
    cases n with
    | com i d =>
      simp only [NN.plain, DNode.comment.injEq] at p1; subst p1
      exact ⟨_, i, l', rfl, by rw [h2 0]; simp [skipTo], p2, rfl⟩
    | text i d => cases p1
    | el i ns n as cs => cases p1
  | k :: ks, [], S, S', c, rest, h => by
    simp only [srvKeys, itemsOut, liveL, List.nil_append] at h
    obtain ⟨n, l', hc, p1, p2⟩ := plain_cons h
    cases n with
    | com i d =>
      simp only [NN.plain, DNode.comment.injEq] at p1; subst p1
      refine ⟨_, i, l', by simp only [mkKeys, repairI, hc, claimM, ite_true, Option.isSome_some]; rfl, ?_, p2, rfl⟩
      simp only [make, hc, skipTo, ite_true]
    | text i d => cases p1
    | el i ns n as cs => cases p1
  | k :: ks, k' :: ks', S, S', c, rest, h => by
    simp only [srvKeys, itemsOut] at h
    rw [show (f k' S').2 ++ .comment M.sep :: itemsOut M (srvKeys f ks' (f k' S').1).2 = ((f k' S').2 ++ [.comment M.sep]) ++ itemsOut M (srvKeys f ks' (f k' S').1).2 by simp,
      liveL_append, List.append_assoc] at h
    obtain ⟨x, a1, a2, a3⟩ := hf k S k' S' c _ (c.heads.map Pkg00Front24.plainL) (fun hh => by cases hh) h (by rw [headL_append, (hk k' S').2]; rfl)
    have hc : claimM M.close c.here = none := item_close hM (hi k S) a1
    obtain ⟨y, i, l, b1, b2, b3, b4⟩ := other_items hM hf hi hk ks ks' (mk k S).S (f k' S').1 x.rest rest a2
    refine ⟨_, i, l, by simp only [mkKeys, repairI, hc, Option.isSome_none, Bool.false_eq_true, ite_false, repair_map M (same_mark _ _ _), a1, b1, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]; rfl, ?_⟩
    exact ⟨b2, b3, b4.trans a3⟩

/-- The content of an instance, for the output of any other one. -/
theorem other_inst (M : Markers) (g : Bool) (L : Path) (born : Nat) (pres lates : List Pkg00Front22.ENd) {tpl : List Nd} {out : List (DNode Unit)}
    (h : Claims false (repairL M false tpl) out) : Claims g (repair M g (.inst L born pres tpl lates)) (blk1 M .comp out) := by
  have := claims_between (g := g) (m := M.opening .comp) (ms := [M.sep, M.close]) h (by simp)
  intro c; simp only [repair]; exact this c

mutual
/-- **The output of the server for other values** (sec-hydration-repairs, conformance.profile.hydration): from the nodes that the server renders for a template
    node, in any scope and with any store and place, `repair` claims exactly these nodes for the node that `inst` creates in any other scope with any other store: other texts,
    attributes, branches and items are repaired. -/
theorem other_server {M : Markers} (hM : M.OK) : ∀ (t : Tm) (b g : Bool) (L L' : Path) (env env' : Env) (S S' : Sto), steadyN b t = true → (b = false → g = false) → EnvOK env → EnvOK env' →
    Claims g (repair M g (inst t L env S).n) (srv M t L' env' S').2
  | .text e, b, g, L, L', env, env', S, S', h, hb, h1, h2 => by
    simp only [steadyN, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hg := hb h.2
    subst hg
    exact other_text M (r := (newRec "" (e.close env) S).2) (close_html h1 h.1) (close_html h2 h.1) _
  | .el (.lit s) as click kids, b, g, L, L', env, env', S, S', h, hb, h1, h2 => by
    simp only [steadyN] at h
    simp only [inst, srv, Pkg00Front11.TagName.name]
    refine other_el M g s _ _ _ _ (other_serverL hM kids _ _ L L' 0 0 env env' _ _ h (fun hh => ?_) h1 h2)
    cases hx : decide (s.name ≠ headTag) && special s.name.toList with
    | false => rfl
    | true => rw [hx] at hh; exact hb hh
  | .el (.item _) _ _ _, _, _, _, _, _, _, _, _, h, _, _, _ => by cases h
  | .ifb c a b, _, g, L, L', env, env', S, S', h, _, h1, h2 => by
    simp only [steadyN, Bool.and_eq_true] at h
    have key := fun (t t' : Bool) => other_if hM g t t' (newRec "" (c.close env) S).2 a b L env S.now
    simp only [inst, srv]
    generalize (newRec "" (c.close env) S).2.v.v.truthy = t
    generalize (newRec "" (c.close env') S').2.v.v.truthy = t'
    cases t <;> cases t' <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    · exact other_if hM g false false _ a b L env _ _ (fun _ => other_serverL hM b false false _ _ 0 0 env env' _ _ h.2 id h1 h2) (skips_srvL hM b _ 0 env' _ h.1.1.2 h2)
    · exact other_if hM g false true _ a b L env _ _ (fun hh => by cases hh) (skips_srvL hM a _ 0 env' _ h.1.1.1 h2)
    · exact other_if hM g true false _ a b L env _ _ (fun hh => by cases hh) (skips_srvL hM b _ 0 env' _ h.1.1.2 h2)
    · exact other_if hM g true true _ a b L env _ _ (fun _ => other_serverL hM a false false _ _ 0 0 env env' _ _ h.1.2 id h1 h2) (skips_srvL hM a _ 0 env' _ h.1.1.1 h2)
  | .each keyed e body, _, g, L, L', env, env', S, S', h, _, h1, h2 => by
    simp only [steadyN, Bool.and_eq_true] at h
    have hx := other_items hM
      (mk := fun k T =>
        let p := putVar ((Blk.each keyed body).var L (e.close env) k) (newRec "" (e.close env) S).2.v k T
        let r := instL body (L ++ [k]) 0 (env ++ [itemOf L keyed (e.close env) k]) p.1
        ⟨r.S, r.evs, .item k T.now true false r.n, p.2 ++ r.ws⟩)
      (f := fun k S => srvL M body (L' ++ [k]) 0 (env' ++ [itemOf L' keyed (e.close env') k])
        (putVar ((Blk.each keyed body).var L' (e.close env') k) (newRec "" (e.close env') S').2.v k S).1)
      (fun k S k' S' => other_item M false k _ false (other_serverL hM body false false _ _ 0 0 _ _ _ _ h.2 id (env_item h1 L keyed _ k) (env_item h2 L' keyed _ k')))
      (fun k S => rfl) (fun k S => skips_srvL hM body _ 0 _ _ h.1 (env_item h2 L' keyed _ k))
    simp only [inst, srv]
    intro c rest hs hg e1 e2
    rw [show ∀ xs : List (DNode Unit), rootOut M .each xs = .comment (M.opening .each) :: (xs ++ [M.close].map .comment) from fun _ => rfl] at e1 e2
    rw [live_block] at e1
    rw [pieces_block, (skips_keys hM (fun k S => skips_srvL hM body _ 0 _ _ h.1 (env_item h2 L' keyed _ k)) _ _).2, List.nil_append] at e2
    obtain ⟨o, a1, a2⟩ := claimM_plain e1
    obtain ⟨x, i, l, b1, b2, b3, b4⟩ := hx (keysOf keyed (newRec "" (e.close env) S).2.v.v) (keysOf keyed (newRec "" (e.close env') S').2.v.v) (newRec "" (e.close env) S).1
      (newRec "" (e.close env') S').1 ⟨o.2, c.heads⟩ rest (by rw [a2]; simp)
    have hcl : claimM M.close (.com i M.close :: l) = some (.com i M.close, l) := by simp [claimM]
    refine ⟨_, by simp only [repair, shut, a1, b1, b2, hcl, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
    exact ⟨b3, b4.trans e2⟩
  | .comp props script body, _, g, L, L', env, env', S, S', h, _, h1, h2 => by
    simp only [steadyN, Bool.and_eq_true] at h
    simp only [inst, srv]
    exact other_inst M g L _ _ _ (other_serverL hM body false false L L' 0 0 _ _ _ _ h.2 id (env_script L script (env_props h1 h.1)) (env_script L' script (env_props h2 h.1)))

theorem other_serverL {M : Markers} (hM : M.OK) : ∀ (ts : List Tm) (b g : Bool) (L L' : Path) (i i' : Nat) (env env' : Env) (S S' : Sto), steadyL b ts = true → (b = false → g = false) →
    EnvOK env → EnvOK env' → Claims g (repairL M g (instL ts L i env S).n) (srvL M ts L' i' env' S').2
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _ => fun c rest hs _ h1 h2 => ⟨_, rfl, h1, h2⟩
  | t :: ts, b, g, L, L', i, i', env, env', S, S', h, hb, h1, h2 => by
    simp only [steadyL, Bool.and_eq_true] at h
    have hS := (Pkg00Front22.hyd_ok M t (L' ++ [i']) env' S').choose_spec.2
    simp only [instL, srvL]
    intro c rest hs hg e1 e2
    simp only [liveL_append, headL_append, List.append_assoc] at e1 e2
    obtain ⟨x, a1, a2, a3⟩ := other_server hM t (!stopS b ts) (glueT env g ts) (L ++ [i]) (L' ++ [i']) env env' S S' h.1
      (fun hh => stop_glue env ts g b hb (by simpa using hh)) h1 h2 c _ _ (fun hh => by
        rw [hS]
        exact Pkg00Front24.stops_inst M ts L' (i' + 1) env' _ g (by rw [glue_inst, ← glue_same h1 h2 ts g b h.2]; exact hh) rest hg) e1 e2
    obtain ⟨y, b1, b2, b3⟩ := other_serverL hM ts b g L L' (i + 1) (i' + 1) env env' (inst t (L ++ [i]) env S).S _ h.2 hb h1 h2 x.rest rest hs hg a2 a3
    refine ⟨_, by simp only [repairL, glue_inst, repair_map M (same_mark _ _ _), a1, b1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
    exact ⟨b2, b3⟩
end

/-! ## `hydrate` -/

/-- **`hydrate` on the output of `render` for other props** (hydrate.text.repair, hydrate.attribute.repair, if.hydrate.mismatch, each.hydrate.count, api.hydrate.interactive,
    conformance.profile.hydration): the server rendered the component `q` with the same template as `p`, but with any other props and any other initial values in its script; `ns` and
    `hs` are what the HTML parser makes of the two strings, whatever names the nodes have. If the source satisfies the two conditions of package 00-front-28 and `App.steady`, nothing is given
    up, there is no `hydration_mismatch`, also with `recover: false` no error, and the instance is that of `mount` for the props of the client. -/
theorem run_other {M : Markers} (hM : M.OK) {p q : App} (hb : q.body = p.body) (hs : p.steady = true) (hr : q.reads = true) (hc : q.bare = true) {ns : List NN} {hd : List (List NN)}
    (h1 : Pkg00Front24.plainL ns = Pkg00Front28.parseBody (Pkg00Front22.render M q)) (h2 : hd.map Pkg00Front24.plainL = Pkg00Front22.headPieces M q) (recover : Bool) :
    ∃ d, hydrateRun M recover p ns hd = .ok d ∧ d.lost = .none ∧ d.left.failed = false ∧ (d.st, d.evs) = Pkg00Front25.startY (Pkg00Front22.mountApp p) := by
  obtain ⟨d, k1, k2, k3, -, -, k5⟩ := run_hydrate hM p ns hd
  have hf : d.left.failed = false := by
    rw [(Pkg00Front28.read_render hM hr hc).1] at h1
    have hq : ∀ a : App, EnvOK (propEnv [] (a.props.map fun v => (Exp.lit v, false))) := fun a =>
      env_props env_nil (List.all_eq_true.mpr fun x hx => by obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx; rfl)
    have key : Claims false (repair M false (treeOf p)) (srv M q.tm [] [] .empty).2 := by
      simp only [treeOf, App.tm, inst, srv, hb]
      exact other_inst M false [] _ _ _ (other_serverL hM p.body false false [] [] 0 0 _ _ _ _ hs id (env_script [] p.script (hq p)) (env_script [] q.script (hq q)))
    simp only [Pkg00Front22.bodyNodes, Pkg00Front22.outNodes, rootOut, List.cons_append, live_comment, liveL_append, liveL, liveN, List.append_nil] at h1
    simp only [Pkg00Front22.headPieces, Pkg00Front22.outNodes, rootOut, List.cons_append, head_comment, headL_append, piecesL, piecesN, List.append_nil] at h2
    obtain ⟨r, a1, a2⟩ := Pkg00Front24.root_plain (M := M) (pre := []) (fun _ h => by cases h) h1
    obtain ⟨o, b1, b2, -⟩ := key ⟨r.2.2, hd⟩ [.comment M.close] [] (fun _ => stop_com _ _) a2 (by simpa using h2)
    obtain ⟨x, c1, -⟩ := claimM_plain b2
    rw [k3]
    unfold Pkg00Front28.hydrateDoc
    rw [a1, root_repair hM (Pkg00Front28.tidy_inst _ _ _ _), a1]
    simp only [Option.bind_some, b1, c1, Option.map_some, Option.isNone_some, Bool.false_eq_true, ite_false]
  refine ⟨d, ?_, k5 hf, hf, k2⟩
  cases recover with
  | true => exact k1
  | false => rw [run_refused hM p ns hd k1, hf]; rfl

/-- **The same output with another node before the end marker** (hydrate.mismatch.trailing, api.hydrate.mismatch-recover, api.hydrate.mismatch-no-recover): for the props of
    the server and any others, everything of the component is claimed and repaired first. So the attempt has all side effects of `mount`, all its effects are destroyed, and its
    warnings about attributes come before `hydration_mismatch`; then the component is mounted, or `hydration_failed` is thrown. -/
theorem other_trailing {M : Markers} (hM : M.OK) {p q : App} (hb : q.body = p.body) (hs : p.steady = true) {ns : List NN} {hd : List (List NN)} {pre more post : List (DNode Unit)} {x : DNode Unit}
    (hp : ∀ n ∈ pre, n ≠ .comment (M.opening .root)) (hx : ∀ d, x ≠ .text d) (hx' : x ≠ .comment M.close)
    (h1 : Pkg00Front24.plainL ns = pre ++ .comment (M.opening .root) :: (liveL true (srv M q.tm [] [] .empty).2 ++ (x :: more ++ .comment M.close :: post)))
    (h2 : hd.map Pkg00Front24.plainL = Pkg00Front22.headPieces M q) :
    ∃ r o, rootAt M ns = some r ∧ repair M false (treeOf p) ⟨r.2.2, hd⟩ = some o ∧
      let e : Lost := ⟨(Pkg00Front22.mountApp p).2, (treeOf p).stop, o.warns⟩
      (∃ d, hydrateRun M true p ns hd = .ok d ∧ d.lost = e ∧ d.left.failed = true ∧ d.left.warns = ["hydration_mismatch"]) ∧
        hydrateRun M false p ns hd = .error ("hydration_failed", e, ["hydration_mismatch"]) := by
  have hq : ∀ a : App, EnvOK (propEnv [] (a.props.map fun v => (Exp.lit v, false))) := fun a =>
    env_props env_nil (List.all_eq_true.mpr fun x hx => by obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx; rfl)
  have key : Claims false (repair M false (treeOf p)) (srv M q.tm [] [] .empty).2 := by
    simp only [treeOf, App.tm, inst, srv, hb]
    exact other_inst M false [] _ _ _ (other_serverL hM p.body false false [] [] 0 0 _ _ _ _ hs id (env_script [] p.script (hq p)) (env_script [] q.script (hq q)))
  simp only [Pkg00Front22.headPieces, Pkg00Front22.outNodes, rootOut, List.cons_append, head_comment, headL_append, piecesL, piecesN, List.append_nil] at h2
  obtain ⟨r, a1, a2⟩ := Pkg00Front24.root_plain (M := M) hp h1
  obtain ⟨o, b1, b2, -⟩ := key ⟨r.2.2, hd⟩ (x :: more ++ .comment M.close :: post) [] (fun _ d ys h => by simp only [List.cons_append, List.cons.injEq] at h; exact hx d h.1) a2 (by simpa using h2)
  have hc : claimM M.close o.rest.here = none := by
    cases hq : claimM M.close o.rest.here with
    | none => rfl
    | some q =>
      obtain ⟨c1, c2⟩ := Pkg00Front24.claimM_some hq
      rw [c1] at b2
      simp only [Pkg00Front24.plainL, List.cons_append, List.cons.injEq] at b2
      exact absurd (b2.1.symm.trans c2) hx'
  exact ⟨r, o, a1, b1, run_trailing hM p ns hd a1 b1 hc⟩

end SvelteSSR.Pkg00Front31
