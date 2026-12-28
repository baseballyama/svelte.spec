/-
  Annex D.7 (SvelteSSR), work package 00-front-24: hydration of the output of the server keeps every node of it
  (conformance.profile.hydration).

  `adopt_server`: on the nodes that the server renders for a component, whatever their names are, `adopt` succeeds and claims exactly
  these nodes. With `adopt_keeps` this gives `hydrate_keeps`: after `hydrate` on the HTML of `render`, every node of the target, and
  every node of `document.head` that belongs to a `<svelte:head>`, is still there, in the same place.
-/
import SvelteSSR.Pkg00Front24Adopt

namespace SvelteSSR.Pkg00Front24

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front11 hiding Fresh HOut Made MadeOk Quiet Reach Same St Twin batch batch_ok bodyNodes claimBlk client_mount client_unmount domL flush_ok handlersL headPieces hyd hydKeys hydL hydTag hydrateApp hydrate_html hydrate_runs inst instL inst_ok inst_okL mountApp outNodes reach_ok render renderHead runClient runHydrate runOps server_html srv srvKeys srvL stopL turns used

set_option autoImplicit false

/-! ## Marks do not matter -/

theorem glue_map {m : Mk} (h : Pkg00Front22.Same m) (g : Bool) : ∀ ns : List Nd, glue g (mapL m ns) = glue g ns
  | [] => rfl
  | .text r :: _ => by simp only [mapL, Nd.map, glue, (h r).2.2]
  | .el tag as click kids :: ns => by
    have : (mapL m kids).isEmpty = kids.isEmpty := by cases kids <;> rfl
    simp only [mapL, Nd.map, glue, glue_map h g ns, this]
  | .blk .. :: _ | .item .. :: _ | .inst .. :: _ => rfl

theorem opens_map (M : Markers) (m : Mk) (b : Blk) (items : List Nd) : opens M b (mapL m items) = opens M b items := by
  cases items with
  | nil => rfl
  | cons n _ => cases n <;> cases b <;> rfl

mutual
/-- Hydration does not depend on the marks of the effects. -/
theorem adopt_map (M : Markers) {m : Mk} (h : Pkg00Front22.Same m) : ∀ (n : Nd) (g : Bool), adopt M g (n.map m) = adopt M g n
  | .text r, g => by
    obtain ⟨h1, -, h2⟩ := h r
    funext c; simp only [Nd.map, adopt, h1, h2]
  | .el tag as click kids, g => by
    have hv : (as.map m.r).map (fun r => (r.name, r.v.v)) = as.map fun r => (r.name, r.v.v) := as_mark h as
    funext c; simp only [Nd.map, adopt, adoptL_map M h kids, hv]
  | .blk b L env born p r items, g => by funext c; simp only [Nd.map, adopt, adoptL_map M h items, opens_map]
  | .item k born s hh kids, g => by funext c; simp only [Nd.map, adopt, adoptL_map M h kids]
  | .inst L born pres tpl lates, g => by funext c; simp only [Nd.map, adopt, adoptL_map M h tpl]

theorem adoptL_map (M : Markers) {m : Mk} (h : Pkg00Front22.Same m) : ∀ (ns : List Nd) (g : Bool), adoptL M g (mapL m ns) = adoptL M g ns
  | [], _ => rfl
  | n :: ns, g => by funext c; simp only [mapL, adoptL, glue_map h, adopt_map M h n, adoptL_map M h ns]
end

/-! ## Nodes with names that are given nodes -/

theorem plain_cons {ns : List NN} {x : DNode Unit} {xs : List (DNode Unit)} (h : plainL ns = x :: xs) :
    ∃ n ns', ns = n :: ns' ∧ n.plain = x ∧ plainL ns' = xs := by
  cases ns with
  | nil => simp [plainL] at h
  | cons n ns => simp only [plainL, List.cons.injEq] at h; exact ⟨n, ns, rfl, h.1, h.2⟩

theorem claimM_plain {ns : List NN} {m : Str} {xs : List (DNode Unit)} (h : plainL ns = .comment m :: xs) :
    ∃ o, claimM m ns = some o ∧ plainL o.2 = xs := by
  obtain ⟨n, ns', rfl, h1, h2⟩ := plain_cons h
  cases n with
  | com i d => simp only [NN.plain, DNode.comment.injEq] at h1; subst h1; exact ⟨(.com i d, ns'), by simp only [claimM, ite_true], h2⟩
  | text i d => simp [NN.plain] at h1
  | el i ns n as cs => simp [NN.plain] at h1

theorem ends_plain : ∀ {ms : List Str} {ns : List NN} {xs : List (DNode Unit)}, plainL ns = ms.map .comment ++ xs →
    ∃ q, between.ends ms ns = some q ∧ plainL q.2 = xs
  | [], ns, _, h => ⟨([], ns), rfl, h⟩
  | m :: ms, ns, xs, h => by
    obtain ⟨o, h1, h2⟩ := claimM_plain h
    obtain ⟨q, h3, h4⟩ := ends_plain h2
    refine ⟨_, by simp only [between.ends, h1, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
    exact h4

theorem plain_take : ∀ (ns : List NN) (k : Nat), plainL (ns.take k) = (plainL ns).take k ∧ plainL (ns.drop k) = (plainL ns).drop k
  | [], k => by simp [plainL]
  | n :: ns, 0 => by simp [plainL]
  | n :: ns, k + 1 => by simp [plainL, plain_take ns k]

/-- The nodes do not begin with a Text node. -/
def Stop (xs : List (DNode Unit)) : Prop := ∀ d ys, xs ≠ .text d :: ys

/-- `f` claims exactly the server output `out`, whatever comes after it and whatever the names are. -/
def Claims (g : Bool) (f : NCur → Option AOut) (out : List (DNode Unit)) : Prop :=
  ∀ (c : NCur) (rest : List (DNode Unit)) (hs : List (List (DNode Unit))), (g = false → Stop rest) →
    plainL c.here = liveL true out ++ rest → c.heads.map plainL = piecesL true out ++ hs →
    ∃ o, f c = some o ∧ plainL o.rest.here = rest ∧ o.rest.heads.map plainL = hs

theorem stop_com (d : Str) (xs : List (DNode Unit)) : Stop (.comment d :: xs) := fun _ _ h => by cases h

theorem claims_between {g : Bool} {m : Str} {ms : List Str} {f : NCur → Option AOut} {out : List (DNode Unit)} (h : Claims false f out)
    (hm : ms ≠ []) : Claims g (between m ms f) (.comment m :: (out ++ ms.map .comment)) := by
  intro c rest hs _ h1 h2
  simp only [live_comment, head_comment, liveL_append, headL_append, live_comments, head_comments, List.append_nil, List.cons_append, List.append_assoc] at h1 h2
  obtain ⟨o, a1, a2⟩ := claimM_plain h1
  obtain ⟨r, b1, b2, b3⟩ := h ⟨o.2, c.heads⟩ (ms.map .comment ++ rest) hs (fun _ => by
    cases ms with
    | nil => exact absurd rfl hm
    | cons m ms => exact stop_com _ _) a2 h2
  obtain ⟨q, d1, d2⟩ := ends_plain b2
  refine ⟨_, by simp only [between, a1, b1, d1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
  exact ⟨d2, b3⟩

/-! ## The output of the server -/

theorem isHtml_iff (e : CE) : isHtml e = true ↔ ∃ ns e', e = .un (.html ns) e' := by
  constructor
  · intro h; unfold isHtml at h; split at h
    · exact ⟨_, _, rfl⟩
    · cases h
  · rintro ⟨_, _, rfl⟩; rfl

theorem claims_text (M : Markers) (g : Bool) (r : Rec) : Claims g (adopt M g (.text r)) (srvLeaf M r.e r.v.v.text) := by
  intro c rest hs hg h1 h2
  by_cases hh : isHtml r.e = true
  · obtain ⟨ns, e', he⟩ := (isHtml_iff _).mp hh
    simp only [he, srvLeaf, rootOut, List.cons_append, List.nil_append, live_comment, head_comment, liveL, piecesL, live_raw, head_raw, liveN, piecesN,
      List.append_nil, List.append_assoc] at h1 h2
    obtain ⟨o, a1, a2⟩ := claimM_plain h1
    have hx : claimHtml (htmlNodes ns r.v.v.text.toList) M.close o.2 = some (o.2.take (htmlNodes ns r.v.v.text.toList).length, o.2.drop (htmlNodes ns r.v.v.text.toList).length) := by
      unfold claimHtml; rw [ite_eq_left]; rw [(plain_take _ _).1, a2]; simp
    obtain ⟨q, d1, d2⟩ := claimM_plain (ns := o.2.drop (htmlNodes ns r.v.v.text.toList).length) (m := M.close) (xs := rest) (by rw [(plain_take _ _).2, a2]; simp)
    refine ⟨_, by simp only [adopt, he, a1, hx, d1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
    exact ⟨d2, h2⟩
  · have he : ∀ a b, r.e = .un (.html a) b → False := fun a b hb => hh ((isHtml_iff _).mpr ⟨a, b, hb⟩)
    have hl : srvLeaf M r.e r.v.v.text = if r.v.v.text = "" then [] else [.text r.v.v.text.toList] := by
      unfold srvLeaf; split
      · rename_i hb; exact (he _ _ hb).elim
      · rfl
    have ha : adopt M g (.text r) c = some (adoptText g r.v.v.text.toList c) := by
      simp only [adopt]
    rw [ha]
    refine ⟨_, rfl, ?_⟩
    rw [hl] at h1 h2
    by_cases hv : r.v.v.text = ""
    · simp only [hv, ite_true, liveL, piecesL, List.nil_append] at h1 h2
      unfold adoptText
      split
      · rename_i i d rs hc
        rw [hc] at h1
        cases g with
        | true => simp only [hv]; exact ⟨by simpa [hc] using h1, h2⟩
        | false => exact absurd h1.symm (hg rfl _ _)
      · exact ⟨h1, h2⟩
    · have hv' : r.v.v.text.toList ≠ [] := fun h => hv (by rw [← String.toList_inj, h]; rfl)
      simp only [hv, ite_false, liveL, piecesL, liveN, piecesN, List.nil_append, List.cons_append, List.append_nil] at h1 h2
      obtain ⟨n, ns', hc, p1, p2⟩ := plain_cons h1
      cases n with
      | text i d =>
        have : r.v.v.text.toList.isEmpty = false := by cases hq : r.v.v.text.toList <;> simp_all
        unfold adoptText
        simp only [hc, this, Bool.and_false, Bool.false_eq_true, ite_false]; exact ⟨p2, h2⟩
      | com i d => simp [NN.plain] at p1
      | el i ns n as cs => simp [NN.plain] at p1

theorem claims_el (M : Markers) (g : Bool) (tag : EName) (rs : List Rec) (click : List (Hnd (List CAct))) (kids : List Nd) (as : List (Str × Str))
    {out : List (DNode Unit)} (h : ∀ g, Claims g (adoptL M g kids) out) :
    Claims g (adopt M g (.el tag rs click kids)) [.element tag.ns tag.name.toList as [] (inTag M tag out)] := by
  intro c rest hs hg h1 h2
  by_cases ht : tag.name = headTag
  · have hb := claims_between (g := false) (m := M.opening .head) (ms := [M.close]) (h false) (by simp)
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
        | cons a b => rw [hq] at b2; simp [plainL] at b2
      refine ⟨_, by simp only [adopt, ht, ite_true, hc, b1, he, List.isEmpty_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
      exact ⟨h1, b3⟩
  · have ht' : tag.name.toList ≠ headTag.toList := fun hh => ht (String.toList_inj.mp hh)
    by_cases hs' : special tag.name.toList = true
    · simp only [inTag, ht, ite_false, liveL, liveN, piecesL, piecesN, ht', hs', ite_true, List.append_nil] at h1 h2
      obtain ⟨o, b1, b2⟩ := h g c rest hs hg h1 h2
      exact ⟨o, by simp only [adopt, ht, hs', ite_true, ite_false, b1], b2⟩
    · simp only [inTag, ht, ite_false, liveL, liveN, piecesL, piecesN, ht', hs', Bool.false_eq_true, List.append_nil, List.cons_append, List.nil_append] at h1 h2
      obtain ⟨n, ns', hc, p1, p2⟩ := plain_cons h1
      cases n with
      | el i ns n sv cs =>
        simp only [NN.plain, DNode.element.injEq] at p1
        obtain ⟨e1, e2, -, -, e3⟩ := p1
        obtain ⟨o, b1, b2, b3⟩ := h false ⟨cs, c.heads⟩ [] hs (fun _ => fun _ _ h => by cases h) (by simpa using e3) h2
        have he : o.rest.here = [] := by cases hq : o.rest.here with
          | nil => rfl
          | cons a b => rw [hq] at b2; simp [plainL] at b2
        refine ⟨_, by simp only [adopt, ht, hs', hc, e1, e2, b1, he, List.isEmpty_nil, Bool.false_eq_true, ite_true, ite_false, and_self, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
        exact ⟨p2, b3⟩
      | com i d => simp [NN.plain] at p1
      | text i d => simp [NN.plain] at p1

theorem claims_item (M : Markers) (g : Bool) (k born : Nat) (hh : Bool) {kids : List Nd} {out : List (DNode Unit)} (h : Claims false (adoptL M false kids) out) :
    Claims true (adopt M g (.item k born true hh kids)) (out ++ [.comment M.sep]) := by
  intro c rest hs _ h1 h2
  simp only [liveL_append, headL_append, liveL, liveN, piecesL, piecesN, List.append_nil, List.append_assoc] at h1 h2
  obtain ⟨o, b1, b2, b3⟩ := h c _ hs (fun _ => stop_com _ _) h1 h2
  obtain ⟨q, d1, d2⟩ := claimM_plain b2
  refine ⟨_, by simp only [adopt, ite_true, b1, d1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
  exact ⟨d2, b3⟩

/-- The output of a node and that of the nodes after it. -/
theorem claims_cons (M : Markers) (g : Bool) {n : Nd} {ns : List Nd} {a b : List (DNode Unit)} (h1 : ∀ g, Claims g (adopt M g n) a) (h2 : Claims g (adoptL M g ns) b)
    (hs : glue g ns = false → ∀ rest, (g = false → Stop rest) → Stop (liveL true b ++ rest)) : Claims g (adoptL M g (n :: ns)) (a ++ b) := by
  intro c rest hs' hg e1 e2
  simp only [liveL_append, headL_append, List.append_assoc] at e1 e2
  obtain ⟨x, a1, a2, a3⟩ := h1 _ c _ _ (fun hh => hs hh rest hg) e1 e2
  obtain ⟨y, b1, b2, b3⟩ := h2 x.rest rest hs' hg a2 a3
  refine ⟨_, by simp only [adoptL, a1, b1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
  exact ⟨b2, b3⟩

/-- After the nodes `ns` with the output `out` no Text node comes first if `glue` says so. -/
def Stops (ns : List Nd) (out : List (DNode Unit)) : Prop :=
  ∀ g, glue g ns = false → ∀ rest, (g = false → Stop rest) → Stop (liveL true out ++ rest)

theorem items_ok (M : Markers) {f : Nat → Sto → Sto × List (DNode Unit)} {h : Nat → Sto → Pkg00Front22.Made Nd}
    (hf : ∀ k S, (∀ g, Claims true (adopt M g (h k S).n) ((f k S).2 ++ [.comment M.sep])) ∧ (f k S).1 = (h k S).S) :
    ∀ (ks : List Nat) (S : Sto), Claims false (adoptL M false (mkKeys h ks S).n) (itemsOut M (Pkg00Front22.srvKeys f ks S).2)
  | [], S => fun c rest hs _ h1 h2 => ⟨_, rfl, h1, h2⟩
  | k :: ks, S => by
    obtain ⟨h1, h2⟩ := hf k S
    have h3 := items_ok M hf ks (h k S).S
    simp only [Pkg00Front22.srvKeys, mkKeys, itemsOut]
    rw [h2, show ∀ (a : List (DNode Unit)) c b, a ++ c :: b = (a ++ [c]) ++ b from fun a c b => by simp]
    intro c rest hs hg e1 e2
    rw [liveL_append, List.append_assoc] at e1
    rw [headL_append, List.append_assoc] at e2
    obtain ⟨x, a1, a2, a3⟩ := h1 (glue false (mkKeys h ks (h k S).S).n) c _ _ (fun hh => by cases hh) e1 e2
    obtain ⟨y, b1, b2, b3⟩ := h3 x.rest rest hs hg a2 a3
    refine ⟨_, by simp only [adoptL, adopt_map M (same_mark _ _ _), a1, b1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
    exact ⟨b2, b3⟩

theorem inst_nil {ts : List Tm} {L : Path} {i : Nat} {env : Env} {S : Sto} (h : (Pkg00Front22.instL ts L i env S).n.isEmpty = true) : ts = [] := by
  cases ts with
  | nil => rfl
  | cons t ts => simp [Pkg00Front22.instL] at h

/-- After a node that can be followed by a Text node, `glue` says so. -/
theorem stops_inst (M : Markers) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto),
    Stops (Pkg00Front22.instL ts L i env S).n (Pkg00Front22.srvL M ts L i env S).2
  | [], _, _, _, _ => fun g hg rest hr => by simpa [Pkg00Front22.srvL, liveL] using hr hg
  | t :: ts, L, i, env, S => fun g hg rest hr => by
    have ih := stops_inst M ts L (i + 1) env (Pkg00Front22.inst t (L ++ [i]) env S).S g
    have hS := (Pkg00Front22.hyd_ok M t (L ++ [i]) env S).choose_spec.2
    simp only [Pkg00Front22.instL, Pkg00Front22.srvL, liveL_append, List.append_assoc, hS] at hg ⊢
    cases t with
    | text e =>
      simp only [Pkg00Front22.inst, Nd.map, glue, (same_mark _ _ _ _).2.2, Bool.not_eq_false'] at hg
      obtain ⟨a, b, he⟩ := (isHtml_iff _).mp hg
      have he : e.close env = .un (.html a) b := he
      simp only [Pkg00Front22.srv, he, srvLeaf, rootOut, List.cons_append, live_comment]
      exact stop_com _ _
    | el tag as click kids =>
      simp only [Pkg00Front22.inst, Nd.map, glue] at hg
      simp only [Pkg00Front22.srv, liveL, liveN, List.append_nil]
      by_cases ht : (tag.name env).name = headTag
      · simp only [ht, ite_true] at hg ⊢; exact ih hg rest hr
      · have ht' : (tag.name env).name.toList ≠ headTag.toList := fun hh => ht (String.toList_inj.mp hh)
        simp only [ht, ht', ite_false] at hg ⊢
        split at hg
        · rename_i hs
          simp only [hs, ite_true, inTag, ht, ite_false]
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hg
          have hk : kids = [] := inst_nil (L := L ++ [i]) (i := 0) (env := env) (S := (Pkg00Front22.newAs env as S).1) (by
            have := hg.1
            cases hq : (Pkg00Front22.instL kids (L ++ [i]) 0 env (Pkg00Front22.newAs env as S).1).n with
            | nil => rfl
            | cons a b => rw [hq] at this; simp [mapL] at this)
          subst hk
          simpa [Pkg00Front22.srvL, liveL] using ih hg.2 rest hr
        · rename_i hs
          simp only [hs]; exact fun _ _ h => by simp at h
    | ifb c a b =>
      simp only [Pkg00Front22.srv]
      split <;> (simp only [blk1, List.cons_append, live_comment]; exact stop_com _ _)
    | each keyed c body => simp only [Pkg00Front22.srv, rootOut, List.cons_append, live_comment]; exact stop_com _ _
    | comp props script body => simp only [Pkg00Front22.srv, blk1, List.cons_append, live_comment]; exact stop_com _ _

theorem blk1_eq (M : Markers) (b : Branch) (out : List (DNode Unit)) : blk1 M b out = .comment (M.opening b) :: (out ++ [M.sep, M.close].map .comment) := rfl

theorem claims_branch (M : Markers) (g : Bool) (br : Branch) (k born : Nat) (r : Rec) (bl : Blk) (L : Path) (env : Env) {kids : List Nd}
    {out : List (DNode Unit)} (ho : opens M bl [.item k born true false kids] = M.opening br) (h : Claims false (adoptL M false kids) out) :
    Claims g (adopt M g (.blk bl L env born false r [.item k born true false kids])) (blk1 M br out) := by
  have h1 := claims_item M false k born false h
  have h2 : Claims false (adoptL M false [.item k born true false kids]) (out ++ [.comment M.sep]) := by
    intro c rest hs hg e1 e2
    obtain ⟨x, a1, a2, a3⟩ := h1 c rest hs (fun hh => by cases hh) e1 e2
    refine ⟨_, by simp only [adoptL, glue, a1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
    exact ⟨a2, a3⟩
  have h3 := claims_between (g := g) (m := M.opening br) (ms := [M.close]) h2 (by simp)
  have he : blk1 M br out = .comment (M.opening br) :: ((out ++ [.comment M.sep]) ++ [M.close].map .comment) := by simp [blk1]
  rw [he]
  intro c; simp only [adopt, ho]; exact h3 c

mutual
/-- **Hydration of server output** (sec-hydrateroot, conformance.profile.hydration): from the nodes that the server renders for a template
    node, whatever their names are and whatever comes after them, `adopt` claims exactly these nodes for the node that `inst` creates. -/
theorem adopt_server (M : Markers) : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto) (g : Bool),
    Claims g (adopt M g (Pkg00Front22.inst t L env S).n) (Pkg00Front22.srv M t L env S).2
  | .text e, L, env, S, g => claims_text M g (Pkg00Front22.newRec "" (e.close env) S).2
  | .el tag as click kids, L, env, S, g => by
    simp only [Pkg00Front22.inst, Pkg00Front22.srv]
    exact claims_el M g _ _ _ _ _ fun g => adoptL_server M kids L 0 env _ g
  | .ifb c a b, L, env, S, g => by
    simp only [Pkg00Front22.inst, Pkg00Front22.srv]
    split
    · exact claims_branch M g .ifT 0 _ _ _ _ _ (by simp [opens, Nd.key]) (adoptL_server M a _ 0 _ _ false)
    · exact claims_branch M g .ifF 1 _ _ _ _ _ (by simp [opens, Nd.key]) (adoptL_server M b _ 0 _ _ false)
  | .each keyed c body, L, env, S, g => by
    have h := items_ok M
      (f := fun k S' => Pkg00Front22.srvL M body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k])
        (putVar ((Blk.each keyed body).var L (c.close env) k) (Pkg00Front22.newRec "" (c.close env) S).2.v k S').1)
      (h := fun k S' =>
        let p := putVar ((Blk.each keyed body).var L (c.close env) k) (Pkg00Front22.newRec "" (c.close env) S).2.v k S'
        let r := Pkg00Front22.instL body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) p.1
        ⟨r.S, r.evs, .item k S'.now true false r.n, p.2 ++ r.ws⟩)
      (fun k S' => ⟨fun g => claims_item M g k _ false (adoptL_server M body _ 0 _ _ false), (Pkg00Front22.hyd_okL M body _ _ _ _).choose_spec.2⟩)
      (keysOf keyed (Pkg00Front22.newRec "" (c.close env) S).2.v.v) (Pkg00Front22.newRec "" (c.close env) S).1
    exact claims_between (g := g) (m := M.opening .each) (ms := [M.close]) h (by simp)
  | .comp props script body, L, env, S, g => by
    simp only [Pkg00Front22.inst, Pkg00Front22.srv, blk1_eq]
    exact claims_between (g := g) (adoptL_server M body L 0 _ _ false) (by simp)

theorem adoptL_server (M : Markers) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto) (g : Bool),
    Claims g (adoptL M g (Pkg00Front22.instL ts L i env S).n) (Pkg00Front22.srvL M ts L i env S).2
  | [], _, _, _, _, _ => fun c rest hs _ h1 h2 => ⟨_, rfl, h1, h2⟩
  | t :: ts, L, i, env, S, g => by
    have hS := (Pkg00Front22.hyd_ok M t (L ++ [i]) env S).choose_spec.2
    simp only [Pkg00Front22.instL, Pkg00Front22.srvL, hS]
    exact claims_cons M g (fun g => by rw [adopt_map M (same_mark _ _ _)]; exact adopt_server M t _ env S g)
      (adoptL_server M ts L (i + 1) env _ g) fun hg rest hr => stops_inst M ts L (i + 1) env _ g hg rest hr
end

/-! ## The whole target -/

/-- The nodes before the root marker, the marker, and the others (step 2 of sec-hydrate). -/
def rootAt (M : Markers) : List NN → Option (List NN × NN × List NN)
  | [] => none
  | n :: ns => match claimM (M.opening .root) [n] with
    | some _ => some ([], n, ns)
    | none => (rootAt M ns).map fun r => (n :: r.1, r.2)

/-- What `hydrate` leaves in the target and in `document.head` (sec-hydrate), for the tree `n` that the instance creates with the values of
    the client: `ns` are the children of the target, `hs` the contents of the `<svelte:head>` elements. -/
def adoptRoot (M : Markers) (n : Nd) (ns : List NN) (hs : List (List NN)) : Option AOut := do
  let r ← rootAt M ns
  let o ← adopt M false n ⟨r.2.2, hs⟩
  let q ← claimM M.close o.rest.here
  pure ⟨r.1 ++ r.2.1 :: (o.here ++ q.1 :: q.2), o.heads ++ o.rest.heads, ⟨[], []⟩, o.warns⟩

theorem root_some {M : Markers} : ∀ {ns : List NN} {r : List NN × NN × List NN}, rootAt M ns = some r → ns = r.1 ++ r.2.1 :: r.2.2 ∧ r.2.1.plain = .comment (M.opening .root)
  | [], _, h => by cases h
  | n :: ns, r, h => by
    simp only [rootAt] at h
    split at h
    · rename_i o ho; cases h
      have := claimM_some ho; simp only [List.cons.injEq] at this; exact ⟨rfl, by rw [this.1.1]; exact this.2⟩
    · obtain ⟨r', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨a, b⟩ := root_some h1; exact ⟨by rw [a]; rfl, b⟩

theorem root_plain {M : Markers} : ∀ {pre : List (DNode Unit)} {ns : List NN} {rest : List (DNode Unit)}, (∀ n ∈ pre, n ≠ .comment (M.opening .root)) →
    plainL ns = pre ++ .comment (M.opening .root) :: rest → ∃ r, rootAt M ns = some r ∧ plainL r.2.2 = rest
  | [], ns, rest, _, h => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := plain_cons h
    obtain ⟨o, h3, -⟩ := claimM_plain (ns := [n]) (m := M.opening .root) (xs := []) (by simp [plainL, h1])
    refine ⟨_, by simp only [rootAt, h3]; rfl, ?_⟩
    exact h2
  | x :: pre, ns, rest, hp, h => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := plain_cons h
    obtain ⟨r, h3, h4⟩ := root_plain (fun n hn => hp n (.tail _ hn)) h2
    have : claimM (M.opening .root) [n] = none := by
      cases hc : claimM (M.opening .root) [n] with
      | none => rfl
      | some o => have := claimM_some hc; simp only [List.cons.injEq] at this; exact absurd (h1.symm.trans (by rw [this.1.1]; exact this.2)) (hp x (.head _))
    refine ⟨_, by simp only [rootAt, this, h3, Option.map_some]; rfl, ?_⟩
    exact h4

/-- **`hydrate` keeps every node of the target** (html-tag.hydrate.adopt, sec-hydrate, conformance.profile.hydration): whatever the target
    contains, and whatever values the server rendered, if hydration succeeds then all nodes with a name, those of the server output and
    those before and after it, are still there, in the same order and the same parents, and so in `document.head`. -/
theorem hydrate_keeps {M : Markers} {n : Nd} {ns : List NN} {hs : List (List NN)} {o : AOut} (h : adoptRoot M n ns hs = some o) :
    oldL o.here = oldL ns ∧ o.heads.map oldL = hs.map oldL := by
  simp only [adoptRoot, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨r, h1, x, h2, q, h3, rfl⟩ := h
  obtain ⟨⟨a, k1, k2⟩, hs', k3, k4⟩ := adopt_keeps M n _ _ _ h2
  have a1 := (root_some h1).1; have a3 := (claimM_some h3).1
  dsimp only at k1 k3
  constructor
  · rw [a1, k1, a3]; simp [oldL_append, oldL, k2]
  · simp [k3, k4]

/-- **`hydrate` leaves the values of the client** (hydrate.text.repair, hydrate.attribute.repair): the nodes between those that were around
    the server output are, but for comments, the DOM of the instance, if it has only values that hydration repairs. -/
theorem hydrate_dom {M : Markers} {n : Nd} (hm : mendsN n = true) {ns : List NN} {hs : List (List NN)} {o : AOut} (h : adoptRoot M n ns hs = some o) :
    ∃ pre post hr, stripList (plainL o.here) = pre ++ liveL true n.dom ++ post ∧
      o.heads.map (fun h => stripList (plainL h)) = piecesL true n.dom ++ hr := by
  simp only [adoptRoot, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨r, h1, x, h2, q, h3, rfl⟩ := h
  obtain ⟨k1, k2⟩ := adopt_dom M n _ _ _ hm h2
  refine ⟨stripList (plainL r.1), stripList (plainL q.2), x.rest.heads.map fun h => stripList (plainL h), ?_, by simp [k2]⟩
  simp [plainL_append, plainL, (root_some h1).2, (claimM_some h3).2, stripList_append, stripList, stripNode, k1]

/-- **`hydrate` on the output of `render` keeps all of its nodes** (conformance.profile.hydration): for every component whose server output
    the HTML parser reads back, and whatever names the nodes have that it makes of the two strings. -/
theorem hydrate_adopts (M : Markers) (p : AppX) (h : Pkg00Front22.ReadBack M p) {ns : List NN} {hs : List (List NN)}
    (h1 : plainL ns = parseHtml (Pkg00Front22.render M p.lower))
    (h2 : hs.map plainL = splitHeads (M.opening .head) (parseHtml (Pkg00Front22.renderHead M p.lower))) :
    ∃ n o, (Pkg00Front22.mountApp p.lower).1.tree = some n ∧ adoptRoot M n ns hs = some o ∧ oldL o.here = oldL ns ∧ o.heads.map oldL = hs.map oldL := by
  rw [h.1] at h1; rw [h.2] at h2
  simp only [Pkg00Front22.bodyNodes, Pkg00Front22.headPieces, Pkg00Front22.outNodes, rootOut, List.cons_append, live_comment, head_comment, liveL_append, headL_append, liveL, piecesL,
    liveN, piecesN, List.append_nil] at h1 h2
  obtain ⟨r, a1, a2⟩ := root_plain (M := M) (pre := []) (fun _ h => by cases h) h1
  obtain ⟨o, b1, b2, -⟩ := adopt_server M p.lower.tm [] [] .empty false ⟨r.2.2, hs⟩ [.comment M.close] [] (fun _ => stop_com _ _) a2 (by simpa using h2)
  obtain ⟨q, c1, -⟩ := claimM_plain b2
  have he : adoptRoot M (Pkg00Front22.inst p.lower.tm [] [] .empty).n ns hs = some ⟨r.1 ++ r.2.1 :: (o.here ++ q.1 :: q.2), o.heads ++ o.rest.heads, ⟨[], []⟩, o.warns⟩ := by
    simp only [adoptRoot, a1, b1, c1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  exact ⟨_, _, rfl, he, hydrate_keeps he⟩

end SvelteSSR.Pkg00Front24
