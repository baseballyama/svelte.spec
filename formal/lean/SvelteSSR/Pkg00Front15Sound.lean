/-
  Annex D.7 (SvelteSSR), work package 00-front-15: what the renderer writes is what the document specifies
  (`exec_sound`): every step of the renderer that ends, normally or with an exception, ends as `Spec` says.
-/
import SvelteSSR.Pkg00Front15Glue

namespace SvelteSSR.Pkg00Front15

open SvelteCore SvelteRender SvelteSSR
open SvelteSSR.Pkg11Bindings04 (BItem BExpr BCtx Start Sel childSel)

set_option autoImplicit false

variable {V σ : Type}

theorem js_ok {α : Type} {x : Mo σ V α} {m : Mem V σ} {f : α → Mem V σ → Ret V σ} {a : α} {s : σ}
    (h : x m.w.st = (.ok a, s)) : js x m f = f a (m.put s) := by unfold js; rw [h]

theorem js_err {α : Type} {x : Mo σ V α} {m : Mem V σ} {f : α → Mem V σ → Ret V σ} {e : Err V} {s : σ}
    (h : x m.w.st = (.error e, s)) : js x m f = (some e, m.put s) := by unfold js; rw [h]

variable {P : Prog} {H : Host V σ} {M : Markers} [OkMarkers M]

/-- The end `r` of the step `j` that started in `m` is as specified, unless the renderer is stuck. -/
def SoundAt (P : Prog) (H : Host V σ) (j : Job V) (m : Mem V σ) (r : Ret V σ) : Prop :=
  Stuck r ∨ ∃ res, Spec P H m.sel j m.w res r.2.w ∧ Meets H.plain m r res r.2.w

theorem sa_js {α : Type} {x : Mo σ V α} {j : Job V} {m m1 : Mem V σ} {f : α → Mem V σ → Ret V σ}
    (he : ∀ v s, x m1.w.st = (.error (.js v), s) → Spec P H m.sel j m.w (.throw v) (m1.w.put s))
    (hk : ∀ a s, x m1.w.st = (.ok a, s) → SoundAt P H j m (f a (m1.put s))) : SoundAt P H j m (js x m1 f) := by
  cases h : x m1.w.st with
  | mk r s =>
    cases r with
    | ok a => rw [js_ok h]; exact hk a s h
    | error e =>
      rw [js_err h]
      cases e with
      | js v => exact .inr ⟨.throw v, he v s h, rfl, rfl⟩
      | model t => exact .inl ⟨t, rfl⟩

theorem sa_throw {j : Job V} {m m' : Mem V σ} {v : V} (h : Spec P H m.sel j m.w (.throw v) m'.w) :
    SoundAt P H j m (some (.js v), m') := .inr ⟨.throw v, h, rfl, rfl⟩

theorem sa_done {j : Job V} {m m' : Mem V σ} {w : World σ} {o : Out} (g : Good H.plain { m with w := w } m' o)
    (h : Spec P H m.sel j m.w (.ok o) m'.w) : SoundAt P H j m (done m') := .inr ⟨.ok o, h, rfl, g.world⟩

theorem sa_tr {j j' : Job V} {m m1 : Mem V σ} {T : Ret V σ → Ret V σ} {f : Out → Out} {r : Ret V σ}
    (t : Tr H.plain m1 m T f) (ih : SoundAt P H j' m1 r)
    (h : ∀ res w', Spec P H m1.sel j' m1.w res w' → Spec P H m.sel j m.w (res.map f) w') : SoundAt P H j m (T r) := by
  rcases ih with ih | ⟨res, h1, h2⟩
  · exact .inl (t.stuck ih)
  · have k := t.meets h2
    have e : (T r).2.w = r.2.w := k.1
    exact .inr ⟨res.map f, e ▸ h _ _ h1, rfl, k.2⟩

theorem sa_trI {j j' : Job V} {m m1 : Mem V σ} {T : Ret V σ → Ret V σ} {r : Ret V σ}
    (t : Tr H.plain m1 m T id) (ih : SoundAt P H j' m1 r)
    (h : ∀ res w', Spec P H m1.sel j' m1.w res w' → Spec P H m.sel j m.w res w') : SoundAt P H j m (T r) :=
  sa_tr t ih fun res w' k => (Res.map_id res).symm ▸ h res w' k

/-- A block. -/
theorem sa_block {rec : Job V → Mem V σ → Ret V σ} (ih : ∀ j m, SoundAt P H j m (rec j m)) {j j' : Job V}
    {m m1 : Mem V σ} {b : Branch} (hm : ∃ w, m1 = { m with w := w })
    (h : ∀ res w', Spec P H m.sel j' m1.w res w' → Spec P H m.sel j m.w res w') :
    SoundAt P H j m (block M b m1 (rec j')) := by
  obtain ⟨w, rfl⟩ := hm
  exact sa_trI (tr_block H.plain m w (M.opening b) M.close) (ih j' _) fun res w' k => h res w' (by rwa [mark_w, mark_sel] at k)

theorem tr_wrap (pl : Str → Str) (m : Mem V σ) (w : World σ) (g : Ns) (ds : Str) :
    Tr pl { m with w := w, out := [] } m
      (fun r => next r fun m' => done (({ m' with out := m.out, sel := m.sel, rc := m.rc } : Mem V σ).element (wrapper g ds).1
        (wrapper g ds).2.1 (wrapper g ds).2.2 m'.out)) (Out.on (wrapN g ds)) := by
  refine Tr.world (w := w) (tr_buffer (m := { m with w := w }) (g := fun k m => m.element (wrapper g ds).1
    (wrapper g ds).2.1 (wrapper g ds).2.2 k) (fun k m1 => by rw [element_emit]; rfl) fun k ks m1 hrc h => ?_)
  obtain ⟨h1, h3⟩ := wrapper_facts g ds
  have := good_element (pl := pl) (m := m1) (k := k) (ks := ks) _ _ (wrapper g ds).2.2 h1 (by rw [hrc]; exact h)
  simpa [guard, h3, wrapN] using this

theorem tr_plain (pl : Str → Str) (m : Mem V σ) (w : World σ) (ns : Ns) (n : Str) (as : List (Str × Str))
    (hv : voidIn ns n = false) :
    Tr pl { m with w := w, out := [], rc := true } m
      (fun r => next r fun m' => done (({ m' with out := m.out, sel := m.sel, rc := m.rc } : Mem V σ).element ns n as
        (({ m' with out := m.out, sel := m.sel, rc := m.rc } : Mem V σ).shown ns n m'.out)))
      (Out.on fun ks => [.element ns n as [] (txt (flatL pl ks))]) := by
  refine Tr.world (w := w) (tr_buffer (m := { m with w := w }) (g := fun k m1 => m1.element ns n as (m1.shown ns n k))
    (fun k m1 => by rw [element_emit]; rfl) fun k ks m1 hrc h => ?_)
  have h : k = flatL pl ks := h
  subst h
  exact good_text ns n as (flatL pl ks) hv

theorem tr_nodes (pl : Str → Str) (m : Mem V σ) (w : World σ) (sel : Option (Sel V)) (ns : Ns) (n : Str)
    (as : List (Str × Str)) (hn : commentsIn ns n = true) :
    Tr pl { m with w := w, out := [], sel := sel } m
      (fun r => next r fun m' => done (({ m' with out := m.out, sel := m.sel, rc := m.rc } : Mem V σ).element ns n as
        (if m.rc then m'.out else guard ns n m'.out))) (Out.on fun ks => [.element ns n as [] ks]) := by
  refine Tr.world (w := w) (tr_buffer (m := { m with w := w }) (g := fun k m1 => m1.element ns n as
    (if m.rc then k else guard ns n k)) (fun k m1 => by rw [element_emit]; rfl) fun k ks m1 hrc h => ?_)
  have := good_element (pl := pl) (m := m1) (k := k) (ks := ks) ns n as hn (by rw [hrc]; exact h)
  rwa [hrc] at this

section step
variable {rec : Job V → Mem V σ → Ret V σ} (ih : ∀ j m, SoundAt P H j m (rec j m))
include ih

theorem elem_sound (own : Nat) (sc : Scope V) (ns : Ns) (name : String) (d : Bool) (items : List Item)
    (hash : Option String) (kids : List Nd) (m : Mem V σ) :
    SoundAt P H (.elem own sc ns name d items hash kids) m (elemStep H rec own sc ns name d items hash kids m) := by
  unfold elemStep
  refine sa_js (fun v s h => .tag_throw h) fun t s h => ?_
  simp only []
  split
  · rename_i hk
    refine sa_done (w := m.w.put s) (good_void ns _ _ (kids_void.mpr hk)) ?_
    rw [element_emit]
    exact .void h hk
  · rename_i c hk
    refine sa_done (w := m.w.put s) (good_given H.plain ns name _ c (not_void (by rw [hk]; exact nofun))) ?_
    rw [element_emit]
    exact .given h hk
  · rename_i ps hk
    refine sa_js (fun v s' h' => .parts_throw h hk h') fun u s' h' => ?_
    refine sa_done (w := (m.w.put s).put s') (good_text ns _ _ u.1.toList (not_void (by rw [hk]; exact nofun))) ?_
    rw [element_emit]
    exact .parts h hk h'
  · rename_i hk
    exact sa_tr (tr_plain H.plain m (m.w.put s) ns name.toList _ (not_void (by rw [hk]; exact nofun))) (ih (.frag own sc kids) _) fun res w' k => .plain h hk k
  · rename_i hk
    exact sa_tr (tr_nodes H.plain m (m.w.put s) (childSel H.S name t m.sel) ns name.toList _ (kids_nodes hk)) (ih (.frag own sc kids) _) fun res w' k => .nodes h hk k

theorem boundary_sound (own : Nat) (sc : Scope V) (p f : SProp) (ks : List Nd) (m : Mem V σ) :
    SoundAt P H (.node own sc (.boundary p f ks)) m (node H M rec own sc m (.boundary p f ks)) := by
  unfold node
  refine sa_js (fun v s h => .failed_throw h) fun fv s h => sa_js (fun v s' h' => .pending_throw h h') fun pv s' h' => ?_
  have k := ih (inner H own sc ks pv) (((m.put s).put s').mark (M.opening .boundary))
  generalize rec (inner H own sc ks pv) (((m.put s).put s').mark (M.opening .boundary)) = r at k ⊢
  obtain ⟨e, m1⟩ := r
  rcases k with ⟨t, k⟩ | ⟨res, k1, k2⟩
  · cases k
    exact .inl ⟨t, rfl⟩
  · rw [mark_w, mark_sel] at k1
    cases res with
    | ok o =>
      obtain ⟨k3, -, k4⟩ := k2.ok
      cases k3
      refine sa_done (w := (m.w.put s).put s') (o := o) (Good.markL (k4.markR M.close)) ?_
      rw [mark_w]
      exact .boundary h h' k1
    | throw e =>
      obtain ⟨k3, -⟩ := k2.throw
      cases k3
      simp only []
      split
      · rename_i hh
        exact sa_throw (.rethrow h h' k1 hh)
      · rename_i g tr hh
        exact sa_js (fun v s2 h2 => .transform_throw h h' k1 hh h2) fun u s2 h2 =>
          sa_block ih ⟨_, rfl⟩ fun res w' k => .failed h h' k1 hh h2 k

theorem node_sound (own : Nat) (sc : Scope V) (n : Nd) (m : Mem V σ) :
    SoundAt P H (.node own sc n) m (node H M rec own sc m n) := by
  cases n with
  | text ps =>
    exact sa_js (fun v s h => .text_throw h) fun t s h =>
      sa_done (w := m.w.put s) (good_emit (adds_txt _ _ _)) (.text h)
  | comment d => exact sa_done (w := m.w) (good_comment _ _ _) (by rw [mark_w]; exact .comment)
  | html e =>
    refine sa_js (fun v s h => .html_throw h) fun t s h => ?_
    refine sa_done (w := m.w.put s) (Good.markL ((good_markup t.toList).markR M.close)) ?_
    simp only [mark_w, Mem.markup, Mem.emit]
    exact .html h
  | elem ns name items hash kids =>
    exact sa_trI (tr_id H.plain m m.w) (ih (.elem own sc ns name false items hash kids) m) fun res w' k => .elem k
  | dyn ns e items hash kids =>
    refine sa_js (fun v s h => .dyn_throw h) fun v s h => ?_
    split
    · rename_i hv
      exact sa_js (fun u s' h' => .dyn_tag h hv h') fun t s' h' =>
        sa_block ih ⟨_, rfl⟩ fun res w' k => .dyn h hv h' k
    · rename_i hv
      rw [Bool.not_eq_true] at hv
      refine sa_done (w := m.w.put s) (Good.markL (good_mark _ _ M.close)) ?_
      simp only [mark_w]
      exact .dyn_none h hv
  | ifb e a b =>
    refine sa_js (fun v s h => .if_throw h) fun v s h => ?_
    split
    · rename_i hv
      exact sa_block ih ⟨_, rfl⟩ fun res w' k => .if_true h hv k
    · rename_i hv
      rw [Bool.not_eq_true] at hv
      exact sa_block ih ⟨_, rfl⟩ fun res w' k => .if_false h hv k
  | each e c i k b f =>
    refine sa_js (fun v s h => .each_throw h) fun v s h => sa_js (fun v s h' => .each_list h h') fun xs s' h' => ?_
    cases xs with
    | nil => exact sa_block ih ⟨_, rfl⟩ fun res w' k => .each_else h h' k
    | cons x xs => exact sa_block ih ⟨_, rfl⟩ fun res w' k => .each h h' k
  | key e b => exact sa_block ih ⟨m.w, rfl⟩ fun res w' k => .key k
  | await e p tp tb cp cb =>
    refine sa_js (fun v s h => .await_throw h) fun v s h => ?_
    split
    · rename_i hv
      exact sa_js (fun u s' h' => .await_call h hv h') fun u s' h' =>
        sa_block ih ⟨_, rfl⟩ fun res w' k => .await_pending h hv h' k
    · rename_i hv
      rw [Bool.not_eq_true] at hv
      exact sa_js (fun u s' h' => .await_bind h hv h') fun u s' h' =>
        sa_block ih ⟨_, rfl⟩ fun res w' k => .await_then h hv h' k
  | snippet n sid => exact sa_done (w := m.w) (Good.refl _ _) (.quiet rfl)
  | const p i => exact sa_done (w := m.w) (Good.refl _ _) (.quiet rfl)
  | decl d => exact sa_done (w := m.w) (Good.refl _ _) (.quiet rfl)
  | silent is => exact sa_done (w := m.w) (Good.refl _ _) (.quiet rfl)
  | debug es =>
    exact sa_js (fun v s h => .debug_throw h) fun vs s h => sa_js (fun v s h' => .debug_log h h') fun _ s' h' =>
      sa_done (w := (m.w.put s).put s') (Good.refl _ _) (.debug h h')
  | render f as o =>
    refine sa_js (fun v s h => .render_throw h) fun t s h => ?_
    cases t with
    | none =>
      refine sa_done (w := m.w.put s) (good_mark _ _ _) ?_
      rw [mark_w]
      exact .render_none h
    | some t => exact sa_block ih ⟨_, rfl⟩ fun res w' k => .render h k
  | comp c d is ss k =>
    refine sa_js (fun v s h => .comp_name h) fun t s h => ?_
    cases t with
    | none =>
      refine sa_done (w := m.w.put s) (good_mark _ _ _) ?_
      rw [mark_w]
      exact .comp_none h
    | some cid =>
      exact sa_js (fun v s' h' => .comp_props h h') fun q s' h' =>
        sa_block ih ⟨_, rfl⟩ fun res w' k => .comp h h' k
  | slot n is fb =>
    refine sa_js (fun v s h => .slot_throw h) fun ps s h => ?_
    split
    · rename_i c hc
      exact sa_block ih ⟨_, rfl⟩ fun res w' k => .slot h hc k
    · rename_i hc
      exact sa_block ih ⟨_, rfl⟩ fun res w' k => .slot_none h hc k
  | wrap g ps ks =>
    refine sa_js (fun v s h => .wrap_throw h) fun ds s h => ?_
    exact sa_tr (tr_wrap H.plain m (m.w.put s) g ds) (ih (.nodes own sc ks) _) fun res w' k => .wrap h k
  | boundary p f ks => exact boundary_sound ih own sc p f ks m
  | head ks =>
    exact sa_tr (tr_head H.plain m _ _) (ih (.frag own sc ks) _) fun res w' k => .head k
  | title ps =>
    exact sa_js (fun v s h => .title_throw h) fun t s h => sa_done (w := m.w.put s) (o := { title := some t.toList })
      ⟨rfl, rfl, ⟨[], adds_nil _ _, (List.append_nil _).symm⟩, ⟨[], adds_nil _ _, (List.append_nil _).symm⟩, rfl⟩ (.title h)

theorem nodes_sound (own : Nat) (sc : Scope V) (n : Nd) (ns : List Nd) (m : Mem V σ) :
    SoundAt P H (.nodes own sc (n :: ns)) m (next (rec (.node own sc n) m) (rec (.nodes own sc ns))) := by
  have k := ih (.node own sc n) m
  generalize rec (.node own sc n) m = r at k ⊢
  obtain ⟨e, m1⟩ := r
  rcases k with ⟨t, k⟩ | ⟨res, k1, k2⟩
  · cases k; exact .inl ⟨t, rfl⟩
  · cases res with
    | throw v =>
      obtain ⟨k3, -⟩ := k2.throw
      cases k3
      exact sa_throw (.cons_throw k1)
    | ok a =>
      obtain ⟨k3, -, g⟩ := k2.ok
      cases k3
      exact sa_tr ⟨fun _ _ => rfl, fun _ _ g' => ⟨_, rfl, rfl, g.trans g'⟩⟩ (T := id) (ih (.nodes own sc ns) m1)
        fun res w' k => .cons k1 (g.sel ▸ k)

theorem rows_sound (own : Nat) (sc : Scope V) (c : Option Js) (i : Option String) (b : List Nd) (x : V) (xs : List V)
    (j : Nat) (m : Mem V σ) : SoundAt P H (.rows own sc c i b (x :: xs) j) m (js (itemSc H sc c i x j) m fun s m =>
      next (rec (.frag own s b) m) fun m => rec (.rows own sc c i b xs (j + 1)) (m.mark M.sep)) := by
  refine sa_js (fun v s h => .rows_bind h) fun sc' s h => ?_
  have k := ih (.frag own sc' b) (m.put s)
  generalize rec (.frag own sc' b) (m.put s) = r at k ⊢
  obtain ⟨e, m1⟩ := r
  rcases k with ⟨t, k⟩ | ⟨res, k1, k2⟩
  · cases k; exact .inl ⟨t, rfl⟩
  · cases res with
    | throw v =>
      obtain ⟨k3, -⟩ := k2.throw
      cases k3
      exact sa_throw (.rows_throw h k1)
    | ok a =>
      obtain ⟨k3, -, g⟩ := k2.ok
      cases k3
      have g := (Good.world g).markR M.sep
      exact sa_tr ⟨fun _ _ => rfl, fun _ _ g' => ⟨_, rfl, rfl, g.trans g'⟩⟩ (T := id)
        (ih (.rows own sc c i b xs (j + 1)) (m1.mark M.sep)) fun res w' k => by
          rw [g.sel, mark_w] at k
          exact .rows h k1 k

omit [OkMarkers M] in
theorem inst_sound (cid : Nat) (ps : List (String × V)) (own : Nat) (psc : Scope V) (bs : List (Back V)) (m : Mem V σ) :
    SoundAt P H (.inst cid ps own psc bs) m (step P H M rec (.inst cid ps own psc bs) m) := by
  unfold step
  simp only []
  split
  · rename_i d hd
    refine sa_js (fun v s h => .script_throw hd h) fun sc s h => ?_
    have k := ih (.tmpl m.w.next sc d.body) (({ m with w := m.w.enter cid d.css.isSome } : Mem V σ).put s)
    generalize rec (.tmpl m.w.next sc d.body) (({ m with w := m.w.enter cid d.css.isSome } : Mem V σ).put s) = r at k ⊢
    obtain ⟨e, m1⟩ := r
    rcases k with ⟨t, k⟩ | ⟨res, k1, k2⟩
    · cases k; exact .inl ⟨t, rfl⟩
    · cases res with
      | throw v =>
        obtain ⟨k3, -⟩ := k2.throw
        cases k3
        exact sa_throw (.inst_throw hd h k1)
      | ok o =>
        obtain ⟨k3, -, g⟩ := k2.ok
        cases k3
        simp only [next]
        refine sa_js (fun v s' h' => .after_throw hd h k1 h') fun on s' h' => ?_
        exact .inr ⟨.ok o, .inst hd h k1 h', rfl, ⟨g.sel, g.rc, g.out, g.head, g.title⟩⟩
  · exact .inl ⟨_, rfl⟩

omit [OkMarkers M] in
theorem tmpl_sound (own : Nat) (sc : Scope V) (b : List Nd) (m : Mem V σ) :
    SoundAt P H (.tmpl own sc b) m (step P H M rec (.tmpl own sc b) m) := by
  unfold step
  simp only []
  have k := ih (.frag own sc b) { m with w := m.w.fresh own }
  generalize rec (.frag own sc b) { m with w := m.w.fresh own } = r at k ⊢
  obtain ⟨e, m1⟩ := r
  rcases k with ⟨t, k⟩ | ⟨res, k1, k2⟩
  · cases k; exact .inl ⟨t, rfl⟩
  · cases res with
    | throw v =>
      obtain ⟨k3, -⟩ := k2.throw
      cases k3
      exact sa_throw (.tmpl_throw k1)
    | ok o =>
      obtain ⟨k3, -, g⟩ := k2.ok
      cases k3
      simp only [next]
      split
      · rename_i hd
        exact sa_trI (tr_id H.plain m m1.w) (ih (.tmpl own sc b) { m with w := m1.w }) fun res w' k =>
          .again k1 (by simpa using hd) k
      · rename_i hd
        exact sa_done (w := m.w.fresh own) g (.tmpl k1 (by simpa using hd))

theorem step_sound (j : Job V) (m : Mem V σ) : SoundAt P H j m (step P H M rec j m) := by
  cases j with
  | frag own sc ns =>
    refine sa_js (fun v s h => .frag_throw h) fun s s' h => ?_
    exact sa_trI (tr_id H.plain m (m.w.put s')) (ih (.nodes own s (hoist [] [] [] ns)) (m.put s')) fun res w' k =>
      .frag h (by rwa [hoist_order] at k)
  | nodes own sc ns =>
    cases ns with
    | nil => exact sa_done (w := m.w) (Good.refl _ _) .nil
    | cons n ns => exact nodes_sound ih own sc n ns m
  | node own sc n => exact node_sound ih own sc n m
  | rows own sc c i b xs j =>
    cases xs with
    | nil => exact sa_done (w := m.w) (Good.refl _ _) .rows_nil
    | cons x xs => exact rows_sound ih own sc c i b x xs j m
  | elem own sc ns name d items hash kids => exact elem_sound ih own sc ns name d items hash kids m
  | call v vs =>
    unfold step
    simp only []
    split
    · rename_i sid own clo hv
      split
      · rename_i d hd
        refine sa_js (fun u s h => .call_bind hv hd h) fun s s' h => ?_
        exact sa_trI (tr_id H.plain m (m.w.put s')) (ih (.frag own s d.body) (m.put s')) fun res w' k => .call hv hd h k
      · exact .inl ⟨_, rfl⟩
    · rename_i hv
      split
      · rename_i f hf
        refine sa_js (fun u s h => .raw_throw hv hf h) fun t s h => ?_
        refine sa_done (w := m.w.put s) (Good.markL ((good_markup t).markR M.close)) ?_
        simp only [mark_w, Mem.markup, Mem.emit]
        exact .raw hv hf h
      · rename_i hf
        exact sa_throw (.call_not hv hf)
  | inst cid ps own psc bs => exact inst_sound ih cid ps own psc bs m
  | tmpl own sc b => exact tmpl_sound ih own sc b m

end step

/-- **What the renderer does is specified** (conformance.profile.ssr, sec-renderinstance): for every program, host, choice of
    markers that can be written in comments, and state, a step of the renderer that ends normally adds the output of `Spec` to its buffers, as HTML text with
    markers; one that ends with an exception ends with the exception of `Spec`; and the state of the program afterwards is
    that of `Spec`. The alternative `Stuck` is the bound on nested steps, or a program that no compiler accepts. -/
theorem exec_sound (P : Prog) (H : Host V σ) (M : Markers) [OkMarkers M] : ∀ (n : Nat) (j : Job V) (m : Mem V σ),
    SoundAt P H j m (exec P H M n j m)
  | 0, _, _ => .inl ⟨_, rfl⟩
  | n + 1, j, m => step_sound (exec_sound P H M n) j m

end SvelteSSR.Pkg00Front15
