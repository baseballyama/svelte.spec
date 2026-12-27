/-
  Annex D.7 (SvelteSSR), package 06-props-10: `$props.id()` during a server render (props.id.string,
  props.id.server-unique, sec-props-id-server), for every component tree, whatever its instances do, and
  also when bindings make templates render again.
-/
import SvelteSSR.Pkg06Props10Decl

namespace SvelteSSR.Pkg06Props10

open SvelteReactivity.StateExt (sid_inj)

/-! ## The instances get distinct values -/

/-- Every event. -/
abbrev AnyEv : Ev → Prop := fun _ => True

theorem code_any (b0 : Nat) (env : Env) : Code b0 env AnyEv := ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩

theorem sub_any (C : Cfg) (b0 : Nat) (path : IPath) : Sub C b0 path AnyEv :=
  ⟨fun _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ => trivial⟩

theorem tpl_any (C : Cfg) (b0 : Nat) (env : Env) : Tpl C b0 env AnyEv := ⟨code_any _ _, sub_any _ _ _, fun _ _ _ => trivial⟩

theorem slots_any (b0 : Nat) (P : PObj) : SlotsOK b0 AnyEv P := fun _ _ _ _ => .inr (code_any _ _)

theorem uidOf_inj {pre : Option Str} {m n : Nat} (h : uidOf pre m = uidOf pre n) : m = n := ((sid_inj decimal pre pre m n).mp h).2

/-- Consecutive numbers give distinct identifiers. -/
theorem uids_nodup {l : List Str} {pre : Option Str} {a n : Nat} (h : l = (List.range' a n).map (uidOf pre)) : l.Nodup := by
  subst h
  refine List.pairwise_map.mpr (List.Pairwise.imp ?_ List.nodup_range')
  exact fun h e => h (uidOf_inj e)

theorem mem_uids {Δ : List Ev} {u : Str} : u ∈ uids Δ ↔ ∃ p, .uid p u ∈ Δ := by
  unfold uids
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    split at h
    · cases h; exact ⟨_, he⟩
    · cases h
  · rintro ⟨p, h⟩; exact ⟨_, h, rfl⟩

/-- If the identifiers are distinct, an identifier belongs to one instance. -/
theorem uid_owner : ∀ {Δ : List Ev}, (uids Δ).Nodup → ∀ {p q : IPath} {u : Str}, .uid p u ∈ Δ → .uid q u ∈ Δ → p = q
  | [], _, _, _, _, h, _ => by cases h
  | e :: Δ, hn, p, q, u, h1, h2 => by
    have e1 : uids (e :: Δ) = uids [e] ++ uids Δ := uids_append [e] Δ
    rw [e1, List.nodup_append] at hn
    rcases List.mem_cons.mp h1 with rfl | k1 <;> rcases List.mem_cons.mp h2 with k2 | k2
    · cases k2; rfl
    · exact absurd rfl (hn.2.2 u (by simp [uids]) u (mem_uids.mpr ⟨_, k2⟩))
    · subst k2; exact absurd rfl (hn.2.2 u (by simp [uids]) u (mem_uids.mpr ⟨_, k1⟩))
    · exact uid_owner hn.2.1 k1 k2

/-! ## The output has the values of its instances -/

/-- A computation only adds events. -/
theorem Runs.grows {pre : Option Str} {p : IPath} {X : Ev → Prop} {α : Type} {Q : α → Prop} {m : M α} (h : Runs pre 0 p X Q m) {s s' : St}
    {r : Except Err α} (hm : m s = (r, s')) : ∃ Δ, s'.trace = s.trace ++ Δ := by
  obtain ⟨Δ, g, _⟩ := h s (Nat.zero_le _)
  rw [hm] at g
  exact ⟨Δ, g.trace⟩

/-- The identifiers of the output are, in this order, among those that instances got. -/
def OutIds (m : M (List OT)) : Prop :=
  ∀ s s' o, m s = (.ok o, s') → ∃ Δ, s'.trace = s.trace ++ Δ ∧ (idsL o).Sublist (uids Δ)

theorem idsL_append : ∀ (a b : List OT), idsL (a ++ b) = idsL a ++ idsL b
  | [], _ => rfl
  | t :: a, b => by simp only [List.cons_append, idsL, idsL_append a b, List.append_assoc]

/-- What the declaration of `$props.id()` does. -/
theorem rId_ok {C : Cfg} {env env0 : Env} {b : Bool} {u : Option Str} {s s1 : St} (h : rId C env b s = (.ok (env0, u), s1)) :
    (b = false ∧ u = none ∧ env0 = env ∧ s1 = s) ∨
    (b = true ∧ u = some (uidOf C.pre (s.nextId + 1)) ∧ env0 = env.add s.cells.length ∧
      s1 = ({ s with nextId := s.nextId + 1, trace := s.trace ++ [.uid env.path (uidOf C.pre (s.nextId + 1))] } : St).push
        (.str (String.ofList (uidOf C.pre (s.nextId + 1))))) := by
  unfold rId at h
  cases b
  · simp only [Bool.false_eq_true, ite_false, pure_eq, pure_apply] at h
    cases h; exact .inl ⟨rfl, rfl, rfl, rfl⟩
  · simp only [ite_true, bind_eq, pure_eq] at h
    rw [bind_ok (m := issue C env.path) rfl, alloc_bind, pure_apply] at h
    simp only [Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact .inr ⟨rfl, rfl, rfl, rfl⟩

theorem outIds_settle {q : IPath} {body : M (List OT)} {pre : Option Str} (hr : Runs pre 0 q AnyEv Any body) (hb : OutIds body) :
    ∀ n, OutIds (settle q body n)
  | 0 => by intro s s' o h; unfold settle at h; cases h
  | n + 1 => by
    intro s s' o h
    unfold settle at h
    simp only [bind_eq, pure_eq] at h
    rw [bind_ok (m := startRender q) rfl] at h
    obtain ⟨o1, s1, h1, h⟩ := bind_ok_inv h
    rw [bind_ok (m := readSettled) rfl] at h
    split at h
    · rw [pure_apply] at h; cases h
      obtain ⟨Δ, e, k⟩ := hb _ _ _ h1
      exact ⟨[.render q] ++ Δ, by rw [e]; simp, by rw [uids_append]; exact k.trans (List.sublist_append_right _ _)⟩
    · obtain ⟨Δ1, e1⟩ := hr.grows h1
      obtain ⟨Δ, e, k⟩ := outIds_settle hr hb n _ _ _ h
      exact ⟨[.render q] ++ Δ1 ++ Δ, by rw [e, e1]; simp, by rw [uids_append]; exact k.trans (List.sublist_append_right _ _)⟩

mutual
theorem outIds_node (C : Cfg) : ∀ (n : Node) (env : Env), OutIds (rNode C env n)
  | .text e, env => by
    intro s s' o h
    unfold rNode at h
    simp only [bind_eq, pure_eq] at h
    obtain ⟨v, s1, h1, h⟩ := bind_ok_inv h
    rw [pure_apply] at h; cases h
    obtain ⟨Δ, e⟩ := (runs_ev (pre := C.pre) (p := env.path) e env (code_any 0 env)).grows h1
    exact ⟨Δ, e, by simp [idsL, OT.ids]⟩
  | .el tag kids, env => by
    intro s s' o h
    unfold rNode at h
    simp only [bind_eq, pure_eq] at h
    obtain ⟨v, s1, h1, h⟩ := bind_ok_inv h
    rw [pure_apply] at h; cases h
    obtain ⟨Δ, e, k⟩ := outIds_frag C kids env _ _ _ h1
    exact ⟨Δ, e, by simpa [idsL, OT.ids] using k⟩
  | .ifc e a b, env => by
    intro s s' o h
    unfold rNode at h
    simp only [bind_eq, pure_eq] at h
    obtain ⟨v, s1, h1, h⟩ := bind_ok_inv h
    obtain ⟨Δ1, e1⟩ := (runs_ev (pre := C.pre) (p := env.path) e env (code_any 0 env)).grows h1
    split at h <;>
    · obtain ⟨o1, s2, h2, h⟩ := bind_ok_inv h
      rw [pure_apply] at h; cases h
      obtain ⟨Δ, e, k⟩ := outIds_frag C _ env _ _ _ h2
      refine ⟨Δ1 ++ Δ, by rw [e, e1, List.append_assoc], ?_⟩
      rw [uids_append]
      exact (by simpa [idsL, OT.ids] using k : (idsL _).Sublist _).trans (List.sublist_append_right _ _)
  | .comp args content c, env => by
    intro s s' o h
    unfold rNode at h
    simp only [bind_eq, pure_eq] at h
    obtain ⟨r, s1, h1, h⟩ := bind_ok_inv h
    obtain ⟨⟨o1, fs⟩, s2, h2, h⟩ := bind_ok_inv h
    obtain ⟨_, s3, h3, h⟩ := bind_ok_inv h
    rw [pure_apply] at h; cases h
    obtain ⟨Δ1, e1⟩ := (runs_rArgs (pre := C.pre) (p := env.path) (code_any 0 env) args).grows h1
    obtain ⟨Δ2, e2, k⟩ := outIds_comp C c _ _ _ _ _ _ h2
    obtain ⟨Δ3, e3⟩ := (runs_writeBack (pre := C.pre) (p := env.path) (b0 := 0) (X := AnyEv) C
      (fun k env b _ => code_any 0 env) (fun _ _ _ => trivial) fs).grows h3
    refine ⟨Δ1 ++ Δ2 ++ Δ3, by rw [e3, e2, e1]; simp, ?_⟩
    rw [uids_append, uids_append, List.append_assoc]
    refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
    refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
    simpa [idsL] using k
theorem outIds_frag (C : Cfg) : ∀ (f : Frag) (env : Env), OutIds (rFrag C env f)
  | .nil, env => by
    intro s s' o h
    unfold rFrag at h
    rw [pure_eq, pure_apply] at h; cases h
    exact ⟨[], by simp, by simp [idsL]⟩
  | .cons n rest, env => by
    intro s s' o h
    unfold rFrag at h
    simp only [bind_eq, pure_eq] at h
    obtain ⟨a, s1, h1, h⟩ := bind_ok_inv h
    obtain ⟨b, s2, h2, h⟩ := bind_ok_inv h
    rw [pure_apply] at h; cases h
    obtain ⟨Δ1, e1, k1⟩ := outIds_node C n env _ _ _ h1
    obtain ⟨Δ2, e2, k2⟩ := outIds_frag C rest env _ _ _ h2
    exact ⟨Δ1 ++ Δ2, by rw [e2, e1, List.append_assoc], by rw [idsL_append, uids_append]; exact k1.append k2⟩
theorem outIds_comp (C : Cfg) : ∀ (c : Comp) (path : IPath) (P : PObj) (s s' : St) (o : OT) (fs : List (String × Val)),
    rComp C path P c s = (.ok (o, fs), s') → ∃ Δ, s'.trace = s.trace ++ Δ ∧ o.ids.Sublist (uids Δ)
  | .mk usesId decl script body, path, P, s, s', o, fs, h => by
    obtain ⟨⟨env0, u, s1, env1, locals, s2, env2, s3, kids, s4, h1, h2, h3, h4, rfl, _, rfl⟩⟩ := rComp_ok h
    obtain ⟨Δ2, e2⟩ := (runs_rDecl (pre := C.pre) (p := env0.path) C (slots_any 0 P) (code_any 0 env0) decl).grows h2
    obtain ⟨Δ3, e3⟩ := (runs_rScript (pre := C.pre) (p := env1.path) script env1 (code_any 0 env1)).grows h3
    have hr : Runs C.pre 0 env2.path AnyEv Any (rFrag C env2 body) := runs_frag C body env2 (tpl_any C 0 env2)
    have hp : env2.path = s.nInst :: path := by
      have p0 : env0.path = s.nInst :: path := by
        rcases rId_ok h1 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl
      obtain ⟨_, _, q1⟩ := (runs_rDecl (pre := C.pre) (p := env0.path) C (slots_any 0 P) (code_any 0 env0) decl).at (Nat.zero_le _) h2
      obtain ⟨_, _, q2⟩ := (runs_rScript (pre := C.pre) (p := env1.path) script env1 (code_any 0 env1)).at (Nat.zero_le _) h3
      rw [(q2 _ rfl).path, (q1 _ rfl).path, p0]
    rw [hp] at hr
    obtain ⟨Δ4, e4, k4⟩ := outIds_settle hr (outIds_frag C body env2) _ _ _ _ h4
    obtain ⟨Δ1, e1, k1⟩ : ∃ Δ1, s1.trace = s.trace ++ Δ1 ∧ uids Δ1 = u.toList := by
      rcases rId_ok h1 with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩
      · exact ⟨[], by simp, rfl⟩
      · exact ⟨[.uid _ _, .alloc _], by simp only [St.push, List.append_assoc]; rfl, rfl⟩
    refine ⟨Δ1 ++ (Δ2 ++ Δ3 ++ Δ4), by dsimp only; rw [e4, e3, e2, e1]; simp, ?_⟩
    rw [uids_append, k1, OT.ids]
    refine (List.Sublist.refl _).append (k4.trans ?_)
    rw [uids_append]; exact List.sublist_append_right _ _
end

/-- A render that completes renders its root. -/
theorem render_ok {C : Cfg} {props : List (String × Val)} {c : Comp} {o : OT} {s : St} (h : render C props c = (.ok o, s)) :
    (∃ r, SvelteReactivity.StateExt.renderStart C.pre = .ok r) ∧ ∃ P fs, rComp C [] P c {} = (.ok (o, fs), s) := by
  unfold render at h
  split at h
  · cases h
  · rename_i r hr
    split at h
    · rename_i h1; cases h; exact ⟨⟨r, hr⟩, _, _, h1⟩
    · cases h

/-- **props.id.server-unique, the values**: in every server render of every tree of components, whatever its
    instances evaluate, however often a binding makes a template render again, and for every `idPrefix`,

    * two instances never get the same value of `$props.id()`: a value belongs to one instance, and no
      value is given twice;
    * the values in the output are, in this order, values that instances got, and they are distinct. -/
theorem server_unique {C : Cfg} {props : List (String × Val)} {c : Comp} {o : OT} {s : St} (h : render C props c = (.ok o, s)) :
    (uids s.trace).Nodup ∧ (∀ p q u, .uid p u ∈ s.trace → .uid q u ∈ s.trace → p = q) ∧
      o.ids.Sublist (uids s.trace) ∧ o.ids.Nodup := by
  obtain ⟨_, P, fs, h⟩ := render_ok h
  obtain ⟨Δ, g, _⟩ := (runs_comp (b0 := 0) (X := AnyEv) C c [] P (sub_any C 0 []) (slots_any 0 P)).at (Nat.zero_le _) h
  obtain ⟨Δ', e, k⟩ := outIds_comp C c _ _ _ _ _ _ h
  have e1 : s.trace = Δ := by simpa using g.trace
  have e2 : s.trace = Δ' := by simpa using e
  have hn : (uids s.trace).Nodup := by rw [e1]; exact uids_nodup g.uids
  exact ⟨hn, fun p q u => uid_owner hn, by rw [e2]; exact k, by rw [e2] at hn; exact hn.sublist k⟩

/-! ## The value that the script gets -/

/-- **props.id.string, on the server**: an instance that calls `$props.id()` gets a String, the value with the
    next number of the render, before anything else of its script is evaluated. It is the value of the first
    variable of the instance, in the whole script and template (`env2`), and the output of the instance has
    exactly this value (props.id.server-unique). -/
theorem server_id {C : Cfg} {path : IPath} {P : PObj} {decl : Decl} {script : List Stmt} {body : Frag} {s s' : St} {o : OT}
    {fs : List (String × Val)} (ph : Phases C path P true decl script body s o fs s') :
    ∃ u : Str, u = uidOf C.pre (s.nextId + 1) ∧ o = .inst (some u) ph.kids ∧ ph.s1.trace = s.trace ++ [.uid (s.nInst :: path) u, .alloc (.str (String.ofList u))] ∧
      ph.env2.vars[0]? = some s.cells.length ∧ ph.s1.cells[s.cells.length]? = some (.str (String.ofList u)) ∧
      ev ph.env2 (.typeof (.var 0)) ph.s1 = (.ok (.str "string"), ph.s1) := by
  obtain ⟨env0, u, s1, env1, locals, s2, env2, s3, kids, s4, h1, h2, h3, h4, e, _, _⟩ := ph
  rcases rId_ok h1 with ⟨h, _⟩ | ⟨_, rfl, rfl, rfl⟩
  · cases h
  dsimp only
  obtain ⟨_, _, q1⟩ := (runs_rDecl (pre := C.pre) (p := []) C (slots_any 0 P) (code_any 0 _) decl).at (Nat.zero_le _) h2
  obtain ⟨_, _, q2⟩ := (runs_rScript (pre := C.pre) (p := []) script env1 (code_any 0 env1)).at (Nat.zero_le _) h3
  obtain ⟨_, _, l, hl, _⟩ := (q1 _ rfl).trans (q2 _ rfl)
  have hv : env2.vars[0]? = some s.cells.length := by rw [hl]; simp [Env.add]
  refine ⟨_, rfl, e, by simp [St.push], hv, by simp [St.push], ?_⟩
  unfold ev ev
  simp only [bind_eq, pure_eq]
  rw [hv, bind_ok (m := readCell _) rfl, pure_apply]
  simp [St.push, Val.typeof]

/-- **The value does not change during the render** (props.id.string): from the call of `$props.id()` to the
    end of the instance, the variable keeps the String, whatever other instances do, unless code assigns the
    variable itself (which Svelte rejects: the declaration is a `const`). -/
theorem server_id_kept {C : Cfg} {path : IPath} {P : PObj} {decl : Decl} {script : List Stmt} {body : Frag} {s s' : St} {o : OT}
    {fs : List (String × Val)} (ph : Phases C path P true decl script body s o fs s')
    (hw : ∀ q v, .write q s.cells.length v ∉ s'.trace.drop ph.s1.trace.length) :
    s'.cells[s.cells.length]? = some (.str (String.ofList (uidOf C.pre (s.nextId + 1)))) := by
  obtain ⟨u, rfl, _, _, _, hc, _⟩ := server_id ph
  obtain ⟨env0, u, s1, env1, locals, s2, env2, s3, kids, s4, h1, h2, h3, h4, e, _, rfl⟩ := ph
  dsimp only at hw hc ⊢
  obtain ⟨Δ2, g2, q1⟩ := (runs_rDecl (pre := C.pre) (p := env2.path) C (slots_any 0 P) (code_any 0 _) decl).at (Nat.zero_le _) h2
  obtain ⟨Δ3, g3, q2⟩ := (runs_rScript (pre := C.pre) (p := env2.path) script env1 (code_any 0 env1)).at (Nat.zero_le _) h3
  have hp : env2.path = s.nInst :: path := by
    have p0 : env0.path = s.nInst :: path := by
      rcases rId_ok h1 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl
    rw [(q2 _ rfl).path, (q1 _ rfl).path, p0]
  obtain ⟨Δ4, g4, _⟩ := (runs_settle (runs_frag C body env2 (tpl_any C 0 env2)) trivial C.fuel).at (Nat.zero_le _) (hp ▸ h4)
  have g := (g2.trans g3).trans g4
  rw [g.trace, List.drop_left] at hw
  rw [g.cells, replay_get _ _ (List.getElem?_eq_some_iff.mp hc).1 hw, hc]

end SvelteSSR.Pkg06Props10
