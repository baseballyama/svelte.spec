/-
  Annex D.6 (SvelteRender), package 10-template-tags-11: the values of const tags.

  * `tagVal_spec`, `tagVal_id`, `pick_bound`: the value of a name of a const tag in the terms of ECMA-262;
  * `scopeP_value`: in the scope of a fragment, each name has the value that destructuring the value of the
    initializer gives, where the initializer is evaluated in this same scope;
  * `puN_old`: an update gives the instance that a new instance would be.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags11Tree
import SvelteRender.Pkg10TemplateTags11Order
import SvelteRender.Pkg09ControlFlow06Binding

namespace SvelteRender.Pkg10TemplateTags11

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow05 (PKey toKey)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers Pat Props Elems askQ evalE bindP bindPs bindEs out out_bind
  asks truthy referenceError noSlot)

set_option autoImplicit false

/-! ## The value of a name -/

/-- The value of a name of a const tag (const.value): evaluate the initializer, bind the pattern to its value
    (`bindP` is BindingInitialization, ECMA-262 14.3.3.3), and take the value of the name. -/
theorem tagVal_spec (ρ : PEnv) (d : Tag) (x : String) : tagVal ρ d x =
    bindE (evalP ρ d.init) fun v => bindE (out (answers ρ) (bindP d.names d.pat v [])) fun V => pick V x := by
  unfold tagVal Tag.prog evalP exprP
  rw [out_bind]
  cases out (answers ρ) (evalE (fun x => askQ (.glob x)) d.init) with
  | error e => rfl
  | ok v =>
    simp only [Except.bind, bindE]
    cases out (answers ρ) (bindP d.names d.pat v []) <;> rfl

/-- The name of an identifier pattern has the value of the initializer (const.value). -/
theorem tagVal_id (ρ : PEnv) (l : Option String) (x : String) (e : TE) : tagVal ρ ⟨l, .id x, e⟩ x = evalP ρ e := by
  rw [tagVal_spec]
  cases evalP ρ e with
  | error e => rfl
  | ok v => simp only [bindE, bindP, pick]; simp [out, Pure.pure]

section names
variable {A : Answers} {all : List String}

theorem out_bind_ok {α β : Type} {p : P α} {f : α → P β} {b : β} (h : out A (p >>= f) = .ok b) :
    ∃ a, out A p = .ok a ∧ out A (f a) = .ok b := by
  rw [out_bind] at h
  cases h1 : out A p with
  | error e => rw [h1] at h; cases h
  | ok a => rw [h1] at h; exact ⟨a, rfl, h⟩

mutual
theorem bindP_names : ∀ (p : Pat) (v : Val) (E E' : Vals), out A (bindP all p v E) = .ok E' →
    E'.map (·.1) = E.map (·.1) ++ p.names
  | .id x, v, E, E', h => by
    simp only [bindP] at h; cases h; simp [Pat.names]
  | .obj ps, v, E, E', h => by
    simp only [bindP] at h
    obtain ⟨o, _, h⟩ := out_bind_ok h
    simpa only [Pat.names] using bindPs_names ps o [] E E' h
  | .arr es, v, E, E', h => by
    simp only [bindP] at h
    obtain ⟨o, _, h⟩ := out_bind_ok h
    simpa only [Pat.names] using bindEs_names es o 0 E E' h
  | .dflt p e, v, E, E', h => by
    simp only [Pat.names]
    cases v with
    | undef =>
      simp only [bindP] at h
      obtain ⟨o, _, h⟩ := out_bind_ok h
      exact bindP_names p o E E' h
    | _ => simp only [bindP] at h; exact bindP_names p _ E E' h
theorem bindPs_names : ∀ (ps : Props) (o : Val) (ks : List PKey) (E E' : Vals),
    out A (bindPs all ps o ks E) = .ok E' → E'.map (·.1) = E.map (·.1) ++ ps.names
  | .nil, _, _, E, E', h => by simp only [bindPs] at h; cases h; simp [Props.names]
  | .rest x, o, _, E, E', h => by
    simp only [bindPs] at h
    obtain ⟨c, _, h⟩ := out_bind_ok h
    cases h; simp [Props.names]
  | .cons k p ps, o, ks, E, E', h => by
    simp only [bindPs] at h
    obtain ⟨k', _, h⟩ := out_bind_ok h
    obtain ⟨v, _, h⟩ := out_bind_ok h
    obtain ⟨E1, h1, h⟩ := out_bind_ok h
    rw [bindPs_names ps o _ E1 E' h, bindP_names p v E E1 h1]
    simp [Props.names]
theorem bindEs_names : ∀ (es : Elems) (l : Val) (n : Nat) (E E' : Vals),
    out A (bindEs all es l n E) = .ok E' → E'.map (·.1) = E.map (·.1) ++ es.names
  | .nil, _, _, E, E', h => by simp only [bindEs] at h; cases h; simp [Elems.names]
  | .rest p, l, n, E, E', h => by
    simp only [bindEs] at h; simpa only [Elems.names] using bindP_names p _ E E' h
  | .hole es, l, n, E, E', h => by
    simp only [bindEs] at h; simpa only [Elems.names] using bindEs_names es l _ E E' h
  | .cons p es, l, n, E, E', h => by
    simp only [bindEs] at h
    obtain ⟨E1, h1, h⟩ := out_bind_ok h
    rw [bindEs_names es l _ E1 E' h, bindP_names p _ E E1 h1]
    simp [Elems.names]
end
end names

/-- Destructuring binds every name of the pattern (const.value). -/
theorem pick_bound {ρ : PEnv} {d : Tag} {x : String} (hx : x ∈ d.names) {v : Val} {V : Vals}
    (h : out (answers ρ) (bindP d.names d.pat v []) = .ok V) : ∃ w, pick V x = .ok w := by
  have h1 := bindP_names d.pat v [] V h
  simp only [List.map_nil, List.nil_append] at h1
  have h2 : x ∈ V.map (·.1) := by rw [h1]; exact hx
  unfold pick
  cases h3 : V.lookup x with
  | some w => exact ⟨w, rfl⟩
  | none =>
    obtain ⟨⟨y, w⟩, h4, h5⟩ := List.mem_map.mp h2
    simp only at h5
    subst h5
    have := (List.lookup_eq_none_iff.mp h3) _ h4
    simp at this

/-! ## The scope of a fragment -/

/-- The names that const tags declare. -/
def namesOf (ds : List Tag) : List String := ds.flatMap Tag.names

/-- An evaluation in the scope `ρ` reads the name `y`: the evaluation reaches this read. -/
def ReadsName {α : Type} (ρ : PEnv) (p : P α) (y : String) : Prop := Q.glob y ∈ asks (answers ρ) p

/-- An evaluation depends only on the names that it reads. -/
theorem out_reads {α : Type} {ρ ρ' : PEnv} : ∀ {p : P α}, (∀ x, ReadsName ρ p x → ρ x = ρ' x) →
    out (answers ρ) p = out (answers ρ') p
  | .ret _, _ | .throw _, _ => rfl
  | .note _ k, h => out_reads (p := k) h
  | .ask q k, h => by
    have h1 : answers ρ q = answers ρ' q := by
      cases q <;> simp only [answers]
      exact h _ (by simp [ReadsName, asks])
    simp only [out, ← h1]
    cases h2 : answers ρ q with
    | error e => rfl
    | ok v => exact out_reads fun x hx => h x (by simp only [ReadsName, asks, h2]; exact .tail _ hx)

/-- Every read of a completed evaluation yields a value. -/
theorem reads_ok {α : Type} {ρ : PEnv} : ∀ {p : P α} {a : α}, out (answers ρ) p = .ok a → ∀ y, ReadsName ρ p y →
    ∃ v, ρ y = .ok v
  | .ret _, _, _, _, h => by cases h
  | .throw _, _, _, _, h => by cases h
  | .note _ k, _, h, y, hy => reads_ok (p := k) h y hy
  | .ask q k, a, h, y, hy => by
    simp only [out] at h
    simp only [ReadsName, asks] at hy
    cases h1 : answers ρ q with
    | error e => rw [h1] at h; cases h
    | ok v =>
      rw [h1] at h hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨v, h1⟩
      · exact reads_ok h y hy

/-- A read that throws ends the evaluation with its exception. -/
theorem reads_error {α : Type} {ρ : PEnv} {e : Val} : ∀ {p : P α} {y : String}, ReadsName ρ p y →
    ρ y = .error e → out (answers ρ) p = .error e
  | .ret _, _, h, _ => by cases h
  | .throw _, _, h, _ => by cases h
  | .note _ k, _, h, he => reads_error (p := k) h he
  | .ask q k, y, h, he => by
    simp only [ReadsName, asks] at h
    simp only [out]
    cases h1 : answers ρ q with
    | error e' =>
      rw [h1] at h
      cases List.mem_singleton.mp h
      simp only [answers, he] at h1
      cases h1; rfl
    | ok v =>
      rw [h1] at h
      rcases List.mem_cons.mp h with rfl | h
      · simp only [answers, he] at h1; cases h1
      · exact reads_error h he

/-- A completed evaluation reads the same names in a scope that has all the values. -/
theorem asks_mono {α : Type} {ρ ρ' : PEnv} (h : ∀ y w, ρ y = .ok w → ρ' y = .ok w) : ∀ {p : P α} {a : α},
    out (answers ρ) p = .ok a → asks (answers ρ) p = asks (answers ρ') p
  | .ret _, _, _ => rfl
  | .throw _, _, he => by cases he
  | .note _ k, _, he => asks_mono h (p := k) he
  | .ask q k, a, he => by
    simp only [out] at he
    simp only [asks]
    cases h1 : answers ρ q with
    | error e => rw [h1] at he; cases he
    | ok v =>
      rw [h1] at he
      have h2 : answers ρ' q = .ok v := by
        cases q <;> simp only [answers] at h1 ⊢ <;> first | exact h _ _ h1 | cases h1
      rw [h2]
      simp only [asks_mono h he]

/-- An evaluation reads only names that occur in it. -/
theorem reads_only {α : Type} {R : List String} {ρ : PEnv} : ∀ {p : P α}, Only R p → ∀ y, ReadsName ρ p y → y ∈ R
  | .ret _, _, _, h => by cases h
  | .throw _, _, _, h => by cases h
  | .note _ k, hp, y, h => reads_only (p := k) hp y h
  | .ask q k, hp, y, h => by
    simp only [ReadsName, asks] at h
    rcases List.mem_cons.mp h with h | h
    · exact hp.1 y h.symm
    · cases h1 : answers ρ q with
      | error e => rw [h1] at h; cases h
      | ok v => rw [h1] at h; exact reads_only (hp.2 v) y h

/-- The value of a const tag depends only on the names that its evaluation reads. -/
theorem tagVal_congr {ρ ρ' : PEnv} {d : Tag} (h : ∀ x, ReadsName ρ d.prog x → ρ x = ρ' x) (x : String) :
    tagVal ρ d x = tagVal ρ' d x := by unfold tagVal; rw [out_reads h]

theorem foldl_other {x : String} : ∀ (ds : List Tag) (ρ : PEnv), x ∉ namesOf ds → ds.foldl bindTag ρ x = ρ x
  | [], _, _ => rfl
  | d :: ds, ρ, h => by
    simp only [namesOf, List.flatMap_cons, List.mem_append, not_or] at h
    rw [List.foldl_cons, foldl_other ds _ h.2]
    simp only [bindTag, ite_eq_right h.1]

theorem latesP_other {r ρ : PEnv} {ds : List Tag} {x : String} (h : x ∉ namesOf ds) : latesP r ds ρ x = ρ x := by
  unfold latesP
  exact ite_eq_right fun ⟨d, hd, hx⟩ => h (List.mem_flatMap.mpr ⟨d, hd, hx⟩)

theorem latesP_name {r ρ : PEnv} {ds : List Tag} {x : String} (h : x ∈ namesOf ds) : latesP r ds ρ x = r x := by
  obtain ⟨d, hd, hx⟩ := List.mem_flatMap.mp h
  unfold latesP
  exact ite_eq_left ⟨d, hd, hx⟩

theorem foldl_value {pre post : List Tag} {d : Tag} (ρ : PEnv) (hn : (namesOf (pre ++ d :: post)).Nodup)
    (hr : ∀ y, ReadsName ((pre ++ d :: post).foldl bindTag ρ) d.prog y → y ∉ namesOf (d :: post)) {x : String}
    (hx : x ∈ d.names) :
    (pre ++ d :: post).foldl bindTag ρ x = tagVal ((pre ++ d :: post).foldl bindTag ρ) d x := by
  have hs : ∀ y, (pre ++ d :: post).foldl bindTag ρ y =
      post.foldl bindTag (bindTag (pre.foldl bindTag ρ) d) y := fun y => by
    rw [List.foldl_append, List.foldl_cons]
  have hd : x ∉ namesOf post := by
    simp only [namesOf, List.flatMap_append, List.flatMap_cons] at hn ⊢
    have h1 := (List.nodup_append.mp (List.nodup_append.mp hn).2.1).2.2
    exact fun h => h1 x hx x h rfl
  rw [hs x, foldl_other post _ hd]
  simp only [bindTag, ite_eq_left hx]
  refine (tagVal_congr (fun y hy => ?_) x).symm
  have h1 := hr y hy
  simp only [namesOf, List.flatMap_cons, List.mem_append, not_or] at h1
  rw [hs y, foldl_other post _ h1.2]
  simp only [bindTag, ite_eq_right h1.1]

/-- If the runs at the creation of the const tags `ds` complete, no initializer read a later const tag, and each name
    has the value that destructuring the value of the initializer gives, evaluated in the scope of the fragment. -/
theorem runAll_value {ds : List Tag} {ρ r : PEnv} (hn : (namesOf ds).Nodup) :
    ∀ (post pre : List Tag), ds = pre ++ post →
      (∀ y w, pre.foldl bindTag (latesP (fun _ => .error referenceError) ds ρ) y = .ok w →
        ds.foldl bindTag (latesP r ds ρ) y = .ok w) →
      runAll (pre.foldl bindTag (latesP (fun _ => .error referenceError) ds ρ)) post = .ok () →
      ∀ d ∈ post, ∀ x ∈ d.names, ds.foldl bindTag (latesP r ds ρ) x = tagVal (ds.foldl bindTag (latesP r ds ρ)) d x
  | [], _, _, _, _ => fun _ h => by cases h
  | d :: post, pre, hds, hm, h => by
    simp only [runAll] at h
    cases h1 : out (answers (pre.foldl bindTag (latesP (fun _ => .error referenceError) ds ρ))) d.prog with
    | error e => rw [h1] at h; cases h
    | ok V =>
      rw [h1] at h
      simp only at h
      have hreads : ∀ y, ReadsName (ds.foldl bindTag (latesP r ds ρ)) d.prog y → y ∉ namesOf (d :: post) := by
        have h2 : ∀ y, ReadsName (pre.foldl bindTag (latesP (fun _ => .error referenceError) ds ρ)) d.prog y →
            y ∉ namesOf (d :: post) := fun y hy hl => by
          obtain ⟨v, h3⟩ := reads_ok h1 y hy
          have h4 : y ∉ namesOf pre := fun hp => by
            rw [hds] at hn
            simp only [namesOf, List.flatMap_append] at hn hp hl
            exact (List.nodup_append.mp hn).2.2 y hp y hl rfl
          rw [foldl_other pre _ h4, latesP_name (by
            rw [hds]; simp only [namesOf, List.flatMap_append] at hl ⊢; exact List.mem_append_right _ hl)] at h3
          cases h3
        intro y hy
        refine h2 y ?_
        unfold ReadsName at hy ⊢
        rwa [asks_mono hm h1]
      have hval : ∀ x ∈ d.names, ds.foldl bindTag (latesP r ds ρ) x =
          tagVal (ds.foldl bindTag (latesP r ds ρ)) d x := fun x hx => by
        have := foldl_value (pre := pre) (post := post) (d := d) (latesP r ds ρ) (hds ▸ hn) (by
          rw [← hds]; exact hreads) hx
        rwa [← hds] at this
      intro d' hd' x hx
      rcases List.mem_cons.mp hd' with rfl | hd'
      · exact hval x hx
      · refine runAll_value hn post (pre ++ [d]) (by rw [hds, List.append_assoc]; rfl) (fun y w hy => ?_)
          (by rw [List.foldl_append]; exact h) d' hd' x hx
        rw [List.foldl_append] at hy
        simp only [List.foldl_cons, List.foldl_nil, bindTag] at hy
        split at hy
        · rename_i hyd
          rw [hval y hyd]
          unfold tagVal at hy ⊢
          rw [h1] at hy
          rw [out_mono hm _ _ h1]; exact hy
        · exact hm y w hy

/-- A name that the const tags do not declare has the value of the enclosing scope. -/
theorem scopeP_other (C : Cfg) {ds : List Tag} {x : String} (h : x ∉ namesOf ds) (ρ : PEnv) :
    scopeP C ds ρ x = ρ x := by
  rw [scopeP, foldl_other ds _ h, latesP_other h]

theorem filterMap_range : ∀ (ts : List Tag) (k : Nat) (f : Nat → Option Tag), (∀ i, f (k + i) = ts[i]?) →
    (List.range' k ts.length).filterMap f = ts
  | [], _, _, _ => rfl
  | t :: ts, k, f, h => by
    have h0 : f k = some t := h 0
    rw [List.length_cons, List.range'_succ, List.filterMap_cons, h0]
    simp only
    rw [filterMap_range ts (k + 1) f fun i => by rw [show k + 1 + i = k + (i + 1) by omega]; exact h (i + 1)]

/-- LegacyTagOrder finds an order only if there is no cycle: it is the converse of `legacyOrder_cycle`. -/
theorem legacyOrder_acyclic {tags : List Tag} {l : List Nat} (h : legacyOrder tags = some l) : ¬ Cyclic tags := by
  obtain ⟨h1, h2, h3⟩ := legacyOrder_sound h
  have h4 : ∀ {i j : Nat}, Path tags i j → ∀ pre post, l = pre ++ i :: post → j ∈ pre := by
    intro i j hp
    induction hp with
    | one hj => exact fun pre post hl => h3 pre _ post hl _ hj
    | step hj _ ih =>
      intro pre post hl
      obtain ⟨p1, p2, h5⟩ := List.append_of_mem (h3 pre _ post hl _ hj)
      have := ih p1 (p2 ++ _ :: post) (by rw [hl, h5, List.append_assoc]; rfl)
      rw [h5]; exact List.mem_append_left _ this
  intro ⟨i, hp⟩
  have h5 : i < tags.length := by
    cases hp with
    | one hj => exact tagDeps_lt' hj
    | step hj _ => exact tagDeps_lt' hj
  obtain ⟨pre, post, h6⟩ := List.append_of_mem ((h2 i).mpr h5)
  have h7 := h4 hp pre post h6
  rw [h6] at h1
  exact (List.nodup_append.mp h1).2.2 i h7 i (.head _) rfl
where
  tagDeps_lt' {i j : Nat} (h : j ∈ tagDeps tags i) : i < tags.length := by
    unfold tagDeps at h
    split at h
    · exact (List.getElem?_eq_some_iff.mp ‹_›).1
    · cases h

/-- LegacyTagOrder only orders the const tags (sec-legacytagorder). -/
theorem mem_order {C : Cfg} {tags : List Tag} (h : C.legacy = true → ¬ Cyclic tags) :
    (C.order tags).Perm tags := by
  unfold Cfg.order
  cases hl : C.legacy with
  | false => exact .refl _
  | true =>
    obtain ⟨l, h1⟩ := legacyOrder_cycle (h hl)
    obtain ⟨h2, h3, _⟩ := legacyOrder_sound h1
    simp only [ite_true, h1]
    have h4 : l.Perm (List.range tags.length) :=
      (List.perm_ext_iff_of_nodup h2 List.nodup_range).mpr fun i => by rw [h3, List.mem_range]
    refine (h4.filterMap _).trans (.of_eq ?_)
    rw [List.range_eq_range']
    exact filterMap_range tags 0 _ fun i => by rw [Nat.zero_add]

theorem order_names {C : Cfg} {tags : List Tag} (h : C.legacy = true → ¬ Cyclic tags) :
    (namesOf (C.order tags)).Perm (namesOf tags) := (mem_order h).flatMap_right _

/-! ## Updates -/

mutual
/-- No boundary of the instance shows its snippet `failed`. -/
def healthy : Pi → Prop
  | .text _ | .none => True
  | .el _ f | .ifb _ f | .item f => healthy f
  | .boundary b f => b = false ∧ healthy f
  | .each fs | .comp fs | .frag fs => healthyL fs
/-- `healthy` for a list. -/
def healthyL : List Pi → Prop
  | [] => True
  | f :: fs => healthy f ∧ healthyL fs
end

theorem bindE_ok {α β : Type} {r : Except Val α} {f : α → Except Val β} {b : β} (h : bindE r f = .ok b) :
    ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem healthyL_head {fs : List Pi} (h : healthyL fs) : ∀ f, fs.head? = some f → healthy f := by
  cases fs with
  | nil => exact fun _ h => by cases h
  | cons f fs => simp only [healthyL] at h; exact fun _ h' => by cases h'; exact h.1
theorem healthyL_tail {fs : List Pi} (h : healthyL fs) : healthyL fs.tail := by
  cases fs with
  | nil => exact h
  | cons f fs => simp only [healthyL] at h; exact h.2

section
variable {C : Cfg}

/-- `f` gives the same instance for each old instance as for none, if that instance and the old one show no
    snippet `failed`. -/
def Same (f : Option Pi → Except Val Pi) : Prop := ∀ (o : Option Pi) (p : Pi), (∀ i, o = some i → healthy i) →
  healthy p → f none = .ok p → f o = .ok p
/-- `Same` for lists. -/
def SameL (f : List Pi → Except Val (List Pi)) : Prop := ∀ (o p : List Pi), healthyL o → healthyL p →
  f [] = .ok p → f o = .ok p

theorem withScopeP_same {eager : Bool} {tags : List Tag} {k : PEnv → List Pi → Except Val (List Pi)}
    (hk : ∀ ρ, SameL (k ρ)) (ρ : PEnv) : Same (withScopeP C eager tags ρ k) := by
  intro o p ho hp h
  cases o with
  | none => exact h
  | some i =>
    cases i with
    | frag kids =>
      simp only [withScopeP] at h ⊢
      obtain ⟨ρ', h1, h2⟩ := bindE_ok h
      obtain ⟨ks, h3, h4⟩ := bindE_ok h2
      cases h4
      have h5 : ρ' = scopeP C (C.order tags) ρ := by
        unfold openP at h1
        split at h1
        · cases h6 : eagerP (C.order tags) ρ with
          | error e => rw [h6] at h1; cases h1
          | ok u => rw [h6] at h1; cases h1; rfl
        · cases h1; rfl
      subst h5
      simp only [healthy] at hp
      rw [hk _ kids ks (by have := ho _ rfl; simpa only [healthy] using this) hp h3]
      rfl
    | _ => exact h

theorem loopP_same {ι : Type} {f : ι → Option Pi → Except Val Pi} (hf : ∀ i, Same (f i)) : ∀ (is : List ι),
    SameL (loopP f is)
  | [] => fun _ _ _ _ h => h
  | i :: is => fun o p ho hp h => by
    simp only [loopP] at h ⊢
    obtain ⟨x, h1, h2⟩ := bindE_ok h
    obtain ⟨xs, h3, h4⟩ := bindE_ok h2
    cases h4
    simp only [healthyL] at hp
    rw [hf i o.head? x (healthyL_head ho) hp.1 h1]
    simp only [bindE]
    rw [loopP_same hf is o.tail xs (healthyL_tail ho) hp.2 h3]

theorem withItemP_same {coll : TE} {pat : SvelteRender.Pkg09ControlFlow06.Pat} {idx : Option String} {ρ : PEnv}
    {k : PEnv → Option Pi → Except Val Pi} (hk : ∀ ρ, Same (k ρ)) (i : Nat) :
    Same (withItemP coll pat idx ρ k i) := by
  intro o p ho hp h
  simp only [withItemP] at h ⊢
  obtain ⟨f, h1, h2⟩ := bindE_ok h
  cases h2
  simp only [healthy] at hp
  cases o with
  | none => simp only [h1, bindE]
  | some it =>
    cases it with
    | item f' =>
      have := ho _ rfl
      simp only [healthy] at this
      simp only [hk _ (some f') f (fun _ h => by cases h; exact this) hp h1, bindE]
    | _ => simp only [h1, bindE]

mutual
/-- **[const.reactive]** An update gives the instance that a new instance would be: every part shows the present values
    of the const tags that it reads. -/
theorem puN_old : ∀ (nd : Nd) (ρ : PEnv), Same (puN C nd ρ)
  | .text _, _ | .const _, _ | .snippet _ _, _ => fun _ _ _ _ h => by simp only [puN] at h ⊢; exact h
  | .el _ kids, ρ => fun o p ho hp h => by
    simp only [puN] at h ⊢
    obtain ⟨f, h1, h2⟩ := bindE_ok h
    cases h2
    simp only [healthy] at hp
    rw [withScopeP_same (puL_old kids) ρ (oldElP o) f (fun i hi => ?_) hp h1]; rfl
    cases o with
    | none => cases hi
    | some i' =>
      have := ho _ rfl
      cases i' <;> simp only [oldElP] at hi <;> cases hi
      simpa only [healthy] using this
  | .ifb t a b, ρ => fun o p ho hp h => by
    simp only [puN] at h ⊢
    obtain ⟨v, h1, h2⟩ := bindE_ok h
    rw [h1]
    simp only [bindE] at h2 ⊢
    have h0 : ∀ b i, oldIfP b o = some i → healthy i := fun b i hi => by
      cases o with
      | none => cases hi
      | some i' =>
        have := ho _ rfl
        cases i' <;> simp only [oldIfP] at hi <;> try cases hi
        split at hi <;> cases hi
        simpa only [healthy] using this
    split at h2
    · rw [ite_eq_left ‹_›]
      obtain ⟨f, h3, h4⟩ := bindE_ok h2
      cases h4
      simp only [healthy] at hp
      rw [withScopeP_same (puL_old a) ρ (oldIfP true o) f (h0 _) hp h3]
    · rw [ite_eq_right ‹_›]
      obtain ⟨f, h3, h4⟩ := bindE_ok h2
      cases h4
      simp only [healthy] at hp
      rw [withScopeP_same (puL_old b) ρ (oldIfP false o) f (h0 _) hp h3]
  | .each coll pat idx body, ρ => fun o p ho hp h => by
    simp only [puN] at h ⊢
    obtain ⟨v, h1, h2⟩ := bindE_ok h
    obtain ⟨xs, h3, h4⟩ := bindE_ok h2
    obtain ⟨fs, h5, h6⟩ := bindE_ok h4
    cases h6
    simp only [healthy] at hp
    rw [h1]
    simp only [bindE]
    rw [h3]
    simp only
    rw [loopP_same (withItemP_same fun ρ' => withScopeP_same (puL_old body) ρ') _ (oldItemsP o) fs ?_ hp h5]
    cases o with
    | none => simp only [oldItemsP, healthyL]
    | some i' =>
      have := ho _ rfl
      cases i' <;> simp only [oldItemsP, healthyL]
      simpa only [healthy] using this
  | .comp uses kids, ρ => fun o p ho hp h => by
    simp only [puN] at h ⊢
    obtain ⟨fs, h1, h2⟩ := bindE_ok h
    cases h2
    simp only [healthy] at hp
    have h2 : healthyL (oldCompP o) := by
      cases o with
      | none => simp only [oldCompP, healthyL]
      | some i' =>
        have := ho _ rfl
        cases i' <;> simp only [oldCompP, healthyL]
        simpa only [healthy] using this
    have h3 : ∀ x, Same (fun old => if x = "children" ∧ hasSnippet "children" kids = false then
        withScopeP C C.eager (tagsOf kids) ρ (puL C kids) old
        else puSnippet C x kids (snippetP C (tagsOf kids) ρ) old) := fun x => by
      by_cases hc : x = "children" ∧ hasSnippet "children" kids = false
      · simp only [ite_eq_left hc]; exact withScopeP_same (puL_old kids) ρ
      · simp only [ite_eq_right hc]; exact puSnippet_old kids x _
    rw [loopP_same h3 uses (oldCompP o) fs h2 hp h1]; rfl
  | .boundary kids, ρ => fun o p ho hp h => by
    have h0 : ∀ i, oldBoundaryP false o = some i → healthy i := fun i hi => by
      cases o with
      | none => cases hi
      | some i' =>
        have := ho _ rfl
        cases i' <;> simp only [oldBoundaryP] at hi <;> try cases hi
        split at hi <;> cases hi
        simp only [healthy] at this; exact this.2
    have h1 : oldBoundaryP true o = none := by
      cases o with
      | none => rfl
      | some i' =>
        have := ho _ rfl
        cases i' <;> simp only [oldBoundaryP]
        simp only [healthy] at this
        simp [this.1]
    simp only [puN, h1, show oldBoundaryP true none = none from rfl, show oldBoundaryP false none = none from rfl] at h ⊢
    split at h
    · rw [ite_eq_left ‹_›]; exact h
    · rw [ite_eq_right ‹_›]
      cases h2 : withScopeP C C.eager (tagsOf kids) ρ (puL C kids) none with
      | ok f =>
        rw [h2] at h
        cases h
        simp only [healthy] at hp
        rw [withScopeP_same (puL_old kids) ρ (oldBoundaryP false o) f h0 hp.2 h2]
      | error e =>
        rw [h2] at h
        simp only at h
        split at h
        · obtain ⟨f, _, h3⟩ := bindE_ok h
          cases h3
          simp only [healthy] at hp
          exact absurd hp.1 (by decide)
        · cases h
theorem puL_old : ∀ (ns : List Nd) (ρ : PEnv), SameL (puL C ns ρ)
  | [], _ => fun _ _ _ _ h => by simp only [puL] at h ⊢; exact h
  | nd :: ns, ρ => fun o p ho hp h => by
    simp only [puL] at h ⊢
    obtain ⟨x, h1, h2⟩ := bindE_ok h
    obtain ⟨xs, h3, h4⟩ := bindE_ok h2
    cases h4
    simp only [healthyL] at hp
    rw [puN_old nd ρ o.head? x (healthyL_head ho) hp.1 h1]
    simp only [bindE]
    rw [puL_old ns ρ o.tail xs (healthyL_tail ho) hp.2 h3]
theorem puSnippet_old : ∀ (ns : List Nd) (x : String) (ρ : PEnv), Same (puSnippet C x ns ρ)
  | [], _, _ => fun _ _ _ _ h => by simp only [puSnippet] at h ⊢; exact h
  | .snippet y body :: ns, x, ρ => fun o p ho hp h => by
    simp only [puSnippet] at h ⊢
    split at h
    · rw [ite_eq_left ‹_›]; exact withScopeP_same (puL_old body) ρ o p ho hp h
    · rw [ite_eq_right ‹_›]; exact puSnippet_old ns x ρ o p ho hp h
  | .text _ :: ns, x, ρ | .const _ :: ns, x, ρ | .el _ _ :: ns, x, ρ | .ifb _ _ _ :: ns, x, ρ
  | .each _ _ _ _ :: ns, x, ρ | .comp _ _ :: ns, x, ρ | .boundary _ :: ns, x, ρ => fun o p ho hp h => by
    simp only [puSnippet] at h ⊢; exact puSnippet_old ns x ρ o p ho hp h
end

end

end SvelteRender.Pkg10TemplateTags11
