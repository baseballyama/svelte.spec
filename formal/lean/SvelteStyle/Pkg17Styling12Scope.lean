/-
  Annex D.8 (SvelteStyle), work package 17-styling-12: the scoping class stays (css.scope.mark-stable).

  `run` (SvelteRender, the function of the subcommand `class-directives`) mounts a template of elements and
  `<svelte:element>`s with any start tags and updates it. The start tag of an element that the analysis scopes
  (css.scope.mark) has the scoping class `hash`. `mark_stable` says that every element instance with a scoping
  class has it in its class list after mounting and after every update, whatever the class attribute, the spread
  attributes and the `class:` directives give.
-/
import SvelteRender.Pkg14ElementDirectives03Reqs

namespace SvelteStyle.Pkg17Styling12

open SvelteCore SvelteRender SvelteRender.Pkg14ElementDirectives03

section
variable {V : Type} {X : SX V} {C : RCtx V} {ts : List TNode} {is : List (TInst V)} {h : Host V} {s : String}

/-- The scoping class of an element is in its class list unless a `class:` directive with exactly this name is
    falsy (css.scope.mark-stable; class.precedence): the class value `b` of the `class` attribute or of the spread
    attributes plays no part. -/
theorem mark_iff {b : Option String} {ds : List (String × Bool)} (hg : Good h.st.cls b (some s) ds) :
    s ∈ h.classList ↔ lastValue s ds ≠ some false := by
  show s ∈ attrTokens h.st.cls.attr ↔ _
  rw [hg.tokens, mem_tokenSet]
  cases lastValue s ds with
  | none => simp
  | some v => cases v <;> simp

/-- **css.scope.mark-stable**: mount a template and update it any number of times (`scs` are the scopes, in
    order). Every element of the instance that has a scoping class `s`, also the element of a `<svelte:element>`,
    has `s` in its class list, whatever its `class` attribute, its spread attributes and its `class:` directives
    give in the last scope and gave before. The hypotheses are what the syntax and the early errors guarantee of
    a start tag (`TagOK`), and that no `class:` directive is named after the scoping class: such a directive would
    have precedence (class.precedence). -/
theorem mark_stable (HL : ClassLaws X C) (hok : ∀ p ∈ tagsL ts, TagOK p) {scs : List (Scope V)}
    (hr : run X C ts scs = .ok is) (hh : h ∈ hostsL ts is) (hs : h.hash = some s)
    (hn : s ∉ classNames h.items) : s ∈ h.classList := by
  rcases List.eq_nil_or_concat scs with rfl | ⟨pre, sc, rfl⟩
  · unfold run at hr
    cases hr
    rw [hostsL_nil] at hh; cases hh
  · rw [List.concat_eq_append] at hr
    obtain ⟨b, ds, h1, hg⟩ := step_good HL hok hr h hh
    rw [hs] at hg
    rw [mark_iff hg]
    intro hl
    have : (lastValue s ds).isSome = true := by rw [hl]; rfl
    have := (lastValue_isSome s ds).mp this
    rw [startTag_names h1] at this
    exact hn this

/-- **css.scope.mark-stable, for one element**: from its creation, after each run of its attributes the element
    has the scoping class. `vs` are the class values (of a `class` attribute or a merged spread object) and the
    values of the directives in each run; `none` is no class, `some ""` the empty one. The attribute writes are
    those of `setClass`: `className`, `class` or single tokens. -/
theorem mark_runs (ns : Ns) (hs : ValidName s) {names : List String} (hd : names.Nodup)
    (hv : ∀ n ∈ names, ValidName n) (hn : s ∉ names) (vs : List (Option String × List (String × Bool)))
    (hne : vs ≠ []) (hds : ∀ v ∈ vs, v.2.map (·.1) = names) :
    s ∈ attrTokens (runs ns (some s) vs).attr := by
  obtain ⟨pre, v, rfl⟩ : ∃ pre v, vs = pre ++ [v] := by
    rcases List.eq_nil_or_concat vs with h | ⟨pre, v, h⟩
    · exact absurd h hne
    · exact ⟨pre, v, by rw [h, List.concat_eq_append]⟩
  have key : ∀ (l : List (Option String × List (String × Bool))) (el : ClassEl), (∀ v ∈ l, v.2.map (·.1) = names) →
      (el.cache = none ∨ ∃ b ds, Good el b (some s) ds ∧ ds.map (·.1) = names) → l ≠ [] →
        ∃ b ds, Good (l.foldl (fun el u => setClass el u.1 (some s) u.2) el) b (some s) ds ∧ ds.map (·.1) = names := by
    intro l
    induction l with
    | nil => intro el _ _ h; exact absurd rfl h
    | cons u l ih =>
      intro el hl hw _
      have hu := hl u List.mem_cons_self
      have hg : Good (setClass el u.1 (some s) u.2) u.1 (some s) u.2 :=
        setClass_good (by rw [hu]; exact hd) (fun d hd' => hv _ (by rw [← hu]; exact List.mem_map.mpr ⟨d, hd', rfl⟩))
          (by intro x hx; cases hx; exact hs) (by rw [hu]; exact hw)
      rw [List.foldl_cons]
      by_cases h0 : l = []
      · subst h0; exact ⟨u.1, u.2, hg, hu⟩
      · exact ih _ (fun v hv => hl v (List.mem_cons_of_mem _ hv)) (.inr ⟨_, _, hg, hu⟩) h0
  obtain ⟨b, ds, hg, he⟩ := key (pre ++ [v]) { ns := ns } hds (.inl rfl) (by simp)
  have hg' : Good (runs ns (some s) (pre ++ [v])) b (some s) ds := hg
  rw [hg'.tokens, mem_tokenSet]
  have hl : lastValue s ds = none := by
    cases h0 : lastValue s ds with
    | none => rfl
    | some x =>
      have := (lastValue_isSome s ds).mp (by simp [h0])
      rw [he] at this
      exact absurd this hn
  rw [hl]
  exact .inr rfl

end

end SvelteStyle.Pkg17Styling12
