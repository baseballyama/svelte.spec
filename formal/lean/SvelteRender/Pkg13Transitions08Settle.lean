/-
  Annex D.6 (SvelteRender), package 13-transitions-08: the initial render of a component that waits for
  promises (transition.intro.async), also the blocks whose expression needs the value of a promise, which can
  only be created when it has settled; the outros of a removal as an equivalence (sec-transitionsof); and a
  `<svelte:element>` whose new tag name is that of an element that is still being removed.
-/
import SvelteRender.Pkg13Transitions08Reqs

namespace SvelteRender.Pkg13Transitions08

open MotionU (Val UDir truthy schedulesIntro)

/-! ## The initial render -/

/-- The variable `v` is only used for a promise that content waits for. -/
def Prom (v : Nat) : T → Prop
  | .nil => True
  | .el _ _ kt nt => Prom v kt ∧ Prom v nt
  | .slot k v' body nt => (v' = v → k = .later ∨ k = .wait) ∧ (∀ key, Prom v (body key)) ∧ Prom v nt

/-- What can follow `mount` or `hydrate` until state is written: flushes in which promises settle, and ends of
    outros. -/
inductive Settle (P : T) (W : World) : World → Prop where
  | refl : Settle P W W
  | flush {W' : World} (ws : List (Nat × Val)) : (∀ x ∈ ws, Prom x.1 P ∧ truthy x.2 = true) →
      Settle P W W' → Settle P W (flush P W' ws)
  | ends {W' : World} (xs : List (Nat × Nat)) : Settle P W W' → Settle P W (ends W' xs)

theorem Settle.run {P : T} {W W' : World} (h : Settle P W W') : Run P W W' := by
  induction h with
  | refl => exact .refl
  | flush ws _ _ ih => exact .flush ws ih
  | ends xs _ ih => exact .ends xs ih

/-- Events of a render with the intro option `intro`. -/
def Silent (intro : Bool) (l : List Ev) : Prop :=
  ∀ ev ∈ l, (∀ e ie, ev = .create e ie → ie = intro) ∧ (intro = false → ∀ e i, ev ≠ .intro e i)

/-- A step of a render with the intro option `intro`. -/
def Step (intro : Bool) (S S' : St) : Prop :=
  S'.env = S.env ∧ S'.ie = S.ie ∧ ∃ l, S'.hist = S.hist ++ l ∧ Silent intro l

theorem Step.refl (intro : Bool) (S : St) : Step intro S S := ⟨rfl, rfl, [], by simp, by simp [Silent]⟩

theorem Step.trans {intro : Bool} {S S' S'' : St} (h : Step intro S S') (h' : Step intro S' S'') :
    Step intro S S'' := by
  obtain ⟨a, b, l, hl, h1⟩ := h
  obtain ⟨a', b', l', hl', h2⟩ := h'
  exact ⟨a'.trans a, b'.trans b, l ++ l', by rw [hl', hl, List.append_assoc],
    fun ev hev => (List.mem_append.1 hev).elim (h1 ev) (h2 ev)⟩

theorem Step.emit {intro : Bool} (S : St) {l : List Ev} (h : Silent intro l) : Step intro S (S.emit l) :=
  ⟨rfl, rfl, l, rfl, h⟩

/-- No intro is scheduled in the content. -/
def Dry (n : N) : Prop := ∀ e i, .intro e i ∉ playEvs n

theorem silent_play {intro : Bool} {n : N} (h : intro = false → Dry n) : Silent intro (playEvs n) := by
  intro ev hev
  obtain ⟨x, _, hx⟩ := playEvs_mem n ev hev
  refine ⟨fun e ie hc => ?_, fun hi e i hc => h hi e i (hc ▸ hev)⟩
  rcases hx with hx | ⟨_, hx⟩ <;> rw [hx] at hc <;> simp at hc

/-- The content of the render with the option `intro` for the values `env`: every construct has its units; the
    content that a promise has not settled for is not created, with the mark of the option; no intro is
    scheduled if the option is false. -/
def Calm (intro : Bool) (env : List (Nat × Val)) : T → N → Prop
  | .nil, n => n = .nil
  | .el _ _ kt nt, .el _ _ w a b => (intro = false → w = []) ∧ Calm intro env kt a ∧ Calm intro env nt b
  | .slot k v body nt, .slot k' b us n => k' = k ∧ (k = .wait → b.isSome = !intro) ∧ Chain us ∧
    (∀ key ∈ k.wants (valOf env v), key ∈ keys us ∨ k = .wait) ∧
    (∀ u ∈ units us, (u.1 ∈ k.wants (valOf env v) ∧ (∀ ts, u.2.1 ≠ .leaving ts) ∧ Calm intro env (body u.1) u.2.2) ∨
      (k = .later ∧ u.1 ∉ k.wants (valOf env v) ∧ (∃ ts, u.2.1 = .leaving ts) ∧ (intro = false → Dry u.2.2))) ∧
    Calm intro env nt n
  | _, _ => False

theorem dry_units {us : N} (hc : Chain us) (h : ∀ u ∈ units us, Dry u.2.2) : Dry us := by
  induction us with
  | nil => intro e i; simp [playEvs]
  | unit key st a n _ ih =>
    intro e i hin
    rcases List.mem_append.1 hin with hin | hin
    · split at hin
      · simp at hin
      · exact h _ List.mem_cons_self e i hin
    · exact ih hc (fun u hu => h u (List.mem_cons_of_mem _ hu)) e i hin
  | _ => exact absurd hc (by simp [Chain])

theorem Calm.dry {env : List (Nat × Val)} {P : T} : ∀ {n : N}, Calm false env P n → Dry n := by
  induction P with
  | nil => intro n h; obtain rfl := h; intro e i; simp [playEvs]
  | el id dirs kt nt ihk ihn =>
    intro n h
    cases n with
    | el e' r w a b =>
      obtain ⟨h1, h2, h3⟩ := h
      intro e i hin
      simp only [playEvs, h1 rfl, List.map_nil, List.nil_append, List.mem_cons, List.mem_append, reduceCtorEq,
        false_or] at hin
      exact hin.elim (ihk h2 e i) (ihn h3 e i)
    | _ => exact h.elim
  | slot k v body nt ihb ihn =>
    intro n h
    cases n with
    | slot k' b us n =>
      obtain ⟨_, _, hc, _, hu, hn⟩ := h
      intro e i hin
      refine (List.mem_append.1 hin).elim (dry_units hc (fun u hu' => ?_) e i) (ihn hn e i)
      rcases hu u hu' with ⟨_, _, h⟩ | ⟨_, _, _, h⟩
      · exact ihb _ h
      · exact h rfl
    | _ => exact h.elim

theorem dry_shown (n : N) : Dry (shown n) := by
  induction n with
  | nil => intro e i; simp [shown, playEvs]
  | el e' r w a b iha ihb =>
    intro e i hin
    simp only [shown, playEvs, List.map_nil, List.nil_append, List.mem_cons, List.mem_append, reduceCtorEq,
      false_or] at hin
    exact hin.elim (iha e i) (ihb e i)
  | slot k b us n iha ihb => intro e i hin; exact (List.mem_append.1 hin).elim (iha e i) (ihb e i)
  | unit key st a n iha ihb =>
    intro e i hin
    rcases List.mem_append.1 hin with hin | hin
    · split at hin
      · simp at hin
      · exact iha e i hin
    · exact ihb e i hin

theorem keys_shown (us : N) : keys (shown us) = keys us := by
  simp [keys, units_shown, List.map_map, Function.comp_def]

theorem Calm.shown {intro : Bool} {env : List (Nat × Val)} {P : T} : ∀ {n : N}, Calm intro env P n →
    Calm intro env P (shown n) := by
  induction P with
  | nil => intro n h; obtain rfl := h; rfl
  | el id dirs kt nt ihk ihn =>
    intro n h
    cases n with
    | el e' r w a b => exact ⟨fun _ => rfl, ihk h.2.1, ihn h.2.2⟩
    | _ => exact h.elim
  | slot k v body nt ihb ihn =>
    intro n h
    cases n with
    | slot k' b us n =>
      obtain ⟨h1, h2, hc, hk, hu, hn⟩ := h
      refine ⟨h1, h2, chain_shown hc, by rw [keys_shown]; exact hk, fun u hu' => ?_, ihn hn⟩
      rw [units_shown] at hu'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu'
      rcases hu w hw with ⟨g1, g2, g3⟩ | ⟨g1, g2, ⟨ts, g3⟩, g4⟩
      · refine .inl ⟨g1, g2, ?_⟩
        dsimp only
        split
        · exact g3
        · exact ihb _ g3
      · refine .inr ⟨g1, g2, ⟨ts, g3⟩, fun _ => ?_⟩
        dsimp only
        rw [ite_eq_right (by rw [g3]; simp)]
        exact dry_shown _
    | _ => exact h.elim

/-- New units. -/
theorem instKeys_calm {intro : Bool} {f : St → Val → St × N} (hides : Val → Bool) {Q : Val → N → Prop}
    {env : List (Nat × Val)}
    (hf : ∀ S key, S.ie = intro → S.env = env → Step intro S (f S key).1 ∧ Q key (f S key).2) :
    ∀ (ks : List Val) (S : St), S.ie = intro → S.env = env → Step intro S (instKeys f hides S ks).1 ∧
      Chain (instKeys f hides S ks).2 ∧ keys (instKeys f hides S ks).2 = ks ∧
      ∀ u ∈ units (instKeys f hides S ks).2, (∀ ts, u.2.1 ≠ .leaving ts) ∧ Q u.1 u.2.2 := by
  intro ks
  induction ks with
  | nil => intro S _ _; exact ⟨Step.refl _ _, trivial, rfl, by simp [instKeys, units]⟩
  | cons key ks ih =>
    intro S hi he
    obtain ⟨h1, h2⟩ := hf S key hi he
    obtain ⟨g1, g2, g3, g4⟩ := ih (f S key).1 (h1.2.1.trans hi) (h1.1.trans he)
    refine ⟨h1.trans g1, g2, by simpa [instKeys, keys, units] using g3, fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨fun ts => ?_, h2⟩
      dsimp only
      split <;> simp
    · exact g4 u hu

theorem step_enter (intro : Bool) (S : St) (k : Kind) : Step intro S (S.enter k) := by
  unfold St.enter; split
  · exact ⟨rfl, rfl, [], by simp, by simp [Silent]⟩
  · exact Step.refl _ _

theorem step_leave (intro : Bool) (S : St) (k : Kind) (b : Nat) : Step intro S (S.leave k b) := by
  unfold St.leave; split
  · exact ⟨rfl, rfl, [.ran b], rfl, by simp [Silent]⟩
  · exact Step.refl _ _

/-- The creation of content while IntrosEnabled is `intro`. -/
theorem inst_calm (intro : Bool) (P : T) : ∀ (S : St) (path : List Nat) (o : Option Nat), S.ie = intro →
    Step intro S (inst S path o P).1 ∧ Calm intro S.env P (inst S path o P).2 := by
  induction P with
  | nil => intro S path o _; exact ⟨Step.refl _ _, rfl⟩
  | el id dirs kt nt ihk ihn =>
    intro S path o hi
    obtain ⟨S0, hS0⟩ : ∃ S0 : St, S0 = { S with nE := S.nE + 1, hist := S.hist ++ [.create S.nE S.ie] } := ⟨_, rfl⟩
    have h0 : Step intro S S0 := by
      rw [hS0]; exact ⟨rfl, rfl, _, rfl, by simp [Silent, hi]⟩
    obtain ⟨h1, h2⟩ := ihk S0 path o (h0.2.1.trans hi)
    obtain ⟨h3, h4⟩ := ihn _ path o ((h0.trans h1).2.1.trans hi)
    simp only [inst, ← hS0]
    refine ⟨h0.trans (h1.trans h3), fun hf => ?_, h0.1 ▸ h2, (h0.trans h1).1 ▸ h4⟩
    unfold waits
    rw [List.filter_eq_nil_iff]
    intro j _
    cases dirs[j]? <;> simp [schedulesIntro, hi, hf]
  | slot k v body nt ihb ihn =>
    intro S path o hi
    have hE := step_enter intro S k
    obtain ⟨h1, h2, h3, h4⟩ := instKeys_calm (intro := intro) (env := S.env) (k.hides (valOf S.env v))
      (Q := fun key n => Calm intro S.env (body key) n)
      (f := fun S' key => inst S' (ext k path key) (inner k (blockNo k S) o) (body key))
      (fun S' key a b => by have := ihb key S' (ext k path key) (inner k (blockNo k S) o) a; rwa [b] at this)
      (k.wants (valOf S.env v)) _ (hE.2.1.trans hi) hE.1
    have hU := hE.trans (h1.trans (step_leave intro _ k S.nB))
    obtain ⟨g1, g2⟩ := ihn _ path o (hU.2.1.trans hi)
    refine ⟨hU.trans g1, rfl, fun hk => ?_, h2, fun key hk => .inl (by rw [h3]; exact hk), fun u hu => ?_,
      by rw [hU.1] at g2; exact g2⟩
    · subst hk
      cases intro <;> simp [blockNo, Kind.scoping, hi]
    · exact .inl ⟨by rw [← h3]; exact List.mem_map_of_mem hu, h4 u hu⟩

/-- The values `env'` are those of `env` after promises have settled. -/
def Comp (env env' : List (Nat × Val)) : T → Prop
  | .nil => True
  | .el _ _ kt nt => Comp env env' kt ∧ Comp env env' nt
  | .slot k v body nt => (valOf env' v = valOf env v ∨ ((k = .later ∨ k = .wait) ∧ truthy (valOf env' v) = true)) ∧
    (∀ key, Comp env env' (body key)) ∧ Comp env env' nt

theorem comp_of {env ws : List (Nat × Val)} {P : T} (h : ∀ x ∈ ws, Prom x.1 P ∧ truthy x.2 = true) :
    Comp env (ws ++ env) P := by
  induction P with
  | nil => trivial
  | el id dirs kt nt ihk ihn =>
    exact ⟨ihk (fun x hx => ⟨(h x hx).1.1, (h x hx).2⟩), ihn (fun x hx => ⟨(h x hx).1.2, (h x hx).2⟩)⟩
  | slot k v body nt ihb ihn =>
    refine ⟨?_, fun key => ihb key (fun x hx => ⟨(h x hx).1.2.1 key, (h x hx).2⟩),
      ihn (fun x hx => ⟨(h x hx).1.2.2, (h x hx).2⟩)⟩
    unfold valOf
    rw [List.lookup_append]
    cases hl : ws.lookup v with
    | none => exact .inl rfl
    | some y =>
      have hm : (v, y) ∈ ws := by
        clear h ihb ihn
        induction ws with
        | nil => simp at hl
        | cons x ws ih =>
          rw [List.lookup_cons] at hl
          split at hl
          · next he =>
            simp only [beq_iff_eq] at he
            simp only [Option.some.injEq] at hl
            rw [he, ← hl]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih hl)
      exact .inr ⟨(h _ hm).1.1 rfl, by simpa using (h _ hm).2⟩

/-- What the values of a construct select before and after promises have settled. -/
theorem wants_comp {k : Kind} {val val' : Val} (h : val' = val ∨ ((k = .later ∨ k = .wait) ∧ truthy val' = true)) :
    (k ≠ .wait → ∀ key ∈ k.wants val', key ∈ k.wants val) ∧
    (k ≠ .later → ∀ key ∈ k.wants val, key ∈ k.wants val') := by
  rcases h with rfl | ⟨rfl | rfl, h⟩
  · exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  · refine ⟨fun _ key hk => ?_, fun h => absurd rfl h⟩
    simp only [Kind.wants, h, ite_true, List.mem_singleton] at hk
    simp only [Kind.wants]
    split <;> simp [hk]
  · refine ⟨fun h => absurd rfl h, fun _ key hk => ?_⟩
    simp only [Kind.wants] at hk
    split at hk
    · simpa [Kind.wants, h] using hk
    · simp at hk

/-- The units of a construct when promises settle. -/
theorem updUnits_calm {intro : Bool} {f : St → Val → Bool → N → St × N} {k : Kind} {val val' : Val}
    (vis now : Bool) (hv : val' = val ∨ ((k = .later ∨ k = .wait) ∧ truthy val' = true)) {env' : List (Nat × Val)}
    {Q Q' : Val → N → Prop} (hQ : ∀ {key a}, Q key a → intro = false → Dry a)
    (hQ' : ∀ {key a}, Q' key a → intro = false → Dry a) (hs : ∀ {key a}, Q' key a → Q' key (shown a))
    (hf : ∀ S key vis a, S.ie = true → S.env = env' → Q key a →
      Step intro S (f S key vis a).1 ∧ Q' key (f S key vis a).2) :
    ∀ (us : N) (S : St), Chain us → S.ie = true → S.env = env' →
    (∀ u ∈ units us, (u.1 ∈ k.wants val ∧ (∀ ts, u.2.1 ≠ .leaving ts) ∧ Q u.1 u.2.2) ∨
      (k = .later ∧ u.1 ∉ k.wants val ∧ (∃ ts, u.2.1 = .leaving ts) ∧ (intro = false → Dry u.2.2))) →
    Step intro S (updUnits f k val' vis now S us).1 ∧
    (∀ u ∈ units (updUnits f k val' vis now S us).2,
      (u.1 ∈ k.wants val' ∧ (∀ ts, u.2.1 ≠ .leaving ts) ∧ Q' u.1 u.2.2) ∨
      (k = .later ∧ u.1 ∉ k.wants val' ∧ (∃ ts, u.2.1 = .leaving ts) ∧ (intro = false → Dry u.2.2))) ∧
    ∀ key ∈ keys us, key ∈ k.wants val' → key ∈ keys (updUnits f k val' vis now S us).2 := by
  obtain ⟨w1, w2⟩ := wants_comp hv
  intro us
  induction us with
  | nil => intro S _ _ _ _; unfold updUnits; exact ⟨Step.refl _ _, by simp [units], by simp [keys, units]⟩
  | unit key st a n _ ih =>
    intro S hc hi he h
    have hn : ∀ {S'}, Step intro S S' → _ := fun {S'} hS => ih S' hc (hS.2.1.trans hi) (hS.1.trans he)
      (fun u hu => h u (List.mem_cons_of_mem _ hu))
    -- a unit that stays with the state `st'` and the content `a'`
    have keep : ∀ {S'} {st' : USt} {a' : N}, Step intro S S' →
        ((key ∈ k.wants val' ∧ (∀ ts, st' ≠ .leaving ts) ∧ Q' key a') ∨
          (k = .later ∧ key ∉ k.wants val' ∧ (∃ ts, st' = .leaving ts) ∧ (intro = false → Dry a'))) →
        Step intro S (updUnits f k val' vis now S' n).1 ∧
        (∀ u ∈ units (N.unit key st' a' (updUnits f k val' vis now S' n).2),
          (u.1 ∈ k.wants val' ∧ (∀ ts, u.2.1 ≠ .leaving ts) ∧ Q' u.1 u.2.2) ∨
          (k = .later ∧ u.1 ∉ k.wants val' ∧ (∃ ts, u.2.1 = .leaving ts) ∧ (intro = false → Dry u.2.2))) ∧
        ∀ key' ∈ keys (N.unit key st a n), key' ∈ k.wants val' →
          key' ∈ keys (N.unit key st' a' (updUnits f k val' vis now S' n).2) := by
      intro S' st' a' hS h'
      obtain ⟨g1, g2, g3⟩ := hn hS
      refine ⟨hS.trans g1, fun u hu => ?_, fun key' hk hw => ?_⟩
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact h'
        · exact g2 u hu
      · rcases List.mem_cons.1 hk with rfl | hk
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (g3 key' hk hw)
    rcases h (key, st, a) List.mem_cons_self with ⟨h1, h2, h3⟩ | ⟨h1, h2, ⟨ts, h3⟩, h4⟩
    · dsimp only at h1 h2 h3
      by_cases hw : key ∈ k.wants val'
      · by_cases hh : st = .held
        · subst hh
          obtain ⟨g1, g2⟩ := hf S key false a hi he h3
          cases hk : k.hides val' key with
          | true => rw [updUnits_wait f k val' vis now hw hk]; exact keep g1 (.inl ⟨hw, by simp, g2⟩)
          | false =>
            rw [updUnits_show f k val' vis now hw hk]
            cases vis with
            | false => exact keep g1 (.inl ⟨hw, by simp, g2⟩)
            | true => exact keep (g1.trans (Step.emit _ (silent_play (hQ' g2)))) (.inl ⟨hw, by simp, hs g2⟩)
        · rw [updUnits_keep f k val' vis now hw hh]
          have hr : S.resume vis st a = S := by
            unfold St.resume; split
            · exact absurd rfl (h2 _)
            · rfl
          rw [hr]
          obtain ⟨g1, g2⟩ := hf S key vis a hi he h3
          exact keep g1 (.inl ⟨hw, by simp, g2⟩)
      · have hk : k = .later := Classical.byContradiction fun hk => hw (w2 hk key h1)
        by_cases hr : removal vis now st a = []
        · rw [updUnits_drop f k val' vis now hw h2 hr]
          have hS : Step intro S (S.emit ((els a).map .gone)) := Step.emit _ (by simp [Silent])
          obtain ⟨g1, g2, g3⟩ := hn hS
          refine ⟨hS.trans g1, g2, fun key' hk hw' => ?_⟩
          rcases List.mem_cons.1 hk with rfl | hk
          · exact absurd hw' hw
          · exact g3 key' hk hw'
        · rw [updUnits_pause f k val' vis now hw h2 hr]
          exact keep (Step.emit _ (fun ev hev => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hev; simp)) (.inr ⟨hk, hw, ⟨_, rfl⟩, hQ h3⟩)
    · dsimp only at h1 h2 h3 h4
      subst h3
      have hw : key ∉ k.wants val' := fun h => h2 (w1 (by rw [h1]; simp) key h)
      rw [updUnits_leaving f k val' vis now hw]
      exact keep (Step.refl _ _) (.inr ⟨h1, hw, ⟨_, rfl⟩, h4⟩)
  | _ => intro S hc; exact absurd hc (by simp [Chain])

theorem keys_append {a m : N} (ha : Chain a) (key : Val) : key ∈ keys (append a m) ↔ key ∈ keys a ∨ key ∈ keys m := by
  simp only [keys, List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ((mem_units_append ha).1 hu).imp (fun h => ⟨u, h, rfl⟩) (fun h => ⟨u, h, rfl⟩)
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨u, (mem_units_append ha).2 (.inl hu), rfl⟩
    · exact ⟨u, (mem_units_append ha).2 (.inr hu), rfl⟩

/-- A flush in which promises settle. -/
theorem upd_calm (intro : Bool) (env : List (Nat × Val)) (P : T) : ∀ (S : St) (path : List Nat) (o : Option Nat)
    (vis : Bool) (n : N), S.ie = true → Comp env S.env P → Calm intro env P n →
    Step intro S (upd S path o vis P n).1 ∧ Calm intro S.env P (upd S path o vis P n).2 := by
  induction P with
  | nil => intro S path o vis n _ _ h; obtain rfl := h; unfold upd; exact ⟨Step.refl _ _, rfl⟩
  | el id dirs kt nt ihk ihn =>
    intro S path o vis n hi hc h
    cases n with
    | el e r w a b =>
      obtain ⟨h1, h2⟩ := ihk S path o vis a hi hc.1 h.2.1
      obtain ⟨h3, h4⟩ := ihn (upd S path o vis kt a).1 path o vis b (h1.2.1.trans hi) (h1.1.symm ▸ hc.2) h.2.2
      exact ⟨h1.trans h3, h.1, h2, h1.1 ▸ h4⟩
    | _ => exact h.elim
  | slot k v body nt ihb ihn =>
    intro S path o vis n hi hc h
    cases n with
    | slot k' b us n =>
      obtain ⟨rfl, hm, hch, hk, hu, hn⟩ := h
      rw [upd_slot]
      dsimp only
      have hv := hc.1
      obtain ⟨w1, w2⟩ := wants_comp hv
      have hU := updUnits_calm (intro := intro) (env' := S.env) (Q := fun key a => Calm intro env (body key) a)
        (Q' := fun key a => Calm intro S.env (body key) a)
        (f := fun S' key vis' a => upd S' (ext k' path key) (inner k' b o) vis' (body key) a) vis
        (atOnce k' (valOf S.env v)) hv (fun h hi => by subst hi; exact h.dry) (fun h hi => by subst hi; exact h.dry)
        (fun h => h.shown) (fun S' key vis' a h1 h2 h3 => by
          have := ihb key S' (ext k' path key) (inner k' b o) vis' a h1 (h2 ▸ hc.2.1 key) h3
          rwa [h2] at this) us S hch hi rfl hu
      have hcU : Chain (oldUnits S path (inner k' b o) vis k' (valOf S.env v) body us).2 := chain_updUnits _ _ _ _ _ _ _
      obtain ⟨u1, u2, u3⟩ := (show Step intro S (oldUnits S path (inner k' b o) vis k' (valOf S.env v) body us).1 ∧ _
        from hU)
      -- the new units: only of content that has waited for a promise
      have hC : Step intro (oldUnits S path (inner k' b o) vis k' (valOf S.env v) body us).1
          (newUnits (oldUnits S path (inner k' b o) vis k' (valOf S.env v) body us) path (inner k' b o) vis k' b
            (valOf S.env v) body us).1 ∧
          Chain (newUnits (oldUnits S path (inner k' b o) vis k' (valOf S.env v) body us) path (inner k' b o) vis k' b
            (valOf S.env v) body us).2 ∧
          ∀ u ∈ units (newUnits (oldUnits S path (inner k' b o) vis k' (valOf S.env v) body us) path (inner k' b o)
            vis k' b (valOf S.env v) body us).2, u.1 ∈ k'.wants (valOf S.env v) ∧ (∀ ts, u.2.1 ≠ .leaving ts) ∧
              Calm intro S.env (body u.1) u.2.2 := by
        generalize oldUnits S path (inner k' b o) vis k' (valOf S.env v) body us = U at u1 ⊢
        by_cases hw : k' = .wait
        · have hq : (U.1.ie && !quiet k' b (valOf S.env v) us) = intro := by
            have := hm hw
            subst hw
            rw [u1.2.1, hi]
            simp [quiet, replaces, atOnce, this]
          obtain ⟨g1, g2, g3, g4⟩ := instKeys_calm (intro := intro) (env := S.env) (k'.hides (valOf S.env v))
            (Q := fun key n => Calm intro S.env (body key) n)
            (f := fun S' key => inst S' (ext k' path key) (inner k' b o) (body key))
            (fun S' key a c => by have := inst_calm intro (body key) S' (ext k' path key) (inner k' b o) a; rwa [c] at this)
            (missing k' (valOf S.env v) us) { U.1 with ie := U.1.ie && !quiet k' b (valOf S.env v) us } hq u1.1
          have hd : intro = false → Dry (instKeys (fun S' key => inst S' (ext k' path key) (inner k' b o) (body key))
              (k'.hides (valOf S.env v)) { U.1 with ie := U.1.ie && !quiet k' b (valOf S.env v) us }
              (missing k' (valOf S.env v) us)).2 := by
            intro hf; subst hf
            exact dry_units g2 (fun u hu => (g4 u hu).2.dry)
          unfold newUnits
          dsimp only
          generalize instKeys (fun S' key => inst S' (ext k' path key) (inner k' b o) (body key))
            (k'.hides (valOf S.env v)) { U.1 with ie := U.1.ie && !quiet k' b (valOf S.env v) us }
            (missing k' (valOf S.env v) us) = C at g1 g2 g3 g4 hd ⊢
          have hS : Step intro U.1 { C.1 with ie := U.1.ie } := ⟨g1.1, rfl, g1.2.2⟩
          have hw' : ∀ u ∈ units C.2, u.1 ∈ k'.wants (valOf S.env v) := fun u hu => by
            have : u.1 ∈ missing k' (valOf S.env v) us := by rw [← g3]; exact List.mem_map_of_mem hu
            exact (List.mem_filter.1 this).1
          cases vis with
          | false => exact ⟨hS, g2, fun u hu => ⟨hw' u hu, g4 u hu⟩⟩
          | true =>
            refine ⟨hS.trans (Step.emit _ (silent_play hd)), chain_shown g2, fun u hu => ?_⟩
            simp only [ite_true, units_shown] at hu
            obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
            refine ⟨hw' w hw, (g4 w hw).1, ?_⟩
            dsimp only
            split
            · exact (g4 w hw).2
            · exact (g4 w hw).2.shown
        · have hmi : missing k' (valOf S.env v) us = [] := by
            simp only [missing, List.filter_eq_nil_iff]
            intro key hkey
            have := (hk key (w1 hw key hkey)).resolve_right hw
            simpa [keys] using this
          unfold newUnits
          rw [hmi]
          refine ⟨?_, ?_, ?_⟩
          · cases vis
            · exact Step.refl _ _
            · exact Step.emit _ (l := []) (by simp [Silent])
          · cases vis <;> trivial
          · cases vis <;> simp [instKeys, units, shown]
      obtain ⟨c1, c2, c3⟩ := hC
      obtain ⟨b1, b2⟩ := ihn _ path o vis n ((u1.trans c1).2.1.trans hi) ((u1.trans c1).1.symm ▸ hc.2.2) hn
      refine ⟨(u1.trans c1).trans b1, rfl, hm, chain_append hcU c2, fun key hkey => ?_, fun u hu' => ?_,
        by rw [(u1.trans c1).1] at b2; exact b2⟩
      · by_cases hw : k' = .wait
        · exact .inr hw
        · exact .inl ((keys_append hcU key).2 (.inl (u3 key ((hk key (w1 hw key hkey)).resolve_right hw) hkey)))
      · rcases (mem_units_append hcU).1 hu' with h | h
        · exact u2 u h
        · exact .inl (c3 u h)
    | _ => exact h.elim

theorem playEvs_endL (xs : List (Nat × Nat)) (n : N) : ∀ ev ∈ playEvs (endL xs n).2, ev ∈ playEvs n := by
  induction n with
  | nil => simp [endL]
  | el e r w a b iha ihb =>
    intro ev hev
    simp only [endL, playEvs, List.mem_cons, List.mem_append] at hev ⊢
    rcases hev with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (iha ev h)))
    · exact .inr (.inr (.inr (ihb ev h)))
  | slot k b us n iha ihb =>
    intro ev hev
    exact List.mem_append.2 ((List.mem_append.1 hev).imp (iha ev) (ihb ev))
  | unit key st a n iha ihb =>
    intro ev hev
    simp only [endL] at hev
    have hu : ∀ st', (st' = .held ↔ st = .held) → ev ∈ playEvs (.unit key st' (endL xs a).2 (endL xs n).2) →
        ev ∈ playEvs (.unit key st a n) := by
      intro st' hs h
      rcases List.mem_append.1 h with h | h
      · refine List.mem_append_left _ ?_
        by_cases hh : st = .held
        · rw [ite_eq_left (hs.2 hh)] at h; simp at h
        · rw [ite_eq_right (fun h => hh (hs.1 h))] at h
          rw [ite_eq_right hh]; exact iha ev h
      · exact List.mem_append_right _ (ihb ev h)
    cases st with
    | leaving ts =>
      dsimp only at hev
      split at hev
      · exact List.mem_append_right _ (ihb ev hev)
      · exact hu _ (by simp) hev
    | on => exact hu _ Iff.rfl hev
    | held => exact hu _ Iff.rfl hev

theorem endL_calm {intro : Bool} {env : List (Nat × Val)} (xs : List (Nat × Nat)) {P : T} : ∀ {n : N},
    Calm intro env P n → Calm intro env P (endL xs n).2 := by
  induction P with
  | nil => intro n h; obtain rfl := h; rfl
  | el id dirs kt nt ihk ihn =>
    intro n h
    cases n with
    | el e r w a b => exact ⟨h.1, ihk h.2.1, ihn h.2.2⟩
    | _ => exact h.elim
  | slot k v body nt ihb ihn =>
    intro n h
    cases n with
    | slot k' b us n =>
      obtain ⟨h1, h2, hc, hk, hu, hn⟩ := h
      obtain ⟨e1, e2, e3, _⟩ := units_endL xs hc
      refine ⟨h1, h2, e1, fun key hkey => (hk key hkey).imp_left fun hin => ?_, fun w hw => ?_, ihn hn⟩
      · obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hin
        rcases hu u hu' with ⟨_, g2, _⟩ | ⟨_, g2, _⟩
        · exact List.mem_map.2 ⟨_, e3 u hu' g2, rfl⟩
        · exact absurd hkey g2
      · obtain ⟨u, hu', w1, w2, w3⟩ := e2 w hw
        rw [w1, w2]
        rcases hu u hu' with ⟨g1, g2, g3⟩ | ⟨g1, g2, ⟨ts, g3⟩, g4⟩
        · refine .inl ⟨g1, fun ts hts => ?_, ihb _ g3⟩
          rcases w3 with w3 | ⟨ts1, _, w3, _⟩
          · exact g2 ts (w3 ▸ hts)
          · exact g2 ts1 w3
        · refine .inr ⟨g1, g2, ?_, fun hf e i hin => g4 hf e i (playEvs_endL xs _ _ hin)⟩
          rcases w3 with w3 | ⟨_, ts', _, w3⟩
          · exact ⟨ts, w3.trans g3⟩
          · exact ⟨ts', w3⟩
    | _ => exact h.elim

/-- The first render of a component until its promises have settled. -/
theorem Settle.calm {P : T} {env : List (Nat × Val)} {intro : Bool} {W : World}
    (h : Settle P (start P env intro) W) :
    Silent intro W.S.hist ∧ W.S.ie = true ∧ Calm intro W.S.env P W.tree := by
  induction h with
  | refl =>
    obtain ⟨⟨h1, _, l, h3, h4⟩, h5⟩ := inst_calm intro P (init env intro) [] none rfl
    rw [start_eq]
    generalize inst (init env intro) [] none P = I at h1 h3 h5 ⊢
    refine ⟨fun ev hev => ?_, rfl, (h1 ▸ h5 : Calm intro I.1.env P I.2).shown⟩
    rcases List.mem_append.1 (show ev ∈ I.1.hist ++ playEvs I.2 from hev) with hev | hev
    · exact h4 ev (by simpa [h3, init] using hev)
    · exact silent_play (fun hf => by subst hf; exact h5.dry) ev hev
  | @flush W' ws hw _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨⟨g1, g2, l, g3, g4⟩, g5⟩ := upd_calm intro W'.S.env P
      (St.emit { W'.S with env := ws ++ W'.S.env } [.op]) [] none true W'.tree h2 (comp_of hw) h3
    refine ⟨fun ev hev => ?_, g2.trans h2, (show Calm intro (Pkg13Transitions08.flush P W' ws).S.env P _ from g1.symm ▸ g5)⟩
    rw [show (Pkg13Transitions08.flush P W' ws).S.hist = _ from g3] at hev
    rcases List.mem_append.1 hev with hev | hev
    · rcases List.mem_append.1 (show ev ∈ W'.S.hist ++ [.op] from hev) with hev | hev
      · exact h1 ev hev
      · obtain rfl := List.mem_singleton.1 hev; simp
    · exact g4 ev hev
  | @ends W' xs h ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨fun ev hev => ?_, h2, endL_calm xs h3⟩
    rcases List.mem_append.1 (show ev ∈ W'.S.hist ++ _ from hev) with hev | hev
    · exact h1 ev hev
    · rcases List.mem_cons.1 hev with rfl | hev
      · simp
      · have hr : Reach P W' := ⟨env, intro, h.run⟩
        obtain ⟨_, _, _, e4⟩ := endL_ok xs W'.tree none true hr.inv.nodup
        obtain ⟨e, _, rfl, _⟩ := e4 ev hev
        simp

/-- **transition.intro.async**, the initial render: from `mount` or `hydrate` with the option `intro` (after its
    default), while promises settle in any number of flushes, every element is created while IntrosEnabled is
    `intro`, also the content of the blocks whose expression needs the value of a promise; with the option
    false no intro starts at all, local or global, and with true exactly those of the usual rule start, in
    the operation that shows the element. (`Reach.full`: the content of the template is there.) -/
theorem async_initial {P : T} {env : List (Nat × Val)} {intro : Bool} {W : World}
    (h : Settle P (start P env intro) W) :
    (∀ e ie, .create e ie ∈ W.S.hist → ie = intro) ∧ (intro = false → ∀ e i, .intro e i ∉ W.S.hist) ∧
    ∀ e r b, (e, r, b) ∈ doc none W.tree → ∃ h1 h2 h3 tl,
      W.S.hist = h1 ++ .create e intro :: (h2 ++ .show e :: (h3 ++ tl)) ∧ .op ∉ h3 ∧
      (tl = [] ∨ ∃ h4, tl = .op :: h4) ∧ ∀ i d, r.dirs[i]? = some d → (.intro e i ∈ h3 ↔
        intro = true ∧ d.isIn = true ∧ (d.global = true ∨ ∀ c, b = some c → .ran c ∈ h1)) := by
  obtain ⟨hs, _, _⟩ := h.calm
  have hc : ∀ e ie, .create e ie ∈ W.S.hist → ie = intro := fun e ie hin => (hs _ hin).1 e ie rfl
  refine ⟨hc, fun hf e i hin => (hs _ hin).2 hf e i rfl, fun e r b hd => ?_⟩
  obtain ⟨h1, ie, h2, h3, tl, hh, h4, h5, _, h7⟩ := intro_plays ⟨env, intro, h.run⟩ hd
  obtain rfl : ie = intro := hc e ie (by rw [hh]; simp)
  refine ⟨h1, h2, h3, tl, hh, h4, h5, fun i d hd => ⟨fun hi => ?_, fun hc => ?_⟩⟩
  · exact Classical.byContradiction fun hc => (h7 i d hd).2 hc hi
  · exact List.count_pos_iff.1 (by have := (h7 i d hd).1 hc; omega)

theorem At.calm {intro : Bool} {env env' : List (Nat × Val)} {o o1 : Option Nat} {t t1 : T} {n x : N}
    (h : At env' o t n o1 t1 x) : Calm intro env t n → Calm intro env t1 x := by
  induction h with
  | here => exact id
  | kids _ ih => exact fun h => ih h.2.1
  | next _ ih => exact fun h => ih h.2.2
  | after _ ih => exact fun h => ih h.2.2.2.2.2
  | unit h1 _ _ ih =>
    intro h
    rcases h.2.2.2.2.1 _ h1 with ⟨_, _, h⟩ | ⟨_, _, ⟨_, h⟩, _⟩
    · exact ih h
    · simp at h

/-- **transition.intro.async**, together with writes of state: a block of the initial render that waits for the
    value of a promise has the mark `b`, not empty if and only if the option is false, which the later
    operations keep (`Place`). -/
theorem wait_mark {P : T} {env env' : List (Nat × Val)} {intro : Bool} {W : World}
    (h : Settle P (start P env intro) W) {o b : Option Nat} {v : Nat} {body : Val → T} {nt : T} {us n : N}
    (ha : At env' none P W.tree o (.slot .wait v body nt) (.slot .wait b us n)) : b.isSome = !intro :=
  (ha.calm h.calm.2.2).2.1 rfl

/-- **transition.intro.async**: whatever was written before, the flush in which the promise has settled creates
    the content with IntrosEnabled false if the mark is there, and no intro of it starts; without the mark
    its intros play by the usual rule. -/
theorem wait_settled {P : T} {W : World} (h : Reach P W) (ws : List (Nat × Val)) {o b : Option Nat}
    {v : Nat} {body : Val → T} {nt : T} {us n : N}
    (ha : At (ws ++ W.S.env) none P W.tree o (.slot .wait v body nt) (.slot .wait b us n))
    (hu : [1] ∉ keys us) (hv : truthy (valOf (ws ++ W.S.env) v) = true) :
    ∃ new us' n' a', (flush P W ws).S.hist = W.S.hist ++ .op :: new ∧
      Place (ws ++ W.S.env) none P W.tree (flush P W ws).tree o (.slot .wait v body nt) (.slot .wait b us n)
        (.slot .wait b us' n') ∧ ([1], .on, a') ∈ units us' ∧ Fits (body [1]) a' ∧
      ∀ e r c, (e, r, c) ∈ doc o a' → .create e (!b.isSome) ∈ new ∧ .show e ∈ new ∧
        ∀ i d, r.dirs[i]? = some d → (.intro e i ∈ new ↔
          b = none ∧ d.isIn = true ∧ (d.global = true ∨ c = o)) := by
  obtain ⟨new, us', n', a', h1, h2, h3, h4, _, h5⟩ := unit_added h ws ha (key := [1])
    (by simp [Kind.wants, hv]) hu rfl
  have hq : quiet .wait b (valOf (ws ++ W.S.env) v) us = b.isSome := by simp [quiet, replaces, atOnce]
  rw [hq] at h5
  refine ⟨new, us', n', a', h1, h2, h3, h4, fun e r c hd => ?_⟩
  obtain ⟨_, j1, j2, j3⟩ := h5 e r c hd
  exact ⟨j1, j2, fun i d hd => by simpa [inner, Kind.scoping] using j3 i d hd⟩

/-! ## The outros of a removal -/

/-- The elements of content that are in the document and not being removed on their own, with the innermost
    scoping block (`o` is the one around the content). -/
def live (o : Option Nat) : N → List (Nat × Rec × Option Nat)
  | .nil => []
  | .el e r _ a b => (e, r, o) :: (live o a ++ live o b)
  | .slot k b us n => live (inner k b o) us ++ live o n
  | .unit _ st a n => (if st = .on then live o a else []) ++ live o n

theorem tOf_iff {S : St} (n : N) : ∀ (dir : Bool) (o : Option Nat), (dir = true ↔ o = none) → BOK S n → ∀ e i,
    (e, i) ∈ tOf (·.isOut) dir n ↔ ∃ r c, (e, r, c) ∈ live o n ∧ ∃ d, r.dirs[i]? = some d ∧ d.isOut = true ∧
      (d.global = true ∨ c = none) := by
  -- the content in two parts
  have two : ∀ {l l' : List (Nat × Nat)} {m m' : List (Nat × Rec × Option Nat)} {e i : Nat}
      {q : Rec → Option Nat → Prop}, ((e, i) ∈ l ↔ ∃ r c, (e, r, c) ∈ m ∧ q r c) →
      ((e, i) ∈ l' ↔ ∃ r c, (e, r, c) ∈ m' ∧ q r c) → ((e, i) ∈ l ++ l' ↔ ∃ r c, (e, r, c) ∈ m ++ m' ∧ q r c) := by
    intro l l' m m' e i q h h'
    rw [List.mem_append, h, h']
    constructor
    · rintro (⟨r, c, h, hq⟩ | ⟨r, c, h, hq⟩)
      · exact ⟨r, c, List.mem_append_left _ h, hq⟩
      · exact ⟨r, c, List.mem_append_right _ h, hq⟩
    · rintro ⟨r, c, h, hq⟩
      exact (List.mem_append.1 h).imp (fun h => ⟨r, c, h, hq⟩) (fun h => ⟨r, c, h, hq⟩)
  induction n with
  | nil => intro dir o _ _ e i; simp [tOf, live]
  | el e' r w a b iha ihb =>
    intro dir o hd hb e i
    refine two (m := [(e', r, o)]) ?_ (two (iha dir o hd hb.1 e i) (ihb dir o hd hb.2 e i))
    simp only [List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq, List.mem_singleton]
    constructor
    · rintro ⟨j, ⟨hj, h⟩, rfl, rfl⟩
      rw [List.getElem?_eq_getElem hj] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      exact ⟨r, o, ⟨rfl, rfl, rfl⟩, _, List.getElem?_eq_getElem hj, h.1, h.2.imp_right hd.1⟩
    · rintro ⟨_, _, ⟨rfl, rfl, rfl⟩, d, h1, h2, h3⟩
      refine ⟨i, ⟨(List.getElem?_eq_some_iff.1 h1).1, ?_⟩, rfl, rfl⟩
      rw [h1]
      simp only [h2, Bool.true_and, Bool.or_eq_true]
      exact h3.imp_right hd.2
  | slot k b us n iha ihb =>
    intro dir o hd hb e i
    refine two (iha _ _ ?_ hb.2.1 e i) (ihb dir o hd hb.2.2 e i)
    by_cases hk : k.scoping = true
    · have := hb.1
      rw [ite_eq_left hk] at this
      obtain ⟨b', h, _⟩ := this
      simp [hk, inner, h]
    · simpa [hk, inner] using hd
  | unit key st a n iha ihb =>
    intro dir o hd hb e i
    refine two ?_ (ihb dir o hd hb.2 e i)
    by_cases hs : st = .on
    · simpa [hs] using iha dir o hd hb.1 e i
    · simp [hs]

theorem At.blk {S : St} {env : List (Nat × Val)} {o o1 : Option Nat} {t t1 : T} {n x : N}
    (h : At env o t n o1 t1 x) : BOK S n → BOK S x := by
  induction h with
  | here => exact id
  | kids _ ih => exact fun h => ih h.1
  | next _ ih => exact fun h => ih h.2
  | after _ ih => exact fun h => ih h.2.2
  | unit h1 _ _ ih => exact fun h => ih (blk_unit h.2.1 h1)
where
  blk_unit {S : St} {us : N} {u : Val × USt × N} (h : BOK S us) (hu : u ∈ units us) : BOK S u.2.2 := by
    induction us with
    | unit key st a n _ ih =>
      rcases List.mem_cons.1 hu with rfl | hu
      · exact h.1
      · exact ih h.2 hu
    | _ => simp [units] at hu

/-- **TransitionsOf** (sec-transitionsof), for the outros of any unit of a reachable state: the removal waits for
    a directive of an element if and only if the element is in the document and no unit in this one that is
    being removed contains it, the directive has an outro, and it is global or no scoping block in the
    unit encloses the element (`live none`: the blocks around the unit do not count). -/
theorem outs_iff {P : T} {W : World} (h : Reach P W) {env : List (Nat × Val)} {o b : Option Nat} {k : Kind}
    {v : Nat} {body : Val → T} {nt : T} {us n a : N}
    (ha : At env none P W.tree o (.slot k v body nt) (.slot k b us n)) {key : Val} {st : USt}
    (hu : (key, st, a) ∈ units us) (e i : Nat) :
    (e, i) ∈ outs a ↔ ∃ r c, (e, r, c) ∈ live none a ∧ ∃ d, r.dirs[i]? = some d ∧ d.isOut = true ∧
      (d.global = true ∨ c = none) :=
  tOf_iff a true none (by simp) (At.blk.blk_unit (ha.blk h.inv.blk).2.1 hu) e i

/-! ## A tag name whose element is being removed -/

/-- **transition.svelte-element.replace**, when an element `a'` that the `<svelte:element>` created with the new
    tag name is still being removed: the element with the previous name is destroyed at once without an outro,
    as always, and `a'` is selected again: it stays, and it is not being removed any more. -/
theorem svelte_element_replace_resume {P : T} {W : World} (h : Reach P W) (ws : List (Nat × Val))
    {o b : Option Nat} {v : Nat} {body : Val → T} {nt : T} {us n a a' : N}
    (ha : At (ws ++ W.S.env) none P W.tree o (.slot .dyn v body nt) (.slot .dyn b us n)) {key : Val}
    (hu : (key, .on, a) ∈ units us) (hv : truthy (valOf (ws ++ W.S.env) v) = true)
    (hne : valOf (ws ++ W.S.env) v ≠ key) {ts : List (Nat × Nat)}
    (hl : (valOf (ws ++ W.S.env) v, .leaving ts, a') ∈ units us) :
    (∃ new, (flush P W ws).S.hist = W.S.hist ++ .op :: new ∧
      ∀ e ∈ els a, .gone e ∈ new ∧ e ∉ els (flush P W ws).tree ∧ ∀ i, .outro e i ∉ new) ∧
    ∃ us' n' a'', Place (ws ++ W.S.env) none P W.tree (flush P W ws).tree o (.slot .dyn v body nt)
        (.slot .dyn b us n) (.slot .dyn b us' n') ∧
      (valOf (ws ++ W.S.env) v, .on, a'') ∈ units us' ∧ fixed a'' = fixed a' ∧
      ∀ e ∈ fixed a', ∃ r c, (e, r, c) ∈ doc none (flush P W ws).tree := by
  constructor
  · obtain ⟨new, _, _, h1, _, h2, _⟩ := unit_removed h ws ha hu (by simpa [Kind.wants, hv] using Ne.symm hne)
    have hat : removal true (atOnce .dyn (valOf (ws ++ W.S.env) v)) .on a = [] := by simp [removal, atOnce, hv]
    exact ⟨new, h1, fun e he => ⟨(h2 hat e he).1, (h2 hat e he).2.1, fun i => ((h2 hat e he).2.2 i).2⟩⟩
  · obtain ⟨S2, F, us', n', hF, hp, hs⟩ := flush_unit h ws ha hl
    rw [updUnits_keep F .dyn _ true _ (by simp [Kind.wants, hv]) (by simp)] at hs
    have h1 := hs _ List.mem_cons_self
    refine ⟨us', n', _, hp, h1, hF _ _ _ _, fun e he => ?_⟩
    obtain ⟨r, c, h2⟩ := fixed_doc _ (inner .dyn b o) e ((hF _ _ _ _).symm ▸ he)
    exact ⟨r, c, hp.doc _ (List.mem_append_left _ (doc_unit h1 (by simp) h2))⟩

end SvelteRender.Pkg13Transitions08
