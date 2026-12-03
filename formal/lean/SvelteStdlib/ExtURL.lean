/-
  Annex D (SvelteStdlib, area "ext"): [[HrefSource]] and [[OriginSource]] of `SvelteURL`
  (sec-svelteurl), its constructor (sec-svelteurl-constructor) and the brand checks of its getters
  (RequireInternalSlot in sec-svelteurl-getters), on the model of SvelteStdlib/FullURL.lean. The
  brand checks of the setters (sec-svelteurl-setters step 3) and the constructor and brand checks
  of `SvelteURLSearchParams` are not modelled. `construct_spec`, `construct_svelte` and
  `brand_checks` restate their definitions. See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-ext).

  `FullURL.lean` models the component sources and [[SearchParams]] and the earlier getters of
  `href` and `origin`, which read only component sources. `XSt` adds the two sources of the
  current algorithm. Every setter performs InternalSet of [[HrefSource]] and [[OriginSource]] at
  step 6, after the built-in setter; an operation of the model calls the built-in setter at most
  once (a URL setter once at step 5, a writing method of `searchParams` once through UpdateURL),
  and nothing after step 6 changes the URL record, so performing the two InternalSet at the end of
  the operation gives the same values and versions (`xstep_url`; when no built-in setter runs, the
  record and so the values are unchanged and InternalSet changes nothing, `xstep_same_url`).

  The URL Standard stays a parameter (`Oracle`, and `Reparse` for the constructor), never an
  axiom (sec-annex-d-stdlib-javascript).
-/
import SvelteStdlib.FullURLProofs

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace FullURL
namespace Ext

variable {U : Type} (O : Oracle U)

/-- A `SvelteURL` with [[HrefSource]] and [[OriginSource]] (sec-svelteurl): the state of
    `FullURL.St` and the two sources. -/
structure XSt (U : Type) where
  base : St U
  hrefS : Cell String
  originS : Cell String

/-- `new SvelteURL(url)` (sec-svelteurl-constructor step 4): the component sources, and
    [[HrefSource]] and [[OriginSource]] holding the built-in `href` and `origin`. -/
def xcreate (u : U) : XSt U := ⟨create O u, ⟨O.href u, 0⟩, ⟨O.origin u, 0⟩⟩

/-- An operation (a setter of sec-svelteurl-setters, or a writing method of
    sec-svelteurlsearchparams-writing, whose UpdateURL calls the `search` setter) followed by
    InternalSet(O.[[HrefSource]], built-in `href`) and InternalSet(O.[[OriginSource]], built-in
    `origin`) of step 6 of sec-svelteurl-setters (sec-internalset). -/
def xstep (σ : XSt U) (o : Op) : XSt U :=
  let b := step O σ.base o
  ⟨b, cset σ.hrefS (O.href b.url), cset σ.originS (O.origin b.url)⟩

/-- A sequence of operations (`xstep`). -/
def xrun (σ : XSt U) : List Op → XSt U
  | [] => σ
  | o :: os => xrun (xstep O σ o) os

/-- The sources of `XSt`: those of `FullURL` and the two new ones. -/
inductive XSrc where
  | base (s : Src)
  | href
  | origin
  deriving DecidableEq, Repr

/-- The version of a source. -/
def xver (σ : XSt U) : XSrc → Nat
  | .base s => ver σ.base s
  | .href => σ.hrefS.ver
  | .origin => σ.originS.ver

/-- The sources a read reads with Get (the table of sec-svelteurl-getters): `origin` also reads
    [[OriginSource]], `href` (and `toString()`, `toJSON()`) also reads [[HrefSource]]. -/
def xsrcs : Read → List XSrc
  | .origin => (srcs .origin).map XSrc.base ++ [.origin]
  | .href => (srcs .href).map XSrc.base ++ [.href]
  | r => (srcs r).map XSrc.base

/-- The dependencies a read records. -/
def xdeps (σ : XSt U) (r : Read) : List (XSrc × Nat) := (xsrcs r).map fun s => (s, xver σ s)

/-- A reaction with these dependencies is notified: a version it recorded changed. -/
def XNotified (σ : XSt U) (D : List (XSrc × Nat)) : Prop := ∃ d ∈ D, xver σ d.1 ≠ d.2

instance (σ : XSt U) (D : List (XSrc × Nat)) : Decidable (XNotified σ D) := by
  unfold XNotified; infer_instance

/-- The two new sources hold the built-in getters of the URL record. -/
def XSync (σ : XSt U) : Prop := σ.hrefS.val = O.href σ.base.url ∧ σ.originS.val = O.origin σ.base.url

/-! ### Lemmas -/

theorem xrun_base (σ : XSt U) (os : List Op) : (xrun O σ os).base = run O σ.base os := by
  induction os generalizing σ with
  | nil => rfl
  | cons o os ih => simp only [xrun, run, ih]; rfl

theorem xsync_create (u : U) : XSync O (xcreate O u) := ⟨rfl, rfl⟩

theorem xsync_step (σ : XSt U) (o : Op) : XSync O (xstep O σ o) :=
  ⟨cset_val _ _, cset_val _ _⟩

theorem xsync_run (σ : XSt U) (hs : XSync O σ) (os : List Op) : XSync O (xrun O σ os) := by
  induction os generalizing σ with
  | nil => exact hs
  | cons o os ih => exact ih _ (xsync_step O σ o)

/-- A cell under InternalSet: the version does not decrease, and an unchanged version means an
    unchanged value. -/
def CLe (c c' : Cell String) : Prop := c.ver ≤ c'.ver ∧ (c.ver = c'.ver → c.val = c'.val)

theorem CLe.refl (c : Cell String) : CLe c c := ⟨Nat.le_refl _, fun _ => rfl⟩

theorem CLe.trans {a b c : Cell String} (h1 : CLe a b) (h2 : CLe b c) : CLe a c := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun e => ?_⟩
  have e1 : a.ver = b.ver := Nat.le_antisymm h1.1 (e ▸ h2.1)
  exact (h1.2 e1).trans (h2.2 (e1 ▸ e))

theorem cset_cle (c : Cell String) (v : String) : CLe c (cset c v) := by
  unfold cset; split
  · exact CLe.refl c
  · exact ⟨Nat.le_succ _, fun h => absurd h (Nat.ne_of_lt (Nat.lt_succ_self _))⟩

theorem xrun_cle (σ : XSt U) (os : List Op) :
    CLe σ.hrefS (xrun O σ os).hrefS ∧ CLe σ.originS (xrun O σ os).originS := by
  induction os generalizing σ with
  | nil => exact ⟨CLe.refl _, CLe.refl _⟩
  | cons o os ih =>
    have := ih (xstep O σ o)
    exact ⟨(cset_cle _ _).trans this.1, (cset_cle _ _).trans this.2⟩

theorem not_xnotified_ver {σ σ' : XSt U} {r : Read} (hn : ¬ XNotified σ' (xdeps σ r)) (s : XSrc)
    (hs : s ∈ xsrcs r) : xver σ' s = xver σ s := by
  apply Classical.byContradiction
  intro hne
  exact hn ⟨(s, xver σ s), List.mem_map.mpr ⟨s, hs, rfl⟩, hne⟩

/-- The reads of the component getters and of `searchParams` record the same dependencies as in
    `FullURL`, so they are notified exactly as there. -/
theorem xnotified_base (σ σ' : XSt U) (r : Read) (hr : r = .params ∨ r = .host ∨ ∃ c, r = .comp c) :
    XNotified σ' (xdeps σ r) ↔ Notified σ'.base (deps σ.base r) := by
  have e : xsrcs r = (srcs r).map XSrc.base := by
    rcases hr with h | h | ⟨c, h⟩ <;> subst h <;> rfl
  simp only [XNotified, xdeps, Notified, deps, e, List.map_map, List.mem_map, Function.comp_def]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, h⟩; exact ⟨_, ⟨s, hs, rfl⟩, h⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, h⟩; exact ⟨_, ⟨s, hs, rfl⟩, h⟩

/-! ### Requirements -/

/-- lib.reactivity.url.composite (second sentence), for all histories and with no hypothesis on
    the URL Standard: a reaction that read `href` (or `toString()`, `toJSON()`) or `origin` and is
    not notified after any setters and writing methods of `searchParams` would read the same
    value again. Unlike `composite_no_lost_change` of `FullURL`, this needs neither `Laws` nor
    that the built-in getter is determined by the components. -/
theorem composite_no_lost_change_x (σ : XSt U) (hs : XSync O σ) (os : List Op) (r : Read)
    (hr : r = .href ∨ r = .origin) (hn : ¬ XNotified (xrun O σ os) (xdeps σ r)) :
    urlRes O (xrun O σ os).base.url r = urlRes O σ.base.url r := by
  have hs' := xsync_run O σ hs os
  have hle := xrun_cle O σ os
  rcases hr with rfl | rfl
  · have e := not_xnotified_ver hn .href (by simp [xsrcs])
    simp only [xver] at e
    simp only [urlRes, ← hs'.1, ← hs.1]
    exact (hle.1.2 e.symm).symm
  · have e := not_xnotified_ver hn .origin (by simp [xsrcs])
    simp only [xver] at e
    simp only [urlRes, ← hs'.2, ← hs.2]
    exact (hle.2.2 e.symm).symm

/-- lib.reactivity.url.composite (second sentence), write by write: an operation that changes the
    built-in `href` (respectively `origin`) notifies every reaction that read it, also when no
    component changed. -/
theorem composite_rerun (σ : XSt U) (hs : XSync O σ) (o : Op) (r : Read) (hr : r = .href ∨ r = .origin)
    (hc : urlRes O (xstep O σ o).base.url r ≠ urlRes O σ.base.url r) :
    XNotified (xstep O σ o) (xdeps σ r) := by
  rcases hr with rfl | rfl
  · refine ⟨(.href, xver σ .href), by simp [xdeps, xsrcs], ?_⟩
    have hc' : ¬ O.href σ.base.url = O.href (step O σ.base o).url :=
      fun e => hc (by simp only [urlRes, xstep]; exact e.symm)
    simp only [xver, xstep, cset_ver, hs.1, hc', ite_false]; omega
  · refine ⟨(.origin, xver σ .origin), by simp [xdeps, xsrcs], ?_⟩
    have hc' : ¬ O.origin σ.base.url = O.origin (step O σ.base o).url :=
      fun e => hc (by simp only [urlRes, xstep]; exact e.symm)
    simp only [xver, xstep, cset_ver, hs.2, hc', ite_false]; omega

/-- With [[HrefSource]] and [[OriginSource]], the reads of `href` and `origin` record all the
    dependencies of the earlier getters: a reaction notified under the earlier algorithm is
    notified under this one (lib.reactivity.url.composite, first sentence, is kept). -/
theorem composite_first_kept (σ σ' : XSt U) (r : Read) (hr : r = .href ∨ r = .origin)
    (hn : Notified σ'.base (deps σ.base r)) : XNotified σ' (xdeps σ r) := by
  obtain ⟨d, hd, hne⟩ := hn
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hd
  refine ⟨(.base s, xver σ (.base s)), List.mem_map.mpr ⟨.base s, ?_, rfl⟩, hne⟩
  rcases hr with rfl | rfl <;> simp [xsrcs, hs]

/-- The example of `href_stale` (`url = new SvelteURL('http://a/')`, then `url.search = '?'`):
    with [[HrefSource]], the reaction that read `url.href` is notified. -/
theorem href_stale_fixed :
    XNotified (xrun emptyQueryOracle (xcreate emptyQueryOracle false) [.url (.comp .search) "?"])
      (xdeps (xcreate emptyQueryOracle false) .href) := by
  decide

/-- The example of `href_stale_sort` (`url = new SvelteURL('http://a/?')`, then
    `url.searchParams.sort()`): with [[HrefSource]], the reaction that read `url.href` is
    notified. -/
theorem href_stale_sort_fixed :
    XNotified (xrun emptyQueryOracle (xcreate emptyQueryOracle true) [.params .sort])
      (xdeps (xcreate emptyQueryOracle true) .href) := by
  decide

/-- The example of `origin_stale` (a `blob:` URL whose path changes the origin): with
    [[OriginSource]], the reaction that read `url.origin` is notified. -/
theorem origin_stale_fixed :
    XNotified (xrun blobOracle (xcreate blobOracle false) [.url .href "blob:https://b.com/x"])
      (xdeps (xcreate blobOracle false) .origin) := by
  decide

/-! ### Faithfulness of InternalSet at the end of the operation -/

/-- An operation that calls no built-in setter leaves the URL record unchanged. -/
theorem xstep_same_url (σ : XSt U) (hs : XSync O σ) (o : Op) (hu : (step O σ.base o).url = σ.base.url) :
    (xstep O σ o).hrefS = σ.hrefS ∧ (xstep O σ o).originS = σ.originS := by
  simp only [xstep, hu, ← hs.1, ← hs.2]
  constructor <;> simp [cset]

/-- ReplaceParams does not change the URL record. -/
theorem urlSet_url (σ : St U) (s : Setter) (v : String) : (urlSet O σ s v).url = O.set σ.url s v := by
  unfold urlSet; dsimp only; split
  · rw [replaceParams_url]
  · rfl

/-- The URL record after an operation: unchanged, or the result of one built-in setter on the
    record before it (the setter of step 5, or the `search` setter of UpdateURL). So the
    InternalSet of step 6 of that setter, performed in `xstep` after the operation, reads the
    same built-in `href` and `origin`. -/
theorem xstep_url (σ : St U) (o : Op) :
    (step O σ o).url = σ.url ∨ ∃ s v, (step O σ o).url = O.set σ.url s v := by
  have hb : ∀ τ : St U, (bump O τ).url = τ.url ∨ ∃ s v, (bump O τ).url = O.set τ.url s v := by
    intro τ
    simp only [bump, updateURL]
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, urlSet_url O _ _ _⟩
  cases o with
  | url s v => exact Or.inr ⟨s, v, urlSet_url O σ s v⟩
  | params p =>
    cases p with
    | append n v => exact hb _
    | delete n ov =>
      simp only [step, pStep]; split
      · exact hb _
      · exact Or.inl rfl
    | set n v =>
      simp only [step, pStep]; split
      · exact hb _
      · exact Or.inl rfl
    | sort => exact hb _

/-! ### The constructor (sec-svelteurl-constructor) -/

/-- The URL parser of the host (URL Standard, the `URL` constructor): the record for a string and
    an optional base, or none when parsing fails (`new URL` throws a TypeError). -/
abbrev Parser (U : Type) := String → Option String → Option U

/-- The hypothesis that serializing a URL record and parsing it again gives the same record (URL
    Standard: the URL serializer and the basic URL parser round-trip), used by step 3, which
    constructs a `URL` from the `URL` parsed at step 2. -/
def Reparse (P : Parser U) : Prop := ∀ s b u, P s b = some u → P (O.href u) none = some u

/-- The first argument of the constructor: a String, a built-in `URL`, or a `SvelteURL`. -/
inductive Arg (U : Type) where
  | str (s : String)
  | url (u : U)
  | svelte (σ : XSt U)

/-- ToString of the first argument (the USVString conversion of the `URL` constructor): a `URL`
    gives its `href` through `URL.prototype.toString`; a `SvelteURL` through
    `SvelteURL.prototype.toString`, that is Get(O, "href") (sec-svelteurl-getters), which records
    the dependencies of a read of `href`. Returns the String and the dependencies recorded. -/
def argStr : Arg U → String × List (XSrc × Nat)
  | .str s => (s, [])
  | .url u => (O.href u, [])
  | .svelte σ => (O.href σ.base.url, xdeps σ .href)

/-- `new SvelteURL(url, base)` (sec-svelteurl-constructor) with NewTarget defined or not: step 1
    (TypeError without `new`), step 2 (TypeError when parsing fails), step 3 (a `URL` constructed
    from the parsed `URL`), step 4 (the sources, `xcreate`). Returns the new object and the
    dependencies recorded by step 2. -/
def construct (P : Parser U) (newTarget : Bool) (a : Arg U) (base : Option String) :
    Except String (XSt U × List (XSrc × Nat)) :=
  if !newTarget then .error "TypeError"
  else
    let (s, d) := argStr O a
    match P s base with
    | none => .error "TypeError"
    | some parsed =>
      match P (O.href parsed) none with
      | none => .error "TypeError"
      | some u => .ok (xcreate O u, d)

/-- lib.reactivity.url.constructor: `new SvelteURL(url, base)` throws a TypeError exactly when
    `new URL(url, base)` does (or when called without `new`), and otherwise has the record that
    `new URL(url, base)` has, every source holding the built-in getter of that record, so that every
    read returns what the built-in `URL` returns (`result_builtin`); a `SvelteURL` argument is read
    through its `href` getter, which records the dependencies of a read of `href`, and gives the
    same object as its `href` String. -/
theorem construct_spec (P : Parser U) (hr : Reparse O P) (a : Arg U) (base : Option String) :
    (construct O P false a base = .error "TypeError") ∧
    ((P (argStr O a).1 base = none) → construct O P true a base = .error "TypeError") ∧
    (∀ u, P (argStr O a).1 base = some u →
      construct O P true a base = .ok (xcreate O u, (argStr O a).2) ∧
        Sync O (xcreate O u).base ∧ XSync O (xcreate O u) ∧
        ∀ r, result O (xcreate O u).base r = builtin O (xcreate O u).base r) := by
  refine ⟨by simp [construct], fun h => ?_, fun u h => ?_⟩
  · unfold construct; simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rcases e : argStr O a with ⟨s, d⟩
    rw [e] at h; simp only at h; simp [h]
  · have h2 := hr _ _ _ h
    refine ⟨?_, create_sync O u, xsync_create O u, fun r => result_builtin O _ (create_sync O u) r rfl⟩
    unfold construct; simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rcases e : argStr O a with ⟨s, d⟩
    rw [e] at h; simp only at h ⊢; simp [h, h2]

/-- lib.reactivity.url.constructor with a `SvelteURL` argument: `new SvelteURL(other)` gives the
    same object as `new SvelteURL(other.href)`, and, called in a reaction, makes the reaction
    depend on `other.href` (sec-svelteurl-getters), so it is notified whenever `href` of `other`
    changes (`composite_rerun`). -/
theorem construct_svelte (P : Parser U) (σ : XSt U) (base : Option String) (nt : Bool) :
    (construct O P nt (.svelte σ) base).map Prod.fst =
      (construct O P nt (.str (O.href σ.base.url)) base).map Prod.fst ∧
    ∀ x, construct O P nt (.svelte σ) base = .ok x → x.2 = xdeps σ .href := by
  refine ⟨?_, fun x hx => ?_⟩
  · unfold construct; cases nt
    · rfl
    · simp only [argStr, Bool.not_true, Bool.false_eq_true, ite_false]
      split <;> try rfl
      split <;> rfl
  · unfold construct at hx; cases nt <;> simp [argStr] at hx
    split at hx
    · simp at hx
    · split at hx
      · simp at hx
      · simp only [Except.ok.injEq] at hx; rw [← hx]

/-! ### Brand checks -/

/-- A this value: an object without the slots of a `URL`, a built-in `URL`, or a `SvelteURL`
    (which has the internal state of a `URL`, sec-svelteurl). -/
inductive This (U : Type) where
  | plain
  | url (u : U)
  | svelte (σ : XSt U)

/-- The getter c of `SvelteURL.prototype` (sec-svelteurl-getters): RequireInternalSlot(O,
    [[cSource]]) (step 2), then Get of the source, with the dependency it records. -/
def sGet (c : Comp) : This U → Except String (String × List (XSrc × Nat))
  | .svelte σ => .ok ((σ.base.cs c).val, xdeps σ (.comp c))
  | _ => .error "TypeError"

/-- The getter c of `URL.prototype` (URL Standard): it requires the internal state of a `URL`,
    which a `SvelteURL` has; it reads no source. -/
def uGet (c : Comp) : This U → Except String (String × List (XSrc × Nat))
  | .url u => .ok (O.get u c, [])
  | .svelte σ => .ok (O.get σ.base.url c, [])
  | .plain => .error "TypeError"

/-- RequireInternalSlot in the getters of sec-svelteurl-getters: the getter of `SvelteURL.prototype`
    called on a built-in `URL` or another object throws a TypeError; the getter of
    `URL.prototype` called on a `SvelteURL` returns the same value as the `SvelteURL` getter
    (the component source holds the built-in getter, `Sync`) but records no dependency. -/
theorem brand_checks (c : Comp) (u : U) (σ : XSt U) (hs : Sync O σ.base) :
    sGet c (.url u : This U) = .error "TypeError" ∧ sGet c (.plain : This U) = .error "TypeError" ∧
    (uGet O c (.svelte σ)).map Prod.fst = (sGet c (.svelte σ)).map Prod.fst ∧
    (uGet O c (.svelte σ)).map Prod.snd = .ok [] := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  simp [uGet, sGet, Except.map, hs.comps c]

end Ext
end FullURL
end SvelteStdlib
