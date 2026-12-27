/-
  Annex D.7 (SvelteSSR), package "19-custom-elements-08": an ordinary instance of a custom element
  component (ce.slot.regular-instance, ce.server.ordinary).

  * `run_modules`: a fragment renders the same with the modules of any two choices of the custom element
    option, for every component of the program;
  * `mount_ordinary`, `hydrate_ordinary`, `render_ordinary`: so do the three ways of creating the
    instance of a root component, up to the style sheets that the option adds or leaves out;
  * `no_native_slot`: no ordinary instance creates a native `slot` element, at any depth, for the slot
    elements of any component of the program, those in passed content included;
  * `slot_fallback`, `slot_content`, `slot_snippet`: what a slot element renders in a child instance is
    what `SvelteLegacy.renderSlot` says of the children of the component element (sec-renderslotelement);
  * `hosted_slot`: the same code creates a native `slot` element in an instance hosted by an element with a
    shadow root, so the theorems above are about the instance and not about the language.
-/
import SvelteSSR.Pkg19CustomElements08

namespace SvelteSSR.Pkg19CustomElements08

open SvelteCore SvelteRender SvelteSSR SvelteElements SvelteElements.CE.Full
open SvelteLegacy (SlotChild SlotOutcome renderSlot fillOf)

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## The option does not change an ordinary instance -/

theorem filterMap_eq {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (List.mem_cons_self ..),
      filterMap_eq fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Without a host, the rest props are those of a component compiled without the option. -/
theorem restObj_ordinary (S : XCtx V) (i i' ce ce' : Bool) (c : Comp) (vals : List (String × V)) :
    restObj S (compile i ce c).excl (record S vals none) =
      restObj S (compile i' ce' c).excl (record S vals none) := by
  unfold restObj record
  congr 1
  simp only [List.append_nil, List.filterMap_map]
  refine filterMap_eq fun p _ => ?_
  simp only [Function.comp, compile, List.mem_append]
  by_cases h : Key.user p.1 ∈ c.props.map fun p => Key.user p.1 <;>
    cases ce <;> cases ce' <;> simp [h]

/-- An instance without a host has the same environment whatever the options of its module. -/
theorem instEnv_ordinary (S : XCtx V) (i i' ce ce' : Bool) (c : Comp) (vals : List (String × V))
    (slots : List (String × Fill V)) :
    instEnv S (compile i ce c) vals slots none = instEnv S (compile i' ce' c) vals slots none := by
  unfold instEnv
  rw [restObj_ordinary S i i' ce ce' c vals]
  rfl

section modules
variable (S : XCtx V) (side : Side) (A : App) (i i' : Bool) (o o' : Opts)
  (call : Env V → List Node → R V (List (Out V)))

mutual
theorem nodeL_modules : ∀ (E : Env V) (ns : List Node),
    nodeL S side (A.mod i o) call E ns = nodeL S side (A.mod i' o') call E ns
  | _, [] => by simp only [nodeL]
  | E, n :: ns => by simp only [nodeL, node_modules E n, nodeL_modules E ns]
theorem node_modules : ∀ (E : Env V) (n : Node),
    node S side (A.mod i o) call E n = node S side (A.mod i' o') call E n
  | _, .text _ => by simp only [node]
  | E, .el _ _ _ kids => by simp only [node, nodeL_modules E kids]
  | E, .ifb _ a b => by simp only [node, nodeL_modules E a, nodeL_modules E b]
  | E, .ifSlot _ a b => by simp only [node, nodeL_modules E a, nodeL_modules E b]
  | E, .each _ x body => by simp only [node, fun w => nodeL_modules (E.push [(x, w)]) body]
  | E, .slot _ _ fb => by simp only [node, nodeL_modules E fb]
  | E, .comp name ps groups snips => by
    simp only [node, App.mod]
    cases A.lookup name with
    | none => rfl
    | some c =>
      simp only [Option.map_some, instEnv_ordinary S i i' (o name) (o' name) c]
      rfl
end

end modules

/-- **The custom element option does not change what a fragment renders** (ce.slot.regular-instance,
    ce.server.ordinary): with the client modules or the server modules of a program, whichever of its
    components are compiled as custom element components, and with the `css` option injected or not, the
    outcome is the same, exceptions included. This holds in any environment `E`, so also inside a hosted
    instance: its child components are ordinary instances. -/
theorem run_modules (S : XCtx V) (side : Side) (A : App) (i i' : Bool) (o o' : Opts) :
    ∀ (n : Nat) (E : Env V) (ns : List Node),
      run S side (A.mod i o) n E ns = run S side (A.mod i' o') n E ns
  | 0, _, _ => rfl
  | n + 1, E, ns => by
    have h : run S side (A.mod i o) n = run S side (A.mod i' o') n := by
      funext E ns; exact run_modules S side A i i' o o' n E ns
    simp only [run, h]
    exact nodeL_modules S side A i i' o o' _ E ns

/-- A root instance without a host (sec-mount, sec-hydrate, sec-renderinstance) does not depend on the
    option. -/
theorem start_ordinary (S : XCtx V) (side : Side) (A : App) (i i' : Bool) (o o' : Opts) (fuel : Nat)
    (name : String) (vals : List (String × V)) :
    start S side (A.mod i o) fuel name vals none = start S side (A.mod i' o') fuel name vals none := by
  unfold start App.mod
  cases A.lookup name with
  | none => rfl
  | some c =>
    simp only [Option.map_some]
    rw [instEnv_ordinary S i i' (o name) (o' name) c vals []]
    have h := fun E ns => run_modules S side A i i' o o' fuel E ns
    unfold App.mod at h
    simp only [h]
    rfl

/-- The nodes, the calls on custom elements and the adoption of a page, without its style sheets. -/
def Page.dom (p : Page V) : List (DNode (Lis V)) × List (Performed V) × Bool := (p.nodes, p.trace, p.adopted)

/-- **ce.slot.regular-instance**, `mount`: the DOM that mounting a component creates, with its slot
    elements at any depth, is the same whichever components are compiled as custom element
    components. (The client modules of these also add their style sheets, ce.compile.css-injected, which
    `Page.dom` leaves out.) -/
theorem mount_ordinary (S : XCtx V) (G : Reg) (M : Markers) (A : App) (i : Bool) (o o' : Opts) (fuel : Nat)
    (seen : List String) (name : String) (vals : List (String × V)) :
    (mountApp S G M A i o fuel seen name vals).map Page.dom =
      (mountApp S G M A i o' fuel seen name vals).map Page.dom := by
  unfold mountApp
  rw [start_ordinary S .client A i i o o']
  cases start S .client (A.mod i o') fuel name vals none <;> rfl

/-- **ce.slot.regular-instance**, `hydrate`: the same for hydration, over any children of the target:
    the outcome, the hydrated nodes and the calls are those of the component compiled without the
    option. -/
theorem hydrate_ordinary (S : XCtx V) (G : Reg) (M : Markers) (A : App) (i : Bool) (o o' : Opts) (fuel : Nat)
    (seen : List String) (name : String) (vals : List (String × V)) (target : List (DNode (Lis V))) :
    (hydrateApp S G M A i o fuel seen name vals target).map Page.dom =
      (hydrateApp S G M A i o' fuel seen name vals target).map Page.dom := by
  unfold hydrateApp
  rw [start_ordinary S .client A i i o o']
  cases start S .client (A.mod i o') fuel name vals none with
  | error e => rfl
  | ok os =>
    simp only [bind, Except.bind]
    repeat' split
    all_goals rfl

/-! ## The server -/

/-- The components of a list of names that are not custom element components. -/
def plainOnly (o : Opts) (names : List String) : List String := names.filter fun n => !o n

theorem filterMap_filter_none {α β : Type} (p : α → Bool) (f g : α → Option β)
    (h : ∀ a, f a = if p a then g a else none) :
    ∀ l : List α, l.filterMap f = (l.filter p).filterMap g
  | [] => rfl
  | a :: l => by
    have ih := filterMap_filter_none p f g h l
    have ha := h a
    cases hp : p a <;> simp [hp] at ha <;> simp [List.filterMap_cons, hp, ha, ih]

theorem serverStyle_mod (A : App) (i : Bool) (o : Opts) (n : String) :
    (A.mod i o n).bind Module.serverStyle =
      if !o n then (A.mod i (fun _ => false) n).bind Module.serverStyle else none := by
  unfold App.mod
  cases A.lookup n with
  | none => cases o n <;> rfl
  | some c => cases h : o n <;> simp [compile]

/-- **ce.server.ordinary**: `render` of a program in which some components are custom element components
    (`o`) throws exactly when `render` of the program without the option does, with the same exception,
    and otherwise its body is the same HTML, character by character. The instances are the same
    (`names`), and the head differs only by the style sheets of the custom element components, which are
    not in it (ce.server.no-css): it has the injected styles of the others. -/
theorem render_ordinary (S : XCtx V) (M : Markers) (A : App) (i : Bool) (o : Opts) (fuel : Nat)
    (name : String) (vals : List (String × V)) :
    (∀ e, renderApp S M A i o fuel name vals = .error e ↔
      renderApp S M A i (fun _ => false) fuel name vals = .error e) ∧
    ∀ r, renderApp S M A i (fun _ => false) fuel name vals = .ok r →
      ∃ names : List String,
        r.styles = stylesOf Module.serverStyle (A.mod i fun _ => false) names ∧
        renderApp S M A i o fuel name vals = .ok ⟨r.body,
          (plainOnly o names.eraseDups).filterMap fun n => (A.mod i (fun _ => false) n).bind Module.serverStyle⟩ := by
  unfold renderApp
  rw [start_ordinary S .server A i i o (fun _ => false)]
  cases start S .server (A.mod i fun _ => false) fuel name vals none with
  | error e' => exact ⟨fun e => Iff.rfl, fun r h => nomatch h⟩
  | ok os =>
    refine ⟨fun e => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩, fun r h => ?_⟩
    cases h
    refine ⟨Out.instsL os, rfl, ?_⟩
    have hs : stylesOf Module.serverStyle (A.mod i o) (Out.instsL os) =
        (plainOnly o (Out.instsL os).eraseDups).filterMap
          fun n => (A.mod i (fun _ => false) n).bind Module.serverStyle :=
      filterMap_filter_none _ _ _ (serverStyle_mod A i o) _
    show Except.ok _ = Except.ok _
    rw [hs]

/-- **ce.server.ordinary**, for the whole result: without the `css` option injected, or without a style
    sheet in the custom element components, the result of `render` is the same, head included. -/
theorem render_same (S : XCtx V) (M : Markers) (A : App) (i : Bool) (o : Opts) (fuel : Nat) (name : String)
    (vals : List (String × V)) (h : i = false ∨ ∀ n c, A.lookup n = some c → o n = true → c.css = none) :
    renderApp S M A i o fuel name vals = renderApp S M A i (fun _ => false) fuel name vals := by
  unfold renderApp
  rw [start_ordinary S .server A i i o (fun _ => false)]
  have hs : ∀ names, stylesOf Module.serverStyle (A.mod i o) names =
      stylesOf Module.serverStyle (A.mod i fun _ => false) names := by
    intro names
    unfold stylesOf
    refine filterMap_eq fun n _ => ?_
    rw [serverStyle_mod]
    cases ho : o n with
    | false => rfl
    | true =>
      unfold App.mod
      cases hc : A.lookup n with
      | none => rfl
      | some c =>
        rcases h with h | h
        · simp [compile, h]
        · simp [compile, h n c hc ho]
  simp only [hs]

/-! ## No native slot element -/

mutual
/-- Whether an output has a native `slot` element that the runtime created. -/
def Out.hasNative : Out V → Bool
  | .text _ => false
  | .el _ _ _ kids => Out.hasNativeL kids
  | .slotEl _ _ => true
  | .block _ kids => Out.hasNativeL kids
  | .inst _ kids => Out.hasNativeL kids
/-- `Out.hasNative` of a list. -/
def Out.hasNativeL : List (Out V) → Bool
  | [] => false
  | x :: xs => x.hasNative || Out.hasNativeL xs
end

mutual
/-- No instance that the environment refers to is hosted: neither the instance itself nor, through the
    slot contents, those that passed them. -/
inductive Env.Ordinary : Env V → Prop where
  | mk (sc : Scope V) (slots : List (String × Fill V)) (h : ∀ p ∈ slots, Fill.Ordinary p.2) :
      Env.Ordinary (.mk sc slots none)
/-- `Env.Ordinary` for an entry of a slot map. -/
inductive Fill.Ordinary : Fill V → Prop where
  | content (lets body) {E : Env V} (h : Env.Ordinary E) : Fill.Ordinary (.content lets body E)
  | snippet (p body) {E : Env V} (h : Env.Ordinary E) : Fill.Ordinary (.snippet p body E)
end

theorem Env.Ordinary.push {E : Env V} (h : E.Ordinary) (bs : List (String × V)) : (E.push bs).Ordinary := by
  cases h with
  | mk sc slots h => exact .mk _ _ h

theorem Env.Ordinary.not_native {E : Env V} (h : E.Ordinary) : E.native = false := by
  cases h; rfl

theorem Env.Ordinary.fill {E : Env V} (h : E.Ordinary) {name : String} {f : Fill V}
    (hf : E.slots.lookup name = some f) : f.Ordinary := by
  cases h with
  | mk sc slots h =>
    have : ∀ (l : List (String × Fill V)), l.lookup name = some f → ∃ p ∈ l, p.2 = f := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons q l ih =>
        intro h
        rw [List.lookup_cons] at h
        split at h
        · cases h; exact ⟨q, List.mem_cons_self .., rfl⟩
        · obtain ⟨p, hp, he⟩ := ih h; exact ⟨p, List.mem_cons_of_mem _ hp, he⟩
    obtain ⟨p, hp, rfl⟩ := this slots hf
    exact h p hp

theorem slotMap_ordinary {E : Env V} (h : E.Ordinary) (groups : List Group) (snips : List Snip) :
    ∀ p ∈ slotMap groups snips E, p.2.Ordinary := by
  intro p hp
  simp only [slotMap, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨g, _, rfl⟩ | ⟨s, _, rfl⟩
  · exact .content _ _ h
  · exact .snippet _ _ h

theorem instEnv_plain {S : XCtx V} {m : Module} {vals : List (String × V)} {slots : List (String × Fill V)}
    (h : ∀ p ∈ slots, p.2.Ordinary) {E : Env V} (hE : instEnv S m vals slots none = .ok E) : E.Ordinary := by
  unfold instEnv at hE
  obtain ⟨sc, _, hE⟩ := SvelteRender.E.bind_ok hE
  cases hE
  exact .mk _ _ h

theorem mapR_mem {α β : Type} {f : α → R V β} :
    ∀ {l : List α} {l' : List β}, mapR f l = .ok l' → ∀ b ∈ l', ∃ a ∈ l, f a = .ok b
  | [], _, h, b, hb => by cases h; cases hb
  | a :: l, _, h, b, hb => by
    simp only [mapR] at h
    obtain ⟨x, hx, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨xs, hxs, h⟩ := SvelteRender.E.bind_ok h
    cases h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self .., hx⟩
    · obtain ⟨a', ha', he⟩ := mapR_mem hxs b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', he⟩

theorem hasNativeL_of {l : List (Out V)} (h : ∀ x ∈ l, x.hasNative = false) : Out.hasNativeL l = false := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [Out.hasNativeL, h x (List.mem_cons_self ..), Bool.false_or]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

section native
variable (S : XCtx V) (side : Side) (mods : String → Option Module)
  (call : Env V → List Node → R V (List (Out V)))
  (hc : ∀ E ns os, Env.Ordinary E → call E ns = .ok os → Out.hasNativeL os = false)
include hc

mutual
theorem nodeL_native : ∀ (E : Env V) (ns : List Node) (os : List (Out V)), E.Ordinary →
    nodeL S side mods call E ns = .ok os → Out.hasNativeL os = false
  | _, [], _, _, h => by simp only [nodeL] at h; cases h; rfl
  | E, n :: ns, _, hE, h => by
    simp only [nodeL] at h
    obtain ⟨a, ha, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨b, hb, h⟩ := SvelteRender.E.bind_ok h
    cases h
    simp only [Out.hasNativeL, node_native E n a hE ha, nodeL_native E ns b hE hb, Bool.or_false]
theorem node_native : ∀ (E : Env V) (n : Node) (x : Out V), E.Ordinary →
    node S side mods call E n = .ok x → x.hasNative = false
  | E, .text _, _, _, h => by
    simp only [node] at h
    obtain ⟨s, _, h⟩ := SvelteRender.E.bind_ok h
    cases h; rfl
  | E, .el _ _ _ kids, _, hE, h => by
    simp only [node] at h
    obtain ⟨t, _, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨k, hk, h⟩ := SvelteRender.E.bind_ok h
    cases h
    exact nodeL_native E kids k hE hk
  | E, .ifb _ a b, _, hE, h => by
    simp only [node] at h
    obtain ⟨v, _, h⟩ := SvelteRender.E.bind_ok h
    split at h
    · obtain ⟨k, hk, h⟩ := SvelteRender.E.bind_ok h
      cases h; exact nodeL_native E a k hE hk
    · obtain ⟨k, hk, h⟩ := SvelteRender.E.bind_ok h
      cases h; exact nodeL_native E b k hE hk
  | E, .ifSlot _ a b, _, hE, h => by
    simp only [node] at h
    split at h
    · obtain ⟨k, hk, h⟩ := SvelteRender.E.bind_ok h
      cases h; exact nodeL_native E a k hE hk
    · obtain ⟨k, hk, h⟩ := SvelteRender.E.bind_ok h
      cases h; exact nodeL_native E b k hE hk
  | E, .each _ x body, _, hE, h => by
    simp only [node] at h
    obtain ⟨v, _, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨vs, _, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨its, hi, h⟩ := SvelteRender.E.bind_ok h
    cases h
    refine hasNativeL_of fun y hy => ?_
    obtain ⟨w, _, hw⟩ := mapR_mem hi y hy
    obtain ⟨k, hk, hw⟩ := SvelteRender.E.bind_ok hw
    cases hw
    exact nodeL_native (E.push [(x, w)]) body k (hE.push _) hk
  | E, .slot name _ fb, _, hE, h => by
    simp only [node] at h
    rw [ite_eq_right (by rw [hE.not_native]; simp)] at h
    split at h
    · rename_i hf
      obtain ⟨vs, _, h⟩ := SvelteRender.E.bind_ok h
      obtain ⟨k, hk, h⟩ := SvelteRender.E.bind_ok h
      cases h
      have := hE.fill hf
      cases this with
      | content _ _ hE' => exact hc _ _ _ (hE'.push _) hk
    · rename_i hf
      obtain ⟨vs, _, h⟩ := SvelteRender.E.bind_ok h
      obtain ⟨k, hk, h⟩ := SvelteRender.E.bind_ok h
      cases h
      have := hE.fill hf
      cases this with
      | snippet _ _ hE' => exact hc _ _ _ (hE'.push _) hk
    · obtain ⟨k, hk, h⟩ := SvelteRender.E.bind_ok h
      cases h; exact nodeL_native E fb k hE hk
  | E, .comp name ps groups snips, _, hE, h => by
    simp only [node] at h
    obtain ⟨vals, _, h⟩ := SvelteRender.E.bind_ok h
    split at h
    · obtain ⟨E', hE', h⟩ := SvelteRender.E.bind_ok h
      obtain ⟨k, hk, h⟩ := SvelteRender.E.bind_ok h
      cases h
      exact hc _ _ _ (instEnv_plain (slotMap_ordinary hE groups snips) hE') hk
    · cases h
end

end native

theorem run_native (S : XCtx V) (side : Side) (mods : String → Option Module) :
    ∀ (n : Nat) (E : Env V) (ns : List Node) (os : List (Out V)), E.Ordinary →
      run S side mods n E ns = .ok os → Out.hasNativeL os = false
  | 0, _, _, _, _, h => by simp only [run] at h; cases h
  | n + 1, E, ns, os, hE, h => nodeL_native S side mods _ (run_native S side mods n) E ns os hE h

/-- **ce.slot.regular-instance**: an instance that `mount`, `hydrate` or `render` creates contains no
    native `slot` element of the runtime, at any depth: neither for the slot elements of the root component,
    nor for those of its child components, whether their content is passed or is the fallback, nor for slot
    elements in passed content. `o` is any choice of the option, for example every component. -/
theorem no_native_slot (S : XCtx V) (side : Side) (A : App) (i : Bool) (o : Opts) (fuel : Nat)
    (name : String) (vals : List (String × V)) (os : List (Out V))
    (h : start S side (A.mod i o) fuel name vals none = .ok os) : Out.hasNativeL os = false := by
  unfold start at h
  split at h
  · obtain ⟨E, hE, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨k, hk, h⟩ := SvelteRender.E.bind_ok h
    cases h
    simp only [Out.hasNativeL, Out.hasNative, Bool.or_false]
    exact run_native S side _ fuel E _ k (instEnv_plain (fun p hp => by cases hp) hE) hk
  · cases h

/-- **A slot element in a hosted instance** (sec-instantiatehostedslot): the same code, in an instance of
    an element with a shadow root, creates a native `slot` element with the fallback content, whatever the
    slot map. -/
theorem hosted_slot (S : XCtx V) (mods : String → Option Module)
    (call : Env V → List Node → R V (List (Out V))) (sc : Scope V) (slots : List (String × Fill V))
    (name : String) (ps : List (String × AVal)) (fb : List Node) :
    node S .client mods call (.mk sc slots (some ⟨true⟩)) (.slot name ps fb) =
      (nodeL S .client mods call (.mk sc slots (some ⟨true⟩)) fb).map (.slotEl name) := by
  simp only [node, Env.native, Env.host, Option.map_some, Option.getD_some, and_self, ite_true]
  cases nodeL S .client mods call (.mk sc slots (some ⟨true⟩)) fb <;> rfl

/-! ## What a slot element renders -/

theorem lookup_append {α : Type} (n : String) : ∀ (a b : List (String × α)),
    (a ++ b).lookup n = (a.lookup n).or (b.lookup n)
  | [], _ => rfl
  | (k, v) :: a, b => by
    simp only [List.cons_append, List.lookup_cons]
    split
    · rfl
    · exact lookup_append n a b

theorem lookup_map_find {α β : Type} (n : String) (k : α → String) (v : α → β) :
    ∀ l : List α, (l.map fun a => (k a, v a)).lookup n = (l.find? fun a => k a == n).map v
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.lookup_cons, List.find?_cons, Bool.beq_comm (a := n)]
    split
    · simp_all
    · simp_all [lookup_map_find n k v l]

/-- The slot that a snippet block fills. -/
def snipSlot (s : Snip) : String := if s.1 = "children" then "default" else s.1

theorem snip_slotName (s : Snip) : (SlotChild.snippet s.1).slotName = snipSlot s := by
  unfold snipSlot SlotChild.slotName
  split <;> simp_all

theorem slotMap_lookup (groups : List Group) (snips : List Snip) (E : Env V) (name : String) :
    (slotMap groups snips E).lookup name =
      (((groups.filter grpRenders).find? fun g => g.1.getD "default" == name).map
          fun g => Fill.content g.2.1 g.2.2 E).or
        ((snips.find? fun s => snipSlot s == name).map fun s => Fill.snippet s.2.1 s.2.2 E) := by
  unfold slotMap
  rw [lookup_append, ← lookup_map_find, ← lookup_map_find]
  rfl

theorem fillOf_kids (groups : List Group) (snips : List Snip) (name : String) :
    fillOf (slotKids groups snips) name =
      if ((groups.filter grpRenders).find? fun g => g.1.getD "default" == name).isSome then some .content
      else if (snips.find? fun s => snipSlot s == name).isSome then some .snippet
      else none := by
  have h1 : ((slotKids groups snips).any fun c => match c with
      | .snippet _ => decide (c.slotName = name)
      | _ => false) = (snips.find? fun s => snipSlot s == name).isSome := by
    unfold slotKids
    rw [List.any_append, List.any_map, List.any_map]
    have : (groups.any ((fun c : SlotChild => match c with
        | .snippet _ => decide (c.slotName = name)
        | _ => false) ∘ fun g => .node g.1 (grpRenders g))) = false := by
      simp [Function.comp]
    rw [this, Bool.or_false, Bool.eq_iff_iff, List.find?_isSome]
    simp only [List.any_eq_true, Function.comp, snip_slotName, decide_eq_true_eq, beq_iff_eq]
  have h2 : ((slotKids groups snips).any fun c => match c with
      | .node _ r => r && decide (c.slotName = name)
      | _ => false) = ((groups.filter grpRenders).find? fun g => g.1.getD "default" == name).isSome := by
    unfold slotKids
    rw [List.any_append, List.any_map, List.any_map]
    have : (snips.any ((fun c : SlotChild => match c with
        | .node _ r => r && decide (c.slotName = name)
        | _ => false) ∘ fun s => .snippet s.1)) = false := by
      simp [Function.comp]
    rw [this, Bool.false_or, Bool.eq_iff_iff, List.find?_isSome]
    have hn : ∀ g : Group, (SlotChild.node g.1 (grpRenders g)).slotName = g.1.getD "default" := by
      rintro ⟨_ | s, _⟩ <;> rfl
    simp only [List.any_eq_true, Function.comp, hn, Bool.and_eq_true, decide_eq_true_eq, List.mem_filter,
      beq_iff_eq, and_assoc]
  refine Eq.trans (b := if ((slotKids groups snips).any fun c => match c with
      | .node _ r => r && decide (c.slotName = name)
      | _ => false) then some .content
    else if ((slotKids groups snips).any fun c => match c with
      | .snippet _ => decide (c.slotName = name)
      | _ => false) then some .snippet else none) rfl ?_
  rw [h1, h2]

section slot
variable (S : XCtx V) (side : Side) (mods : String → Option Module)
  (call : Env V → List Node → R V (List (Out V)))
  -- the component element in the parent's environment `P`, and the environment of its instance
  (groups : List Group) (snips : List Snip) (P : Env V) (sc : Scope V)
  (name : String) (ps : List (String × AVal)) (fb : List Node)

/-- **A slot element without content for its slot** (ce.slot.regular-instance, sec-renderslotelement): in
    an instance that a component element creates, a slot element for which `SvelteLegacy.renderSlot` gives
    the fallback content of the children of the component element, or nothing, renders its fallback nodes in
    place, in the environment of the instance. -/
theorem slot_fallback
    (h : renderSlot (slotKids groups snips) name (!fb.isEmpty) = .fallback ∨
      renderSlot (slotKids groups snips) name (!fb.isEmpty) = .empty) :
    node S side mods call (.mk sc (slotMap groups snips P) none) (.slot name ps fb) =
      (nodeL S side mods call (.mk sc (slotMap groups snips P) none) fb).map (.block .call) := by
  have hl : (slotMap groups snips P).lookup name = none := by
    unfold renderSlot at h
    rw [fillOf_kids] at h
    rw [slotMap_lookup]
    cases h1 : (snips.find? fun s => snipSlot s == name) <;>
      cases h2 : ((groups.filter grpRenders).find? fun g => g.1.getD "default" == name) <;>
      simp [h1, h2] at h ⊢
  simp only [node, Env.native, Env.host, Env.slots, Option.map_none, Option.getD_none, hl]
  rw [ite_eq_right (by simp)]
  cases nodeL S side mods call (.mk sc (slotMap groups snips P) none) fb <;> rfl

/-- **A slot element with slot content** (ce.slot.regular-instance, sec-renderslotelement): when
    `SvelteLegacy.renderSlot` gives the slot content, there is a group of children for the slot that
    renders something, and the slot element renders the nodes of that group in place, in the environment of
    the parent with the variables of its `let:` directives. -/
theorem slot_content
    (h : renderSlot (slotKids groups snips) name (!fb.isEmpty) = .content) :
    ∃ g ∈ groups, g.1.getD "default" = name ∧ grpRenders g = true ∧
      node S side mods call (.mk sc (slotMap groups snips P) none) (.slot name ps fb) =
        (do
          let vs ← propVals S sc ps
          let k ← call (P.push (letBinds S g.2.1 vs)) g.2.2
          pure (.block .call k)) := by
  unfold renderSlot at h
  rw [fillOf_kids] at h
  cases h2 : ((groups.filter grpRenders).find? fun g => g.1.getD "default" == name) with
  | none =>
    cases h1 : (snips.find? fun s => snipSlot s == name) with
    | none => simp [h1, h2] at h; split at h <;> cases h
    | some s => simp [h1, h2] at h
  | some g =>
    have hm := List.mem_filter.mp (List.mem_of_find?_eq_some h2)
    refine ⟨g, hm.1, by simpa using List.find?_some h2, hm.2, ?_⟩
    have hl : (slotMap groups snips P).lookup name = some (.content g.2.1 g.2.2 P) := by
      rw [slotMap_lookup, h2]; rfl
    simp only [node, Env.native, Env.host, Env.slots, Env.sc, Option.map_none, Option.getD_none, hl]
    rw [ite_eq_right (by simp)]

/-- **A slot element filled by a snippet block** (ce.slot.regular-instance, sec-legacy-slots-interop):
    when `SvelteLegacy.renderSlot` gives a snippet (so the slot has no content that renders something), there is a snippet block that marks the slot, and the
    slot element renders its body in place, in the environment of the parent, with the object of the slot
    props as its parameter. -/
theorem slot_snippet
    (h : renderSlot (slotKids groups snips) name (!fb.isEmpty) = .snippet) :
    ∃ s ∈ snips, snipSlot s = name ∧
      node S side mods call (.mk sc (slotMap groups snips P) none) (.slot name ps fb) =
        (do
          let vs ← propVals S sc ps
          let k ← call (P.push (paramBinds S s.2.1 vs)) s.2.2
          pure (.block .call k)) := by
  unfold renderSlot at h
  rw [fillOf_kids] at h
  cases h2 : ((groups.filter grpRenders).find? fun g => g.1.getD "default" == name) with
  | some g => simp [h2] at h
  | none =>
  cases h1 : (snips.find? fun s => snipSlot s == name) with
  | none => simp [h1, h2] at h; split at h <;> cases h
  | some s =>
    refine ⟨s, List.mem_of_find?_eq_some h1, by simpa using List.find?_some h1, ?_⟩
    have hl : (slotMap groups snips P).lookup name = some (.snippet s.2.1 s.2.2 P) := by
      rw [slotMap_lookup, h1, h2]; rfl
    simp only [node, Env.native, Env.host, Env.slots, Env.sc, Option.map_none, Option.getD_none, hl]
    rw [ite_eq_right (by simp)]

/-- `$$slots.name` in a child instance is true exactly when the parent fills the slot, that is, when a slot
    element for it does not render its fallback (sec-legacy-dollar-slots). -/
theorem dollar_slot : ((slotMap groups snips P).lookup name).isSome = (fillOf (slotKids groups snips) name).isSome := by
  rw [slotMap_lookup, fillOf_kids]
  cases (snips.find? fun s => snipSlot s == name) <;>
    cases ((groups.filter grpRenders).find? fun g => g.1.getD "default" == name) <;> rfl

end slot

/-- The environment of the theorems on slot elements is that of an instance: a component element creates
    its instance with the slot map of its children and no host, whatever the option of the module. -/
theorem comp_instance (S : XCtx V) (side : Side) (A : App) (i : Bool) (o : Opts)
    (call : Env V → List Node → R V (List (Out V))) (P : Env V) (name : String) (c : Comp)
    (ps : List (String × AVal)) (groups : List Group) (snips : List Snip) (x : Out V)
    (hc : A.lookup name = some c)
    (h : node S side (A.mod i o) call P (.comp name ps groups snips) = .ok x) :
    ∃ sc k, call (.mk sc (slotMap groups snips P) none) c.body = .ok k ∧ x = .inst name k := by
  simp only [node, App.mod, hc, Option.map_some] at h
  obtain ⟨vals, _, h⟩ := SvelteRender.E.bind_ok h
  obtain ⟨E', hE, h⟩ := SvelteRender.E.bind_ok h
  obtain ⟨k, hk, h⟩ := SvelteRender.E.bind_ok h
  cases h
  unfold instEnv at hE
  obtain ⟨sc, _, hE⟩ := SvelteRender.E.bind_ok hE
  cases hE
  exact ⟨_, k, hk, rfl⟩

end SvelteSSR.Pkg19CustomElements08
