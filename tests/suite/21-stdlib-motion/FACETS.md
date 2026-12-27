# Facet checklist: 21-stdlib-motion

For each requirement of `spec/21-stdlib-motion`, the facets that apply and the tests that cover them. Test names are directories of this folder unless prefixed with another area. Facet kinds: **pos** basic positive case; **edge** boundary values and edge inputs; **neg** error/negative paths and near misses; **mode** client/server/hydrate, dev/prod, runes/legacy, experimental.async; **ctx** interaction with other constructs; **dyn** dynamic updates (initial, update, removal, re-insertion); **alg** algorithm branches with an observable effect.

Common n/a reasons:

- **no-compile**: the modules of this chapter have no syntax, no compile errors and no compile warnings; the only diagnostic is the runtime warning `transition_slide_display`.
- **client-only**: the function reads computed styles or layout of DOM elements (transition and animation functions), or advances in animation frames (`Spring`, `Tween`, `spring`, `tweened`, frame tasks). Server rendering has neither; whether frame tasks run outside a browser is implementation-defined (Annex E). Such module tests run in client mode only; component tests that render the initial value run in all three modes.
- **no-hydrate-module**: module tests (`main.svelte.js`) cannot run in hydrate mode (harness rule); the hydrate facet is covered by the component tests listed under **mode**.
- **mode-independent**: pure functions of their arguments (easing, interpolation, configuration objects); dev/prod and runes/legacy do not change them. dev/prod is exercised where the reference behaves differently (`transition_slide_display`, `state_unsafe_mutation` in dev).
- **no-async**: no requirement of this chapter depends on `experimental.async`; the modules do not await.
- **impl-defined**: the aspect is implementation-defined (Annex E, `spec/94-annex-e-implementation-defined/21-stdlib-motion.md`).

## 01 Conventions and frame tasks (index)

### lib.motion.frame.next-frame
- pos: frame-next-frame; neg (aborted before the first frame): frame-abort-before-first-frame
- edge (first frame at the creation time: time step 0): spring-dt-zero
- mode: client-only; server n/a (impl-defined whether frame tasks run)
- alg (current time read once per frame, not the rAF timestamp): frame-next-frame (start 5, frame 35 gives 0.3)

### lib.motion.frame.abort
- pos: frame-abort
- neg (promise never settled): frame-abort, tween-duration-zero, legacy-tweened-duration-zero
- alg (abort by instant set / hard set): spring-instant, legacy-spring-immediate
- n/a: order of tasks within a frame, behavior after a throw (impl-defined)

## 01 svelte/easing

### lib.easing.exports
- pos (exactly 31, names and types): easing-exports
- mode (client and server builds): easing-exports

### lib.easing.linear, .quad, .cubic, .quart, .quint, .sine, .expo, .circ, .back, .elastic, .bounce
- pos (grid over [0, 1]): easing-linear, easing-quad, easing-cubic, easing-quart, easing-quint, easing-sine, easing-expo, easing-circ, easing-back, easing-elastic, easing-bounce
- alg (every branch: samples at and next to each branch boundary, 0.5, 4/11, 8/11, 0.9): the same tests
- edge (outside [0, 1]): the same tests (`EXTRA`); (NaN, ±Infinity, -0, ±1e6, MIN_VALUE, 1 - EPSILON): easing-nonfinite (for elastic functions at ±1e6 whose formula value is infinite, only "not NaN" is checked: the sign depends on the rounding of a sine whose argument is within one ULP of a multiple of π, impl-defined)
- edge (exact endpoints of sine and expo): easing-exact-endpoints
- edge (circ outside [0, 1] gives NaN): easing-circ (`EXTRA`), easing-nonfinite
- mode (server build): every easing test has a `testServer`; dev/prod: mode-independent
- neg: n/a (total functions, no error path)

## 02 svelte/transition

### lib.transition.exports
- pos, mode (client and server): transition-exports

### lib.transition.params-default
- pos (omitted, `undefined` object, `undefined` properties): fade-defaults, blur-defaults, fly-defaults, slide-defaults, scale-defaults, draw-defaults
- edge (`null` is used as given, not replaced by the default: `delay`, `duration` and `easing` of every function; `amount: null` of blur gives `blur(0px)`, not 5px; `axis: null` of slide is not `"y"`, so the horizontal properties are used; draw `duration: null` stays null, also with `speed`; draw `speed: null` without duration gives `len / null` = Infinity): transition-params-null
- n/a: `x`, `y`, `opacity` and `start` given as `null` (u * null and 1 - null give the same declarations as the defaults 0, 0, 0 and 0, so null cannot be told apart from the default)
- edge (third directive argument ignored, even when it has properties named like parameters): fade-defaults
- n/a: `null` parameters object, parameters of other types (impl-defined)

### lib.transition.config-shape
- pos (keys in order, no `tick`): fade-defaults, blur-defaults, fly-defaults, slide-defaults, scale-defaults, draw-defaults

### lib.transition.computed-at-call
- pos (style changed after the call does not change css): fade-css, blur-css, fly-css, scale-css, slide-css-y; draw (stroke-linecap and stroke-width changed after the call change neither css nor the speed-based duration): draw-length

### lib.transition.css-unit
- pos (number, unit string, number string): fly-units, blur-css
- edge (0, `'0'`, leading `.`, negative with white space, `%`, large numbers): transition-css-unit-edge
- n/a: a string that does not match (impl-defined)

### lib.transition.fade.config / lib.transition.fade.css
- pos: fade-defaults, fade-params, fade-css
- edge (opacity 0 element; t = 0 and t = 1): transition-opacity-edge, fade-css
- ctx (directive, runes and legacy): fade-directive, fade-directive-legacy
- dyn (out then in again): fade-directive, fade-directive-legacy

### lib.transition.blur.config / lib.transition.blur.css
- pos: blur-defaults, blur-css
- edge (base filter, `opacity: 1`, amount 0, endpoints): blur-css, transition-opacity-edge, transition-css-unit-edge
- ctx (in: directive; in-only element removed without outro): blur-directive

### lib.transition.fly.config / lib.transition.fly.css
- pos: fly-defaults, fly-css, fly-units
- edge (base transform kept; `opacity: 1`): fly-css, transition-opacity-edge
- ctx (keyed each, intro and outro): fly-directive-each

### lib.transition.slide.config / .css / .axis-x / .unresolved
- pos: slide-defaults, slide-css-y, slide-css-x
- alg (axis y, omitted, x, any other value): slide-css-y, slide-defaults, slide-css-x (`'x'` and `'z'`)
- alg (opacity `Math.min(t * 20, 1)` branch): slide-css-y (t = 0.5 and t = 0.025)
- edge (unresolved dimension `auto` omitted): slide-unresolved (also covers runtime-browser/transition-slide-hidden-parent, #14205)
- ctx (out: directive): slide-directive
- ctx (nested intros: the outer transition function is called before the nested slides apply their starting styles, which are applied by the end of the flush): slide-nested-measure (runtime-browser/transition-nested-measure, #18421)

### lib.transition.slide.warning / .warning-once
- pos (inline, table, contents; dev): slide-warning
- neg (block, flex do not warn): slide-warning
- mode (prod: no warning): slide-warning-prod; (dev, through a directive, client and hydrate): slide-warning-directive
- neg (no warning on the initial render, which plays no intro; one warning when the outro runs): slide-warning-directive (checks `warnings` before and after the click)
- alg (once per microtask checkpoint, again after it): slide-warning

### lib.transition.scale.config / lib.transition.scale.css
- pos: scale-defaults, scale-css
- edge (`start: 1`, `opacity: 1`, endpoints): transition-opacity-edge
- ctx (key block: old element out, new element in, at the same time): scale-directive-key

### lib.transition.draw.config / .length / .duration / .css
- pos: draw-defaults, draw-length, draw-duration, draw-css
- alg (duration: neither, speed, function, number over speed, function over speed): draw-defaults, draw-duration
- alg (linecap butt vs round/square, integer part of stroke width): draw-length
- edge (length 0 with speed, duration 0, `delay`/`easing` pass-through): draw-params
- ctx (in: directive on an SVG path): draw-directive

### lib.transition.crossfade.pair / .counterpart / .css / .params / .fallback / .no-fallback
- pos: crossfade-pair, crossfade-counterpart, crossfade-params, crossfade-fallback, crossfade-no-fallback
- edge (keys compared with SameValueZero: NaN, ±0, object identity, string vs number): crossfade-key-samevaluezero
- alg (entry consumed by a counterpart; own entry removed on fallback): crossfade-counterpart, crossfade-fallback
- alg (layout not read by send/receive): crossfade-pair, crossfade-fallback
- alg (crossfade step 2: own enumerable properties of the argument only, an inherited `delay` ignored, an inherited `fallback` used; CrossfadeConfiguration step 1: inherited enumerable properties of the send/receive parameters included): crossfade-params-inherited
- alg (MakeCrossfadeTransition step 1.c.iii: a falsy fallback that is given, `null`, `false`, `0`, `''`, is returned unchanged): crossfade-fallback-falsy
- n/a: `this` of fallback, crossfade without argument (impl-defined)

### lib.transition.directive / lib.transition.crossfade.directive
- pos: fade-directive, crossfade-directive
- ctx (if, each, key block, svg, legacy mode): fade-directive, fly-directive-each, scale-directive-key, draw-directive, fade-directive-legacy, slide-directive, blur-directive
- ctx (crossfade between two keyed each blocks): crossfade-each-lists
- dyn (fallback for an element without counterpart): crossfade-directive
- alg (direction of the run: every directive test samples a quarter of the way, t = 0.25 for an intro and t = 0.75 for an outro, where css(t, u) differs from css(u, t), with linear easing and a duration of 120 ms so that the sample is exact for any number of keyframes and lies on a keyframe of the reference): fade-directive, fade-directive-legacy, fly-directive-each, slide-directive, scale-directive-key, blur-directive, draw-directive, crossfade-each-lists
- alg (crossfade magnitudes through the directive: translate(u * dx, u * dy) for both sides, dx of opposite signs, scale 1, opacity t * o): crossfade-each-lists
- mode: all component tests run in client, server and hydrate (the server mode checks the initial HTML only: transitions do not run on the server, 13-transitions)

## 03 svelte/animate

### lib.animate.exports
- pos: flip-config

### lib.animate.flip.config / .translate / .scale / .zoom / .duration / .css
- pos: flip-config, flip-translate, flip-scale, flip-zoom, flip-duration, flip-css
- alg (EffectiveZoom: currentCSSZoom branch and computed-zoom branch): flip-zoom
- alg (duration function vs number): flip-duration
- edge (zero distance: duration 0, identity css; pure size change): flip-zero-distance
- edge (base transform kept): flip-css
- edge (`delay`, `duration` and `easing` given as `null` are used as given, not replaced by the defaults): flip-params-null

### lib.animate.flip.directive
- pos (runes, reversed keyed each, moved items translated and scaled (size change), sampled a quarter of the way so that a reversed animation fails, unmoved item not animated, styles removed at the end): flip-directive (stubbed layout)
- mode (legacy, default duration Math.sqrt(d) * 120 checked by the transform being present at 758 ms and gone at 760 ms, default easing cubicOut checked only by bounds at 100 ms (between the linear and the cubicOut value: any piecewise-linear interpolation of the concave cubicOut lies there, whatever the implementation-defined number of keyframes; the exact easing is covered by flip-config), moved items translated in both directions, not scaled, unmoved item not animated, styles removed at the end, bindings kept): flip-legacy-reorder (runtime-legacy/animation-flip; stubbed layout)
- dyn (removal of the last item, without an outro: removed at once; the other items keep their rectangles, so they get no transform after the update and after a frame): flip-legacy-remove (runtime-legacy/animation-flip-2; stubbed layout)
- edge (an animated item with its own inline transform: while running, the transform is the item's transform followed by the translation and scale, through the directive): flip-directive-base-transform
- n/a: the own inline transform kept at the end: the harness animation polyfill removes every property it applied at the end, including inline values that existed before (tests/harness/dom.js #clear_styles), so the end state cannot be checked

## 04 svelte/motion

### lib.motion.exports
- pos, mode (client and server): motion-exports

### lib.motion.unsafe-mutation
- pos (throws, Spring and Tween): motion-unsafe-mutation-spring, motion-unsafe-mutation-tween
- neg (object created in the derived does not throw): motion-unsafe-mutation-inner, motion-unsafe-mutation-inner-dev
- mode (prod: client, hydrate; dev): motion-unsafe-mutation-dev-spring, motion-unsafe-mutation-dev-tween (runtime-runes/side-effect-derived-spring, -tween)
- mode (server): the requirement is for the client; the server behavior is lib.motion.unsafe-mutation.server (a derived read during server rendering is evaluated once, derived.server, and its writes are not checked); legacy: n/a (the requirement is for runes mode; outside a component context it is impl-defined)

### lib.motion.unsafe-mutation.accessors
- pos (each accessor, prod): motion-unsafe-mutation-accessor-spring-target, -stiffness, -damping, -precision, motion-unsafe-mutation-accessor-tween-target
- mode (dev): motion-unsafe-mutation-accessor-dev-spring (`target` of Spring), motion-unsafe-mutation-accessor-dev-tween (`target` of Tween); the `stiffness`, `damping` and `precision` setters are covered in prod only (the requirement does not depend on the mode, and dev adds no behavior for them)
- mode (server, legacy): as for lib.motion.unsafe-mutation

### lib.motion.unsafe-mutation.server
- pos (Spring `set` with `instant`, `stiffness`, `damping`, `precision` setters; Tween `set` and `target` setter with duration 0; objects created outside the derived; no error and the values are rendered): motion-unsafe-mutation-server
- mode: server only (the requirement is about server rendering); dev: n/a (server rendering is the same in dev, and the test kind renders in prod)

### lib.motion.reduced.instance / .current / .reactive / .server
- pos: reduced-motion-instance, reduced-motion-current, reduced-motion-reactive
- ctx, mode (template, runes mode, client, server, hydrate): reduced-motion-template; (unmarked legacy mode): reduced-motion-template-legacy
- neg (server value is false even when the host media query matches): reduced-motion-instance (`testServer` sets the stub to match), reduced-motion-server-query-matches (server rendering with the stub set to match)
- dyn (true, then back to false): reduced-motion-reactive, reduced-motion-template

## 05 Spring

### lib.motion.spring.defaults / .options
- pos: spring-defaults, spring-options
- edge (clamping, negative precision, non-Number options ignored): spring-options
- edge (stiffness 0, damping 0): spring-zero-stiffness
- neg (call without new throws TypeError): spring-defaults
- mode (server): spring-defaults, spring-options

### lib.motion.spring.accessors / .current-readonly / .target-setter
- pos: spring-accessors, spring-current-readonly, spring-target-setter
- ctx (bind:value to spring.target, runes mode): motion-bind-target; (unmarked legacy mode): motion-bind-target-legacy

### lib.motion.spring.reactive
- pos (effect): spring-reactive
- ctx, mode (template reading a Spring created with `new`, runes mode, client/server/hydrate): spring-template; (Spring.of, runes mode): spring-of-component; (unmarked legacy mode): motion-legacy-template
- mode (marked legacy, e.g. `runes: false`): n/a: the requirement is qualified to runes mode and unmarked legacy components; in a marked legacy component a member expression such as `spring.current` has static dependencies (Annex B, sec-legacy-template-expressions), so the template is not updated in each frame; that is a property of legacy template expressions, not of Spring

### lib.motion.spring.set-options / .set-target / .instant / .undefined-current
- pos: spring-option-isolation, spring-step, spring-instant, spring-undefined-current
- neg (hard, soft, null options, stiffness = damping = 1 are not instant): spring-option-isolation
- n/a: current `null` (impl-defined)

### lib.motion.spring.step / .dt-clamp / .dt-zero / .settle / .continue / .live-params / .compound / .date / .invalid-type
- pos: spring-step, spring-step-options, spring-dt-clamp, spring-dt-zero, spring-settle, spring-continue, spring-live-params, spring-compound, spring-date, spring-invalid-type
- alg (settle on a zero-length frame): spring-dt-zero
- edge (set to the current value): spring-set-same
- neg (string, boolean, function values throw): spring-invalid-type; near miss (a component that the target does not have): spring-dropped-component-type (EF)
- edge (shape mismatch between current and target): spring-target-shape (EF); n/a: a target of another kind (impl-defined)

### lib.motion.spring.promise / .promise-reject
- pos: spring-promise, spring-promise-reject, spring-set-same

### lib.motion.spring.momentum / .momentum-persist
- pos: spring-momentum, spring-momentum-persist

### lib.motion.spring.of / .of-options
- pos: spring-of
- ctx, mode (component script, client/server/hydrate): spring-of-component
- dyn (no update after the effect is destroyed): spring-of
- n/a: no active effect, number of calls of fn (impl-defined)

## 06 Tween

### lib.motion.tween.defaults / .options-merge / .set-target / .frames / .end
- pos: tween-defaults, tween-options-merge, tween-frames, tween-end
- alg (exactly at start + duration vs after it): tween-end, tween-frames
- ctx, mode (template reading a Tween created with `new`, runes mode, client/server/hydrate): tween-template; (unmarked legacy mode): motion-legacy-template; marked legacy: n/a (as for lib.motion.spring.reactive)

### lib.motion.tween.duration-zero
- pos: tween-duration-zero
- edge (with a delay; tweened store with duration 0 defaults; duration function is not 0): tween-duration-zero-delay
- edge (undefined current): tween-undefined-initial
- alg (stops movements waiting for their delay): tween-duration-zero-all (expected failure of the reference)

### lib.motion.tween.duration-fn / .delay / .supersede / .interpolate-option
- pos: tween-duration-fn, tween-delay, tween-supersede, tween-interpolate-option
- alg (stops all earlier movements): tween-supersede-all (expected failure of the reference)

### lib.motion.tween.current-readonly / .target-setter / .reactive
- pos: spring-current-readonly, tween-target-setter, tween-reactive
- ctx (bind:value to tween.target; template): motion-bind-target (runes), motion-bind-target-legacy (unmarked legacy), tween-template (runes)

### lib.motion.tween.of
- pos: tween-of; ctx, mode (component, all modes): tween-of-component

### lib.motion.interpolate.number / .same / .date / .array / .object / .snap / .type-mismatch / .null
- pos: interpolate-number, interpolate-same, interpolate-date, interpolate-array, interpolate-object, interpolate-snap
- neg: interpolate-type-mismatch, interpolate-null, tween-undefined-initial
- edge (NaN first value, nested values, inherited keys ignored, keys of the second object; precedence of `.same` for NaN, equal infinities and null): interpolate-same, interpolate-same-precedence, interpolate-array, interpolate-object
- ctx (tweened store of booleans, tests/motion "updates non-numeric values immediately"): legacy-tweened-snap

## 07 spring and tweened stores

### lib.motion.legacy.spring.*
- store, params: legacy-spring-store; step: legacy-spring-step; immediate (undefined, null, hard, stiffness = damping = 1, values above 1, near miss 0.99): legacy-spring-immediate (tests/motion "handles initially undefined values"); soft: legacy-spring-soft, legacy-spring-soft-immediate (not read by an immediate set); update: legacy-spring-update; promise: legacy-spring-promise; set-options: spring-option-isolation
- ctx, mode (legacy component, `$x` subscription, set during initialization, all modes): legacy-spring-component (runtime-legacy/spring)
- n/a: set after an immediate set while moving (impl-defined)

### lib.motion.legacy.tweened.*
- store: legacy-tweened-store; frames: legacy-tweened-frames, legacy-tweened-snap; immediate: legacy-tweened-store, legacy-tweened-duration-zero, legacy-tweened-duration-zero-nullish (a null value: earlier movements go on), tween-duration-zero-delay, legacy-tweened-update-nullish (tests/motion "sets immediately when duration is 0", "updates correctly when initialized with a null-ish value"); update: legacy-tweened-update, legacy-tweened-update-nullish; promise: legacy-tweened-promise
- alg (all earlier movements stopped): legacy-tweened-supersede-all, legacy-tweened-duration-zero-all (expected failures of the reference)
- ctx, mode (`$t` in a runes component, `runes: true`, all modes): legacy-tweened-component; (`$t` in a legacy component, `runes: false`, all modes): legacy-tweened-component-legacy

## 08 svelte/events

### lib.events.exports
- pos, mode: events-exports

### lib.events.on.listener / .remove / .options / .capture
- pos: events-on-listener, events-on-remove, events-on-options, events-on-capture
- edge (element, window, document, plain EventTarget): events-on-listener
- edge (remove twice; capture listener removed): events-on-remove
- ctx, dyn (effect teardown removes and re-adds a window listener; unmount): events-on-effect-cleanup

### lib.events.on.order / .stop / .untracked
- pos: events-on-order, events-on-stop, events-on-untracked
- edge (a native listener of the ancestor stopped propagation first): events-on-stop-after-native-stop
- ctx (several listeners on one node, stopImmediatePropagation, nested mount roots): 12-events/delegate-same-node, 12-events/delegate-stop-managed-variants, 12-events/delegate-stop-managed-nested-root (runtime-runes/event-on, event-on-2, event-on-stop-propagation, event-on-nested-root are ported there)
- ctx (pointer, touch and wheel listeners added later): 12-events/managed-pointer-removed-before-added, 12-events/managed-pointer-unmount-before-added (runtime-runes/event-cleanup-before-attachment)

## 09 svelte/attachments

### lib.attachments.exports / lib.attachments.key.symbol
- pos, mode: attachments-exports

### lib.attachments.key.spread
- pos (no attribute, applied and cleaned up): attachments-key-spread
- ctx (component spread, key replaced by a new key, non-callable value): 14-element-directives/attach-key-component-spread, attach-key-update, attach-key-not-callable, attach-key (runtime-runes/attachment-spread, attachment-component-spread are ported there)

### lib.attachments.from-action.*
- call: attachments-from-action-call; untracked: attachments-from-action-no-update, attachments-from-action-update; update: attachments-from-action-update; no-update: attachments-from-action-no-update; destroy: attachments-from-action-destroy; not-method: attachments-from-action-destroy, attachments-from-action-update-not-method; result (undefined, null, empty object, falsy members): attachments-from-action-result
- ctx (compared with use:, same create/update/destroy points): attachments-from-action-vs-use (runtime-runes/attachment-from-action; the relative order of the two updates in one flush is not checked: impl-defined, Annex E)
- ctx, dyn (keyed each: per-item update, removal, insertion): attachments-from-action-each
- ctx, dyn (svelte:element tag change): attachments-from-action-svelte-element
- mode: component tests run in client, server and hydrate
- n/a: update with the same value, number of calls of fn, `this` (impl-defined)

## Svelte samples reviewed

- tests/motion/test.ts: all cases ported (legacy-spring-immediate, legacy-tweened-store, legacy-tweened-duration-zero, legacy-tweened-update-nullish, legacy-tweened-snap, tween-duration-zero, interpolate-snap, tween-undefined-initial).
- runtime-legacy: spring (legacy-spring-component), animation-flip (flip-legacy-reorder), animation-flip-2 (flip-legacy-remove).
- runtime-runes: side-effect-derived-spring, side-effect-derived-tween (motion-unsafe-mutation-dev-spring, -dev-tween, motion-unsafe-mutation-inner-dev), attachment-from-action (attachments-from-action-vs-use); attachment-spread, attachment-component-spread, event-on*, event-cleanup-before-attachment: ported by 12-events and 14-element-directives (see above).
- runtime-browser/transition-slide-hidden-parent: slide-unresolved (same behavior; jsdom reports `auto` directly).
- runtime-browser/transition-nested-measure (#18421, fixed by #18647 in 5.59.2): slide-nested-measure. jsdom has no layout, so the outer element uses a transition function that records the inline styles of the nested elements when it is called (they must not have the starting styles of the nested `slide` intros yet) and then returns `slide`. The underlying rule is RunTransition step 6.a (transition.run.intro-initial-state, 13-transitions), whose FACETS.md still marks this sample n/a.
- Samples that only use a built-in transition as a vehicle for directive behavior (transition-*, if-transition-*, dynamic-*-transition, async-transition-*, mount-intro-transition, animate-no-transition-events, ...): 13-transitions.
- custom-renderers samples: 22-custom-renderers. print samples and tests/types: n/a (printer and type tests, no runtime behavior).
