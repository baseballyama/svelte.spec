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
- pos: frame-next-frame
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
- edge (outside [0, 1]): the same tests (`EXTRA`); (NaN, ±Infinity, -0, ±1e6, MIN_VALUE, 1 - EPSILON): easing-nonfinite
- edge (exact endpoints of sine and expo): easing-exact-endpoints
- edge (circ outside [0, 1] gives NaN): easing-circ (`EXTRA`), easing-nonfinite
- mode (server build): every easing test has a `testServer`; dev/prod: mode-independent
- neg: n/a (total functions, no error path)

## 02 svelte/transition

### lib.transition.exports
- pos, mode (client and server): transition-exports

### lib.transition.params-default
- pos (omitted, `undefined` object, `undefined` properties): fade-defaults, blur-defaults, fly-defaults, slide-defaults, scale-defaults, draw-defaults
- edge (`null` is used as given, not replaced by the default): transition-params-null
- edge (third directive argument ignored): fade-defaults
- n/a: `null` parameters object, parameters of other types (impl-defined)

### lib.transition.config-shape
- pos (keys in order, no `tick`): fade-defaults, blur-defaults, fly-defaults, slide-defaults, scale-defaults, draw-defaults

### lib.transition.computed-at-call
- pos (style changed after the call does not change css): fade-css, blur-css, fly-css, scale-css, slide-css-y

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

### lib.transition.slide.warning / .warning-once
- pos (inline, table, contents; dev): slide-warning
- neg (block, flex do not warn): slide-warning
- mode (prod: no warning): slide-warning-prod; (dev, through a directive, client and hydrate): slide-warning-directive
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
- n/a: `this` of fallback, crossfade without argument (impl-defined)

### lib.transition.directive / lib.transition.crossfade.directive
- pos: fade-directive, crossfade-directive
- ctx (if, each, key block, svg, legacy mode): fade-directive, fly-directive-each, scale-directive-key, draw-directive, fade-directive-legacy, slide-directive, blur-directive
- ctx (crossfade between two keyed each blocks): crossfade-each-lists
- dyn (fallback for an element without counterpart): crossfade-directive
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

### lib.animate.flip.directive
- pos (runes, reversed keyed each, moved items translated, unmoved item not animated, styles removed at the end): flip-directive
- mode (legacy, default parameters, bindings kept): flip-legacy-reorder (runtime-legacy/animation-flip), flip-legacy-remove (runtime-legacy/animation-flip-2)
- dyn (removal of an item): flip-legacy-remove

## 04 svelte/motion

### lib.motion.exports
- pos, mode (client and server): motion-exports

### lib.motion.unsafe-mutation
- pos (throws, Spring and Tween): motion-unsafe-mutation-spring, motion-unsafe-mutation-tween
- neg (object created in the derived does not throw): motion-unsafe-mutation-inner, motion-unsafe-mutation-inner-dev
- mode (prod: client, hydrate; dev): motion-unsafe-mutation-dev-spring, motion-unsafe-mutation-dev-tween (runtime-runes/side-effect-derived-spring, -tween)
- mode (server): n/a (deriveds are not re-evaluated by events on the server); legacy: n/a (the requirement is for runes mode; outside a component context it is impl-defined)

### lib.motion.unsafe-mutation.accessors
- pos (each accessor): motion-unsafe-mutation-accessor-spring-target, -stiffness, -damping, -precision, motion-unsafe-mutation-accessor-tween-target

### lib.motion.reduced.instance / .current / .reactive / .server
- pos: reduced-motion-instance, reduced-motion-current, reduced-motion-reactive
- ctx, mode (template, client, server, hydrate): reduced-motion-template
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
- ctx (bind:value to spring.target): motion-bind-target

### lib.motion.spring.reactive
- pos (effect): spring-reactive
- ctx, mode (template, client/server/hydrate; legacy template): spring-template, motion-legacy-template, spring-of-component

### lib.motion.spring.set-options / .set-target / .instant / .undefined-current
- pos: spring-option-isolation, spring-step, spring-instant, spring-undefined-current
- neg (hard, soft, null options, stiffness = damping = 1 are not instant): spring-option-isolation
- n/a: current `null` (impl-defined)

### lib.motion.spring.step / .dt-clamp / .dt-zero / .settle / .continue / .live-params / .compound / .date / .invalid-type
- pos: spring-step, spring-step-options, spring-dt-clamp, spring-dt-zero, spring-settle, spring-continue, spring-live-params, spring-compound, spring-date, spring-invalid-type
- alg (settle on a zero-length frame): spring-dt-zero
- edge (set to the current value): spring-set-same
- neg (string, boolean, function values throw): spring-invalid-type
- n/a: shape mismatch between current and target (impl-defined)

### lib.motion.spring.promise / .promise-reject
- pos: spring-promise, spring-promise-reject, spring-set-same

### lib.motion.spring.momentum / .momentum-persist
- pos: spring-momentum, spring-momentum-persist

### lib.motion.spring.of / .of-options
- pos: spring-of
- ctx, mode (component script, client/server/hydrate; destroyed with the component): spring-of-component
- dyn (no update after the effect is destroyed): spring-of
- n/a: no active effect, number of calls of fn (impl-defined)

## 06 Tween

### lib.motion.tween.defaults / .options-merge / .set-target / .frames / .end
- pos: tween-defaults, tween-options-merge, tween-frames, tween-end
- alg (exactly at start + duration vs after it): tween-end, tween-frames
- ctx, mode (template, client/server/hydrate; legacy template): tween-template, motion-legacy-template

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
- ctx (bind:value to tween.target; template): motion-bind-target, tween-template

### lib.motion.tween.of
- pos: tween-of; ctx, mode (component, all modes): tween-of-component

### lib.motion.interpolate.number / .same / .date / .array / .object / .snap / .type-mismatch / .null
- pos: interpolate-number, interpolate-same, interpolate-date, interpolate-array, interpolate-object, interpolate-snap
- neg: interpolate-type-mismatch, interpolate-null, tween-undefined-initial
- edge (NaN first value, nested values, inherited keys ignored, keys of the second object): interpolate-same, interpolate-array, interpolate-object
- ctx (tweened store of booleans, tests/motion "updates non-numeric values immediately"): legacy-tweened-snap

## 07 spring and tweened stores

### lib.motion.legacy.spring.*
- store, params: legacy-spring-store; step: legacy-spring-step; immediate: legacy-spring-immediate (tests/motion "handles initially undefined values"); soft: legacy-spring-soft; update: legacy-spring-update; promise: legacy-spring-promise; set-options: spring-option-isolation
- ctx, mode (legacy component, `$x` subscription, set during initialization, all modes): legacy-spring-component (runtime-legacy/spring)
- n/a: set after an immediate set while moving (impl-defined)

### lib.motion.legacy.tweened.*
- store: legacy-tweened-store; frames: legacy-tweened-frames, legacy-tweened-snap; immediate: legacy-tweened-store, legacy-tweened-duration-zero, tween-duration-zero-delay, legacy-tweened-update-nullish (tests/motion "sets immediately when duration is 0", "updates correctly when initialized with a null-ish value"); update: legacy-tweened-update, legacy-tweened-update-nullish; promise: legacy-tweened-promise
- alg (all earlier movements stopped): legacy-tweened-supersede-all, legacy-tweened-duration-zero-all (expected failures of the reference)
- ctx, mode (`$t` in a runes component, all modes): legacy-tweened-component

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
- ctx (compared with use:, same create/update/destroy points): attachments-from-action-vs-use (runtime-runes/attachment-from-action)
- ctx, dyn (keyed each: per-item update, removal, insertion): attachments-from-action-each
- ctx, dyn (svelte:element tag change): attachments-from-action-svelte-element
- mode: component tests run in client, server and hydrate
- n/a: update with the same value, number of calls of fn, `this` (impl-defined)

## Svelte samples reviewed

- tests/motion/test.ts: all cases ported (legacy-spring-immediate, legacy-tweened-store, legacy-tweened-duration-zero, legacy-tweened-update-nullish, legacy-tweened-snap, tween-duration-zero, interpolate-snap, tween-undefined-initial).
- runtime-legacy: spring (legacy-spring-component), animation-flip (flip-legacy-reorder), animation-flip-2 (flip-legacy-remove).
- runtime-runes: side-effect-derived-spring, side-effect-derived-tween (motion-unsafe-mutation-dev-spring, -dev-tween, motion-unsafe-mutation-inner-dev), attachment-from-action (attachments-from-action-vs-use); attachment-spread, attachment-component-spread, event-on*, event-cleanup-before-attachment: ported by 12-events and 14-element-directives (see above).
- runtime-browser/transition-slide-hidden-parent: slide-unresolved (same behavior; jsdom reports `auto` directly).
- Samples that only use a built-in transition as a vehicle for directive behavior (transition-*, if-transition-*, dynamic-*-transition, async-transition-*, mount-intro-transition, animate-no-transition-events, ...): 13-transitions.
- custom-renderers samples: 22-custom-renderers. print samples and tests/types: n/a (printer and type tests, no runtime behavior).
