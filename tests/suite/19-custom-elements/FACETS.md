# Facet checklist: 19-custom-elements

Facets: (1) basic positive case, (2) boundary values and edge inputs, (3) negative and error paths, (4) modes (client / server / hydrate, dev / prod, runes / legacy, experimental.async), (5) interactions with other constructs, (6) dynamic updates, (7) algorithm branches.

Mode conventions used below:

- **host-only**: the requirement is about the custom element class, which exists only on the client (clause sec-custom-element-server). Server mode is n/a; hydrate mode is n/a because a host creates its instance with `mount`-like semantics from `connectedCallback`, never by `hydrate` (the server output of a parent never contains a hosted instance).
- **prod** is the default of the suite; dev variants are listed explicitly.

## Compilation (01-compilation)

### ce.compile.option-alone
- (1) tag string: compile-option-alone-defines
- (2) object form with tag and shadow: compile-option-alone-object
- (3) warning `options_missing_custom_element` emitted: compile-option-alone-warning
- (4) host-only for the define part; runes: compile-option-alone-defines, compile-option-alone-object; legacy: n/a (option resolution does not depend on the mode)
- (5)(6) n/a: static property of the module

### ce.compile.null
- (1) `customElement={null}` with the option false: compile-null-not-custom-element (all modes)
- (3) near miss, `null` with the option true is still a custom element component: compile-null-with-option
- (4) server/hydrate: compile-null-not-custom-element runs all three modes

### ce.compile.boolean-inference
- (1) runes fallback `false`/`true`: compile-boolean-inference
- (2) non-prop instance variable, module-script const, `$state(false)` near miss, rest element: compile-boolean-inference-local
- (4) legacy `export let`: legacy-props, reflect-nested-hosts (reflection of an inferred Boolean)
- (6) attribute added and removed after creation: compile-boolean-inference

### ce.compile.no-inference-unlisted
- (1) runes: compile-no-inference-unlisted
- (2) `"false"`, empty String, removal: compile-no-inference-unlisted-legacy
- (4) legacy: compile-no-inference-unlisted-legacy

### ce.compile.slot-no-deprecation
- (1) no warning in a custom element component: compile-slot-no-deprecation-warning
- (3) warning in an ordinary runes component (near miss): compile-slot-deprecation-warning-ordinary
- (4) legacy: n/a (the warning is runes-only)

### ce.compile.slot-and-render-tag
- (1) accepted: compile-slot-and-render-tag
- (3) error in an ordinary component: compile-slot-and-render-tag-ordinary; error still raised with `$$slots`: compile-slot-and-render-tag-slots-object

### ce.compile.config-scope
- (1) instance-script import used by extend: class-extend-instance-import
- (2) module-script declaration used by extend: compile-config-scope-module
- (3) instance-script binding that is not an import is not in scope: compile-config-scope-instance-binding
- (4) host-only; `lang="ts"` extend: class-extend-ts

### ce.compile.element
- (1) with tag: compile-define-tag; without tag: compile-element-without-tag
- (2) prototype inherits from HTMLElement.prototype: compile-null-with-option; object form: compile-option-alone-object; hmr with a fresh tag: compile-define-hmr-first
- (4) host-only

### ce.compile.no-element
- (1) ordinary component: compile-ordinary-no-element
- (2) `customElement={null}`: compile-null-not-custom-element

### ce.compile.define
- (1) compile-define-tag, compile-option-alone-defines, compile-option-alone-object
- (4) hmr on, tag free: compile-define-hmr-first
- (2) empty tag: n/a, implementation-defined (Annex E)

### ce.compile.define-twice
- (3) NotSupportedError, first definition kept: compile-define-twice

### ce.compile.define-hmr
- (1) already defined, no throw, no element: compile-define-hmr
- (7) not yet defined branch: compile-define-hmr-first

### ce.compile.no-define
- (1) compile-element-without-tag
- (5) user registration after a pre-upgrade property: lifecycle-upgrade-legacy; with `shadow: "none"`: class-shadow-none-no-tag; via the compile option with `customElement={null}`: compile-null-with-option

### ce.compile.accessors
- (1) runes, all three modes: compile-accessors
- (3) near miss, ordinary runes component has none: compile-accessors-ordinary-none
- (4) legacy: compile-accessors-legacy; dev: compile-accessors-dev
- (5) child custom element component instance obtained with `bind:this`: lifecycle-nested-components

### ce.compile.accessor-sync
- (1) compile-accessors; (4) legacy: compile-accessors-legacy; dev: compile-accessors-dev
- (5) accessor called by a parent template during `flushSync()`: prop-set-sync-during-parent-flush (fails against the reference, see report)

### ce.compile.accessor-fallback
- (1) compile-accessors; (4) dev: compile-accessors-dev; legacy: n/a (see accessor-legacy-undefined)

### ce.compile.accessor-legacy-undefined
- (1) through mount: compile-accessors-legacy; through a host: legacy-props

### ce.compile.css-injected
- (1) shadow root: css-shadow-root; `css: "external"` ignored, client and hydrate: compile-css-injected
- (2) once per root (two shadow roots, two hosts without shadow root sharing the head): css-once-per-root
- (5) child component styles: css-child-component; child created after mount in an each block: css-child-deferred; child custom element component: lifecycle-nested-components; closed shadow root: class-shadow-init-object; no shadow root: class-shadow-none
- (4) server: see ce.server.no-css
- n/a: whether the style is present when the first user effect runs is not specified (Annex E)

## The class (02-element-class)

### ce.class.shadow-default
- (1) no `shadow`: class-shadow-default; `shadow: "open"`: class-shadow-open-string
- (2) before connection and before the instance exists: both tests

### ce.class.shadow-none
- (1) class-shadow-none; (5) without tag: class-shadow-none-no-tag; slots: slot-no-shadow-legacy, slot-no-shadow

### ce.class.shadow-init
- (1) closed root still rendered into: class-shadow-init-object
- (2) every ShadowRootInit member passed through unchanged: class-shadow-init-options

### ce.class.observed-attributes
- (1) class-observed-attributes (order: configured first, quoted names, configured attribute)
- (2) empty list: class-observed-attributes-empty; unicode lowercasing: attr-name-unicode-lowercase; renamed prop: prop-renamed
- (4) legacy: legacy-props, class-observed-attributes-empty (exported functions not observed)
- array-index names: n/a, implementation-defined (Annex E)

### ce.class.exports
- (1) getter-only, undefined without instance, aliased: class-exports
- (5) exported function reading `$$slots`: slot-slots-object-conditional

### ce.class.extend
- (1) class-extend; (2) TypeScript syntax: class-extend-ts
- (5) method calling a prop setter before connection: class-extend-method-before-connect; overriding attachShadow: class-shadow-init-options; module-script helper: compile-config-scope-module

### ce.prop.get
- (1) prop-get; (6) after internal change: prop-set-sync-after-internal-change; after destruction (stored value, not the internal one): prop-get-after-destroy; renamed: prop-renamed
- (5) prop assigned in onMount: lifecycle-onmount-props; bound export of a child: lifecycle-nested-components

### ce.prop.set-before
- (1) prop-set-before-connect; (2) object identity: prop-set-object-identity; (5) through an extend method: class-extend-method-before-connect

### ce.prop.set-sync
- (1) prop-set-sync; (4) legacy: legacy-props, prop-set-sync-after-internal-change; dev: lifecycle-dev
- (5) action update: lifecycle-action; parent template, microtask flush: reflect-in-parent-template; parent template, `flushSync()`: prop-set-sync-during-parent-flush
- (6) same value after an internal change: prop-set-sync-after-internal-change

### ce.prop.set-undeclared
- (1) prop-set-undeclared; (4) legacy (`$$props`, `$$restProps`): prop-set-undeclared-legacy

### ce.prop.set-boolean
- (1)(2) truthy String, 0, empty String, null, undefined, false, before connection: prop-set-boolean

### ce.prop.set-no-conversion
- (1) prop-set-no-conversion; (2) object and array identity: prop-set-object-identity; object reflected through setAttribute: reflect-number-edge

### ce.prop.expando
- (1) prop-expando; (5) expando function called from the instance through `$host()`: event-slotted-click

## Lifecycle (03-lifecycle)

### ce.lifecycle.deferred
- (1) lifecycle-deferred-creation; (4) dev: lifecycle-dev; experimental.async with top-level await: lifecycle-async-instance
- (5) host created by an `{#if}` of a parent template: lifecycle-in-template-if

### ce.lifecycle.not-connected
- (3) lifecycle-not-connected

### ce.lifecycle.attributes
- (1) lifecycle-initial-attributes; (4) legacy `$$props`: lifecycle-props-object-legacy; dev: lifecycle-dev; async: lifecycle-async-instance
- (2) valueless attribute: lifecycle-onmount-props

### ce.lifecycle.unknown-attributes
- (1) runes rest: lifecycle-unknown-attributes; (4) legacy: legacy-rest-props, lifecycle-props-object-legacy

### ce.lifecycle.upgrade
- (1) lifecycle-upgrade-own-property; (4) legacy, class defined by user code: lifecycle-upgrade-legacy

### ce.lifecycle.target
- (1) shadow root: class-shadow-default, class-shadow-open-string; element itself, after the children: class-shadow-none, slot-no-shadow-legacy; no tag: class-shadow-none-no-tag
- (5) `bind:this` sees the shadow root as parent: lifecycle-destroy-onmount-cleanup

### ce.lifecycle.no-context
- (1) lifecycle-no-context; (5) context set inside the hosted instance still reaches its children: lifecycle-nested-components

### ce.lifecycle.no-flush
- (1) lifecycle-no-flush; (5) onMount: lifecycle-onmount-props; action: lifecycle-action; `$effect` dispatching on `$host()`: lifecycle-effect-dispatch; (4) dev: lifecycle-dev

### ce.lifecycle.reserved
- (1) runes: lifecycle-reserved-runes; (4) legacy: legacy-rest-props, lifecycle-props-object-legacy

### ce.lifecycle.no-intro
- (1)(7) local, global, and later content: lifecycle-no-intro

### ce.lifecycle.creation-error
- (3) uncaught error, no instance, retry on reconnection: lifecycle-creation-error

### ce.lifecycle.host
- (1) lifecycle-host; (5) events: event-host-dispatch, lifecycle-effect-dispatch; expando: event-slotted-click

### ce.lifecycle.destroy
- (1) lifecycle-destroy; (5) onMount cleanup: lifecycle-destroy-onmount-cleanup; action destroy: lifecycle-action; removed by `{#if}`: lifecycle-in-template-if; removed by a keyed each: lifecycle-in-template-each; (4) dev: lifecycle-dev

### ce.lifecycle.move
- (1) lifecycle-move; (5) moved by a keyed each block: lifecycle-in-template-each

### ce.lifecycle.reconnect
- (1) lifecycle-reconnect; (6) stored attribute set while disconnected: attr-change-after-destroy; stored value versus internal state: prop-get-after-destroy

## Attributes and reflection (04-attributes)

### ce.attr.name-default
- (1) attr-name-default; (2) unicode: attr-name-unicode-lowercase; camelCase in markup: attr-camel-case; quoted name with `-`: attr-rest-and-quoted-names

### ce.attr.name-configured
- (1)(3) own name not observed: attr-name-configured; (5) rest-only prop: attr-rest-and-quoted-names; legacy: attr-camel-case
- uppercase configured attribute: n/a, implementation-defined (Annex E)

### ce.attr.change
- (1) attr-change-deferred; (2) removal gives null: attr-change-deferred, attr-change-legacy; (4) legacy with reactive statement: attr-change-legacy; dev: lifecycle-dev; async: lifecycle-async-instance

### ce.attr.change-before
- (1) lifecycle-initial-attributes; (6) between two instances: attr-change-after-destroy

### ce.attr.unobserved
- (3) lifecycle-unknown-attributes; configured attribute hides the own name: attr-name-configured

### ce.attr.type-string
- (1) attr-type-string; (4) legacy untyped: compile-no-inference-unlisted-legacy

### ce.attr.type-number
- (1) attr-type-number; (2) white space, exponent, hex, -0, Infinity, separators, units: attr-type-number-edge; (5) undeclared listed prop: prop-set-undeclared-legacy

### ce.attr.type-boolean
- (1)(2) `"false"`, empty String, absent, removed: attr-type-boolean; inferred: compile-boolean-inference

### ce.attr.type-json
- (1) attr-type-json; (2) primitives, null, nested, unicode, white space, empty String: attr-type-json-edge
- invalid JSON: n/a, implementation-defined (Annex E)

### ce.reflect.initial
- (1) reflect-initial; (2) null fallback writes nothing: reflect-json-remove; untyped fallback: reflect-number-edge; Boolean false: reflect-boolean-configured-attribute; (4) dev: lifecycle-dev

### ce.reflect.update
- (1) reflect-update; (2) normalized value written back: reflect-attribute-normalized; (5) parent template sets the prop: reflect-in-parent-template, reflect-nested-hosts; (4) legacy: attr-camel-case, reflect-boolean-configured-attribute

### ce.reflect.attribute-name
- (1) reflect-attribute-name; (2) `aria-*` configured name: reflect-boolean-configured-attribute; camelCase name: attr-camel-case

### ce.reflect.remove
- (1) reflect-remove; (2) Number null, untyped null, Array null: reflect-number-edge, reflect-json-remove

### ce.reflect.boolean
- (1) reflect-boolean; (5) inferred type in a nested host: reflect-nested-hosts; configured attribute: reflect-boolean-configured-attribute

### ce.reflect.json
- (1) reflect-json; (2) empty array, nested, unicode and quotes: reflect-json-remove; (4) legacy: attr-camel-case

### ce.reflect.plain
- (1) reflect-update; (2) NaN, -0, object with toString: reflect-number-edge

### ce.reflect.declared-only
- (3) reflect-declared-only; (4) legacy: prop-set-undeclared-legacy

### ce.reflect.no-feedback
- (1) reflect-no-feedback

## Slots (05-slots)

### ce.slot.native
- (1) slot-native; (5) slot in an each block: slot-in-each; slot in `{#if $$slots.x}`: slot-slots-object-conditional; slotted content clicked: event-slotted-click; host in a parent template: slot-host-in-parent-template
- (6) children added after creation are assigned: slot-assigned-later

### ce.slot.fallback
- (1) slot-fallback; (6) slot-assigned-later, slot-host-in-parent-template

### ce.slot.children
- (1) slot-children; (2) comment child: slot-children-comment; falsy stored `children`: slot-children-falsy; (6) reconnection: slot-children-reconnect
- (4) legacy: n/a (`children` is the runes way; legacy uses `$$slots`, see slots-object)

### ce.slot.slots-object
- (1) slot-slots-object; (5) read in the instance script and used in `{#if}`: slot-slots-object-conditional

### ce.slot.no-shadow
- (1) slot-no-shadow; (4) legacy, named slot without children renders fallback in place: slot-no-shadow-legacy

### ce.slot.regular-instance
- (1) all three modes: slot-regular-instance; (4) legacy, server and hydrate: server-legacy-ordinary; (5) child of a hosted instance: lifecycle-nested-components

## Events (06-events)

### ce.event.dispatcher
- (1) event-dispatcher; (4) legacy: event-dispatcher-and-dom; dev: event-dispatcher-dev

### ce.event.dispatcher-not-dom
- (3) event-dispatcher, event-dispatcher-dev

### ce.event.dom-listener
- (1) event-dom-listener; (5) `$host().dispatchEvent`: event-host-dispatch; click from the shadow root: event-dispatcher-and-dom

### ce.event.remove
- (1) event-remove; (5) component and DOM listeners together: event-dispatcher-and-dom; (4) dev: event-dispatcher-dev

### ce.event.registration-per-type
- (3) event-remove-per-type (fails against the reference, Annex F)

### ce.event.remove-before-creation
- (3) event-remove-before-creation (fails against the reference, Annex F)

## Custom elements in templates (07-custom-elements-in-templates)

### ce.data.setter
- (1) data-setter; (2) static text attribute: data-attributes-mixed; inherited setter: data-setter-inherited; setter-only property during hydration: data-hydration-setter-only
- (4) hydrate: data-hydration, data-async; dev: data-dev; experimental.async: data-async; legacy: data-setter-inherited
- (5) svelte:element: data-svelte-element-dynamic; class defined after the element was rendered: data-defined-later

### ce.data.defined-no-setter
- (1) data-defined-no-setter; (2) valueless attribute becomes `"true"`: reflect-nested-hosts; (4) dev: data-dev

### ce.data.undefined-object
- (1) data-undefined-object; (2) array and function: data-undefined-function; (5) `is` element: data-attributes-mixed; (4) dev: data-dev

### ce.data.undefined-primitive
- (1) data-undefined-primitive; (2) function value: data-undefined-function; undefined removes: data-defined-later; (4) dev: data-dev

### ce.data.case
- (1) data-case; (4) legacy, inherited setter: data-setter-inherited

### ce.data.update
- (1) client and hydrate: data-update; (4) dev: data-dev; (5) svelte:element tag change: data-svelte-element-dynamic; definition after first render: data-defined-later

### ce.data.is-attribute
- (1) data-is-attribute; (5) customized built-in with and without spread: data-is-builtin-spread; undefined `is` and defined builtin with setter: data-attributes-mixed

### ce.data.untracked
- (1) data-untracked

### ce.data.event-attribute
- (1)(7) defined element with own and inherited setters: data-event-attribute-defined; undefined element: data-event-attribute-undefined

### ce.data.svelte-element
- (1) data-svelte-element; (5) keyed each: lifecycle-in-template-each; nested hosts: reflect-nested-hosts; reflected prop: reflect-in-parent-template; during `flushSync()`: prop-set-sync-during-parent-flush

### ce.data.spread
- (1) data-spread; (2) boolean-attribute names and casing: data-spread-casing; setter through spread: data-attributes-mixed; (4) hydrate, setter throwing inside a boundary: data-hydration-spread-setter-throws

### ce.data.hydration
- (1) data-hydration; (2) setter-only property: data-hydration-setter-only; (4) experimental.async: data-async; dev: data-dev; (3) error inside a boundary: data-hydration-spread-setter-throws

### ce.data.server-spread-case
- (1) data-server-spread-case; (2) boolean-attribute names: data-spread-casing; event handler names in any case: data-server-spread-event-names

## Server rendering (08-server-rendering)

### ce.server.ordinary
- (1) server-ordinary-same-html; (4) legacy with hydrate: server-legacy-ordinary; dev: server-no-css-dev; (5) slots: slot-regular-instance

### ce.server.no-css
- (1) server-no-css; (3) near miss, ordinary component with `css: "injected"`: server-css-injected-ordinary; (4) dev: server-no-css-dev

## Reference samples

Ported from `packages/svelte/tests` (see each test description): runtime-browser/custom-elements-samples `$$props`, `$$slot`, `$$slot-dynamic-content`, `action`, `camel-case-attribute`, `ce-options-valid` (covered by attr-name-configured), `closed-shadow-dom` (class-shadow-init-object), `custom-class`, `custom-method` (class-exports), `deferred-nested-styles`, `effect-sequence`, `element-effect-context` (data-untracked), `events`, `events-slotted`, `extend-with-ts` (class-extend-ts), `extended-builtin` (data-is-builtin-spread), `host-rune`, `html` (attr-name-default), `html-slots`, `late-ce-mount`, `nested`, `new-styled` (css-shadow-root), `no-shadow-dom`, `no-tag` (compile-element-without-tag), `no-tag-ce-options`, `oncreate`, `ondestroy`, `propagate-prop-changes`, `props` (data-svelte-element), `props-rune-attributes`, `reflect-attributes`, `reflect-attributes-add-remove`, `set-property-before-mounted`, `shadow-root-init-options`; runtime-runes `custom-element-attributes`, `custom-element-injected-styles` (css-shadow-root), `element-is-attribute`, `hydration-custom-element-error-boundary`, `async-custom-element-attribute`, `attribute-spread-casing`; runtime-legacy `attribute-casing-custom-element`, `attribute-custom-element-inheritance`, `flush-sync-each-block`; hydration `custom-element-with-settable-only-property`; server-side-rendering `attribute-strip-svg-mathml-ce`; runtime-browser `dynamic-element-custom-element`.

Not ported:

- `escaped-css`, `host-rune-access-injected-css`, runtime-runes `custom-element-svelte-class`, `svelte-meta-native-slot`: they assert generated CSS text, scoping class names, development metadata or the timing of style injection relative to user effects, all implementation-defined (Annex E).
- runtime-runes `custom-element-slot-in-snippet`, runtime-legacy `slot-in-custom-element`, validator `component-slotted-custom-element*`: the `slot` attribute of children of a custom element is specified by Annex B (91-legacy).
- validator `tag-*`, `custom-element-props-identifier*`, `attribute-quoted`: owned by 01-source-text, 06-props and 02-markup.
- runtime-browser `hydration-attribute-custom-elements`, `dynamic-element-hydration-preserves-connection`: hydration of spread attributes and of svelte:element, owned by 18-ssr-hydration and 16-special-elements.
- validator `*siblings-combinator-in-custom-element-selects-slot-fallback`: owned by 17-styling. runtime-runes `clsx`, `style-update`, `svelte-element-custom-element-css-hash`: `class` and `style` attributes on custom elements, owned by 02-markup (sec-class-and-style-attributes); the last also asserts scoping class names (Annex E).
