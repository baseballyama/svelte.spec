# Facet checklist: 19-custom-elements

Facets: (1) basic positive case, (2) boundary values and edge inputs, (3) negative and error paths, (4) modes (client / server / hydrate, dev / prod, runes / legacy, experimental.async), (5) interactions with other constructs, (6) dynamic updates, (7) algorithm branches.

Mode conventions used below:

- **host-only**: the requirement is about the custom element class, which exists only on the client (clause sec-custom-element-server). Server mode is n/a. Hydrate mode runs on the client: when a parent template renders the host, the server output contains the host tag with serialized attributes, the element is upgraded (attributeChangedCallback stores those strings), and hydration then assigns the properties before the instance is created. Tests in which a parent template renders the host therefore run in client and hydrate modes (data-svelte-element, lifecycle-no-context, lifecycle-in-template-if, lifecycle-in-template-each, reflect-in-parent-template, prop-set-sync-during-parent-flush, slot-host-in-parent-template, data-setter-names-branches). Tests that create the host with `document.createElement` have no server output, so hydrate is n/a for them.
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
- (1) shadow object literal using a module-script constant and an instance-script import: compile-config-scope-shadow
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
- (5) accessor called from a parent `$effect`, which reads the shadow root of the host on the next line: the content is already updated, both inside `flushSync()` and in a microtask flush (an accessor that only scheduled the update would log stale content): accessor-sync-parent-effect. Through a template attribute during `flushSync()`: prop-set-sync-during-parent-flush (covers ce.data.svelte-element; the outer flush would apply the host update anyway). The rest of the parent update (an each block) is delayed by the reference until a later microtask flush, so it is stale after each explicit `flushSync()` but not lost: parent-flush-each-after-host-accessor, which cites batch.flushsync.applies and batch.flushsync.nested and fails against the reference (attribution to the dropped-batch item of Annex F, owned by 07-reactivity, is inferred, not traced)

### ce.compile.accessor-fallback
- (1) compile-accessors; (4) dev: compile-accessors-dev; legacy: n/a (see accessor-legacy-undefined)

### ce.compile.accessor-legacy-undefined
- (1) through mount: compile-accessors-legacy; through a host: legacy-props

### ce.compile.css-injected
- (1) shadow root: css-shadow-root; `css: "external"` ignored, child shown later so that the injection is observed against a baseline, client and hydrate: compile-css-injected
- Head style counts are always compared with a baseline taken at the start of the test, because whether the compiler also returns the CSS (which the harness adds to the head) is implementation-defined (Annex E of 17-styling)
- (2) CSS escape (`content: "\ff"`) keeps its meaning after injection: css-escaped
- (2) once per root (two shadow roots, two hosts without shadow root sharing the head): css-once-per-root
- (5) child component styles: css-child-component; child created after mount in an each block: css-child-deferred; child custom element component: lifecycle-nested-components; closed shadow root: class-shadow-init-object; no shadow root: class-shadow-none; host without shadow root inside the shadow root of another host (root node of the anchor): css-no-shadow-in-shadow-root
- (4) server: see ce.server.no-css
- style rules checked with getComputedStyle, never on the style text (Annex E of 17-styling)

### ce.compile.css-before-effects
- (1) `$effect` and `onMount` see the style element in the shadow root and its rules apply: css-before-first-effects
- (2) no shadow root (style in the head): css-before-first-effects (Light); the logs are compared per host, since the order between separate roots is not part of the requirement
- (4) legacy `onMount`: css-before-first-effects-legacy; server/hydrate: n/a (host-only)
- (7) `$effect.pre`: n/a, not required (the requirement names the first effects of the instance, which pre effects precede)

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
- (1) prop-get; (6) after internal change: prop-set-sync-after-internal-change; after destruction (stored value, not the internal one): prop-get-after-destroy; value stored by reflection after destruction: lifecycle-reconnect-reflected; renamed: prop-renamed; name of an HTMLElement property (`title`): prop-html-element-name
- (5) prop assigned in onMount: lifecycle-onmount-props; bound export of a child: lifecycle-nested-components

### ce.prop.set-before
- (1) prop-set-before-connect; (2) object identity: prop-set-object-identity; (5) through an extend method: class-extend-method-before-connect

### ce.prop.set-sync
- (1) prop-set-sync; (4) legacy: legacy-props, prop-set-sync-after-internal-change; dev: lifecycle-dev
- (5) action update: lifecycle-action; parent template, microtask flush: reflect-in-parent-template; prop named like an HTMLElement property (`title`, no attribute set): prop-html-element-name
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
- (7) step 4, several connections (and a move) before the creating microtask runs create one instance: lifecycle-connect-repeated
- (5) host created by an `{#if}` of a parent template: lifecycle-in-template-if

### ce.lifecycle.not-connected
- (3) lifecycle-not-connected

### ce.lifecycle.attributes
- (1) lifecycle-initial-attributes; (4) legacy `$$props`: lifecycle-props-object-legacy; dev: lifecycle-dev; async: lifecycle-async-instance
- (2) valueless attribute: lifecycle-onmount-props
- (7) attribute then property: lifecycle-initial-attributes; property then attribute: attr-change-before-property-then-attribute; attribute plus pre-upgrade own property: lifecycle-upgrade-attribute-wins; step 8 maps an attribute that is not observed (the own name of a prop with a configured attribute) and converts it, and skips it when the configured attribute already stored a value: attr-name-configured-own-name-initial

### ce.lifecycle.unknown-attributes
- (1) runes rest: lifecycle-unknown-attributes; (4) legacy: legacy-rest-props, lifecycle-props-object-legacy

### ce.lifecycle.upgrade
- (1) lifecycle-upgrade-own-property; (4) legacy, class defined by user code: lifecycle-upgrade-legacy
- (2) typed props (Boolean, Number): no conversion of the stored value: lifecycle-upgrade-typed
- (7) step 9 skipped because an observed attribute already stored a value, so the attribute gives the initial value: lifecycle-upgrade-attribute-wins (the own property left in place in that case is not tested: open question, see the NOTE after step 9)

### ce.lifecycle.target
- (1) shadow root: class-shadow-default, class-shadow-open-string; element itself, after the children: class-shadow-none, slot-no-shadow-legacy; no tag: class-shadow-none-no-tag
- (5) `bind:this` sees the shadow root as parent: lifecycle-destroy-onmount-cleanup

### ce.lifecycle.no-context
- (1) lifecycle-no-context (client, hydrate); (5) context set inside the hosted instance still reaches its children: lifecycle-nested-components

### ce.lifecycle.no-flush
- (1) lifecycle-no-flush; (5) onMount: lifecycle-onmount-props; action: lifecycle-action; `$effect` dispatching on `$host()`: lifecycle-effect-dispatch; (4) dev: lifecycle-dev

### ce.lifecycle.reserved
- (1) runes: lifecycle-reserved-runes; (4) legacy: legacy-rest-props, lifecycle-props-object-legacy; legacy with a default-slot child (`children` not in `$$props` or `$$restProps`): legacy-default-slot-props, slot-children-legacy

### ce.lifecycle.no-intro
- (1)(7) local, global, and later content: lifecycle-no-intro

### ce.lifecycle.creation-error
- (3) uncaught error, no instance, retry on reconnection: lifecycle-creation-error

### ce.lifecycle.host
- (1) lifecycle-host; (5) events: event-host-dispatch, lifecycle-effect-dispatch; expando: event-slotted-click

### ce.lifecycle.destroy
- (1) lifecycle-destroy; (2) `shadow: "none"`, light-DOM children kept: lifecycle-destroy-no-shadow; (5) onMount cleanup: lifecycle-destroy-onmount-cleanup; action destroy: lifecycle-action; removed by `{#if}`: lifecycle-in-template-if; removed by a keyed each: lifecycle-in-template-each; (4) dev: lifecycle-dev

### ce.lifecycle.move
- (1) lifecycle-move; (2) moved before the instance exists: lifecycle-connect-repeated; (5) moved by a keyed each block: lifecycle-in-template-each

### ce.lifecycle.reconnect
- (1) lifecycle-reconnect; (2) `shadow: "none"`, one new instance after the light-DOM children: lifecycle-destroy-no-shadow; (6) stored attribute set while disconnected: attr-change-after-destroy; stored value versus internal state: prop-get-after-destroy; value of a reflected prop changed by the instance is stored and passed on: lifecycle-reconnect-reflected

## Attributes and reflection (04-attributes)

### ce.attr.name-default
- (1) attr-name-default; (2) unicode: attr-name-unicode-lowercase; camelCase in markup: attr-camel-case; quoted name with `-`: attr-rest-and-quoted-names

### ce.attr.name-configured
- (1)(3) own name not observed: attr-name-configured; own name still used at creation (step 8 of connectedCallback), and later changes ignored: attr-name-configured-own-name-initial; (5) rest-only prop: attr-rest-and-quoted-names; legacy: attr-camel-case
- uppercase configured attribute: n/a, implementation-defined (Annex E)

### ce.attr.change
- (1) attr-change-deferred; (2) removal gives null: attr-change-deferred, attr-change-legacy; (4) legacy with reactive statement: attr-change-legacy; dev: lifecycle-dev; async: lifecycle-async-instance

### ce.attr.change-same / ce.prop.record
- (1) local assignment, then an attribute equal to the record: attr-same-as-record-after-assignment; (2) NaN: attr-same-as-record-after-assignment, attr-same-as-record-bindable; bindable prop with and without a property in the record: attr-same-as-record-bindable; (4) legacy: attr-same-as-record-legacy

### ce.attr.change-before
- (1) lifecycle-initial-attributes; (7) later write wins, property then attribute: attr-change-before-property-then-attribute; attribute stored at upgrade beats an own property: lifecycle-upgrade-attribute-wins; (6) between two instances: attr-change-after-destroy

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

### ce.reflect.same-value
- Boolean "false" over true, Number "007" over 7, a second non-numeric String over NaN (SafeEquals): reflect-same-value-not-rewritten
- after an assignment by the component: attr-same-as-record-after-assignment, attr-same-as-record-bindable, attr-same-as-record-legacy

### ce.reflect.attribute-name
- (1) reflect-attribute-name; (2) `aria-*` configured name: reflect-boolean-configured-attribute; camelCase name: attr-camel-case

### ce.reflect.remove
- (1) reflect-remove; (2) Number null, untyped null, Array null: reflect-number-edge, reflect-json-remove

### ce.reflect.boolean
- (1) reflect-boolean; (5) inferred type in a nested host: reflect-nested-hosts; configured attribute: reflect-boolean-configured-attribute
- (2) non-Boolean values assigned by the instance: 0, empty String, NaN give a present attribute, null and undefined remove it: reflect-boolean-falsy-non-boolean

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
- (1) slot-native; (5) slot in an each block: slot-in-each; slot in `{#if $$slots.x}`: slot-slots-object-conditional; slotted content clicked: event-slotted-click; host in a parent template: slot-host-in-parent-template (client, hydrate)
- (6) children added after creation are assigned: slot-assigned-later

### ce.slot.fallback
- (1) slot-fallback; (6) slot-assigned-later, slot-host-in-parent-template

### ce.slot.children
- (1) slot-children; (2) comment child: slot-children-comment; empty `slot` attribute and whitespace-only text: slot-default-boundaries; falsy stored `children`: slot-children-falsy; (7) truthy stored `children` kept (step 7a): slot-children-truthy; (6) reconnection: slot-children-reconnect
- (4) legacy: a declared `export let children` receives the snippet, `$$props` does not contain it: slot-children-legacy

### ce.slot.slots-object
- (1) slot-slots-object, legacy-default-slot-props; (2) empty `slot` attribute, whitespace-only text, named child plus whitespace, no child: slot-default-boundaries-legacy; (5) read in the instance script and used in `{#if}`: slot-slots-object-conditional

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
- (7) SetterNames branches: setter inherited from `HTMLElement.prototype` (`hidden`, `lang`) used on a defined element without its own setter, and `innerText`/`innerHTML` excluded even when the class declares an `innerHTML` setter: data-setter-names-branches (client, hydrate)
- (4) hydrate: data-hydration, data-async; dev: data-dev; experimental.async: data-async; legacy: data-setter-inherited
- (5) svelte:element: data-svelte-element-dynamic; class defined after the element was rendered (a String value, which an element that is not defined would get as an attribute): data-defined-later
- (2) valueless static attribute on a defined Svelte custom element reaches the setter as true: data-svelte-element-valueless

### ce.data.defined-no-setter
- (1) data-defined-no-setter; (2) valueless attribute becomes `"true"`: reflect-nested-hosts; (4) dev: data-dev

### ce.data.undefined-object
- (1) data-undefined-object; (2) array and function: data-undefined-function; (5) `is` element: data-attributes-mixed; (4) dev: data-dev

### ce.data.undefined-primitive
- (1) data-undefined-primitive; (2) function value: data-undefined-function; valueless attribute gives `"true"` (contrast with a defined element, whose inherited `hidden` setter gets true): data-setter-names-branches; undefined removes: data-defined-later; (4) dev: data-dev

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
- (1) data-svelte-element (client, hydrate: upgraded with the server attributes, then the properties are assigned; Boolean checked with `typeof`); (2) valueless attribute gives true: data-svelte-element-valueless; (6) props set on a hosted parent propagate to the nested host: data-svelte-element-valueless; (5) keyed each: lifecycle-in-template-each; nested hosts: reflect-nested-hosts; reflected prop: reflect-in-parent-template; during `flushSync()` (assignment reaches the instance): prop-set-sync-during-parent-flush
- (4) hydrate: data-svelte-element, lifecycle-in-template-if, lifecycle-in-template-each, reflect-in-parent-template, prop-set-sync-during-parent-flush

### ce.data.spread
- (1) data-spread (on an element that is not defined, null and a function give neither an attribute nor an own property); (6) String to null on an element that is not defined removes the attribute and assigns no property: data-spread-null-removes; (2) boolean-attribute names and casing: data-spread-casing; setter through spread: data-attributes-mixed; (4) hydrate, setter throwing inside a boundary: data-hydration-spread-setter-throws

### ce.data.hydration
- (1) data-hydration; (2) setter-only property: data-hydration-setter-only; (4) experimental.async: data-async; dev: data-dev; (3) error inside a boundary: data-hydration-spread-setter-throws

### ce.data.server-spread-case
- (1) data-server-spread-case; (2) boolean-attribute names: data-spread-casing; event handler names in any case: data-server-spread-event-names (case checked on the raw output)

## Server rendering (08-server-rendering)

### ce.server.ordinary
- (1) server-ordinary-same-html; (4) legacy with hydrate: server-legacy-ordinary; dev: server-no-css-dev; (5) slots: slot-regular-instance

### ce.server.no-css
- (1) server-no-css; (3) near miss, ordinary component with `css: "injected"`: server-css-injected-ordinary; (4) dev: server-no-css-dev

## Reference samples

Ported from `packages/svelte/tests` (see each test description): runtime-browser/custom-elements-samples `$$props`, `$$slot`, `$$slot-dynamic-content`, `action`, `camel-case-attribute`, `ce-options-valid` (covered by attr-name-configured), `closed-shadow-dom` (class-shadow-init-object), `custom-class`, `custom-method` (class-exports), `deferred-nested-styles`, `escaped-css` (css-escaped), `host-rune-access-injected-css` (css-before-first-effects), `effect-sequence`, `element-effect-context` (data-untracked), `events`, `events-slotted`, `extend-with-ts` (class-extend-ts), `extended-builtin` (data-is-builtin-spread), `host-rune`, `html` (attr-name-default), `html-slots`, `late-ce-mount`, `nested`, `new-styled` (css-shadow-root), `no-shadow-dom`, `no-tag` (compile-element-without-tag), `no-tag-ce-options`, `oncreate`, `ondestroy`, `propagate-prop-changes`, `props` (data-svelte-element, data-svelte-element-valueless), `props-rune-attributes`, `reflect-attributes`, `reflect-attributes-add-remove`, `set-property-before-mounted`, `shadow-root-init-options`; runtime-runes `custom-element-attributes`, `custom-element-injected-styles` (css-shadow-root), `element-is-attribute`, `hydration-custom-element-error-boundary`, `async-custom-element-attribute`, `attribute-spread-casing`; runtime-legacy `attribute-casing-custom-element`, `attribute-custom-element-inheritance`, `flush-sync-each-block`; hydration `custom-element-with-settable-only-property`; server-side-rendering `attribute-strip-svg-mathml-ce`; runtime-browser `dynamic-element-custom-element`.

Not ported:

- runtime-runes `custom-element-svelte-class`, `svelte-meta-native-slot`: they assert scoping class names or development metadata, implementation-defined (Annex E).
- runtime-runes `custom-element-slot-in-snippet`, runtime-legacy `slot-in-custom-element`, validator `component-slotted-custom-element*`: the `slot` attribute of children of a custom element is specified by Annex B (91-legacy).
- validator `tag-*`, `custom-element-props-identifier*`, `attribute-quoted`: owned by 01-source-text, 06-props and 02-markup.
- runtime-browser `hydration-attribute-custom-elements`, `dynamic-element-hydration-preserves-connection`: hydration of spread attributes and of svelte:element, owned by 18-ssr-hydration and 16-special-elements.
- hydration `element-attribute-primitives`: which attributes hydration rewrites, including a spread with `is` on a customized built-in; owned by 18-ssr-hydration (attribute values by 02-markup). The `is` key of a spread on the client is covered here by data-is-builtin-spread.
- validator `*siblings-combinator-in-custom-element-selects-slot-fallback`: owned by 17-styling. runtime-runes `clsx`, `style-update`, `svelte-element-custom-element-css-hash`: `class` and `style` attributes on custom elements, owned by 02-markup (sec-class-and-style-attributes); the last also asserts scoping class names (Annex E).
