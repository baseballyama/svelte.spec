# Facet checklist: 22-custom-renderers

Facets: (1) basic positive case, (2) boundary values and edge inputs, (3) negative and error paths, (4) modes (client / server / hydrate, dev / prod, runes / legacy, experimental.async), (5) interactions with other constructs, (6) dynamic updates, (7) algorithm branches.

Mode conventions used below:

- **renderer-mount**: the test mounts a component with `mount(..., { renderer })` from a module test (`main.svelte.js`), so it runs in client mode only. Server mode is meaningless for custom renderer content, which renders nothing on the server (`renderer.server.renders-nothing`), and hydration is never performed for custom renderer content (`sec-custom-renderer-hydration`). Tests whose root is a DOM component (crossings into a custom renderer from DOM content) run in all three modes, or in client and hydrate when the server output is trivially empty or the error only happens on the client.
- **prod** is the default of the suite; dev variants are listed explicitly. **runes** is the default; legacy variants are listed explicitly. `experimental.async` matters only for `renderer.construct.async` and `renderer.construct.boundary` (pending snippet).
- Compile-error and compile-warning tests compile only for the client (harness rule); the static rules of this chapter do not depend on the mode.

## Selection (01-selection)

### renderer.select.true
- (1) DOM component rendered as without the option: select-true-renders-dom (all modes)
- (3) near miss, constructs rejected in custom renderer components stay accepted: dom-component-allows-* (13 tests)
- (4) all modes: select-true-renders-dom; dev: n/a (compile-time selection)

### renderer.select.string
- (1) option string is the default renderer module: select-string-default (all modes)
- (2) non-relative strings that begin with a dot, absolute paths: option-dot-prefixed-name-accepted, option-absolute-path-accepted; drive-letter path with backslashes (boundary of the backslash rule): option-drive-letter-path-accepted; scoped package: option-scoped-package-accepted; alias path: option-alias-path-accepted
- (3) relative paths rejected: option-relative-path-rejected and the 01-source tests; restrictions apply to such components: error-default-renderer-option

### renderer.select.function
- (1) called with filename, string / null results: select-function (all modes), option-function-returns-null
- (2) relative path returned by the function: option-relative-path-in-function
- (5) attribute overrides the function: select-function, option-function-invalid-overridden-by-attribute

### renderer.select.function-invalid
- (3) each invalid result: option-function-returns-number, option-function-returns-undefined, option-function-returns-true, option-function-returns-false, option-function-returns-object
- (3) near miss, function not called when the attribute is present: option-function-invalid-overridden-by-attribute

### renderer.select.attribute / renderer.select.attribute-null
- (1) string attribute with a function option: select-function; with a string option: select-string-default; with the option true: select-attribute-true
- (1) null attribute: select-string-default, option-function-invalid-overridden-by-attribute
- (3) attribute value syntax errors (01-source requirement `options.element.custom-renderer-value`): attribute-boolean-rejected, attribute-concatenation-rejected, attribute-expression-rejected, attribute-template-literal-rejected, attribute-number-rejected, attribute-true-rejected, attribute-false-rejected, attribute-call-rejected, attribute-undefined-rejected, attribute-object-rejected; accepted string-literal expression: attribute-string-literal-expression
- (3) attribute without the option (`options.element.custom-renderer-disabled`): attribute-without-option, attribute-null-without-option

### renderer.select.resolution / renderer.select.default-export
- (1) relative specifier resolved from the component, default export used: select-module-resolution (all modes)
- (2) bare specifiers: n/a in the harness (a test may import only files in its own directory)

### sec-custom-renderer-mixing-disabled
- n/a: the behavior of components compiled without the feature inside custom renderer content is implementation-defined (Annex E)

## Static semantics (02-static-semantics)

### renderer.restrict.bind-element
- (3) bind: on an element, on svelte:element, bind:this: error-bind-on-element, error-bind-on-svelte-element, error-bind-this-on-element; via the default renderer of the option: error-default-renderer-option
- (3) near miss in DOM components: dom-component-allows-bind-on-element, dom-component-allows-bind-on-svelte-element, dom-component-allows-bind-this-on-element
- (5) bind: on components accepted: allowed-constructs, bind-component-prop

### renderer.restrict.transition / renderer.restrict.animate
- (3) transition:, in:, out:, animate:: error-transition-directive, error-in-directive, error-out-directive, error-animate-directive
- (3) near misses: dom-component-allows-transition-directive, dom-component-allows-in-directive, dom-component-allows-out-directive, dom-component-allows-animate-directive

### renderer.restrict.on-directive
- (3) runes and legacy: error-on-directive, error-on-directive-legacy
- (3) near misses: dom-component-allows-on-directive, dom-component-allows-on-directive-legacy

### renderer.restrict.special-elements
- (3) each element: error-svelte-head, error-svelte-window, error-svelte-document, error-svelte-body
- (3) near misses: dom-component-allows-svelte-head, -svelte-window, -svelte-document, -svelte-body

### renderer.restrict.css-injected
- (3) `<svelte:options css="injected">`: error-svelte-options-css; near miss in a DOM component: dom-component-allows-svelte-options-css
- (2) the compile option is accepted: css-injected-option-accepted

### html-tag.custom-renderer (10-template-tags requirement, tested here)
- (3) error-html-tag; near miss: dom-component-allows-html-tag

### renderer.restrict.dom-components
- (1) every dom-component-allows-* test; element-placement-ssr-warning-dom-component; css-injected-dom-component (runtime near miss: styles of a DOM component still injected)

### renderer.restrict.allowed
- (1) runes: allowed-constructs; legacy: allowed-legacy-mode
- (6) runtime behavior of each allowed construct: see renderer.construct.*

### renderer.static.no-a11y
- (1) no-a11y-warnings; (3) near miss: a11y-warnings-dom-component

### renderer.static.no-placement
- (1) elements, text and expression tags: no-element-placement-errors, no-text-placement-errors; through a block: no-element-placement-ssr-warning
- (3) near misses: element-placement-error-dom-component, text-placement-error-dom-component, element-placement-ssr-warning-dom-component

### renderer.static.no-self-closing-warning
- (1) no-self-closing-warning; (3) near miss: self-closing-warning-dom-component

### renderer.static.no-attribute-name-warnings
- (1) no-attribute-name-warnings; (3) near miss: attribute-name-warnings-dom-component

### renderer.static.textarea
- (1) textarea-value-and-children; (3) near miss: textarea-value-and-children-dom-component

### renderer.css.scoping-class
- (1) attribute-class-string (scoping class combined with class)

### renderer.css.not-injected
- (1) css: "injected" option: css-not-injected (client, hydrate); custom element: custom-element-style-not-injected (reference bug, see NOTE in the clause)
- (3) near miss, a DOM component compiled with the feature still injects: css-injected-dom-component (counts the style elements the component adds at runtime, so CSS returned to the harness instead of injected fails)
- (4) server: server-renders-nothing-head

## Renderer interface (03-renderer-interface)

### renderer.module.create-renderer
- (1) create-renderer; (4) server stub: api-renderer-module-on-server

### renderer.interface.operations
- (1) renderer-interface-operations (a Proxy that records every property read); (2) renderer without embed or host for content that does not cross: renderer-without-embed-and-host

## Rendering (04-rendering)

### renderer.mount.target / renderer.mount.anchor / renderer.mount.unmount
- (1) mount-appends-to-target, mount-before-anchor, unmount-removes-content
- (2) target with existing nodes: mount-appends-to-target; unmount leaves foreign nodes: unmount-removes-content
- (6) unmount with crossings: unmount-destroys-crossings

### renderer.mount.props-exports
- (1) mount-props-and-exports; through a crossing into a DOM target: mount-custom-component-in-dom-target-updates

### renderer.mount.context
- (1) with the renderer: mount-context-option; (5) into a DOM target across a crossing, setContext in the root: mount-context-option

### renderer.mount.identity
- (1) other renderer: mount-with-other-renderer; DOM component with a renderer: mount-dom-component-with-renderer

### renderer.mount.class-component / class-component-new / class-component-new-dom-target
- (1) create-class-component, class-component-new-renderer-target; (3) called in an effect of a custom renderer component: class-component-inside-custom-effect (EF)
- (3) DOM target with `new`: class-component-dom-target (exception propagates, renderer restored)

### renderer.ce.crossing
- (1) custom-element-crossing; (5) styles: custom-element-style-not-injected

### renderer.construct.components
- (1) nested-components-same-renderer; (5) $props.id in nested instances: props-id

### renderer.tree.elements
- (1) element-names-as-written; (2) DOM-special names: element-names-dom-special, element-noscript (reference bug), svelte-element-input-autofocus (input/autofocus: no DOM focus handling; values implementation-defined, only presence of value checked)
- (5) the name classification that still applies (white space, custom property wrapper): text-whitespace-dom-special-names, component-custom-properties-svg-names

### renderer.tree.template
- (1) template-element-children

### renderer.tree.text / renderer.tree.text-update
- (1) text-matches-dom, text-update-uses-settext; (2) a component whose only content is rendered children text: children-text-only; (6) children-text-only (expression tag in children updates)
- (7) white space branches that depend on element names: removed between children of svg, table, tr, select; kept inside text within svg, inside a non-SVG name within svg, inside other elements: text-whitespace-dom-special-names

### renderer.tree.comments
- (1) preserveComments true: comments-preserved; false: comments-removed

### renderer.tree.markers
- (1) markers-are-comments; children-text-only; crossing markers with a custom host: host-without-node, embed-without-node-custom-host

### renderer.attr.name-case
- (1) attribute-name-case; (2) DOM property names: attribute-dom-names-as-is; defaultValue, defaultChecked, selected, direct and spread: attribute-default-names-as-written (kills the mutant at `operations.js:612`); spread keys: attribute-spread, attribute-spread-skipped-keys

### renderer.attr.value-as-is / renderer.attr.text-value / renderer.attr.boolean
- (1) attribute-values-as-is, attribute-static-and-boolean; (2) function values in a spread: attribute-spread-function-value (fixed upstream after the pinned version); value, checked, selected, defaultValue, defaultChecked: attribute-form-values-direct (expected failure, fixed upstream after the pinned version), attribute-form-values-spread; boolean attribute value '' or true: attribute-static-and-boolean

### renderer.attr.nullish / renderer.attr.update
- (1) attribute-nullish-initial, attribute-nullish-removed; (6) class removed and set again: attribute-class-directive-only; style: attribute-style-directive-updates

### renderer.attr.class
- (1) attribute-class-string (class tokens compared as sets: the formatting of the String is implementation-defined); (2) only class: directives, no class attribute; nullish class combined with a directive: attribute-class-directive-only; (6) toggled on, off, on: attribute-class-directive-only

### renderer.attr.style / renderer.attr.style-static
- (1) attribute-style-string, attribute-style-static-empty; (2) |important, a directive-only element whose declaration disappears: attribute-style-directive-updates; (6) attribute-style-directive-updates (directive removed and added again, base attribute changes)

### renderer.attr.spread
- (1) attribute-spread; (2) skipped keys: attribute-spread-skipped-keys; function values: attribute-spread-function-value; (6) property removed: attribute-spread
- n/a: `__value`, value/checked/selected/defaultValue/defaultChecked/autofocus values (Annex E)

### renderer.attr.custom-properties / renderer.attr.custom-properties-wrapper / renderer.attr.custom-properties-dom-content
- (1) component-custom-properties; (2)(6) nullish and empty values dropped and added again: component-custom-properties-nullish (declarations compared as a set after display: contents, spacing normalized: order and formatting are implementation-defined)
- (7) namespace of the position: HTML positions (non-SVG name inside svg, foreignObject, namespace="svg" with a non-SVG sibling) give svelte-css-wrapper with display: contents; SVG positions (inside svg, top level of SVG names, namespace="svg" alone) checked only for one wrapper element with the custom properties, updated in place (name and display: contents implementation-defined, Annex E): component-custom-properties-svg-names
- (5) DOM component with custom properties inside custom content (wrapper created by the custom renderer, host crossing inside it): component-custom-properties-dom-in-custom; custom renderer component with custom properties in DOM content (DOM wrapper, embed crossing inside it; all modes): component-custom-properties-custom-in-dom
- (3) n/a: no error or warning is defined

### renderer.event.listener / capture / arguments / handler-update / spread / no-remove-on-destroy
- (1) event-attribute-listener, event-attribute-capture, event-handler-arguments, event-handler-update, event-spread, event-not-removed-on-destroy
- renderer.event.arguments, outside any reactive context: handler called synchronously by the renderer inside an $effect (its reads are not dependencies) and inside a $derived (its writes do not throw state_unsafe_mutation): event-handler-outside-reactive-context
- (2) gotpointercapture/lostpointercapture are not capture: event-attribute-capture
- (6) spread handler removed: event-spread; handler replaced: event-handler-update
- n/a: `passive` (Annex E)

### renderer.event.on
- (1) event-on-function (attachment, removal)

### renderer.construct.blocks / keyed-each / svelte-element / bind-component / use-attach / boundary / legacy / async / effects
- (1) blocks, keyed-each-moves-nodes, svelte-element, bind-component-prop, actions-and-attachments, boundary-failed-snippet, legacy-mode-component, await-expressions, effects-and-lifecycle
- (4) dev: dev-snippets-and-boundary; experimental.async: await-expressions, boundary-pending-snippet; legacy: legacy-mode-component, slot-* tests
- (6) svelte:element recreated with its attributes: svelte-element, svelte-element-input-autofocus

## Crossings (05-crossings)

### renderer.cross.when
- (1) nested-components-same-renderer (no crossing for the same renderer); module-snippet-passthrough (a DOM snippet passed through custom content to a DOM component renders in place)

### renderer.cross.embed / renderer.cross.host / renderer.cross.custom-in-custom
- (1) embed-in-dom, host-for-dom-content, custom-in-custom-embed, host-when-guest-has-no-embed
- (7) branch order (embed preferred over host): embed-preferred-over-host
- (1) this value of embed (the guest) and host (the host), with methods rather than arrow functions: cross-this-value (all modes)

### renderer.cross.error
- (3) every pair: cannot-cross-custom-in-dom, cannot-cross-dom-in-custom, cannot-cross-custom-in-custom; handled by a boundary: cannot-cross-in-boundary
- (4) dev: dev-cannot-cross-custom-in-dom

### renderer.cross.connection-error
- (3) from mount: connection-throws-from-mount; in a boundary: embed-throws-in-boundary

### renderer.cross.parent / renderer.cross.node / renderer.cross.container / renderer.cross.per-instance
- (1) embed-in-dom, host-for-dom-content
- (6) node moved by a keyed each: keyed-each-moves-crossings-custom-in-dom, keyed-each-moves-crossings-dom-in-custom; removed and re-inserted at the same position with a new crossing: crossing-reinserted-custom-in-dom, crossing-reinserted-dom-in-custom

### renderer.cross.no-node
- (2) DOM host, absent or null node: embed-without-node, embed-node-null; custom host via host: host-without-node; custom host via embed: embed-without-node-custom-host

### renderer.cross.teardown
- (1) teardown-then-destroy, unmount-destroys-crossings
- (6) removal by a block: crossing-reinserted-*, keyed-each-moves-crossings-*; failed boundary content: boundary-destroys-failed-crossing

### renderer.cross.context / renderer.cross.reactivity
- (1) context-across-crossings (all modes), reactivity-across-crossings (all modes)
- (4) dev: dev-reactivity-across-crossings; (6) crossing-reinserted-* (prop update after re-insertion)

### renderer.cross.boundary
- (1) boundary-across-crossings, boundary-catches-guest-error, boundary-destroys-failed-crossing

### renderer.cross.mount-dom-target / renderer.cross.mount-dom-component
- (1) mount-custom-component-in-dom-target, mount-dom-component-with-renderer; (6) exports update the guest: mount-custom-component-in-dom-target-updates; (3) called while a custom renderer is current: mount-dom-target-inside-custom-effect, mount-custom-in-dom-target-inside-custom-script (EF)

### renderer.cross.dom-container-events
- (1) dom-container-events; (2) container put into the document, handled once: dom-container-events-connected; (5) DOM > custom > DOM snippet: dom-snippet-events-through-custom

### renderer.cross.shared-container / renderer.cross.shared-container-nested
- (1) shared-container-order, shared-container-dom-guest
- (6) insert in the middle, rotate, remove, reverse: shared-container-insert-rotate
- (7) separate host trees, three crossings in each, each tree reordered on its own and both together (only the order within each tree is checked; the relative order of the trees is implementation-defined, so an implementation that sorts globally by tree order also conforms): shared-container-separate-trees; nested containers: shared-container-nested

## Snippets (06-snippets)

### renderer.snippet.owner / renderer.snippet.cross
- (1) snippets-cross-renderers; (4) dev: dev-snippets-and-boundary; (5) children: children-text-only, dom-snippet-events-through-custom; module snippets: module-snippet-passthrough

### renderer.snippet.slots
- (1)(4 legacy) slot-named-dom-into-custom, slot-let-dom-into-custom, slot-named-custom-into-dom, slot-let-custom-into-dom (reference bug)

### renderer.snippet.mismatch / renderer.snippet.raw
- (3) raw snippet, function, local function: snippet-renderer-mismatch, snippet-renderer-mismatch-function, snippet-renderer-mismatch-local; raw snippet as boundary failed: raw-snippet-in-custom-renderer
- (3) near miss, nullish with optional chaining: snippet-renderer-mismatch-function; raw snippet rendered by DOM: raw-snippet-rendered-by-dom
- (4) dev: dev-snippet-renderer-mismatch

## Server (07-server)

### renderer.server.renders-nothing / renderer.server.no-script
- (1) server-renders-nothing, server-renders-nothing-head; every all-modes test checks `ssrHtml`

### renderer.server.hydrate
- (1) hydrate-around-custom-content, hydrate-sole-custom-child (reference bug); (6) branch toggled after hydration: hydrate-custom-in-if-block; crossing-reinserted-custom-in-dom (hydrate mode)

### renderer.server.module-stub
- (1) api-renderer-module-on-server; the `svelte-custom-renderer` condition: n/a (the harness loads client code with the `browser` condition only)

## Svelte samples (packages/svelte/tests/custom-renderers)

Every sample whose observable behavior is specified is covered: the compile-error samples by error-*; `no-html-warnings` by no-a11y-warnings, no-*-placement-*, no-self-closing-warning, no-attribute-name-warnings, textarea-value-and-children; `attribute-casing` by attribute-name-case; `class-directive-toggle-repeatedly` by attribute-class-directive-only; `style-directive` by attribute-style-directive-updates; `component-css-props` by component-custom-properties-nullish; `context-from-render` by mount-context-option; `props-id` by props-id; `single-node` by children-text-only; `svelte-element-autofocus` by svelte-element-input-autofocus (without its value assertions, which are implementation-defined); `default-value-spread` and `special-attributes` by attribute-default-names-as-written (names only: the values are implementation-defined); `customizable-select`, `select-option` and `template` by element-names-dom-special and template-element-children; samples-dom `boundary-error-in-custom-child` by boundary-destroys-failed-crossing, `crossing-anchors-are-comments` by embed-without-node-custom-host, `dom-child-component-removal` by crossing-reinserted-dom-in-custom, `dom-child-delegated-events` by dom-container-events-connected, `dom-snippet-delegated-events` by dom-snippet-events-through-custom, `hydration-interleaved-dom-custom` by hydrate-custom-in-if-block, `keyed-each-*` by keyed-each-moves-crossings-*, `module-snippet-passthrough` by module-snippet-passthrough, `mount-into-dom` by mount-custom-component-in-dom-target-updates, `renderer-to-dom-child*` by crossing-reinserted-custom-in-dom, `shared-container-order*` by shared-container-*, `two-custom-renderers` by custom-in-custom-embed. `options.test.ts`: attribute parsing by the attribute-*-rejected tests (true, false, bare, identifier as attribute-expression-rejected, call, template literal, mixed text as attribute-concatenation-rejected, number, object, undefined) and the 01-source tests options-custom-renderer-*; resolver results by option-function-returns-*, select-function and option-function-returns-null; `false` global option by option-false-rejected; relative paths by option-relative-path-*; accepted global defaults by select-string-default (bare name), option-scoped-package-accepted, option-alias-path-accepted, option-absolute-path-accepted, option-drive-letter-path-accepted, option-dot-prefixed-name-accepted; relative paths from a resolver or the attribute by option-relative-path-in-function and select-module-resolution; css: 'injected' by css-not-injected, css-injected-dom-component and error-svelte-options-css (its assertions on generated code and on the CSS returned by the compiler are not ported: generated code is implementation-defined).
Not ported: `hmr-crossing` (HMR is not part of the specified API), `push-pop-renderer.test.ts` (internal functions; its observable effect is covered by the hydrate tests), `unsupported-operations.test.ts` (calls internal functions of `svelte/internal/client` with a custom renderer current; whether they can be reached is implementation-defined, Annex E), `test-dom.test.ts` and `test.ts` (the test runners of the samples, not tests).
