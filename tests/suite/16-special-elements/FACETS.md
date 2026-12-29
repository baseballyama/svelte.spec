# Facet checklist: 16-special-elements

For every requirement of `spec/16-special-elements`, the facets that apply to it and the tests that cover them, or `n/a` with the reason. Facet numbers follow the completeness rules: (1) positive case, (2) boundary and edge inputs, (3) negative paths, (4) modes (client, server, hydrate; dev and prod; runes and legacy; async), (5) interactions, (6) dynamic updates, (7) algorithm steps.

Common reasons used below:

- **compile-time**: an early error, a warning or an acceptance rule. It is checked by the compiler independently of the runtime mode, of dev/prod and of runes/legacy mode (the compile kinds compile with `generate: 'client'`); facets (4) and (6) do not apply.
- **client-only**: the behavior needs events, focus, transitions or a later state change, which only the client and hydrate modes exercise.
- Tests whose components use no runes run in legacy mode; tests named `*-legacy` are the explicit legacy facets.

## Syntax and placement (01-syntax.md)

### svelte-head.syntax
- (1) self-closing and with content, end tag with white space: syntax-head-forms, syntax-head-content
- (3) end tag with another case: syntax-head-end-tag-case; end tag of another name: syntax-head-mismatched-end-tag
- (4)(6): n/a (compile-time)

### svelte-element.syntax
- (1) every special element in both forms: syntax-all-forms; the end tag of a special element closes a regular element in it: syntax-element-closes-inner-regular
- (3) not implicitly closed by an ancestor end tag: syntax-element-not-implicitly-closed; unclosed: syntax-unclosed; white space between `/` and `>` (markup.self-closing.space): syntax-self-closing-space
- (4)(6): n/a (compile-time)

### svelte-boundary.syntax-self-closing
- (1) accepted: syntax-all-forms
- (4) renders nothing in client, server and hydrate: boundary-self-closing-runtime

### svelte-element.legacy-syntax
- (1) svelte:component, svelte:self, svelte:fragment: syntax-legacy-elements
- (4) legacy mode: syntax-legacy-elements; runes mode (with the deprecation warnings): syntax-legacy-elements-runes
- (3) n/a: their early errors are Annex B requirements (91-legacy)

### svelte-window.duplicate / svelte-document.duplicate / svelte-body.duplicate / svelte-head.duplicate
- (1) two at the top level: window-duplicate, document-duplicate, body-duplicate, head-duplicate, head-duplicate-top
- (7) the duplicate check comes before the placement check (second element misplaced): window-duplicate-nested, document-duplicate-nested, body-duplicate-nested; nested in the first svelte:head: head-duplicate-nested
- (4)(6): n/a (compile-time)

### svelte-window.placement
- (3) inside a regular element: window-in-element; a component: window-in-component; a block: window-in-block; a snippet: window-in-snippet; svelte:boundary: window-in-boundary; svelte:head: window-in-head; svelte:element: window-in-svelte-element
- (1) the positive case is svelte-window.top-level-ok

### svelte-document.placement
- (3) element: document-in-element; each block: document-in-each; snippet: document-in-snippet; boundary: document-in-boundary; component: document-in-component

### svelte-body.placement
- (3) element: body-in-element; key block: body-in-key; snippet: body-in-snippet; svelte:head: body-in-head; component: body-in-component

### svelte-head.placement
- (3) element: head-in-element; if block: head-in-if; each block: head-in-each; svelte:element: head-in-svelte-element; snippet: head-in-snippet; boundary: head-in-boundary; component: head-in-component

### svelte-window.top-level-ok
- (1) one of each, interleaved with nodes, scripts, style and options: root-only-all-once
- (2) reordered: root-only-reversed-order

### svelte-window.no-content / svelte-document.no-content / svelte-body.no-content
- (2) empty end tag right after the start tag is allowed: window-empty-end-tag, document-empty-end-tag, body-empty-end-tag
- (3) white space: window-whitespace-content, document-whitespace-content, body-whitespace-content; comment: window-comment-content, document-comment-content; text: window-text-content, body-text-content; element: window-element-content, body-content; block: window-block-content; expression tag: document-content

### svelte-window.no-output
- (1) client, server, hydrate for each element: window-event, document-event, body-event
- (2) between text and expression tags at the top level: window-no-output-text

## svelte:window (02-svelte-window.md)

### svelte-window.attributes
- (3) spread: window-spread; non-event name with expression: window-non-event-attribute; static text value: window-static-attribute; no value: window-boolean-attribute; several chunks: window-mixed-attribute
- (4)(6): n/a (compile-time)

### svelte-window.event-attributes-allowed
- (1)(2) expression, quoted expression, shorthand, capture suffix, the name `on`: window-event-forms

### svelte-window.directives-allowed
- (1) bind:, bind:this, use:, attachment, on:: window-directives; on: at runtime in legacy mode: window-on-directive-legacy
- (3) let: is rejected: window-let-directive; invalid binding names are 11-bindings requirements (bind.target.*)

### svelte-window.class-directive-ignored
- (1) accepted on window, document and body: window-class-style-directives
- (6) no effect at runtime on window, document and body (class: and style:), initially and after the directive values change twice: window-class-directive-no-effect

### svelte-window.event
- (1) dispatched on window, and bubbling from body: window-event
- (4) legacy on: directive: window-on-directive-legacy; all three modes: window-event (default modes)
- (5) a click on an element of the component (a delegated event type) reaches window: window-event-bubbled-click

### svelte-window.event.current-handler
- (6) handler replaced, then null (event ignored): window-event-current-handler

### svelte-window.event.capture
- (1) capture listener runs before descendant listeners: window-event-capture

### svelte-window.event.teardown
- (6) after destruction events do not call the handler: window-event-teardown

### svelte-window.action
- (1)(6) use:, attachment, bind:this receive window; cleanup on destruction: window-action-attachment

### svelte-window.bind.inner-width / inner-height / outer-width / outer-height / device-pixel-ratio
- (1)(6) initial read and update on resize: window-bind-inner-width, window-bind-inner-height, window-bind-outer-width, window-bind-outer-height, window-bind-device-pixel-ratio
- (4) legacy mode (plain let): window-bind-legacy (inner-width, inner-height, device-pixel-ratio); outer-width and outer-height use the same operation (CreateWindowBinding step 4), n/a separately
- (4) server keeps the initial value: ssrHtml of each test

### svelte-window.bind.online
- (1)(6) initial navigator.onLine, offline then online events: window-bind-online

### svelte-window.bind.readonly
- (3) assigning the bound value does not write to window and does not throw: window-bind-readonly

### svelte-window.bind.scroll-initial
- (1) initial value overwritten, no scroll to it: window-bind-scroll-initial
- (4) legacy store binding: window-bind-scroll-store
- (6) component mounted later with an initial value: window-bind-scroll-mount-later

### svelte-window.bind.scroll-event
- (1) scroll event updates: window-bind-scroll-event; store target in legacy mode: window-bind-scroll-store

### svelte-window.bind.scroll-write
- (1) scrollY and scrollX writes call scrollTo with the other coordinate: window-bind-scroll-write (the spy, scroll-spy.js, replaces scrollTo and scroll on both the global object and window and accepts positional or ScrollToOptions arguments, so the tests do not depend on which of them an implementation calls; window-globals.js only adds the addEventListener/removeEventListener globals that a browser has and the jsdom environment lacks)
- (2) null does not scroll: window-bind-scroll-write
- (7) which changes are ignored while "scrolling" is implementation-defined (Annex E), bounded at 500 ms by the requirement: window-bind-scroll-write waits 550 ms before each change

### svelte-window.bind.teardown
- (6) after destruction, resize branch (innerWidth): window-bind-teardown; scroll branch (scrollX, scrollY) and online/offline listeners: window-bind-teardown-scroll-online

### svelte-window.server
- (1) nothing output, attribute expressions not evaluated: window-server

### svelte-window.hydrate
- (1) binding updated after hydration to the window value: window-server (hydrate mode); every runtime window test runs in hydrate mode too

## svelte:document (03-svelte-document.md)

### svelte-document.attributes
- (3) spread: document-spread; static attribute: document-attribute; no value: document-boolean-attribute; several chunks: document-mixed-attribute; non-event name with an expression value (fails only on the name): document-non-event-attribute; event name with a text value (fails only on the value): document-static-event-attribute

### svelte-document.directives-allowed
- (1) all directives: document-directives; event attribute forms: document-event-forms; legacy on: and use: with a parameter at runtime: document-on-directive-legacy

### svelte-document.event
- (1) dispatched on document: document-event
- (5) bubbling from an element of the component, currentTarget is document; window events do not reach it: document-event-bubbled
- (4) legacy on:: document-on-directive-legacy

### svelte-document.event.teardown / svelte-document.bind.teardown / svelte-document.action
- (1)(6): document-teardown; action with parameter in legacy mode: document-on-directive-legacy

### svelte-document.bind-this
- (1): body-document-bind-this (client and hydrate; the server does not evaluate it, svelte-document.server)

### svelte-document.bind.active-element
- (1)(6) initial body, focus moves, blur back to body: document-bind-active-element
- (2) the focused element is removed from the DOM: document-bind-active-element-removed

### svelte-document.bind.fullscreen-element / pointer-lock-element / visibility-state
- (1)(6): document-bind-fullscreen-element, document-bind-pointer-lock-element, document-bind-visibility-state

### svelte-document.bind.readonly
- (3): document-bind-readonly

### svelte-document.server
- (1): document-server

## svelte:body (04-svelte-body.md)

### svelte-body.attributes
- (3) static attribute: body-attribute; static event attribute: body-static-event-attribute; spread: body-spread; no value: body-boolean-attribute; several chunks: body-mixed-attribute; non-event expression: body-non-event-attribute

### svelte-body.directives-allowed
- (1): body-directives, body-event-forms; legacy on: at runtime: body-on-directive-legacy

### svelte-body.bind-this
- (1): body-document-bind-this

### svelte-body.event / svelte-body.event.non-bubbling
- (1) bubbling and non-bubbling events: body-event
- (4) legacy on:: body-on-directive-legacy

### svelte-body.event.teardown / svelte-body.action
- (1)(6): body-teardown; legacy action with parameter: body-action-parameter

### svelte-body.server
- (1): body-server

## svelte:head (05-svelte-head.md)

### svelte-head.attributes
- (1) content may be any fragment: head-any-content
- (3) attribute: head-attribute; event attribute: head-event-attribute; directive: head-directive; spread: head-spread; attachment: head-attach

### svelte-head.title.attributes
- (3) attribute: title-attribute; spread: title-spread; directive: title-directive; attachment: title-attach
- (5) title found through a block, a boundary, a svelte:element: title-attribute-in-block, title-attribute-in-boundary, title-attribute-in-svelte-element

### svelte-head.title.content
- (1) text and expressions: title-text-and-expressions; (2) empty: title-empty-content
- (3) element: title-element-content; comment: title-comment-content; block: title-block-content; html tag: title-html-tag-content; const tag: title-const-content; render tag: title-render-content

### svelte-head.title.regular-elsewhere
- (1) outside svelte:head: title-regular-outside-head; inside an element: title-regular-in-element; inside an svg in a block: title-regular-in-svg-in-block; inside a component: title-regular-in-component; in a snippet declared outside svelte:head: title-regular-in-snippet
- (4) at runtime, rendered into the head as a regular element (client, server, hydrate): title-regular-in-snippet-runtime

### svelte-head.title.client
- (1)(6) set and updated: title-client
- (2) character references and markup characters: title-character-reference
- (5) title in an if block appearing later: head-blocks-toggle

### svelte-head.title.client-several
- (1)(4) last instantiated wins at mount and hydration, same title as the server (client, server, hydrate): title-client-several (titles in a block and in the hoisted head of the main component, then in two children), title-client-after-component (title after a component in svelte:head)
- (6) the title whose text changed last wins: title-client-several

### svelte-head.title.nullish
- (2) undefined (missing property) and null: title-nullish

### svelte-head.title.no-reset
- (6): title-no-reset

### svelte-head.title.server
- (1) last wins, placed after other head content: title-server-last-wins, title-server-last-siblings
- (5) after titles in blocks: title-server-last-block; after a nested component in svelte:head: title-server-last-nested-component
- (2) escaping: title-character-reference

### svelte-head.hoisted
- (1): head-hoisted-before-children

### svelte-head.client.insert
- (1): head-insert; after existing nodes: head-after-existing
- (5) svelte:component switching: head-dynamic-component-switch; regular title from a snippet: title-regular-in-snippet-runtime; render tag in dev mode: head-render-snippet-dev

### svelte-head.client.order
- (1)(6): head-order; html tags and nested components: head-nested-component-order; blocks switching in place: head-blocks-toggle

### svelte-head.client.reactive
- (1)(6): head-reactive; blocks, html, components: head-blocks-html-component, head-blocks-toggle; repeated component: head-repeated-component; svelte:element in head: head-svelte-element-style

### svelte-head.client.destroy
- (6): head-destroy; anchors removed after repeated mount and destroy: head-anchor-cleanup; svelte:component switch: head-dynamic-component-switch

### svelte-head.server / svelte-head.server.order
- (1): head-insert, head-order, head-nested-component-order
- (5) with a component binding that makes the parent render again (ssr.bind.rerender): the head content of the parent and of each child appears once, with the final values: head-binding-rerender

### svelte-head.hydrate
- (1): head-insert, head-blocks-html-component, head-nested-component-order, head-repeated-component, head-svelte-element-style (no second copy)
- (7) node identity across hydration and updates applied to the server-rendered nodes (element, element in a block, child component head): head-hydrate-node-identity
- (5) each block of head-only components: head-hydrate-each-headonly (reference defect, see the NOTE in the clause); render tag in dev mode: head-render-snippet-dev (reference defect candidate)

### svelte-head.hydrate.missing
- (1): head-hydrate-missing

## svelte:element (06-svelte-element.md)

### svelte-element.missing-this
- (3) no attribute: element-missing-this; other attributes only: element-missing-this-other-attributes; only bind:this: element-only-bind-this; no value: element-this-no-value, element-this-no-value-content

### svelte-element.bind-this-ok
- (1) both orders: element-this-and-bind-this

### svelte-element.invalid-this-warning / svelte-element.expression-no-warning
- (1) text: element-this-text; unquoted text: element-this-unquoted-text; empty: element-this-empty; text and expression: element-this-mixed; two expressions: element-this-two-expressions
- (7) only the first chunk is used at runtime: element-this-text-first-chunk
- (3) no warning for `{tag}` and `"{tag}"`: element-this-expression

### svelte-element.ns.svg-parent / ns.foreign-object / ns.svg-tag / ns.xmlns / ns.xmlns-other / ns.mathml / ns.option / ns.dynamic-xmlns
- (1): element-ns-svg-parent, element-ns-svg-tag, element-ns-xmlns, element-ns-mathml (reference defect, see the NOTE), element-ns-option, element-ns-dynamic-xmlns
- (7) SvelteElementNamespace step 1b (text xmlns equal to the MathML namespace): element-ns-xmlns-mathml (same reference defect); step 1c (other text xmlns, inside svg): element-ns-xmlns-html; step 2a with the html option, rendered inside svg by a parent or by the component receiving the content: element-ns-option-html-in-svg
- (5) inside an SVG svelte:element, an each block in svg, a block in a foreignObject: element-ns-nested-and-each; in a child component with the svg option and in component content: element-ns-option-in-component
- (7) parent is a svelte:element (static namespace, not the runtime tag), component content in svg: element-ns-svelte-element-parent; xmlns expression with the tag svg and inside svg: element-ns-dynamic-xmlns-null-svg
- (6) tag and xmlns change together: element-ns-dynamic-xmlns-change
- (4) client only for the cases where the HTML parser cannot produce the namespace (described in each test); element-ns-svg-parent, element-ns-svg-tag and element-ns-option-in-component run in all modes

### svelte-element.create
- (1): element-create; (2) uppercase tag: element-create; textarea: element-textarea-draggable
- (4) legacy store and template literal tag: element-store-tag; async mode with an awaited tag: element-async-tag
- (5) in svelte:head: head-svelte-element-style

### svelte-element.falsy
- (2)(7) '', null, undefined, false, 0; no element, no content, and the use: action and the attachment are not called: element-falsy

### svelte-element.tag-change / tag-same / tag-toggle
- (6): element-tag-change, element-tag-same, element-tag-toggle; action destroyed and created anew: element-action-update; attributes and on: in legacy mode: element-tag-change-attributes-legacy; store tag: element-store-tag; after hydration: element-hydrate-claims; async tag: element-async-tag

### svelte-element.bind-this-null
- (6): element-bind-this-falsy

### svelte-element.intro
- (6) tag change does not replay the intro, falsy to string does: element-intro-on-tag-change; transition in an if block (intro and outro): element-transition-in-block

### svelte-element.attributes
- (1) attributes, class:, style:, events, use:, attachments, bind:this: element-attributes-directives
- (2) no value, function as value, as with a spread attribute (reference defects on the server): element-attribute-no-value, element-attribute-function
- (5) spread and boolean attributes, update and removal: element-spread-update; action update: element-action-update; legacy on:: element-tag-change-attributes-legacy; enumerated attribute: element-textarea-draggable; transition: element-transition-in-block; attachment vs server output: element-attach-server
- animate: in a keyed each block is specified by 13-transitions (tests 13-transitions/animate-svelte-element-*)

### svelte-element.custom-element-props
- (1)(6): element-custom-element-tag (client only: needs customElements)

### svelte-element.void
- (1)(4): element-void; content forms: element-void-content-warning-forms; `command` and a void name inside svg on the server: element-void-server-command-svg (on the client: implementation-defined, Annex E)

### svelte-element.invalid-this-value
- (2) number: element-invalid-this-value; object: element-invalid-this-value-object; true with content: element-invalid-this-value-boolean
- (4) prod behavior is implementation-defined (Annex E); hydrate n/a (server rendering throws first)

### svelte-element.void-content-warning
- (1) text content: element-void-content-warning; (3) no warning without content: element-void-no-warning-without-content
- (2) component content, block content that renders nothing: element-void-content-warning-forms
- (4) prod (no warning): element-void-content-no-warning-prod (client, server, hydrate); on the client and in hydration also element-void, which runs in production with content in a void tag under the harness default of no runtime warnings

### svelte-element.invalid-name-client
- (3): element-invalid-name-client

### svelte-element.server / server.placement-dev / server.invalid-tag
- (1): element-server, element-attach-server; title, style and script tags with static and expression content: element-raw-text-tags; placement: element-server-placement-dev (any message that contains the code inside the script), element-server-placement-dev-ok; invalid tag prod and dev: element-server-invalid-tag, element-server-invalid-tag-dev
- invalid-tag (2) valid names at the edges of the pattern (non-ASCII, `.`, `_`, `·` and an astral code point after the hyphen, trailing hyphen, digits, uppercase): element-server-valid-tag-edges; (3) disallowed character before the hyphen: element-server-invalid-tag-dot (`a.b-c`), element-server-invalid-tag-non-ascii-first (`é-x`)

### svelte-element.server.rcdata
- (1)(2)(4)(6) title and textarea with `<`, `&` and `</title>` in an expression value, client, server (parsed output) and hydrate, and after an update: element-rcdata-tags
- (5) blocks: element-rcdata-block; `{@html}`: element-rcdata-html-tag; (2) line feed at the start of a textarea: element-textarea-newline (expected failures: reference defects, Annex F)
- script and style with such values, and elements in a title or textarea: n/a, implementation-defined (Annex E, see the NOTE)

### svelte-element.hydrate
- (1): element-create (hydrate mode); identity of the claimed element and its content: element-hydrate-claims
- (2) content differs between server and client: element-hydrate-child-mismatch
- (5) tag `input` with value and checked: element-hydrate-remove-defaults (expected failure: reference defect, Annex F)

## svelte:boundary (07-svelte-boundary.md)

### svelte-boundary.snippet-props / snippet-wins
- (1): boundary-content, boundary-snippet-wins; server, failed (with transformError): boundary-snippet-wins-server-failed; server, pending: boundary-pending-snippet-wins-server, boundary-pending-nullish-attribute-snippet-server (reference defect, see the NOTE)
- (3) duplicate snippet: boundary-duplicate-snippet

### svelte-boundary.invalid-attribute
- (3) unknown name: boundary-unknown-attribute; case: boundary-attribute-case; event attribute: boundary-event-attribute; spread: boundary-spread; directive: boundary-directive; bind:this: boundary-bind-this; on:: boundary-on-directive; attachment: boundary-attach

### svelte-boundary.invalid-attribute-value
- (3) no value: boundary-no-value; text: boundary-text-value; mixed: boundary-mixed-value; quoted expression with trailing text: boundary-quoted-trailing-text

### svelte-boundary.attributes-ok
- (1) all three forms and no attributes: boundary-attributes-ok; duplicate attribute (attribute_duplicate): boundary-duplicate-attribute

### svelte-boundary.able
- (2) falsy non-nullish handlers: boundary-failed-falsy, boundary-falsy-handlers-propagate; truthy onerror that is not callable (TypeError to the enclosing boundary, BoundaryFail step 4a): boundary-onerror-not-callable
- (6) decided by the current value: onerror from a function to null, failed from null to a snippet: boundary-able-current-value

### svelte-boundary.content
- (1): boundary-content, boundary-server-content; (2) self-closing: boundary-self-closing-runtime

### svelte-boundary.catch.render
- (1) template expression: boundary-catch-expression; component script: boundary-catch-component-init
- (5) if block: boundary-catch-in-block-removes-all; boundary created later by a block: boundary-catch-created-later; await pending branch: boundary-catch-await-pending; const tag (dev and prod): boundary-catch-const-tag, boundary-catch-const-tag-prod; custom element setter: boundary-catch-custom-element-setter
- (4) hydrate: boundary-hydrate-client-error; after a block mismatch: boundary-hydrate-client-error-after-mismatch (fixed upstream after the reference version, see the NOTE); after a component or snippet inside an element (EF): boundary-hydrate-error-after-nested-component, boundary-hydrate-error-after-nested-component-inner, boundary-hydrate-error-after-nested-snippet

### svelte-boundary.catch.update
- (1): boundary-catch-update; (4) async mode: boundary-catch-async-mode
- (5) await then/catch branches and unhandled rejection: boundary-catch-await; derived in a child: boundary-catch-derived-in-child; derived declared outside read after changed state, in one and in two boundaries: boundary-derived-outside-with-state, boundary-derived-outside-shared; const tag: boundary-catch-const-tag

### svelte-boundary.catch.update-outside-derived
- (1)(3) derived owned outside the boundary that throws during the dirty check propagates out of flushSync: boundary-derived-outside-alone; (7) the derived's owner has an outer boundary among its ancestors: the outer boundary handles it, the inner one does not: boundary-derived-outside-ancestor, also when the expression is known to be dirty: boundary-derived-outside-owner-boundary; the expression also reads changed state, so the effect runs and the boundary handles it: boundary-derived-outside-with-state, and in two sibling boundaries: boundary-derived-outside-shared

### svelte-boundary.catch.effect
- (1) $effect: boundary-catch-effect; $effect.pre: boundary-nested-rethrow-reset
- (5) effect update depth error: boundary-catch-update-depth; derived read in a teardown: boundary-catch-teardown-derived; derived read by an effect: boundary-catch-derived-in-child

### svelte-boundary.not-caught
- (3) event handler: boundary-not-caught-event; uncaught exception of a setTimeout callback scheduled from the content: boundary-not-caught-timeout

### svelte-boundary.remove-content
- (7) removal and teardown before onerror: boundary-remove-content-first; content with out: removed at once, without outro (BoundaryHandleErrorNow step 1): boundary-transitions; nodes before the failing block: boundary-catch-in-block-removes-all; await settling later: boundary-catch-await-pending

### svelte-boundary.onerror
- (1) arguments and order: boundary-arguments-and-order; current value: boundary-onerror-current-value
- (2) non-Error value: boundary-onerror-destroys-boundary
- (4) async mode: boundary-catch-async-mode

### svelte-boundary.failed
- (1): boundary-arguments-and-order, boundary-catch-component-init; attribute form: boundary-failed-attribute
- (5) reactive: boundary-failed-reactive; context and attachments: boundary-failed-attachment-context
- (7) not rendered when onerror destroyed the boundary: boundary-onerror-destroys-boundary

### svelte-boundary.timing
- (1) before flushSync returns: boundary-timing; in a microtask: boundary-timing-microtask; async mode: boundary-catch-async-mode
- (3) the task of another boundary threw before: boundary-task-after-onerror-throws (expected failure: reference defect, Annex F)

### svelte-boundary.onerror-only
- (1): boundary-remove-content-first

### svelte-boundary.no-handler / no-handler-update
- (1) propagates to the outer boundary: boundary-no-handler-propagates, boundary-nested-rethrow-reset; uncaught: boundary-no-handler-uncaught
- (6) content kept after a failing update: boundary-no-handler-update

### svelte-boundary.nested / onerror-throws
- (3) onerror unmounts the component and throws (the exception is discarded): boundary-onerror-unmounts-throws
- (1): boundary-nested, boundary-onerror-throws, boundary-onerror-throws-uncaught; rethrow chain: boundary-nested-rethrow-reset; legacy mode with await: boundary-reset-legacy-await

### svelte-boundary.failed-read / failed-falsy / failed-throws / failed-effect-error
- (1): boundary-failed-read-before-onerror, boundary-failed-falsy, boundary-failed-throws, boundary-failed-effect-error
- (7) failed-throws versus failed-effect-error at the edge: first run of a $effect.pre of a component in the failed snippet goes to the enclosing boundary: boundary-failed-effect-pre-init

### svelte-boundary.reset / reset-again / reset-noop / reset-onerror / reset-after-onerror-throws / reset-destroyed
- (1)(6): boundary-reset, boundary-reset-again, boundary-nested-rethrow-reset, boundary-reset-legacy-await; (7) reset step 5, failed snippet plays its outro while the new content is present: boundary-transitions
- (4) reset-noop in dev and prod (prod also asserts that the content is not created again): boundary-reset-noop, boundary-reset-noop-prod; reset-onerror in prod (all modes) and dev: boundary-reset-onerror, boundary-reset-onerror-outer
- (3): boundary-reset-after-onerror-throws (reference defect, see the NOTE), boundary-reset-destroyed (after destruction; a log in the content shows it is not created again), boundary-reset-while-destroying (from an action destroy of the failed snippet while the boundary is destroyed)

### svelte-boundary.destroyed-before-handled
- (7) destroyed while transformError's promise is pending: boundary-destroyed-before-handled; destroyed by onerror before the failed snippet: boundary-onerror-destroys-boundary

### svelte-boundary.transform-error / transform-error-throws / transform-error-rejects
- (1): boundary-transform-error, boundary-transform-error-async, boundary-transform-error-throws, boundary-transform-error-rejects (client mode: they call mount with transformError); the last two also check that the enclosing boundary applies transformError to the new exception (its result is prefixed)
- (4) hydrate option: exception thrown on the client while hydrating, transformed by hydrate's transformError: boundary-hydrate-transform-error; server-rendered failed snippet: the client transformError is not applied to the deserialized value: boundary-hydrate-failed-no-retransform

### svelte-boundary.fork-deferred
- (1)(3) committed and discarded forks: boundary-fork-deferred

### svelte-boundary.pending-sync / server.pending / server.pending-nullish / hydrate.pending
- (1): boundary-pending-sync (all modes), boundary-server-pending-not-evaluated, boundary-server-pending-nullish; async-mode pending behavior is specified by 08-async
- hydrate.pending (7) the server-rendered pending node is adopted (same node object while the content is pending), then replaced: boundary-hydrate-pending-adopt (hydrate, async mode)

### svelte-boundary.server.*
- content: boundary-server-content; no-failed: boundary-server-no-failed, boundary-server-no-failed-transform (with transformError and onerror only); nested: boundary-server-nested; default-rethrow: boundary-server-default-rethrow; failed (snippet and attribute): boundary-server-failed, boundary-server-failed-attribute; failed-head: boundary-server-failed-head; failed-throws: boundary-server-failed-throws; transform-throws: boundary-server-transform-throws; transform-promise sync and async: boundary-server-transform-promise, boundary-server-transform-promise-async; step 4, thenable that is not a Promise used as the value (sync and async rendering, synchronous exception): boundary-server-transform-thenable, boundary-server-transform-thenable-async; awaited for an exception from asynchronous content: boundary-server-transform-thenable-async-content
- failed-serialization: boundary-server-failed-value-escape (`-->`, `--!>`, `<!--` in the value)

### svelte-boundary.hydrate.failed / failed-onerror / failed-reset
- (1): boundary-hydrate-failed (onerror in a microtask, before any flush, with the same reset function as the failed snippet), boundary-hydrate-failed-reset; value with comment delimiters: boundary-server-failed-value-escape; client transformError not applied again: boundary-hydrate-failed-no-retransform
- (5) if block that takes another branch on the client and skips a boundary whose server output is its failed snippet: boundary-hydrate-failed-skipped

### svelte-boundary.hydrate.mismatch
- (1)(3) hydration mismatch in a boundary with onerror and failed: boundary-hydrate-mismatch (p in p); nested boundaries with an extra element: boundary-hydrate-mismatch-nested; contrast with a user exception, which is handled: boundary-hydrate-client-error

## Svelte samples ported in this round

runtime-runes: error-boundary-12 (boundary-derived-outside-alone), error-boundary-19 and error-boundary-30 (boundary-derived-outside-with-state, boundary-derived-outside-shared), error-boundary-17 (boundary-failed-effect-pre-init), error-boundary-hydrate-skip (boundary-hydrate-failed-skipped), error-boundary-reset-destroyed part 3 (boundary-reset-while-destroying; parts 1 and 2: boundary-reset-destroyed, boundary-destroyed-before-handled). hydration: boundary-mismatch-recovery (boundary-hydrate-mismatch), boundary-nested-extra-node (boundary-hydrate-mismatch-nested). server-side-rendering: head-title-after-component, head-multiple-title, head-title-after-each, head-title-siblings (title-client-after-component, title-client-several, and the title-server-last-* tests), head-no-duplicates-with-binding and head-with-multiple-binding-components (head-binding-rerender), head-svelte-components-raw-content (element-raw-text-tags)
