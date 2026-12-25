# Facet checklist: 92-diagnostics

One section per requirement of `spec/92-annex-c-diagnostics`. Each line is a facet (positive, boundary, negative, mode, interaction, dynamic update, algorithm branch) followed by the tests that cover it, or `n/a` with the reason. Test names are directories of this folder. Tests marked (EF) are expected failures of the reference implementation (see `tests/adapters/reference.expected-failures.json`).

Conventions that apply to every `a11y.*` requirement, stated once here:

- Modes. The accessibility diagnostics are compile warnings computed from the template alone. Compile kinds compile for the client only; `a11y.mode-independent` checks that the same warnings are reported in runes and legacy mode, dev and prod, for the server, as a custom element and with `experimental.async`. Server and hydrate runtime modes, and dev/prod, are therefore n/a for each rule below, except where noted. Most rule tests use legacy mode (no runes syntax) or runes mode only because they declare props with `$props()`; the rules do not depend on the mode.
- Dynamic updates. The warnings are static: a dynamic value is treated as the static value null (`a11y.attr.dynamic`). Initial render, updates, removal and re-insertion do not exist for a compile warning, so this facet is n/a for every `a11y.*` requirement; `a11y.warning-only` checks that a component with warnings renders and updates normally.
- Tables. The `table-*` tests have one line per entry of a table of `sec-a11y-tables`, and their expected warnings follow from those tables; they cover the "every element/attribute/role" facet of each rule that uses a table. Only the multiset of codes is compared, so a test whose lines differ in whether they emit a code could hide one spurious warning on one line behind one missing warning on another. To rule this out, a table test either expects the code exactly once on every line, or is split in two: the lines (or attributes) that must emit the code, and those that must not (for example `table-supported-props-explicit-<class>-supported` and `-unsupported`, `table-implicit-roles-input-types-redundant` and `-not-redundant`). An entry moved from one side of a table to the other then fails one of the two tests. What remains undetected is an implementation that emits a code twice for one entry and misses it for another; the once-per-entry counts are checked by the per-rule tests.
- `sample-*` tests are ported from `packages/svelte/tests/validator/samples` of the reference (all 51 `a11y-*` samples, and the 11 samples of `svelte-ignore` and `warningFilter` that use a11y codes). Only the multiset of codes is compared; positions and messages are implementation-defined.

## General ([[sec-a11y-diagnostics]])

### a11y.warning-only
- warnings do not prevent compilation and the component renders, hydrates and updates (client, server, hydrate): mode-runtime
- compilation succeeds with warnings: every compile-warning test of this folder

### a11y.mode-independent
- runes / legacy: mode-runes, mode-legacy
- dev: mode-dev
- server compilation: mode-server
- custom element: mode-custom-element
- experimental.async: mode-async
- client compilation in a runtime test: mode-runtime
- exception (custom renderer): see a11y.scope.custom-renderer
- suppression depends on options (excluded by the requirement): warningFilter (a11y.warning-filter); dashed svelte-ignore codes suppress in legacy mode only: ignore-legacy-codes, ignore-legacy-codes-runes, sample-ignore-warning-dash-backwards-compat, sample-unknown-code

### a11y.warning-filter
- filter removes one code, others still reported: warning-filter
- filter removing several codes (ported): sample-ignore-warning-filter

## Applicability ([[sec-a11y-applicability]])

### a11y.scope.elements
- regular elements at top level: scope-regular-element
- inside if (every branch), each (body and else), await (pending, then, catch), key: scope-blocks, scope-nested
- inside snippets, svelte:boundary, svelte:head, component children: scope-nested
- SVG and MathML elements: scope-svg-element, scope-blocks
- custom elements: scope-custom-element

### a11y.scope.svelte-element
- svelte:element is checked: scope-svelte-element
- tag name is `svelte:element`, not the value of `this`: scope-svelte-element-tag-name
- dynamic element exclusions of each rule: activedescendant-near-miss, required-props-near-miss, misplaced-scope-near-miss, click-events-near-miss, noninteractive-tabindex-near-miss

### a11y.scope.not-components
- component attributes, children checked: scope-components, sample-not-on-components
- svelte:window, svelte:document, svelte:body, svelte:head (and title in it): scope-special-elements
- title with attributes: n/a: `title` in `svelte:head` cannot have attributes (`title_illegal_attribute`), so the statement is vacuous for attributes
- svelte:component, legacy slot: scope-legacy-special-elements
- svelte:self (attributes not checked): scope-svelte-self
- svelte:fragment (attributes not checked, children checked): scope-svelte-fragment
- svelte:boundary (attributes not checked, children checked): scope-svelte-boundary
- svelte:options: n/a: its attributes are compile options, and an unknown one is a compile error (`svelte_options_unknown_attribute`)

### a11y.scope.custom-renderer
- no checks when the compile option names a renderer module: scope-custom-renderer
- no checks when the function form returns a renderer module: scope-custom-renderer-function
- no checks when customRenderer in svelte:options names one (option true): scope-custom-renderer-attribute
- checks when the component renders to the DOM: option true (scope-custom-renderer-dom), function returning null (scope-custom-renderer-function-null), customRenderer={null} overriding a String option (scope-custom-renderer-attribute-null)

### a11y.ignore
- element-level check suppressed: ignore-comment
- descendants suppressed, siblings not: ignore-descendants, sample-ignore-warnings
- per-attribute checks suppressed for that element only: ignore-per-attribute
- other codes still reported: ignore-other-codes, sample-ignore-warning
- stacked comments, code list over several lines, cumulative nesting: sample-ignore-warnings-stacked, sample-ignore-warnings-newline, sample-ignore-warnings-cumulative
- comment before a block or a component applies inside it: ignore-block-content
- slotted element in component children: sample-ignore-slot-warning, sample-ignore-slot-warning2, sample-ignore-slot-warning-ignore
- a11y_figcaption_index belongs to the figure: ignore-figcaption-index-on-figure, ignore-figcaption-index-on-figcaption
- legacy dashed names (legacy mode suppresses, runes mode reports legacy_code): ignore-legacy-codes, ignore-legacy-codes-runes, sample-ignore-warning-dash-backwards-compat
- misspelled and dashed codes in runes mode, valid code followed by prose (ported): sample-unknown-code

## Attribute model ([[sec-a11y-attribute-model]])

### a11y.attr.exact-name
- upper-case name is a different attribute: attr-exact-name, attr-exact-name-required-props, table-required-attributes-unlisted (`ALT`)
- near miss: attr-exact-name-near-miss

### a11y.attr.lowercase-name
- ACCESSKEY, ARIA-HIDDEN, Role: attr-lowercase-name
- accessKey (ported): sample-no-access-key

### a11y.attr.handlers
- onClick, onclickcapture contribute other names: attr-handler-case, attr-handler-capture, table-handlers-not-interactive
- on: directive with and without handler: attr-handler-on-directive, attr-handler-forwarding
- on: directive with modifiers (click, keydown, mouseover, focus): attr-handler-on-directive-modifiers, attr-handler-on-directive-modifiers-key
- quoted handler value: attr-handler-quoted
- every interactive handler name: table-handlers-static, table-handlers-recommended, table-handlers-recommended-near-miss, table-handlers-supports-focus

### a11y.attr.dynamic
- dynamic values of every value-validated attribute: attr-dynamic-values
- every ARIA attribute with a dynamic value: table-aria-attributes-dynamic
- per type (ported): sample-aria-proptypes-*

## Abstract operations and tables

### a11y.role.effective
- first known non-abstract token: role-effective-fallback, sample-fallback-roles
- unknown token skipped before a known one: role-effective-skips-unknown-token
- no known non-abstract token, whole value unlowercased and unsplit (`WIDGET`, `bogus widget`): role-effective-whole-value, role-effective-whole-value-props, click-events-unknown-role
- whole value that is exactly an abstract role: role-effective-whole-value-abstract, supports-props-abstract
- empty value is a non-null effective role: role-empty-value
- case of tokens: role-tokens-case

### a11y.role.tokens
- ASCII case folding only: role-tokens-case, role-tokens-non-ascii-case
- ASCII white space only (not U+00A0): role-tokens-whitespace, role-tokens-nbsp
- one warning per token: role-per-token-multiplicity, no-abstract-role-each-token

## Per-attribute checks ([[sec-a11y-per-attribute]])

### a11y.aria-attributes
- each invisible element (meta, html, script, style): table-invisible-elements, aria-attributes-invisible-elements
- basic: aria-attributes, sample-aria-unsupported-element
- not invisible (link, title, noscript, template, base): table-invisible-elements-near-miss, aria-attributes-near-miss

### a11y.unknown-aria-attribute
- every ARIA attribute is known: table-aria-attributes-valid
- every ARIA attribute name plus one character is unknown: table-aria-attributes-unknown
- misspelling: unknown-aria-attribute, sample-aria-props
- `aria-` alone: unknown-aria-attribute-empty
- near miss: unknown-aria-attribute-near-miss

### a11y.hidden
- every heading element: table-heading-elements
- whatever the value (false, dynamic): hidden-false, dynamic-values-not-validated
- not a heading: hidden-near-miss, table-heading-elements-near-miss
- ported: sample-heading-has-content

### a11y.aria-activedescendant
- static and non-interactive element without tabindex: activedescendant, activedescendant-forms
- dynamic value still reported: activedescendant-forms
- tabindex (static or dynamic), interactive element, spread, svelte:element: activedescendant-near-miss, activedescendant-forms

### a11y.aria-type.string
- empty value of each string and id attribute: table-aria-attributes-empty, aria-type-string, aria-type-id
- no value: table-aria-attributes-no-value
- valid value of each: table-aria-attributes-valid, aria-type-string-near-miss, sample-aria-proptypes-string

### a11y.aria-type.number
- empty and NaN values: aria-type-number, table-aria-attributes-empty, sample-aria-proptypes-number
- ToNumber boundaries (hex, white space): aria-type-number-near-miss
- every number attribute: table-aria-attributes-valid, table-aria-attributes-no-value

### a11y.aria-type.boolean
- non-boolean values: aria-type-boolean, sample-aria-proptypes-boolean
- case-sensitive (`TRUE`): consider-explicit-label-hidden-inert-values, missing-attribute-href-values
- every boolean attribute: table-aria-attributes-empty, table-aria-attributes-no-value, table-aria-attributes-valid
- near miss: aria-type-boolean-near-miss

### a11y.aria-type.idlist
- empty value: aria-type-idlist, table-aria-attributes-empty
- white space only accepted: aria-type-idlist-near-miss
- every idlist attribute: table-aria-attributes-valid, table-aria-attributes-no-value

### a11y.aria-type.integer
- non-integral, empty: aria-type-integer, sample-aria-proptypes-integer
- `2.0`, `1e2` accepted: aria-type-integer-near-miss
- every integer attribute: table-aria-attributes-empty, table-aria-attributes-valid, table-aria-attributes-no-value

### a11y.aria-type.token
- invalid token: aria-type-token, sample-aria-proptypes-token
- every allowed token, upper case: table-aria-tokens-allowed
- token of another attribute: table-aria-tokens-foreign
- empty and no value: table-aria-attributes-empty, table-aria-attributes-no-value
- near miss: aria-type-token-near-miss

### a11y.aria-type.tokenlist
- invalid list, leading space: aria-type-tokenlist, sample-aria-proptypes-tokenlist
- every allowed token, all tokens in one list, upper case, tab separator: table-aria-tokens-allowed
- foreign token in a list: table-aria-tokens-foreign
- near miss: aria-type-tokenlist-near-miss

### a11y.aria-type.tristate
- invalid: aria-type-tristate, sample-aria-proptypes-tristate
- every tristate attribute, `mixed`: table-aria-attributes-valid, table-aria-attributes-empty
- near miss: aria-type-tristate-near-miss

### a11y.aria-type.id-reserved
- id type reported with a11y_incorrect_aria_attribute_type, never the reserved code: aria-type-id, table-aria-attributes-empty (every id attribute)

### a11y.misplaced-role
- each invisible element: table-invisible-elements
- html with an interactive role also gets the interactivity warning: table-noninteractive-to-interactive-every-element
- basic and near miss: misplaced-role, misplaced-role-near-miss, table-invisible-elements-near-miss, sample-aria-unsupported-element

### a11y.no-abstract-role
- each of the 12 abstract roles: table-roles-known-abstract, sample-no-abstract-roles, table-supported-props-explicit-abstract-supported, table-supported-props-explicit-abstract-unsupported
- per token: no-abstract-role-each-token
- non-abstract roles not reported: no-abstract-role-near-miss, table-roles-known

### a11y.unknown-role
- every ARIA role is known: table-roles-known, table-roles-known-abstract
- every role name plus one character is unknown: table-roles-unknown
- basic and near miss: unknown-role, unknown-role-near-miss, sample-aria-role
- dynamic and valueless role not checked: unknown-role-near-miss, click-events-near-miss (`role={r}`, `role`)

### a11y.redundant-role
- every element of the implicit role table: table-implicit-roles-elements
- every input type, with and without list: table-implicit-roles-input-types-redundant, table-implicit-roles-input-types-not-redundant, redundant-role-input-list
- menuitem types: table-implicit-roles-menuitem-redundant, table-implicit-roles-menuitem-not-redundant, redundant-role-menuitem
- exceptions ul, ol, li, menu, a and area without href: redundant-role-near-miss, table-implicit-roles-elements
- type compared case-sensitively, unlisted types: table-implicit-roles-input-types-not-redundant
- once per token: role-per-token-multiplicity
- ported: sample-no-redundant-roles

### a11y.redundant-role.nested
- header/footer outside section and article: redundant-role-nested
- inside section/article, block, svelte:element: redundant-role-nested-near-miss
- nearest element only (component and snippet skipped, div not skipped, nav): redundant-role-nested-ancestors

### a11y.required-props
- each role with required properties, none present: table-required-props-missing
- all present: table-required-props-present
- each single property missing: table-required-props-each-missing, required-props-partial
- semantic role elements: table-semantic-role-elements, table-semantic-role-elements-near-miss
- semantic role table rows whose roles have no required property: n/a: IsSemanticRoleElement is only observable through this rule
- exact names: attr-exact-name-required-props
- spread, dynamic element, dynamic property value: required-props-near-miss
- ported: sample-role-has-required-aria-props

### a11y.interactive-supports-focus
- each interactive handler: table-handlers-supports-focus
- handlers that are not interactive handlers: table-handlers-not-interactive
- tabindex, disabled, aria-disabled, aria-hidden, spread, interactive element: interactive-supports-focus-near-miss
- empty disabled value: interactive-supports-focus-empty-disabled
- non-empty disabled value (`disabled="false"` counts as disabled): interactive-supports-focus-disabled-false
- dynamic disabled and aria-disabled do not count: interactive-supports-focus-disabled-dynamic
- aria-disabled compared exactly (`TRUE`): interactive-supports-focus-aria-disabled-case
- svelte:element: interactive-supports-focus-svelte-element
- ported: sample-interactive-supports-focus

### a11y.interactive-to-noninteractive
- every interactive element: table-interactive-to-noninteractive-every-element
- SVG a: interactivity-svg-namespace
- a and area with href of any value (dynamic, no value, empty), and without href: interactivity-href-any-value, interactivity-href-absent
- interactive role, spread: interactive-to-noninteractive-near-miss
- ported: sample-no-interactive-element-to-noninteractive-role

### a11y.noninteractive-to-interactive
- every non-interactive element (including labelled section): table-noninteractive-to-interactive-every-element
- every allowed exception: table-noninteractive-to-interactive-exceptions, noninteractive-to-interactive-near-miss
- fieldset with the non-interactive role presentation: table-noninteractive-to-interactive-exceptions
- every non-allowed interactive role on each exception element: table-noninteractive-to-interactive-not-excepted (roles without required properties), table-noninteractive-to-interactive-required-props (the 10 roles with required properties, given with them)
- td exception: n/a as a separate facet: td is interactive, so the rule never applies to it (table-noninteractive-to-interactive-exceptions still lists it)
- spread: noninteractive-to-interactive-near-miss
- ported: sample-no-noninteractive-element-to-interactive-role

### a11y.accesskey
- basic, svelte:element: accesskey
- any value (empty, dynamic, none): accesskey-values
- other attributes: accesskey-near-miss

### a11y.autofocus
- basic, nearest element ancestor only: autofocus
- svelte:element, any value: autofocus-ancestors
- dialog itself, dialog ancestor through block, component, snippet, svelte:element: autofocus-near-miss, autofocus-ancestors
- legacy slot skipped: legacy-slot-ancestor-skipped

### a11y.misplaced-scope
- div, td, dynamic value: misplaced-scope, dynamic-values-not-validated
- th, svelte:element: misplaced-scope-near-miss

### a11y.positive-tabindex
- positive, hex with white space: positive-tabindex
- no value: positive-tabindex-boolean, noninteractive-tabindex-number-forms
- ToNumber boundaries (Infinity, +1, 0.5, 1e-9, -0, NaN, -Infinity): positive-tabindex-number-forms
- 0, -1, `abc`, empty, dynamic: positive-tabindex-near-miss

## Element checks ([[sec-a11y-element-checks]])

### a11y.click-events
- basic: click-events, sample-click-events-have-key-events
- each key handler suppresses, presentation roles, dynamic or valueless role, aria-hidden, interactive element (including `input type="hidden"`), spread, svelte:element: click-events-near-miss
- IsHiddenFromScreenReader for a hidden input: n/a: not observable (an `input` is always interactive, and every rule that uses the operation requires a non-interactive element); the spec leaves it out and says so in a NOTE of sec-a11y-ishidden
- unknown role, empty role: click-events-unknown-role, role-empty-value
- on: directive: attr-handler-on-directive, attr-handler-forwarding
- every interactive element: table-interactivity-interactive

### a11y.noninteractive-tabindex
- basic, empty, dynamic, presentation role: noninteractive-tabindex
- ToNumber boundaries: noninteractive-tabindex-number-forms
- -1, `abc`, interactive role (also as fallback), interactive element, svelte:element: noninteractive-tabindex-near-miss
- ported: sample-no-noninteractive-tabindex

### a11y.noninteractive-interactions
- every non-interactive element without role: table-interactivity-noninteractive
- every recommended handler, and not the other interactive handlers: table-handlers-recommended, table-handlers-recommended-near-miss
- non-interactive role on static element: noninteractive-interactions
- contenteditable, aria-hidden, presentation role, spread, non-recommended handler: noninteractive-interactions-near-miss
- interactive elements: table-interactivity-interactive

### a11y.static-interactions
- every static element kind: table-interactivity-static
- every interactive handler: table-handlers-static
- generic, unknown, empty role; abstract role not reported: static-interactions-role-classes, role-empty-value, role-effective-whole-value, role-effective-whole-value-abstract
- interactive effective role behind an unknown token: role-effective-skips-unknown-token
- presentation, dynamic or valueless role, non-interactive role, aria-hidden, spread, interactive element: static-interactions-near-miss
- svelte:element: scope-svelte-element

### a11y.mouse-events.mouseover
- basic and near miss (focus, focusin, spread): mouse-events-mouseover, mouse-events-mouseover-near-miss
- with mouseout on the same element: mouse-events-both

### a11y.mouse-events.mouseout
- basic and near miss (blur, focusout, spread): mouse-events-mouseout, mouse-events-mouseout-near-miss
- with mouseover on the same element: mouse-events-both

### a11y.supports-props.explicit
- every role against every ARIA attribute, split by role class and by supported / unsupported attribute: table-supported-props-explicit-{abstract,interactive,non-interactive}-{supported,unsupported}
- unlowercased whole value is not a role, so not checked: role-effective-whole-value-props
- abstract role, none: supports-props-abstract, supports-props-none
- effective role of a fallback list: role-effective-fallback
- unknown role not checked: supports-props-explicit-near-miss
- ported: sample-role-supports-aria-props

### a11y.supports-props.implicit
- every element and input type of the implicit role table against every ARIA attribute (including aria-activedescendant, with tabindex, and aria-hidden, which on headings gives a11y_hidden), split by supported / unsupported: table-supported-props-implicit-supported, table-supported-props-implicit-unsupported
- elements without an implicit role (div, span, header, footer, menuitem and input without type, custom element): table-supported-props-implicit-none, supports-props-implicit-near-miss
- exact names: attr-exact-name
- ported: sample-role-supports-aria-props

### a11y.consider-explicit-label
- basic: consider-explicit-label, sample-consider-explicit-label, sample-anchor-has-content
- label attributes, inert, aria-hidden="true", spread, content kinds: consider-explicit-label-near-miss, sample-anchor-aria-label-has-no-content
- values of aria-hidden and inert that do not suppress: consider-explicit-label-hidden-inert-values
- popover content: consider-explicit-label-popover, sample-popover-label
- svelte:element child examined recursively (empty, with text, with popover): content-svelte-element-empty, content-svelte-element-text, content-svelte-element-popover
- component and snippet children are content: content-component-snippet

### a11y.invalid-attribute
- empty, `#`, javascript: with leading non-word characters and any case, xlink:href: invalid-attribute
- href over xlink:href, href without value, character references: invalid-attribute-href-forms
- valid, dynamic, use element: invalid-attribute-near-miss
- ported: sample-anchor-is-valid, sample-anchor-in-svg-is-valid

### a11y.missing-attribute.href
- no attributes, dynamic id, empty id: missing-attribute-href
- empty or dynamic name, aria-disabled not exactly "true" or dynamic, xlink:href: missing-attribute-href-values
- id, name, id without value, aria-disabled, spread: missing-attribute-href-near-miss, sample-missing-attribute-href-aria-disabled

### a11y.missing-attribute.input-image
- basic: missing-attribute-input-image, sample-alt-text
- type case, dynamic type, alternatives, spread: missing-attribute-input-image-type-forms, missing-attribute-input-image-near-miss

### a11y.autocomplete
- invalid values, no value, dynamic type, spread: autocomplete
- every autofill field name, contact field name and contact type token, with section, address and webauthn: table-autocomplete-valid
- invalid combinations: table-autocomplete-invalid, autocomplete-token-order
- type without value, hidden input, case, select and form: autocomplete-applicability
- empty, dynamic, no type, textarea: autocomplete-near-miss

### a11y.img-redundant-alt
- basic and aria-hidden variants: img-redundant-alt
- word boundaries, character references: img-redundant-alt-word-boundaries
- near miss: img-redundant-alt-near-miss

### a11y.label-control
- basic, svelte:component: label-control
- every labelable element: table-labelable-elements
- non-labelable elements: table-labelable-elements-near-miss, label-control-not-labelable
- for, nested, blocks, components, render tags, svelte:element, spread, snippets: label-control-near-miss, sample-label-has-associated-control-2, sample-label-has-associated-control-3
- slot elements: label-control-slot, label-control-shadowroot-slot
- children of svelte:component and svelte:self are searched, the elements themselves are not labelable: label-control-special-element-children, label-control-svelte-self
- children of svelte:fragment: n/a: `svelte:fragment` is only valid as a direct child of a component (`svelte_fragment_invalid_placement`), and that component is itself a labelable descendant, so whether its children are searched is not observable

### a11y.media-caption
- basic: media-caption, sample-media-has-caption
- dynamic muted, dynamic kind: media-caption-boundaries
- only the first direct track counts, kind is exact: media-caption-first-track
- muted, aria-hidden, no src, spreads, audio: media-caption-near-miss
- dynamic aria-hidden, track kind without value: media-caption-dynamic-hidden-kind

### a11y.figcaption-parent
- basic and near miss: figcaption-parent, figcaption-parent-near-miss
- nearest element ancestor (component skipped, div not, svelte:element): figcaption-parent-ancestors
- legacy slot and shadow-root slot ancestors: legacy-slot-ancestor-skipped, shadowroot-slot-ancestor
- ported: sample-figcaption-wrong-place, sample-figcaption-right-place, sample-figcaption-in-non-element-block

### a11y.figcaption-index
- middle position, text, U+00A0, U+000C: figcaption-index
- comments and white space ignored: figcaption-index-near-miss
- only the first figcaption counts: figcaption-index-first-only, figcaption-index-first-only-reported
- expression tags are entries: figcaption-index-expression-tags
- ported: sample-figcaption-wrong-place, sample-figcaption-right-place, sample-figcaption-in-non-element-block

### a11y.missing-attribute.required
- each tag without its required attributes: missing-attribute-required, missing-attribute-html, sample-alt-text, sample-html-has-lang, sample-iframe-has-title
- each alternative: table-required-attributes-alternatives, missing-attribute-required-near-miss
- unlisted attributes do not satisfy: table-required-attributes-unlisted

### a11y.distracting
- blink, marquee: distracting, sample-no-distracting-elements
- near miss: distracting-near-miss

### a11y.missing-content
- every heading element: table-heading-elements
- white space, U+00A0, popover, img without alt, empty element: missing-content-forms
- content kinds, label attributes, spread: missing-content-near-miss
- content-editable binding, contenteditable alone: missing-content-binding, sample-contenteditable-element-without-child

### a11y.prototype-names
- `constructor` and other inherited names: prototype-names (EF)
- near miss: prototype-names-near-miss

## Diagnostics without an owning construct ([[sec-diagnostics-unowned]])

### diag.experimental_async_required.fork
- prod, client, the function is not called (a flag set by the function is reported by the child process, checked at every level): async-required-fork
- dev: async-required-fork-dev-fn-not-called
- server runtime: n/a: the requirement is limited to the client runtime; the server `fork` always throws `lifecycle_function_unavailable` (async.fork.server)
- hydrate: n/a: the call is not part of a component, and runs in a fresh process
- async mode on: n/a: the requirement applies to a runtime that has never been in async mode (`sec-async-fork` owns the other case)

### diag.experimental_async_required.hydratable
- outside a render, client and server runtime, prod, the function is not called: async-required-hydratable
- dev: async-required-hydratable-dev-fn-not-called
- during a render (a component compiled without `experimental.async` calls it while mounted in a jsdom document, and while server-rendered): async-required-hydratable-during-render
- during hydration: not covered: hydration needs the server-rendered HTML of a component that calls hydratable, whose server render throws in a runtime that is not in async mode, and the HTML cannot be written by hand because hydration markers are implementation-defined; the mount in async-required-hydratable-during-render shows the client check during a render
