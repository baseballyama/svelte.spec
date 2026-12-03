import { defineTest } from '#harness';

// Generated from the tables of spec/92-annex-c-diagnostics/01-a11y.md (ARIA attributes, global ARIA properties,
// supported and required properties, role classes, implicit roles); the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.supports-props.implicit'],
	description: "Elements without an implicit role (div, span, header, footer, menuitem and input without type, custom elements) are not checked against any ARIA attribute",
	kind: 'compile',
	warnings: []
});
