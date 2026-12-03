import { defineTest } from '#harness';

// Generated from the tables of spec/92-annex-c-diagnostics/01-a11y.md (ARIA attributes, global ARIA properties,
// supported and required properties, role classes, implicit roles); the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.supports-props.implicit'],
	description: "For every element and input type of the implicit role table, an element with every ARIA attribute its implicit role does not support (and no other) reports a11y_role_supports_aria_props_implicit once per attribute",
	kind: 'compile-warning',
	warnings: [...Array(1925).fill('a11y_role_supports_aria_props_implicit')]
});
