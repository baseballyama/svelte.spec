import { defineTest } from '#harness';

// Generated from the tables of spec/92-annex-c-diagnostics/01-a11y.md (ARIA attributes, global ARIA properties,
// supported and required properties, role classes, implicit roles); the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.supports-props.explicit', 'a11y.required-props'],
	description: "For each non-interactive role (and generic), an element with that role and every ARIA attribute the role does not support (and no other) reports a11y_role_supports_aria_props once per attribute; roles with required properties also report a11y_role_has_required_aria_props, as the required properties are left out",
	kind: 'compile-warning',
	warnings: [...Array(2).fill('a11y_role_has_required_aria_props'), ...Array(2816).fill('a11y_role_supports_aria_props')]
});
