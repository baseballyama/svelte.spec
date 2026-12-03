import { defineTest } from '#harness';

// Generated from the tables of spec/92-annex-c-diagnostics/01-a11y.md (ARIA attributes, global ARIA properties,
// supported and required properties, role classes, implicit roles); the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.supports-props.explicit'],
	description: "For each non-interactive role (and generic), an element with that role and every ARIA attribute the role supports (and no other) reports no a11y_role_supports_aria_props (roles that support none are omitted)",
	kind: 'compile',
	warnings: []
});
