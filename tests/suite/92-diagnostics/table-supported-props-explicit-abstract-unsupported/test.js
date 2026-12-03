import { defineTest } from '#harness';

// Generated from the tables of spec/92-annex-c-diagnostics/01-a11y.md (ARIA attributes, global ARIA properties,
// supported and required properties, role classes, implicit roles); the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.supports-props.explicit', 'a11y.no-abstract-role'],
	description: "For each abstract role, an element with that role and every ARIA attribute the role does not support (and no other) reports a11y_role_supports_aria_props once per attribute",
	kind: 'compile-warning',
	warnings: [...Array(12).fill('a11y_no_abstract_role'), ...Array(398).fill('a11y_role_supports_aria_props')]
});
