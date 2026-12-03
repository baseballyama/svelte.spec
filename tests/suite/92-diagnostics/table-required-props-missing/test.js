import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.required-props'],
	description: 'Each role with required properties is reported on a div that has none of them',
	kind: 'compile-warning',
	warnings: [...Array(12).fill('a11y_role_has_required_aria_props')]
});
