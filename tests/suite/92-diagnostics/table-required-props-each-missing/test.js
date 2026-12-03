import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.required-props'],
	description: 'Each required property of each role is necessary: omitting any one of them is reported once',
	kind: 'compile-warning',
	warnings: [...Array(14).fill('a11y_role_has_required_aria_props')]
});
