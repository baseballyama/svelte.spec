import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.required-props'],
	description: 'An element of the semantic role table is not reported for the missing required properties of the roles listed for it',
	kind: 'compile-warning',
	warnings: [...Array(10).fill('a11y_no_redundant_roles')]
});
