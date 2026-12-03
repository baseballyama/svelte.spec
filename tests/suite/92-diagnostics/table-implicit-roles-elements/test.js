import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.redundant-role'],
	description: 'For every element of the implicit role table, a role equal to its implicit role is reported as redundant (ul, ol, menu and li excepted)',
	kind: 'compile-warning',
	warnings: [...Array(39).fill('a11y_no_redundant_roles')]
});
