import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.unknown-role'],
	description: 'Each ARIA role name with one extra character appended is an unknown role',
	kind: 'compile-warning',
	warnings: [...Array(139).fill('a11y_unknown_role')]
});
