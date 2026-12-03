import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.missing-content', 'a11y.hidden'],
	description: 'Each heading element h1 to h6 is reported when empty and when it has aria-hidden',
	kind: 'compile-warning',
	warnings: [...Array(6).fill('a11y_hidden'), ...Array(6).fill('a11y_missing_content')]
});
