import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.unknown-aria-attribute'],
	description: 'Each ARIA attribute name with one extra character appended is not an ARIA attribute',
	kind: 'compile-warning',
	warnings: [...Array(51).fill('a11y_unknown_aria_attribute')]
});
