import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.attr.dynamic'],
	description: 'A dynamic value of each ARIA attribute is not validated, even when it evaluates to an invalid value',
	kind: 'compile',
	warnings: []
});
