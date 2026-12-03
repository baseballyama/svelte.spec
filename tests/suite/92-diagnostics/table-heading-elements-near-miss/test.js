import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.missing-content', 'a11y.hidden'],
	description: 'Elements that are not heading elements (h7, hgroup, header, H1-like custom names) are not reported when empty or aria-hidden',
	kind: 'compile',
	warnings: []
});
