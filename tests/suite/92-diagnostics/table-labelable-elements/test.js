import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.label-control'],
	description: 'A label whose only descendant is one of the labelable elements is not reported',
	kind: 'compile',
	warnings: []
});
