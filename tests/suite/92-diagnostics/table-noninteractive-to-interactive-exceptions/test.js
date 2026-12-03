import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.noninteractive-to-interactive'],
	description: 'Every allowed combination of the exceptions table is not reported',
	kind: 'compile',
	warnings: []
});
