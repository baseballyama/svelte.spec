import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.noninteractive-interactions'],
	description: 'Every non-interactive element (and section with aria-label or aria-labelledby) with click and keydown handlers and no role is reported as a non-interactive element with interactions',
	kind: 'compile-warning',
	warnings: ['a11y_distracting_elements', ...Array(59).fill('a11y_no_noninteractive_element_interactions')]
});
