import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.noninteractive-interactions', 'a11y.static-interactions', 'a11y.click-events'],
	description: 'Every interactive element (and a and area with href) with click and keydown handlers and no role is reported neither as non-interactive nor as static',
	kind: 'compile',
	warnings: []
});
