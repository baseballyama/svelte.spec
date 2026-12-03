import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.static-interactions', 'a11y.interactive-supports-focus', 'a11y.noninteractive-interactions', 'a11y.attr.handlers'],
	description: 'Handlers that are not interactive handlers do not make an element interactive for the interaction rules',
	kind: 'compile',
	warnings: []
});
