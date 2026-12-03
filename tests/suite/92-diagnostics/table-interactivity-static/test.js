import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.static-interactions'],
	description: 'Elements that are neither interactive nor non-interactive (div, span, header, section without label, a and area without href, unlisted and custom elements, svelte:element) with click and keydown handlers are reported as static elements with interactions',
	kind: 'compile-warning',
	warnings: [...Array(15).fill('a11y_no_static_element_interactions')]
});
