import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.interactive-to-noninteractive', 'a11y.click-events', 'a11y.static-interactions'],
	description: 'Interactivity depends on the tag name only: an SVG a with href is interactive',
	kind: 'compile-warning',
	warnings: ['a11y_no_interactive_element_to_noninteractive_role']
});
