import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.attribute-open'],
	description: 'A svelte:element is not taken for a details or dialog element: [open] is compared with its attributes',
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
