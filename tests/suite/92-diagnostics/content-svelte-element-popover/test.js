import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-content', 'a11y.consider-explicit-label'],
	description: 'A svelte:element child with a popover attribute is skipped, even if it has text',
	kind: 'compile-warning',
	warnings: ['a11y_consider_explicit_label', 'a11y_missing_content']
});
