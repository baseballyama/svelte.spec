import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.consider-explicit-label'],
	description: 'Buttons and links need content or a label',
	kind: 'compile-warning',
	warnings: ['a11y_consider_explicit_label', 'a11y_consider_explicit_label', 'a11y_consider_explicit_label']
});
