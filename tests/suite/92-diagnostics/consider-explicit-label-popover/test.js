import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.consider-explicit-label'],
	description: 'Content inside a popover element does not count',
	kind: 'compile-warning',
	warnings: ['a11y_consider_explicit_label']
});
