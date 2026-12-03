import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.consider-explicit-label'],
	description: 'Popover descendants do not count as accessible content (ported from validator/a11y-popover-label)',
	kind: 'compile-warning',
	warnings: ['a11y_consider_explicit_label']
});
