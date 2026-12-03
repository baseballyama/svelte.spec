import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.consider-explicit-label'],
	description: 'An a element with href and no content or label is reported (ported from validator/a11y-anchor-has-content)',
	kind: 'compile-warning',
	warnings: ['a11y_consider_explicit_label']
});
