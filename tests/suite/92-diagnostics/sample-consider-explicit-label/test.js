import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.consider-explicit-label'],
	description: 'Buttons and links without content or label are reported (ported from validator/a11y-consider-explicit-label)',
	kind: 'compile-warning',
	warnings: ['a11y_consider_explicit_label', 'a11y_consider_explicit_label']
});
