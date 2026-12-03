import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.positive-tabindex'],
	description: 'Positive tabindex values are reported (ported from validator/a11y-tabindex-no-positive)',
	kind: 'compile-warning',
	warnings: ['a11y_positive_tabindex']
});
