import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.positive-tabindex'],
	description: 'tabindex values above zero are reported (ToNumber, including hexadecimal)',
	kind: 'compile-warning',
	warnings: ['a11y_positive_tabindex', 'a11y_positive_tabindex']
});
