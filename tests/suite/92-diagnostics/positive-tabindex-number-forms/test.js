import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.positive-tabindex'],
	description: 'tabindex is converted with ToNumber: Infinity, +1, 0.5 and 1e-9 are positive; -0, NaN and -Infinity are not',
	kind: 'compile-warning',
	warnings: ['a11y_positive_tabindex', 'a11y_positive_tabindex', 'a11y_positive_tabindex', 'a11y_positive_tabindex']
});
