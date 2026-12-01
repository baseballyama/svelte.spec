import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.positive-tabindex'],
	description: 'tabindex without a value is converted as true, i.e. 1',
	kind: 'compile-warning',
	warnings: ['a11y_positive_tabindex']
});
