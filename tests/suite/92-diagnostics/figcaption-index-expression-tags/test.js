import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.figcaption-index'],
	description: 'Expression tags are entries of the children: a figcaption between two of them is neither first nor last',
	kind: 'compile-warning',
	warnings: ['a11y_figcaption_index']
});
