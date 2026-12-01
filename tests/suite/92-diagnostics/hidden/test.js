import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.hidden'],
	description: 'A heading must not have aria-hidden',
	kind: 'compile-warning',
	warnings: ['a11y_hidden']
});
