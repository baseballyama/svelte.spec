import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.hidden'],
	description: 'a11y_hidden does not depend on the value of aria-hidden',
	kind: 'compile-warning',
	warnings: ['a11y_hidden']
});
