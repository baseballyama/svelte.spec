import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.text-value'],
	description: 'An unquoted value of several expression tags is rejected',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
