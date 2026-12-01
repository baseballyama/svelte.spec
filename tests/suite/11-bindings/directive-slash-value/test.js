import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.text-value'],
	description: 'The value / before > is text and is rejected',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
