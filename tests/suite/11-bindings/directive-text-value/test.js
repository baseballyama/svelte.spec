import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.text-value'],
	description: 'A bind directive whose value is text is rejected',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
