import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.text-value'],
	description: 'An empty quoted value is text and is rejected',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
