import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.text-value'],
	description: 'A quoted value that contains text in addition to an expression tag is rejected',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
