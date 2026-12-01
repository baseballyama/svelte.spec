import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.expression'],
	description: 'An assignment expression is not a valid binding expression',
	kind: 'compile-error',
	error: { code: 'bind_invalid_expression' }
});
