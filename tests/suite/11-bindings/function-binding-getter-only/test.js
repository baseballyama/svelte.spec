import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.function-arity'],
	description: 'A lone getter function is not a valid binding expression',
	kind: 'compile-error',
	error: { code: 'bind_invalid_expression' }
});
