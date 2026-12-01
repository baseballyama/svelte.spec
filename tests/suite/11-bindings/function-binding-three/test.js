import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.function-arity'],
	description: 'A sequence of three expressions is rejected',
	kind: 'compile-error',
	error: { code: 'bind_invalid_expression' }
});
