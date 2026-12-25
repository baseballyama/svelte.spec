import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.illegal-directive', 'bind.early.await'],
	description: 'await in an operand of a function binding that is not a function is rejected',
	kind: 'compile-error',
	compileOptions: { experimental: { async: true } },
	error: { code: 'illegal_await_expression' }
});
