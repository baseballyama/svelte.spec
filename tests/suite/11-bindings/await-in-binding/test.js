import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.await', 'async.enable.illegal-directive'],
	description: 'An await expression in a binding expression is rejected',
	kind: 'compile-error',
	error: { code: 'illegal_await_expression' },
	compileOptions: { experimental: { async: true } }
});
