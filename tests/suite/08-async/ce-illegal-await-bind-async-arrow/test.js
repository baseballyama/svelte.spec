import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.illegal-directive'],
	description: 'An await directly in the body of an async arrow-function getter of a function binding is rejected with illegal_await_expression',
	kind: 'compile-error',
	compileOptions: { experimental: { async: true } },
	error: { code: 'illegal_await_expression' }
});
