import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.illegal-directive'],
	description: 'await in an animate: directive expression is rejected',
	kind: 'compile-error',
	compileOptions: { experimental: { async: true } },
	error: { code: 'illegal_await_expression' }
});
