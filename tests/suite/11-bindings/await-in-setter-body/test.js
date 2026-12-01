import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.await'],
	description: 'An await in the body of an arrow-function setter is rejected',
	kind: 'compile-error',
	error: { code: 'illegal_await_expression' },
	compileOptions: { experimental: { async: true } }
});
