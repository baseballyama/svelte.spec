import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.await'],
	description: 'An await expression in the parameters of an animate directive is illegal_await_expression',
	kind: 'compile-error',
	compileOptions: {experimental: {async: true}},
	error: { code: 'illegal_await_expression' }
});
