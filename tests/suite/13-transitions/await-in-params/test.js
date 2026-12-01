import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.await'],
	description: 'An await expression in the parameters of a transition directive is illegal_await_expression',
	kind: 'compile-error',
	compileOptions: {experimental: {async: true}},
	error: { code: 'illegal_await_expression' }
});
