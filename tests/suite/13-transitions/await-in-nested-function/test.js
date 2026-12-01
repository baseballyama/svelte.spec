import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.await'],
	description: 'An await expression inside a function in the parameters of a transition directive is allowed (near miss of illegal_await_expression)',
	kind: 'compile',
	compileOptions: {experimental: {async: true}},
	warnings: []
});
