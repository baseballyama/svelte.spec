import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.await'],
	description: 'An await expression inside a function in the parameters of an animate directive is allowed (near miss of illegal_await_expression)',
	kind: 'compile',
	compileOptions: { experimental: { async: true } },
	warnings: []
});
