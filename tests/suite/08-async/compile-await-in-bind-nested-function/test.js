import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.illegal-directive'],
	description: 'An await inside a function declared in the body of an arrow-function setter of a function binding is not affected by illegal_await_expression',
	kind: 'compile',
	compileOptions: { experimental: { async: true } },
	warnings: []
});
