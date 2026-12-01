import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.await"],
	description: "An await expression in the parameter expression of a use: directive is illegal_await_expression",
	kind: 'compile-error',
	compileOptions: { experimental: { async: true } },
	error: { code: 'illegal_await_expression' }
});
