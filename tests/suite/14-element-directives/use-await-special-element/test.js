import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.await"],
	description: "An await expression in a use: directive on svelte:window is illegal_await_expression",
	kind: 'compile-error',
	compileOptions: { experimental: { async: true } },
	error: { code: 'illegal_await_expression' }
});
