import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.await'],
	description: 'An await expression in an attach tag on svelte:component is illegal_await_expression',
	kind: 'compile-error',
	compileOptions: { experimental: { async: true } },
	error: { code: 'illegal_await_expression' }
});
