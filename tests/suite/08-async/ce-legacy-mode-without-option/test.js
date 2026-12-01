import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.order'],
	description: 'Without experimental.async, a suspending await in a legacy-mode component is rejected with experimental_async',
	kind: 'compile-error',
	compileOptions: { experimental: { async: false } },
	error: { code: 'experimental_async' }
});
