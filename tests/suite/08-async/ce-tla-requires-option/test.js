import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.required-tla'],
	description: 'Top-level await in the instance script without experimental.async is rejected',
	kind: 'compile-error',
	compileOptions: { experimental: { async: false } },
	error: { code: 'experimental_async' }
});
