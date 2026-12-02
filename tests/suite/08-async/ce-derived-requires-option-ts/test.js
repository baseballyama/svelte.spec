import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.required-derived'],
	description: 'await inside $derived in a .svelte.ts module without experimental.async is rejected',
	kind: 'compile-error',
	compileOptions: { experimental: { async: false } },
	error: { code: 'experimental_async' }
});
