import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.required-derived'],
	description: 'An await nested in an expression of a $derived argument (not a function) is rejected without experimental.async',
	kind: 'compile-error',
	compileOptions: { experimental: { async: false } },
	error: { code: 'experimental_async' }
});
