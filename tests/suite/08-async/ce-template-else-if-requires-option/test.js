import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.required-template'],
	description: 'await in the expression of an else-if continuation without experimental.async is rejected',
	kind: 'compile-error',
	compileOptions: { experimental: { async: false } },
	error: { code: 'experimental_async' }
});
