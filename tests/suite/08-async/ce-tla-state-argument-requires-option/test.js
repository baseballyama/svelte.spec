import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.required-tla'],
	description: 'A suspending await in the argument of $state at the top level of the instance script is rejected without experimental.async',
	kind: 'compile-error',
	compileOptions: { experimental: { async: false } },
	error: { code: 'experimental_async' }
});
