import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.required-tla'],
	description: 'A suspending await nested in an if statement and a plain block at the top level of the instance script is rejected without experimental.async',
	kind: 'compile-error',
	compileOptions: { experimental: { async: false } },
	error: { code: 'experimental_async' }
});
