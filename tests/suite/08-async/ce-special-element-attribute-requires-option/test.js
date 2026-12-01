import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.required-template'],
	description: 'A suspending await in an attribute of svelte:window is rejected without the experimental.async option',
	kind: 'compile-error',
	error: { code: 'experimental_async' }
});
