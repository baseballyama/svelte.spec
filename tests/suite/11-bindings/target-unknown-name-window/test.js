import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.unknown-name'],
	description: 'An unknown binding name on svelte:window is rejected',
	kind: 'compile-error',
	error: { code: 'bind_invalid_name' }
});
