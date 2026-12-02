import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.unknown-name'],
	description: 'Binding names of svelte:window are case-sensitive',
	kind: 'compile-error',
	error: { code: 'bind_invalid_name' }
});
