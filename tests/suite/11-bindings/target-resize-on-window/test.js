import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.invalid-elements'],
	description: 'Resize observer bindings are rejected on svelte:window with bind_invalid_name',
	kind: 'compile-error',
	error: { code: 'bind_invalid_name' }
});
