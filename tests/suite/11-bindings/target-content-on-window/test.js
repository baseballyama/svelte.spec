import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.invalid-elements'],
	description: 'Content bindings are rejected on svelte:window',
	kind: 'compile-error',
	error: { code: 'bind_invalid_name' }
});
