import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.invalid-elements'],
	description: 'Dimension bindings are rejected on svelte:document with bind_invalid_name',
	kind: 'compile-error',
	error: { code: 'bind_invalid_name' }
});
