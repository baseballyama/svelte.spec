import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.valid-elements'],
	description: 'Element-restricted bindings are rejected on svelte:element, whatever its tag',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
