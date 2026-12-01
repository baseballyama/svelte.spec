import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.valid-elements'],
	description: 'Window bindings are only valid on svelte:window',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
