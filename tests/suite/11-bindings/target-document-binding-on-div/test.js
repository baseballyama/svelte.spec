import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.valid-elements'],
	description: 'Document bindings are only valid on svelte:document',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
