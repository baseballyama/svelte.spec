import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.valid-elements'],
	description: 'bind:open is only valid on details',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
