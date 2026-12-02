import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.valid-elements'],
	description: 'bind:naturalWidth is only valid on img',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
