import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.valid-elements'],
	description: 'bind:value is only valid on input, textarea and select',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
