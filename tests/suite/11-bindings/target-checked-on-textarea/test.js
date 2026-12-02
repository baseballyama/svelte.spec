import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.valid-elements'],
	description: 'bind:checked is only valid on input',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
