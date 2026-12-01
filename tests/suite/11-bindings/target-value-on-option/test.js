import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.valid-elements'],
	description: 'bind:value is not valid on option',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
