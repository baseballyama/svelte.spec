import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.valid-elements'],
	description: 'bind:videoWidth is only valid on video',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
