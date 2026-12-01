import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.checked-type'],
	description: 'bind:checked on a radio input is rejected',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
