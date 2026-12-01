import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.checked-type'],
	description: 'bind:checked requires type=checkbox',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
