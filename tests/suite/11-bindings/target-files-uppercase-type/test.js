import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.files-type'],
	description: 'The type comparison for bind:files is case-sensitive',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
