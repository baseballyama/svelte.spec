import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.files-type'],
	description: 'bind:files requires type=file',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
