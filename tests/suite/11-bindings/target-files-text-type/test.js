import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.files-type'],
	description: 'bind:files requires the static type file; type text is rejected',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
