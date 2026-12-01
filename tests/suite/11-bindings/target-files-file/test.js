import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.files-type'],
	description: 'bind:files on a file input is accepted',
	kind: 'compile',
	warnings: []
});
