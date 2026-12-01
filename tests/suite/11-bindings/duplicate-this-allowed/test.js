import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.duplicate'],
	description: 'bind:this may appear more than once on an element',
	kind: 'compile',
	warnings: []
});
