import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.regular-elsewhere'],
	description: 'A title inside an svg element (inside a block in svelte:head) is a regular element',
	kind: 'compile',
	warnings: []
});
