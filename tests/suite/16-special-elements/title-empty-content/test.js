import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.content'],
	description: 'An empty title element is accepted',
	kind: 'compile',
	warnings: []
});
