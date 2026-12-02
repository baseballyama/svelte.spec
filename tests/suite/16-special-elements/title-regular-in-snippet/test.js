import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.regular-elsewhere'],
	description: 'A title in a snippet declared outside svelte:head is a regular element, even if the snippet is rendered in svelte:head',
	kind: 'compile',
	warnings: []
});
