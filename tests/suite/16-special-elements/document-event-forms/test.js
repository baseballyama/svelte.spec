import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.directives-allowed'],
	description: 'All forms of event attributes are accepted on svelte:document',
	kind: 'compile',
	warnings: []
});
