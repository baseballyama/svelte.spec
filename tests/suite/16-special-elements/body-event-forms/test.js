import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-body.directives-allowed'],
	description: 'All forms of event attributes are accepted on svelte:body',
	kind: 'compile',
	warnings: []
});
