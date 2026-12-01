import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions'],
	description: 'In async mode, suspending await expressions are accepted in elements of svelte:head, and in attributes of svelte:window, svelte:document, svelte:body and svelte:boundary',
	kind: 'compile',
	compileOptions: { experimental: { async: true } },
	warnings: []
});
