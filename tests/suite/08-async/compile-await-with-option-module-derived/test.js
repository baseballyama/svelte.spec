import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.option'],
	description: 'With experimental.async, await inside $derived in a .svelte.js module is accepted',
	kind: 'compile',
	compileOptions: { experimental: { async: true } },
	warnings: []
});
