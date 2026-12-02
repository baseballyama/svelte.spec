import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.general'],
	description: 'bind:focused and bind:this are accepted on svelte:document and svelte:window',
	kind: 'compile',
	warnings: []
});
