import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.general'],
	description: 'bind:focused is accepted on svelte:window',
	kind: 'compile',
	warnings: []
});
