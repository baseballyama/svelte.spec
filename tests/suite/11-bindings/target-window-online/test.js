import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.valid-elements'],
	description: 'A binding name restricted to svelte:window is accepted there',
	kind: 'compile',
	warnings: []
});
