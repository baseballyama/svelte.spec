import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.unresolved'],
	description: 'bind:this may bind to an unresolved (global) identifier',
	kind: 'compile',
	warnings: []
});
