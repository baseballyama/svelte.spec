import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.warn.non-reactive-update-bind-this'],
	description: 'A computed key in the expression of bind:this outside a block does not warn',
	compileOptions: { runes: true },
	kind: 'compile',
	warnings: []
});
