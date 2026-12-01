import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.duplicate'],
	description: 'The binding name and attribute names are compared case-sensitively: bind:value with an attribute VALUE is accepted',
	kind: 'compile',
	warnings: []
});
