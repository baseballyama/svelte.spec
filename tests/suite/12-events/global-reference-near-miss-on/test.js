import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.warn.global-reference'],
	description: 'The warning is not emitted for an attribute named exactly on of a regular element or svelte:element',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
