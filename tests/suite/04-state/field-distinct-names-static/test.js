import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.duplicate-member-distinct-names'],
	description:
		'A static method x and an instance member "@x" (expected failure: the reference takes them for the same member)',
	kind: 'compile',
	warnings: []
});
