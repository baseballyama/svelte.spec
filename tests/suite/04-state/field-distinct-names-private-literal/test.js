import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.duplicate-member-distinct-names'],
	description:
		'A private state field #x and a state field with the string key "#x" (expected failure: the reference takes them for the same field)',
	kind: 'compile',
	warnings: []
});
