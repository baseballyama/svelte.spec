import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.duplicate-member-distinct-names'],
	description:
		'A computed field with the key "#x" before the private state field #x (expected failure: the reference takes them for the same field)',
	kind: 'compile',
	warnings: []
});
