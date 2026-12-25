import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.invalid-assignment'],
	description:
		'An assignment inside the declaration of the state field is not before it',
	kind: 'compile',
	warnings: []
});
