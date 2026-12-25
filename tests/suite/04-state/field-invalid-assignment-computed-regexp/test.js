import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.invalid-assignment-field'],
	description:
		'A computed field whose key is a regular expression literal, before the state field of that name',
	kind: 'compile-error',
	error: { code: 'state_field_invalid_assignment' }
});
