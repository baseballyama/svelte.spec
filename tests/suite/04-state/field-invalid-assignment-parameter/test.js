import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.invalid-assignment'],
	description:
		'An assignment in a default value of a parameter of the constructor',
	kind: 'compile-error',
	error: { code: 'state_field_invalid_assignment' }
});
