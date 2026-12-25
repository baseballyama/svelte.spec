import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.invalid-assignment'],
	description:
		'An assignment in the superclass expression of a class nested in the constructor, before the declaration',
	kind: 'compile-error',
	error: { code: 'state_field_invalid_assignment' }
});
