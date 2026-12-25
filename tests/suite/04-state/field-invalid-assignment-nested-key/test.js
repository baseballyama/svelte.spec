import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.invalid-assignment'],
	description:
		'An assignment in a computed key of a class nested in the constructor, before the declaration (expected failure: the reference accepts it)',
	kind: 'compile-error',
	error: { code: 'state_field_invalid_assignment' }
});
