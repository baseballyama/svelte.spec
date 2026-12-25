import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.invalid-assignment'],
	description:
		'An assignment in a field initializer of a class that is itself inside a constructor is not in the constructor of its class (expected failure: the reference takes the outer constructor for it)',
	kind: 'compile',
	warnings: []
});
