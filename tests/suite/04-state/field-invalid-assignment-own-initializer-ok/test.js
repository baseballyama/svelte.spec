import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.invalid-assignment'],
	description:
		'An assignment in a field initializer or a static block of the class is not in the constructor',
	kind: 'compile',
	warnings: []
});
