import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.invalid-assignment'],
	description:
		'An initializer and a static block of a class nested in the constructor assign to another object, before the declaration',
	kind: 'compile',
	warnings: []
});
