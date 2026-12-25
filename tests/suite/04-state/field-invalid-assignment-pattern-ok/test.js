import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.invalid-assignment'],
	description:
		'Destructuring assignments and for heads are not considered',
	kind: 'compile',
	warnings: []
});
