import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.expression'],
	description: 'An identifier bound to state is a valid binding expression',
	kind: 'compile',
	warnings: []
});
