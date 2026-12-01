import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.expression'],
	description: 'A parenthesized identifier is a valid binding expression',
	kind: 'compile',
	warnings: []
});
