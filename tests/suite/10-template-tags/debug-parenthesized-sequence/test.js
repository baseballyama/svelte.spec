import { defineTest } from '#harness';

export default defineTest({
	spec: ['debug.syntax', 'debug.invalid-arguments'],
	description: 'The arguments of a debug tag are read after removing the redundant parentheses around the expression, so (a, b) has the identifier arguments a and b',
	kind: 'compile',
	warnings: []
});
