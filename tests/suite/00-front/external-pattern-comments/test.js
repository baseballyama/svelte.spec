import { defineTest } from '#harness';

export default defineTest({
	spec: ['notation.external.pattern.comments'],
	description:
		'A } inside a comment does not end a destructuring pattern (expected failure: the reference matches brackets without recognizing comments)',
	kind: 'compile'
});
