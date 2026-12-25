import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.autoclose.start-tag', 'html.autoclose.direct-only'],
	description: 'A start tag closes one element only: the second tr closes the td and is a child of the first tr, which is an invalid placement',
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
