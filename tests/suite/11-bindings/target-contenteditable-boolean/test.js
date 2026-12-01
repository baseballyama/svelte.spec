import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.contenteditable'],
	description: 'A valueless contenteditable attribute is accepted',
	kind: 'compile',
	warnings: []
});
