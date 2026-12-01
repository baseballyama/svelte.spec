import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.contenteditable'],
	description: 'Any static contenteditable attribute is accepted, including false',
	kind: 'compile',
	warnings: []
});
