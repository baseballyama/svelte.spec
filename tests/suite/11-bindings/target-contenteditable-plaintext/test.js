import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.contenteditable'],
	description: 'Any static contenteditable value is accepted, such as plaintext-only',
	kind: 'compile',
	warnings: []
});
