import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.contenteditable'],
	description: 'A contenteditable in a spread does not count',
	kind: 'compile-error',
	error: { code: 'attribute_contenteditable_missing' }
});
