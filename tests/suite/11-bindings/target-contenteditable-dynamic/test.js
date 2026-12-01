import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.contenteditable'],
	description: 'A dynamic contenteditable attribute is rejected',
	kind: 'compile-error',
	error: { code: 'attribute_contenteditable_dynamic' }
});
