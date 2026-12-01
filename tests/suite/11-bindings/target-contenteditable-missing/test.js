import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.contenteditable'],
	description: 'Content bindings require a contenteditable attribute',
	kind: 'compile-error',
	error: { code: 'attribute_contenteditable_missing' }
});
