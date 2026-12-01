import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.attribute-names', 'bind.target.contenteditable'],
	description: 'An attribute named CONTENTEDITABLE is not the contenteditable attribute for the target rules, so a content binding reports attribute_contenteditable_missing',
	kind: 'compile-error',
	error: { code: 'attribute_contenteditable_missing' }
});
