import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.classify.component-dotted', 'markup.name.invalid'],
	description:
		'A dotted tag name that starts with $ is not a component name',
	kind: 'compile-error',
	error: { code: 'tag_invalid_name' }
});
