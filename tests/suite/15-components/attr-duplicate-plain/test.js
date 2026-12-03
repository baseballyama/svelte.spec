import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.attr.duplicate'],
	description: 'Two attributes with the same name on a component element are an error',
	kind: 'compile-error',
	error: { code: 'attribute_duplicate' }
});
