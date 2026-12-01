import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.attr.duplicate'],
	description: 'A component element cannot have two attributes with the same name, also when a spread attribute separates them (attribute_duplicate)',
	kind: 'compile-error',
	error: { code: 'attribute_duplicate' }
});
