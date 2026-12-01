import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.attr.duplicate'],
	description: 'A component element cannot have a bind: directive and an attribute with the same name (attribute_duplicate)',
	kind: 'compile-error',
	error: { code: 'attribute_duplicate' }
});
