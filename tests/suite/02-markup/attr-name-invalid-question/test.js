import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.name.invalid'],
	description: 'An attribute name containing `?` is invalid',
	kind: 'compile-error',
	error: { code: 'attribute_invalid_name' }
});
