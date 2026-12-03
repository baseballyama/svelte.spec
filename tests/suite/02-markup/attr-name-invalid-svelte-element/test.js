import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.name.invalid'],
	description: 'The attribute name check applies to svelte:element',
	kind: 'compile-error',
	error: { code: 'attribute_invalid_name' }
});
