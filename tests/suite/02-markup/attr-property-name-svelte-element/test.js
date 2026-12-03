import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.warning.property-name'],
	description: 'attribute_invalid_property_name is emitted for className and htmlFor on svelte:element',
	kind: 'compile-warning',
	warnings: ['attribute_invalid_property_name', 'attribute_invalid_property_name']
});
