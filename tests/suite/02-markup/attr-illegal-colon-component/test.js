import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.warning.illegal-colon'],
	description: 'attribute_illegal_colon is emitted for attributes of components and svelte:self too, except for the xml:, xmlns: and xlink: prefixes',
	kind: 'compile-warning',
	warnings: ['attribute_illegal_colon', 'attribute_illegal_colon']
});
