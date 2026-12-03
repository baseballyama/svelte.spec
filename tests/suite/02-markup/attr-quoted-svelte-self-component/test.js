import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.warning.quoted'],
	description: 'attribute_quoted is emitted for a quoted single expression on svelte:self and svelte:component',
	kind: 'compile-warning',
	warnings: ['attribute_quoted', 'attribute_quoted']
});
