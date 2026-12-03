import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.warning.avoid-is'],
	description: 'attribute_avoid_is is emitted for an is attribute of svelte:element',
	kind: 'compile-warning',
	warnings: ['attribute_avoid_is']
});
