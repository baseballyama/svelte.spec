import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.default-duplicate'],
	description: 'A svelte:element with slot="default" that is the only child of a component element is not a duplicate of itself',
	kind: 'compile'
});
