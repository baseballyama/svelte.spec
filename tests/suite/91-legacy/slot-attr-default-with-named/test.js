import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.default-duplicate'],
	description: 'Near miss: slot="default" content may be combined with white space and with regular elements and svelte:fragment elements that have a slot attribute',
	kind: 'compile',
	warnings: []
});
