import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.runes-false"],
	description: "runes={false} on svelte:options sets the runes option: an undeclared lowercase store name is a global store subscription",
	kind: 'compile'
});
