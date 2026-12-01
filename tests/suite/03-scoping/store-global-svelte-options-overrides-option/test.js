import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.runes-false"],
	description: "runes={false} on svelte:options overrides the runes compile option",
	kind: 'compile',
	compileOptions: {runes: true}
});
