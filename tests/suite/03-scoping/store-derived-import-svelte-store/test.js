import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.derived-import"],
	description: "$derived stays a rune when derived is imported from svelte/store",
	kind: 'compile',
	warnings: []
});
