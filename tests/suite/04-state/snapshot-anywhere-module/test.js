import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.anywhere"],
	description: "$state.snapshot is accepted in any expression position of a Svelte module",
	kind: 'compile',
	warnings: []
});
