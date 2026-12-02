import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.eager.anywhere"],
	description: "$state.eager is accepted in expression positions of a Svelte module",
	kind: 'compile',
	warnings: []
});
