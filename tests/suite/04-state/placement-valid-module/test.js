import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.valid"],
	description: "$state declarations are accepted at the top level and in functions of a Svelte module",
	kind: 'compile'
});
