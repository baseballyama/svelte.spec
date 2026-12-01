import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.empty"],
	description: "block_empty can be suppressed with svelte-ignore",
	kind: 'compile',
	warnings: []
});
