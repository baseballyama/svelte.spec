import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-window.top-level-ok"],
	description: "Each root-only special element may appear once, interleaved with other nodes",
	kind: 'compile',
	warnings: []
});
