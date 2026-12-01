import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.script.svelte-ignore-scope"],
	description: "Near miss: a top-level style element followed by white space before the script is skipped",
	kind: "compile",
	warnings: [],
});
