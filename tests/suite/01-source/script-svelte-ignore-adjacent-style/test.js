import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.script.svelte-ignore-scope"],
	description: "A top-level style element immediately before the script (no text between them) ends the effect of the comment",
	kind: "compile",
	warnings: ["state_referenced_locally"],
});
