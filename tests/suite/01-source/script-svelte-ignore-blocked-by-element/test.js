import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.script.svelte-ignore-scope"],
	description: "An element between the comment and the script ends the effect of the comment",
	kind: "compile",
	warnings: ["state_referenced_locally"],
});
