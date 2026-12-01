import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.script.svelte-ignore"],
	description: "Near miss: without the comment, the warning is emitted",
	kind: "compile",
	warnings: ["state_referenced_locally"],
});
