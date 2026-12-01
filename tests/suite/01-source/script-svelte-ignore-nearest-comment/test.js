import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.script.svelte-ignore-scope"],
	description: "Only the nearest preceding comment applies to a script",
	kind: "compile",
	warnings: ["state_referenced_locally"],
});
