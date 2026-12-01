import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.script"],
	description: "A JavaScript svelte-ignore comment suppresses warnings for the following statement",
	kind: "compile-warning",
	warnings: ["state_referenced_locally"]
});
