import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.placement"],
	description: "Declaration tags are accepted in else branches, every await branch, svelte:boundary, svelte:element and svelte:head",
	kind: "compile",
	compileOptions: {"runes":true},
	warnings: []
});
