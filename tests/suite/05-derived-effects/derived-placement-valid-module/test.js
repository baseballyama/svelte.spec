import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.placement.valid"],
	description: "Derived declarations at the top level of a Svelte module, with a destructuring pattern, with var in a nested function, and as class fields are accepted",
	kind: "compile",
	warnings: []
});
