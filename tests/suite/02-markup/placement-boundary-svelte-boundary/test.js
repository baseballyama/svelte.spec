import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.boundary"],
	description: "svelte:boundary does not end the walk",
	kind: "compile-error",
	error: {"code":"node_invalid_placement"}
});
