import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.ancestor"],
	description: "dt inside dt is rejected",
	kind: "compile-error",
	error: {"code":"node_invalid_placement"}
});
