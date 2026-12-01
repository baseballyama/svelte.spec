import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.ancestor"],
	description: "A heading inside a heading is rejected",
	kind: "compile-error",
	error: {"code":"node_invalid_placement"}
});
