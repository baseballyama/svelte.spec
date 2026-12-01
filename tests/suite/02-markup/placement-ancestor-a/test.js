import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.ancestor"],
	description: "a nested inside a is rejected",
	kind: "compile-error",
	error: {"code":"node_invalid_placement"}
});
