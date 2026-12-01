import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.ancestor"],
	description: "form inside form is rejected",
	kind: "compile-error",
	error: {"code":"node_invalid_placement"}
});
