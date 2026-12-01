import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.parent"],
	description: "tr directly inside table is rejected",
	kind: "compile-error",
	error: {"code":"node_invalid_placement"}
});
