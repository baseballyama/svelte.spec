import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.parent"],
	description: "body inside div is rejected",
	kind: "compile-error",
	error: {"code":"node_invalid_placement"}
});
