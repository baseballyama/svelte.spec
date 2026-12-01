import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.text-placement"],
	description: "Text inside tr is rejected even through a block",
	kind: "compile-error",
	error: {"code":"node_invalid_placement"}
});
