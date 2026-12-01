import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.text-placement"],
	description: "An expression tag directly inside tbody is rejected",
	kind: "compile-error",
	error: {"code":"node_invalid_placement"}
});
