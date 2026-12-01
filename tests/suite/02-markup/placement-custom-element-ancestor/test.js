import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.custom-elements"],
	description: "A custom element between button elements does not allow nesting buttons",
	kind: "compile-error",
	error: {"code":"node_invalid_placement"}
});
