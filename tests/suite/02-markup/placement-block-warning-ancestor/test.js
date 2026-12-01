import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.block-warning"],
	description: "A block between the element and an offending ancestor downgrades the error to a warning",
	kind: "compile-warning",
	warnings: ["node_invalid_placement_ssr"]
});
