import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.parent"],
	description: "li directly inside li is rejected when the li is not closable at that point (inside a block-free child position via component end tag)",
	kind: "compile-error",
	error: {"code":"node_invalid_placement"}
});
