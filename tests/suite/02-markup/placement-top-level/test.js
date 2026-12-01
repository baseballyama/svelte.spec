import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.top-level"],
	description: "Top-level elements are not checked",
	kind: "compile",
	warnings: []
});
