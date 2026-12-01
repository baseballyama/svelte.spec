import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.ancestor"],
	description: "A dl between dt elements resets the restriction",
	kind: "compile",
	warnings: []
});
