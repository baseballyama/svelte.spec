import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.custom-elements"],
	description: "A custom element child or parent is not checked by the parent check",
	kind: "compile",
	warnings: []
});
