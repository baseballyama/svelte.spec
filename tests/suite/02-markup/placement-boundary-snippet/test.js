import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.boundary"],
	description: "Elements in a snippet are not checked against elements outside it",
	kind: "compile",
	warnings: []
});
