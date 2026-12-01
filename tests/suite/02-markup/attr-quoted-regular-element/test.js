import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.warning.quoted"],
	description: "No warning for a quoted single expression on a regular element",
	kind: "compile",
	warnings: []
});
