import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.static-attribute.missing-value"],
	description: "Near miss: white space between = and the value is permitted",
	kind: "compile",
	warnings: [],
});
