import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.call-apply-bind"],
	description: "A computed member callee whose property is the string literal \"call\" is not rejected",
	kind: "compile",
	warnings: []
});
