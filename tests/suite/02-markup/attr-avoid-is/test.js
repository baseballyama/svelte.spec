import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.warning.avoid-is"],
	description: "An `is` attribute warns",
	kind: "compile-warning",
	warnings: ["attribute_avoid_is"]
});
