import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.warning.illegal-colon"],
	description: "A colon in an attribute name warns",
	kind: "compile-warning",
	warnings: ["attribute_illegal_colon"]
});
