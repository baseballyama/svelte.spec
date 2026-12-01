import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.custom-renderer-disabled"],
	description: "Near miss: with experimental.customRenderer true, the attribute is accepted",
	kind: "compile",
	compileOptions: {"experimental":{"customRenderer":true}},
	warnings: [],
});
