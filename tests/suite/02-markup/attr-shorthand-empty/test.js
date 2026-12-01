import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.syntax.shorthand-invalid"],
	description: "An empty shorthand is rejected",
	kind: "compile-error",
	error: {"code":"attribute_empty_shorthand"}
});
