import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.syntax.shorthand-invalid"],
	description: "A shorthand starting with a non-identifier is rejected",
	kind: "compile-error",
	error: {"code":"attribute_empty_shorthand"}
});
