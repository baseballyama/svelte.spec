import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.syntax.shorthand-invalid"],
	description: "A reserved word shorthand is rejected",
	kind: "compile-error",
	error: {"code":"unexpected_reserved_word"}
});
