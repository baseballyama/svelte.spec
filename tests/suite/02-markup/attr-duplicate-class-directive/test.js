import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.duplicate"],
	description: "Two class: directives with the same name are duplicates",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"attribute_duplicate"}
});
