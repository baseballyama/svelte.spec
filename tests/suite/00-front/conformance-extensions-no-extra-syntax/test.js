import { defineTest } from '#harness';

export default defineTest({
	spec: ["conformance.extensions.no-extra-syntax","conformance.compiler.reject"],
	description: "A block keyword that this document does not define is rejected",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"expected_block_type"}
});
