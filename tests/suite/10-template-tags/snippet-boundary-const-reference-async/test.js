import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.const-reference-async"],
	description: "With experimental.async a failed snippet may not reference a declaration tag of the boundary content",
	kind: "compile-error",
	compileOptions: {"runes":true,"experimental":{"async":true}},
	error: {"code":"const_tag_invalid_reference"}
});
