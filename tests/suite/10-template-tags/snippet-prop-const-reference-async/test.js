import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.const-reference-async"],
	description: "With experimental.async a snippet prop may not reference a const tag of the implicit children content",
	kind: "compile-error",
	compileOptions: {"runes":true,"experimental":{"async":true}},
	error: {"code":"const_tag_invalid_reference"}
});
