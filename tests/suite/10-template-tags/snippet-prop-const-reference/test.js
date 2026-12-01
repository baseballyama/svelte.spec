import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.const-reference"],
	description: "Without experimental.async, a snippet prop that references a const tag of the implicit children content is also rejected with const_tag_invalid_reference",
	kind: "compile-error",
	error: {"code":"const_tag_invalid_reference"}
});
