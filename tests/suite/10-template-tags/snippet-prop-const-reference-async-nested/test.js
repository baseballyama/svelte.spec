import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.const-reference-async"],
	description: "With experimental.async a snippet nested in an element of the implicit children content may reference a const tag of that content (it is part of the children snippet)",
	kind: "compile",
	compileOptions: {"runes":true,"experimental":{"async":true}},
	warnings: []
});
