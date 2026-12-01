import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.const-reference-async"],
	description: "With experimental.async, declarations inside the snippet and references from a nested component are allowed",
	kind: "compile",
	compileOptions: {"runes":true,"experimental":{"async":true}},
	warnings: []
});
