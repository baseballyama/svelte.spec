import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.duplicate"],
	description: "A parameter name may be redeclared in a nested fragment of the body",
	kind: "compile",
	warnings: []
});
