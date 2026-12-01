import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.export.valid"],
	description: "An exported snippet may reference module bindings, imports, globals, its parameters and nested snippets",
	kind: "compile",
	warnings: []
});
