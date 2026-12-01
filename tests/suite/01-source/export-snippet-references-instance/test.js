import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.snippet"],
	description: "An exported snippet cannot reference instance bindings",
	kind: 'compile-error',
	error: { code: "snippet_invalid_export" }
});
