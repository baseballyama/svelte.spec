import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.snippet"],
	description: "An exported snippet must be declared at the top level of the template",
	kind: 'compile-error',
	error: { code: "snippet_invalid_export" }
});
