import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.script.context-value"],
	description: "context=\"Module\" is not exactly \"module\"",
	kind: 'compile-error',
	error: { code: "script_invalid_context" }
});
