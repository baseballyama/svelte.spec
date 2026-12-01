import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.context-deprecated"],
	description: "context=\"module\" is deprecated in runes mode",
	kind: 'compile-warning',
	warnings: ["script_context_deprecated"]
});
