import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.duplicate"],
	description: "context=\"module\" and module count as the same context",
	kind: 'compile-error',
	error: { code: "script_duplicate" }
});
