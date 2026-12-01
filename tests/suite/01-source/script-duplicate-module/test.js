import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.duplicate"],
	description: "Two module scripts",
	kind: 'compile-error',
	error: { code: "script_duplicate" }
});
