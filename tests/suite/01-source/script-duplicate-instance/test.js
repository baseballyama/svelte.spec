import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.duplicate"],
	description: "Two instance scripts",
	kind: 'compile-error',
	error: { code: "script_duplicate" }
});
