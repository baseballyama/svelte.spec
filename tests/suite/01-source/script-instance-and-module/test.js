import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.duplicate"],
	description: "One instance script and one module script are allowed (near miss of script_duplicate)",
	kind: 'compile',
	warnings: []
});
