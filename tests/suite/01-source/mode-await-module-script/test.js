import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.await-module-script"],
	description: "Top-level await in the module script does not select runes mode",
	kind: 'compile',
	warnings: []
});
