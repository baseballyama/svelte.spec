import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.await-in-function"],
	description: "await inside a function does not select runes mode",
	kind: 'compile',
	warnings: []
});
