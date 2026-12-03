import { defineTest } from '#harness';

export default defineTest({
	spec: ["mode.await-in-function"],
	description: "await in a class method of the instance script does not select runes mode",
	kind: 'compile',
	warnings: []
});
