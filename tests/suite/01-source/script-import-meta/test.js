import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.script.module-goal"],
	description: "Script content is module code: import.meta is permitted in the script and the template",
	kind: 'compile',
	warnings: []
});
