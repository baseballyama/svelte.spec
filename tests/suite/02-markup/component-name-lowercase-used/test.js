import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.warning.component-name-lowercase"],
	description: "No warning when the import is referenced elsewhere",
	kind: "compile",
	warnings: []
});
