import { defineTest } from '#harness';

export default defineTest({
	spec: ["mode.unmarked.declaration-tag"],
	description: "Near miss: export var does not mark the legacy component",
	kind: "compile",
	warnings: [],
});
