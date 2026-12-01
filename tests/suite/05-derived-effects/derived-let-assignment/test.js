import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.override.const"],
	description: "Assigning to a derived declared with let compiles",
	kind: 'compile',
	warnings: []
});
