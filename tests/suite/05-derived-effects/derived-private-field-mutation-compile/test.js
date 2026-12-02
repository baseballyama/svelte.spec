import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.class-field","derived.override.const"],
	description: "Mutating a property of the value of a private derived field is accepted (ported from validator/mutate-derived-private-field)",
	kind: "compile",
	warnings: []
});
