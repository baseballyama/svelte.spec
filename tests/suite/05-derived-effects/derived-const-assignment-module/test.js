import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.override.const"],
	description: "Assigning a const derived variable in a Svelte module is rejected with constant_assignment",
	kind: "compile-error",
	error: {"code":"constant_assignment"}
});
