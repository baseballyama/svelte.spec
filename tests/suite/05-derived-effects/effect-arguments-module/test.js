import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.arguments"],
	description: "$effect.pre with two arguments in a Svelte module is rejected with rune_invalid_arguments_length",
	kind: "compile-error",
	error: {"code":"rune_invalid_arguments_length"}
});
