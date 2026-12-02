import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.arguments"],
	description: "$derived.by without arguments in a Svelte module is rejected with rune_invalid_arguments_length",
	kind: "compile-error",
	error: {"code":"rune_invalid_arguments_length"}
});
