import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.root.arguments"],
	description: "$effect.root without arguments in a Svelte module is rejected with rune_invalid_arguments_length",
	kind: "compile-error",
	error: {"code":"rune_invalid_arguments_length"}
});
