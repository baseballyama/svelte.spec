import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.option-false", "options.runes"],
	description: "The runes: false compile option forces legacy mode; $state is then not a rune and $: is allowed",
	kind: 'compile',
	compileOptions: {"runes":false},
});
