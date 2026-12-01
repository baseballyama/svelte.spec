import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.option-function", "mode.default-legacy"],
	description: "A runes function returning undefined lets the content decide",
	kind: 'compile',
	compileOptions: { runes: () => undefined },
	warnings: []
});
