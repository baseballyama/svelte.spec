import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.other-dollar-names"],
	description: "A store subscription that is not a rune name does not select runes mode",
	kind: 'compile',
	warnings: []
});
