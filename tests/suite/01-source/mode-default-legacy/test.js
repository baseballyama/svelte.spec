import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.default-legacy"],
	description: "Without runes, top-level await or rune references, a component is in legacy mode",
	kind: 'compile',
	warnings: []
});
