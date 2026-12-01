import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.shadowed"],
	description: "A reference to a declared $state parameter is not a rune reference",
	kind: 'compile',
});
