import { defineTest } from '#harness';

export default defineTest({
spec: ["source.style.duplicate"],
	description: "Two top-level style elements, whatever their attributes",
	kind: 'compile-error',
	error: { code: "style_duplicate" }
});
