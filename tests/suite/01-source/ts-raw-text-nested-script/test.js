import { defineTest } from '#harness';

export default defineTest({
spec: ["source.ts.raw-text"],
	description: "A nested (non-top-level) script element with lang=\"ts\" enables TypeScript for the component",
	kind: 'compile',
	warnings: []
});
