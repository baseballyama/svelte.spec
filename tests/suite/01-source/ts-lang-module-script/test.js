import { defineTest } from '#harness';

export default defineTest({
spec: ["source.ts.lang-attribute"],
	description: "lang=\"ts\" on the module script enables TypeScript syntax in both scripts",
	kind: 'compile',
	warnings: []
});
