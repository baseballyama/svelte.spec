import { defineTest } from '#harness';

export default defineTest({
spec: ["source.ts.lang-attribute"],
	description: "lang='ts' enables TypeScript syntax",
	kind: 'compile',
	warnings: []
});
