import { defineTest } from '#harness';

export default defineTest({
spec: ["source.ts.lang-attribute"],
	description: "lang=ts (unquoted) enables TypeScript syntax",
	kind: 'compile',
	warnings: []
});
