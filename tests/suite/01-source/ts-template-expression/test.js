import { defineTest } from '#harness';

export default defineTest({
spec: ["source.ts.lang-attribute"],
	description: "[TS] also applies to template expressions",
	kind: 'compile',
	warnings: []
});
