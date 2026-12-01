import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.unknown-attribute", "source.script.generics"],
	description: "context, generics, lang and module produce no warning",
	kind: 'compile',
	warnings: []
});
