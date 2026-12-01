import { defineTest } from '#harness';

export default defineTest({
spec: ["source.style.attributes"],
	description: "Any attributes are accepted on a top-level style element",
	kind: 'compile',
	warnings: []
});
