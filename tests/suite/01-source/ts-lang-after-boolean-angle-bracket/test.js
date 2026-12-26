import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.lang-attribute","ts.lang-any-script"],
	description: "With the attribute without a value first, R matches the start tag and lang=\"ts\" enables TypeScript",
	kind: "compile",
	warnings: []
});
