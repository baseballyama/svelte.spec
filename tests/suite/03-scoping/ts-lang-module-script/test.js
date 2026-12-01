import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.lang-any-script"],
	description: "lang=\"ts\" on the module script enables TypeScript in the instance script and the template",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
