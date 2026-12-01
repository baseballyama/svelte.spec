import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.snippet-parameters.type-parameters"],
	description: "With lang=\"ts\", snippets may have type parameters, and => inside them does not close them",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p>made</p>"
});
