import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.each-expression.ts-as"],
	description: "With lang=\"ts\", the last top-level as of the collection is the as of the each block",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p>ab|ab</p>"
});
