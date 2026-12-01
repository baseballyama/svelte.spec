import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.each-expression.hidden-suffix"],
	description: "With lang=\"ts\", an as clause that does not parse as a type assertion is retried as the context",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p>12</p>"
});
