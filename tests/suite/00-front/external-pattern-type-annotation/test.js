import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.pattern.type-annotation"],
	description: "With lang=\"ts\", a pattern may have a type annotation",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p>10|1</p>"
});
