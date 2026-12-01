import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.each-expression.no-as"],
	description: "Without as, a trailing , name is the index of the each block",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p>012</p>"
});
